import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s32550 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424565) (lf 1153049061915164752) (lf 90117)) (node (lf 6641602578041397330052) (lf 102265185058846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118211393167559) (lf 124807321944120) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454227497) (lf 1153049057888632852) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1006739467) (lf 3359079) (lf 1006739467) (lf 1006739467)) (node (lf 11068532857727317475340) (lf 8412643134799017001006) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306155323589) (lf 666609716973174796) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 7969822190140798730272) (lf 7449927727) (lf 7449927727))) (node (node (lf 10109185075051545919507) (lf 11543814188) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1080961229026328744) (lf 138552156323916) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5973368853) (lf 8117234003248553295886) (lf 5973368853) (lf 5973368853)) (node (lf 1024117) (lf 103365233852454) (lf 1024117) (lf 1024117))) (node (node (lf 51129505521677) (lf 10603446300) (lf 51129505521677) (lf 51129505521677)) (node (lf 1414197357163462698) (lf 103364025933844) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 17248788689) (lf 1153049057485979662) (lf 17248788689) (lf 17248788689)) (node (lf 3449251) (lf 140749837156408) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 1035923583082487942) (lf 125354929586206) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028807) (lf 127555966140515) (lf 7047028807) (lf 7047028807)) (node (lf 893027) (lf 855780696290361366) (lf 893027) (lf 893027))) (node (node (lf 81000833945388945089052676) (lf 3375473) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304812884109) (lf 9371783757939645825076) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232238784583) (lf 846773496364531724) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510992464) (lf 1044939577892864032) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 810731505810817156) (lf 12483338298) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482805) (lf 126458199326806) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 855771899660337166) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 891816092124102704) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805829775) (lf 12080021532) (lf 10805829775) (lf 10805829775)) (node (lf 138551150198956) (lf 140752723296278) (lf 138551150198956) (lf 138551150198956)) (node (lf 811075) (lf 6493992585651732906004) (lf 811075) (lf 811075)) (node (lf 3211535) (lf 990910677894529112) (lf 3211535) (lf 3211535)))) (node (node (node (lf 122887) (lf 3391821) (lf 122887) (lf 122887)) (node (lf 15637749927) (lf 7527109346167288709164) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 124807858077766) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 140750240268310) (lf 1859755) (lf 1859755))) (node (node (lf 113811198713999) (lf 3416479) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524510351) (lf 7896125300132025040954) (lf 97318524510351) (lf 97318524510351)) (node (lf 936862535504150670) (lf 103363489021964) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132506789224625) (lf 972865486751203360) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1253401) (lf 1135020364855738446) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 124807724097604) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076770979996205891734) (lf 7231916388498450808846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224653501) (lf 8560172052492199690288) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2214830097) (lf 1135020364117164060) (lf 2214830097) (lf 2214830097)) (node (lf 175925618933792) (lf 1022418281489170468) (lf 175925618933792) (lf 175925618933792)) (node (lf 134705812644005) (lf 8560117993903508357140) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473693) (lf 140751985426520) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1187975) (lf 3178841) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 131952938975276) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140421) (lf 846754804666581004) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177933) (lf 7674584212968361459744) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288604689) (lf 229383) (lf 3288604689) (lf 3288604689)) (node (lf 3288719405) (lf 9298239979323086733370) (lf 3288719405) (lf 3288719405)) (node (lf 14027448465) (lf 891789698342109196) (lf 14027448465) (lf 14027448465)) (node (lf 811059) (lf 104466222448676) (lf 811059) (lf 811059))) (node (node (lf 12416393365) (lf 1144040758115811430) (lf 12416393365) (lf 12416393365)) (node (lf 1396180759429300246) (lf 1022438071088152588) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 8389369885) (lf 140750240202766) (lf 8389369885) (lf 8389369885)) (node (lf 141304358887615) (lf 972880885953790008) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1351717) (lf 16912449564) (lf 1351717) (lf 1351717)) (node (lf 125907571876035) (lf 1022418282294476848) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777063) (lf 8117450179329202356244) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309861) (lf 1153049061109858372) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 140751984640088) (lf 155659)) (node (lf 8412526040113757855876) (lf 9298077834343338311710) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007486173379) (lf 140752723574840) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789404901) (lf 855771900197208086) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476770955) (lf 3539303) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059301) (lf 125356003328046) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960629957) (lf 8117243009348296425484) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194343) (lf 104466222415904) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 963865986829303854) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 125358150811726) (lf 1466419) (lf 1466419)) (node (lf 7852466245) (lf 6789077437138304417806) (lf 7852466245) (lf 7852466245)) (node (lf 958517) (lf 140750240399398) (lf 958517) (lf 958517))) (node (node (lf 1279072873654419468) (lf 963864884028997660) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12685107379) (lf 1022435872601735188) (lf 12685107379) (lf 12685107379)) (node (lf 14564335777) (lf 855766402504769556) (lf 14564335777) (lf 14564335777)) (node (lf 3383707) (lf 118760008024152) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 131951999451166) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 17181409403) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 855785094336938006) (lf 909355) (lf 909355))) (node (node (lf 774698310208405636) (lf 3482023) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 117659824472116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104501263) (lf 8117360102938608271372) (lf 52232104501263) (lf 52232104501263)) (node (lf 141303419363561) (lf 7969876233336327274528) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 98966248267908) (lf 963882479503720524) (lf 98966248267908) (lf 98966248267908)) (node (lf 11363716797751741530132) (lf 139652339056726) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103367511432038939215151174) (lf 7969714093854136991758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1024123) (lf 103365904941104) (lf 1024123) (lf 1024123))) (node (node (lf 105014166282383) (lf 12482723868) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551866543) (lf 103364831240224) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859779) (lf 846767999343181844) (lf 1859779) (lf 1859779)) (node (lf 3178773) (lf 1044956072446328924) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1171591) (lf 3408207) (lf 1171591) (lf 1171591)) (node (lf 12416589993) (lf 8855355984270085161004) (lf 12416589993) (lf 12416589993)) (node (lf 13893214411) (lf 1044959922079203408) (lf 13893214411) (lf 13893214411)) (node (lf 7584194661) (lf 1153030366324899862) (lf 7584194661) (lf 7584194661))) (node (node (lf 7600770206283894702214) (lf 3539325) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131403519221903) (lf 8412643141396086767674) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071970524325265550) (lf 936853185493598220) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8892402629997261095088) (lf 1153042461624074272) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972893719) (lf 14362001413) (lf 5972893719) (lf 5972893719)) (node (lf 6936804533563976614036) (lf 1022405085738827788) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401625) (lf 1153018271159943182) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609204256988) (lf 1153030368069730352) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 88521290481808) (lf 1135024762163740700) (lf 88521290481808) (lf 88521290481808)) (node (lf 97322144410151951708749891) (lf 1022435873675477028) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 134705543946405) (lf 936852086518841364) (lf 134705543946405) (lf 134705543946405)) (node (lf 3408159) (lf 140753059168360) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1187973) (lf 3162463) (lf 1187973) (lf 1187973)) (node (lf 12550791339) (lf 139649520484396) (lf 12550791339) (lf 12550791339)) (node (lf 51132458639373) (lf 7969633027961332547596) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676909) (lf 8560036935707285307424) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715087) (lf 927828393717252126) (lf 10805715087) (lf 10805715087)) (node (lf 7583703085) (lf 7896134317226884448332) (lf 7583703085) (lf 7583703085)) (node (lf 14027432081) (lf 1153035863212032012) (lf 14027432081) (lf 14027432081)) (node (lf 2007267) (lf 1153029267752779812) (lf 2007267) (lf 2007267))) (node (node (lf 14564139161) (lf 16107044871) (lf 14564139161) (lf 14564139161)) (node (lf 3825639465) (lf 1022398488803180558) (lf 3825639465) (lf 3825639465)) (node (lf 16980353229) (lf 8117459183229922230286) (lf 16980353229) (lf 16980353229)) (node (lf 140754603065534) (lf 882809992917844024) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 88255274378863047984037892) (lf 7895981169550786134046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 124807321878576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941351) (lf 891794096388620308) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375405) (lf 1153035867104346182) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548899) (lf 3391803) (lf 1153049062720471132) (lf 548899)) (node (lf 88859811084653856798556166) (lf 8855364983772758523934) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 124807724630084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388457) (lf 8117288050842128351254) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624270987) (lf 3342697) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 9298239972726016966702) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 6789122472035066576908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 103364831199264) (lf 17114718439) (lf 17114718439))) (node (node (lf 1466515) (lf 1135002772535476270) (lf 1466515) (lf 1466515)) (node (lf 3959840803) (lf 9298194954321929224270) (lf 3959840803) (lf 3959840803)) (node (lf 12544308438262711205956) (lf 7305586271203111387150) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 138554908639412) (lf 7231952435987167510576) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 52229017165847) (lf 918829986595848220) (lf 52229017165847) (lf 52229017165847)) (node (lf 855787295844221098) (lf 103364160151574) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120960776274080) (lf 6493974571253223391252) (lf 120960776274080) (lf 120960776274080)) (node (lf 3260681) (lf 990899682778251332) (lf 3260681) (lf 3260681)))) (node (node (node (lf 106501) (lf 3293509) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 139648580960286) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 1022431477776384068) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 104466222333974) (lf 1958125) (lf 1958125))) (node (node (lf 918828891648401540) (lf 3473779) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189316623) (lf 9298194940028278063156) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300615) (lf 7231952416195958210572) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191877809) (lf 7674737335355692335136) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517438318590189256710) (lf 1144026464598868044) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973740181) (lf 138553766936676) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 1153009475066789902) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675347548) (lf 936853187909517360) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 105014031999119) (lf 1026932871938015260) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650796044462) (lf 1022425977802244128) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731139018789) (lf 855780696156143636) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326229) (lf 990899682912469060) (lf 3326229) (lf 3326229)))) (node (node (node (lf 204805) (lf 3244369) (lf 204805) (lf 204805)) (node (lf 3154485291) (lf 113261241024556) (lf 3154485291) (lf 3154485291)) (node (lf 13893198019) (lf 1044959922616074328) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 990874387702579222) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187857) (lf 3441023) (lf 1187857) (lf 1187857)) (node (lf 131404458746023) (lf 8412679170193105797178) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843418129) (lf 1044939576550686732) (lf 62127843418129) (lf 62127843418129)) (node (lf 974965) (lf 6789149506826970382372) (lf 974965) (lf 974965))) (node (node (lf 3825475609) (lf 15301640197) (lf 3825475609) (lf 3825475609)) (node (lf 9002857884217955877012) (lf 1022418279878557708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311374549144) (lf 1153022669206519822) (lf 119311374549144) (lf 119311374549144)) (node (lf 1139544861982818492) (lf 1153040263674527792) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 3422855203) (lf 1144039658134208540) (lf 3422855203) (lf 3422855203)) (node (lf 13624729795) (lf 103365233893414) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 1044938477575929876) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211553) (lf 8560226106682844512324) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1253521) (lf 3342687) (lf 1253521) (lf 1253521)) (node (lf 1417261) (lf 7527109347266800336942) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 6493920523659648335884) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007367613317292) (lf 855780696961450016) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11879456909) (lf 10603446277) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526761) (lf 8486466156383682871372) (lf 97318524526761) (lf 97318524526761)) (node (lf 8855378520966094717072) (lf 8560280119092047478796) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023635) (lf 846773498109362214) (lf 2023635) (lf 2023635))) (node (node (lf 12550660235) (lf 16912449543) (lf 12550660235) (lf 12550660235)) (node (lf 12416614568) (lf 124807321600014) (lf 12416614568) (lf 12416614568)) (node (lf 69825364418591) (lf 1153035863346249742) (lf 69825364418591) (lf 69825364418591)) (node (lf 17249050865) (lf 104465953439800) (lf 17249050865) (lf 17249050865))) (node (node (lf 125905424130211) (lf 8486285987109820284958) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 1022438073504071728) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 1153035863748902932) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359023) (lf 140750776680518) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 117658348077086) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646665) (lf 118759873077336) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 855775198732140566) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42333143932939) (lf 3457387) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304007577741) (lf 7527109350565335220276) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 7674566187574735667212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718383) (lf 936853186835775520) (lf 17114718383) (lf 17114718383))) (node (node (lf 1946361877) (lf 12080021511) (lf 1946361877) (lf 1946361877)) (node (lf 12148170899) (lf 138552290541646) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262711091220) (lf 1153003977508569102) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 1040503) (lf 8560118009296671146032) (lf 1040503) (lf 1040503))) (node (node (lf 1288081172622204950) (lf 1135002771930857500) (lf 1288081172622204950) (lf 1288081172622204950)) (node (lf 139100905971885) (lf 1022425977131155478) (lf 139100905971885) (lf 139100905971885)) (node (lf 1153042465383121056) (lf 7674566191972782178324) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3244301) (lf 108864268386374) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3227975) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 9297942734051098345516) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 1044959921273897028) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 103364160110614) (lf 1958115) (lf 1958115))) (node (node (lf 81604190059559036492267526) (lf 3187075) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11142328842871013425166) (lf 138550545711156) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 131405666967695) (lf 882808890453426188) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419347121) (lf 8117504229121800667168) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7895918115861830975622) (lf 1080977169327194190) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 139653412798566) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 1153012773601722382) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347548) (lf 140750240481328) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214846493) (lf 1144026463994478620) (lf 2214846493) (lf 2214846493)) (node (lf 3825606689) (lf 124805307940896) (lf 3825606689) (lf 3825606689)) (node (lf 134706081112293) (lf 855785094202720276) (lf 134706081112293) (lf 134706081112293)) (node (lf 3277079) (lf 990906279982235728) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335897) (lf 3424597) (lf 335897) (lf 335897)) (node (lf 3154468875) (lf 9298122878036193493036) (lf 3154468875) (lf 3154468875)) (node (lf 1663115) (lf 140753059471464) (lf 1663115) (lf 1663115)) (node (lf 8389500973) (lf 1153049058022850582) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957263) (lf 98959536390151) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 125356808634426) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448525) (lf 882782499087351820) (lf 14027448525) (lf 14027448525)) (node (lf 974947) (lf 8560081973902582349860) (lf 974947) (lf 974947))) (node (node (lf 10805780631) (lf 15435874309) (lf 10805780631) (lf 10805780631)) (node (lf 3825524759) (lf 1022424876948422668) (lf 3825524759) (lf 3825524759)) (node (lf 14765670602) (lf 140750105985038) (lf 14765670602) (lf 14765670602)) (node (lf 1720444884832141406) (lf 140749300285488) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 11476983971) (lf 1144040757645852700) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1022425978204897318) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 990896381559013396) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178789) (lf 990899676470018116) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1646745) (lf 3424613) (lf 1646745) (lf 1646745)) (node (lf 59926403915789) (lf 7600977388355065577518) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849541) (lf 7231790286609372577804) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211023) (lf 792721501656055840) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027202705) (lf 1134993976576671774) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849681) (lf 9298185946023162839116) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134467) (lf 5534689832924518449166) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 7231952430489609371686) (lf 1728691) (lf 1728691))) (node (node (lf 1532043) (lf 17046757502) (lf 1532043) (lf 1532043)) (node (lf 101716906541208) (lf 1022435872199081998) (lf 101716906541208) (lf 101716906541208)) (node (lf 1576329145188204574) (lf 990869989656068110) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3195139) (lf 8117459206319666413624) (lf 3195139) (lf 3195139))) (node (node (lf 99517413531813) (lf 9297969747952281223198) (lf 99517413531813) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 140749300523056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 990873288190951444) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522863) (lf 1153040265822011472) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 990910671586295896) (lf 155653)) (node (lf 8412490009117514285188) (lf 9297996769550045495326) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007486189767) (lf 1022424879901212728) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282128667113555558440) (lf 6493974572352735019030) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5033271307) (lf 3408231) (lf 5033271307) (lf 5033271307)) (node (lf 11068532859376786243596) (lf 113261375242286) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912724033677) (lf 1153002877862707212) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 8117396142730743578656) (lf 8523735119) (lf 8523735119))) (node (node (lf 10134659219) (lf 837765197128482862) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 139651667968076) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5570600981) (lf 666610816484802574) (lf 5570600981) (lf 5570600981)) (node (lf 8389566517) (lf 1044938478783889446) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237020685) (lf 1134993975837704220) (lf 51129237020685) (lf 51129237020685)) (node (lf 1414197357163462698) (lf 124807187431444) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 14832771233) (lf 5903633724897170210836) (lf 14832771233) (lf 14832771233)) (node (lf 3482023) (lf 1153049060304551992) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3522881) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 9371972897029367824414) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416069) (lf 127558584074344) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 792716004097916950) (lf 892971) (lf 892971))) (node (node (lf 81000834017446539126980612) (lf 3408241) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 112162266251316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523106831) (lf 855780695619272716) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992432) (lf 140750240350240) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 83572884127876) (lf 12482723847) (lf 83572884127876) (lf 83572884127876)) (node (lf 29140480991253) (lf 9298194958719975735382) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641470487) (lf 7231844330904412749838) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114783959) (lf 936852088397889584) (lf 17114783959) (lf 17114783959))) (node (node (lf 12819112095) (lf 918836583665713180) (lf 12819112095) (lf 12819112095)) (node (lf 1135011022429913260) (lf 1022408385615937568) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 811043) (lf 7231862348601457147924) (lf 811043) (lf 811043)) (node (lf 3244303) (lf 118759873036376) (lf 3244303) (lf 3244303)))) (node (node (node (lf 188423) (lf 3440973) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 8855274919476792344620) (lf 11879653541) (lf 11879653541)) (node (lf 8560262142083443769540) (lf 140752723689542) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1663147) (lf 7674737329858134196246) (lf 1663147) (lf 1663147))) (node (node (lf 113810124955787) (lf 3441021) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015240155303) (lf 8855355991966666555450) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781587041621250719886) (lf 1044938477039058956) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 141303419117745) (lf 8560262115688654241824) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1677910037) (lf 1144027564110495822) (lf 1677910037) (lf 1677910037)) (node (lf 134702859460773) (lf 1022395190134030348) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108004270018969750) (lf 7674638246268285353998) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304224522429) (lf 1153029268558086192) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10625473221738958618640) (lf 1026938369496236060) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 175925618933792) (lf 103365099675684) (lf 175925618933792) (lf 175925618933792)) (node (lf 128108474179749) (lf 1153022669609173012) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490077) (lf 120959030509660) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1253511) (lf 3227993) (lf 1253511) (lf 1253511)) (node (lf 12550774955) (lf 9298239971626505338924) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 855762003921321996) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177901) (lf 738678306127511584) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436088337) (lf 1105948) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688749) (lf 9372026955618059157562) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027432137) (lf 1153030365653811212) (lf 14027432137) (lf 14027432137)) (node (lf 679987) (lf 140750106165284) (lf 679987) (lf 679987))) (node (node (lf 14563877013) (lf 1144040758250029158) (lf 14563877013) (lf 14563877013)) (node (lf 1396180759026647062) (lf 124803965763596) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 68725718491165) (lf 8117450176030667472910) (lf 68725718491165) (lf 68725718491165)) (node (lf 140754603131118) (lf 990895284463304760) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 55528357437477) (lf 17046683676) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311491) (lf 103365904982064) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288199) (lf 8560172037099036901396) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326245) (lf 7969930297422576746566) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 286731) (lf 3473719) (lf 1153049062452035672) (lf 286731)) (node (lf 1368103) (lf 9371864810638310735902) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 12752224355) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608659625) (lf 7231844335302459260950) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13624254603) (lf 3228009) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 9371972905825460846638) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 675616916227932172) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734831) (lf 882808891795603488) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237139) (lf 11677319173) (lf 1237139) (lf 1237139)) (node (lf 434227) (lf 9298185947122674466894) (lf 434227) (lf 434227)) (node (lf 5973254165) (lf 846759202847375374) (lf 5973254165) (lf 5973254165)) (node (lf 16980549861) (lf 8117459196424061763622) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478164982626875768844) (lf 1080958476085461020) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12685107371) (lf 140752723279892) (lf 12685107371) (lf 12685107371)) (node (lf 17248755873) (lf 8117243013746342936596) (lf 17248755873) (lf 17248755873)) (node (lf 3178761) (lf 12752224350) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 9298239963929923944478) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 124807724646468) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 8117396137233185439766) (lf 811051) (lf 811051))) (node (node (lf 918813498284261508) (lf 3359091) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709974640019669132) (lf 125356405981236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 1153018271025725452) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074449) (lf 8117450185926272122912) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 13690830853) (lf 1237015) (lf 1237015)) (node (lf 11363716796102272647188) (lf 126459138850916) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103367511432038389123694614) (lf 8117288046444081840142) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1040507) (lf 1044938479454978096) (lf 1040507) (lf 1040507))) (node (node (lf 10671546511) (lf 1135009369000722460) (lf 10671546511) (lf 10671546511)) (node (lf 140200551866527) (lf 124807187529760) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859747) (lf 1153012774004375572) (lf 1859747) (lf 1859747)) (node (lf 3195157) (lf 140752253845596) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3457359) (lf 1237127) (lf 1237127)) (node (lf 15637815465) (lf 112161729380396) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 140752723771472) (lf 13758980291) (lf 13758980291)) (node (lf 8389533805) (lf 1153035863883120662) (lf 8389533805) (lf 8389533805))) (node (node (lf 7600842263877932630150) (lf 3359103) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015105904807) (lf 8855364999165921312826) (lf 105015105904807) (lf 105015105904807)) (node (lf 1712209) (lf 972881982512627724) (lf 1712209) (lf 1712209)) (node (lf 9445818464107209818288) (lf 1044923081460269088) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2214797333) (lf 14362402902) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 1022407284762116108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549287205854838808) (lf 855785093800067086) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1153060609204256956) (lf 8117504237917893689392) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1335331) (lf 1144031961552699420) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1044959919126413348) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 972880883537870868) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490079) (lf 1153030369411907652) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1253509) (lf 3244383) (lf 1253509) (lf 1253509)) (node (lf 11745452171) (lf 7600869301964008489006) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 639588119208902668) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484301) (lf 1153012774809681952) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456911) (lf 963857190736281630) (lf 11879456911) (lf 11879456911)) (node (lf 7583703081) (lf 113263388508236) (lf 7583703081) (lf 7583703081)) (node (lf 132505178579089) (lf 8560262104693537964044) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 990882084283973668) (lf 2007251) (lf 2007251))) (node (node (lf 7969822190145161576596) (lf 16107233392) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 466985) (lf 1022405085873045518) (lf 466985) (lf 466985)) (node (lf 16980353229) (lf 891790797853736974) (lf 16980353229) (lf 16980353229)) (node (lf 140204243271870) (lf 936853188446388280) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88255274414891845003001860) (lf 8855211861385427648542) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 1022424879364341808) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 1153030366190682132) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440941) (lf 8117540278809540624454) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 140753058463838) (lf 77978150488493595035746308)) (node (lf 96218610196643) (lf 113260301500446) (lf 96218610196643) (lf 96218610196643)) (node (lf 8486466154191170060422) (lf 108864268427334) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 720658410059857942) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1400971) (lf 3359083) (lf 1400971) (lf 1400971)) (node (lf 130304007577765) (lf 9372026949020989390894) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 846764700271378444) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911055) (lf 1044938478381236256) (lf 16040911055) (lf 16040911055))) (node (node (lf 1728659) (lf 1144009971924451374) (lf 1728659) (lf 1728659)) (node (lf 3959840787) (lf 9371981930616901648462) (lf 3959840787) (lf 3959840787)) (node (lf 12544200349672228290580) (lf 7969669057857863204878) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 2023543) (lf 7969822198936891752496) (lf 2023543) (lf 2023543))) (node (node (lf 52229017165839) (lf 963865983540641820) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399665325) (lf 124807187447830) (lf 103916399665325) (lf 103916399665325)) (node (lf 140752254075040) (lf 6789122476433113088020) (lf 140752254075040) (lf 140752254075040)) (node (lf 3293449) (lf 140750643232836) (lf 3293449) (lf 3293449)))) (node (node (node (lf 172037) (lf 3342661) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 6862972516317008347180) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 1022435875822960708) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 891816090379272214) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 3539315) (lf 1171471) (lf 1171471)) (node (lf 11142328842871013457958) (lf 131953475846196) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 114912858300559) (lf 8117396131735627300876) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419347177) (lf 891800693458386976) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118208171548823) (lf 963883575726948357) (lf 118208171548823) (lf 118208171548823)) (node (lf 103915996995733) (lf 139653278580836) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441649815) (lf 1153011674090078222) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065756268) (lf 972881984928546864) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 855771900802154638) (lf 1080976068271767580) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139650796044446) (lf 1022431475360464928) (lf 139650796044446) (lf 139650796044446)) (node (lf 107598678076773038304280644) (lf 792714904586289172) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 107764890976324) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204817) (lf 3260753) (lf 204817) (lf 204817)) (node (lf 3959791659) (lf 9298086849239174463532) (lf 3959791659) (lf 3959791659)) (node (lf 1695947) (lf 140752723837016) (lf 1695947) (lf 1695947)) (node (lf 7315693645) (lf 1153042460952985622) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973581) (lf 3473791) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 8855401027962940342330) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396576851988690042896) (lf 140750240186380) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958563) (lf 6789194542823244169252) (lf 958563) (lf 958563))) (node (node (lf 5972959257) (lf 15301910628) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 103363489062924) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810643) (lf 104466222268430) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 990888681353740336) (lf 2089087) (lf 2089087))) (node (node (lf 11208532131) (lf 1080990361923141660) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 124807187578918) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 140750106034196) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244321) (lf 1153035866970128452) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384593) (lf 3514795) (lf 1384593) (lf 1384593)) (node (lf 26941055131685) (lf 7600896323561772761134) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114897932) (lf 6789068428839538032652) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 7231916398394055458848) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 10604290078) (lf 14026940557) (lf 14026940557)) (node (lf 97318524526737) (lf 117661435084876) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728595) (lf 1153042460281896972) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 8560081975002093977638) (lf 2023603) (lf 2023603))) (node (node (lf 1302667) (lf 16912539772) (lf 1302667) (lf 1302667)) (node (lf 12416614552) (lf 1022424877082640398) (lf 12416614552) (lf 12416614552)) (node (lf 69825364353055) (lf 8117540248023215046670) (lf 69825364353055) (lf 69825364353055)) (node (lf 141304291885296) (lf 140750240546872) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 99517413499043) (lf 8855220868584682405918) (lf 99517413499043) (lf 99517413499043)) (node (lf 47834058006599) (lf 1044959919931719728) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 8117540251321749930004) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408175) (lf 1153049061244076102) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 783718705347707014) (lf 9298122870339612098590) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4899528773) (lf 124809066807384) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110232232) (lf 1153012774138593302) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 42333143965709) (lf 3506539) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460010125) (lf 7600896326860307644468) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 720652912501719052) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 972881983854805024) (lf 16040714415) (lf 16040714415))) (node (node (lf 3557007381) (lf 12080701492) (lf 3557007381) (lf 3557007381)) (node (lf 12550824099) (lf 139651802185806) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 6493974567954688507918) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 1153022671488221232) (lf 7986798679) (lf 7986798679))) (node (node (lf 1288081172622204942) (lf 918833285130780700) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 103916332548268) (lf 1022435872735952918) (lf 103916332548268) (lf 103916332548268)) (node (lf 1859683) (lf 7969714097152671875092) (lf 1859683) (lf 1859683)) (node (lf 3260685) (lf 140750777450566) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1220741) (lf 3260743) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 9371729710346070769708) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 140752723673156) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 140750106050582) (lf 1958091) (lf 1958091))) (node (node (lf 81605370651179753903570950) (lf 3219847) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11142328842320922066958) (lf 139650057355316) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 113813078204559) (lf 936852085981970444) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057660081) (lf 936836689732173856) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963853893275631750) (lf 13825064965) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973625493) (lf 138554572243056) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068102) (lf 6789194530728616263694) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1711436585663037532) (lf 7674728336952530599984) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 2214846489) (lf 963883575726948380) (lf 2214846489) (lf 2214846489)) (node (lf 21475295280) (lf 1044959918857977888) (lf 21475295280) (lf 21475295280)) (node (lf 130307766132933) (lf 7231952420594004721684) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293463) (lf 140751448555600) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598041) (lf 3490133) (lf 598041) (lf 598041)) (node (lf 3959775267) (lf 9371909854331165917228) (lf 3959775267) (lf 3959775267)) (node (lf 1679437) (lf 5460875833932270125068) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 6493992592248802672672) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731789) (lf 117656804573212) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 9371972912422530613306) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178595533) (lf 8560172032700990390284) (lf 132505178595533) (lf 132505178595533)) (node (lf 974931) (lf 855785095276462116) (lf 974931) (lf 974931))) (node (node (lf 12416393367) (lf 15436128358) (lf 12416393367) (lf 12416393367)) (node (lf 7986421799) (lf 1022425976460066828) (lf 7986421799) (lf 7986421799)) (node (lf 1810525) (lf 936853185627815950) (lf 1810525) (lf 1810525)) (node (lf 1720444884832075870) (lf 1153049059767681072) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 12013854883) (lf 16107044892) (lf 12013854883) (lf 12013854883)) (node (lf 5167980613) (lf 1022435873809694758) (lf 5167980613) (lf 5167980613)) (node (lf 108203214782563847118798886) (lf 104463537520660) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195173) (lf 8560280149878373056580) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646761) (lf 3457381) (lf 1646761) (lf 1646761)) (node (lf 11068262641749675245580) (lf 7896125293534955274286) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 112713566560397) (lf 7305577262904345001996) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 1153018272367902752) (lf 7584210991) (lf 7584210991))) (node (node (lf 7674638256168252850316) (lf 1144001175697211422) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132503030833321) (lf 126457528238156) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134419) (lf 5903624714399380570126) (lf 14430134419) (lf 14430134419)) (node (lf 1108019663920054450) (lf 8560118003799113007142) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 102265185779850) (lf 918821190502694940) (lf 102265185779850) (lf 102265185779850)) (node (lf 1414197357163462698) (lf 1044959917650018318) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 14832836817) (lf 1153042460416114702) (lf 14832836817) (lf 14832836817)) (node (lf 3219847) (lf 8117540271112959230008) (lf 3219847) (lf 3219847))) (node (node (lf 125905692598437) (lf 7527109338470707314718) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 103366441852984) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 8560280123490093989908) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309873) (lf 990906273539784784) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 8560280160873489334360) (lf 90119)) (node (lf 8412526037914533249156) (lf 8855355976573503766558) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 1022435875017654328) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960348811304) (lf 6789122477532624715798) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9597722763) (lf 3424615) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511147) (lf 9298086850338686091310) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510062301325) (lf 5903633720499123699724) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735087) (lf 828750298675085344) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220755) (lf 837765197262700590) (lf 1220755) (lf 1220755)) (node (lf 1080961229026295952) (lf 117661569302606) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6241853509) (lf 1153002877996924942) (lf 6241853509) (lf 6241853509)) (node (lf 958565) (lf 140750106181670) (lf 958565) (lf 958565))) (node (node (lf 1279072873855819796) (lf 810742494416699420) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 105016045559979) (lf 1022424877485293588) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248788641) (lf 6789077440436839301140) (lf 17248788641) (lf 17248788641)) (node (lf 3514795) (lf 107764891746372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 126454441230366) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 17181409379) (lf 5973286981) (lf 5973286981)) (node (lf 909411) (lf 1153018271696814102) (lf 909411) (lf 909411))) (node (node (lf 81000834017453136398098436) (lf 3441009) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709976289488486564) (lf 113261777895476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784527) (lf 7231916387398939181068) (lf 52232238784527) (lf 52232238784527)) (node (lf 111225344864161882050265136) (lf 7305793446681575456800) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 810731505810817156) (lf 12483354682) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 131955757547606) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 7305631307199385174030) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 972880885416919088) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521357582479) (lf 963872580610506780) (lf 88521357582479) (lf 88521357582479)) (node (lf 138551150149804) (lf 1022413883174158368) (lf 138551150149804) (lf 138551150149804)) (node (lf 1876195) (lf 1153011674492731412) (lf 1876195) (lf 1876195)) (node (lf 3260687) (lf 140751985410136) (lf 3260687) (lf 3260687)))) (node (node (node (lf 319495) (lf 3457357) (lf 319495) (lf 319495)) (node (lf 12416524453) (lf 102266124582956) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 1022435876628267088) (lf 1663051) (lf 1663051)) (node (lf 1071986468854513834) (lf 8117459187627968741398) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 113811198828687) (lf 3473789) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524477583) (lf 112162668904506) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074416656526) (lf 140750105968652) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9445818464107210014928) (lf 1153040262600785952) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2214797335) (lf 1035945571099918422) (lf 2214797335) (lf 2214797335)) (node (lf 134702859460757) (lf 1022398488668962828) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108003719927611542) (lf 792711606051405838) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664527037) (lf 891809489551409200) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10805829785) (lf 1035945568885194780) (lf 10805829785) (lf 10805829785)) (node (lf 1597507) (lf 124807187562532) (lf 1597507) (lf 1597507)) (node (lf 134706081079461) (lf 104466222317588) (lf 134706081079461) (lf 134706081079461)) (node (lf 3522845) (lf 140752253861980) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1384583) (lf 3277145) (lf 1384583) (lf 1384583)) (node (lf 11611234443) (lf 9372026947921477763116) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140365) (lf 7231763265011608305676) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484325) (lf 846768000148488224) (lf 16980484325) (lf 16980484325))) (node (node (lf 5436219409) (lf 783713205641134110) (lf 5436219409) (lf 5436219409)) (node (lf 7583703087) (lf 138550948364346) (lf 7583703087) (lf 7583703087)) (node (lf 132505178579145) (lf 8117504218126684389388) (lf 132505178579145) (lf 132505178579145)) (node (lf 111830139851395718072385586) (lf 990896382632755236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416458905) (lf 16107044869) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 1044959917515800588) (lf 1515577) (lf 1515577)) (node (lf 1810637) (lf 1153029266276384782) (lf 1810637) (lf 1810637)) (node (lf 1153061708850118846) (lf 103366441812024) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 55528894341157) (lf 1144052852273938460) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 124807187660848) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805324288167) (lf 1153029266679037972) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162407) (lf 8117504250012521594950) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548875) (lf 3522871) (lf 1044956066809102428) (lf 548875)) (node (lf 3154452519) (lf 7896134291938117009438) (lf 3154452519) (lf 3154452519)) (node (lf 127008023109831) (lf 15235268796) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404841) (lf 7305631311597431685142) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1171595) (lf 3260777) (lf 1171595) (lf 1171595)) (node (lf 103915460059277) (lf 126455514972206) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960629901) (lf 1153003977374351372) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194319) (lf 972880884343177248) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 11678031918) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 9371972923417646891086) (lf 3959857203) (lf 3959857203)) (node (lf 7852466197) (lf 855766402102116366) (lf 7852466197) (lf 7852466197)) (node (lf 16980549813) (lf 846777896827027504) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302559) (lf 11543085084) (lf 1302559) (lf 1302559)) (node (lf 12819325107) (lf 1022405086409916438) (lf 12819325107) (lf 12819325107)) (node (lf 17248690337) (lf 675621314274443284) (lf 17248690337) (lf 17248690337)) (node (lf 3211529) (lf 17181425852) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3227973) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 9372026940224896368670) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 127558584090728) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 828744801116946454) (lf 614443) (lf 614443))) (node (node (lf 7527046280383705464964) (lf 3391859) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 9371972909123995729972) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364581849158054887438) (lf 846777894411108364) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 141303419363537) (lf 882793494203629600) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 47830433718291) (lf 13691297868) (lf 47830433718291) (lf 47830433718291)) (node (lf 103916265447603) (lf 131956697071716) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748167) (lf 720654012013346830) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007675) (lf 140750106263600) (lf 1007675) (lf 1007675))) (node (node (lf 12819095703) (lf 927853678659469340) (lf 12819095703) (lf 12819095703)) (node (lf 140200551768223) (lf 124807321747488) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876069) (lf 6789194534027151147028) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 17181409374) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3490127) (lf 1368199) (lf 1368199)) (node (lf 15637881001) (lf 9371864818334892130348) (lf 15637881001) (lf 15637881001)) (node (lf 1679563) (lf 1022438076188426328) (lf 1679563) (lf 1679563)) (node (lf 7584194637) (lf 8117540252421261557782) (lf 7584194637) (lf 7584194637))) (node (node (lf 7600842271574581174406) (lf 3383707) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105904783) (lf 113262180548666) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843434573) (lf 990896381022142476) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464106941382832) (lf 140748226543648) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3825410069) (lf 1135024762902249558) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 1022408384273760268) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384969) (lf 8117396132835138928654) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609204125884) (lf 8560226095687728234544) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 2617548835) (lf 1080989262411497500) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 140752723410980) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 990895282047385620) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522847) (lf 7969930296323065118788) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1384581) (lf 3277151) (lf 1384581) (lf 1384581)) (node (lf 12550758563) (lf 98967723868206) (lf 12550758563) (lf 12550758563)) (node (lf 100344827885064449117683724) (lf 5534689831825006821388) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484269) (lf 6789194540624220913696) (lf 16980484269) (lf 16980484269))) (node (node (lf 14026940559) (lf 1035914784774340638) (lf 14026940559) (lf 14026940559)) (node (lf 7583703057) (lf 9298086866831360507980) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 1153040261258608652) (lf 16174948553) (lf 16174948553)) (node (lf 2007219) (lf 1153042461892509732) (lf 2007219) (lf 2007219))) (node (node (lf 12550660243) (lf 16912449541) (lf 12550660243) (lf 12550660243)) (node (lf 466969) (lf 1022413881966198798) (lf 466969) (lf 466969)) (node (lf 69825364418639) (lf 1153030365788028942) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249067261) (lf 972881985465417784) (lf 17249067261) (lf 17249067261))) (node (node (lf 95119098552483) (lf 94568603549726) (lf 95119098552483) (lf 95119098552483)) (node (lf 1026932878448541828) (lf 1022431476434206768) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805189808295) (lf 8117504222524730900500) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457325) (lf 990900775981645894) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 1138821) (lf 1138821)) (node (lf 127004935774371) (lf 9298086841542593069086) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486466157489772093574) (lf 114361826566224) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1080992019110461608) (lf 8560009908611962896406) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1663115) (lf 3391851) (lf 1663115) (lf 1663115)) (node (lf 103915728511117) (lf 138550143057966) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 855771899526119436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 140750106132512) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 12080021509) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 131955220676686) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063285182484) (lf 8117243010447808053262) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 8523800679) (lf 8117396151526836600880) (lf 8523800679) (lf 8523800679))) (node (node (lf 52228882882575) (lf 1080959575597105180) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021045) (lf 124807321665558) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752254009504) (lf 846764700808249364) (lf 140752254009504) (lf 140752254009504)) (node (lf 3326217) (lf 972886383780364358) (lf 3326217) (lf 3326217)))) (node (node (node (lf 303109) (lf 3162439) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 7895990184446622285868) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 1022438074846249028) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 972880883672088598) (lf 1941707) (lf 1941707))) (node (node (lf 25840603766799) (lf 3252619) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957880799342247591950) (lf 9298239976024551850036) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 131405666967751) (lf 1153022669072302092) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057856721) (lf 1153030366995988512) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118208171532435) (lf 963883579015348302) (lf 118208171532435) (lf 118208171532435)) (node (lf 99517816152213) (lf 131956831289446) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 846767998940528654) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436586065756252) (lf 990896383438061616) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1318945) (lf 13690830876) (lf 1318945) (lf 1318945)) (node (lf 1144019321196232862) (lf 1022435873407041568) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 107598382910851810972958756) (lf 1153018271562596372) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211543) (lf 140750643249220) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335889) (lf 3342673) (lf 335889) (lf 335889)) (node (lf 3154468899) (lf 9371873825534146887724) (lf 3154468899) (lf 3154468899)) (node (lf 13893197963) (lf 140752723869788) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 1044917583902130198) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731791) (lf 3506559) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 117660227125306) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226540187664) (lf 7674728317161321299980) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 958547) (lf 846773497975144484) (lf 958547) (lf 958547))) (node (node (lf 5973155865) (lf 15301640199) (lf 5973155865) (lf 5973155865)) (node (lf 3825623079) (lf 124807187365900) (lf 3825623079) (lf 3825623079)) (node (lf 1810635) (lf 990895281644732430) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902529118) (lf 1153042462697816112) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11476967587) (lf 15435874332) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 124807321796646) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 936853186030469140) (lf 1892455) (lf 1892455)) (node (lf 3277089) (lf 8560262135479863541828) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646737) (lf 3375461) (lf 1646737) (lf 1646737)) (node (lf 24741897609229) (lf 7896044228741662457902) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 846758103201513484) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211047) (lf 7305703374689027883040) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879587985) (lf 10603446279) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 8855464088253328293964) (lf 132503030849709) (lf 132503030849709)) (node (lf 712787) (lf 140746884366348) (lf 712787) (lf 712787)) (node (lf 1859795) (lf 1153018272770555942) (lf 1859795) (lf 1859795))) (node (node (lf 1532063) (lf 17046683653) (lf 1532063) (lf 1532063)) (node (lf 101716906541208) (lf 1022425976594284558) (lf 101716906541208) (lf 101716906541208)) (node (lf 1576329145188270158) (lf 972855591146553358) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3162371) (lf 7969876246530466807864) (lf 3162371) (lf 3162371))) (node (node (lf 125905692565667) (lf 95668115193886) (lf 125905692565667) (lf 125905692565667)) (node (lf 47834057990211) (lf 140749300326448) (lf 47834057990211) (lf 47834057990211)) (node (lf 1908841) (lf 8560262109091584475156) (lf 1908841) (lf 1908841)) (node (lf 3440943) (lf 8117540284307098763344) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 8486529181489698734110) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 120958896332892) (lf 5436416071) (lf 5436416071)) (node (lf 1080992018976014504) (lf 6789194535126662774806) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 42334217805837) (lf 3539307) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884133) (lf 7896044232040197341236) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232238784587) (lf 1153009474932572172) (lf 52232238784587) (lf 52232238784587)) (node (lf 1974385) (lf 990896382364319776) (lf 1974385) (lf 1974385))) (node (node (lf 83417800140907063963435012) (lf 1144013270325116980) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824083) (lf 8486529212276024311894) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 6789122473134578204686) (lf 52232775721031) (lf 52232775721031)) (node (lf 974951) (lf 104466222546992) (lf 974951) (lf 974951))) (node (node (lf 1288081172555022350) (lf 1026919677798285340) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1135011022429913260) (lf 1022438071759241238) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 720657310548230164) (lf 827491) (lf 827491)) (node (lf 3293453) (lf 990906279848018000) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1351813) (lf 3342663) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 98967589650476) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 1022431477910601798) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 990896381693231126) (lf 1958059) (lf 1958059))) (node (node (lf 81605370723237347941498886) (lf 3375485) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524510375) (lf 9372080995515052818484) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532684431) (lf 972880883000999948) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419314385) (lf 8560226086891635212320) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 963857191877664902) (lf 13825064967) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 134702591025317) (lf 139654083887216) (lf 134702591025317) (lf 134702591025317)) (node (lf 972895731106496662) (lf 846773496498749454) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304224719037) (lf 8117450194722365145136) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2214846481) (lf 1080977167783411740) (lf 2214846481) (lf 2214846481)) (node (lf 21475295264) (lf 140752723378208) (lf 21475295264) (lf 21475295264)) (node (lf 130307766132901) (lf 7969822183543728963604) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326231) (lf 990910678028746840) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598057) (lf 3539285) (lf 598057) (lf 598057)) (node (lf 3959775243) (lf 125355869110316) (lf 3959775243) (lf 3959775243)) (node (lf 44535388921869) (lf 5903597691702104670220) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177957) (lf 6789140497428692369440) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 229381) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 126456320278586) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448521) (lf 1153029266142167052) (lf 14027448521) (lf 14027448521)) (node (lf 974899) (lf 7231952429390097743908) (lf 974899) (lf 974899))) (node (node (lf 14563877015) (lf 15435874311) (lf 14563877015) (lf 14563877015)) (node (lf 7986421783) (lf 1022431474018287628) (lf 7986421783) (lf 7986421783)) (node (lf 8389369933) (lf 990896381156360206) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529118) (lf 104466222612536) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013887651) (lf 1135039055815114780) (lf 12013887651) (lf 12013887651)) (node (lf 6778626117) (lf 1044959919260631078) (lf 6778626117) (lf 6778626117)) (node (lf 108203214782563297027211302) (lf 1044939577087557652) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227941) (lf 1153042464039993412) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7379454317793767374980) (lf 3506533) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11068532859376786292772) (lf 8855355985369596788782) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121509793849485) (lf 7674512144379207122956) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735143) (lf 846777895753285664) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 1144001175831429150) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 131955086458956) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728707) (lf 846758103335731214) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 104466222465062) (lf 2007157) (lf 2007157))) (node (node (lf 18143888187405) (lf 927828389891653660) (lf 18143888187405) (lf 18143888187405)) (node (lf 172631513325618) (lf 140752723230734) (lf 172631513325618) (lf 172631513325618)) (node (lf 17248788697) (lf 1044913185855619086) (lf 17248788697) (lf 17248788697)) (node (lf 3227907) (lf 990893079400251448) (lf 3227907) (lf 3227907))) (node (node (lf 125906229469349) (lf 7896044219945569435678) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 124807187726392) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243881) (lf 1153042460818767892) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375413) (lf 1153042464845299792) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 1153042465382170712) (lf 155655)) (node (lf 8412526040113556504708) (lf 112160789856286) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393151171) (lf 1044959920468590648) (lf 118211393151171) (lf 118211393151171)) (node (lf 13282160193960214593576) (lf 846764700942467094) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1155211) (lf 3457383) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 117659421818926) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 846759202713157644) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449731119) (lf 1153022670414479392) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 927837189810274350) (lf 12013707411) (lf 12013707411)) (node (lf 1080961228892078224) (lf 9298122896727891165262) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6241853461) (lf 6493929531958414721038) (lf 6241853461) (lf 6241853461)) (node (lf 7852564533) (lf 990896382766972966) (lf 7852564533) (lf 7852564533))) (node (node (lf 1279072873855819788) (lf 918828887084204060) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 12819341499) (lf 1022431474555158548) (lf 12819341499) (lf 12819341499)) (node (lf 17248755921) (lf 846759203250028564) (lf 17248755921) (lf 17248755921)) (node (lf 3547567) (lf 114361961513040) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3424579) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 9371981904228622581790) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 17181728956) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 846777895082197014) (lf 909387) (lf 909387))) (node (node (lf 112711552868493) (lf 3457393) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 9298086853637220974644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 43435743043599) (lf 7674638245168773726220) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577312605488510795824) (lf 7674728328156437577760) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 98966046916740) (lf 927853682484691020) (lf 98966046916740) (lf 98966046916740)) (node (lf 11363716797751741530148) (lf 138552827412566) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 65427317907479) (lf 7674566188674247294990) (lf 65427317907479) (lf 65427317907479)) (node (lf 139654554501334) (lf 990895283926433840) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 105014166282391) (lf 1080966172666970140) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015911243935) (lf 1022418281220735008) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892579) (lf 6494001592850987663380) (lf 1892579) (lf 1892579)) (node (lf 3424531) (lf 120958896291932) (lf 3424531) (lf 3424531)))) (node (node (node (lf 581639) (lf 3490125) (lf 581639) (lf 581639)) (node (lf 15637749925) (lf 9297996777246626889772) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 124808529166416) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 891795195900248086) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 3506557) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155279) (lf 9371864826031473524794) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074416623758) (lf 882809989965053964) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9445818464107210014896) (lf 990879885260718112) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3825410071) (lf 1080981567373705302) (lf 3825410071) (lf 3825410071)) (node (lf 134702322458773) (lf 1022399588180606988) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 8560081961807954444302) (lf 1777753) (lf 1777753)) (node (lf 139104127525053) (lf 8560181059691454447664) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10805829777) (lf 14362001436) (lf 10805829777) (lf 10805829777)) (node (lf 4765294659) (lf 1022424878559035428) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 882808890990297108) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359007) (lf 17181425758) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1646727) (lf 3342681) (lf 1646727) (lf 1646727)) (node (lf 11745452195) (lf 138550008840236) (lf 11745452195) (lf 11745452195)) (node (lf 59928820162573) (lf 7674485122781442850828) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676941) (lf 855775199403229216) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956877) (lf 918821194462494750) (lf 9731956877) (lf 9731956877)) (node (lf 3288702993) (lf 139650460008506) (lf 3288702993) (lf 3288702993)) (node (lf 16174948557) (lf 936825694615896076) (lf 16174948557) (lf 16174948557)) (node (lf 2023669) (lf 140750240383012) (lf 2023669) (lf 2023669))) (node (node (lf 14563942553) (lf 16107217008) (lf 14563942553) (lf 14563942553)) (node (lf 466997) (lf 140752723214348) (lf 466997) (lf 466997)) (node (lf 2072797) (lf 7969885230639977381902) (lf 2072797) (lf 2072797)) (node (lf 140754603131070) (lf 140750106329144) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 88253503491431971867082756) (lf 6420241643651337650206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 918844288368394372) (lf 103365905178672) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608413863) (lf 8117459186528457113620) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211559) (lf 936857580453101638) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 140752253075548) (lf 286739)) (node (lf 6912598055) (lf 8486430102297896402974) (lf 6912598055) (lf 6912598055)) (node (lf 7896134315035445444742) (lf 107764756799556) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789388489) (lf 7969714098252183502870) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511141) (lf 131953073193006) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132676) (lf 6493974566855176880140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194287) (lf 990895282852692000) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 11678048302) (lf 14161207443) (lf 14161207443)) (node (lf 483379) (lf 126457662455886) (lf 483379) (lf 483379)) (node (lf 6241689621) (lf 7231799294908138962958) (lf 6241689621) (lf 6241689621)) (node (lf 16443547829) (lf 855785096081768496) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022421519) (lf 1135001672419213340) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325099) (lf 1022408384944848918) (lf 12819325099) (lf 12819325099)) (node (lf 140752254075088) (lf 1153003977911222292) (lf 140752254075088) (lf 140752254075088)) (node (lf 3227913) (lf 972885284268736580) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 138549069316126) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 1022425980218163268) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 1153022669743390742) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918828891447050372) (lf 3424627) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1433647) (lf 126455917625396) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 855785093665849356) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419363505) (lf 1153029267484344352) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5838725143) (lf 13691314252) (lf 5838725143) (lf 5838725143)) (node (lf 101716973740197) (lf 9372026978707803340900) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 8560009904213916385294) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 891817191635730480) (lf 2072701) (lf 2072701))) (node (node (lf 12819095695) (lf 963882476215304220) (lf 12819095695) (lf 12819095695)) (node (lf 105015844126878) (lf 1022424878290599968) (lf 105015844126878) (lf 105015844126878)) (node (lf 64328477483045) (lf 846773496901402644) (lf 64328477483045) (lf 64328477483045)) (node (lf 3293461) (lf 140753059151976) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1630343) (lf 3211601) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 7896134299634698403884) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 124809066037336) (lf 13758980235) (lf 13758980235)) (node (lf 7584194605) (lf 972859989193064470) (lf 7584194605) (lf 7584194605))) (node (node (lf 7600842271574514024582) (lf 3408255) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105872015) (lf 9298086856935755857978) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523155985) (lf 104463000649740) (lf 44535523155985) (lf 44535523155985)) (node (lf 9445818463007429755056) (lf 1153049058693939232) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5972893717) (lf 1144031962157006934) (lf 5972893717) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 1022413881831981068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384921) (lf 828740403070435342) (lf 14564384921) (lf 14564384921)) (node (lf 1153060608667254972) (lf 1153035865627951152) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 2885984291) (lf 15301640220) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 1022418281623388198) (lf 14161584323) (lf 14161584323)) (node (lf 8707908163813707907236) (lf 103364025892884) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178785) (lf 8117504248913009967172) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646725) (lf 3318163) (lf 1646725) (lf 1646725)) (node (lf 12550758539) (lf 9297969756748374245422) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947084) (lf 5903624713299868942348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 846773497706709024) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 1080950781048127518) (lf 10805715085) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 9371873843126332932172) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16174948497) (lf 990868890144440332) (lf 16174948497) (lf 16174948497)) (node (lf 2023651) (lf 6789194543922755797030) (lf 2023651) (lf 2023651))) (node (node (lf 1302675) (lf 16912523388) (lf 1302675) (lf 1302675)) (node (lf 101716906541208) (lf 103363623280654) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232641437727) (lf 8117504219226196017166) (lf 52232641437727) (lf 52232641437727)) (node (lf 17249067249) (lf 990896383974932536) (lf 17249067249) (lf 17249067249))) (node (node (lf 99517145063587) (lf 9297933719155262193694) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026932878649892996) (lf 1022435874480783408) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266394310) (lf 936830092662407188) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506477) (lf 1153042464174211142) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 8855401012569777553438) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489704943750) (lf 124808529936464) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855486620552901755048) (lf 1153009475603660822) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 3441003) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 139649654702126) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854107422429315212) (lf 7231844329804901122060) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718415) (lf 891817190561988640) (lf 17114718415) (lf 17114718415))) (node (node (lf 1946329107) (lf 12080685108) (lf 1946329107) (lf 1946329107)) (node (lf 12148170915) (lf 9298239990318203011150) (lf 12148170915) (lf 12148170915)) (node (lf 12544308438262308438036) (lf 8559964868217642598414) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 8523800663) (lf 828759094768107568) (lf 8523800663) (lf 8523800663))) (node (node (lf 1288047087694561294) (lf 11677319196) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 139100906021037) (lf 1022424877619511318) (lf 139100906021037) (lf 139100906021037)) (node (lf 140751985574048) (lf 855771900062990356) (lf 140751985574048) (lf 140751985574048)) (node (lf 3195149) (lf 990900782289879110) (lf 3195149) (lf 3195149)))) (node (node (node (lf 565253) (lf 3211591) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 95669054717996) (lf 7046832169) (lf 7046832169)) (node (lf 14027399365) (lf 124807723860036) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 990895282181603350) (lf 1941675) (lf 1941675))) (node (node (lf 43433863667727) (lf 3449251) (lf 43433863667727) (lf 43433863667727)) (node (lf 11142328842871013457934) (lf 9372026952319524274228) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 114912858267791) (lf 104466222252044) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419347153) (lf 7969930276531855818784) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 711652314142883974) (lf 1080977169192976462) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103916265447589) (lf 138553901154406) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 7305658328797149446158) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436586065690716) (lf 104465416568880) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 18144022470681) (lf 1135019264605519900) (lf 18144022470681) (lf 18144022470681)) (node (lf 139650795946142) (lf 1022438072430329888) (lf 139650795946142) (lf 139650795946142)) (node (lf 107598678076771388835266596) (lf 846777894947979284) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227927) (lf 140750777466950) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598033) (lf 3375445) (lf 598033) (lf 598033)) (node (lf 3959808043) (lf 117659287601196) (lf 3959808043) (lf 3959808043)) (node (lf 1663171) (lf 127558583386206) (lf 1663171) (lf 1663171)) (node (lf 8389501005) (lf 140747555454998) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473615) (lf 3539327) (lf 3288473615) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 8855464078357723643962) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716465226405969936) (lf 8117450174931155845132) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958515) (lf 855780697229885476) (lf 958515) (lf 958515))) (node (node (lf 10268893333) (lf 1135032459349426276) (lf 10268893333) (lf 10268893333)) (node (lf 3825623063) (lf 124807321583628) (lf 3825623063) (lf 3825623063)) (node (lf 1728715) (lf 103363623239694) (lf 1728715) (lf 1728715)) (node (lf 1720444884832141422) (lf 1044931877553291312) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12013838499) (lf 1135033558256893980) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1022424878693253158) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 972881983049498644) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326241) (lf 1153040265016705092) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384601) (lf 3391845) (lf 1384601) (lf 1384601)) (node (lf 26941055082509) (lf 102266258800686) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 855765302456254476) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523751535) (lf 7674638256163890004000) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027071633) (lf 10604306462) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849705) (lf 125358016593996) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761491) (lf 1153049057351761932) (lf 1761491) (lf 1761491)) (node (lf 1859763) (lf 855785095410679846) (lf 1859763) (lf 1859763))) (node (node (lf 1532051) (lf 17046741118) (lf 1532051) (lf 1532051)) (node (lf 12416516248) (lf 1022431474152505358) (lf 12416516248) (lf 12416516248)) (node (lf 1576312102153994270) (lf 1153040261392826382) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3187075) (lf 8117450199120411656248) (lf 3187075) (lf 3187075))) (node (node (lf 125906229436579) (lf 98966650126366) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 140752723509296) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 1153040261795479572) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457327) (lf 8560262142076933308496) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 1035920284480454790) (lf 8855464062964560855070) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286983) (lf 12617277534) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 846773497035620374) (lf 909421) (lf 909421))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 102266661453876) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523139599) (lf 846767998806310924) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129454063665) (lf 104464342827040) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190675) (lf 12482723845) (lf 99516071190675) (lf 99516071190675)) (node (lf 837768498751226002) (lf 125358687682646) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232775720983) (lf 846764700405596174) (lf 52232775720983) (lf 52232775720983)) (node (lf 974935) (lf 882808892869345328) (lf 974935) (lf 974935))) (node (node (lf 10805829783) (lf 1035926877187244060) (lf 10805829783) (lf 10805829783)) (node (lf 138551150198964) (lf 124804636852246) (lf 138551150198964) (lf 138551150198964)) (node (lf 843875) (lf 1153009475469443092) (lf 843875) (lf 843875)) (node (lf 3162383) (lf 140751448539216) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1613957) (lf 3375437) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 9371756731943835041836) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 1022435875957178438) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 104463671738390) (lf 1859787) (lf 1859787))) (node (node (lf 81605370723245044590043142) (lf 3391869) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015240155307) (lf 7600977394952135344186) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071971074416656582) (lf 990895281510514700) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141303419314353) (lf 1153035864554209312) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 963857191810515078) (lf 13825531982) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 134702591025301) (lf 139654889193596) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270019068054) (lf 855780695753490446) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304224653533) (lf 882802290296651824) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2214830105) (lf 13825064988) (lf 2214830105) (lf 2214830105)) (node (lf 21475229728) (lf 1022408385884373028) (lf 21475229728) (lf 21475229728)) (node (lf 134705812644037) (lf 8117396136133673811988) (lf 134705812644037) (lf 134705812644037)) (node (lf 3391773) (lf 118760007254104) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79791760605869320014184452) (lf 3424599) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 126455380754476) (lf 11745468587) (lf 11745468587)) (node (lf 51132458688525) (lf 6493893502061884063756) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980517101) (lf 855774099891585056) (lf 16980517101) (lf 16980517101))) (node (node (lf 5435957261) (lf 1089564) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 131953878499386) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 8117459182130410602508) (lf 16174948559) (lf 16174948559)) (node (lf 811091) (lf 8560118002699601379364) (lf 811091) (lf 811091))) (node (node (lf 10805780629) (lf 1135033558861054054) (lf 10805780629) (lf 10805780629)) (node (lf 1396180759429398566) (lf 1022435872064864268) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 6241755165) (lf 104463134867470) (lf 6241755165) (lf 6241755165)) (node (lf 141304358953151) (lf 882808893406216248) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8338730055520019054755) (lf 1144046255204073500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 140752723427366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 140750240251924) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260709) (lf 140750642462788) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1138699) (lf 3539301) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786292748) (lf 112161863598126) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121510062301381) (lf 7969660049559096819724) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927759) (lf 855785095008026656) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 11543085061) (lf 1543675923) (lf 1543675923)) (node (lf 797232803100295312) (lf 9372026965513663807564) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728659) (lf 855765302590472206) (lf 1728659) (lf 1728659)) (node (lf 8389566565) (lf 891816091453014054) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129505521685) (lf 963857187447488540) (lf 51129505521685) (lf 51129505521685)) (node (lf 172631513325610) (lf 1022405086275698708) (lf 172631513325610) (lf 172631513325610)) (node (lf 14832836769) (lf 140747018584078) (lf 14832836769) (lf 14832836769)) (node (lf 3416479) (lf 8560280143281303289912) (lf 3416479) (lf 3416479))) (node (node (lf 125906229502117) (lf 8855274911780210950174) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848774) (lf 104465953480760) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454227529) (lf 140747421237268) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391797) (lf 140751447769168) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p32550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb3c85650bb8c6a112422890baa15b19142f484c30c8e28f426582e90d4d221638a859f0cee1cac1058757119623443c48781117a22142ed85f50bee2aac2d290bf215a2ae285fc64b0e6e42ce2b089a0a15319dc395824f04c609a451e8a6d05c642a43ab50b18b4a42b638586650b9942ae3958756a1473a8c6ef817d19a51fe613482d8856b085c10585e9147a094417186a7056a132c05984c28bd31694334907e842f18c431c85e9048208ec10b8ab910221fe455d87190e5219cc4d085610eae1cd4797d0a11195204637e86ff0b9a2aaa3fcc217157217a411e807b00e619cc105891b0d2e1a2c34c8691154a2acc5368aaf0c96088c012802d019610443fc8a9f10221d841d589f705ca02dc6a448118d162acc34c8a6d0d2e2a941728d3f1e5e12a479b47f98e3a1ca412b830f06f6129e2cf8811102a1dfc3c187f31106226415d85dd094e18ba3c3c7870ff1085e48d90ab042e2aec34c86910445085e85187192156246c10b8223215a1a6c55250a38e321a4c10b90ad1549085e39585e9047609048538aab0b3a19cc105875d11a2234c3c08783110a1fdc8518a6d042e1a3c5578ab3217e176a851d0ab12360abc85182230d122aca855d0c7156642c43458abb0e5617a41098a6d042a2abc38e86730c7a18c410590b3153e432451e8251215543261cb9082a1671cac3ae88cf0efe204485950c78bd2084c5368215155e1c7411d8241214e2aac2ce8673041642fc85185db218b1fd4861c8b71109428e2f486730c7a18c410590c1147a420c1cb90a2a183094417182b2a14b42942ed50bf8bea17dc8538aaaa17b0fdc2ee50b58b3e19cc31d87571196234446987890f021e0c45088850fee177415982b907e2188c05984c109961a9a855c2e10eba42a684e82b28bd722a444c45e9a152076c0e9802d0052082c8558aaf0bc217ac2f486950d261a445368aa5157618ec31c8631122e42d42b68aa909ee14ec2a686fb0ab2159c2b2871121770f9c2e750b58e321cac33986390c621d7446788d111aa1dfc3c08785102222b440487cb217613cc37584f70b9a2aa455587050b3a1b9418790b4a17742bc55490b3216b2a7c0ba89f7016e04bc0ce50b384ae405a857c91b0a7615140ae812b026e0d8c0ba830f153d42ae38e85d5123642ac8598ab2a15742ac55c85d52152074c34e90b521761bf437f90af155542d68558ab90e5219cc45e8789119642d43ab8abaa16b175448d90b4a17742ac85c8ab8a15f18e431890aea173192c85bc7290e6514a627a8528a16b1a6411050ab8b3e42a40e98673041642ac2ed85f5214e2aac2fb90b51565429e31c8631214d42d62ea891b21671a3c11050ab8ce6220444287890f0223448558ab30d162aec395875d21631a34552868b157642b631d856d1552159c80c47558e561d52855c69d0baa18e431890ad21562aac857c5cd06e6174a855c8a110ea167c339863b0c621c1485550ad914221d42cf86730c7618c437e870b155642ae2fb86490b660f641ee8aa30ad2123c26586a0a153246c84d50a58e564292853c70b0b994296442878111a21d52851ca9f04ae0b9415950a1919a22f284fc8a90fed42763fb88a911a5426e10d8695043d4266026821b0d2a41723c8c89f0f21425e1e5841086a700f411d81d304090d261a486ed06a54256026823d0586086a054c039052a02a2083c109020e1bea849c3150721424637986f90a753b0e8488ec308563ada848c42d08523af2847c03b02c201f2846c5e7086a41c2845c70f069942260e98202a10f0d341a4870f048e1862842c04f07a211242075083847a08ec1524ea59d4a107420d8ea69d4b3ac42118ea4a10310bc218848ea0ff098c322507d88921912734c229046e39a214fc039053e121c0565071809a41c283dc04d047e01f283cc3af0d320eca090c10502c2048283bd061015641d612f866f20e711343225071843e00b4209506f82ca0722836c04f086a01f2767cecf0d3e3afa835c5a70e421bea834c29b20c1419e83080ab0cde0a92832c38702f5418e07781c8a0c300e4054505f91761f6a82ec23b009a074c10f4005809a08f41104001801a0014000805f07f21e2c41ac8b910691f2640888c10f91416e05b819aa0b31994385874aa0af1cac38c875ca0ab10fc03e5053a0a61ce445e8789101e22ac1bd862b0dc9414e310862320a31b941bd904f915e22dc409504d8206049a825c72b06fe40bc3ae50298abe0f74382809d0b3a16dc43c87810fd71fac4219029209318b4238489b908e18bc3c2889aa08f1a6c264504582de05cc017504388ae1042820c8cd101d0e0e395830f0e320e0c81787569f0f3e1465b84631f0d40a632d9028a04b16743838655204940fe1b383bca07b0c541a845cb8b4a172a81dc7b7116a1e8a1bfc72b04a60dfa81cc8d7077e208e3c38822a06f04bc0cc50358e6e188c1bd503389ee40c62298558a0571c643ac50238e5640ac3c488bd204620443bf88cf0eb21d6c368861f0e65408e1be86d7204540be467902d91822042815c72b101e232c1be86dd0eb140a604e8280a04f0c341bd502583ca16da811c37f0c461cca1b9c43b0c350dc61b9807706e1408640e901f919a232a80ec78511a9406e04e8186a03313dc2ac5017861e0dea80ac3d1082d18560388077060d184e309807b0c29) (ReplayFast.packedGroup 6 0x190c31e891b122e0e3c1c590e50fee05d40bb8aa9154a27dc4d0802f09ee06e420385591d12160c25f4301860601cc1804543842e09a4536826d0c7a246c1c7817502ee1dac4fb87230e4204fc5548aaf044604bc1078e18842f085c554854308a617722a1c7db042e2aa42a18abb12361fc42ac817502f205dc4fb89a10ade2a944028769027e161409781b91c1120164fb8aa912360ea41c3813f025e06e47038583098a03a406347f18fb6085c55485431576246c37884ff0ed61d8c1d589f7027e04bc3b68ab90aa60e1c4d085611c6d1f6e10b8aa90a862aec34b85dd954a15bc3ed42178a862aec48d872302ea27dc27b85dd0c76085c34b868b0d321a442ac8aa5156629b45578179019e159455184cd0fe21d9c1c3820f1e091fc634c8a6d0d2e2a9405b87610b02356a2eec4f702ea27dc2a18abb0e461dac3b183a914da177455280b70d0e1dbc3b68ab3216a2ae4172864b0fe21cec2ad8559089a433455147f1917a22fc3c4877f0fe2228c15c86a30416083c2fa85f1155d177627b891b122e114c2ac817902ee156c77390d70c8a4384323873f155e2ae42cf86810e3a1ca439b88bd0f12201444090af07e2177285acab314da246c2d285a70b562aac55782230c26083c2fb8bdc8a871cac3fb8aa50a861a4c346869b155e2acc536871505ca083c85a45438a86437487387f7154a4394554872b1236245c0ba817902ee13dc2ac8ee70ab6159c3228ab90e02191c39c88bd117e1e243bf8881114643bc26484bf0996137c2708ab3018e19dc12a82d505be1a9a877c91712363b9c1c883f1080e10340178aaf0b3e1c5433e85dd0416077c14e83a4a14b198c1d245438fee429229ec5430de214f2876c685056b1cac15a50e7a1ce1be48728aa9063a0c6c379891b122e05d40bc802f080e42442a2854f026d43ae3468644a1d31154228802ea1bb439455490dd21cf1fdc55250e58ae21f6a86ec91b122e05d4229817902ee13dc77385590ab6159c2b28ab915461c0432b90dd21c22abc398c72b0e62438e79790dea1c3103439285f3099212fc16780ed018d437e39587150cfa1d5a86ec72b0d261a345578ab30e2a42a47978730a1b7167c2ee50d985ca1a9a86bc20b041e2abc20687250be5435632b873b8e021cea869c3a90ec94346120823b0b9922562d385ab0439224e3c488930c5d1fce31782b3112a23043f950cf8e7218bc45e88cd1125432e42388730fdd095612a81d3122e08ec100821706a617a448d909ca14b114c552509d812a05dc22b802e8897113c225802e90231bec1eac09507aa044c017425584160954408826304d228f453686770e561fdc3ad909d218122161cb866d0549204612a87f721962a8c3268885147a19dc39582170416429440885e920fe2aac3368ab90dfe415c4658789117a1cc4866c5631341204610590a521962a8c3268255099a221451e86770e5618d482b88cb0f12228445e86a10d4e17d416f82a5072e204455c50cb910a28f412a8217041619bc3fb90a520e522164428254a1930ba435150bf8bee176a852c6770b3616942d38aab155e1c542fb90a49db7430c4684885910a2a8c3fb864f0cee1cac10b891b122e11340bb81791dce191476d88bd21771e2446590569dcf16a42d5802e9db719ac55c87010e6522163278677099a0ba435388a10f12232c82b87f78ae61f6e0ba89f68f071c5c2b687548f0323143bbc8a910890f062b5866b0e9d0d8632784cd0613111c04e846e856b1c643ab4255954a221455785a70cee1cac10b825514da09a438c875711961e2445e87f7056a0b7c1748a3d0f060a94334866d21762aaa15ac217154a221455785a704aa29b413487f70e5619dc38c875711a21e0440488cb0f1222f4450881d06e2086415a820b06c21a8c35385f507823b6c3bb839106121bcc1b187db0bdd1dde53682691db610ac5528aaf0b4e1cac48d8917123224543c183bf01c6017c3c587770f3e3b9c4fb80bf018a35840b8802f074a11443a086449dcf06e44d0481190221cca76dc16d077e26840dc89f68fef191c326864508922a8a3edc91b122e1024206802f155205c409789f68f070e5c85f8ab884ab1c6412a477b8d46100e45f88c11145095617282af056a19dc34e87530e56082c48c89150eae232c46888d30f121e043c1881d114220243fb90c105660ae451e824f0c46095435186a708560364201823303ce1f6c3bd878d06c2017a201ced71dce08f4182877301e219b41cb82aa878308e41198eda856b2a944428aaf0cee1cac10b820b122e246448a82b513ee0e9c53682e50e321d5c46588d111a61e243c08783103a228440487f721820acc15c8a3d0c46096435186a70bea10ac06c80bb0f3e1ddc3c5836100be180455584030bd10d861b68361028a0f0215ac719056942b680f88a0856b221455782b51556114c85650c78cde41fa856c6492152234c3c187f711961e2445e88a10b4e085c8568a3d04c6192439586450cda42ee55c86ff21661cc2856c677042e082c8608a6d059e0ba4353852b8996131215ac885155e114c15a44038c6a169c85d85cd08061b9c2f742b5a15223443c0885f1012169c10582b507e210345548571025e0d8c371852aa15319dc85542b5842e17a451e864f0cee1cac10590a90eae232c46987890f0622843fb82b514da)) (q (ReplayFast.packedGroup 6 0x2ba055c0390155077e2d581de87af16a41eb41278076049a091c03b0245032e02480ca819f012406745f38b4e17ca826c03b209904e602581388277012c09d413f809604fa09ec04b0279033602480cc818f012406340c980920322056c039015902c601c80b0824b00ec0924137809604da094c03b025117362d285cc8ba316942e845f18b4e17c22f7c5a70bdd080601e8200841300f41044205807a0812103c03d040d0fa601f83e887cf00fc1f343ed807e0fb21f5c03f07d50fbe01f83ee8b9f16942e745d38b4a174a8b3c04922cd452e331914a912b013444a51738aca15623bac775002545c6072841d223945be063808f152302443224a6380be04743d5878c9473298c17282e91471298e54882e114c545b654a82e5167545ae20985a907a61bea8b4c4f909f600ba80ecef11e1a0d6470f484d9d2a3d9c1dc8f2c8ebb1cac34184af0eba4074426516781da12cc8b05165a0ba0a9a8b1c4b12085458604880c8a2bf012402682d6942b28542b685731435285650a8b078ae22c1a8aec65503ca09f28adc04f0a7944c634087150eb93e067c083b91d992c8e38a8717164540366b082b11e113bae8068eeb0b623f6222ac02708aa44c28accccd1bb205f474e515782d20dba677c68d08921312640ccef02fe06046404cef9bf205f46774d97992a365c0c18e9c9bd337bc68184a31bd1203e2cf86810e3a083c2ed47338e521cca3c4c789101d431686282b2a2ab1bfc32890b68fdb22a43f650219dc6374c1928f669da31a3426f84c6911340841de480d86160d9c2ce86810e3a083c768835f0bea20342ed88251111454e12b90168e6b1ca439a502784ae409a142c2850c89454634684df0d95428634486c68e671ccc3abd0a10ead212e454884a9d433774668817d1d41453e46488230775438e39490e30e6514b629686faa29b0684837480b901645228a5c039007a0bd412f82a6a2930c2c1b3835ea28f18f43655145a13e2052827d04f0dc944de1138bdc9df3017c89b80a49da300f401f8ed11df616c477c51438d1217c28a0d041103921ee454887aa27f19f42ec478f916a1e3c02f47d790aa070c40d87d6a23b135488e805ea247017c89181e6a27b21e445b88c2a2770b0c10e51398a6606ca3d9c8b90f6544a60b29128915b230445686e4a25b070c89687b68f5722ec3d551378f2e1e3289ac0ff026144ce0ae8136a263104c264512f89de01f2404c8b7101122be45b88af0dc91ffe46087fe90c722d4431479f91721e7a896c8b50fa51e5e45d8796a257059c894c0f500f9449e07b807ca24b017c0f49123a0be1e32890d02d100d447688e878ea23f218c88ec8b510a1446e02482dc8fbb22d43ee511981da01f288bd021077544560b4807ca2271a3c16c511189ee0f4c207510f845e079a886c69708a61dac885c6f10ab11cde32c8736a1a71a6486951098e421a443b250f78e3e43da881c25304b6079a42fc8b710bd117e22f8199153d117e22f91092167159c55c445fa2122ae43328aab0cd62a8c31a83dd08be245c2ac84fd07da3f742af89a09197159c2ac488781f201f240cc8251031202e40588459152221a2f5c62f0bd6205239fc253202d117e42286650cd61d0439f845f119528f627b8aa891972aac55183dd0c6a245c7c883ed09fa1562422c45f22162aec0cc8a9f0c8e18cc3188ab922062314454887b108a232c51e86690cc619bc5558ab31546167437f867721662aa41ee910d0b6618b42fa85f708d62abc2668725154a10342f748cb83322a7c22f9103117a233488747579196203c1c0c72b07021d5a887c80f22162aec0cc837f153d443645e88cd101e442c55d8199153e1cac88683818dba0e02886c8cb221642ac55d50b3917a2334465910b1576226639587170ead117e8858abb221a13dc554871708be42cc55c445fa2162aec0cc8a9f0e56191c332865f0cd619b45558ab3154628f42ce867704a60ba43ab88cb11a6233445487e9113209fc22f862ea21b156c31a8558a217442c3b68ab8a217066454f91098e5a191c18787010e660df4883d0411179441616f82d486f71cb41bd50178e5a405a881c72d0c8e1cda880c07b060d43fe3a586ed072143f67738644a17b167c85e50fb8e2a19f43aa502b8e5640aa87cc0eb019143de0978362a1eb0fdc2ec50f38bee1a8a878c24906f143be04e83dd08e143ae17083bea1cf112424750e5887601f23c8c79100bd43861d48768a1bb179c30c47898f121fa286bc8990c5d433634587629e03198c22990ea917f159c3a682178dd615620ccc199042e3f1c0cc8217070e3eb23f8c7230ec51d6e39487170eb106660ba89f70eb616140cc89a1042e06e474f478589fa00ba3adc19902ee245c093817513ee268410b81b91f863a7c6ed858b0a0e3efa12ac2630cda1fc41c84199842e05d44fb8387134222fc55c876d0ee22aec55981b90e5619dc12a875b119623543c48785103a1f2c0cc82171e020d641de48bf93420e1c0ba89f7042e22fc2c281b91d2122fe4d08387042e15847d3477f8efe22fa85ac4cd0d4d42be13486449c3303142624d5b84d20ea434c8391100b1bcc3b5475b842e1d6a3fbc6830eb51fc637687508fb71a2c3b445dd8e5219641708737077e150e45f88c1103d0c0e346907e84df042c09f42178a862aec10b826f04da) (ReplayFast.packedGroup 6 0xdc01a8da2a4fb1a34262527b82c20d4293ccc3f17b6175c628527781b249d63c688690c0d49ce03c807b06ed498e0399262a4e313dc29f526f82b60dda936c65924d71c0485b52698e122aea933c81b0f7922a638a90df1db622a2932c6f30df214fa931c07106ed498612b82b6a4bf01e41bb5053885e414a92ec2610c89416e0e681e690bb0a4410147c984ae416c3e490168f8b1f1442e525b82c604a292ccf2f0e75495e7978734a4ab03bc058525382b204f2928c0e90199493e3d587b4a49b0efc0c382df012e0aa2925c6930c89492607380b0a48f1c24922c36724870c2c08d8328a48308cc3c8523f8ca6487a91ec30d06f948ee0388304a473046c28b523784160ae291ac6930e4a10342f752338dba1d52918c68520ad48be3808734a45b1c343a5522b8c461ce2914c25f0551489e12f82d8a44b1c3c37d522384be1912910c69907521daa90fc3dd0b6d48760ff83508f0f0e2437d462f870e3a8a15dc0b7088e0aec3c3862ea3231c3c8c8521b8e723cbc3ac51ef8ece1da437991eea433169c90bc7250df5471e34991c6a42b1c3c2e552138bea203a908c71d1669483e3818738a41b1c6459e520b82ae04da904c1ff0b99481e10782b2a40b1c942f852038b3e1c7445750658d0e4192900c5f50be147fe3ca88bca3fb0c3c87b51fb8c860aa28fcc30f06f947de0ae813ca3eb200c37251f3847e08828f8c5f50b9947be31e8390a1fb05e40bb838f21f920463b0875f102241fa8f6c16506ed393e18a834c8fef15cc3fb4d759c9e063c6ba51eb82b204da8f4c1ff23cf19a42e951e5872a1d428f1c69b0c89478627a8510a3bf0e1c1d951dd84c60e428edc3150df54766467877f0e71475e32886ff0e71475604780cea3a7098c84951d1811241828e7c1f3054945ce2269172a39b15942ca51cb918e47263e18186a38f103425f51c5879e0f9a8e1c7210d221d8a8e0c659216d46fe7978754a37b40bc3ac4825904a21428ddcf2f216d216e42d88c6a3730f2c20751b7a16e46d6883837ca36715ac8c151b1848218728d7c241043546b60b0836ea35701e4200854d21ea14f28d4c50b1bfd469e332870b0e913ad67628eb50a42385a8c4c6652311469604680c6a34709141bb4d6b816e35aa867c447219d4686085919f82b604da8cec4e10b2d466e1268616a333093430d519785b20b6c133821ea32b05840925193811a033a7c0cf811eb1435e32990d6a32307fc1a5518f87ba3f728c6c7790f41462e3d9877ca3131c2c2e551878e1619948c2c5670e91460e3358748a303023487c517f811a03228bec10b02f545ee26c8449097d45e634c87f0a2e31a643b4516f8cae1ce289fc2572275232e22988caa2771ce489ad107202d44c607680cca2531a5c3f8510f8c761d8a867c72904ae433a881c24b0c2d43d6085813689f714f429d84fb026d435e1ee85b2a183095c1bd50778496186a833c0eb01994196128888e898318ec26050538796104a81ac6970ec5129e34384a6a053011c8b84ef980623be2813c72920a523363949034918301248b744558036115245dc03920ed22e601c9066916f1c6c87a48b58cb640a2459c72b226122c639690269157010c89a48a98b3e44fa453c04d2275227e1249128913b00d48814897806a443a39bc7290e6d22460ad836e911b19ec860488b810e41922d9c59d0b650476019811c8bb3167c2ec41e9806a07a20f5c03503d5079e01a81e687bf00dc1ef40a38062028a04fc031013d028601880a0814b00c40524131808604c205cc041017102f602080bc8177010405d40bf808202fa108c04504210fee02383fa87fb011c1fe43f9808e0fe21ffc04707fd1d6639587588bb7167c2ed47bf91821efa420c8c1108121de46088768f2b23343ca4881919a22023e3c8cd0f8d20be44f882e8fbf227c3ef479b913e1e6a439c89f11191e9644f87a490a7227c429483b913e20ea009c8b5002520e645a888a905b22d441647b7916a1eda412c8b51071200e41288028f9b20943e647c5904a1f1242dc87310b5211e43988468f9721cc3e547c390e61f0a447c8a921ad21e645488a6879322dc1e44101916e0402400c8b71001216645b885890e322dc43c481b903621c2419c81b106521be40d889090cf206c43348559036215241ec81b107921a6437888e8ff721bc3fd47e190de1f823bcc8bb0ef120ae45d882a8eeb22e43ba4827917221a23f2c8b90fc91b9645986e48f4f22c4372479591561b92317c89d0c5d1e4e44b862e8793209c1e441018f4e040202fc79500bd1e363c9805e8f171e3402f477d8f16017a009c77d00251de63bc8012a2ef0f74329870508e2025c155917583c216da85fc6750b3e42fa3fbc72b0fed0df6396837c8e731ca439c45b58b3a16d22dbc59d0b6d410e0279042a2c7013c8b1516180924582899c04b226543e602490f8a287169c8a14cef89b633ba888c04f2221438634c90e0a13308ec84c509b809a426a054c0f1015143462d290d0a12f013c84b488584c62212137c04b04dd1e0e3418782a11308ec844412180760482846c24121190a7e079829ea0d3021c834421b809a086a10ec04d0439087e026821e844701341114413809e104a20bc04f082d10460278410881f013c2074415809e105280ac04f202908860268220840700f410140af8072))) (q (q (ReplayFast.packedGroup 6 0x4db45bf539b86764bb29ccc24906ed4e5e04280caa72b420c10f51858cda1ba48c285670ea14e4e34f9366a7231ee4098519b8d82466a9c7c88f102a0dea9c6d36118b14e2e039807106f14e2603c807b06f14d6e2c685830e914616374866d26b646129c3c159270b069c0e4538382be04a29c0c37d030a1f0c40b48258a3a20929bfc105024d4df620e878aa6f710dc9b452ed8b4a16ac9765379804602aa9bbc14502614dd6023804317314dce37786f50a7d4dc62d285ab048e08129b7c247054d314e61d850b18a54db65d7850b17694dae17e86caa6d316942d483eaa6cf0ac4177480b8e3a203c107880aa6cb0bec12686c6a6c70d645c652078076481a9b0c5a50b4e4d7e4e789db0bee27529aec8cf205a0df29adc74322814d6660383b917e54ade0b992b6a5db091410252b782de3b9a627cbbd18120ee45fb4b9f9882313c2908b9ea4130bd43635207820a021c77351418c7e1bd42ac50dd902a427c9034d778e161d426b2c73f22820efa69cc70f241134ce21a90dc868f010c1a38d18904b10a425083f9104a134a4aac1db063d172633485ca880b057495b43d382ba14cc5be434787a6011c6b692ed0a6635dc20283471a0a25546b283cb26ae1c3c2e44955868e34140238d6d25da14cc2858d76868f10140238d6d07a6011469c904d068e1c3c69993571aca25546c090dd848243729abc3cb07d510160238d6d25da14cc6bb80451a7201ec2028431085e087c6b280290a1634149798596a5db011c6b693571aee4bb403c842f02763594081850b1a094bb69ab8d77008e35b4976813b02b2055c682850b0a0e35946bd83cb07ce11fc2cb52ed87a600ac0818d050b921c3c1f5850b1ac917261e980451a724bb46a889190a160c946b28d330b920faa9abc0471ada05745bec4330aa10f4e0228d39008e35b45be83d302ba14cc219813b00564bf42f68412a6ab17b410f453788a613121e9c3d31a6205640228d39008e35b45be85370bda4bf49aa4537808a34e40238d6d16fa4d5c0158029021a087c29b807b08254d5e0ac9355826e069c6b043d3808e35b45be93590a6e4d540238d6d16fa4d640228d390bda1bec1e992fd0a6e06d49ab813b1aa201e41dc935b081e165c6a4821909be48ea29bc5370a721bea9acc0451a724d640ed935b24de35429adc3b91a9242546b05359847a08fc6a483b91aa14d5e0ad92ed02760c6408786faa6ab011469c80471ada414c6b2905d211a34cc2e88d8112ab16c44aa5353847e087a9a8c1d304014d3e0789060a69b0c6c1368390a697174c12385caa69305d409b534781d24692358c6bb0d62191298ec3dd26394c863b79320a37f1a0c8df46cf8cbe0e5491646cd8d9e18c436653458cc2139c36248b78b3e22da9a1c30b0e3e1e52892c23322494d060ad813c9103220445e533f80e204da8ddd1bb21554cf639c933ba60622f299cc40d0e4a14ea99bd1bb0ea94cd633585690ea146a67ef91a920114cce22984bea66317dc33a90c8a65f04bc718532da15618a41bd532b85d209f2994c7250bdd432632790c8a64f4c0c45053258c121a243625323838a153c2cb53218d161fc298fc88f0f4d46760e3919ca63b16cc235884710f94c6e3b891b2a63319dc94c5317a2820eea98ac2e907754c4e129837aa62309341bb50e789b2439a987c6f306954c362b0873aa61706e481c90aaa61315849825307862a40f41a5816102454c16325873a90ef21dc4515303a03e42aa856d0ad0ea94c0627b86faa41319a490452c1a5820f9a97fc413081e421492552fd821e043437d52fb810a039c83080ab253a031c97cc4490d364b6a97bc0e90342072224cc4990c6a124297ac48d08fa19123ebc0e30fae134a979c15f02454bc62eb8210a5df19a42e652ed82b608fc1ba507d87d60f9c333907ca5d700c406f877c890316ec24083e8a5d3178c29884128d6b059407490e48d571ad43558644a5cf186c972c65d0c314b8e2be857b0d95131e41e87bc8983130426347fb8d221daa177c78d0ff60bba892c045006a073489282110fca1f643be85ff03d139ae7438e6b1c2d4b8628f8a18a47701dc91d4e6b86b239aa96fc699075a1da296ec6310c76125296dc66f24454b6634f9012a24b00d42fd85f722494b5e0b48376a5ab13dc29d52d3821644ca968c10302451dee325877aa59f10843c752cd80f60c12965c64b0e0642da964c6350c860a92963c66d0e1a1d42962c477090e1912961c44d09294b0626c840ea57f044437d52bd89c2103a95dc1d7040917062e082048f5f08ec10d479d8b86187202dc05b00ae01740f387e10f5e1e7495cc11d0012027a95bc53302754ad60828122a567179c30d52b18b860faa957c47f07cd4ab62bb80bb0f4a21b2955c08701554aa620792a788224a96392853ea5471f943ec47a1810202ec05087970f41493e08e924f02614a86192811d0f5a1e6c3ef80a1001607aa05ec08101794a7e2df83eaa53b021407380c88703407c8208380a537207c40e902d203e0e0294cc72d252e223c40a88d307014a5e36c86e1252b42ac949d02f06f54a4604480f301554a3e12182048ef71dec39c528d848a080a945c30b06ce0c9a872c03f21c94a2621480e322394a1e883873ea50b187c855528381ae035473b528182c20ce41bc527f81c6036468d4da38066) (ReplayFast.packedGroup 6 0x50ac086cdaf0296042470f8be5053e04346d7803300b200a41e985511e42146c29a804725fa043c794877d0b82421c25088350baa0ffa19ec50b0a1e3c942bd8f26853f042470f802b0832511479094411e3e10942118f251e46057429992bd27e904266d78017005604ac0848f21086a510478f908b084a108c7928f231e524fbc737944720da05a414f8d3d096e0cf4208429f884a3c9400b802b08463c8c794843527de39bca23906d28a21ed4974802300522f941ed8ca1053e512c25884b50c8a0a2c089811104024894101544b802e41b421a802b28950f6e04083daa88f06442118f2300ae050c07680f31a7a32840be808107b61f440e143db82fa015c3cb83db01414fbe0b380f727e9422e0848f2128823c7c21a8daf0286010c0198059003a00a4015944725d2513403880d10efa1e3c3d9879927de513c73784b901ee03a46508f231a7a4f5c138820104060c6484553ef8046007400b802917ca50c48b493ef06e951360a180430066016400b802b20da51443dc944d0f2151460b38e6f02d2513e07e8f2902564f9428d908d203951360b38e6f086a038c06a8f231a7a12dca25c54f081d511ea208f1f287f50ac6d7433d8bce4072084cdaf00560424a1f8f24821351146d7812b00522f9422094411e3e5124a23820504060cf480e909b0c3a198c08454498256007400b802901a201f40b48167203a39bc10d80d52851511e2d683c70286010c095803300b200a43be805f106a20cc1ef845b288e512410f83772039512622085d507fa146c2a85447888204ac0388169203a087c10d8f1d0baa182416783fb1a7a126c25184f11e45511620d94411e3d510e2928f28898f131c1fe433d86321104011801d002e00a4a18833d0c3245a490b544180564ac2a1cd2b11e3d4fe621d943c80b301641b58f0c867f059c25c4109a5c6143c79341078bc20874347861a80b308940158371063201640848daf067e0d449588106867f04246d7805906e20894015870f286e041a084c05906e20c64112802917ca042419f93f90df64fee77885e5043d01661b88225005200ac79582331daa0cec6d78059040650e479294410cde4feaa20c37100523cac1198ed5044a08b4778821b21360cec6d78059040650e4792825f055200ac5f285071e4e4bd49fdc50b07da3c7a699c1a125f501661128f2b06e208cc76a833b1b5e0164083cf1f0a164b5c79240599e5608cc76a837103fe08941bb8029020e0894795822d1de2087c2ea8371021608cc76a833b1b5e0c847908e1f00ba016402a80fd005601e4038816902ca0f9c7928e6f08b614846998ca102fa04743d487ad106a1e6c9fd83fc9a67008c83045ed8bce087a083c22500522f94a1c8f251a66041c6d7837106320d44a208f2b045a3bc410f85ed02261beaa20c02b287f4ac4a1ec50b1e3d4d5628f8f28820f08940148be502c2041c1ba93f926aa3bc2699cd3306e150ee10d8ef09a671bac3738be527de1c3c76a822704663bc46998f2aa873089496b543788760faaa1ac435082550ce24580aaa86305a42208550a85f007400b8437224d50b607780aaa857142c7925429a82234f2a13c0c91a79043e087802925fa4fbc2e05425843e3bc2a11c18f2843042c70f541f8a160f9c78f541d879610bc1f3541b81be118c05053d38e464f4aa0cc41d07f1505e126807ca82b067c09e54138102034c05d5411859e3c72a07c433081d50365f2818d031e4bec69e540b821604eaa04c08501ce02aaa03c52507f150162c38f2ca8074a741d3939691fb091c83648fb91fa23ec03e54018d2e1da29ffc58b1e594ff61268378a7f7003405053f98456089c786833b1da94fde04388b8a79704149e552cf808e4b3a9fac017003a01f20ebc1d7063d4fce00a801b00f94fc60838122a7df0cf419786faa7db107425084d2a5731e5c95c53eb915a220c86d53e989160f9a9f3c24d0c310cc60928331067e1bea9f2c19126ed4f8e34985f0a32b0ce48ca53e186720482044c089011619129efc4a5032602ea958c43b25614d4611d9350a7bb128c05d53db80e601ec056802707cd4f660d791a4a7af020423180a2a6d7198c9b553d581ce418225cc03901de01f2259c4b3097219129e9c6970ed54ee62608449097e4b7434d93b8a7a3094c1c051178e320d9c88b90aaa58f0e6496344bb879e0fb2164c4bb097a1912160c2c1059219129e7c52102614ace13b80a2850701dc03c92b284f709ec31182828f3b10ec3ce53cd805a0812920c0350292010c2169240a797058c09153c9844e07340f5408f811e0b04065505581f241529e3c437255d4f16386870b04094f0e15282ab01e202aa9e0c08d1dcd4eb69d68bfca77f03545bb4b7f96fe053c5da40a588c6037c05253a98b4e0f7457e91378bee2bea5e5d3a91872108c6244bbf977e44dc5e553bd8d7e184a5c4c15302962e229ddc0e72773021406353b7807a00e415553b597fa0ee45f2528f8b4a16ac94753b382460d329d8c43907d54b460ab92d0a75f0eb43b553ad97060c945e2525f8b4e1694126925f0c3120961e38824a7571214055527b86e249ec1bb4bbf846608b45df53a98856109c6185123839a448a9d3c16125694e9606d80e316b94e8e3c7878b0f324ae63d592b8a74300cc01b8b84a73f2d540be8b82a73b006c03080aaa6db)) (q (ReplayFast.packedGroup 6 0x134a165c0011e4a36bc01182cb194203bc23c42cb86463c84217810f1c3e010c0418f2b00023c9421681091b5e00cc02c802b06ba3c340b293f501a203a43c58d3d0f2e0b2a1aecf21085e10b4019805900562f9c5f1850d0a02507c1f585ad06ba141c791847f1e4d0d7602180df0f1a21a4301860706ae0d641ae867527d50c8e6d780831e5604240008f251c3e010c08783f3085a00cc02c80291df216fc65083231a7a0dbc79184a301b20ffc41e805e86df008c24443238052020c7958ef9021e0004792842d021236bc07e8a63203a0c8c78e836f03520c8494e811d09361ea441a83fe94c700a4a08821a8b7f00a40418f2b1df2043c70f80011e4a04246d78a63043616fc06994288b7f010c1f9842d00660164011877d106a1ecc1ff88ab093606342df942694c7043c70f804301063cac0008f25085a04246d7803300b203f480e8323285e0dbc791832101be298a77cc5d50bae50922dfc1951e510fce0198059005601d406880ef01d24b3c6508d3d0f320b2ea0f808108b60282087ce1f0086020c79580011e4a10b40848daf00660164014810f1e4214841f98e6f0b7e3c7c16580d101de03a407b92cf0efa328469e8f230f4620d425180bd07fe0abc2eb943a8b7f0004a1f42cb9b5e008c1658f23091232840c185831e4d122624180aa8597020c79580011e4a04246d780231df20b2c6508479a86616fa165c0011e4a01e46d7802900562f940c18f270646507c84d821b1e3a11e424482cb0c893be6021842d00b2008c2838f272866328497587b3115622e60c681c887e73c94011817d02fe0dd41f98ca11e4e110c03a9432821f00047928daf021e10bca1e43f3805605f40bf8ca109623c9a087ce1f07e6043c794818d003a005c0c881951cde34f478e80e9234a0b3c191807c87e7020c79580011e4a04243de88671e52147c1f945bf8a0e3c9a1f9c42d0a95043e70f80011e4a042407e93550261000608480831e5636bc019805901fa00a40158be5000239bc0878f210866501479180e308560fcc085817d1c3e3284021940d0efa1e7c3d981310a36103c24d85bf04360abc05f8d3d018a4bea2dfd01d02d215421f9c0831e565014791842b000239bc0848daf284200cc02c8f2901c6010c0c883db8f2209e63ea81c2821f50840878f23087a51240008e6f021e3c8c0118daf04f20dd60be817f19423c9c14fc0f3275509e6023805901063cac21081091b5e00cc3c887ad01fa0474190836722ae3c32087c04700b2020c7958421021236bc01980011cde038c3be87b3259e1f4c0858e1f021e06e4a2188aa821f39bc0e1810d83223ca2000cf29021a3c840858e1f0086020c795810f1e4610ac0b381091b5e00cc02c8be50a4a128400084391e3e0f1c1fc8835107a1df497587bd01b232844558d3d031a4bea000c4a10a4a010c02c801d002e12e403e8ca101a203a497580011a7a1e7c0ca93dc821b042c70f804301063cac0878f230856059c0848059003a005c21984b900fa328406880e925d634f43cf80811e52065425280ba821336bc0a0814b0286053c0a68e6f1c3e3c94786810d02123c7a087c43d27dd04360158be50872422c97e83eb0e1e0dd2084c50f021d020e6d7801d010604240a5814f1cde22e4792410981060a7c0848ed51b5e007400b82791e4a110445c8e6f021a01f42a880d101ce146c69e9423225a22aca10410d803a22e47378441021a00cc02c80fd005205740b48e1f1e1a0c9408e87a90f5a1e7c3d9944f1e423c7480e944904361e4415782cf1a7a508c05f83f3115509e60418daf005609e2191c15902ca407213cc50b0a0e3c7c793843b27d1020e650810d053e042476a8daf0066016407e802b17ce2f8c5f283db1e4a053c285850d0a0e140478f8f2708760fac1f385bf08b611fc79180df08521e443c5878f1df21eb43cb885104f209d408e80a10646020c08981110df61c4c98f84d70cf2134a1edc29f02123b546d7802b08820f6c793850f1e3e4a7c1f583e70b5a116c220829f02123b546d7805901fa2f949128e1f02864a440b381691cde3c3406d92a0a5232f9422092250046007400b80290aa245a495f810900521bcc3928351043e455c80e522582ba4bf4845c5350aa10f6ea108143006603f42bf8e6f01b60f6c08e8321064a3c34843c16927f90f6e021844100b203f401587a90f5a1ecc3c883db28a23c8420d841d1e3e4abc79143db8afe39bc2a8851b055b4f94794429f82123b546d7811902360f6c8438ca103063c9c08581130222387c156829f008600cc02c802900562f94285941f1e3e11fc1f58f230b5a16fc06f84290df61e2c82f93c927f5421e011801d01de02ac45c8f250a16141c78f848b1e4d22e6220833e87b70464019805901fa008c0158e6f02fa05fc6508f2702160f6c70f8043053e50342588f2527d23c7c45c8f2308461e443dc93770a3650c42be884c917303cc2429291117112c6285941f09163c7a1edc0d101c64aac2428f22855b15fc79242a3854618dc156429f88824fe479241099b5e0424737802b25623c7c285850f1e4a043e2bf8f26821b00a414f4109805650e46d781091c3e007400b810f021a3c8c21f807d02ba50aa14fc047008a3c842f68ef0821b042470f8daf01c6142c792815d08820432087cdaf00ea01c4068833d1e46) (q (ReplayFast.packedGroup 6 0x51f408390d103be07c4a3582d3281a0c1c07c92dca8d74f548bf80ed25b94346332870b21324344a3f41078d2a199438585a528d6041ca40803f05a6012437d810d02f21e12a41c5a50c8a114c226845908ae43e41f393510ba543e616a90f905b944ce9a885e50b99424684891330a8952063858665040241dca0290a6a8ff186c853547d87ce4d2e9a5861b0b95041e9a88107214d0806a35807b087608042e6547b8c9e09faa3ac2630cd21fec34c92210dce51d416a905d28f343442e6947786e6174aa3ac669051e17342e99473887641daa38c377069d51be03b823f02460d3a0fec1fd20ba0b5416e946d81d60c1aa35c5d3269608023adc5710eb533be330868d089233bc25f93d526ae124a70cc69b1c3151a6224866119de4f5424a53b3810e02ba81ec3152766041481e928d06994ece18a9307040601dc12293b2a8cf198c365530f8dce4c3a8e7c261239d51961349092a8c71a0417290c4a8c3040c09c545f8e32407c82090ab0c52405aa2ec44d0cc243f2a2dd155117a410480f86ff0ca246dc80b86dd0c5242aaa2cc2df0d99515e22990fca11719ec845545588b200baa29c4fd08ae1562863c44d218d514601e806d007601ac1bb8348a89f49ec1a5544d83e6077aa25c661089a45cca24c6f50c89511e0da8590a88b198ca21c2630549431610790c5101d4e3e396938ea8731924a1c87892625510633b82e9222d50fe170825122b950f61b38f5ca877095c89a9154a8730794129932aa86f42dc45e90410e32405c31491baa85f097c3318644a1e70b9487943038cc6114c181419b8d0a15cc05b819b0ea950ae27b9172917f159c3a78635117d50a60128261278543fe336826321fd44be276912e901f17dc4075313861a4c4a15dc6870575476632591d88663058419852c188624b02944c153251145ae027916aa6ab10a49aa52fd883e4bf28f0c70123c144b6325912ca117192c84547cd8ae21f32905c10324154a5e3129296a84f19dc15a51278096449a80ec56920394ace06e92b2a7bb03649ee53df81b24f7a083c241020d4f3e0a493cea7af03649eb53658cc64d923d0c0d30f411ad612686b4a5e308b497852e788824b9a1e4c5a107915036078940ca7fb05749fe4481887e12022efc4350bbd170612385c0a807039ca01479d848e1e722f6c2410bd94fa621c93e8a84b1c8c910505b844e416a45bc67f116d4c9632e9324817b034c05e485d84862172941c0d9250549fe072927e9157050c45548a7847a229a9f7c0e727dd4f5604293d4868f01041a35357885e4d5a9cbc0e7272d1fee39087faa3d31c3c8f451b9885e46e28b1c43122c542660e99098a12f10bc84b5089807a4222a11c2e5283d353e0c781911a9d453e172914f259547668ec82b4a53f0c6494f542182fa36da23dd2db08f60a9aa0fd3171161506617a9228a52b06e41de522d873248b230fc61f0c464a52a08c44d203144561249114a81b090c1488306a80b090c10053ff849618729fec53502750d7e456880706bd4fee1f3837507d54fe607980b0a7eb10f42a853ef810a4a749f5c69b018d4f8e34d91a4a42b080490a8202952308b42d881cd03d1023e07580cb011e2a429d5c63509894e26124923b06ed4d5625284d2a63f198c36452fd8a3a152a975c0f10b7d4ba607591a4a58b18f432184c8a57f03cc24292aaa57b18c431e82a4a55f03b4065505584964152950c095012619122efc5df096a104294fc317005d1ebe0e987aea52305dc017512782b2449a3b2c699075a1d92912c2c101d623028f0c55d23c1455e223846aa25b0ba48e0909b88061a9a845c2e50d4542162188410a06f1a643b186ef0c890b6e0af81c885a70b6c31e82d2856f19ec15b501d889a19ac2ac8f2b8dd61d426bbc6651aed3c364678ef9a05a47e23e6d0370f9a235c82b4be78ae22f9a778c4ff0ab1298e0fa81de8923124424a866726ad066e531819a9bb703a48bf4be7a05640dc531c7cb11a920f60af92b48fbf009c015817a8c0f03bc2dfc08720c1143666781831bb5140612b83828963108c1e384a1280d04262609053283a421434984c480b30f9ca0e83cd097d0006a108059000201ec28d8077021215447924489881e4f8c209410d82264afa084d35500b1028604080a080b301640868e6f0b1a3cb2050c0d3014101660868e6f1e4601640a4810886eb199c2e6405980b204146d7433d878e5062156c4a12831016601980430002016401582ad0fbe0cf41f987911e3e10ac7958241048e09347788ed51e1a073419281eb0b5a50da19ec10d1cde2f9406f80d9194234cc69e42ad8f7222ac0c6810d1cde0004087c07700e60722086c04300b203f40158145022604440828daf0066043479180e3021e1e443dc82ac821b04146d7814501fa008c086837526ee1ecc3e7833d1e3e000403d802b07ce120c65080db038511e696280aa87e700dc2118790859710cc03e410f883210ac20e8f2b1e422f9421184291e3e3c9494f92e90df504269ff8f24800304140858000810710c425b840e800300047928daf287a043c70f80831e56000479281091b5e4d541658e6f085a11e49aa804307e511e6021803300b203f421b8f2301c61e443d6811d06ce0c849c48f0c87e7141c793842d0066016401584b11942036c1b7c79106bb21942a5432388b6) (ReplayFast.packedGroup 6 0x3d7e1338f298432077a792c499085e124278bc03d00720a8a789c4c5088a223a501c45d0d4d27be000876d0ede2b944f08a95145e45b46948257103e40b480b49ab8742280c4f789aa9a7f064c69f4f0f8cde159422691732892044c132817a9def432435385f5099617449fd84390b21138e27183ea9d1f47a469c843b07cd2be6326864915f13a1626c8e6f88921252716d02d0e7d387e387921c9c2319848394dbb8f7e061a6d6c1931cfd0006000876f1aaf1dc459f4d4f8e4a450a69dd38b20dd34ae3e181889a5306e41df4d23813a196c13f4d1f80ee01c417f4d1da93a07cc84e90fc815b03c40564d0b9b9a32fc0be8e8e9a133284737817d1b5d041e32d888e815f092417f4001820e1db400080af075245b267dcd23032a382a55ace0f032a34a2558cd1f1c0e06547484a6f83063a3a4cccf770a0e143c7ba47ff8e121ffa057c0af1cbe26649bf800105be1a6491382630eda0dc409f8c011562502497a949913c126663b680af1cbe04fc1b8800114de26649bf811b1b7129be55a82e514dd26664ee82e5133100063b680af00020ea472f813f06e233ec9bf8d5b052a2ac267dc0af00020ea472f876d1a7532566958e11032a3b1a4c1c9831c72064c68549838322063c6ab42938526260a4ebcdbb0a0a36f24c1ce851c0a065468e42939a9e38b40c98d088003275c3b080af070e0e344c1945100024e2491d92b506920d340fc81f305261ba4182907f00c2427251ccd831b3a065467d498f993631740ca8c8480030e1c1d5876d145e263c0008e1e93f34bd4955498393ae0e1c1d5876d06e204fc9bf8983247651dc73e813f06e236dc4fc89e093074dfc3b6813f06e23bdc9bf813f06e236b44fc89831472042c64a49f9823606e44fc4ef79cda162c2c28f1293af275c0574ab1995e3c3c4f049d79cbe1db49bf8d3b06e204fc6dc87fb000a3bdc4eb811b14de083c55849d79332083c4eb4f0f9b7252640be85851cfd397e1c991d29a770dc409f8f0e947328e48cf81371e2e01c40c991a51a7528e664a8a3924c64f6270fcf290322064c70f8d3d026e01c49ec4ca38cf242d252cce791c06065468d4a39994606440c98d06827f0d9c55c40af8eda02bc09f8d5b147104fe057876d027e0ea41d58a5913c1387626c84c499473c5c6a2919f031e388a64acf170322387252cc301145e27be0dc898f9cde16147938e6f0b1620f4a4a8f24827f02bc6ad80af06023c72057c76d074a0e1c1c58ca30afa16143fd81fd02ea05e40bb8565015e3d7c51c869924420b54391813f20ba27bc4c781b91d3e3a6c72f8c951c1209dc28f8a58931f263c17489dc93df28ac17489ee9ebf328c0bb817902ea1db41d28387071607f42be90d11e6e3ccc7af92210e4604fc71081910a3e286a7afcf371ebe4f4c1378e21032228ba0fec7fb062a0c0430a869924424ad437381fc99470e2c1c3876d02ea05e48868f7b194628e434c922105b21c8c8bf807500e203a4076947f8aa216427bdc3010d32488487c8723047a3deca3f4ca3870e44340bc817507161db48688f371ebe1a646514f5f819e34fc0c98a2e83fb4e641a781fd2901328e86882d91e6a4f54651818113c1041e0838f5f0ee552962cf871d041e0d7aa51d23b28ed3d7e7af94a18ace4b1a78ac70516653c4e78a8f130a0e36b27afc56726fe0e5ca4583711aee514c7af549f811202aaa4ed3c3010e0aaa7afcf5f1ec5526e2b285550ce243f2083c1070ee5525e2248e18879b0f3432253b181e202c2853c6311ec318ec24741078ace041a78fc3cd07d9041e0838f1f292e185485383150e1a05dc983812304860ddc1a64f5f9b6e143c2838f5f27623d82853d48b0c2a43c40ba812928fa3d8c6db90a71cf940f633590e69e3f159ca4b949d0e1a40f499a802d00520fb498381e114d23c7c4ef8b2f116a2bfa78fc2e929363c7c79381230a0a058c792549da6fe29a4a4d82e9156e277c1b8948b023636daa4dcf271b5e143c2838f1f1e4a10e4a2983eaa92f1d0c1ca9497070e278c30a812921e2522ca4ccf6f1b7205fc2838e7f0b163db2a4bc38714d22cf49bf82e921a23cd46d890a782fe278a083c107214e1dcaa4ac5071b5d524e1e683e6a9230e9ca3250d19ce2161441e90d0820f041c1ca877290ab017c42a84d2a91f157c04e8ca8820f05d408383a48b9b17342e8842f0796199c1f3548d80ea456603c81c8a1a33cd46d88e710a0e162c7994d97a2b2365c0bf818118ed041e1c381068fff046c0dc8329077a1ffc40f410786e2522c86882690e8619943858106a1a30edc1808f0f15272a4c8688a64a9170d9c55d5489809e102c017548780f61542a42c20b2209520e07985bea903422416a82dd048651b27a3c2d505a61a6c8bf4d479a8e12a47a3547fa8fa0c1c07c8590a8fb1854a3bc0f503913dee30a8f7b0aa151ae125830695270ba41708a92a89351242ac5101812a021c24a4f7b80ea44027bbcf7b1b7e142c7bb540d809601240d95133a83a172c21a934aa1a30b9451d50a78ace35da083c1070de2232c0bc8201290643e403a807b22660c1c064919684031bc431d8558820f09a41cb83950cca1c2c2d2810700ea01ec1008307004a0c6c37d85570c8a1a6c34a80c905a64264a3b90a6820f09a41cb83950cca1c2c2d294830d361a541c486fb09fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2114845880f0bea34e456c41fda13e22343fa820f15b9070694a89a8827f04fc15c864b038249ac4648823118e1f0c462909f0ff60d943978367056623cc48789190d3209a46ad922102ea0e941c486e70e4607f413782d520ba0d3c08a92b5030a058c1dc81b91e663cdc9708e20923328dc0ba82e91a5227d2487c98d1342265c174817504d248844c081fd0e463cdc868826f03223882479c55d0ac226d44cb91730de24882159c7fb05ca0acc694817513da096451241c19cbe098c3fd864b0e020d9c1b5836d08be26840ba856113ee1ce40dc88c51192427c4228879104607041df8a6d05be1a64910922705aa1bbc97d9164857304fc3af87610572192c93588c9104623141d583a906ce24644798a3713ea0ba41df81b9132d23ce1d4830107560b943978387121e34a45f28f2713ee23dc479855329361c3c8ed49198c9649ac4628561132e243e84f82b30fea263215cc3ab07521d8409f83650c961c041b382b90e722314463887b0f862464486890f13ea29b418a8393232205e40bb8a89132e3b9c0dc90c7030a29fc08a83dd22ea0d2248cc64b0e72232441188c510f2211484f82e50cf61dec35384cb0bea19ec17283ab071a05e40bb838721b634a44fb88f711e646447738a21218e203c5038a25099a2d8448c8a12a1b7132c2fa867b13424d848c890c7139e26d440784cd13aa48dc4df4919816614da15cc55b0aba15841c391d313690ace4ea898d04b3083c44641c1922a246432582e50cf6422c353842b1a520efc0e0877d0ff61e7c557871d041e0acc86d82b904b24f7209fc13f0c9649ac46488230e0205d4921921d252a27b2921d21d131904fe96d8e5f06e21fec131864b24d6231446188c9108a2004411813f24861a649108d5b02ea1c4c391947504de3dc41dd83bd1c520b7c0c882d51442289410590bea4871c045369243132d4b6e1d483ab0c9649ac4648823027e27d494a8996a4d3074c10e52378a6e02cc5b049058e464b52481d1730dea1134337876128924b6c130890512061e141d7521da382150c98a51d384c619bc226917328921be43b08390a09f19a42e74f159192208c09f4ef79dee16142c08eba9def3fec2c68ec69d3b0ee474e4d658cce172a6abc033006e145a5b0c6910e4248dc2f8413f85ca0eea000c13f1aae00024f7c1f507d509ae33c86a2800304fc0008ae704d649a455d89e3023627ba410c59f104127be55d830d29162d82135c13f167a09ac59f866b0ad60004573870d258e278c534945313de50ac59484f5089a0ba4129864f12ee25e439f8d65209e20540da81b91e2a1fb443c8a3104fa3dd40f082671dee19cca24504fa8562ca4174864f12ee25e439f8d65209e20540da81b90b3a189443c8a3116663dd40fb8ef693df29a417489e306022ffc4f2c3b11e6909ae4f28567027e09ac55d89e302362c0c2af948b06e227ba4f2c26b027e2af44f2811b00022b9c186870906ce2d8619487fd0fdf41048fc426ba43a159c09f921d1606278c2af800115ce25dc4bc92c714d2094c1748d23013a1fbc78791d3108e1d0418093b106c22d8458d9453119642d427f826b04ce00ba90ec13f0ee5484e2669156a403114c70c504f8e5a0c3c39f871f209d474e9d98ca8a20b1c948b150c3849a34e277cc6791df142d634d84530c893a2e745817d1b8d41ce01181229ef7068c0e44f778d3612fa7bad45320893c3e79393b1197d3be626686a09c3b4c5c9894bff84a61cfc174881520821fb440e947b03020efa523d02d13ae22b24f7d37f1b7d16ce1d88f5c873b07fc747802727850d7e0d782d6827f00043b6876f0b660d7c4f7839d15ca2cec55c8371027e508ca1e83ad152927be59d8a6705d22b94129864f0e7e205482087ed103a09f41dd81e106ca27bc54a8699075a1dac1d0930e93df427c446820f166e1a4439087f58cf6427c43c888d1c3a43221afc5b30ede1db400087f515ca0d7c59d48218e3622ba1afcab9061a1c243968371027e508c54a869904be0eb43fd876b17fe2cdc3898723164e13d4901835f1042082c88283ba8feb1dbc3b689ef16761cb418787f50d32097c1d687fb0ed62cdc70a87130e46167c33a8b31164e1c1432485f709ea480c45688a511061a8ca4285da8feb2cec4b78973152a45b412b867b0fea2cdc34887211df234e42fa9017102a427c43c82b30d46082c3268a470f0a2c0277cc67b04ae2cc43249017102a427c43c82b30d46387610592008feb19ec107946305662cc43fa8d392186484a70ad1e91a7251cc23d4785a2e605cc0b78784948f0c5c5234af9849e223a3ffc697135516ce00085b30eda2b9455c830d157228bc09f87ff13c1275e3159016903f10e41f345b38b660b7c3b6800113de28bc4f081b9077e3be440f49999332275c7bb4ae19d9634bc0ca8e14948f0984a2649ef8eda2b924d5c4491c3911ee12f83cd0cde097c2d291e903fe11ea1e6c5a50cd247a41e68e8e8b671db451789ef0ede1db400085b313562cec3b691f920822784533881d03720ba41df49ab8ede1db45238ae105d226aa2d9c7df0d320abc1388f0f1d1e2b9459d89e116022cc457c81b90abe0c3c38283dd23f220544098817208221ec3bb88090f8620742db85b3030e06141df85f50d3e17dc04d811922ae2cdc8928b190e4217bc20690f7164d) (ReplayFast.packedGroup 6 0x1b1a8e4d1c9102d530e39286950be14fd62c993f50b29530627385948a0315842ae89b288971a1428043e38cce112c1f1802ea84b13dc3929217284a14eaa5fc0b70ae6357a1f1c3e3091d44d689a926aa27f158489f54bd84c60bfaa5dc69b219d485e2d39216a6531a5499454818dce14fa99ec569042f085c3a4510786f6441c39c52858d125202310d2850c42189499e54b98aba4762a5bd4890be552d63258738a96709248475307862a0d440829306a3ff16748ff91d6a963101c1eb54af812e11baa12c3170816411290bc4f7242d0dce8f48e8f1a7207fc1b9802700e6092ca1254ad84a60e0aa55c02902f5103627b840c9e5f3cbc3c154a98ac24762915d02d0efe48ac1bd54a78ac20b62a40c65d2901526e341933aa3b319dc8ec549984ae51d2083c447020d1036392840d26724b4c2a252858e5222b445788cf11864a12677c4db19dd5166043942ca37b02741ee865510f61ddc3f690d708e6348c2fa84cb28b10dfe1bf85712379525e950817aa92b4d74855548581660b72a40c6090d8d51d63438447112551ce9438736a8d318f415445cb8cba172aa31c663054d4a169428738a8ab514ca2a8558a8c3198c154544d8c92223aa23c6e90b4a42241a5543d8aba45baa17d41d0a79509605582a2a847406431d87f0a7f7190c22b8459276e00ba9eed3f927621b2a933d2670aed4f0e39186faa75f4f443f4538984a6196c987532f886e12fa996c4f7035a14fa98bd3f90a6d4c5601e803b06a14c3e341844725314bd631a9018a5c30ec47c652db82ae518257cd28723811fce2cf8681041e1fca3ecc77710f616743298af922ed0c4618983110eea1f640f352cd9bfa401c2858fdc8dcb1cac37252978c3e50da523c72d148d4a5634290aaa4d7158439a52578d1e41d2926c81324991b9631586e5115e2064926c8d1265918ae3159296a48b06cc04680caa4871a1492b90aaa15f1a3c85752379f4a3e4c2858dd2a44719648dd40a38102034c05152218d1e50ba90ec699215d480e4118d28a3a71c8c3b3518b80ea4b328bac69920e945967648dfd02fa33ca892cfad1ab2065471d50f78716191286dc4db28d1436630486c8a1a3462c09850cf8cda461491150bf88720fba44dc89b22ad3cfe172867b0d4d3cce01f803d0ba50e76391853a827f1a649d7400180021c0409f876f073a139c3308565089a50ac247849516520f6404b84f513c6158439a88c3118e21643e185110a8e511c0c3439d827e1dbc0008b03073a2b9c380855d0cae3c560fe87389dd7195c89f4e9b917a41048a9439d80021c0409f876f1606195c2ae8739118e1f0c1ce8a6913c602740ba81871ce706e4518439d8e022c0c32b855d0e72230c400866313c60e749228aba9c43332c74d817d1bad3856273866114471594961439d84c61c041c98175293a0e740f08e150ac21cd446288c7119221ec3e18823144606e49264a238e02282c5118657243d385638089b913a2157432b91d7227a487a6adc2df0551350634783b697cb06e404b818696c309441708d2289c71254271849685b30c3c38082d893e710b41b749eba53e1bea410c7010e5213d441042d989ea0b6248cd28b0776078416f82a6921f16c41ef490388561e3a479c3dd22ad223634d84c4901f0edc72f47fb8856134a3fac42506dd1fbe26c9496827f000409f82b98e5e1dca09fc001027e0ae438087c78aea1e362b089da8bbb111c447457583fa1cd21b6c6570d0e433a1b5c4a10bb10b6638f902685730004380813f0c9607f485b42b3809a013c2f942598c860a9a0fec7ef117904fe000813f15be1c0412c8a61238222f446487c71046276c2b081fd02ea28a40dc85dd077e2a3c16f869904d2509416c8b25016604bc0cb41fd87520eac54781fd1451096638089db0ac21cd4461880104b2397c9228ab284b31c042b087351192208c46387c3118a21ec13183ab145206e494a8d29207e0d9416f8ab3062a0e4c8c88b2d030e194404b82a9054619bc0f0921f15f907f60dc90ea83a327ac17089f283834a542a18734827f0004380872f027e07043fd8add0cea074452291c1225a231484f84cb148a1fec56e825914ee1a643b586f10e4645cc56a8ac5099a2b349008a0104de0e8499741d1827e1fec32587010fea1ce4462887905721fec56e867509e613d48b98ad5158a1c8c9e9876b159a1a6426690d914ed07063b0875f000204fc38081c1148a0ba48e088c5119207f44118a77077e0eb450081b9135107063b0875f000204fc32587010fea1ce4462887b056629dc12f83ad140207041b38a9f101e2b140e883cd15b20f7486b85f50bee2b742f885ef059e0b0c9ab8d411e7a3cfc2c281931ce507461b38a9f06da0dac53b83ad14020004380864b0e72230c40488c50eee21ec1388761123e248c16f82ed077211ec56c83dd21ae16dc34f91250bfe3bdc8ab878d0f1e1f8443588970aea074487b480f8aca240a0e0c13f0ebe1d843fa87010c961ce41598a77075a2804464882303810ace4628879213e192c15782e50cf6422c35385f509963c541b38a9f056634e456e8ad916c217c42f780b30f5e4d5c29b8acd099a129456285651dd51fd62b089a88573192c39c88c5108a230c3948add0cea1c74901830b153e0acc53b869904be385456c85f7217e52143bd42b390f2)) (q (ReplayFast.packedGroup 6 0x2a54a619503265112b638686eb22e62c043958d290b3a1bf428088d311a221ec86b84ad164e1c5c2b884f5145e22bc0ba830f15c9140633b850111322c9a280d1c721be2cda257c0b7095e19dc69486490dfa140438c93368f0319242ae83dd0f02443a350c3dd1fb117be8b989b48a031c343758501151a45cc5804501816e12bc280870d1a5217bcaad8b008bdf19dc32483dd242642ec41f45018cee34a4387870d0dfa1bac373905711a62344467887b10b21dfc280903122e6156c8eb8b0113c20f7486b85f50bee12b459b8b270d2613d42f7851726ae3f7c2c285811d5a14dc0be940919b11406694870d1632475c2b089be895f12bc2808b14895f1c3459d80b71a520c8437584ae8a03140445e901f016e43ec59a91c7164a1c5c3ac45018e1a2cec694878d23ad12be34186510e5616748b98afd13b614041ee8447221e231445e887b0eee177480f923f21ae455c23890fb039e08cc2159522895b17d42fb9235166d129e33b905683fb17dc45b40b7aab6129c38686e70d4202dcaa68a94816f1c343508d2903fa28bc253870f0dd61b9c05b8b19073b000481a40b7967619ec58083dd0c92133422380b7108212bc256856f07e20004593839d2386508c2a6857b0c262cdc1f785f71fa12106424884124262a362af89e0914b54cc8b7436d8ac60db2407c0f909e11e063c092128d43000435087658aba15844da46a1894e1b9c81a87651a5207f438786fd0ec6470c34c861323261a844078a0715f629fc2fb9552901f19441ee92130eee231439c46a18dce470c69486a1161e2a0c43885f7114a422a3b2cd290ca2129c37e86e715fa15741ee8765118a21ec3bb8001206a2c5422384710ec6276c318863d0d3202745478a61227e45dc1c98ade8ecb15748eb8d288d4340d48e186a1161e17dc86b46a1a06a2baa253c70d167e129c57386a113c615842b287731f560e1c7e246a19a522c0c1ee870d167e15742538ae7167a19240fe897912ee1c3c37486e7221e231443d877721ae484c2fa85f716362ce422986930bde17c42048179252209b410c8645101e19c2253cb3d0e1a2cfc253856113c5129e37e8d290e1a2cfc3248f1486d7157486b913d0e7107f61b5870d167e05d45738d2903fa45521b5c0011a521c3c38686fd0dce1d9481a954323861d8c309867306d62c6458a90d315050dae253836b152a45b45728b3704ae43121b5c64921a629dc546871d202e17dc44188a320260dac35050d3a1a650ec56e50d38c9243cc451877f22a9129e59d8a8f15be2cd4394865104ae48442534d298e1e1b9c8da95492aba232441187530002434caa18a8914421d8c4e7868b1a520b9459655498e1e552437e8b332abe22f439a8561139d557e38c91b50e1e552480f90ab21be1a0c5958b0902ea471c510875b163d46d638795490dfa2b648da89ceaabb1c3caa486eb221e45cc57b51b5861e15848da555b8dd645caaacc6832155555e90085812061555600091c2a50f10d4123861c9a3b0e3c68e526da50e49b23abc68504ae1d5ca1e5553816e3602aa8c43f0c31553e33090aeaa9b1a64aa5c0010ec507062b081c0aa931c3c3868b30aa8f4a54aa2d02f22a5550e1d58766aa8313d438b830f115954fe3a98000aa7b17dc598427584ea11c2a9dc697097d45f6046917caa7310cc2095537811a05eaa9ac0f5060d54ce2018f3eaa6319dc174930aaa5f195c2b1873aa82f10fca0b552d9afe063c72b54e988a653a2a95c3ed231f157c8c75529a19a1bc48b95527818a386482384dd0825549699d910eaa4702740f387e310de1812a90c2672169547e18587091159547617283bea4b34964a13551b847a076415e821aa247089c8915519810202e2a8bc29525d554562a986faaa27116ca0e55119ea236d42858f429d8b3abc762850b1b3d543e29884c0aa1b03c41834c919922060c6c9550b80024cf23f5c09d0cb61faa8d9c001236554261db9092aa0f102439351e384d2478aa82c1a905ad53de33094f6a02f40b43bf90170c4642daa23c6f7288d50f6380926aa43f1c1490f4a6f82fa29ba93ec4df24f94d5606c9354a1b3197486c523f8e0a48fa887c7012879435e38290d6a1ff0e5c87f46b580921ad23b6c76d221d540e10c9488aa0301cc30e54ff84ae129e10784a69b3b32047638d9d0306326a887c56729fa1d2410b86e7221d53f6318863529f7442c3b1447b8d1e0bd423d54f98aba0b6299ec44d0cd64cf2a7bc4e70d9553d621c8550a9e7091c1a454f1899612528c1c70d230553be3b190790ecd539e03c94e6a9db1c348d94f338cca3cca253c4a722a553ae30485cea67314146f251c789ee114c81993390af6471aa74c0c5208d226e223889aa9cf01c4278524f81fe493a651c64d194546d68da8734a9cb0bd498f54e38cbe1dc43a754818ace13dca408750a9c3114ca5d43e987960fa2904c6630d1e4822a6fc6770d41041e3418106a9bb169c34a9074a1b31a2486c54dba81213122eec6570bb953662ce865329a9535e3319150a9ab1cb43428257111d1d36386874ca9a7151c2c94f618aa21984273844108723d849a24133809604cc89752e7849a4b9a916c66d24592c4685590df0d062c42a68c68f05ad533e32f87710e9153361879296a9971594a6054c984be0b5aa63d3f502d2164aa62c6350c76) (ReplayFast.packedGroup 6 0x26469491d7117a407c32886fd02ea26043fb875b0e6226fc4e391c713a909ce05b84af08b6026469481b722aa231443d923f03c209cc37e865106d608cc1ee88bd203e1fb43bb85630d3a05d42db809d08e211cc31684470856348c17384d510a220e439886048b6f27b43fb875b0e62294452b91c714bd12be04c81b71a52194437e955b136a158493588bd203e12bc0ba8a06895f1fdc3ad873115d62bcc235d1c715f506de15e81b71a52026432880b70dfa000457389e30ac21ce446387c308d62c0c330817509ce11342b28a3117ca1252235cd29013219440db85610dfa1ce4462877710f602dc22d83dd247e07841398a69237a0274824427384c609ca1e4c50b1b890af61e480991a52194437e9437016e1a3c0db870f0dd21b9c000846b16061984273844d0aca4d14a7b8e11091e092c15e9357087617cc30c446b836e02dc34780991a52194437e855d07ba0dac39c85f5118a1ddc257862d04a611ac53484cb29c912be37e8d29013219442ae913a879302640db8d290792516c54b43c9813250ec69442738cc60e4ca4e41b7816e1b9c0cd4099816e1c343738099167e066e3b790cc81331c341e48ae502ea34a4386819b07922b9404c8273016e1c3c37484af164e28bc5808653152a1cac2ce81b710ea407ca3a85b716310aee30c86cc836f28bc5808653152a1a14395859d21ae17d40db8b19088e0aec2b9888f0416234c6a788b3166d06de580923f21ae08cc4f08a2f07ba25c44b6869d09360c0c22984df24fa46ac8e38a672766469407483ef166e027464b80d10bf233540db911c895f1c345178d2903362c0432983c915ca026454a868504e61cac2ce87170ae21d64469888f088e12bc58c419b8e1a0f2457280b70e1e1ba40cd830319dd066e38683c915ca05d43868099152a066ca158b26833728bc58c89e10e2e06e40cd45b7a462437c2b88b37238e2c9a206c6eb0dce15121e4c70d01320dee2258a94868740b48a940998dd645cc04c43118aca123a04cc70d068609cc05b8d290e1e1ba458083dd013228bc1888b1906f615c4593845324fa46ac910940907de299c4f0809d074232e21bdc70d1a5209cc5808099145e0c4458c834315ca02dc37484532442299c1bd8b370e2a19f4825437b8e1a34a41398b01013228bc1888b1906862b9439580b70b3a1bf437383c910f6435c2fa923506f62c9caa0880687931c34694827316020264517831116320d0c572859d0dfa1cac2068719061e2c9c27a87a686f748d48a18b27041647f2188c6530e56167436d40998e1a2c04694865307ba0d0c57282730e5625c44b6859d06421bf43c687c116321a0c22388930f26223c43a883f102a16dc86b89e10466157c44d847106f6128404e80990dc60f2418847c18dba02da3c6c70d160234a4329834315ca09cc05b859d07222c6436ec4df24010e463958683088e223c40a88d324660dea1a1c70d04e61cac05b8d290b3a1c3c374834316020f743298175145e0e442578b190db71a0c223888f11a61fda257c70d13c22c0405b86e90606114c533809d24fa12bca048cce895f114c93e9409070e33021c8ca2f13c22c042b9857116322c9c18191ab14ce4ecc1f7809d19720e1c663434384d202dc34786e91c2109ce386834315ca02dc69486e904e60e4c2578a6684e71c341a18ae5049e1d4c05b8d290dda1ba41c8817504e612bc53382f5076d12be4f08175145e18b4311824f04a22a543478e11160206e41ee855f013a061c23887770f8109ce386824f13c202dc69486e9095e299c1288a950d1e384458093b3013a22d41398ca0895f1c341a18ae50dda093c0ba83910ea625bc4b980b70dd2198c8e7909d24420eda1a1c6290c461c3405b8d290dd2095c1298a9514ce495c91082f516021c641a192c903c2487c981887486871c346948b0107ba095c54a80b704a6299c17a86630c5a188c1278343054e278404b855f08e2517c41f44ad8e560c3c8284345a3761b748db40b78dd645cc05b41198bee289205bc119095a02dc37e8345095e1b6ca5c8aea8db702dc1a284af0cee146c69484ad0ca21bf43759031238e156c8eb88c5118622f443d877710b2407c85587310db62bec4ae895913aa0f7486b85110a2e18042ff814f06de134404d8472895f046469484ad0ca202dc37e8b1515fa471c2ae873116690d1669484ad095e02dc39586fd068a2c9457e87170ae213d42ae8a2923fe05d41878ade868b0d1405b84ad0bdf443c280c8bd099f407ca134345823212b425780b70e5634a437e86eb15e62bac38b857109ea40c4503855b02ea47fc1878ac4823302dc25785730d0634a425686510e56167419086fd0dd604642ac855b23ae231443d8777068a28a48b9817515fa2b7c1ee85dd21ae48fc8ab8233085622743f1886f0c0a1c54a6643458dd615642ad86fd23b1046605b84ad0dfa1bac226811915fa52a42f74119889a1c3c78f84450c6a02dc3418d29095a19443a9872b0b3a1c34190855d07ba443c3c088c512ca25a443d87770bba435c91f915708e2276c119842b039e133c04e8a6103ce1f6482f83450f161dcc08c8de4895b12bc05b872b1a52167438686eb1676192433b917316020f742568b19099a15cc2b68a2f164e27842af92131136210c43890d70bea17dc59b896f02ea05bc0b98ae504ae))) (q (q (ReplayFast.packedGroup 6 0x244c107896102da0edc51389d9180206e41ac8bad172a0564a3b4b71855e09142d3913f1226083c4b0816d076e38445f4934705622dc289fc5a70b560abc111913d97aa0e1c5e9513b97260d645e951199672083c54b4bbb97762ec287dd0f318b10916122927326d143ce7f6837297772e8c2eb8bba92c7258c62c50eb884e10b46194f91978e4f245eb4e8b8b4e16ac9a94c4396b22d7e5af850b1689258e5ef85d71885244e4b1820f12250916745824525da0cec00092d718a53a2e0008e8a979b316461d85b117993a2e92f8c5918762f342d88f9082db05b40b88ee6965f0b5c1db4ab7965e3a2c55b50dd8b4a169c21f919aa1af4fcc83050d38882433a6f0c24d1bc1433e1258964a18b16942d58e9a98a7314c5c550bd8d7e302285dc06d00d20bfa848c19f03912d465f08bc104ee2d42845c6390c661b1c2c686c8a0a30a9c1d0504b8b4e16a42998412a09305640e4503f8c6618e400086c68187030c2624b138cea19e45895027a7aa0b5a80bc5a50b4e01d403986169fdb169c7f65013a6b22eea7f6cf910bee2ce27c8c5a516652fde34f8bf69f1f1bdc374834f179a30245c5832515753ca69da8baa9e1716942d5828f1d37090c1014e8b83ca2992723c49b0199387e08593c09c3314cc25f4e1198022fa41dc8bac9bc310fc4b24ddb93c6046c55d4d9f8c6e18f43634c9d993a367c0c08c82993b05fc64e4d7f887a446264ec183193935ae3e181849a9f18c49d54d2996ce2e2c0be8bbc9a3b1b9c375893899df50ac6674cd99ff635e42518fec999f018c0338550998f13642604cb99ae212a47f44cb79ffe3fc42518d7e992f1c8c27b893893d7114c4f54b618d2e112426446918d221c8415948fd807a23f2202c433080a14cc015840e967b19a40fa94289273012c0278544926f24e449b802e966b1c049214b2d8de64242592c2432a692c568c680ba961f233c3bf922e95fb19bc87340b78abe0f7405b4adf87da4d5c26c8e8527aa1302559c55f07ba3782547d033035e160429b439d8ea60e72530c7530d2e00043b44881910219fa514c51d0a42395a3d0c465094a1e82165c04f05950d0e107867f0686220a4edc66d0ea125ae04e91c90e7d259e0d692d290133e446e6850b1f411e264588789287d1f1e84b853c8f8307cc3e047938d0a1cca1d6c3711ee50dce1b98a2902ea0eb42b38b3b0e021f1c56f4373875a159c59d856515fa195c380855b06e63c5456f4373875a159c59d856515fa195c380855b0e7222f480f83730eb6438c3fb8b25166a471c58a4373875a159c59d856515fa195c380855b13b61ce44618809118a1fb443d8b3d000243848e18a8f166a2d845309211041e4524559809907264c1c1b981e1243e2cb21d6c3ad0f2628a242dc11b1bc10eb64ed896716760eb459e896b10b615848074967875a2cf44b5885b28a6469c99e83ed165a2bf41ee8fd90abe276a42dc3ad167a1e4c51489db12d61dcc81588cf205a259c56f885b15660264963839514c24cd457e93b3013a330242dc3ad167a1e4c51489db12d640ac0dc885b11ad25ae2b88573164a40cc58a49678e7e48f453092c715651e4ea29896b12ce05d48228adf13b60eb459e844b241a2a3c1338b0f0ab21be437891f91032232446b943d21be42ac59d8b350ce63ca4a2490cf0cca1e4a587c30f08a62c543419494875b1d4c000876d16762c3c2268afd0cae114c58a863b0e521d8ca11876923861c4c5928b35202a0fdc1d68a2904de2f962b7812f1c8d0eb61d68175151e53fc56f4b0f8eda2ceca2987530ab240643788b25000240d43b3876323862c5434c8b35082e2a3c1fb8b0f03464fd44ed8077041e15841108f0a961f2a3c58a8a29232615bc6b54a8d82fa32da4f5c6970991279e19588012499248e21884128d031a04491467f8e3619fa4b8ce9b0e7525a604c863f08b227aa370c4f50e2e1b9236fc59d28991b6636f86d30db21b8481349658b4e169430c47338e66259436b929292cb42ac3688732924743748a948b3848e080a2a1c68521d6150c40e86d12605227604c8351069a09148f6489b9c76063c6ac47f384a20b843f9467f8cfe42f244cc74123e21a8a43ac70902360caa438c2e524062322437c5630cae483a42dc823207d212634b83870ed1210e80f90a890830e4c18a8e1f274e464241cc087005d16de1c985b6900f078491f47e3813200f401d834e8fb30264036803d007601aca3847c183ee1e4e84485f3250e17c22dbc099062a4c542db478d85d2279a387c23b28dd1c366e5850f1f1d1b6e02291228a8747042a190ea8c5b198ca0c46058e5a5262188c44d062116de68e8e5e895f06846ed44739d1632e2238c3dd221e216c8f0436b880e12fa173c6eb0dce14ea15ec45324f909d622394d884e7407c81541078eee111c13a8106839f18b413a41bf81e24aaa0dbd0df15b902de04e8cd6813302640db82bd1a52194405b859d06421bf437582731352158493588c5117a232443d901f10460b9c1ee923f21ae0dac50081bf159a114c26f84731c322b5453b8717252906fe11981e10eee248c48f87290d06111c2ee915708e2093c0e7842b01be025c04e81e7148a417c33182a70f160b7c0df83be88e7471c3988adc86d71fdc3ad90df159a2b548e38adc85cf45cc5624273836e12bc13980990aba) (ReplayFast.packedGroup 6 0x2d461587e305622dcc15789d90f1e21440d79193093613523f1cc3113b202d431f863305de09c41aa8c3b18222d649d98387091e1d0c1d047d38c7e1bd427d85588b5f060c9558b5889f7161461d43558b4a16ac1388277251a2f1a113c22706a909fe0b28f7a844f0ffc5ac8e8b17ae04f402280b50066052c3f1817d178e089c3c787d3038630ac0c6827f23422e5a1ffd5171821069e0b29476827b30c407280d901be28fc5f540b5883213ea008ce8b0f6a00cc5eb8045027a2e5c0a185af155a1e2c00887e7186100460088bd7027a2e5c0a185af006601143da8aad0f16034407f81a7055e03443da8837087a10c421f8c33185e30e49e785210bae063405a83ff1c8e2dca008cbd7027a2e5c0a185af006601143da8aad0f1603443f3801118611f9e07280e317d60d565d7824923d900463da813d155a2e5c5eb87e7106e069c21e8431087e30cc6178c390a424bc42eb801107f9069e5eb813d172e050c2d78033008a1ed4556878b01fe1bbc37b85a70dd2069c619937322d630bc9e7818d185609fc5f580e106a9069e5eb813d172e050c2d78033008a1ed4556878b034e22ac615827f17d603842c48bae955b2e5c2d385a9083213ec6f08c39084230bc2088413096e146c61b8b73032a22aa27dc5a50b4e2d020d3c59b186d04f609e8aad17d504f6615815b17ae011401986390c82169c2d482df0452069c16b81b1027a04dc0118b6d09f601d406080e901da10445d78c31185e052c9be44fb82b630ac320863905be069c16b81b1027a04dc0118b6d17ae08a402280330b4a169c27d8baf02962d4227dc15b1856190431c82df034e0b5c0d881370046032409e8b6d17ae08a402280330dde2dc461984fb029e12dc3c5842918612dc631c863f0b1238625b6c6ef01a2039407080c918622ebc25b858909f5069e6158b6d01a2037407080d716b22ebc5b98085034e031a5b6cbd704522db46158bd7008a00cc2d285a716e22d463c5841916a24f9c61c4b7182b6052c9c28bae96db056c039837696834f9c5e54aad849249ba4ecc5a50b4e1a7434f861318711f9607181c28b5f08a41168beb155a30e22cdc51b0b4e16a428f8525186654e4617427f84fe2dcc1adc0eb058e4f621aad06f175d09fe0ca8c3684232e1451d8bd70dee169c3748365020e2adc1078bc7069e0c944cf4107820e0d640d4cb97185606b49054107957a2ebc1b28ab706b22e5c1ad8355170a2f1c19281cd029a4e84115820b008a2d042cd81a9187627643c5878f0efa448c82f88510fca09c47c8821104fe195461c85d70bee16bc6178b6d086210cc6188c3325120dbc26b84f50002141c08387a696db169c2d484132096146c1b78c3293b316942d3841916a2276461c4b51883243ac2108af9a09630ba55ecc2b06b22e5c07a9386956f1bdc3748f0b069a4a3a556c5a50b4e4ef461d41a9955a06a45f54aad81c203945d78c311517163461d41a995162ebc0d48b7301a62d64556934f00460d645cb8c2b02b2069c09b4aad852a30420d4ca8b175e034461581a9058e4692545c0d501b628fe6088b7316b202a604280a893b3092c35f861692274e6c9768b85064205f40a5811c8fc73c2c60844c387722eba1d3d03921bd0d7e06a80e116d90b56024804d05b909fe35f89d8848b130c3f1827f048a0b54000835f147d091600082d514761f8c7858913048a30247c78bdf00760d6454b8ba1074e482a51fc5a50b4e184c87d4a3b8b4e16ac513c23d043d0e9e0b6804d074d25865138ba6874f18e432083a7223605b21afc2f507410b5613f86390c82130c51d82d5147e0ecc1af8245123a2584809908b0ee528fe3f184c314760e1c16a4a3b84fe17d44b0903f0ee5258631c86330d8e43ea38ec03b0b5616a40468105005d1a961c3839e85ab18e432082d5123a30b22ecc253220d130e4898a9684ff09fc3f18961072a461448986390c7e16942d3861321e630b454b8b3315ce29a459c83730caa1cfc38e867505d220545f9884510f20b1c2ec86a516f60fc425184cb09862c6a13fc7710fc625841ca9185048a2b9c53489e304a61cfc40a87ed147628fc2d28b330caa18fc31982df0d82433c13f8d230876025c2498b029477169459986390c661b1c3628f0b26f62f324b0c961147528fe31c86330dd2313c9ad86ca9477461453449618b4a461412285ab040e522c5e08913157628ec60087e312c228fc5458aad05be477c1d38e1d15b52ab612291850c7218cc5a894830d912a2e2d285ab230a081c12286390c822474545902716a12a2e12290bc947f16948c282450b56081c5e08ab705d22f844ec82451fda301a51dca8b03ca28ea4ecd01728d524762d385ab0482087a3f1c24517fa303448e87e30dd2461412286390c821bdc1d983b129160d2ca2390c52a0a3ca23f1c24517fa1f8ca45491d848a2ff451f8367048a1f8c5fe8b710c7218fc319891d21f91f8e37b8bfd16e2169c37487e306960d340b6905d13b128fe51f8b93035a0eca51fcb95048a2ff432086f70b4a18cc2d385ab0dd20d645e9821f20ba0904841834b178a308c51f8aad157a2a842d78af8972b09141b38bfc96e3012c026913a944f4d8c5d149d9a41644ea489c5a70b560abc1118913076244645ea496186ce07945e049138b4e16ac1578223227a2dc415782450b4e)) (q (ReplayFast.packedGroup 6 0x15c06d80d506be16bc9d28b4306aa089c5b28b4d0e3a2d6c2eb81b10fce2d1a41bc52516c51f9e003871d16b60f1c07e8b4516c6064429284c7898e22aa0d8c5af01b62d542d780db06be03545a18227169a4e941aa8b650e3a2d6c2eb80070b4a169c7858b4b0b622d5c0d881bd143916be1af80e30fa616bc0548c168fc7015c02a88690c051c7625b871c8fa74afc8a0471d8b4e16a48424355887e0d521afc0e101c60d7c38e8bed010a1f4c14f8bf08fa7156c070835f0e3a1bd43e9903125391f4e0d78be88f371a741834007a282001c2d285a90aca0fb23a5c24d21c91c7607080db169d1bfe0a9814517351b1e023804517b117e60a88c048b5f038c9df459b849a423a28bc143249d13ee4b18944898718e431f84c4891f1e6c04f43ff81ee07221aac5a50b4e1b04881420d89ea145a0d4c6510dfe438a05acc5917ee312a004c009188e128c6204053973e014c28e851f1731014e61f8525173500460ac9414801f012c0858616801312942548c3c800f18fc37a8559016a001c5c285a50b4e16a49e58c3300121064214842d083e30c461c8c2f0822137c309400980120d546184009800e2e149e580530352001c5c280fd16e630dc252800f0c72132c31f84c51866041400880d50dde1bd42d385a9025614fc20b8933185e4bf402085a70b562184432879f0f661e4409882250012087c05c820d17ad0d562c08c3a80a7001c0298b8484231bbc37a804b009e1502103c2a70749079e9f0874a827b41cc8304115890a4fe2083c181028a070a07ec0490e39030e2d385a91245014e0a281a8802330dc0038b85007618e431f85a70b52146c2cd851d172e30bc02592db082e030c773400f800e2e1401d819103262e5c5b9804b1c3d001e0088c0300a62fac26180fd16b203bc00780070c7e18cc27d8a8b186a123c2d740fd801e001c0c18c3502fa02d627d8bae80a7003c00380111806169c2d583ff16b205f45d78abd144e2f5a007c0111806045411a823117d62adc5e3400780a60044601814d000e2e5c07f80b516b203f408e813d001d03f60088c030b4a16ac1908325178e304414d8206816b001c5cb80ff00a630c40088c03029a169406f800f023a0c841928bc706a60d645eb400f80860044601814d00661eb43c88bcb06b224745eb400780a630c40088c03029a0454019804b016a041c3d68355000e2dcc020878b20be17e45e38325023a03f400781e70c2e2d6413b821117d5185e2d585a9007220e22fcc05318620d5401980b50022300c0a6800716e601043c58797020e1eb402581150c7219042d286330b5616a401e8ab717d617e4190811d01fa0024017808716b2027c13888b3211230e43648bd705ae1a7c15889948bf3004408a8ab717d60104601814d006616942d5835326e2081c5eb8c3904e24e4a003c04b000e2f1c01e8e1e800f041c3d685f917d6014c6188355016a012c0088c03029a00cc192811d000e003c70f878b0072417c5ac827703cd17e602580111806053408a8ab7178e0c9408e80fd13b2387a1aac0111806034407280d901be038c5f58b7316b22ebc55e8085034a2f5c16280c6820f014c09e8106844f08f41628894820f00cc0298c31016a0044601814d0f2201145eb8011180616940838353178e0c9446c4107822a1bdc2d386e920ba0d3a05ac4190852107457c8c3280a700446018115020e2ebc05a8321064a2f1c55b93710b1a014a05ac011022a1bdc37480b5069e0d546018211178e2d64320863317d60a9c13b8984816b041c5d7835516b2185c0088c03044e053401985a50b4e16ac05a9371040e0d4c61c827117ae4ae4022878b133e17e44ce40b5820e2ebc05a81a3185502d600886f7022a1ba41a68ab7180602d461546178022300c06e80d317d62dcc55e81a117ae0b149a34355820e2ebc95f8c350a0e1f9a083c0111806053408a810701c2036c06a8beb16b22dcc55b80392a2e012470f93ad186e2e5c2cd8191249d041e0088c03029a00cc2d385ab077230ec6088c2b17d61b0c7859517114e2f1c5ac8bd7064a073408382af060209c402d86da844f16942d38225047208d461c8beb0d8210fc30b40b5870e00f431c86410b4e41745eb8359172e012c70f82d7075d014e31c863318721b1c9b0401180221e5c05a805317d61f4c5d7822701c21f8c0a5905f0f5630ac608838706aa16fc8348271230a2f1c1cf8321112e003c08e435580a62fac3e98baf182230ac1c380e1044e052c00887ab0f2e19043198b5906aa027c95c80090642244c153839a8fc703cc0768b5916e60d54040809e80a702d4029822715162eba113c0b502fa05fc5ac92bf1869014e02983ff16b1014e05a80110f2e014c1138b7301021f8c04f4227844e00443d58049011a20dc5d7814b023a03f407f8ee7172e276603581ab026d20de0b281a128ed014e11380b501f200443d586ef0dea014c06d80d3023a2ebc5b980fd01fe05940d0808d172e032409c8589096e14ea113c0b501f2089c06d80d3175e45345b9422786424bb45e380b521ba30e41198c3721e2089c019814102d2056c61990eb172e166c1b747e384e21f8a3f3c58918651f8e12480f9060e1b0c61d4227808a089a3e9c0b50b12160c61985071869089e7458bd6816b089c5f58e8b17ae00cc022813d04521f4c5d7814b1862) (q (ReplayFast.packedGroup 6 0x4da483e45dd8e521772496c099260d248e31a93fa86ff1c5c1bf49218c9e4caa48bce9d1e69244e9d4800692230f2c960490d8c9a484a480c0150882092c89548df833e482a08ec0ff0239236614892ea916306540a180ff0a4a02ec9c848859d463f1c0c98d6090c31c5c94b42b38e4a0aca42dc3951aed20ee02780491d7634b42518eb2901b45cc226942b237244442188433210212642c8866f0c0d202e26c917b09824fbc96e47dd802a09b4948429d82164cfc8d24289853a0a2416447d987420e941c4834f81320d3a306c60d21411f4e00a941687f309dc959800b03d102ee3d2883b017600341fc47438326070a36ac03101a61df2312c4b701910f1622d83c507cd173e9fc80ab0532022228cc07500e6186a289c033006231ba0d8c163036112ae223867909550b8e046845485b703dc16d427d85623c1a128c64f04a20b8c13e42a39ba605f466242059d4601be1dc8f7280db06b48d0406ba8564aaa034c149026100fe7aa93b119e500f628c86d50a2500ee33682a305520754102403984ee129415880bd0f461f741b3905a80333ee466684631f6100563e980150072248200ac03b007e00548f489532876006201dc039002a1d0c48940398fb2005200cc74312dd00563a1896f00320dcc00a890d122e23648a74019922e01a44bb803d007e00e401d806d00d60de401c888512b6006400a821d121a20344a9403980da01ac1bc85cf0bea01bc4a988d9007101be00a890d0c4a202c4ad4039802a243401c803d00da01bc2d6885b0c3224043319155117a4104458892104c60a9c35f91c28b9f1d0c00a803d007e244443089570cba18942e7895f0bea202a430c06d00d60de443048858e42005400c806d0436450a430c76f0e860054488801900da086c40691c312bd216e00a803d04e20b840f290bb1da51f9e3a4866d07351a0612b86808f13083c33f474380d21db44bb45038d1a137c999438587ba216a034c7d321da140c3f38953002a01a40368385060a1f4c01e88d30fda1d0c4908885120250fc48b839528a11d0e1c287d30a06233c81688b1122e237c39f89008a07140c4b7465588ca3cea1c0c3810fd10e161c287d31246140c38c9295119e40b44b7891728a20e5439f8920870b248c138801521761f4c17082510d0a140c395803d0e861c544b787e70cbe254c4ad86550f1207942d3868910c2248476a8ed7088a0e1432247438fa6248c281929511a61fb4a1f874312dd248e281892312de197c4968901276e098c490492d9202248c78b9451122e0b7c3e9892328a22364a0f49238a0625bc48083971242112c3e948df802a01a40368399060a3c5a3e9c01512191dee2fa877a8f271c04a5446a384ae1e4a312c65d0c49140e00a85031219189601e803f29d5140e87688cf0efe1c0493588de8a03046c6e144978cee1a8a194c65b21dd00ee32e85ce802b005401d8701092e24048e088c91046230c40086590e5601ac03683770e3250dc49092230fb2189448b88d906160ca41dd88af05be140c4c2449780761c048a583730c9642dc8a583730a02005201dc96f0076125c49644ad8e3212b224bc66b007200fc24b47438fce254a24bc44d0ad2125a01dc96f0fce254c00a8039007a00ec480825f22960dcc3e9866d054e0e6433b82df222e245a01dc3dd00da01ac1bb803d007e248c01d88d9122e079476e403b87ba1c1401d8039007a00fc3ec834912421cfc12988df102a157c04e91bd0e86335a491c27100d200e401f806d06e60c1c17489231949261601c803d007e3b7465882771e21258e2858fd8926733dc7f0846320011f6618a87d89247027446f491d8cba174a489c3a128a123661b38916916739f47b281911c4d225e7308ebd0b623a9a44ac3dd19b9005600a8976912705446de40159126000400a40178e4649c200ac017002a4b7c0bd452987ee14a2449c977075200048b845d98cb21762430c59d11261fa48ae48398822151241bc64b0e611f9e3858f328fa7097c33693b685bb013402486430c760b7238ec5af11d615b447445af8ae215cc49a435f81da0d7a1f4c42f07d10d7e21884b709e106c692d809927e102a6329931c80af18fc37a80570152160c2ac40a983620344955800707b218cc188405780ae06c405487d3176502a60d8805701b203945b58ba501522eaa0d8c1b101ba034c06f8057000e0f6431f86330b4e0d7c38e85af0b12030c2bd8b8d16d62e945d88bb717720d54113852508d22eec24b8af08b5f037c02b85ae8e3b16bc37786f50b122dac38e85448b5f2ecc2c58c4a86bf1bbc37a853f036203740698057000e0d7c2d7883710721f9c5c685830a0a2e7241cc0070b4e2ed45bc8bef0b060d541138053189a49e42348af0906f001c1ec863f0c66125c2c1858117791f9e06e80d300ae001c2d285a70fce2dac5d28bb106aa089c2908bbb15e20f7458e47e7800e16342c1850518a916be1af81b101a6037c02b86390c7e2ecc5bb81a1097e03448bf435f8362034c06f800701862ddc62280fd0a162e1a0d8c057169206c45ad835f16ba03642d78b4286bf16241af45af80ae2d242d7858b16cd16be00383d901fa310a1afd373018506c60d88057169218fc37a835f0afe15621afcb5f000d06c65a3883701fa2d8c5a183f10dde18e431f86f5095215142648b0480af) (ReplayFast.packedGroup 6 0x30ae0718c2a987f05340a581431c0917f630085fd16552e560248b94987b3d342138f3a987730ec80084211fd130ee215841d1fe530e612182490691304660880db01c6329a608cc8f01be39da069cc111a36034c6474c37986e30e406f80d918b930e664c80d31a4d30de06d80e301aa319a61ac1ef069d30ce0c781911a8930c66b8818f1c9530be0a881451b0930b602480e700f930ae06a8d7098474a0c93f8d42982f090c124834e9823036c06a8c5e981b19dca6f8719264d2d6618b831916962d641eb4c098132242c835861a980b0b7c42640d781ae349a601c04f085e01f2600c72520b92ff60208d1097ef035c06e8c5c97e7056ca054bf19cb2063c6c04bef8326063c72a4bed8326063c6c64beb831e322a5f4cc8318fa161c63f4be5835a09ba5f0c66d285a0a9a249c6330c7e124a056c29101592f7e5ef8be1046e08a477d4be197be3bbc1168f1897bf08ac11c82351de5240e0e9909491e708e4481431d863a23ca5ecc981013a27b22a0c7250a8122c625488b097af107c5d74bd598ca316c2858c68979b107425088b0975f12a45d74461979a2f54679846119b92f5623184651fb92f367e98ce908d23ff25e5cced08c63f5a5e3ccb7094a12846b6427784ee3cb25e0c613086a425c9a54bbb9196159c79547078e0e233a5dcc70924712ede1cb83c08fa7059407b87d29767097c5d8c5a50cd2191231ec6430c7a53ea00ac04900292ebe06988b0975b1074a034ba5829e054c0aa8d92974700cc9d14ba189164aaa360c0f90d8210fc2784b9f81fe4f925cec54f16892186186870310c12e6e04c91e497333b947b783251bb1267638287091339076e0ed821e972f00a40924b9581d601f25c9cb9318fa038c6374b9381be036c6cc44a7a05e129a120c04d048201f25c3c3e9265e0fba5c2c6350c62012402784c89407280c7444b779982373c0be8e9085ab18dc31882d4807b151c01e4b71859a459c322497192e22342546c68d0a6d29f6467877f2879298e7708f5d064a3712501ca8d1b89279e18b820292eb13dc9e149719002491a4b6c45712d12546786942692774ceca1e46cf8ee21b3a495c67704a60ba49e8875525322284501461f8e320c3ca2f861f117a1cea490c709061a1b82399c2530e6523fe84488ff20b9247e72584631919245664184631be1242e123824d069d23fe30485ca919b42ac817923c88f30984531428b81e60a2c0448478911300c406e879090fb2224815487785d20b8453e4847894a02fa3f5c3ab23dd1fa62299033257e536a3e2c24306951d56129867705d24ebca3d4751a6ae202a371c23b24d119f6344865f0c89199681d94128bcb179482e465b8c9625c22dac08702f50e0621b84f08657539c2c84281a156233c816877f0e6a1b5c466420d850200c401b803311ba0cac495942b12921c042b081890f8a0832195c5630cae00c40198b70850325644b682810cda197c33288ff06e616d44a842818eda25d433e8567065623fc3a8892b050235dc3a789510ee216d41b942818cb600c401a86e3123e094c1c082808dc700d401b8033072a245446e87090abe1b8c3f547518eda25d433e87150ace00dc003942b089a40744a48751123e0e540ba88dd122a23c4a98857106e61d543b890af11a6469c48587ed287e25423a8c03504a62ddc48a809926360dcc9e887e912410cae3b689750e2a1cac2b3859f006a00cc96389150e121d44495942b129213d480e8397123e0c348fa832a8ea31db44ba8567006a21dc6bb874f0ea225443b886eb247e0dcc818887d1276211c5bc4877a58e2454384803500660e5c48f830d13cd16d62da8877266116d632485b496f300c401b84470c9a13342364a27838a071c03e48b7944e22da2fbc3f717c901ae038806a8b6b00d401b85f70b692dde129830d006200d40199313102a204c3f6880105020cac368861e8dc721644008d570dc60caa5b9c66f089a159492e8b5696e31cec69588c696db1c0485c4b6b8442088c03d802d0821005600a8d7e96cb005470f416d802a05b24b4c01512d10b2e00a82ca826700540994b63802a52da5afc01528490f8e00a83e296bb00548224b5b802a51525acc01529111e1600a878496af00547ba4b55802a51725a8c01528ad2d3e00a912e969b00548934b4b802a4a7a5a4c01525212d1e00a9114968b005482a4b43802a4ada5a0c01522d1204600a8810965b005487e43d5802a0f5258ec0152255227e00a889e95f300548744af1802a427255ec01520f52ade00a906c805f0054017407d802a01f232acab70caa3d2c2318f3c8cab11a432a4ab79952329c2308ca4955b265c170898695173c8c79084a31a790996154826504c605ea13bccc504ee3b8a51fc68b1a81289e76d8782915b0abc0c69131297d1c1e2ce8707061622b250ec4fd09ee105a443c015087a221a4ecc07b09064f6c0fd83ee914b195c45241c18e0207024cfc70122690fe611783f8820f036c08348f38df22cb236dc0350db5188e32988f2839f188c0e749958ea6552a387c0990e1d1f7628580068127024c3ee44ab899a12aa4c2c7532aa904760a1811c8c4b03b431244f989f252c24bbc56b207925be069951892bf0264727495b8132476a1a5c09906950d4604c8350869b02641a6471181321c424abc1a1268d170604c85c092a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2964a9f84e905264cf4570c3a1073e0a6c1a74a598df245ca149d2df07560a4c65345fb8bf637f22ffcdd302fe3a522fdd0111d923d546bd8e53201e3fbc71380e11161174e0fa85d289d315fca9f8167060e16242a88439214e2962227c0d901ca3522183c0cb1a6e4aaa154c0f30b290a4ea0093968197319c15485650526113c065869d2a7e470c1548d2d1a5634dc6528595060e43848b882bf0cde53bc16390370dce11d46b291c3175e30fc407898085270aa42b2953f05521a748e18d2d0196113c5f7859509d21364a6382932262459c06490e122e20b3481b80270cd62fa44264293930217fc14983b90b91113e15481670b1215fca7a8498819754fc96f869d194a17ec570953f0d3a470c1548d2d0aca4b7c2ca84d909d2032c9228027089e0eaca63884d17d219ac8d384e297d30e841cf866f1a72138a2fdcae12a7e4b7c0c6869d23860aa469687ff191e2fbc2fd857b1a564b5c61545fb95c254fc2ca84cb0d3a470c1548d2d17de1ffc6478bfd01a64b7c0c685471a564fd4a63822102822f7c7358be907b617ec7ad8c3387723e0a5f4c03300622fa25f7cc310af62ebe64e916495c31624a9f82a90afe4b7452cc1a30ed117ee2fd89d4901f2fbc57045c99c2e3b340ca8d3085530aa48fb869d2a7e470c1548baf0b9250046c98a59058e0c048c5923b186518f621e880e8b931db434e953f238634b45d78d2b1a6e0c1c652869922e20afc87082a929de1b9c2e4863d0de6363c702898302323eba2e4cd570b91363e6d8917120cd2dc65b888c0975f2ebc6c7953f1b2715ec69e4d91870e21326c7c69d175e10f469b84f0975f54fc1548baf1b1e470c69b8d912a72009c01580c721c205ea6c8c6972665363e1548baf1b1734dc8bf4baf855247dca9f91c30d3a34b4a9f863d055230c45f8898081bb037406f8f4e8c7b15fc2c48167055254fc8e1869d039251dc07485191b2636346c581832a7e470c52c8c8f055218f48fb8bae8c7b2f1c23289ac855318f4a9f92df1a561a7465292d70552213231ed53f0d3a34dc31e843d0af613c469ed0350de240c231ed53f23864b7c34e8d2d194a0aa40c68d931b1a2cac6bf8c310296070c3e8876d02ea0e7c1d0832104e24ae2154c69d2a7e4b7c65291c31a5a34dc6958ccf02ce16242bf91ed00fa364c6c68d8b0872060c2878fe1187e469c69e94fd0c7a11847a182a910ee261a69ecd3d1ae305d41d042a385463a52100c76704021da2674cce902d20d32674c34d23460d4261dc57b14b130c66188d7e8fcf1f9c1cf4baf9876392c6748df11fd23ffc5d78d7099ef3f842318cf6991b01843c24c89991a05f46c74bf78c9619344db4bad89422eb2558cea51b21034e5fb80d29307260c558498f9b3a263c64a81911911263e4c78193032205fc67c498f931e060c51c4c2b844230aa6c8ce791cea346c6c888b11c05389e21384211f9535be2548d6e9c4745149304e1fa6de01f244dc89b1d290cd619a82472575310e1b8884c985735fc6c98bdf006230aa618cd9302fa36325f8cd7f17e2310c34f8c309c3b05f46554e19863600ba618cc311d7d378675f8ce902fa37c2615cbfd1876378461583da93e31a7c7e9421b83b2086a044c08920c119d633a867b13e12fde0708bf69c2319bc1544e0587420e7c14792d7069d37860a281511c5d374672c8e250d3e392a611c69f1f91035e61180d69b8b0a448274dbd84563c0a6d8c2c720cd364e6558cf70d3e33a26c6cdb51c021a7c6f84d8b9ffa3d5434f90109b0b3d546da850f1e85360e14a93b084fb09f479a4d7f9d9e39ea6a0c08d02f6044c8184d17835e14da5f7cbef1a82345a645ce9919163cc2661c241059e03ea0edd05d03b60d3a4f3ccc31d250d261a689e7069135f61c383a09aaf350c5d84d47a59213125fec04317f9350e21c94929a8306446be4d2b80f634aa69ec17516ae34f41cf8317069d34f60ba8b5703e60e7a69bc07500e21542696c4410c3634ae03b85509a4f05a4a4392d6994b462c91d8550852f02246524285852e0a12661ccc302fa37425cacdaf077236da125c24b17293226644817d1b15326664c81831d7109f613e8d5c98fb31f40c08dec99bf05f40bf8cde855718cc32082aa999b33344c04d0b8c6619041544d0783720462666ce931f5205fc6e84cb18c6a47ea649c63128d129be5378d0b02fe060463a4a6f992629bc6ca4ca7875606ca652c44d015530fe34e935e985f30bc61f4c8f88661052645c3b91ed531e6a0581b298df3cdc1dc8e9e962719dc58942598c6a0962634cd471ead319e0ae940a988331046d84c659d76349c2548eb098bf54f459b4c5d808e01140208d36982300cc01b803118f12cae6088b2a97fb011c5fe4c3f987e360c0a38d9298b708941108bde986703ac5ca82f1018e03340138091082654ea608c0e118212cae60880e501ba326252cc4c10866316a2ffcc3314b1046608c8a2087e717fc2fd8b2a84f3038c021814507e609e23c6c2e50f19316e34b84c5098211442094c2381c2308a06bc0d7184531061dc8db8985f052c6174c33988230cc0c98e2298ab08bc11a8e5c81af039406b41078322041a61ecc3d084610ac7a04c4d846208e476c46d58daa1e7c05e423d809a08f403e4c4780823452621ce7b1a92063c7124c419866341a449cba51125) (ReplayFast.packedGroup 6 0x1cfc5298e6d0d2a097c1e68b0b0e0a0c3c3724e6da152233c81691531509127e43c909f04ae0b9479f94d5093e0ada735ca7d0f0539861b987172152233c3bf93089c8b147c28e8e449cbb158432d403f85d200fa72dcf2f21a9115e22c845705ba00ba72acfa51c76147c7d6497192e2509a728ce2d11450e462b68390948f13d45234e4f8bea22da421c20b29911b6642188bc86db1b641b64e4b84d252f2523c709148d39261b3830b294922be38f830f115d391e34782f528cd276e1cb89da9c7f4d7482b4e2baa8a1e0a6e3ccc51b8e3eaa713c39f07420c5c0f9834e9c3f1c048dd4def82363632673cce71bde05f475d45ff8bfe3eaa36ac0410da9387631c80c30991383631a863b0d8931d67208f7306b23c22626cc4d18ea3b7c1178f189847308c79c42978c6a18ec14b4cb98a3e14747064283886a0a0c1204c75846e32e2249c00707b2124a55ec033006231d2308c07b00ee2af2307c6110c1e01f270dc4372389385e21b9492957b2af42444d898c6a18ec3644d258cbe1d3a21dc4bf27c61302148c43b0481053e0a4814f1b1100960568291004a5012681c0470082349264dcbed1a052fae64d8beb18d5357e6af8e3f031e3a7a404cfa71d220604660470d8e1a2022702c70123b1174e33485d29b8f060474a470d8e1a14142838dc69c070fbc1f6807b279937fe2878df6811303cc04493f89bd719ac9614de78d362eca6f2c0f32555371603a95009b631c440864d99886e10c41eb4d9384320b5a10dc23f043534fe1338d3e9b1f18dc16b4a47861a291a399c6590e6513ae96d898289cb13ac272807c9af30fdc7cc4d578d5a355a5acc09909ee2d626b7c6350c761b2a6b2d3d5262d33d66ff8cf502fa3b3261ac31718692fc6a878bf08577353415d4d578d6e19122ebce491cb2175c70d43e987d2436484b4917922e3dba169c68d0991084e169868f0432084c8cb4d4d888210f43664d3f84260b5a698ca670e7e2b92696c049009e130217cc2fd07490bde17b82f900f90bf617d82fd00f9349e1d591d29a33158459a4d15870e06ca567cacf08962a12683c3671b7d33ce08d8dfe90fb0d9c43e4cf1804a52aa672d25519e532266448e16996b32d46e14ce3a2c20b0241cc407005d17c62f88838992b12942508d2498f7325463d8e51031e35e266fc64b21364c1263ece4118fa3f1a263c41d098d2d665ac921687fb0f1c20d83fc80df01bc79c4cb582fa32d266ece1d1b69333641a83fc997308cc11c8bdf06a63b4a65bccdd02fa3792652cdeb02fa338a64cc60107bd172689c84c088ab11542e44c7d832a358222ac4552a591d0e06a8742915b126c45643298abe0ca20eed1f303b9224e0a58892908f0364423492b8c9a24aa406c56510190a4e0778292989b08d4626467d8b4e19f214ec1ab05392d9637881b089f301245b2445188a213e2408c38d10212266385889896c71c945b14b5f81322d7a63dc19103263452611cc231f7531be03e8b4b1215315662a8f36894f1c54466437d894e0df262acd3f1ce10e661cc93d49883091c0ef4c3ba38a50742a24969809e14c44b4466599e637f46bd8e530cca22aa615c2051e712dae2f38b6a97e31304261852c97df14d40d94be982fe31024f8cfe113e23d0a210ce2b1a9a36fc7bf8f791efa10844584bc797be4d446264b619ffe4b647ac4a098ac2157c5044afd98aa396c1188e6c89d3337c2744af798de3dc24fcd40915fa4f522fdcce50d3e33c218fcecb1cf21a7c75d42f381f6387a178c2f305e201f20eec7af04460c5c1a541d783ae0c7c0ee82a48b9f0e341d9447d848611f2044c487011113a663d81811bcd12d625a8c991b3112d663e817d02fe3392246d0ad0d4d11f61a48208857f03b48d242a9a26e2bda045d3cb01150a4e9bc92f2823311049a58612819735bc7f2408b98ce032ca9f869d05520464045848d08fa0afc652408b81960aa434e953f01e202c40558299050e022c81b8ca4823313a4a9f85cf096a1a74a9f91c30b9e34b408c80cb055213a41498d8f17d2120c40780f1238616fc6e28c3f1a0e17222e7c0cb055203c4274953f0bf640d434b86ef0b9d17eea9f85fa823313a4a9f8119096a032c15480f12a7e046481a86ef0d2e13a42e7c5cf0b29046606582a909d20a4ca9f91c30d3a27e469685950906545c07885bf1b8a046466642bfa2e20afc81b49f9aa7e0aa427485fb8d3a18f42ca44558326064468c42a989d20a4c0658455055215eca9f85fb253a4fbc07393bb206a500416686ef13f117eea9f91c30d3a34b45f842a997d217ec26c85fb2a7e40d4377869717d210f406584e905520a4c8e192fb17dd17ee5f4843d2a7e032c27482a908aa0a4c34e929d09e211dc442889b070e2f1a25ac4d90b29115614980cb2a7e470c22a84b5206a1bbc97d8c3a896b032c22a857b05264a74a9f91c3191e0c1c509445589d2032ca9f91c305522fa421e85fb191e12d425b84550ffe02aa2fdd53f019613a4154829323862fa421e85fb206a1a5c37792fb16c22fbe22a80aa8bf72fa421e953f019613a4154829323861a7494e84f11a5a120c23b8bc70bf62fbc1c3910b0ecd2fbe2ff898097d313a4a9f8594978f021c778817a89d3032c077816705260722183cbc7197232da149d53f0d3a4b7c6938ca52a7e13a442680cb060e)) (q (ReplayFast.packedGroup 6 0x7f6226856b28a619ac2718ad9203a545c32481fd15ba45cc378880d124a1e145298a77272e0b9479f8d4509463d120fad1730df24cf480e873d0f0a16ac3358b7303ea11e485885e128f1045e00980b7159a2b542b6878311a61ddc43c8567158a328c26684470c9a157c237900f1ff6025c77b858d0772320440493e11ef902de009876d0026045c04c8567299e09d41b98567258e0264a2980012366469c9d983ed016e29a412982e904ba2c0a13ac1170132159ca678373022e159c963867704ea0bac129864f05d21d54728931925361a9c1df8097093a132c0da8c8127961642175c567258e295c2b392c705d609d658287172152233c816873f14a109762af83611a4502de5778a55016e2c3212dc71704ba1e0a08bc25b022e0dcc2b394530cbe1a3c3b887151a4a085c3a491a70736190c37382f52412519c8af843f1bca2d5c20782a714a607b430c425b84b6159ca2989791bb62d5c0008029267a469c0938b0316660fb4559425b84b6045a12eca47119d096e2b3836d04ba0e6c80e825a84bb159c33b825b29ba097455484a7164109762b6830f1c7d096e157818d06f6096c554894b0abe046c5ab8029024e0dc4683425b8c9a4c3c12d825d099a111c33b87170ada1e0c3ae88d300821ddc5bc8275062638fa176d3190d4e025c22294f084eb1e0c4698879109615b438b84cd0956328c3ae83f505da463405c4117822e09d4370933c84eb09d454b82750ace045c3709453234e0fb42f58a7f150e2a242af856d0d4117ae53c918f150109d608b82750ace00048d38b1b0d0e095c3968b031666111c329859d0bd6454a13ac5670dc2454c40a91a706e6197c10b84450dca38ac5798275163d1b9657594d916111b863b8837286c3432c1b041178dc2542c3708a970ace2c0c58d80010abe193408b84cd234e20fc3118b328dc3159c2258a83150e17443c192c7119e38b451b468194fe24ac51b45d194da2484543437b95462484579436d954a2484582432f94f624ac51a401386da2b94009832f027e0cbc009836d0dc2261454a868106e50cbe1b6801306f61fbc9008b010abe0cbc2c6858303463f12197c7ef167e2c0490084df06e6193433b84cb018a114ca748e1d283a1ffc3938b232a4e514c2c088cd181a517c55c85f508f6228404c86e50ba21a9ca8a832f18091ffea74804f018a480459f87ef1602137c1b9864d0cee132c34d840928be228435382df16ba099c6c9476599a63f140c18dde8dcb0e848f4839e86f70db41bd8b3e88f7317c59d436d80260db423d86e18ede18ae3ed81af057911ee315813f08f61c0434b875306e62b1453b876500022294a0084cb1a2d18ae3ff8565035e443223dc47b027f04fc96f86f12aad11eea53862a86db1b8457386e100260db426f920108f61d9454b8b030e023baa370c01306da137c37092010dc9208678f8b868dcb009c2b08b3514ed1b86009836d09be4804a5385dd8eae2a1a23dc4df1a5a1a342b2944b0f0a098486d436d82022b9c08094a716510d8e18791f922420d8a096d0a9119e1dfc5b640278e2e2b52009c013004e1dbc96f91c3025a2b945938b37152a0d0c58c412d8ede066c37891c325be0db456a8b0522e62a1c5908af30d0e167c096436d8ede066c37891c325be529c5668add22e629dc562820f0cae158c33f88830efe1cea096c25706da177436b86e4804f004c0138ae5004e2cfc0138b27004e04b438b8b190f06233c8168a4715721b8423d8d308dc30c3c59887050dc104b60138ae5004e2cfc5938a951c562c62013c027025a2b9c38a8ad5158a158c72d8acc825b009c0968ae71102158450e412d804e2b9c4108563143a1c5c0964a1d94ea1c6459a482195821c5c41048818cc211342b2880d09ce12549cb85610e2e22042b68cd891032cd453948219a3229c2096d0d5117a407c3c1929514e5009ea5380270e2a2ca40968af28e2b1a3c3309173089a1594273944b0dea488424a8267191a4742013c027150e1d5c5944027804e2a5c7358a82804f009c41087570e2a2c0c2b284e72996163c0e28f6090431d5c58d47158e020db2372c8152181009e0138a83152e15b4811436d8ac60db2013c7570001004e009802715ca0dcc3a986e500024b7a372d53f23862a54340c2e50d022cda013c013004e2b54a9f92df0c570dcc72e8a86804f004ca53953f25be470c56e8acd14ee083c440943c8027009c5948027164e009c00983731626192c59087151c3d009e0138b3f0026009c5738b39287a230c302c30f1041127e7cc8f950a3e38ca175cf0d0f05009e009849f163215b459b83f70ee63fc46478417202a414c20a8a1d101a0bac804802700563f7c03a8d99160202ac979850b1229127e009837316261c5c49d42eb991e105c80a8415143a36642cb412d8ac6187a009c01316522c9c080c79306e5004e0098101167d045e82089d70c090406a538ae6802739845728773031a1b942b68fc71f5a0e840808b0100260dca080c56529ba068ca6393f524763e02009c78311a621e4425877711a215b43158717088e19342668b790956328c24f930f29be1d7402383f505d60bb412e825b01721e8c00992cf09ea04b408b831302011b963728b1694a71a5410c85f28dcb1c5c85488cf205a1cfc52984f512422a9c37294dd159d1b9685488cf205a) (ReplayFast.packedGroup 6 0x15f41b885850b0209d45018d09099206b429e83e908e6142c1dc8d94865f0e7c2aa93b3273a4aaca2c861724424e2c2d983b11d120ee478e431fa856009a189c4e31eb9051e0a6814685e7327c6d4817d1cc90a86953853c828f051c6c341cb8c7e0a5a08cc02709ee54fca1587c1206640640ba863526fe072c150839f0e7a04642c6858b0346067c29f853d06e21c94a0e8bc122660bcc4cc86f906e60aa42af84cd0c150bce10a8ddd0306334208cc0270f8205d4a9f937f03960a841cf873d073605bc80c863f0c76514c819942b1b3a0c7c2a6854f0b0e207c25a81191b2e43c414781af0626479c9ff87ef0df2192425084e882331f049bf81cb02320ace0d78d968233072c01387c102ea54fc9bf82a10736406412c839f28560c7c2c39453103e153c2a6873d0c76190c31a8119065e365a08cc11905660bca197d18906a653241d8431f804e1f049bf81cb203213dc3c281ad1b2d0a8680c863514de162c0cf94810ee5072e01387c126fe406431f863b0c8618d40ba942b2a7e5164a04939d27660a5c5ab807300e203c41bc81cb293a2cf41a994c907620e120e5d53f004e1f04a1594591bca16443b990190c7e0a5c038807306f24e745ab81cb28a6207c07880d100ea4ecc138940926fe05bc31d81752066146c0c6829b0e7a174c30e8c4d0fde0cbc0d683b1055e4ca4150831f06e60aa42af84210df20ee40658360863f0c7c37c83b918d10c7e210817f1b810a865fe8c2f1b463a9455882a10efa0bbc44b879f063d0cbe01387c12066514c0ba90190c7618fc0b7942b28b250246f28591052e01d4a9f87730e7a01cc9ce8b57103e4ecc2e9861d0fde0a6c038837901e24dfc5f79227260225541ba8af717d21c5419747ef89ee14c41e9852d12aa17c23e0d53f0ace1dca3c2c5910a7e441429e42a181ae3a946818afd0f221e2c436905f03d2398c3248576851b0a3415086448ebb34b441c84c08e4f126485389f913551b9e37386eb0a7d1c6e6fc89632005182e7fa8ded0a163f3a10acdfb200a142c7ed41ed83da08540ef41f1809e507421783cb1806425c1f583e30c1607c2343cf6f1c7a0d6478343759f7235745cc8fc304fa129453541f183e20dd2296c5310a59032e34380ca8e2b192437cc36715491a1e25084a51ad1192664a8c648bc319242f08ff7084e3f32001c0330062000c0988c6c85070a0c2f38518863f0c7c42386868dcb1b9475b84251d4d1b9621484231d51192621486488d03224c5d286808d434af46a3450d8a1a381a340c6811d011a1e68d869f1a5d1a060a681511b351926211842b1fa918462528d668bd71ebc84c87f88bc310942168fd08ba310a4269911f095514a611b89f2899313247464515808a010469a450d9b0e05f464344e39c620d6477e44a7a30a129a264cdcb02fa32f225dc697151e4f4a255c4290a95129e131866d192632c4322449d9f46148471c444d85ca337a1face711a42399c734936687831c6c29443998a3a149471a42d38092013c16943859d12245c0bf8b9486f714347e143619b663d4c0bf8e78865f36e40bf8e7e86270c4c6df8e8302fa32ca189cc9102fe060463942eba556379469b859684eb32b4a108e7c84bb4dfc53741fd870e365a08bc7190259031639b90d51495009e0ba801380261db413a8013016e0974013832f0ace114c818945303ea05cc8d382170de20bac25d93b30c62197c5c280c516ae045c0fe8461175e13740e281a1144e31bc26486111869045e1808a4110ee3612062c69b018a159c229903128a607d415e8b570df21bc408b952684eb004c05b825d04ea0c4c3b8856720621be437883608627004c05b825d04ea0c4c3b8802727660dcc2b3877106020c4c562837b05d2523a1bdc5670ee20c04519855f05ca27921b6c0df10a909d6013856704ea40c2013cad5004e48b40fa4027a9c200043b8802706e642a4a50836d158a2a7c46787bf11a2216446988790c9a157c27a811b1772062453b84631e7d0db626c897707b215ac85488d111ae21644118a9f09ea046c38485150a8e164453b81b52a390976009876d016e0974009432fa9da0e6c1e0425d84ba159c81886eb299e0dca12ec25d0d3a159c81892c70df21bc4189836d06c21a74180832f14b62a4c0008bff1ea90cbe225832e86db159c18990310de21be434e83610d3a159c963830128a60db45498001234e0bac1f68d8486db4b1c38b95470d010d86a2984530d3653a4a93804f022e2d5a189c567258e514c33584d912ee3a1480e8adf07ca0e6408442eb8dea20f45b2859284bb159c81886eb04ba1f9c45f425d8ace40c413a825d000109d69bf8567073640746bb93b3097629bc2c5870c84bb112c22994bb0ba107f669b919c83eb159c81888bf0dd61f9a08bc7c11ebd02de009876d016e004c08b81f515c600042b39453267a533c8d383ed158e05bc04c8adb0abe049c1c28aa083eb045c05b801303ea2b4c3b8856728a64cf4a6791a707da2b040b7809915a2157c0938385153907d60fa83730ee24cf42b687710ace533c0b78099024e403c2af8cf3153107d656587710ace514c99e94cf234e0fb40b78abf01322b24093855f070a2a6a08bc0b715ce02dc009811715aa2b343c188d310f221142b6867703fa407499e869d124a1e140fa839b148a07dc32782e91131))) (q (q (ReplayFast.packedGroup 6 0x8c2bd85831e160ce42fc92d106aa001c01b85a700ae4dcc0618a3b008e014c5df8b210fea49e2011c009001e160461385830b02008c02281e7189d01161038c4e8047309c14f8023232a313a007c0090af616040224009800e18e42d286330b4e00242be80b50926003c07e90d30d8a04f462c40fd8afa15fc61393e1189d003e05a8639001215f42bf8633001e434c36280fd0c3a4e3209ecc4b16ce244c231816a81fb15f4869857f0c7218cc36287ef2719003e05a8639001215f42bf863325c634a400740b5816a00242be8c26816b00242be857f016a4f8409e8c4e816b15f431c86f70c6602d46c1829521a615ac36287ff074902d62be85a70b4a18e431992e30169011600383d918a500262b38008801f16942d3861327190026004883d001216145a18865184e1bdc1cf886701ea3c2c837834e8013002496883368013165c19b8009001e011437b8149218a03f486286f70dd2092493d4149a74e3ca207ec34b26fd011637a86ef0a7e052402b8893000e00dc32085a50c66169c2d585a91a160aac9de939b272a0114363877d0f3e041407e802f098601fc20b805312c209144f98c1a866f002437f416b85522bd2007d207001e220400488930c82169431985a70b56015c0b58009112e3ca20b5c85d25d609c40b593ad272a1b6a0b5c2490dee16942d5885d0dd249ea004c00925a205aa122cc4918ae4f7c5bd416b8b2e1bd4377853f0292015c00488cd112616942d385a901fa130c20b937500a605ac9de8f0b147621941d082710f1505ae320863326fe21941a09050801323342cb855b0dde169c2d48b4310ca002427c84c304de4b54208807921e90026377863902d60e84004835b25d21dac17a877280131bd4377853f0926001c1ec85a50b4e16a4261841726da014c00487dc82d71bd4377853f0c72190431983a1073e0a9c0fc833702d609143648443aa7e1dca122c6390c7e16942d385a9286a186425f807522fd05ae0b586f50dde14fc00383d90b4a169c2d480fb098601f420b936d00a6110c309876f048a14ec004c5a90b4e130c20b88390012212a466d207112e1bdc4328ae0912f159493192aa8673092494042078672081a433c6390b4a18cc2d386cb016b184c05a83728d8f1b1c11c822d179d1b1e603822b17b9089e4e683dd1365011e02382270d8d081e320863325da081a3c5c007006e2efc3c5836f20be2f245ed8a9118a11f764d783dd13851b6e5e286db17a514ee37786f50a76502c02989a50c3e272237fcc1b0fba2e0a0a4c6ff029117e643385f91769011e023804116e9224e0038423084a3112440cb8916fd04f60b180f1052a04f243bc2470695079e31986e903cd219e0aa8153174d21962d585a902f22d22425c1b9141920e600383d917aa05f45b44149976a05245c64045808a010c5c7480d821616d2404c01d00c6048a3ffcc172a191fe6033806512c91fbe5de8b8b02fa545c5b347e9a4160d3a3e0c68b0ba51e362f186128f0b1bcc1a741d18f1a07423a3d26318551cf69f38c2a8e2b0d9c4fb470d8e3228c2376d50707ad1afe3a390a48c3b4e7c5d54617a6fe2eba305c6a90d6643da2e9c6cd25ca1b2a2d9c60b0d3e085228ac6890c310d4e86c835289c7169c229924a881b2f645034379923e22ac48a436186c23fe2047c371011d07b621584231fc1051e65b8eae811f051c04781ed02ea0e6c45f41f5870e0e6a0f6c147011e138c87f81f506f2071c0e2808f028e19b4013819f0ace1d2410b94530dda347420686e70c862d7421982cb03da1042271c1a306f3051c047933d0ace4dfc2ca8de5175d051e0ba8147033e0de20a3c4e30b66051c28a44ab9f3a12946aa4147804e023c28d818d1ece38ec6e9814711561ef443384ab08e650aca2c44ab8a3615fc2c18fa509563e7a2d9d3830a2b05d41bcc379073e009c047937f285606fc15144e98802545c7b3437986f2138e0ba839e88e73eac66281831ba50de61bc808f07091086241941c880332d4743437986f21a940478c2a87d31a94615438583463e321bcc08f10990dd695f82a286c31a7c80542f98442088c03b8b9685e736d473d817f1ea90a5e6c688ab1ba1075e8068f3882db18dc8a341198d1a353c365408f86e20464013808f0b16067c9c1853d02da50440ba941d0ee20e7c386416d8b0a023e047811903ae1b0c013816d04ba1dc42c886a50a9a153ca0682f882db023c0eb802701e25044955408f8232075c35c86bf0d861abc013851b052e1dc42be808f009641340d58681186e05d42aa8b43073e191455e84c904ea279ca8d83610a2a27ca047c57d004e14f402781190ee20a5c0eb86b90d7e1b0c357851b26fe30bc0b5808f04ea279c11c855528562d0c322941d157a1324a8d85e108e6152c179850b10ca01145c98790811f013c1cf82f9074a34540b6840105ea023a1b0c2391b790c7e88e8eb6852f075c07885652555075e08c877103ad07c66dc8183195d075e18f8119004e40cc80c817508b205bc1cf81d704ba4e0c0cf858b0b1a07140e3853d0dce07c438641d7873e18fc31a941127660a5c9ce8de51246075c03a80731b122cf430c83538e22485a197cdb7195a060c7b1431f8ace009c9bf8175073e0cbc18f81190d1a1fa42c282bd035e280a197c567004e54fc9bf8119063e05d40b7832f073e) (ReplayFast.packedGroup 6 0x3ec1c185970ab60c6c3b940c5818a078a122c64b0cae26ca0f1c701243503f6a9f859681f703ec2cb876f01f903ee04d8597283a078c07d808f004e2d7c96a853d0e2609140008175043b2c44467902d23f22b9207dc0fb145e078e2ad821d03c6023c0138b5f0706062e0c5922e848b480414e84c0843b05d40f1c09b283a165c07d855b0002091496a87250ee6140c0f1821c848b156c04d80fb0b2e0004a0e87730a0610f210ed0d5140d04e604783710e2a4ecc13a413790e60d7207dc007048a026ca0e85030b2e06342aa828101f61f7c1f383ed00ea01e4955917f21ea0aac9108e8f076a0e7c50140fb800e026c122859705021554a0e85030d3a06340bb81370cc6098c910864523261aa4357868901ae03ec5d0807500e601c41f783e70b5a2104016938b043a1a045ef8c5d04ca0a6c97782e702720d04407842d041a49d2132d349130503ee0038597048a026c09b82630aaa198c32286af283a140c0c692212326035c34486a904e205dc0bc82810d3a099407d82a707120e4c1c386e31c06317423c81fb16920f8403e8141052a22445ef80d703722bdc6458ec30a26192488e42958682203c21681b90a260fd209bc0070aaa50742818597031a156c9d981370d1e09a485786b90cba0fb41f7802d00ea01ec8bf829505ae0c741a9821e826f001c9d981770b2e0a042aa941d0a061a740c6855b23260a5496a853d076e1c4c3928137233e280c03c81411a3e182c1f78c5b0cba43dc3398475000215cc0dc930b19163a5c289902888eb063423a4281a83a140c0c6855b25a20a049bf92b50a7a01e403883ef255645fc4208294874f114c7bb4345868a1b4436b949485031f7c95a807907cd026e07e809b0ede165a04dc55b01360a042cb8001074e2784000846b82ea06a21d3c55b13c20c7e18f89b5221e22f480f89810fee26fa18fc9b5238e1c0432b873113a90a0604d80fd0ab60e0c4f0831b063e26d438c83a713761a0c140817513490e9e88788bd203e0dbe3c189be863f001c380871924020c7c4c8868524460a044c3830313450c7e38c910f117a407c94a899686370c6c18f836f119e1dfc887897b0ae626b21b7c36f12fe1fdc4dd436f8ae21e0c4be431f8e3226d43808657221e46fc18f431b857a140c1b7831b12f615c44d7431b88a61c0438c8657221e231445e887b203e0e9c94a8731132627142048007244226240469473134a42bc5a4865d06363d7c40389c2874f15c44c0436f8e3226d4380865724350c7e4dd871724350bbe27a87068353187c4d440c58cb2195c4c3409b8136009c2cb80fd011e2d7c0ba8001018a06a40038001036e2a542aa922083532c040478b5f27660e847c3932d07621c4c9008b11119e40b469840c58ab603148f481a8818b156c062818b917a407c0c541b7a1da233c816915315c906a630f8add03522b620c5c61f036d061e33184c28137026c517809b0316165c000855b030d078e45e901f21be078c5074187940e435445e901f030e0ad650981e38d060ad20c3ca0721aa22f480f91c721be289204dc18b01fa156c1c1809b160206e40c38b190ae61fdc75681e31d75061e34691c70a062cdc1f883a721be22a416f88cf0bea4c7c3df901b14cd026e1c180fd0316156c0dc86e5013650f445e901f0fee437c2358aea813706e428d869d21aa22f446388c9203e1f0c41187f721be06140c3901b077a0efc019809b046a0534177893d06de0c7a177c0070d3a471c52f895d06060bbc3ab8adc83c7118c6dd88ce8317156c2cb81e3031610f400044c39cbe28fc2db443d945e2c3c19c418b83c60e0c2ad818b160a2c9c58787f6831706e42b887171d823ab475d8759119e1dfc3df850b245e062c2318b00852b06e4000843d052a15c42b980c5149e2ba427c88c6887b130c21e41e3800e03f4229868d057a140c27d84eb01fa165c00082bd2812114c2ad808d03c60e840bd810502162ddc264850d0a3e27f44f4926d1435078ea048007027a126c34e88f1145e27b45038a19081a23d424980c523c6231c35c865d0d661f0c5958a210bc2406c45a847107ba054c0f1911d19a913ae07e80070a060af434684530b2e000427584fb8cc60c0c91294970d921f7ca1a86090bc636c2275c55b09d513e63e1901a89d713e42b884ea89f3295c5938af3287a02740dc91ca89d706e474884c39afa3a7a249ca2f1a3227d223ac3b715ed10f62758b768807326c51c43d1a0ce001c0758ce2870700042cb434186822ad40c981911a250d5633b8b3715ca0e0c454825318be47a453343419aea3b0219cca190f06284a19bc9c713c21d6c4f142ab8742260a14fc45311190a562b98b06848b1dcc2cb421188063be2103d1f915cd079e56684cd158905ae50384cd142505262b98b04827b1c5c50c40fd8886165a028c5730ae226ea001c0510005030e26c8726808b13dc0224023846a008a05ac5691bd5015e23a8e1680a70b0c66140478c862f82022c3d112d1008e1b28bc6801f33343be40078c7e1bd42ac800f0afe003c003858504221fe4027804d0096169c011400f800e1fe4027804d00961bbc37a85a71272003c2bd85810047014c27d400f800e013c37a86ef1272012c007857d00a6252a007c0070dea1bbc49c806300ce15442cb400981f210f45a3400780121604613800f0012)) (q (ReplayFast.packedGroup 6 0x33a155c5850afa001a132c1e1113102ee06c84a30175091629b84c10d2654e209cccc727d645ea062c007018a022c1b98007018a09148e18d2b25ae34dc2bd872f03360c7c37985652796260434587db04ca0ebc72383a1069a04e2122c08b06e6470c6958d370af647dc397868b0fb60c7c1228265a1c20bfc3318555063509161d78e47058e0aaa062c0c5000e156c122870d146209941b942458e5e47dc2ad845527960dbc3408565048a1cec45e901f066d03160628981000e15949e5835505d60a8c1c390a286ab0ecc17590a2818b001c69b857b0a8e47dc2ad85652796034c17585551c8e1a041aa850d0cba0dac38c80c50ae2271a1b5c9b9139611c44e8435587660c2218fcd4d0f810c267e38ea303223902171c6570ca22bd214ac099289d0a06331831a843b2be41b5802e8123024414e417186e6263408ad4411341026e1bb895e800f159c0034017861a046c9c040078136160400391c3002e4b7c08a81712642137c106c013132e078e4ea89a9137e0d0c4e341718136001c00b81150b024b7c2ad8171013616040038017022a004c391932d23a505c64f083731352196c4cb41158b024b7c1d58d2728021f6c0b892af194e31e40ad923b1855005e08a80070136160400b932109be1f6c3228be50315005e0f18565013604542c08007041a005c4c0420d821605ec10694e721e908368e184dd0d2e44a4171401781361604003811503c6154c3ef91c3002e1a2426e8697206a5004171845508261bcc1d7817b059e04144e38207073e30244ea812f0bad078e08a809b0b02001c8e190e1057e078c10684ed26421f6c1378415070e1154103897e841b026c2c08007022a438410686491301083613790f52342474c91d8d9083c7438415f912904de062e22a8980822b15940c5809b0b02001c8e1855b257e155432281150fbe421448281e30fb62f941d7847507420aac50c8207893e0e6424e41e3920a4afca7392b521ea1a240f18a18822b045434587db165a0e1c35d884d274e0a8a08ad0e10c8a470c26594e721ea115408a8a2e836f2c5c1728a84822b04541b9418b8136160400391c309ba137c34b84d909c244a4a008453257e2f940c581b683c733d475a8c890a4a32920dbca2f16022c9c09781b91c1e384c6428cb9013a50742098a671c161f7c2f483dd1661062e34b91c322520b8c265855b036e1f7c0bd83e7020a062c50c82d9140106de1b9912928022f948e1884921c24f644c1811593ea19d42264007822a001c4f041158aca04540478027000e06dc5af8b3f02ea1c6410e41b7822a023c01380070136137c5af8175167e06dca7483f1283a0d541b941b7967e06dc54a4115800e27840038a2f022a026c2c0800703c64afc32286ab0d01078e2c092bf145e12dc9688680822b0454003809b0b0228bc59381b90ae23b320c5c1b91d8904560038b3e81a7469422a40078ab6001c069846b13c5034e00381e30ab6023c0698b5f02ea062a069c09b0c5e001c04784e709be132c2ad8b031636195c86a88c50eee0c248ab862314d20f648f48b32800f078c04d862f09ce001c2ad831f13c5001e04d862f09be160410380070ab60ecc32288850c3e2802003c09b0c5e081c26f8581000e4dfc95f8371080233d438a85730df1001e04d862f09ce078c1038187022a16042ad855509be191427b83e10e4a1c4c18a851b09de083414092d121ea14e48d0834d00ee05048ef838b0d52076c889800701a631742498ea1052a14a47104281a45e115445e901f0569081e04d862f09ce156c1408b0321aa22f482082068503026c31784e709be1604140937f29160dc495f840085031c04265855b030e0a0439c88c50eee2c0c58d830914d110f65758573140d078e04d862f09ce137c21e802703c6278a355d2d108a91aa67258382887b026c31784df0b021aac2ad86a9087905262b881488d57026c31784df0b0228c4354c26f0d13191422a462f8aca156c31782450e7622f480f89e3284e0dca317c62f0ab61a2225bc53d096e1152317c373013616042ad8701296a22f4820862f146205d4103462f8e0252d445e9041040e06e43178e948d1338141b94681a146477c1514649857e1152322c0ed22fd001e00386aa8c83001c87b452d800e14b2146c007051918fe00395208113001c0444639800e355a319c0071e01187600394968c17001c3c345f9800e527a2d5c00716e10a1600382848b53001c4ba428b800e0a2a144c0070511169e0038d328b4b001c8f1456b800e553a0d8c007036114ee00392248a27001c980450d800e42ba27dc007254113ae003921c8993001c83a44c3800e45d2259c00725f111e600390b488eb001c9104303800e0c0a1fac007218d0f86003895a8713001c25942c1800e0b02086c00702190b2600382c88663001c1984383800e1ac21b7c00725f50d7600392fe86a7001c408431d800e230218dc00720fd0b9e00388ba853b001c322429b800e1bea14ad1a518a90a0632c86571499026e2b2809a835321c498240fda60a0dca07dc09903ee247204dc0fd01f6156c04d838303522782132c6d92609078e0f188cf0efe443c4da41e38e320dbcaac89ba8137026ca0e80fb0706078c96a85970a7a1c4c0ba89e10ab61dcc13280070aaa43d485780790cba0fba132cb35132d078e0ba80fb13c2) (q (ReplayFast.packedGroup 6 0x13c0248ed10ede1f6c12e801d003605ea15bc8e32642013c0248ed10ede1f6c15b825d875602da04dc09b12e509563b787da8137007404d801b02f6159c471808f0132533a092c68b0539026e471809b0d9e023a04dc125072a018c032880901350496031806100ca019c12e8125273a435c2b4839704a90496471825d00c6007409280610392159c6cb43018852447212ec06300c2072451f865f11c6018400d838f070e512c14e80ab0aaa097217fc67709190be62c6804f009640245148ff085ab0ea416a42dd9e0a0d647b342d585ba0b5427542f39f76128c7db42ed8c223f8a173c2e512110b4602780490096390c2528d10856f018c03081c8855b1a0c39942ab8cb21a8c4cb4273822238640bd40cb81963362130ccfb03260644687413f86ce02d2059c373027e1a5c130827301661d4c15540b385ca02ca155c0012252009c4cb40b38c961cb433d8257055642dc36986d705fe4304059881510f2223c79f84450a550aae12b867b0e5a231445e909f10f2410415b8f3f13ae02cc2658f1284e709cc01389e084f302645a5829a84e71a5c25d87f084c305d43a980012252009c4d4419984c218b4347929d0277198c17a94c903a60a9205ac13b13ee0ab41398ab90eda2aec13c81990fbe02d44d082ab15564cf455183ed07ba157c7ec42ad84e642ca155c273157202d48c34273827609ca13cc5710ae62aa48198aa484e7066413c87df04e509e60cc8a9f13ee2684397839f016a117c55d90231f1a15cc1da8aa508f2093c4cf4273833227dc4d0872f073e02d422f82730ac2470c40c8aaf119203f4990826b1552105c552856f1af109ce0cc91f9153d09ae22982bd0d1a14ec8a8413b811e268205ac9a1016a2ae4a1e88bd000204ec13940b584d6268404789f70eda2aec0dc80b50277268404789f70ae228f409d40b58ace514c7638fc30b1a162c9c190031bf2142c7ec80b5291a0f9a05ad173203a02d427f888a84d7268404789f70ac2157c55c8aa328561db43b88aa915760dcc0dc86770f99091633b864f05d2094c9e8875511420bb209dc9a1011e27dc48d8573154a0aac818412b88c60db2081c9f7288227b206ec301001902ee320861c802b040c00a813a817310741ed409f86764d42041c2cf03a646ba03fc1d30bd9005629a852f0661003603f8015001a38940cf80831ea200349698e248107027c0068e250106237c6da40a5887e090204fc07f29a5020e03f85071ea901fe0068e2500fe3d442bf857b1cf63d647a78441014a027c05c8d49094a020c2998f49083a02ec4368576817306ac200409f814a01fc7a8857f1cf6003471292d11b6a052c2bd8f4f01c611047ac81c30f9e1f5441a8853013e15342998f4909420cf415693ed078a3d0a052c51b013f01fc7a88083801a319c712407f801a38940258547000e01be085819f23d50036095806f1cf60054220800d1e9e15ec7ac8f510a3e01fc0038049063623ac0098d151e5901fe0378015001a3d3c2bd8f511eb2147c003831b11b50036006806f09964f2c2cb400d80de39ec07180150ab605142208bf917ea36d407f807f195633740e187cf0fa21f543cf87b30f2e1eac415885326ee047427a871f0616547c38487950f4e228c42b80831a92012400385470a22108c2318279283602943eb84d7001a193c64c826a810702844b79413010211742339065013d01fe6da807f1ea2020c1b781af1e71020e0378f590106149c2918e7b01c605142208bf917ea352425280b903861f3c3e8879f104e1eac423811d2a3e233c876857881733d6404185251e92146c2658f2d01720e1c79c40b980261f7c122940e810701bc7ac8e7b0996110445587bd1036020c6a484a50aed020e8e6940880ff01bc26585470b2d01be03f8f4300de20f46da80831eaa141c7a88439017206842d38957095e1a6c02c84490922202a05cc83d1b6a3d640378f4f1a92113c5e68f4900fe3d0c41e8db501063d542838f51087201bc1e580b90a360424a0740b9907a36d47ac8d49032a01bc7a784a524ce22aa041c83d1b6a01fc7a1806f1e9e15fc7ac8f510a3e10a40418d49089e065445888ab1e921ee4a0e885308b64d52041cf59107a36d47a780e90342169c4ab84af19561a6c24d80dd0106116c8ac80588107147c0a185d080ff0f6441e95110afe3612037c5891ea2160c7aa8507107a36d200ac0151cf501b61e58082802b01bc168814b017201bc0b4807f05e611040368bf31c4a04743d587d1038634ac00a406d8a36145c712806d1e710b469d38db4817306d42c9401581c603547a780151a9101fe190837100df3c6c1b382f30882260403781b5109a0e1c78d815105e611040d781ad1a9238947ac80d50e861f3c3e887ab023a36d403f91c325be04140d68e2506b23bd417c822106661c3a03fc79f1eb20d641d88ef5055e0b444b78847017232ac7a7807f01e60b9a179cf55036a0bcc0c08f2d19564f84082844d111630aa226c1b505e63d5479693e1030232ac0378387002650446f285948883110471281911eb111060c68f590326352479c810b233e02340da8d9102f51006905836f19b90fc61268ab6873313bc9b5436b876e28fc16b4355888201f412694f2866f44a4045831f800e164a18dc04b22b50bfe71190c085d70ba452540cf800e1642048d1d50122) (ReplayFast.packedGroup 6 0x52844ed902d016a48f44d44115899a26fa05ec48f091a02f4267881c817b0f144e38717025a278405e8099022902f61ba8171139e180433b83c50e3242ac46988e10fda233c816873f1352193c17489c70ae20bfc21588d50f9623741df83bb037606f41b2877d0f3e045418a839506964cd40f0812f136a094413d819d099a02f20b8c6770e3242ac467902d0e7e26a4138869d02e10f161ba82710d3a124c2ea90df119e40b439f849113c230fc4d48171878a05c2248c49321be233c3bf84910e6e156c81989be892712441ba85f5137e48d44ea449185d212444c087f711a621e4651942b136912460ba848f8cee52b44d443758c9e0ba41ba8496891b05d44c0405b82b24242005c04304620c945d1811d00b61eb4005848e88e313fc01042d187ea0b42237c583000d11ae17a825f28c5119e1d58dcc88bf0d9c48c445da98216546f28d9c889f496c9c18006807f027401f444d889a1db4572444d889a113c566851b25be2804097856f04de395a227c51b0d321d8c39092df1a7a03143ef8583074e0a7c20980c122b111368bc8ad4889352842248371011e522c226844f15764e0c280444f88920002226c0011ce63a1a224d4a112e202d216fc8790eee193423786a7012e0b7c914444181da16aa21fc17909fa02da200c68f28ca0c5404c82690cc60a0417a862d2886473c024804f28060a6c60082d6875b397c1d643e3855e0eda1eac37121864b5a054cc3f01510f161ca885b20b20eae2c085850afa033a1bac4cf1141030e3a880c284e700740c3401b803609ca13cc01b04f10d5600d8354863f006c18f433780360cda067c01b019d087600d821c830f006c0c340c580360312003c01b000d002600d800886db006c3e943538036183a1a0c01b29650cfe00d8b58867b006c27242f780360bda17ec01b05f90bc600d82f08667006c637433180362e7218dc01b0e95024e00d8092860b006c44342f980360cfa176c01b12010b9e00d859a85ab006c4b642d380362d5a168c01b0b6d0ade00d8b5e841f006c1f1420780362d6a0e5c01b16a104e600d8b4e8197006c5a540b780362d2203ec01b168d019e00d84b880cb006c5a2406380362d02030c01b06a5013e00d83d4809b006c58e404b8036227a024c01b15f100be00d8af08043006c017401f803601f200ec76f00361f6c3458b548037012c471801b003e23ac0478049009e00742608935009a251c010806100ca02dc1ca9491060a0b9c545404b8272238c04780210092013c00e84c1003e012c05b8063072a081a031c01f199d0086024804f003a130400f801b11c6018c030806500ce072c010802711d623a447c88fb041e1e0c467877f2609008600f80cb0042252a065c049009e0074260893e8043072c00f808b0d22006c00e804f0092008447c88ed041e0fdc06582b71fce13342b288e6856f0074027804905a2147c17640218042238a0e5c04d11c6006c4778021804e007e027804b0a7a006c00f802111d20074471804f009250ac18388e70afa157c0654021803a34b200fcc970092012c47188090636013c00e84c1011e0134031801f004201940338377285613dc49f83e70a8a0c1c37987250afa1dcc1a6834f0c364b1c3a09214803b007409cc01b11ed026e1ba85fe803b0134471806100ce05d4009831b285613dc2bd903109e1006e0c68061009e006c0e5809b1a5a0b4c09c82b7003a160c027804b0a7a24a4471802100ce20241f3855f0e35007600d8061009e063404d813901560b4c031801d06790ade169809b1a5a013c0e5818d00c2006c09c80ab10120be415b42d38136013c02489eb0036238c030804f031a026c09c80ab170a34b402492c50096072c29e804d0042019c1698947129e24a4271894510120f9c2af82d50682263c13085090ace20dc4a642d58b06163496642d3809e006c0c6809b00c204e469681cb11c6012c2b889310abe0b4c2c18e451fd6149472642d38396013c024804b068232e428e851f0326344204dc06300c2007400d83310156026c169833c8137013c02581cb0a7a252c027804b039614f404d876d0ade250419988e30662249c2b18021003e006c00e804d126e0b540d489068667006c00e818d02f50cc60c6806300c2159419881c91012012c0e5804918f60d0428384028663013c02581cb0a7a063403180610e3a07240008592839733bc0e5409b831a026a0e5c1cb05a7018c03088b88397018c00e812311c6006c025804900c202ac198898e81371c744a1856f129d0136026806300c2072402688e3009e012402580270a7a3b442c4858b060e24fa026c09b11c6072c2b0804c8397013c0248ed0809b238c02780490096072c02682d30a7a20246ce893f0af637a441d8ce702fa33842518c6a85a70b4c471802711ed013602688e30666009c38e433385a6026ca15892f11ee195c0ba87011e2a24920e5c06103964e7403180670aca4064273947e85a70134024804b18f615541698332867b048c15b433380c2013c00d8049009615940558809056e16bc29e83318afa115215bc8e3003a006c0c6817b0092012c5f5840316ee05f41c38e9e809b01344bc425d83223482107c56111c5013634888e3009e012402593210ede3b443ed825d056e0cc416a838708aa013c02688ed11d623a447283f7041e3bfa198c8e32642))))) (q (q (q (ReplayFast.packedGroup 6 0x58c4ec801e804b0024607859f00aa306421c8025006625645c08163036200de3928550804b30540f48ba901c6015460c8009181e093c5c881410b4200945a98037183e054c5c080ff02fa070c3e787d10faa20d43d9905f10a62eb49bb8c130a36027a01bc24f172207a401b8ba8804b07a45d4824f172200dc60a81e917520024607802501ce2e8460e805518324f2c5c0817f049e2e4407f80e302821f943e787d10faa1ecc82f885326ee146c05c8c13013f0f2c8dc941d0936116c3eb87fb00ba30849589431013d00960f48ba9182a093c5c88b6f031e054c5c080ff03d602045a98169183a05fc0124169982a0024607824f1722122ca0e8c130482149460f4025849e2e4407f81e917522dbc0c78c150012303c02a8c19087205043f287cf106a1ecc9bb851b004a05a46094025883a00920b4c1092371054e02a93cb183102e660a81e9175205043f287cf106a038c0048c0f00aa306421c824f1722010c2d0859f083a02e41fd822502a6126c6168be3272e05a416382c5062507a60048c0f00aa306421c824f172207a428d857f183e14946099357283a46e433381090b4e39ba0f4c24f172200246078055183220f45c080ff0066305402185a30b42084445587b50f721de42bf824118264d5ca0e866703d2092c5a98e6f010212bc5b7424b8012303c02a8c19107a2e040198439182a093c5c8804302820be42d3822516de03643c841e98012303c1278b91182a015460c883d170208441208c13283a116c1e588ab0f6a1e5c3dd87e10b46167402e842b18420bb49588be3178607a41fc82710c0e2d4a120c5a10b3e131a108c055183215fc0c68009181e015460c8439049e2e4460f819516de302c07484af12ae0b3434d895300b20f2c9dc405580aa08445d440e5849e03945c841eb81b20024607824f1722010c0a085a30b421de40f587b50936128c0988c130a3646e2108c2a5042107ae2d185a1162901560da8547019d00262d0859d0012015460c84250a160f7c5c0845b0a0a30740f58c1508c62d4c149800683d7015460c8505028b11bc60e409f97f607ac5e14083849e00dc5c84055a7962e042878c1d0afa309201bc191183d00261278b91105220cc3cf87b1013e2ea40048419084a108c213841b183230546108c13006e2f8c02a8b81010603b40798b6f16a6063c4b79413055e0ac424d8b6b17a1020e1278b9102c60b9c12082fe80bf0d645e84055849e2e44128811d06420d9c8438bfa806f00242138c21084630542128c1900ca058c5c0850f0af63072004c145183200249e58b80804b16842cf82ca801300dc419809f1752020c0a28c1910521ecc41a824f1722010c0a085a30b42167c07f87751156146c012805f0496054c5b78be301022d4c078805517f6002403e8c150866304c165c4a307f50156118822b17862f444818c0a804b027c5d488330f6220c43f0824f1722015407080db01c62f8c5a98c1504a2002408e850f17f60c8460e81eb090a00945e1424b849e2e4404188ab0a36010c0a0805f02a62f8c1ad8c0a82a708d411b8bfb28623082041c24f1722010c0a0818f16de302c1ad8be301c2017c1148237045e2f44610808317850516178859f049e2e4441488350496304c01b8833013e2ea441888690fc2010c0a092b500e205845fd81531842051402f8231045608d45e18bd117c6074c2f388a71815092e29083fc828b168c2ce805501c2036c5f18b530b7e236413881e91785039628f8c1e813f027c60c850b0421027e192882d0f3220cc4148037049e2e4402181410b4616842c48c1501ca034407a80e901de017c5f18b6f16a6051411a822f27ae02045e88bfb178609c43ba809f01fe2e02072c589182a059c1928829106a00dc1278b9101ca304c2588c1e81cb20cc418824f1722010c0a0859f0b3a10cc165822500be03640728b6f17c6092c3f18c20864b093c5c884250846109c60c8c151842059c07b80a506da0bfe5e8835917f50bc62858b8085bf161c61242a58a0e30742c28c24849f0a949058b8100de4b4c12742a5835a302a007c5a10b3e107c00741d98796177c24085ed0bce07648b1829c826f10b409b815284a305f40bf8b53257e3072127cc190a0e001c60e4239a0be1e5c2ce8421283a2d4c22d83f883d7168c2ce832503d5054e2cf859d047210b43014145845208b45f182ed184105061278ba9028a2e440a58b8102a22fec0a98c1902820052127c06f1722050c108c83d170106f67c58e31032a354a0ddcf71032a352a096c3c91f09029e178825f0cde384415280a703f2007a054c12d13c217bc05489e2822b0f841d940a9825a278408a812d0376156c1d591c3137e111c05489cf0cf21c040de85f5221e229489688c5132e26348b883a90cd234e41cf82de837b26fc3268211221d02a62d68705015106ee09689e1137e045422d855d221e23143bb890d07b254fc34e8ffd2846539c04592b5259904b63b68097825a26fc08a85671aee273c2ce89e30e56111c33c864d07ba05c42368097017a509c4c688d30cda21e444786a7049e356a0cec0bd131905c6267883e825b1db409687450e16026437e89bf088e19e408a864d016a273c4f183dd0e5602f4a13898d11a6234446b87770dbe2004411846d049e025c22f412d8ace04b43b689e2825b02f4a13898d119e) (ReplayFast.packedGroup 6 0x38ec05c8dd301fe050c01980430efa141c3d98fab00d2001c02ed12501d209fc7c6400f801601540048fa5002a38ec05c8dd301fe050c01980431ece0d64782800f0efa141c3d98f8d1f5601a4003912501d20b3c9ec405580123e9405c8429084a10b420f8f9f1f263ebc7cd809b06da3d9c00a8e3b06b207647824035801600247d280b9002a38ec02f8429084a10b420f8f9f1f263ebc7cd809b03b20db416e400b80123e9400a8e3b0172374c0a1800b006a3e6c20f805d00123e9405c8dd30a0e3eac428800700123e9405c8dd30a0e3eac02a85831f3d015626580091f4a00d47cd841f00aa134c26a80a909820e9c4ab403580123e9405c8dd30016141c7d59237283a116c23f848b1f3e3314214803500be1e6442880a109a6356424d84ae80bf00247d280151c7602e46e9814300bb218c2a54035817200247d28dd30a0e02b2005c009002a3952004c0151c7602e46e98143185200240058e95009600d402f805d03861f3c3e887b30f5622ac08e851b09ea1c24185836926863d9c3fe9431064e08cc7d7405d80ba01b47cd405d801602e47d6809b1f3e0a8c02f805d006a3a5402580151c76374c07f8143094214945e681311ab21ee4a048853064501b605c800b0546017c219806d11b203c403e809f1dc501b602f800d045208dc1178f051f5e01fc771405f806a002c74a804b002a38ec05c8dd3028600cc021806d1ab2029c04d82a31f3e017c7d6878f094a1e8c42a911d017e116c17281bf1e59029e01a800b1d2a012c00a8e3b0172374c0a180330086070c1ed87cf00be1ecc7cf88ab0af6146c7d68fab0a4a143c7cd89111f2501b601a800b1d2a012c00a8e3b0172374c0a180a700be3e7c2bd809b1f5a3eac0e1850f0f9e3e4c3d988ab0a3614940368f9a80bf00d40058e950096005471d80b91ba6050c20e842b08463e6c7d78f93079603540e187cf0f6622ac28d805e81ab002c05c82a327d217fa053c03500163a5402580151c7602e46e981430066010c1ed877d0546036c3d993d5011e06bc4558e5f0a36004a01ac0d50017005471d80b91ba6050c019804302ce16242bf8f9f1f5600d489280e91f1a255c2d384af06b60b3c66284730936003478280df08ca143c11488551f2610742158f9b1f5e1ad447e8f671dc609dc0054035806a0e144c04035802a38ec05c8dd3006a1ea43d988ab0a36009c070403581c6071c2bf8fab1f5a16247cf81670172374c2878f930872007c01a856108e6023c0d094590c0e1d341aa8c391ab2029c0fc86cd001a1a8425281b6806b059c07181c70172374c2bf8fab0a1e3e4c21c801f044a3eb42c48f9f002a38ec0a18033008604740d08d5901b212943d08bcd198a3e6ca2c860726ae116c0fd8855006a4082071c98101c315fc0b380b920c611ca06dc0b906de0a8a06ace95002a38ec0c88fac817320f49e5831e80bf005471d9431211a0b7200ac05f1f4a0054633405f80de151c18f404b81b6012c662401580be01bc00a92d30b2d017e0d68f8c802b01bc18f806f1d2a017c969806f02ba035428d80150171035695a809a802b05740378e9502a2052c7b380151ba5017e07080db01aa038c7968cc51ab2136402f40b9831a02e40378e951f5a070c3e788270aed02e67d680e501ce14cc05c8f9b095206ac6ac40e780de0c7a05cc0b901ca126c7d685331f3612a43228d5881cb01bc18f91f700de126c7d681ab1ab212942548f9f1f3610c4207831f0af6514a05cc06f09363eb47cf8597094202e2071c0e101b603547968cc51ab250249cb8477090e0b0205cc4051f35003e7b3822b046a08c47828f2d001e3b8a056c0071f55027e1188f668107374c2c185071f55017e9248271010a039c056828705323b8c1c493970d820abc17a82c51f5e0e041af8f051f263e6c0e68a9125464bc2025c0e301c203547cf8f2d1ab250249ea866f08ee0a1c1c482c1272d00d61268faf085616247cf402b9f3e331406f816501ea00ac7d783f106360bb47cd8f931f4a118c4128fac805720bc7cf8cc501be012c12480351dc600ac7d2924124de38ea01ac04b0492017c041803480bf1e947cf8cc502ca017c7cd4083867646b202fc05528ee06340d094131ab1015624d84a3095e356201ac433085e48da015c419086610e47cd8f93078e118c487402586320d2a007c1d3212a3e32004c00f183200245c080250a0e0512004c009001f0b7c0124009804a00246078c19006a2d4c0078c1d278e00ac9798006806b00940048c0f09063792007c00f178600d40078bc30012303c1278b9117f6015461092b10b8600b41e783350b820a6c2f2805e80ab03940a08136806b0cec090400f8012303c0128437001e08bc1188be317f603e41a0400f81ca00941278b910282003c610842d026e2fec01a87d5184a16345d48107183d00d601a8009181e009421b824f1722010c0a08791111203441a08be2801f00940048c0f049e2e4402a8bfb001e2ea407b815f0522017a007c0e5006a00940048c0f049e2e44021814101b6003c609835903b22f4202ac0e5006a00246078025086e093c5c88043028205841b682e700ca2ea40688be30106060400781c3182608e43e840358012303c0128033170200d45e1803116a6015460c84830b3e25641278b910842386c60985410a42252202ac0f3086e)) (q (ReplayFast.packedGroup 6 0x2e04794770392008c094800b0062159c07b91a71b8a039a018c00b0046023c0e480f7291a043ca3b8d6f0d9a05b433e91870c31002e0948023011e0724a46810f00ce002ca3b803100121a947b94031806200243528fc6806303a40208009073e1a941c58d6100120e9407b8fbb001a08d4074834701ee12946ef814d00621d94214857f1f8100c601880d1223a04ac34e8c2300763ed2020c0090d4a334a01dcdc50f3a19a415340238252008c04780b9039203dca46810f00ce00ec020813b23be3322020c08f030637248ef8dd4807700ec011808f0b0a162c05c81c901d20344a46810f00ce002ca3b80d501fe060c23281070082372c8ef8dd6808300c4252804102aa10a49aa8855109e08d411582310f2e369c6d080a304e24d4207fc03b011e51dc005948d021e019c0e480d101d202e401180d50b1603fc6398c7f02aa31c411a84a50082023c0918c7723be2af2091c4290abe2152083c32f23be07c207fc023011e523408780670172162c2838cbd23be332a06ac08f01aa31848ef8c6281ab023c0c18cfd23be33fa01dc08f0b0a02e4a46810f00ce04a4047803b026d008e04780b9291a043c03380232706023c2c28fa70077477c1bd4023811e16142c581c901ee03a4068800b28ee008c9c1806f01aa376471e8fbd1ede35747dc814f1e6a00cc07f81950a3e10a411a90d08047023c05c81c9291a043c033800b28ee023c2c2858b01ee03a4087948d2706477c255832f011e514c068813100461a7455e81071f3a35547d0823500820c02011c1310ee635dc01d8dc50046050c1f581230bc20f8c36a4143995217ec1b940b9aa7e1db404781c901ee523400580e92386002435291d3280210547b980b90df105062c28008827732ec0c18dc8820f041c79341379f4e373c0c18cc0826305540a68df2824735cc680850b1ac504863188d8e8017023c005411d9f8606546ae41079942060c6d740f99a8212ba077c11d020e068c07180090b0a514c2c6948d01de098c9fb9459076e132485389ef01f1047608380e3001251643b083f4820f038ca2c8a5923b903e621f917281cf0dcc6f780b480a3285405f856100a1038e131946101c6129c3b9800881c7324c07180e70ebe0022078c1670aa1039e649899481cb28e45f68cf90322100a071c80523b900962e5802481c303ac11e40db819a036a06ec4610932266c4d8898703ca4e0c08782091dd23bb42878da4819b033496640dba00e37dc0c1860719d903660dd8e2881ab010c62340cd8a0e4ce205fca09130102e61798d608163207c1f384370b1d02b60038598814f26dc05489dc81431dbca7b409f8cd61d3c5db809b070e0284a8b85bf271630aa04ec45b013a51642ca809d08b6379204ec09f013a19b43a4874f072e116c04d808f234e1f7c67883ed0abe0284087948d278a029c02692cc814f19b412c8216813b116c9d9809d036a02865d7809f81364dfa03ad1a70cbe01d204ec45b01364ecc04e9383001207d43b2409d81364dfc22d93b3193a3b2404f809b011e027422d91a7291a0fbc056409f88b633947644075a7f24ec405893dd0d9a01d403985148137027c04c87490cbe1d341ca809b007e029c4ff81b9258e290c8c18ac3013a469c56b945307da0f742af8eab24aa335a04dc03f013e02643a4865f0c6a1d341ca92c7013602fc05080b8817f1db453240b9813600fc04f80990e92197c8c194fd15fe02e4516409b807e027c04c87490cbe18d43a6839523064b1c04d8a492032004c579837f1409026e04c87490c6a406404f9183258e469c04d8a5d28a654aa04dc74d072a027c009803f01321d2432f91a70172287c2ce8253013e02743a68395002600fc04c87490cbe191c3189183258e469c05c8a170722026a05cc1b90abe25aa04dca110abe0f744108d6519ad00fe053809b013e02643a4865f23064b1c01f918328a6469c1f6809b013e4b1c056d18f14b900fe174803f001a4ecc30a9477256a3272053c74d072a027c009809925ea1d2204dc09f01321d2431a874d072a026c050d0190025026e8c180990e9218d404d901915e5026e050809b23064b1c175809f01321d2431b86310e9a0e541d980a70cee1c5c985895113f5029e5638a4d141606e439f812f0e3e205c1b187cb041652140cb40a1a3064b1c17580990e92197c06e409f8136027c963819d13c5027e3a6839501321d2432f89a7258e262c12991a7139a16748c189b329fa277c9c489bd206213cc38284ac81370264a7e874881130e8c0044085819a1a3418e40838e5a22ba03fc68f027501b60fe8a6e80d306ac8be405f8c960b8a02ec57b08dd01560aa89f280970a2c044402b88fa0d24015403585da01942c7402b94c602d2014c0a9136900961a4812300523a6c012400f81d20694824400ba7160722004c00b0012012c74a4009801600246ac80d9001d002600580d100123e9405c8dd3005602142838fab286648da015c00b198a037c007cf9f00123e9405c80828017002400a8e5500be003c0058055006a21440048fa5002a38ec05c8dd301fe48dc2838fab00ba01a43dc80070b063eb47cf806d1ab20684015406d80123e9405c8dd3002a38ec45893552a263e6a015c6b506de3ebc01582370019017600a818d00ba036c44d405d802a017202fc00f001601540048fa5002a) (ReplayFast.packedGroup 6 0x1a7c160800c822320f428d84af00ab1a741a3893308f617f460881b5221e232441180d71796134434f80550785035e6f88fd30a163fe2022c2a9201638042858fe0807f00fc03d942b0006516400a851b0afe4f2c2c49033095e3ff46bd900f1ca612940ca8664807f50ac00a855b206601ec04980430ac2000c2c4854f095e40642af800b2066011401f830715d9024ea29903309ee4a9429e90850b1d01eea15800328b2005434e84f72a7e0eac2c5858d203240cc95286e70a7a50748219133178220f403c807b01a21a7404980d7022216cc32a4111aa6a1dcca50800a81af0aa410a40938abe0aa404981831bea14146f1409399d6141466d4003800600040498003075640cc00a94530066010c2c393cb203218ec222942b01ae05d42af811102d631ec1b7806c822312d46f693b302360b4405a40d78abe0eac38c864d2152234c3bb895103ce52bc25a409380060eac819801528a600cc02193cb2856024c4a88ac4812705d4503843d1b3a1e4ca0493b316020e5c4c14043a85600a2019c4f7254a14f484280ce800750ac18f93cb000601746f29033175e00a2001c31f0a9a0054a1585950ace15540019409037e4ecc04380ab08aa035c9e5926300660fa4004403380e61a7428d9263024a30bc85f8123067e0a5c6c68dd11afe076c3dc803300862f7c3c883f3186630f2001d42b022200a400a8093023e05d40b9818d0b2a15542b3831f2796153c2a6942b011e0d1c67a8de1054630dc34e851b0742049485f8123067e07b400184cd094a0aa46c040039bc215dc435886d0f6e214c001812109a504968f481ff07aa1e1461d4123a17e0cfc30941219bc230c469c9399217e30bc27488f319ed047e0888093063e4f2c34e942b035e428c0684111812605cc0b785950ace156c18f93cb0d3a50ac059811f011e04440d790a2823f2fdc4f1925913c1044604c875d062e2fc2049c111238e44a42ca85550ace0c7c9e580150d3a50ac28d811f01260e9c21d92e9076e14646114093811a13dc16484070a6212f404982790a760e7c621411f893630dc2608455283a26046f08cf5028e15dc211886b10da1edc429837909a504462ca85550ace156c18f93cb0a9e153400a942b09ee04448bc872323a6470c8c9854508221f7c1c382a30315044605393cb0d3a13dc15180ad07a202348bf91931862371428c8695006e19045d98041011102b66f0845502d5005634e8015021a0eac08440a78d3a02a408880a6802b1a74a1580152066034400a81ad203201bc09a942b09ee023c16a93fd019e37949688d96802b04d434e942b09ee156c2b383ab00ba05cc0ba855500de06ac0d680e723a644e49fe85c901a2023c13c83d7217e0c1c58d8b190cee1c0400a83a1015a34e4102877a822338144dc410da85640cc03792d3065643d2084c06f25a60c7a083c22118e903fe2c889570a6d03ce18a87e881db0c5444e406b84de482c87a806b00d9035692d844f2706164a056c099065a0a6a032cf252839008610c802080c71db4581404b81160c7a00fc065062a007403186cd1a9a012c0b1801f00e64b5c031884c803f007c173887680970c5400e80630d9a242c025406380c64f2c032406380c6019600e80ac80c70c5406a831500974b5c1a6401d803a0022024d16701da1434042401d82ea13b400e84df0c8a160427386b70d861ab404c82d128a6024c1f3892d212623fc597401d809209543af804b003a0c7a025c3150fd60b6c44e4049862a026414d84fd219a024c35b85570249009618a80990b520094084804900960e0ca22946103f203cc19e92aa809704340128841062a04248498049003a18ec04a804b12be0d2c08281f908020edc0d6810703e61ebc5b1955080974d941bb402580920c540868175009600941a5829527320934a624025821a05d4025801d0212012487a806321260edc51f83150132015c47f82d700ca03549cc8024809704241c183152126012400e8a3f076e43d414e8063024203fc0258294821b0424849801d0d5a1af431c810d292206b4083892c821b042435b86c30d5a0c548498049088204e407f8b2e821305d43218049003a0ffc073c00720310126024800880c70234312853c8097424c04c82c303a64174942872504060434200404980e2007418a80990d5a1b0c35e86b7009605840ad83510092039c31c84fb020e524406482d703a641740319218820f1ebc902810681cf056c03b826304da09a410d9215240a1f1a024c04b062a05841a8815b09b61adc356801d039605dc9a6804880971adc35e86ad003a0c5404c895f0696055c08f804b09ce039c91a804903aa18e4083d1630a79012635b86bd0d5a01dc0248281285e4852073c6b70d7a1b0c356807701c614f4a0e921511fe00b49029084803b0c54674816302720c540b180e7003a161c6cf824d10ed0076083857b02ea424c2c48967057e042400e8de50b0e371c0c5410982ea5424083c31501fe058c07381750d1e09a416b84df0c8903fe11f823b0695039e18280d584921f12068c02906e502ee1d0800881730bf4a3340a388ce0022033c3af0ed101061f087df04f100eea1584530aca199c8b990e71016136424a9453010e044c1f2835d041e042413393ba80630d344af83490222197430e402b817611e422b81d321f1008ea36865d0055))) (q (q (ReplayFast.packedGroup 6 0xf634e802b00060ae2015c02b016a000c5188037145e1e4c4c040378ace026a015c03700561a744c080090ace0e5c04e89ed140e0ba404f947d001900de01580030ace00ce50091a7144250e44f68449130100ae51789812596231c3e188c310b20c84015942b26fe281c05f811b1bfa01746f88185031206d4231803d000d00ae0018a310e06192c33b813d237500961c9800880072604a9f91c3144a167c3b68a2f0c961c0498688c5118621140018015004a286450984f501061a5ca008d3d08a628041d4805d12ae1312012c76d145e1c048e18a250b3e005450c84f50f12020c4fa90e11401000e001804a80475234087861a802b011400a803300ba40641698175004650ac27b8025033e01a40d6831f17de350c9e582d506e200da012c4ed09de406431d86430c6a514c81984f70126153c09c802b004a1bcc30690850a8900ce00a805d00460054a1590192846459c0848de5012616249e58033076601b40c540338046042404980150b121534a159033006618f43a384f08067008c0848093279600542c4854f0a9a514c80c8095003640cc27b84ef027200ac017803305fa305c1cd8008806718d4a62860d06a61cf2015c63b0c860094a6280a518810096198823d048617c437981de804700542c085870b1a40cca29803300460434361877101ce50ac02b91a122ce042c04a863b0c8618d430e8059030e009407983870bd600ac03589810002265c62a88ad04fa2ab42ae89c080b346849058053827e2662011d42b002a16046f285870b1a40cca298033035a06ac0ba84f70216081c073809500060dcc3b886c30266084c0118371027e0e7c7ae40238c86032c15b81ef04b2077c1d081dc802b50ac27b801500a654fc1d59019206605d4169816f008a1dc4011854d0a9e162c6a193cb0002016404782d501f61c949fe807328120aca039c63b03660ec417b8d3f0c32362202cc9e1136a1c644df949b221d008e02980450ee200541d582d302ea40cc067806f038a008c0d1926524e64ad4713889d027e3d72029c00300a60156391819b06e5014e02985950ace0054022817500aa0114a1580152646014c2ca80cf0a9a159c0ba93cb00b205cc1d892e1074202e433980731d46428c00680ab0772498c7b9407393c627844da87192a49016617e80ba80a700540d1932325ee50aca2c818d0a36014a02ace470175014e7e38fbb1ac2334c06f84a501024ab200ac01500de010e96980ce802b13dc00a8043119640c422983ab22520ecc1db85cf071e05dc0bc869b053e0e9c2d2821d059e077c02980cf0a5a17143884053802a13dc0219031075644a41db829f06b61a6c8d591c7008a043c2e940438006010c1b9404d870e0022022c00306e5010e00a942b26420ecc1db8043019e15342a782f7008a15f480c802f1b124f2c8ef931112be06649d9806d130204fc4594045a6420edc067854d0a9e0bdc1d9838f147e50ac2ca8e470d961b342b393b30cba014c2e781790e220dac064921700e6174a021c0152642523401191df0011008e27b85850b16514c150401580060dcc00a80230086406431d863528a613dca46810f054201142c586ca808b0134150404389ee16142bf948d021e4a9415091ed005a087c63a402389ee40c400180150b0a15fca46810f09ee4a948f68373107a010c546826b0d1a198c35f80230ba5010e00a883d021e47b427b92a503b631d200ac015019e4b5c126854f2732000c02190191b120dca021c0cf000615f401fc6cd06e50056067942b002a15f401f8981185600246c193cb214500fe06780150afa0c2201cce291cfe06447b84015819e50ac80c8d432796005401bc13f1ed23dbc2878db8802b406431a863b2066190c04a94530036026490b80cf27960d3c82e90f90122165400a942b0d0e02fc0728d43006e143c13040378d0e357c05f40158dc2000e01c854f0a9a1a740018635203201741d58567285600fc00a93cb0c6e18d431891c71a9e016425f85190c2602342288531176216e41998513011205d400d40158d3a000c31a901900ba00e42bf942b002a00fc02293cb0a9e153431883ab0ace18dc02182a300aa01ec5d885bd0b7216ec01b92e70fb100de27b8037067e182c1d1407b8e22184c8d88123242e00dc2f9808f0816006a02ac08d02e602b2022d3b3010e02ac3348dc4807f000c31a90190c620eaca15803f27660a34004403f800618d401c90190a9e153402e83ab002a00fc02280030c6a00e49e590190afe18c41d5805d0ace0054a15804305460a1402a8d71015901566b89180808b353c1ad80eb01c201f463a403f800618d401c93cb203215fc1d5805d002a146c6bf8c311b1a37445b08043173e064424d92668073000c318863520320eac02e85670ab618dc00a942b09ee4a9429f853d24ca001ca0e883d0072011401f895703420d6c16281a718e9011641e94590a7a5074373869d098a00fc02a8111008901565d88b250b9900fe00689f11b1a142c1b04039907a5164a0e86310fe218dc31a869d086a186c8cc828320ee1e344858247001a2ec40ef808902ee05e410e84af014e46a406b8039023602d201ccc831b4a370c6d580391a09000e00a869d285613dc28d800328b201ec01f92a50dce14fc29e80930ace01742aa883d283a44cc3c68045107a24cc02a80d712ae) (ReplayFast.packedGroup 6 0x1584229801f00be014402b405f82f2007c378855300f6022c81a805f1651022e1b9807d2a7e1e4c594407b89be1a3454680ff1a6e031a02fc10100f9015e03e83e10ab245cc05a83ab15e621bc08d80c5118e06d46b5405180fa1bc40068b2908a615642ad83ab00ba03143808957057a13141b98693106e2c8200fca1900fa015c134805f08f2191c0bb87010ac2007c72f805114ae1bc40dc873522e6231c27c8af2803f158405a8127241e046c46387c3030a06d400f8dd880a301f42b0870101362ca450c83e100a213cc38c826f038218841ab8e3c80bf015c1d48b290e3201f4134845308f250f449d8793118a189c1b987770606025432e8a5715e60ca458f405780fa2b5402f8b2923f22064464953f00b212cc02b8af30ac603f202fc69b00fa114c2b0947314ae132423a8de700be0dcc33b834480b754fc19b401f87560312003d53f22e20016a9f91d3000e1d9c00287db221229840308013138e26f44d389970686274a003c2552a7e474c030800700f6016c00f80c4800f016ca9f8a61000e15fc8c9888480c354fc8e9910914c201843b38005041901860458061003f528c00f408baa7e474c0254061aa7e474c045800700b754fc1004007aa7e29840c6805b2212474c02e80070ece00143ef8417294633c4183822303ae2a0a02dc06124a2001a006c005070e016a002d53f21c20034002837124c6397c05740058e42003400281752a7e042463a400d82ea54fc3908723001a30ac929810f020d0036a9f800d14c205d48c9872306e2498c9a08e5f0fb641bc22a81d0813754fc87040998346397a04bc19504b902561d9856b076d01462a983e0802f005c0284093802e35f2048c0170d49022600b87d8810f005c2214083802e0e82040c01713c101f600b8b2680f7005c5154075802e19c2039c0170e2101b600b839e80d754fc03590e1089901ae96f830f26421a2c380952903361bc4389872100d61764036865700e6295c59092091c8e0bd423a922b220e17d48b388830c52210c2ed4073a6424b7ca94819b0de21c8403582d880db0b64579406b8ab61574818945315e6281c57d8aeb04de105c2fb401f803e000e0018372803f005c517868b01424c84a9f8a19140e443c46191c3003e28943028a00803f019ca9f800d21c227d400f82e11426535c4f64067802e28ba00fc68b0142281c32b9321143213d4380953f0e52111c8e190e1144a27d43f98e4913da02d41c980ef003d018e00b83a480c344c4928859880b754fc0044059802e02ea01ec4530079015e26f868d2a7e391c0334053802e18ac0594045802e0e7c004403d8ab213fc30e40378132018472f403389ee081a00bc76d002d00a606692cd1bfe3f5a00bc03700c600a401e8567002e538c02c9453016200cc01e865f04d6159c10b803509de514c05894e30b1241bc322809b26fe07d402d80db130204fc06c40358b2a163c6b78e0d02ce00d2019c075013600cc30b89b4806701d404d839b0066011423481f51f8901161c38cd280670e1c7da402980c600dc02c8017007a159c04d8033005203542b3803d27662eba014c03300ae016400b8029007a159c04d8981133a014c0229033117e164c0fa91f70611014e4e6898b044e40940f2887f10064a2a022c0a9008900ce00b805700b200f42b3948d01364e0c1f7803324aa014c2c480dc80a700f404d80479a76014a019c09b0016059c06d4029807a159c04d80b4802f00f42b3809b016a00f42b380590cda1d2437590310e9e0e5c0238029006602740dc80171589011e02c8567007a19b43a486eb20621d3c1cb8373008e26a44df825b00d300544e34047807a159c33687490e9e0e5c375903101360274562843d15d6281c186923d04b606e44098af30f92200480c937f14fe21d422e845905ea078402340638ace00f44f1809d00c6016601e933c806f00f401b85670136023c4f1403782ea00f401b86850d0601640478567117e265c3f382d30e8a18fc4df4037807a00dc034808f007a4cf42b388bf136a0dcc3f380970dd6232a034c06900ae197c047803d267a159c45f80b5136a0e6c4e78217061a194c2ce84450c7648f49c78399102a095c2fc887b132e201c235406980b2023c4d44059807a00da02bc03d230d01164dc80bd130d00f6000877106e600f40ce803d0ee20dcc02280030372005438c953117ce295a022c015004d005e186837d087a157c00b403d8ee20eac96383730e3200f41cb8045011e000c0dc90a911ae208c09f83bc808b005405a89c7124226a201ec0150e321dc41d592c7016a19b41b9872b1aee2eec01e89c7284e0bbc4e7403d8ee20eac96380b506e6023c00181b9029221f2015c4712061000e0228981000628c4015803d145e0eac02b866b17361124081404593020164022405793020114500805700b3157c5034057930200ac01e8a2f0756000c518866b089209144f64045807a28bc0228a070cd600ac1d580031462260422489ed048a28045cd9441016901160018a31284e00f451788d3119e40b402294a100ae02d491e8a00808b21e43f6864d08b600ac01e8a2f0756000c518867713da103402282e9144209ec1328f0e80af2604a508397016a4dfc08d80a2808b21e43f68981008a116c0018a310cee27b420682e9219209ec69185b1039d011600181711461)) (q (ReplayFast.packedGroup 6 0x514c0588028801b043c060906f291a023400d800f02ee09a43cd800d1e8d006e046800b0fbe0164065889d05120d3a00cc087000f017c00a80070142006403891a5003618fc04c8079005a029c209821909121bc41d590308037001c050808d0756514c0154019800e0284053807b07564bdc8198b7d0b21001e03d805f0036033c00c81c900be001c004805f000e01ec00d80cf107a0594059807f002a004404a8077004e00c41c380a7007650740398089014a31d2013c00b010600c200dc05f002a029c03d801b16fa059c2ca401b8142005469b91a500f6029c0468553016601fc695807300360b1c2bf800307a60c2200dc03f0152178c204801b0535001e04580b2800b0094003953f130a001402d9129291a1f7c2098d3d00ba0e9a012c08f2a7e265402a800723861bcc012831f1a5634dc96b8027009a4f2c67887df0016087ca9c834d014e020c8bf8042804f001c02a803c804b015402280270049011600387df107a013404789950de654fc8e18cf1021e5234005821f015a22740538083095e010e03e94c8803b00746af4039859a4f62017c5051f65009600380228043003c0044005aa7e014c002401d812e34340c98e08801f05d4012801d06e204fc0228003005e013c007803901d207240b38db900423db402b83ab0a0e3dba007c045003a04fc1b88025009e003c010808b0092010a027c00301b201bc6d68d4a805f000c82693830071009601281af005d00960ba801d0122001c1db804f010e01ac0518024809f000c00e8371027e011401781091aa206547174045803a04fc1b88f6501223dc201bc003063e47dc033402f870e0dbc0324025805e02d200ec2630726424c01280870116007402280ab013e473c01b817506de01b405a809d009e01a408a85e5017d01b613183930146424a022c025010e0e4c03a807d00d2011496b93cb12bd01a61318393212602e41db40679a6e01a202bc08b010a01240574021810e04fc1d6401f870e0072006d07108120082005c0c3018e00340118067018a4e0c02b87df00da523400581590192516400f85b4819304dc00180c9019a40c495440cd8de244441ce83b28193032406681951b0e060c64340cd99fa060c63040c99f4232fc7cb8dcd1aaa2f5c71b40c7818601b40a040ad802a470c209409b815a14dc349809a806700440858032818b030c9c1802300ae1f7c036948d00ce031401d83e7025a3e22062c06d0046030c02b800b02b2000c25781bc818701b402b8003018620341b7898281870dc4011806d018604fc13a40c380ae0414a9b904d00da260c001406782ce002a001c0671402001c00140679302030c03385610aea019a061c70100cd02fea688372803300641b940bd8d3a528a01ac03506e5007600e8372806300c41b9404980920dca042c08506e502ee70a8372817309cc1b940b585020dca035c06b06e502ce1358372815f391c1b940ad82320dca055d46106e502a615d8372814f140c1b940a591fe0dca051ca3f06e5028615e8372813f51141b9409da63e0dca04dc69d0c35021e34e808681331acc1b940958d1a0dca047c68b06e5022e3318372810319841b9407f8cba0dca03ec2f506e501ee26f837280eb0bec1b940518d3a01d2006c1a101f1000e0068002800b0144002406b84ce01fa034c18d01a500ee2b2803b01850036006806680cb0d6c0714051aa7e014200fc11322e5006607b80f501d20462006c015146204f4006898107563464a1e856113ea22f480f833909be0af4281845306de11d470a8065081a281c65f91df0031003634e806711ea23c40068a070cc254a4273942b14460c441358a31003e4a748dc8a13067215b446988d1119e211442f877f22aa28849928a25116e19fc1e083f7045a10b42a48d6d24ee3fa2006c067001a28c44c0952f117a407c15a82bd04d6140c1b786630cba4d5c5ec8895144100360cd800d14021a2c3f8801f29f2019a031c28f069d018608e8e3c808b0e4c04c8044809b0014003d53f009a001a02fc01502ea00f202bc08f00450026031800880a3003481a4045819e0c7c00e8086807b004c011c0810046278c01e811706e500f6022805704be18cc02289a90046278c4df806910c21e0c05a88cf0efe45544e78d390c120142011c05700d6015ca9f9179138e4b7c4c0812f008a00f41b9805f130a0cdc92980231cb234e461f405f8986034202bc06900ae54fc00389970a360ebc02991c303c5015e4f18997089626a2028ce4f13a9011602c8087131a011402c89a900020ab415586dd137d01164d480590002260400a89c70ae2408a01ec087008900161d78004803f271c013803d143201f402b8b290292014400f85dd15a9015e02f805706e5017e01e8a1900fa1a74325805f02922ca42b0930d035222f45439041013647e456a403d807a017c582806100f62ca2030c0072a7e00241c38ad5007a0dcca9f800900be2c1450c807d010601b40dc87c9150e1a64264825f079a2bcc3c08b1e80bf0dcc00f808b16520184a9f805f2069022e00f8a870cf601f4325834500a22b5201ec03d0372286201ec057165200f400f808a807b015c594803d011701ec582403d950e1a3402b8b2900fa150c52b866304d601441d5803c80f7286403e8a7d0fed015e02b80070336017e00683ae80af01ac03e405180fa) (q (ReplayFast.packedGroup 4 0x440427f8607001e05ea000c005000e5234a298013004a0f9c00c8cf1002a00cc00d84af0b1600041d980168033001c41e948d28a60f9c00c801d0b16011a00ec007291a004c01a858f203203c200cc007291a005400c801b81e2163a00cc00528a6001ca46801500220f9c41e84af0b16000400b838701d9005e0018061002e00bc7df4013802605d400a8007000a000c92984af0032021c63e401980260e341c38007003220f444e4013800a001c00a8023002612bc9298003010e31f400380150046004c08791ed010e01646788005095e002c1d983af20f253bc8e1821f29921bcc41e80631139001e00a80068033002c00780870011001e02f8005000e19146c580ce800f006400d805f000e000a00dd53f0095001e003801d031a477c00389828033001c02f8003003a001c4c1818d004a477a006c093070e02bc1da400780be09ba002c05f000a001c043800d00be0edc003800d00be005401b80bd107a255c01d810f291a006402e85890035006604d8c22801b005402f803b0006114c1378019001a0a7c823845500ba1624a0e883d0051003600c801500be00ec003808d0182003401c847908a60ecc8ef800f0012014449681f70b8e10fc05b86ed0081003602f8019002a09bc01d8003000e0c2441e92f702ce00341d3805d0037) (ReplayFast.packedGroup 2 0x1075600240038013004a017c00180010aa620f400284af00ba0eac00a801118fa0454379800d11390026010800a8003017c0098007000a043ca4684af000216345a68003004a31f41d9800f003e0022000c013000e000404091730176)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32550 : (runProg 6 (evenMask 217) (s32550,get4 s32550 0) p32550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h42 h60 h64 h77 h78 h91 h96 h106 h109 h111 h112 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s32550 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R Z7842 u64 64),(R u1 Z4 1)⟩,⟨Z911,(R (R Z4976 u60 60) u124 124),Z911,Z911⟩,⟨Z1796,(R Z6498 u31 31),Z1796,Z1796⟩,⟨Z2679,(R Z7172 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z176 1),Z3784,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1101 u30 30),Z5262,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1962,(R Z6745 u111 111),Z1962,Z1962⟩,⟨(R u53 Z2819 53),Z7439,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z410 u13 13),(R (R Z4178 u60 60) u124 124),(R Z410 u13 13),(R Z410 u13 13)⟩,⟨(R Z1230 u96 96),(R (R Z5705 u60 60) u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u42 Z2140 42),Z6897,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R Z7594 u30 30) u111 111),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨Z667,(R (R (R Z4748 u60 60) u78 78) u124 124),Z667,Z667⟩,⟨(R (R Z1472 u13 13) u30 30),(R Z6129 u30 30),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R u112 Z2494 112),(R Z7036 u64 64),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3333,(R (R Z7731 u64 64) u111 111),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u91 91),(R (R Z5044 u60 60) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1828 4),(R Z6561 u30 30),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2722 53),(R Z7229 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z250,Z3826,Z250,Z250⟩,⟨Z1122,Z5339,Z1122,Z1122⟩,⟨Z1982,(R Z6819 u30 30),Z1982,Z1982⟩,⟨(R Z2880 u64 64),(R Z7459 u31 31),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4410 u60 60) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1288,(R (R Z5808 u60 60) u124 124),Z1288,Z1288⟩,⟨Z2198,(R Z6937 u31 31),Z2198,Z2198⟩,⟨(R u121 Z3036 121),(R Z7645 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u77 Z733 77),(R (R (R Z4796 u60 60) u78 78) u124 124),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6230 u64 64),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7083,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3384,(R Z7759 u30 30),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3672,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),Z5103,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),(R Z6642 u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),(R (R Z7264 u31 31) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z317,Z3875,Z317,Z317⟩,⟨Z1158,Z5523,Z1158,Z1158⟩,⟨(R Z2025 u111 111),(R (R Z6845 u30 30) u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2904,(R Z7480 u111 111),Z2904,Z2904⟩⟩,⟨⟨Z546,Z4548,Z546,Z546⟩,⟨Z1331,Z5923,Z1331,Z1331⟩,⟨Z2239,Z6974,Z2239,Z2239⟩,⟨Z3199,Z7665,Z3199,Z3199⟩⟩,⟨⟨(R u32 Z772 32),(R Z4857 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z6358,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2601,Z7126,Z2601,Z2601⟩,⟨Z3455,(R (R Z7790 u31 31) u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3725,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R (R Z5187 u60 60) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1935,(R Z6721 u30 30),Z1935,Z1935⟩,⟨(R u117 Z2782 117),Z7405,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4039 u60 60) u78 78) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1184 32),Z5582,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u112 Z2065 112),(R Z6866 u111 111),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2927 57),(R (R Z7522 u30 30) u31 31),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4706,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u27 Z1366 27) u31 31),Z6014,(R (R u27 Z1366 27) u31 31),(R (R u27 Z1366 27) u31 31)⟩,⟨(R u42 Z2367 42),(R (R Z7008 u31 31) u64 64),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3246,(R Z7692 u30 30),Z3246,Z3246⟩⟩,⟨⟨Z864,(R (R (R Z4901 u60 60) u78 78) u124 124),Z864,Z864⟩,⟨Z1741,Z6450,Z1741,Z1741⟩,⟨Z2646,Z7148,Z2646,Z2646⟩,⟨Z3495,(R Z7817 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R (R Z7847 u64 64) u111 111),(R u1 Z12 1)⟩,⟨Z916,Z5000,Z916,Z916⟩,⟨Z1803,(R Z6530 u64 64),Z1803,Z1803⟩,⟨Z2693,(R Z7193 u31 31),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z207 65),Z3792,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1107,(R (R Z5300 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1967,Z6760,Z1967,Z1967⟩,⟨(R u117 Z2833 117),(R (R Z7444 u30 30) u31 31),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4220,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R (R Z5740 u60 60) u124 124),Z1235,Z1235⟩,⟨(R u42 Z2150 42),Z6906,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R Z7604 u31 31) u64 64),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R (R Z677 u13 13) u30 30),(R Z4759 u78 78),(R (R Z677 u13 13) u30 30),(R (R Z677 u13 13) u30 30)⟩,⟨(R u77 Z1479 77),Z6150,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u112 Z2498 112),(R Z7044 u31 31),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3341,(R (R Z7736 u30 30) u31 31),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R (R Z5051 u60 60) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),(R (R Z6567 u30 30) u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),(R Z7239 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3830,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1126,(R (R Z5387 u60 60) u124 124),Z1126,Z1126⟩,⟨Z1995,Z6825,Z1995,Z1995⟩,⟨Z2890,Z7463,Z2890,Z2890⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4480,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1311 u30 30),(R (R Z5815 u60 60) u124 124),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2210,Z6941,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7649 u30 30) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z739,(R (R (R Z4823 u60 60) u78 78) u124 124),Z739,Z739⟩,⟨Z1594,(R Z6309 u30 30),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7097 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3412,(R Z7764 u30 30),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3682,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),Z5134,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1900 117),Z6666,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2754 53),(R Z7277 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z329,Z3879,Z329,Z329⟩,⟨Z1165,Z5536,Z1165,Z1165⟩,⟨(R Z2029 u111 111),(R Z6850 u31 31),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2908,(R Z7485 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4609 u60 60) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1335,Z5970,Z1335,Z1335⟩,⟨(R u42 Z2246 42),(R Z6981 u64 64),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R Z3205 u125 125),(R Z7672 u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4874 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1680,Z6382,Z1680,Z1680⟩,⟨Z2606,(R Z7131 u30 30),Z2606,Z2606⟩,⟨Z3462,(R (R Z7796 u31 31) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3750,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R (R Z5191 u60 60) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1942,Z6726,Z1942,Z1942⟩,⟨(R u117 Z2786 117),Z7421,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4080,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1197 32),Z5654,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u112 Z2071 112),(R Z6873 u64 64),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2932 121),(R Z7545 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4711 u60 60) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u27 Z1396 27),Z6030,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u109 Z2382 109),Z7018,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7697 u31 31),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z887,Z4912,Z887,Z887⟩,⟨Z1761,(R Z6458 u31 31),Z1761,Z1761⟩,⟨Z2657,(R Z7155 u111 111),Z2657,Z2657⟩,⟨Z3527,(R Z7822 u64 64),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3591,(R Z7851 u64 64),(R u1 Z17 1)⟩,⟨Z940,Z5008,Z940,Z940⟩,⟨Z1814,(R Z6538 u30 30),Z1814,Z1814⟩,⟨Z2705,Z7198,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z214 65),Z3800,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1114,Z5308,Z1114,Z1114⟩,⟨Z1972,Z6782,Z1972,Z1972⟩,⟨(R u117 Z2843 117),(R (R Z7450 u30 30) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4246,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u57 Z1253 57),Z5745,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u42 Z2157 42),Z6910,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7635,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z712,(R Z4772 u78 78),Z712,Z712⟩,⟨(R Z1495 u125 125),(R Z6193 u30 30),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z7070,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3355,(R Z7744 u30 30),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3639,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5055 u60 60) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),Z6606,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),(R (R Z7248 u30 30) u31 31),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3839,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1135,Z5410,Z1135,Z1135⟩,⟨Z2004,Z6831,Z2004,Z2004⟩,⟨Z2895,Z7468,Z2895,Z2895⟩⟩,⟨⟨Z515,Z4512,Z515,Z515⟩,⟨Z1317,(R (R Z5860 u60 60) u124 124),Z1317,Z1317⟩,⟨Z2223,(R Z6945 u64 64),Z2223,Z2223⟩,⟨(R Z3179 u64 64),(R Z7654 u31 31),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z748,(R Z4843 u78 78),Z748,Z748⟩,⟨(R (R Z1601 u91 91) u96 96),Z6322,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2576,(R Z7109 u31 31),Z2576,Z2576⟩,⟨Z3420,(R Z7772 u31 31),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3691,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u53 Z1027 53),(R (R Z5145 u60 60) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1909 117),Z6682,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),(R Z7287 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z334,Z3883,Z334,Z334⟩,⟨Z1173,Z5553,Z1173,Z1173⟩,⟨Z2046,(R Z6854 u31 31),Z2046,Z2046⟩,⟨(R u57 Z2914 57),Z7490,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4681 u60 60) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1339,Z5986,Z1339,Z1339⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6991 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3209 u125 125),(R Z7681 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4893 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1698 65),(R Z6409 u30 30),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,(R Z7135 u30 30),Z2610,Z2610⟩,⟨Z3470,Z7806,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3757,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1076,Z5223,Z1076,Z1076⟩,⟨Z1949,Z6736,Z1949,Z1949⟩,⟨Z2805,(R Z7425 u31 31),Z2805,Z2805⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4109 u60 60) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1209,Z5675,Z1209,Z1209⟩,⟨Z2079,Z6879,Z2079,Z2079⟩,⟨(R u121 Z2937 121),(R Z7568 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u77 Z639 77),(R (R Z4723 u60 60) u124 124),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z6066 u31 31),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2420,(R Z7026 u64 64),Z2420,Z2420⟩,⟨(R u112 Z3304 112),(R (R Z7702 u31 31) u111 111),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨Z894,Z4932,Z894,Z894⟩,⟨Z1765,Z6478,Z1765,Z1765⟩,⟨Z2661,(R Z7162 u64 64),Z2661,Z2661⟩,⟨Z3536,(R (R Z7831 u64 64) u111 111),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,(R (R Z5026 u60 60) u124 124),Z956,Z956⟩,⟨Z1818,(R Z6549 u30 30),Z1818,Z1818⟩,⟨(R Z2716 u124 124),(R Z7218 u31 31),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z237,Z3806,Z237,Z237⟩,⟨Z1118,Z5328,Z1118,Z1118⟩,⟨Z1976,Z6787,Z1976,Z1976⟩,⟨(R u117 Z2847 117),(R Z7455 u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u42 Z453 42),(R (R Z4303 u60 60) u124 124),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R u121 Z1271 121),(R (R Z5750 u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2162 42),(R Z6916 u64 64),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7641,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z728 u13 13) u31 31),(R Z4782 u78 78),(R (R Z728 u13 13) u31 31),(R (R Z728 u13 13) u31 31)⟩,⟨Z1544,Z6206,Z1544,Z1544⟩,⟨(R u112 Z2506 112),Z7076,(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3375,(R (R Z7751 u30 30) u111 111),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3645,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),Z5071,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),Z6622,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),(R (R Z7254 u30 30) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z302,Z3866,Z302,Z302⟩,⟨(R Z1154 u31 31),(R (R Z5415 u60 60) u124 124),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2013,(R Z6840 u30 30),Z2013,Z2013⟩,⟨Z2900,Z7475,Z2900,Z2900⟩⟩,⟨⟨Z541,Z4540,Z541,Z541⟩,⟨Z1326,(R (R Z5867 u60 60) u124 124),Z1326,Z1326⟩,⟨Z2235,(R Z6970 u64 64),Z2235,Z2235⟩,⟨(R Z3183 u30 30),(R (R Z7659 u31 31) u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u32 Z761 32),(R Z4848 u78 78),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u32 Z1623 32),(R Z6338 u111 111),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2597,(R Z7119 u31 31),Z2597,Z2597⟩,⟨Z3427,(R Z7783 u31 31),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3710,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1039 53),Z5163,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z6710 u64 64),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2762 53),(R Z7292 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3987 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1179,(R (R Z5574 u60 60) u124 124),Z1179,Z1179⟩,⟨(R u112 Z2058 112),(R Z6860 u111 111),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2920 57),Z7510,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4697 u60 60) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u27 Z1349 27),Z5998,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R Z7000 u30 30) u64 64),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R Z7686 u64 64) u111 111),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4897 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6422,Z1712,Z1712⟩,⟨Z2634,(R Z7141 u31 31),Z2634,Z2634⟩,⟨Z3488,(R Z7812 u111 111),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3778,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1095,Z5247,Z1095,Z1095⟩,⟨Z1955,Z6740,Z1955,Z1955⟩,⟨(R u53 Z2809 53),(R Z7431 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4116,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1218,Z5696,Z1218,Z1218⟩,⟨(R u121 Z2123 121),Z6884,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),Z7580,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u109 (R u77 Z645 77) 109),(R (R Z4728 u60 60) u124 124),(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6082,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z7031 u111 111),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3319,Z7714,Z3319,Z3319⟩⟩,⟨⟨Z901,Z4950,Z901,Z901⟩,⟨Z1787,(R Z6491 u64 64),Z1787,Z1787⟩,⟨Z2669,(R Z7167 u111 111),Z2669,Z2669⟩,⟨Z3543,(R Z7836 u64 64),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R Z7843 u111 111),(R u1 Z5 1)⟩,⟨Z913,Z4977,Z913,Z913⟩,⟨Z1797,Z6502,Z1797,Z1797⟩,⟨(R Z2690 u60 60),Z7190,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u1 Z182 1),Z3786,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1102 u30 30),(R (R Z5265 u60 60) u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1963,(R Z6747 u64 64),Z1963,Z1963⟩,⟨(R u53 Z2820 53),Z7440,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4198,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u96 96),(R (R Z5706 u60 60) u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u42 Z2145 42),(R Z6898 u111 111),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2953 57),(R Z7595 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z670,(R Z4749 u78 78),Z670,Z670⟩,⟨(R (R Z1473 u13 13) u31 31),(R Z6130 u30 30),(R (R Z1473 u13 13) u31 31),(R (R Z1473 u13 13) u31 31)⟩,⟨(R u112 Z2495 112),Z7038,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3335,(R Z7732 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),Z5046,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1831 4),(R Z6562 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),(R Z7235 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z251,Z3827,Z251,Z251⟩,⟨Z1123,(R (R Z5360 u60 60) u124 124),Z1123,Z1123⟩,⟨Z1984,(R Z6820 u31 31),Z1984,Z1984⟩,⟨(R Z2881 u64 64),(R (R Z7460 u31 31) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4411 u60 60) u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1296,Z5809,Z1296,Z1296⟩,⟨Z2202,Z6938,Z2202,Z2202⟩,⟨(R u121 Z3037 121),(R Z7646 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u77 Z734 77),(R Z4814 u78 78),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R Z1551 u78 78),Z6298,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7087,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3385,(R (R Z7760 u30 30) u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3674,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),Z5111,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1865,(R Z6650 u64 64),Z1865,Z1865⟩,⟨(R u117 Z2751 117),Z7272,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z322,Z3876,Z322,Z322⟩,⟨Z1160,Z5528,Z1160,Z1160⟩,⟨Z2026,(R Z6846 u30 30),Z2026,Z2026⟩,⟨Z2905,Z7481,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z548 4),Z4552,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1332,Z5954,Z1332,Z1332⟩,⟨(R Z2240 u111 111),Z6976,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3200,(R Z7666 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R Z780 u48 48),(R Z4870 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z6361 u30 30),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2602,(R Z7127 u64 64),Z2602,Z2602⟩,⟨Z3456,(R (R Z7791 u31 31) u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3727,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),Z5188,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,(R Z6722 u31 31),Z1937,Z1937⟩,⟨(R u117 Z2783 117),(R Z7408 u111 111),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4040 u60 60) u78 78) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1186,Z5583,Z1186,Z1186⟩,⟨(R u112 Z2067 112),(R Z6868 u64 64),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2928 57),(R (R Z7530 u30 30) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4708,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u27 Z1367 27) u31 31),(R Z6018 u111 111),(R (R u27 Z1367 27) u31 31),(R (R u27 Z1367 27) u31 31)⟩,⟨Z2368,Z7012,Z2368,Z2368⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7693 u30 30),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z877,(R (R (R Z4902 u60 60) u78 78) u124 124),Z877,Z877⟩,⟨Z1744,(R Z6453 u30 30),Z1744,Z1744⟩,⟨Z2647,Z7150,Z2647,Z2647⟩,⟨Z3496,Z7818,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3577,(R Z7848 u64 64),(R u1 Z13 1)⟩,⟨Z917,Z5001,Z917,Z917⟩,⟨Z1805,(R (R Z6533 u30 30) u31 31),Z1805,Z1805⟩,⟨Z2696,Z7194,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z208 65),Z3795,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1108,Z5302,Z1108,Z1108⟩,⟨Z1968,(R Z6761 u111 111),Z1968,Z1968⟩,⟨(R u117 Z2834 117),(R Z7445 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4241 u60 60) u124 124),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5741,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u42 Z2151 42),(R Z6907 u30 30),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2977 121),Z7614,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4764 u78 78),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u77 Z1481 77),(R Z6166 u64 64),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u112 Z2499 112),Z7049,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3351,(R (R (R Z7738 u30 30) u31 31) u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),Z5052,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),(R Z6570 u31 31),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),Z7244,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3833,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1127,(R (R Z5405 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1998,(R Z6828 u64 64),Z1998,Z1998⟩,⟨Z2891,Z7464,Z2891,Z2891⟩⟩,⟨⟨Z493,(R (R Z4501 u60 60) u124 124),Z493,Z493⟩,⟨(R Z1313 u30 30),(R (R Z5854 u60 60) u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2215,Z6942,Z2215,Z2215⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7650 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u77 Z742 77),(R Z4824 u78 78),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1595,(R Z6310 u30 30),Z1595,Z1595⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7106 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3413,(R (R Z7765 u30 30) u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3684,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5135 u60 60) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),(R Z6670 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2755 53),(R Z7282 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z330,Z3880,Z330,Z330⟩,⟨Z1166,Z5538,Z1166,Z1166⟩,⟨Z2030,(R Z6851 u31 31),Z2030,Z2030⟩,⟨Z2909,(R Z7486 u111 111),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4612 u60 60) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1336,Z5974,Z1336,Z1336⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z6983 u31 31),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R Z3206 u125 125),Z7674,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z811,(R Z4875 u78 78),Z811,Z811⟩,⟨(R u65 Z1689 65),Z6394,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,(R Z7132 u30 30),Z2607,Z2607⟩,⟨Z3465,(R Z7802 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3753,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),Z5197,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1945,(R Z6728 u111 111),Z1945,Z1945⟩,⟨(R u117 Z2787 117),(R Z7422 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4088,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1200 32),(R (R Z5660 u60 60) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2072,Z6876,Z2072,Z2072⟩,⟨(R u121 Z2933 121),(R Z7561 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z595,(R (R Z4712 u60 60) u124 124),Z595,Z595⟩,⟨(R u32 (R u27 Z1399 27) 32),Z6042,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R u112 Z2388 112),(R Z7019 u111 111),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7699 u31 31),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z888,Z4917,Z888,Z888⟩,⟨(R Z1762 u106 106),Z6462,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2658,(R Z7157 u64 64),Z2658,Z2658⟩,⟨Z3530,Z7823,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R (R Z7852 u64 64) u111 111),(R u1 Z18 1)⟩,⟨Z944,(R (R Z5009 u60 60) u124 124),Z944,Z944⟩,⟨Z1815,(R Z6541 u30 30),Z1815,Z1815⟩,⟨(R Z2713 u124 124),(R Z7199 u111 111),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3801,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1115,Z5309,Z1115,Z1115⟩,⟨Z1973,(R Z6783 u30 30),Z1973,Z1973⟩,⟨(R u117 Z2844 117),(R Z7451 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4252,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u57 Z1254 57),Z5746,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u42 Z2158 42),Z6912,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z2999,Z7638,Z2999,Z2999⟩⟩,⟨⟨Z714,(R Z4775 u78 78),Z714,Z714⟩,⟨Z1531,(R Z6194 u30 30),Z1531,Z1531⟩,⟨(R u112 (R Z2503 u111 111) 112),Z7071,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3357,(R (R Z7747 u30 30) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3641,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),Z5059,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),Z6610,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),(R Z7250 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,Z3841,Z281,Z281⟩,⟨(R Z1151 u31 31),(R (R Z5412 u60 60) u124 124),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2007,Z6835,Z2007,Z2007⟩,⟨Z2896,(R Z7471 u111 111),Z2896,Z2896⟩⟩,⟨⟨Z526,Z4517,Z526,Z526⟩,⟨Z1320,(R (R Z5861 u60 60) u124 124),Z1320,Z1320⟩,⟨Z2224,(R Z6958 u64 64),Z2224,Z2224⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7655 u31 31),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4845 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6326,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2581,(R Z7115 u111 111),Z2581,Z2581⟩,⟨Z3422,(R (R Z7773 u31 31) u111 111),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3692,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),Z5146,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6686 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2759 53),(R Z7289 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3884,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1176,Z5555,Z1176,Z1176⟩,⟨(R Z2052 u48 48),(R (R Z6855 u31 31) u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2916 57),Z7501,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4682 u60 60) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1340,(R Z5989 u30 30),Z1340,Z1340⟩,⟨(R u109 (R u77 Z2328 77) 109),(R (R Z6992 u30 30) u31 31),(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,⟨Z3211,(R Z7682 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z840 65),(R Z4894 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z6410 u30 30),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,(R (R Z7136 u30 30) u64 64),Z2611,Z2611⟩,⟨Z3471,(R Z7807 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3763,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1077,Z5224,Z1077,Z1077⟩,⟨Z1950,Z6737,Z1950,Z1950⟩,⟨Z2806,Z7426,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4110 u60 60) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1211,(R (R Z5677 u60 60) u124 124),Z1211,Z1211⟩,⟨Z2083,(R Z6880 u64 64),Z2083,Z2083⟩,⟨(R u121 Z2938 121),Z7576,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u109 (R u77 Z640 77) 109),(R (R Z4724 u60 60) u124 124),(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z6070,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2421,Z7027,Z2421,Z2421⟩,⟨(R (R Z3312 u96 96) u124 124),(R (R Z7704 u31 31) u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z895,Z4933,Z895,Z895⟩,⟨Z1770,Z6486,Z1770,Z1770⟩,⟨Z2665,Z7163,Z2665,Z2665⟩,⟨Z3538,(R Z7832 u64 64),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u91 91),Z5027,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1822 4),(R Z6550 u30 30),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2717 u124 124),(R Z7226 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z243,Z3808,Z243,Z243⟩,⟨Z1119,Z5329,Z1119,Z1119⟩,⟨Z1977,(R Z6790 u111 111),Z1977,Z1977⟩,⟨(R u117 Z2848 117),(R Z7456 u31 31),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u42 Z459 42),(R (R Z4304 u60 60) u124 124),(R u42 Z459 42),(R u42 Z459 42)⟩,⟨(R u121 Z1279 121),(R (R Z5751 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z6934,Z2189,Z2189⟩,⟨(R u57 Z3013 57),(R Z7642 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z729 u13 13) u31 31),(R Z4787 u78 78),(R (R Z729 u13 13) u31 31),(R (R Z729 u13 13) u31 31)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6214,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2507,Z7077,Z2507,Z2507⟩,⟨Z3376,(R (R Z7753 u30 30) u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3647,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),Z5072,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),(R Z6626 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),(R (R Z7256 u30 30) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z303,Z3868,Z303,Z303⟩,⟨(R Z1155 u31 31),(R (R Z5416 u60 60) u124 124),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2016,(R Z6842 u30 30),Z2016,Z2016⟩,⟨Z2901,(R Z7476 u111 111),Z2901,Z2901⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4541 u60 60) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1328,(R (R Z5869 u60 60) u124 124),Z1328,Z1328⟩,⟨(R Z2236 u111 111),Z6971,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7661,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u32 Z764 32),(R Z4850 u78 78),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z6342,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2598,Z7120,Z2598,Z2598⟩,⟨Z3428,(R (R Z7786 u31 31) u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3713,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1041 53),Z5164,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1924,Z6713,Z1924,Z1924⟩,⟨(R u53 Z2763 53),Z7399,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4016 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1180,Z5576,Z1180,Z1180⟩,⟨Z2059,Z6861,Z2059,Z2059⟩,⟨(R u57 Z2921 57),(R Z7513 u31 31),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4698 u60 60) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u27 Z1350 27),Z6002,(R u27 Z1350 27),(R u27 Z1350 27)⟩,⟨Z2348,(R Z7003 u31 31),Z2348,Z2348⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7687 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4898 u60 60) u78 78) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u42 Z1723 42),Z6430,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2635,(R (R Z7142 u31 31) u111 111),Z2635,Z2635⟩,⟨Z3489,Z7813,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3780,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1097 u30 30),Z5249,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1957,Z6741,Z1957,Z1957⟩,⟨(R u53 Z2810 53),(R Z7433 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z384,Z4118,Z384,Z384⟩,⟨Z1221,(R (R Z5699 u60 60) u124 124),Z1221,Z1221⟩,⟨(R u121 Z2125 121),Z6886,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u121 Z2945 121) u125 125),Z7586,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z4739 u78 78),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R (R Z1469 u30 30) u31 31),Z6094,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u112 Z2491 112),(R Z7033 u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3320,Z7723,Z3320,Z3320⟩⟩,⟨⟨Z903,Z4967,Z903,Z903⟩,⟨Z1788,(R Z6493 u30 30),Z1788,Z1788⟩,⟨Z2672,Z7168,Z2672,Z2672⟩,⟨Z3550,(R Z7837 u111 111),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,Z7844,(R u1 Z8 1)⟩,⟨Z914,Z4998,Z914,Z914⟩,⟨Z1799,Z6514,Z1799,Z1799⟩,⟨(R Z2691 u60 60),Z7191,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u65 Z202 65),Z3787,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1104,Z5266,Z1104,Z1104⟩,⟨Z1965,Z6749,Z1965,Z1965⟩,⟨(R u53 Z2821 53),(R Z7441 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4200,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1233 u96 96),(R (R Z5722 u60 60) u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u42 Z2147 42),(R Z6900 u64 64),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z7596 u30 30) u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R (R Z675 u13 13) u30 30),(R Z4752 u78 78),(R (R Z675 u13 13) u30 30),(R (R Z675 u13 13) u30 30)⟩,⟨Z1475,Z6138,Z1475,Z1475⟩,⟨(R u112 Z2496 112),Z7042,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3337,(R (R Z7733 u30 30) u31 31),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R (R Z5048 u60 60) u124 124),Z970,Z970⟩,⟨(R u4 Z1833 4),(R (R Z6565 u30 30) u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2726 53),(R Z7237 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z254,Z3828,Z254,Z254⟩,⟨Z1124,(R (R Z5370 u60 60) u124 124),Z1124,Z1124⟩,⟨Z1986,Z6821,Z1986,Z1986⟩,⟨Z2882,Z7461,Z2882,Z2882⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4412 u60 60) u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1302,(R (R Z5811 u60 60) u124 124),Z1302,Z1302⟩,⟨Z2207,Z6939,Z2207,Z2207⟩,⟨(R u121 Z3039 121),(R Z7647 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z736,(R Z4817 u78 78),Z736,Z736⟩,⟨(R (R Z1552 u78 78) u96 96),Z6302,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7094 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3386,(R (R Z7762 u30 30) u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3675,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5112 u60 60) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,Z6654,Z1871,Z1871⟩,⟨(R (R u117 Z2752 117) u125 125),Z7274,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z327,Z3877,Z327,Z327⟩,⟨Z1161,(R (R Z5529 u60 60) u124 124),Z1161,Z1161⟩,⟨(R Z2027 u111 111),(R (R Z6847 u30 30) u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2906,(R Z7482 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z551 4),Z4604,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1333,Z5958,Z1333,Z1333⟩,⟨(R Z2241 u111 111),(R Z6979 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3202,(R Z7670 u111 111),Z3202,Z3202⟩⟩,⟨⟨(R u112 Z791 112),(R Z4871 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1659,(R Z6362 u30 30),Z1659,Z1659⟩,⟨Z2604,(R (R Z7128 u30 30) u31 31),Z2604,Z2604⟩,⟨Z3458,(R (R Z7793 u31 31) u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3729,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),Z5189,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1939,Z6723,Z1939,Z1939⟩,⟨(R u117 Z2784 117),(R Z7413 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4056,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1191 32),(R (R Z5584 u60 60) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2068,Z6870,Z2068,Z2068⟩,⟨(R u57 Z2929 57),(R Z7535 u31 31),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4709 u60 60) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1394,Z6022,Z1394,Z1394⟩,⟨(R u112 (R u109 Z2376 109) 112),(R Z7015 u64 64),(R u112 (R u109 Z2376 109) 112),(R u112 (R u109 Z2376 109) 112)⟩,⟨(R Z3259 u125 125),(R (R Z7694 u30 30) u111 111),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z882,(R Z4903 u78 78),Z882,Z882⟩,⟨Z1750,(R Z6454 u30 30),Z1750,Z1750⟩,⟨Z2648,(R Z7151 u64 64),Z2648,Z2648⟩,⟨Z3498,Z7819,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3579,(R Z7849 u111 111),(R u1 Z14 1)⟩,⟨(R u27 Z922 27),Z5003,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1808,(R (R Z6534 u30 30) u31 31),Z1808,Z1808⟩,⟨Z2699,Z7195,Z2699,Z2699⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3797,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1110,(R (R Z5304 u60 60) u124 124),Z1110,Z1110⟩,⟨Z1970,(R Z6763 u64 64),Z1970,Z1970⟩,⟨(R u117 Z2835 117),(R Z7448 u30 30),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4242 u60 60) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z5742,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2152 42),(R Z6908 u31 31),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u121 Z2979 121),(R Z7633 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z705,(R (R (R Z4765 u60 60) u78 78) u124 124),Z705,Z705⟩,⟨(R u77 Z1485 77),Z6174,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u112 Z2500 112),(R Z7050 u111 111),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3352,(R (R (R Z7740 u30 30) u31 31) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),Z5053,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),(R Z6594 u31 31),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),(R Z7245 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z277,Z3835,Z277,Z277⟩,⟨Z1128,Z5407,Z1128,Z1128⟩,⟨Z2000,(R Z6829 u30 30),Z2000,Z2000⟩,⟨Z2893,(R Z7465 u111 111),Z2893,Z2893⟩⟩,⟨⟨Z497,(R (R Z4502 u60 60) u124 124),Z497,Z497⟩,⟨Z1315,(R (R Z5857 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2217,(R Z6943 u111 111),Z2217,Z2217⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7651 u30 30) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u77 Z743 77),(R Z4838 u78 78),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1599,(R Z6314 u31 31),Z1599,Z1599⟩,⟨Z2560,Z7107,Z2560,Z2560⟩,⟨Z3417,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3686,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),Z5137,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6674,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2756 53),Z7283,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z332,Z3881,Z332,Z332⟩,⟨Z1169,(R (R Z5539 u60 60) u124 124),Z1169,Z1169⟩,⟨Z2033,(R Z6852 u31 31),Z2033,Z2033⟩,⟨Z2910,(R (R Z7487 u64 64) u111 111),Z2910,Z2910⟩⟩,⟨⟨(R u4 Z560 4),Z4616,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1337,Z5978,Z1337,Z1337⟩,⟨(R u112 Z2273 112),Z6988,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3207 u125 125),Z7676,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4890 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z6398 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,(R Z7133 u30 30),Z2608,Z2608⟩,⟨Z3467,Z7803,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3754,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R (R Z5205 u60 60) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1947,Z6731,Z1947,Z1947⟩,⟨(R u117 Z2788 117),Z7423,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4104,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1202 32),Z5661,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 Z2073 112),(R Z6877 u64 64),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2934 121),(R Z7563 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z4721 u60 60) u124 124),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z6054,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨Z2418,(R Z7021 u64 64),Z2418,Z2418⟩,⟨(R u112 Z3293 112),(R Z7700 u31 31),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z891,(R (R Z4918 u60 60) u124 124),Z891,Z891⟩,⟨(R Z1763 u106 106),Z6470,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2659,Z7159,Z2659,Z2659⟩,⟨Z3531,(R Z7827 u111 111),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z947,Z5010,Z947,Z947⟩,⟨Z1816,(R Z6545 u30 30),Z1816,Z1816⟩,⟨(R Z2714 u124 124),Z7200,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3803,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1116,(R (R Z5310 u60 60) u124 124),Z1116,Z1116⟩,⟨Z1974,(R Z6784 u31 31),Z1974,Z1974⟩,⟨(R u117 Z2845 117),(R (R Z7452 u30 30) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z440,(R (R Z4301 u60 60) u124 124),Z440,Z440⟩,⟨(R u121 Z1268 121),(R (R Z5747 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u42 Z2160 42),Z6913,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z3010 57),Z7639,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z723,(R Z4780 u78 78),Z723,Z723⟩,⟨Z1533,(R Z6198 u31 31),Z1533,Z1533⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z7072 u30 30),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3359,(R Z7749 u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3642,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),Z5064,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),Z6614,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),(R Z7252 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨Z1152,Z5413,Z1152,Z1152⟩,⟨Z2009,(R Z6838 u64 64),Z2009,Z2009⟩,⟨Z2897,(R Z7473 u64 64),Z2897,Z2897⟩⟩,⟨⟨Z532,Z4520,Z532,Z532⟩,⟨Z1322,(R (R Z5863 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2225,(R Z6961 u30 30),Z2225,Z2225⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7656 u31 31),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z758,(R (R (R Z4846 u60 60) u78 78) u124 124),Z758,Z758⟩,⟨(R Z1603 u96 96),Z6330,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2583,(R Z7117 u64 64),Z2583,Z2583⟩,⟨Z3424,(R (R Z7775 u31 31) u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3696,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1036 53),Z5147,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1913 117),(R Z6698 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),(R Z7290 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3885,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1177,(R (R Z5556 u60 60) u124 124),Z1177,Z1177⟩,⟨(R Z2055 u48 48),Z6857,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2917 57),(R Z7502 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4683 u60 60) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u27 Z1343 27),(R Z5990 u30 30),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R u109 (R u77 Z2330 77) 109),(R Z6997 u30 30),(R u109 (R u77 Z2330 77) 109),(R u109 (R u77 Z2330 77) 109)⟩,⟨(R Z3232 u64 64),(R Z7684 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4895 u60 60) u78 78) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R Z6414 u31 31),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z7139 u31 31),Z2613,Z2613⟩,⟨Z3472,Z7810,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3775,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1082,Z5226,Z1082,Z1082⟩,⟨Z1951,(R Z6738 u30 30),Z1951,Z1951⟩,⟨(R u53 Z2807 53),Z7427,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4111 u60 60) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1212,Z5694,Z1212,Z1212⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z6882 u64 64) u111 111),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2942 121),(R Z7577 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u109 (R u77 Z641 77) 109),(R (R Z4725 u60 60) u124 124),(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6074,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2422 u45 45) u48 48),(R Z7028 u111 111),(R (R Z2422 u45 45) u48 48),(R (R Z2422 u45 45) u48 48)⟩,⟨Z3317,Z7707,Z3317,Z3317⟩⟩,⟨⟨Z897,(R (R Z4934 u60 60) u124 124),Z897,Z897⟩,⟨Z1776,(R Z6489 u64 64),Z1776,Z1776⟩,⟨Z2666,Z7165,Z2666,Z2666⟩,⟨Z3539,Z7833,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,Z5042,Z966,Z966⟩,⟨(R u4 Z1825 4),(R Z6553 u30 30),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2718 u124 124),Z7227,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z248,Z3809,Z248,Z248⟩,⟨Z1120,Z5331,Z1120,Z1120⟩,⟨Z1979,(R Z6792 u64 64),Z1979,Z1979⟩,⟨Z2859,(R Z7457 u31 31),Z2859,Z2859⟩⟩,⟨⟨Z461,Z4310,Z461,Z461⟩,⟨(R u121 Z1280 121),Z5802,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z6935,Z2194,Z2194⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7643 u30 30) u31 31),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z731 u13 13) u31 31),(R Z4793 u78 78),(R (R Z731 u13 13) u31 31),(R (R Z731 u13 13) u31 31)⟩,⟨(R Z1548 u96 96),Z6218,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7079 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3378,(R Z7755 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3651,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5085 u60 60) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),Z6630,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),(R Z7261 u31 31),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z304,Z3873,Z304,Z304⟩,⟨Z1156,Z5417,Z1156,Z1156⟩,⟨Z2022,(R Z6843 u30 30),Z2022,Z2022⟩,⟨Z2902,Z7477,Z2902,Z2902⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4543 u60 60) u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1329,(R (R Z5870 u60 60) u124 124),Z1329,Z1329⟩,⟨(R Z2237 u111 111),(R Z6972 u30 30),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3197,Z7663,Z3197,Z3197⟩⟩,⟨⟨(R u32 Z766 32),(R Z4855 u78 78),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z6346 u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2599,Z7123,Z2599,Z2599⟩,⟨Z3430,(R Z7787 u31 31),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3715,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1043 53),(R (R Z5180 u60 60) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1928,Z6716,Z1928,Z1928⟩,⟨(R u117 Z2780 117),Z7400,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4037 u60 60) u78 78) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1181,(R (R Z5578 u60 60) u124 124),Z1181,Z1181⟩,⟨(R u112 Z2061 112),(R Z6862 u64 64),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2922 57),Z7514,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4699 u60 60) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u27 Z1351 27),Z6006,(R u27 Z1351 27),(R u27 Z1351 27)⟩,⟨(R u42 Z2365 42),(R Z7005 u31 31),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R Z3237 u31 31),(R (R Z7688 u30 30) u31 31),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4899 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u42 Z1729 42),Z6442,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2639,(R Z7143 u31 31),Z2639,Z2639⟩,⟨Z3491,(R Z7814 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3782,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1098 u30 30),Z5254,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1959,Z6742,Z1959,Z1959⟩,⟨(R u53 Z2817 53),(R Z7434 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z387,Z4120,Z387,Z387⟩,⟨Z1224,(R (R Z5702 u60 60) u124 124),Z1224,Z1224⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6891 u30 30),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2946,(R (R Z7588 u30 30) u31 31),Z2946,Z2946⟩⟩,⟨⟨Z663,(R Z4740 u78 78),Z663,Z663⟩,⟨(R (R (R Z1470 u13 13) u30 30) u31 31),(R Z6098 u64 64),(R (R (R Z1470 u13 13) u30 30) u31 31),(R (R (R Z1470 u13 13) u30 30) u31 31)⟩,⟨(R u112 Z2492 112),(R Z7034 u111 111),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3321,(R Z7727 u111 111),Z3321,Z3321⟩⟩,⟨⟨Z905,Z4970,Z905,Z905⟩,⟨Z1789,(R Z6494 u30 30),Z1789,Z1789⟩,⟨Z2673,(R Z7169 u64 64),Z2673,Z2673⟩,⟨Z3563,(R Z7839 u64 64),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R Z7845 u64 64),(R u1 Z9 1)⟩,⟨Z915,(R (R Z4999 u60 60) u124 124),Z915,Z915⟩,⟨Z1802,Z6526,Z1802,Z1802⟩,⟨(R Z2692 u60 60),(R Z7192 u30 30),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3789,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1105,(R (R Z5282 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1966,(R Z6754 u30 30),Z1966,Z1966⟩,⟨(R u53 Z2822 53),(R Z7443 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4212,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1234 u96 96),Z5723,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u42 Z2149 42),Z6905,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2955 57),(R Z7601 u31 31),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z676 u13 13) u30 30),(R Z4756 u78 78),(R (R Z676 u13 13) u30 30),(R (R Z676 u13 13) u30 30)⟩,⟨(R u77 Z1476 77),Z6146,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u112 Z2497 112),(R Z7043 u30 30),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3339,(R (R Z7735 u30 30) u31 31),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3625,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),Z5050,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),(R (R Z6566 u30 30) u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),(R Z7238 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z270,Z3829,Z270,Z270⟩,⟨Z1125,Z5371,Z1125,Z1125⟩,⟨Z1990,Z6823,Z1990,Z1990⟩,⟨(R Z2883 u64 64),Z7462,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4472,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1310 u30 30),(R (R Z5814 u60 60) u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2208,Z6940,Z2208,Z2208⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7648 u30 30),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z737,(R Z4822 u78 78),Z737,Z737⟩,⟨Z1593,Z6306,Z1593,Z1593⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7095,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3405,(R (R Z7763 u30 30) u111 111),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3677,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),Z5113,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),(R Z6662 u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,(R Z7275 u111 111),Z2753,Z2753⟩⟩,⟨⟨Z328,Z3878,Z328,Z328⟩,⟨Z1163,Z5531,Z1163,Z1163⟩,⟨(R Z2028 u111 111),(R Z6848 u31 31),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2907,(R Z7483 u111 111),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z554 4),Z4608,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1334,Z5962,Z1334,Z1334⟩,⟨Z2242,Z6980,Z2242,Z2242⟩,⟨Z3204,Z7671,Z3204,Z3204⟩⟩,⟨⟨(R u112 Z793 112),(R (R (R Z4873 u60 60) u78 78) u124 124),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u1 Z1663 1),Z6370,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,(R Z7129 u30 30),Z2605,Z2605⟩,⟨Z3460,(R (R (R Z7795 u31 31) u64 64) u111 111),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3732,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R (R Z5190 u60 60) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1940,Z6725,Z1940,Z1940⟩,⟨(R u117 Z2785 117),(R Z7414 u31 31),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4076,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1196 32),(R (R Z5585 u60 60) u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u112 Z2070 112),(R Z6871 u111 111),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2930 121),(R (R Z7538 u31 31) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4710 u60 60) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z6026 u64 64),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R u112 (R u109 Z2377 109) 112),Z7017,(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨(R (R Z3260 u111 111) u125 125),(R (R Z7696 u30 30) u64 64),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z885,Z4904,Z885,Z885⟩,⟨(R Z1760 u106 106),(R Z6455 u30 30),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2649,Z7154,Z2649,Z2649⟩,⟨Z3500,(R Z7820 u111 111),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R (R Z7850 u64 64) u111 111),(R u1 Z15 1)⟩,⟨(R u27 Z935 27),Z5007,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1813,(R Z6537 u30 30),Z1813,Z1813⟩,⟨Z2704,Z7197,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z213 65),Z3799,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1113,(R (R Z5307 u60 60) u124 124),Z1113,Z1113⟩,⟨Z1971,Z6781,Z1971,Z1971⟩,⟨(R u117 Z2836 117),(R Z7449 u30 30),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4244 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5744 u60 60) u124 124),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u42 Z2154 42),Z6909,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z2981 121),(R Z7634 u31 31),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z710,(R Z4766 u78 78),Z710,Z710⟩,⟨(R u77 Z1487 77),Z6182,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u112 (R Z2501 u111 111) 112),(R Z7052 u64 64),(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3353,(R Z7743 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R (R Z5054 u60 60) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),Z6602,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),(R Z7247 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3837,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1129,(R (R Z5409 u60 60) u124 124),Z1129,Z1129⟩,⟨Z2001,(R Z6830 u31 31),Z2001,Z2001⟩,⟨Z2894,(R Z7467 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u27 Z512 27),(R (R Z4504 u60 60) u124 124),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1316,Z5859,Z1316,Z1316⟩,⟨Z2219,Z6944,Z2219,Z2219⟩,⟨Z3158,(R Z7653 u31 31),Z3158,Z3158⟩⟩,⟨⟨(R u77 Z745 77),(R Z4840 u78 78),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6318,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2575,(R Z7108 u30 30),Z2575,Z2575⟩,⟨Z3418,(R (R Z7768 u30 30) u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3690,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,Z5139,Z1023,Z1023⟩,⟨(R u117 Z1907 117),(R Z6678 u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2757 53),(R Z7284 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z333,Z3882,Z333,Z333⟩,⟨Z1172,Z5540,Z1172,Z1172⟩,⟨Z2034,(R (R Z6853 u31 31) u111 111),Z2034,Z2034⟩,⟨Z2911,(R Z7488 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z561 4),Z4620,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1338,Z5982,Z1338,Z1338⟩,⟨(R u112 Z2275 112),(R Z6989 u111 111),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3208 u125 125),(R Z7677 u64 64),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4891 u60 60) u78 78) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z6406,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2609,(R (R Z7134 u30 30) u111 111),Z2609,Z2609⟩,⟨Z3469,Z7804,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3756,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),Z5206,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1948,Z6733,Z1948,Z1948⟩,⟨(R u117 Z2789 117),(R Z7424 u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4108,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1205,Z5662,Z1205,Z1205⟩,⟨(R u112 Z2076 112),(R Z6878 u111 111),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2936 121),Z7567,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u109 (R u77 Z638 77) 109),(R (R Z4722 u60 60) u124 124),(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6061 u30 30),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2419,Z7023,Z2419,Z2419⟩,⟨(R u112 Z3298 112),(R Z7701 u31 31),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨Z892,Z4919,Z892,Z892⟩,⟨(R Z1764 u106 106),Z6474,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2660,(R Z7160 u111 111),Z2660,Z2660⟩,⟨Z3533,(R Z7829 u64 64),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,Z5025,Z950,Z950⟩,⟨Z1817,(R Z6546 u30 30),Z1817,Z1817⟩,⟨Z2715,(R Z7201 u64 64),Z2715,Z2715⟩⟩,⟨⟨Z228,Z3805,Z228,Z228⟩,⟨Z1117,(R (R Z5311 u60 60) u124 124),Z1117,Z1117⟩,⟨Z1975,Z6785,Z1975,Z1975⟩,⟨(R u117 Z2846 117),(R Z7454 u31 31),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u42 Z447 42),(R (R Z4302 u60 60) u124 124),(R u42 Z447 42),(R u42 Z447 42)⟩,⟨(R u121 Z1270 121),Z5748,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2161 42),Z6915,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u57 Z3011 57),(R Z7640 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z726 u13 13) u31 31),(R (R (R Z4781 u60 60) u78 78) u124 124),(R (R Z726 u13 13) u31 31),(R (R Z726 u13 13) u31 31)⟩,⟨Z1535,Z6202,Z1535,Z1535⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z7073 u31 31),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3373,(R Z7750 u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3644,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5070 u60 60) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),(R Z6618 u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),(R Z7253 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z301,Z3861,Z301,Z301⟩,⟨(R Z1153 u31 31),Z5414,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2010,(R (R Z6839 u30 30) u31 31),Z2010,Z2010⟩,⟨Z2899,Z7474,Z2899,Z2899⟩⟩,⟨⟨(R Z540 u91 91),Z4538,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1325,(R (R Z5866 u60 60) u124 124),Z1325,Z1325⟩,⟨Z2230,Z6964,Z2230,Z2230⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7657 u31 31) u111 111),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z759,(R Z4847 u78 78),Z759,Z759⟩,⟨(R (R Z1604 u91 91) u96 96),Z6334,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2585,(R Z7118 u30 30),Z2585,Z2585⟩,⟨Z3425,(R (R Z7781 u31 31) u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3707,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R (R Z5162 u60 60) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6702 u111 111),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2761 53),(R (R Z7291 u64 64) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3886,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1178,Z5573,Z1178,Z1178⟩,⟨(R Z2056 u48 48),Z6859,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2918 57),(R Z7503 u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4686,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u27 Z1344 27),(R Z5994 u31 31),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R u109 (R u77 Z2339 77) 109),(R (R Z6998 u30 30) u111 111),(R u109 (R u77 Z2339 77) 109),(R u109 (R u77 Z2339 77) 109)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7685 u111 111),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4896 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z6418,Z1706,Z1706⟩,⟨Z2623,(R Z7140 u31 31),Z2623,Z2623⟩,⟨Z3475,(R Z7811 u64 64),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3776,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1088,(R (R Z5232 u60 60) u124 124),Z1088,Z1088⟩,⟨Z1954,(R Z6739 u31 31),Z1954,Z1954⟩,⟨(R u53 Z2808 53),Z7428,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4112 u60 60) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1215,(R (R Z5695 u60 60) u124 124),Z1215,Z1215⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6883 u64 64),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2943 121),(R Z7579 u31 31),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u109 (R u77 Z644 77) 109),(R (R Z4726 u60 60) u124 124),(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z6078,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z7030 u64 64),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3318,Z7708,Z3318,Z3318⟩⟩,⟨⟨Z899,(R (R Z4949 u60 60) u124 124),Z899,Z899⟩,⟨Z1782,(R Z6490 u64 64),Z1782,Z1782⟩,⟨Z2667,(R Z7166 u64 64),Z2667,Z2667⟩,⟨Z3540,Z7835,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u91 91),Z5043,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1827 4),(R (R Z6557 u30 30) u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),(R Z7228 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z249,Z3823,Z249,Z249⟩,⟨Z1121,(R (R Z5337 u60 60) u124 124),Z1121,Z1121⟩,⟨Z1981,(R Z6808 u30 30),Z1981,Z1981⟩,⟨Z2878,(R (R Z7458 u31 31) u111 111),Z2878,Z2878⟩⟩,⟨⟨Z469,(R (R Z4409 u60 60) u124 124),Z469,Z469⟩,⟨(R Z1282 u91 91),(R (R Z5804 u60 60) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2196,(R Z6936 u30 30),Z2196,Z2196⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7644 u30 30),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u77 Z732 77),(R Z4794 u78 78),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6222 u111 111),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7081 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3382,(R (R Z7758 u30 30) u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3671,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),Z5087,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),Z6634,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),(R (R Z7262 u31 31) u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z306,Z3874,Z306,Z306⟩,⟨Z1157,Z5521,Z1157,Z1157⟩,⟨(R Z2024 u111 111),(R Z6844 u30 30),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2903,(R Z7478 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4544 u60 60) u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1330,(R (R Z5872 u60 60) u124 124),Z1330,Z1330⟩,⟨(R Z2238 u111 111),(R Z6973 u31 31),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3198,(R Z7664 u111 111),Z3198,Z3198⟩⟩,⟨⟨(R u32 Z770 32),(R (R (R Z4856 u60 60) u78 78) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z6350,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2600,Z7124,Z2600,Z2600⟩,⟨Z3452,(R (R Z7788 u31 31) u111 111),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3719,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),(R (R Z5184 u60 60) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1933,Z6719,Z1933,Z1933⟩,⟨(R u117 Z2781 117),(R Z7402 u31 31),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4038 u60 60) u78 78) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1182,(R (R Z5581 u60 60) u124 124),Z1182,Z1182⟩,⟨(R u112 Z2064 112),Z6865,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2926 57),Z7520,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4702,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u27 Z1363 27) u31 31),Z6010,(R (R u27 Z1363 27) u31 31),(R (R u27 Z1363 27) u31 31)⟩,⟨(R u42 Z2366 42),(R (R Z7006 u31 31) u111 111),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3244,(R Z7689 u30 30),Z3244,Z3244⟩⟩,⟨⟨Z859,(R Z4900 u78 78),Z859,Z859⟩,⟨Z1735,(R Z6446 u64 64),Z1735,Z1735⟩,⟨Z2645,(R (R Z7144 u31 31) u64 64),Z2645,Z2645⟩,⟨Z3493,(R (R Z7816 u64 64) u111 111),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z175,Z3783,Z175,Z175⟩,⟨(R Z1100 u30 30),(R (R Z5255 u60 60) u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1961,Z6743,Z1961,Z1961⟩,⟨(R u53 Z2818 53),(R Z7435 u31 31),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4177 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u96 96),Z5704,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6892 u31 31),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2951 57),(R Z7590 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z665,(R Z4742 u78 78),Z665,Z665⟩,⟨(R (R (R Z1471 u13 13) u30 30) u31 31),Z6110,(R (R (R Z1471 u13 13) u30 30) u31 31),(R (R (R Z1471 u13 13) u30 30) u31 31)⟩,⟨(R u112 Z2493 112),(R (R Z7035 u64 64) u111 111),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3331,Z7728,Z3331,Z3331⟩⟩,⟨⟨Z908,Z4975,Z908,Z908⟩,⟨Z1790,(R Z6497 u31 31),Z1790,Z1790⟩,⟨Z2678,(R (R Z7171 u64 64) u111 111),Z2678,Z2678⟩,⟨Z3564,(R (R Z7841 u64 64) u111 111),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32550 ok32550)
