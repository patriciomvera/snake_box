import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s30666 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195205) (lf 936849883871707192) (lf 90117)) (node (lf 55528357437477) (lf 927841589400289334) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228358177) (lf 117656066375764) (lf 4228358177) (lf 4228358177)) (node (lf 1080992019110232232) (lf 1044959922079203408) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1384593) (lf 3408241) (lf 1384593) (lf 1384593)) (node (lf 1417261) (lf 100067101294636) (lf 1417261) (lf 1417261)) (node (lf 5973352521) (lf 1022399588180606988) (lf 5973352521) (lf 5973352521)) (node (lf 13577312605488510992432) (lf 7969786151448175050766) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1543675923) (lf 12080701492) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 1026919679409291316) (lf 12550840499) (lf 12550840499)) (node (lf 1080978823360086160) (lf 140754333909014) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17114783975) (lf 8560117995003019984918) (lf 17114783975) (lf 17114783975))) (node (node (lf 1270064574753816586) (lf 139646433132551) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 3825655849) (lf 963872580879171642) (lf 3825655849) (lf 3825655849)) (node (lf 17248755921) (lf 1022424879364341808) (lf 17248755921) (lf 17248755921)) (node (lf 3178773) (lf 6789194543922755797030) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597573) (lf 3457359) (lf 140750239809598) (lf 1597573)) (node (lf 8412526040113757855876) (lf 102265185599546) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97322144410151951708749891) (lf 1144046255204073556) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 2056429) (lf 1153002877862707212) (lf 2056429) (lf 2056429))) (node (node (lf 13624254603) (lf 3441021) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577765) (lf 1144008871808499756) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107553867) (lf 1044959917515800588) (lf 6107553867) (lf 6107553867)) (node (lf 8892402629997261095088) (lf 7969885230639977381902) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10182981044251920580612) (lf 1144014369970962486) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93091568025198314593337364) (lf 9371783759039157452854) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65427317923927) (lf 1022413883174158368) (lf 65427317923927) (lf 65427317923927)) (node (lf 14020088513050675347516) (lf 7969786158045244817434) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269909) (lf 1035953267547095140) (lf 1269909) (lf 1269909)) (node (lf 94905178124558541550665754) (lf 1144016568390221882) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 57731139018789) (lf 1022421581366280248) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211553) (lf 1153030367398641702) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155205) (lf 3277145) (lf 1153049061915164752) (lf 1155205)) (node (lf 7046766631) (lf 1144027565653999694) (lf 7046766631) (lf 7046766631)) (node (lf 97926681115943860034904068) (lf 1035953265466703962) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7584194605) (lf 792710506539778060) (lf 7584194605) (lf 7584194605))) (node (node (lf 9961593089371192508422) (lf 10603888647) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7449485351) (lf 6863008549512073887796) (lf 7449485351) (lf 7449485351)) (node (lf 43435743043599) (lf 124804099981326) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023669) (lf 6789194534027151147028) (lf 2023669) (lf 2023669))) (node (node (lf 118209782145171) (lf 1144016568389681157) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002839869819446395028) (lf 1035927976699183158) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 1022413883442593828) (lf 135804116066455) (lf 135804116066455)) (node (lf 1148555360443678910) (lf 7969786161343779700768) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 105014166282395) (lf 1089660) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860085) (lf 15301640268) (lf 68723570860085) (lf 68723570860085)) (node (lf 65427989127239) (lf 1022425979681292348) (lf 65427989127239) (lf 65427989127239)) (node (lf 3375405) (lf 7969849220534656024624) (lf 3375405) (lf 3375405)))) (node (node (node (lf 204817) (lf 3539301) (lf 204817) (lf 204817)) (node (lf 15637881001) (lf 139648580960346) (lf 15637881001) (lf 15637881001)) (node (lf 118211393151171) (lf 1144039658134405220) (lf 118211393151171) (lf 118211393151171)) (node (lf 7449927759) (lf 6493974567954688507918) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957261) (lf 1080958477629521964) (lf 5435957261) (lf 5435957261)) (node (lf 7583703085) (lf 98964368621620) (lf 7583703085) (lf 7583703085)) (node (lf 1071970524325265550) (lf 1022435872601735188) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007157) (lf 1153009475603660822) (lf 2007157) (lf 2007157))) (node (node (lf 5973155865) (lf 113258623828046) (lf 5973155865) (lf 5973155865)) (node (lf 135802102669479) (lf 963872580610654266) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696389844703002650) (lf 1022420480646676518) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211529) (lf 1153040262600785952) (lf 3211529) (lf 3211529))) (node (node (lf 1319071) (lf 1080958479173025836) (lf 1319071) (lf 1319071)) (node (lf 8523341879) (lf 963883575995449422) (lf 8523341879) (lf 8523341879)) (node (lf 62129454243913) (lf 124807321206846) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227961) (lf 1153040263674527792) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 140749837156408) (lf 155655)) (node (lf 88255274378863047984037892) (lf 1035927980457377846) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094107697) (lf 737364) (lf 4094107697) (lf 4094107697)) (node (lf 893003) (lf 140752723837016) (lf 893003) (lf 893003))) (node (node (lf 1646761) (lf 3359091) (lf 1646761) (lf 1646761)) (node (lf 33538393350181) (lf 8486340038001930223660) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399367) (lf 1022408384273760268) (lf 14027399367) (lf 14027399367)) (node (lf 141303419363561) (lf 7305739393590442262542) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10134659219) (lf 1144013269854748679) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 9371981916323250487348) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 1022418280818081818) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 7674737329858134196246) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579275) (lf 14362402902) (lf 10671579275) (lf 10671579275)) (node (lf 101717107974313) (lf 1080966172667232314) (lf 101717107974313) (lf 101717107974313)) (node (lf 140751985574048) (lf 1022431476434206768) (lf 140751985574048) (lf 140751985574048)) (node (lf 3293461) (lf 8560081975002093977638) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597575) (lf 3260753) (lf 936856480941473860) (lf 1597575)) (node (lf 100616656707747) (lf 117658348077132) (lf 100616656707747) (lf 100616656707747)) (node (lf 13624729795) (lf 1080981565830021206) (lf 13624729795) (lf 13624729795)) (node (lf 2056431) (lf 6493974566855176880140) (lf 2056431) (lf 2056431))) (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (node (lf 103915460010125) (lf 1080958476085837868) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921869) (lf 1022405085873045518) (lf 44535388921869) (lf 44535388921869)) (node (lf 974965) (lf 1153035863346249742) (lf 974965) (lf 974965))) (node (node (lf 12147957909) (lf 963872583764852794) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740181) (lf 1035927976699068470) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641470487) (lf 1022420480244023328) (lf 52232641470487) (lf 52232641470487)) (node (lf 69826438225983) (lf 1153022670011826202) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805747853) (lf 1144039658604183652) (lf 10805747853) (lf 10805747853)) (node (lf 103916399648939) (lf 688204) (lf 103916399648939) (lf 103916399648939)) (node (lf 107598678076771388835266596) (lf 936849884207251512) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359011) (lf 7231952435987167510576) (lf 3359011) (lf 3359011)))) (node (node (node (lf 122887) (lf 3440987) (lf 122887) (lf 122887)) (node (lf 3825606697) (lf 131951999451220) (lf 3825606697) (lf 3825606697)) (node (lf 125357748953220) (lf 16107044954) (lf 125357748953220) (lf 125357748953220)) (node (lf 8389501005) (lf 1153022669072302092) (lf 8389501005) (lf 8389501005))) (node (node (lf 711647915559436422) (lf 131951999623280) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228177935) (lf 100067638165556) (lf 4228177935) (lf 4228177935)) (node (lf 100949364581849158054887438) (lf 1022405086275698708) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2007219) (lf 7969786154746709934100) (lf 2007219) (lf 2007219))) (node (node (lf 7896026202252887867526) (lf 5637767173) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638441930791) (lf 8486529194683838267446) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108004270018969750) (lf 1022421580024102948) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3187075) (lf 7010591498306157215776) (lf 3187075) (lf 3187075))) (node (node (lf 87421577519247) (lf 17046741118) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389107757) (lf 131949717749836) (lf 8389107757) (lf 8389107757)) (node (lf 131407277777095) (lf 1022435875286089788) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359023) (lf 7674728336952530599984) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598041) (lf 3539303) (lf 598041) (lf 598041)) (node (lf 3959791659) (lf 15436333158) (lf 3959791659) (lf 3959791659)) (node (lf 8486430125394151096454) (lf 139653412798566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909391) (lf 7674584203072756809742) (lf 909391) (lf 909391))) (node (node (lf 9731956877) (lf 1144008872412823596) (lf 9731956877) (lf 9731956877)) (node (lf 97318323159184) (lf 963869282075836468) (lf 97318323159184) (lf 97318323159184)) (node (lf 62127843418185) (lf 140754333892628) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852564565) (lf 6936768487716607623190) (lf 7852564565) (lf 7852564565))) (node (node (lf 14563877015) (lf 13825064967) (lf 14563877015) (lf 14563877015)) (node (lf 105015642742935) (lf 927843783457488954) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909938767) (lf 936839988602601510) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326217) (lf 7674593222366639472676) (lf 3326217) (lf 3326217))) (node (node (lf 2617548835) (lf 819754098831573044) (lf 2617548835) (lf 2617548835)) (node (lf 8523341883) (lf 113258019897422) (lf 8523341883) (lf 8523341883)) (node (lf 108807456308923179341512744) (lf 1022435875822960708) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440955) (lf 7674692312553558081592) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286731) (lf 3260743) (lf 1153035866433257532) (lf 286731)) (node (lf 125906229436579) (lf 1144014371514466358) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806195463340117327904) (lf 15301640276) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 909387) (lf 17181925470) (lf 909387) (lf 909387))) (node (node (lf 1812045835) (lf 3539315) (lf 1812045835) (lf 1812045835)) (node (lf 59927477723149) (lf 1080958476085723180) (lf 59927477723149) (lf 59927477723149)) (node (lf 14564270277) (lf 846753702403866636) (lf 14564270277) (lf 14564270277)) (node (lf 141303419347177) (lf 1153024868229808142) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013723795) (lf 100061598367751) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 139650057355316) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1022424877887946778) (lf 14430134419) (lf 14430134419)) (node (lf 1007707) (lf 140747555454998) (lf 1007707) (lf 1007707))) (node (node (lf 102815008776339) (lf 131950455947354) (lf 102815008776339) (lf 102815008776339)) (node (lf 101717040857240) (lf 8486529196882861523002) (lf 101717040857240) (lf 101717040857240)) (node (lf 811075) (lf 138000521216048) (lf 811075) (lf 811075)) (node (lf 3227927) (lf 8560118003799113007142) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3473749) (lf 936857580453101638) (lf 1335443)) (node (lf 1035920284480454790) (lf 1294412) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1613893) (lf 8486529212276024311894) (lf 1613893) (lf 1613893)) (node (lf 1859755) (lf 1153011673955860492) (lf 1859755) (lf 1859755))) (node (node (lf 9887652990688889487364) (lf 3473791) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486540) (lf 126455380754476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124497688531386380) (lf 846754801915494414) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1007735) (lf 1153049057485979662) (lf 1007735) (lf 1007735))) (node (node (lf 10256777027746147745798) (lf 12482723845) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916265447573) (lf 113261912113206) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 1022431475360464928) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544365527102) (lf 1153011675298037792) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1319053) (lf 15436128358) (lf 1319053) (lf 1319053)) (node (lf 9224227824150619963546) (lf 1080981565829988428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 134705543946405) (lf 1044959920468590648) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227941) (lf 7010609521500759752752) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1171591) (lf 3162463) (lf 1171591) (lf 1171591)) (node (lf 11879653543) (lf 117658348109910) (lf 11879653543) (lf 11879653543)) (node (lf 98531217785703672605851654) (lf 17046683738) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177901) (lf 8560172032700990390284) (lf 16175177901) (lf 16175177901))) (node (node (lf 927828394254614662) (lf 1294343) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11142328850567661961230) (lf 7896044232040197341236) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 114912858267791) (lf 1022418280415428628) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023603) (lf 1153022669609173012) (lf 2023603) (lf 2023603))) (node (node (lf 2214797335) (lf 6040420357) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730989123407855638) (lf 126456051843126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549287205854838808) (lf 1022431475628900388) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3326211) (lf 1153024869437767712) (lf 3326211) (lf 3326211))) (node (node (lf 720663361889681550) (lf 139646433460231) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12685107373) (lf 139646433460300) (lf 12685107373) (lf 12685107373)) (node (lf 131407143297191) (lf 140750105632828) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522863) (lf 7674737344151785357360) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253511) (lf 3342697) (lf 1253511) (lf 1253511)) (node (lf 3959775267) (lf 1294460) (lf 3959775267) (lf 3959775267)) (node (lf 1646665) (lf 1144046255204171888) (lf 1646665) (lf 1646665)) (node (lf 17114718439) (lf 7674593210272011567118) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 98964972601396) (lf 10805715085) (lf 10805715085)) (node (lf 131953274978448) (lf 98964368687156) (lf 131953274978448) (lf 131953274978448)) (node (lf 12396716465226405969936) (lf 846759199962005526) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16443539636) (lf 7674638250666331865110) (lf 16443539636) (lf 16443539636))) (node (node (lf 12416458905) (lf 6040485893) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651925158) (lf 927843786141843514) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1576312102422495310) (lf 1044959919260631078) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3260685) (lf 7231916400593078714404) (lf 3260685) (lf 3260685))) (node (node (lf 11476967587) (lf 98966650388532) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866527) (lf 131955220676686) (lf 140200551866527) (lf 140200551866527)) (node (lf 132506789404873) (lf 1022431477910601798) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 7674701319752812838968) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440973) (lf 891817186132803646) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 102265185321018) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441185969377509408) (lf 126452159529044) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 614443) (lf 7674485122781442850828) (lf 614443) (lf 614443))) (node (node (lf 5033385995) (lf 3219847) (lf 5033385995) (lf 5033385995)) (node (lf 103915728511147) (lf 113261241024556) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638143177) (lf 1022425976460066828) (lf 15638143177) (lf 15638143177)) (node (lf 132506789224625) (lf 7674728318260832927758) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220629) (lf 12214902838) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 7896044233139708969014) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623764) (lf 1044959918455324698) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1711436586065756268) (lf 7010555466210603302938) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12684894363) (lf 8322236421) (lf 12684894363) (lf 12684894363)) (node (lf 1531963) (lf 126456320278586) (lf 1531963) (lf 1531963)) (node (lf 1859779) (lf 140749300523056) (lf 1859779) (lf 1859779)) (node (lf 3195163) (lf 1153024869840420902) (lf 3195163) (lf 3195163)))) (node (node (node (lf 106501) (lf 3473751) (lf 140750776680518) (lf 106501)) (node (lf 1384489) (lf 963883580558852174) (lf 1384489) (lf 1384489)) (node (lf 55531042086981) (lf 1080981566635507798) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941613) (lf 7010555458514021908492) (lf 1941613) (lf 1941613))) (node (node (lf 11610988683) (lf 98966650789940) (lf 11610988683) (lf 11610988683)) (node (lf 4228259883) (lf 9372026947921477763116) (lf 4228259883) (lf 4228259883)) (node (lf 52232238784583) (lf 1022425976594284558) (lf 52232238784583) (lf 52232238784583)) (node (lf 811091) (lf 6493974571253223391252) (lf 811091) (lf 811091))) (node (node (lf 118208171548823) (lf 102262903357445) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322458773) (lf 1144014369366638646) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 140748226584608) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153061709118619886) (lf 7010555469509138186272) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1548437) (lf 131950321827952) (lf 1548437) (lf 1548437)) (node (lf 4094124085) (lf 737356) (lf 4094124085) (lf 4094124085)) (node (lf 9003056068993060733092) (lf 1022421581634715708) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162407) (lf 1153024870511509552) (lf 3162407) (lf 3162407)))) (node (node (node (lf 139271) (lf 3391845) (lf 139271) (lf 139271)) (node (lf 12416524453) (lf 1144031963700510806) (lf 12416524453) (lf 12416524453)) (node (lf 113812943986883) (lf 9371981942711529554020) (lf 113812943986883) (lf 113812943986883)) (node (lf 8523751535) (lf 1153002877996924942) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473615) (lf 810742499852582956) (lf 3288473615) (lf 3288473615)) (node (lf 401453) (lf 837768495059386420) (lf 401453) (lf 401453)) (node (lf 1071971074416656582) (lf 1022424877485293588) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1859795) (lf 1153049057888632852) (lf 1859795) (lf 1859795))) (node (node (lf 3825410069) (lf 622599) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091751) (lf 12214829110) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311374549144) (lf 140752723410980) (lf 119311374549144) (lf 119311374549144)) (node (lf 3514795) (lf 7674737335355692335136) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 94568603811884) (lf 1318945) (lf 1318945)) (node (lf 4228341815) (lf 1080977167783460942) (lf 4228341815) (lf 4228341815)) (node (lf 9076843046387410583718) (lf 1022424880303865918) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408183) (lf 7969930285327948841008) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1253509) (lf 3457387) (lf 1253509) (lf 1253509)) (node (lf 11611234443) (lf 810742496027377708) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 124807724097604) (lf 7047028807) (lf 7047028807)) (node (lf 1974385) (lf 7010555459613533536270) (lf 1974385) (lf 1974385))) (node (node (lf 14027071633) (lf 1080962875676033076) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 12080332852) (lf 3959857203) (lf 3959857203)) (node (lf 14027448465) (lf 1022431474689376278) (lf 14027448465) (lf 14027448465)) (node (lf 8523800631) (lf 7305739397988488773654) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 1089620) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 1080966172667183162) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777825) (lf 1022420481317765168) (lf 1777825) (lf 1777825)) (node (lf 3211535) (lf 1153024869706203172) (lf 3211535) (lf 3211535))) (node (node (lf 8338730055520019054755) (lf 98966650716212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139650796044446) (lf 1144027563506499662) (lf 139650796044446) (lf 139650796044446)) (node (lf 1080992019110461640) (lf 140752723689542) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3547567) (lf 7674737348549831868472) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 1153035866164822072) (lf 155653)) (node (lf 55528894308389) (lf 100066162016310) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228325425) (lf 1144031961552699476) (lf 4228325425) (lf 4228325425)) (node (lf 1080992018976014504) (lf 140752723771472) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1646737) (lf 3441009) (lf 1646737) (lf 1646737)) (node (lf 26941055131661) (lf 7600896322462261133356) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047094345) (lf 1022401787203895308) (lf 7047094345) (lf 7047094345)) (node (lf 13577312605488510795824) (lf 792711606051405838) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812111379) (lf 98965107212340) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 9371972909123995729972) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 1022405086678351898) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 1153022669743390742) (lf 17114783959) (lf 17114783959))) (node (node (lf 1270064576834265106) (lf 139647037456468) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 3825655833) (lf 117660227125306) (lf 3825655833) (lf 3825655833)) (node (lf 14564335777) (lf 1130511270421233712) (lf 14564335777) (lf 14564335777)) (node (lf 3195157) (lf 6936768496512700645414) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1138823) (lf 3178833) (lf 7674737355146901635140) (lf 1138823)) (node (lf 1368103) (lf 1144016570537721914) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 1015892) (lf 13356277955) (lf 13356277955)) (node (lf 1941707) (lf 6493929530858903093260) (lf 1941707) (lf 1941707))) (node (node (lf 10403045515) (lf 3473789) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511117) (lf 8855401020266358947884) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198019) (lf 140752723214348) (lf 13893198019) (lf 13893198019)) (node (lf 9445818464107209818288) (lf 8560181040999756775438) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 83418980840614172431630340) (lf 102263507484730) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568007182266614972436) (lf 927841584031563830) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232775720983) (lf 828750299010629664) (lf 52232775720983) (lf 52232775720983)) (node (lf 1711436585663037500) (lf 792718203121172506) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12684845197) (lf 1035953267681312868) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124558541550600218) (lf 13825065036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 64328208785445) (lf 1022424879901212728) (lf 64328208785445) (lf 64328208785445)) (node (lf 3244321) (lf 936839988267057190) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1220741) (lf 3342681) (lf 140753058463838) (lf 1220741)) (node (lf 3288670245) (lf 117658348077140) (lf 3288670245) (lf 3288670245)) (node (lf 109964384813188) (lf 15301640282) (lf 109964384813188) (lf 109964384813188)) (node (lf 8389501029) (lf 1153018271025725452) (lf 8389501029) (lf 8389501029))) (node (node (lf 87420906365067) (lf 10604306516) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228259855) (lf 7600878312461798129716) (lf 4228259855) (lf 4228259855)) (node (lf 52232104534031) (lf 1044959917650018318) (lf 52232104534031) (lf 52232104534031)) (node (lf 2056437) (lf 6936768486617095995412) (lf 2056437) (lf 2056437))) (node (node (lf 118209782210711) (lf 1144016568860000314) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 1080963973643976758) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068102) (lf 1022418281489170468) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17249067249) (lf 792721501656055840) (lf 17249067249) (lf 17249067249))) (node (node (lf 88521357582479) (lf 1015815) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860077) (lf 15435874380) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731273252903) (lf 936852083230507068) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440941) (lf 855780692532379696) (lf 3440941) (lf 3440941)))) (node (node (node (lf 335889) (lf 3408231) (lf 335889) (lf 335889)) (node (lf 1400875) (lf 1035953269224816740) (lf 1400875) (lf 1400875)) (node (lf 127007486173379) (lf 131956831289446) (lf 127007486173379) (lf 127007486173379)) (node (lf 909415) (lf 7305631307199385174030) (lf 909415) (lf 909415))) (node (node (lf 3288604689) (lf 11543814188) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672337) (lf 1144013269854945332) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 124804502634516) (lf 1712209) (lf 1712209)) (node (lf 8389566565) (lf 7305658333195195957270) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893333) (lf 113258758045774) (lf 10268893333) (lf 10268893333)) (node (lf 135802102669463) (lf 102260621803578) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696389844702937114) (lf 1022421580158320678) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227913) (lf 140748226543648) (lf 3227913) (lf 3227913))) (node (node (lf 10805829785) (lf 11544018988) (lf 10805829785) (lf 10805829785)) (node (lf 1040447) (lf 117661569302606) (lf 1040447) (lf 1040447)) (node (lf 62129454243881) (lf 1044959920871243838) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277113) (lf 140749300285488) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 286727) (lf 3162439) (lf 1153025970828460092) (lf 286727)) (node (lf 88255274414891845003001860) (lf 1080963976731164726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094107681) (lf 8322236500) (lf 4094107681) (lf 4094107681)) (node (lf 892971) (lf 140754334449752) (lf 892971) (lf 892971))) (node (node (lf 7379454317793767374980) (lf 3391859) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 102266124582956) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270279) (lf 1022413881831981068) (lf 14564270279) (lf 14564270279)) (node (lf 132507192074449) (lf 7674674275065304383502) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403094675) (lf 837769595174993974) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 131953475846196) (lf 12282388627) (lf 12282388627)) (node (lf 6107586627) (lf 846761398985261082) (lf 6107586627) (lf 6107586627)) (node (lf 16577650871) (lf 891795195900248086) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550660251) (lf 117656804884566) (lf 12550660251) (lf 12550660251)) (node (lf 101717107974297) (lf 12482986042) (lf 101717107974297) (lf 101717107974297)) (node (lf 1859683) (lf 936845487771353136) (lf 1859683) (lf 1859683)) (node (lf 3326229) (lf 1153018272770555942) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3342673) (lf 8560226106682844512324) (lf 1204363)) (node (lf 127005875314855) (lf 10603937868) (lf 127005875314855) (lf 127005875314855)) (node (lf 14161600707) (lf 14362034262) (lf 14161600707) (lf 14161600707)) (node (lf 1958091) (lf 7674566187574735667212) (lf 1958091) (lf 1958091))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 11543461932) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 1022407284896333838) (lf 44535388872717) (lf 44535388872717)) (node (lf 958563) (lf 1153040261392826382) (lf 958563) (lf 958563))) (node (node (lf 810731505810817156) (lf 102263507599418) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995749) (lf 12214435894) (lf 103915996995749) (lf 103915996995749)) (node (lf 65427317907527) (lf 1022421579755667488) (lf 65427317907527) (lf 65427317907527)) (node (lf 14093884496544902529118) (lf 1153024869035114522) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12684894357) (lf 1144039658738401380) (lf 12684894357) (lf 12684894357)) (node (lf 105015911211163) (lf 8322187340) (lf 105015911211163) (lf 105015911211163)) (node (lf 130307766132933) (lf 1022431476971077688) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457315) (lf 7674674293757002055728) (lf 3457315) (lf 3457315)))) (node (node (node (lf 188423) (lf 3473755) (lf 188423) (lf 188423)) (node (lf 7046832169) (lf 1294420) (lf 7046832169) (lf 7046832169)) (node (lf 1630279) (lf 131949717749850) (lf 1630279) (lf 1630279)) (node (lf 8389500973) (lf 1153024868095590412) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600770206283894702214) (lf 131951999639664) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7449600039) (lf 837768491838160948) (lf 7449600039) (lf 7449600039)) (node (lf 114912858300615) (lf 1022407285298987028) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056439) (lf 792714904586289172) (lf 2056439) (lf 2056439))) (node (node (lf 7896026205551489900678) (lf 5637767175) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772698647) (lf 8855464076158700388406) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108003719927611542) (lf 1022424878559035428) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195139) (lf 7674674284960909033504) (lf 3195139) (lf 3195139))) (node (node (lf 105014032031895) (lf 17046683655) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723570810925) (lf 1144046255204073548) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407277777063) (lf 103360737558588) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408175) (lf 7969876242132420296752) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598057) (lf 3178857) (lf 598057) (lf 598057)) (node (lf 352291) (lf 16107421808) (lf 352291) (lf 352291)) (node (lf 8486466154191170060422) (lf 1144040757646032998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194343) (lf 1153011674090078222) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715087) (lf 819754097288069172) (lf 10805715087) (lf 10805715087)) (node (lf 131953275011240) (lf 98962086985780) (lf 131953275011240) (lf 131953275011240)) (node (lf 62127843418129) (lf 1022401787874983958) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852564533) (lf 7010555464011580047382) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780629) (lf 13825531982) (lf 10805780629) (lf 10805780629)) (node (lf 135802505322647) (lf 7896134307331279798330) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451415) (lf 1022431475763118118) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178765) (lf 6789194542823244169252) (lf 3178765) (lf 3178765))) (node (node (lf 2885984291) (lf 837768497341087796) (lf 2885984291) (lf 2885984291)) (node (lf 8523341879) (lf 8486529207877977800782) (lf 8523341879) (lf 8523341879)) (node (lf 13282128667113555558440) (lf 124807723860036) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473723) (lf 7969840217733447778360) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548875) (lf 3293511) (lf 1153040264479834172) (lf 548875)) (node (lf 99517413531813) (lf 102265185206330) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441185969646010416) (lf 125352647884884) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 909355) (lf 140753059471464) (lf 909355) (lf 909355))) (node (node (lf 2885787659) (lf 3252619) (lf 2885787659) (lf 2885787659)) (node (lf 90673421238059478307651620) (lf 11543347244) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 1022420478901846028) (lf 15638012101) (lf 15638012101)) (node (lf 132507057856689) (lf 7674701296663068655630) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161207443) (lf 1080963975053443126) (lf 14161207443) (lf 14161207443)) (node (lf 31339638579237) (lf 1144013269855338548) (lf 31339638579237) (lf 31339638579237)) (node (lf 117661905731730) (lf 1022425977399590938) (lf 117661905731730) (lf 117661905731730)) (node (lf 1007675) (lf 6493974574551758274586) (lf 1007675) (lf 1007675))) (node (node (lf 102815008776331) (lf 737285) (lf 102815008776331) (lf 102815008776331)) (node (lf 833265998702641304) (lf 125356808634426) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 811043) (lf 1044959919931719728) (lf 811043) (lf 811043)) (node (lf 3277079) (lf 1153022670817132582) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3490133) (lf 8560226107782356140102) (lf 1597587)) (node (lf 8486322021408760414342) (lf 10604216396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55530505150531) (lf 1026938371106963542) (lf 55530505150531) (lf 55530505150531)) (node (lf 2056363) (lf 7674593209172499939340) (lf 2056363) (lf 2056363))) (node (node (lf 9887797105876965343236) (lf 3506559) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709974640019669132) (lf 9371981911925203976236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124496039062568972) (lf 1022420479036063758) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974947) (lf 5903633724897170210836) (lf 974947) (lf 974947))) (node (node (lf 84023517546404981246148614) (lf 12483338298) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 963870381587464246) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038389123694614) (lf 1022435873407041568) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 115457101795695841518534718) (lf 1153012774809681952) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1548449) (lf 126452897906790) (lf 1548449) (lf 1548449)) (node (lf 9224218816401005428890) (lf 14362001484) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041039229124) (lf 140749837197368) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260709) (lf 7674692308155511570480) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 12416524455) (lf 1026938373388664918) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821732469624815622) (lf 139646433460314) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676909) (lf 1153035863212032012) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 1294471) (lf 1187857) (lf 1187857)) (node (lf 11142328850567661928462) (lf 837768492777685044) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 131405666967695) (lf 846758100450377748) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056419) (lf 1153024868632461332) (lf 2056419) (lf 2056419))) (node (node (lf 3825410071) (lf 6040420359) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730989123407757334) (lf 131953610063926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549287205720621080) (lf 936838890701586468) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3416479) (lf 7674701306558673305632) (lf 3416479) (lf 3416479))) (node (node (lf 855771900802187414) (lf 139647037456508) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12685058221) (lf 963883575726997582) (lf 12685058221) (lf 12685058221)) (node (lf 135805189808295) (lf 140752723607612) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375413) (lf 7969885249331675054128) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384583) (lf 3359083) (lf 1384583) (lf 1384583)) (node (lf 3959775243) (lf 17046945918) (lf 3959775243) (lf 3959775243)) (node (lf 4899528773) (lf 17046683772) (lf 4899528773) (lf 4899528773)) (node (lf 16040911055) (lf 747675609777618958) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 98961684070407) (lf 11879456909) (lf 11879456909)) (node (lf 1080961228892078224) (lf 1144013269855010868) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14027448521) (lf 1022420479572934678) (lf 14027448521) (lf 14027448521)) (node (lf 2023543) (lf 7969786155846221561878) (lf 2023543) (lf 2023543))) (node (node (lf 14563942553) (lf 6040485895) (lf 14563942553) (lf 14563942553)) (node (lf 9076653869361651925142) (lf 9371873833230728282170) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1576329145188270158) (lf 140752723427366) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3293453) (lf 7674638258362913259556) (lf 3293453) (lf 3293453))) (node (node (lf 12013838499) (lf 1035926880945750068) (lf 12013838499) (lf 12013838499)) (node (lf 140200551833759) (lf 1080977168588996686) (lf 140200551833759) (lf 140200551833759)) (node (lf 132506789404841) (lf 1022435875957178438) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375425) (lf 7969849224932702535736) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 936853182406590526) (lf 1138821)) (node (lf 8412490009117514285188) (lf 1026922980225876026) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441184869865881632) (lf 1144040757645852756) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 109412288176133264657432618) (lf 639588119208902668) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9597722763) (lf 3375485) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 94564040474668) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 1022431474018287628) (lf 1663051) (lf 1663051)) (node (lf 141303419117745) (lf 882783598598979598) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 46732801122323) (lf 100064484622390) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538661720085) (lf 837769592289312822) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308434414017740820) (lf 140754333941786) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14020088513050675347516) (lf 7231916395095520575514) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1319067) (lf 8322236423) (lf 1319067) (lf 1319067)) (node (lf 34638710399003) (lf 131953878499386) (lf 34638710399003) (lf 34638710399003)) (node (lf 1859747) (lf 140754334122032) (lf 1859747) (lf 1859747)) (node (lf 3244315) (lf 1153025969352065062) (lf 3244315) (lf 3244315)))) (node (node (node (lf 172037) (lf 3178841) (lf 1153049061244076102) (lf 172037)) (node (lf 2751782949) (lf 113260301598798) (lf 2751782949) (lf 2751782949)) (node (lf 97926090784102505085681668) (lf 14362312790) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584194661) (lf 7231916387398939181068) (lf 7584194661) (lf 7584194661))) (node (node (lf 11611021453) (lf 10603823109) (lf 11611021453) (lf 11611021453)) (node (lf 3288686607) (lf 11543740460) (lf 3288686607) (lf 3288686607)) (node (lf 44535523106831) (lf 936826794463068174) (lf 44535523106831) (lf 44535523106831)) (node (lf 811059) (lf 6789122476433113088020) (lf 811059) (lf 811059))) (node (node (lf 118209782161559) (lf 102263507877946) (lf 118209782161559) (lf 118209782161559)) (node (lf 6936804533563976614036) (lf 963870381855916086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 140752723378208) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445881521099734106302) (lf 7231916398394055458848) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1548429) (lf 131950456045680) (lf 1548429) (lf 1548429)) (node (lf 4094124077) (lf 8322236492) (lf 4094124077) (lf 4094124077)) (node (lf 9003074083391570215076) (lf 882808887701962812) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211559) (lf 7231979457584931782704) (lf 3211559) (lf 3211559)))) (node (node (node (lf 204807) (lf 3424613) (lf 204807) (lf 204807)) (node (lf 15637749925) (lf 126454441230426) (lf 15637749925) (lf 15637749925)) (node (lf 118211393167559) (lf 9372026978707803340900) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211023) (lf 7305586271203111387150) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957263) (lf 837764097616855084) (lf 5435957263) (lf 5435957263)) (node (lf 7583703085) (lf 9371783757939645825076) (lf 7583703085) (lf 7583703085)) (node (lf 936862535504150670) (lf 1022425976996937748) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1859763) (lf 6493974572352735019030) (lf 1859763) (lf 1859763))) (node (node (lf 5972893717) (lf 139646433067013) (lf 5972893717) (lf 5972893717)) (node (lf 105015777091735) (lf 139650191573046) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909905947) (lf 1022413883576811558) (lf 52232909905947) (lf 52232909905947)) (node (lf 3547567) (lf 891800693458386976) (lf 3547567) (lf 3547567))) (node (node (lf 158331889188880) (lf 94568603877420) (lf 158331889188880) (lf 158331889188880)) (node (lf 516155) (lf 13825114190) (lf 516155) (lf 516155)) (node (lf 9076870067985174806694) (lf 936853182742134846) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424567) (lf 936845485825196080) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384581) (lf 3539307) (lf 1384581) (lf 1384581)) (node (lf 12550758563) (lf 98967589650476) (lf 12550758563) (lf 12550758563)) (node (lf 5436416069) (lf 127558583541864) (lf 5436416069) (lf 5436416069)) (node (lf 62129856913489) (lf 7231916388498450808846) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14027202705) (lf 12080021509) (lf 14027202705) (lf 14027202705)) (node (lf 3557187619) (lf 98964368736308) (lf 3557187619) (lf 3557187619)) (node (lf 132505178595473) (lf 1022435872735952918) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986798679) (lf 7674674279463350894614) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738707987) (lf 688135) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 12482936890) (lf 1515577) (lf 1515577)) (node (lf 2105553) (lf 1130506872374657072) (lf 2105553) (lf 2105553)) (node (lf 3244303) (lf 7674701308757696561188) (lf 3244303) (lf 3244303))) (node (node (lf 1351717) (lf 1144013272002838580) (lf 1351717) (lf 1351717)) (node (lf 139650796011678) (lf 117653784674388) (lf 139650796011678) (lf 139650796011678)) (node (lf 1080992019110461608) (lf 140754334302278) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359043) (lf 7969885253729721565240) (lf 3359043) (lf 3359043)))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 972878680890736696) (lf 548869)) (node (lf 55528894341157) (lf 963870386419318838) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228325409) (lf 126450683035732) (lf 4228325409) (lf 4228325409)) (node (lf 909421) (lf 124809066037336) (lf 909421) (lf 909421))) (node (node (lf 1384601) (lf 3457393) (lf 1384601) (lf 1384601)) (node (lf 24741897609229) (lf 837764094328520748) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047159881) (lf 1022405085738827788) (lf 7047159881) (lf 7047159881)) (node (lf 13577312605488242360368) (lf 1153018271159943182) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5570207763) (lf 1144013269854748677) (lf 5570207763) (lf 5570207763)) (node (lf 12148170899) (lf 126455917625396) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1022408385213284378) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 1153024868766679062) (lf 17114783927) (lf 17114783927))) (node (node (lf 1270064576834265098) (lf 1026938371845161046) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 3825639449) (lf 963872583160873018) (lf 3825639449) (lf 3825639449)) (node (lf 17248755873) (lf 1022425978875985968) (lf 17248755873) (lf 17248755873)) (node (lf 3227925) (lf 7010555472807673069606) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204359) (lf 3211601) (lf 891820484667686980) (lf 1204359)) (node (lf 6912663591) (lf 113260301500492) (lf 6912663591) (lf 6912663591)) (node (lf 13624713411) (lf 17046683732) (lf 13624713411) (lf 13624713411)) (node (lf 1941675) (lf 1153003977374351372) (lf 1941675) (lf 1941675))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 130304812916909) (lf 117659287601196) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 140754333827084) (lf 13893197963) (lf 13893197963)) (node (lf 9445818464106941382832) (lf 1153030365788028942) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10182981059645284720644) (lf 927843786745823290) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93091568025196665124454420) (lf 100061195894838) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 1022418281220735008) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 1153018271965249562) (lf 2089087) (lf 2089087))) (node (node (lf 1269901) (lf 15301910628) (lf 1269901) (lf 1269901)) (node (lf 94905178115550791936065562) (lf 113258019799116) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 107598678076773038304280644) (lf 891813887933464632) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277089) (lf 140748629196838) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1351813) (lf 3359067) (lf 1351813) (lf 1351813)) (node (lf 3825541157) (lf 10603937876) (lf 3825541157) (lf 3825541157)) (node (lf 1026930679425286276) (lf 15435874394) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693645) (lf 6936804511016068513804) (lf 7315693645) (lf 7315693645))) (node (node (lf 113810124972175) (lf 117658348478550) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449485327) (lf 7896026217641687826484) (lf 7449485327) (lf 7449485327)) (node (lf 52232104501263) (lf 140752723230734) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007267) (lf 7010555462912068419604) (lf 2007267) (lf 2007267))) (node (node (lf 6715326495144419672198) (lf 1144016568389681159) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424645268) (lf 12214550582) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 972895731106496662) (lf 846766896543399972) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17249059056) (lf 1153018272367902752) (lf 17249059056) (lf 17249059056))) (node (node (lf 105014166282391) (lf 1106044) (lf 105014166282391) (lf 105014166282391)) (node (lf 4094074925) (lf 126452159529036) (lf 4094074925) (lf 4094074925)) (node (lf 108203214782563847118798886) (lf 1022431477239513148) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457325) (lf 8560145030894435418160) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598033) (lf 3424615) (lf 598033) (lf 598033)) (node (lf 368683) (lf 15302115428) (lf 368683) (lf 368683)) (node (lf 127008023109831) (lf 1080990362728530022) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523735119) (lf 7674566188674247294990) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436088337) (lf 94566926483500) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833321) (lf 113261777895476) (lf 132503030833321) (lf 132503030833321)) (node (lf 62127843434573) (lf 1044959918052671508) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566549) (lf 747680007824130070) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805780631) (lf 1080977169192976462) (lf 10805780631) (lf 10805780631)) (node (lf 105015642841239) (lf 12482871354) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696388194831515674) (lf 1022424878693253158) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260681) (lf 1153049058693939232) (lf 3260681) (lf 3260681))) (node (node (lf 1319065) (lf 94568604205100) (lf 1319065) (lf 1319065)) (node (lf 4228341815) (lf 963883578277150798) (lf 4228341815) (lf 4228341815)) (node (lf 62129454227529) (lf 1022425980218163268) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359035) (lf 7010609525898806263864) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548871) (lf 3211591) (lf 1153029269363392572) (lf 548871)) (node (lf 99517413499043) (lf 12215107638) (lf 99517413499043) (lf 99517413499043)) (node (lf 4094042145) (lf 139646433181780) (lf 4094042145) (lf 4094042145)) (node (lf 909411) (lf 127558583386206) (lf 909411) (lf 909411))) (node (node (lf 1138699) (lf 3424627) (lf 1138699) (lf 1138699)) (node (lf 33538393350157) (lf 837764097012875308) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638012103) (lf 1130500272888872972) (lf 15638012103) (lf 15638012103)) (node (lf 132507192074417) (lf 828740403070435342) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161191059) (lf 837769595309211702) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 1080962874937835572) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 1022420479841370138) (lf 6107586579) (lf 6107586579)) (node (lf 1024123) (lf 1153035863883120662) (lf 1024123) (lf 1024123))) (node (node (lf 12550627475) (lf 1144031962022789206) (lf 12550627475) (lf 12550627475)) (node (lf 833265998702641304) (lf 102262903619642) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 827491) (lf 1130517867491098672) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 6936804525309719674918) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3375445) (lf 1153049061109858372) (lf 1335435)) (node (lf 127005875298467) (lf 126454441230412) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161633475) (lf 117656066408534) (lf 14161633475) (lf 14161633475)) (node (lf 1958059) (lf 1153009474932572172) (lf 1958059) (lf 1958059))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 1144008871808548908) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 1022408384407977998) (lf 59928820162573) (lf 59928820162573)) (node (lf 958547) (lf 1044913185855619086) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 1080966174076698682) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 927841584434233398) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 1022424878290599968) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902529086) (lf 1153035864151556122) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1319061) (lf 1080990363466727526) (lf 1319061) (lf 1319061)) (node (lf 9224227824150620029098) (lf 139646433132620) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134705812644005) (lf 1022435875017654328) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178789) (lf 8560118009296671146032) (lf 3178789) (lf 3178789)))) (node (node (node (lf 319495) (lf 3490139) (lf 319495) (lf 319495)) (node (lf 7046897705) (lf 10604216404) (lf 7046897705) (lf 7046897705)) (node (lf 56630687948871) (lf 1144046255204073562) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315497005) (lf 7674701295563557027852) (lf 7315497005) (lf 7315497005))) (node (node (lf 927820697673220230) (lf 1294341) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11142112670088564097038) (lf 7600896326860307644468) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 114912858300559) (lf 1022408384810631188) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023651) (lf 1153018271562596372) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 117653516156935) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 125356540198966) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1022425978070679588) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 7969822190140798730272) (lf 3227907) (lf 3227907))) (node (node (lf 105014032031887) (lf 17046757502) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399665325) (lf 1015884) (lf 103916399665325) (lf 103916399665325)) (node (lf 135805324288167) (lf 1044938474623098940) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440943) (lf 882802290296651824) (lf 3440943) (lf 3440943)))) (node (node (node (lf 79791760605869320014184452) (lf 3211625) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 483371) (lf 131951999549552) (lf 483371) (lf 483371)) (node (lf 8486466157489772093574) (lf 16107143280) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 17114734831) (lf 6494001589552452780046) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456911) (lf 837768495663366196) (lf 11879456911) (lf 11879456911)) (node (lf 1080961228892078224) (lf 1026919677798547508) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12396576851988690042896) (lf 1022405086409916438) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852433461) (lf 7231916392896497319958) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393365) (lf 1144027563976278094) (lf 12416393365) (lf 12416393365)) (node (lf 135801968320663) (lf 927843783860142138) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451407) (lf 1022435873809694758) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195149) (lf 6936768495413189017636) (lf 3195149) (lf 3195149))) (node (node (lf 87650737709102135901454371) (lf 98966650322996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105015911309471) (lf 125358150811726) (lf 105015911309471) (lf 105015911309471)) (node (lf 13282160193960348811304) (lf 1044959921273897028) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3506491) (lf 846777891324133432) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 140750105591868) (lf 286739)) (node (lf 125905692598437) (lf 927843788423544890) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441185969646010400) (lf 1144039658134208596) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 811083) (lf 5903597691702104670220) (lf 811083) (lf 811083))) (node (node (lf 1812062219) (lf 3449251) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238059478307651596) (lf 94566322110508) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564335817) (lf 1022421578413490188) (lf 14564335817) (lf 14564335817)) (node (lf 141303419347153) (lf 1153025967741452302) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14161240211) (lf 1080963975187660854) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286629) (lf 7600896327959819272246) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 1022431474957811738) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089211) (lf 6789122479731647971354) (lf 2089211) (lf 2089211))) (node (node (lf 10805797013) (lf 737287) (lf 10805797013) (lf 10805797013)) (node (lf 101717040758936) (lf 1026922977944174650) (lf 101717040758936) (lf 101717040758936)) (node (lf 1876195) (lf 140749300326448) (lf 1876195) (lf 1876195)) (node (lf 3326231) (lf 7010609516003201613862) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3539285) (lf 1153035867104346182) (lf 1597603)) (node (lf 1035927981128999046) (lf 139648580960332) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 46734412161093) (lf 126458199326806) (lf 46734412161093) (lf 46734412161093)) (node (lf 1663147) (lf 6789194529629104635916) (lf 1663147) (lf 1663147))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 131952938975276) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 1022421578547707918) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 6789077440436839301140) (lf 974931) (lf 974931))) (node (node (lf 10256777044238889312262) (lf 12482723847) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 134702591025317) (lf 100061598613558) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 124805307940896) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304358953151) (lf 6789194540624220913696) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12684796045) (lf 1144040758115811430) (lf 12684796045) (lf 12684796045)) (node (lf 9224227823600260169882) (lf 117656066375756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041039229092) (lf 140752723574840) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309861) (lf 7969840213335401267248) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 15637749927) (lf 1080981568917209174) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821735768226848774) (lf 126459138850916) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1957999) (lf 1153049057351761932) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 10604290172) (lf 1140973581) (lf 1140973581)) (node (lf 11142328850567259275278) (lf 8412553066105004310580) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 113813078204559) (lf 1022420479438716948) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056403) (lf 1153035863748902932) (lf 2056403) (lf 2056403))) (node (node (lf 5972893719) (lf 622597) (lf 5972893719) (lf 5972893719)) (node (lf 105015777091763) (lf 1080963974449463350) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564384969) (lf 124805576376356) (lf 14564384969) (lf 14564384969)) (node (lf 3449251) (lf 1153025968949411872) (lf 3449251) (lf 3449251))) (node (node (lf 855771900802187406) (lf 810742501530304556) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 103916332548268) (lf 113255738146894) (lf 103916332548268) (lf 103916332548268)) (node (lf 9076870068535266394310) (lf 140750105829436) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424565) (lf 891809489551409200) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646727) (lf 3391851) (lf 1646727) (lf 1646727)) (node (lf 11611234467) (lf 139648580960380) (lf 11611234467) (lf 11611234467)) (node (lf 5436416071) (lf 124805710831654) (lf 5436416071) (lf 5436416071)) (node (lf 17114718415) (lf 1153012773601722382) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940557) (lf 98964972716084) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 117659824472116) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 1022424877619511318) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523800679) (lf 792716004097916950) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139161) (lf 126452897726548) (lf 14564139161) (lf 14564139161)) (node (lf 9076626847213796245654) (lf 963872580610719802) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777873) (lf 1022418282294476848) (lf 1777873) (lf 1777873)) (node (lf 3326221) (lf 8560081973902582349860) (lf 3326221) (lf 3326221))) (node (node (lf 11476983971) (lf 1080962877219536948) (lf 11476983971) (lf 11476983971)) (node (lf 105015844192414) (lf 13825441870) (lf 105015844192414) (lf 105015844192414)) (node (lf 132506789388489) (lf 124807858077766) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408193) (lf 1153025970560024632) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1153035866567475262) (lf 1204357)) (node (lf 8412526037914533249156) (lf 1080966175754420282) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1597507) (lf 16107044948) (lf 1597507) (lf 1597507)) (node (lf 1958125) (lf 7231790286609372577804) (lf 1958125) (lf 1958125))) (node (node (lf 10403029131) (lf 3391869) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511141) (lf 11543412780) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302231115) (lf 1022435872064864268) (lf 5302231115) (lf 5302231115)) (node (lf 9445818464107210014928) (lf 1153029266276384782) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 46732801155093) (lf 100064618840118) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987297813) (lf 102266795671606) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1022407286104293408) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756220) (lf 7305703371390492999706) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10403094669) (lf 9060712538) (lf 10403094669) (lf 10403094669)) (node (lf 34638576115739) (lf 12483264570) (lf 34638576115739) (lf 34638576115739)) (node (lf 1876069) (lf 846777891659677752) (lf 1876069) (lf 1876069)) (node (lf 3277083) (lf 7674737338654227218470) (lf 3277083) (lf 3277083)))) (node (node (node (lf 303109) (lf 3211609) (lf 1044949469739335760) (lf 303109)) (node (lf 3288670247) (lf 1080977170870698062) (lf 3288670247) (lf 3288670247)) (node (lf 97926681079912863791333380) (lf 139652339056726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389533805) (lf 7674638245168773726220) (lf 8389533805) (lf 8389533805))) (node (node (lf 774698310208405636) (lf 10603823111) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228259879) (lf 139649520484396) (lf 4228259879) (lf 4228259879)) (node (lf 61029271347279) (lf 1022431474152505358) (lf 61029271347279) (lf 61029271347279)) (node (lf 679987) (lf 7969714097152671875092) (lf 679987) (lf 679987))) (node (node (lf 100615985488019) (lf 102262903357447) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424759972) (lf 117659958689846) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 140754333990944) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153061709118619838) (lf 7305703374689027883040) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 846764701211852940) (lf 1144046255673950320) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8389107771) (lf 139646433181772) (lf 8389107771) (lf 8389107771)) (node (lf 1892455) (lf 1022424880169648188) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 7305766433879904206896) (lf 3309863) (lf 3309863)))) (node (node (node (lf 335879) (lf 3457381) (lf 335879) (lf 335879)) (node (lf 12416589993) (lf 131951999451226) (lf 12416589993) (lf 12416589993)) (node (lf 127007486189767) (lf 15301836900) (lf 127007486189767) (lf 127007486189767)) (node (lf 925807) (lf 7674521152677973508110) (lf 925807) (lf 925807))) (node (node (lf 2214731789) (lf 94566926204972) (lf 2214731789) (lf 2214731789)) (node (lf 925745) (lf 98961684267060) (lf 925745) (lf 925745)) (node (lf 1071971074416656526) (lf 936830092997951508) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1728691) (lf 6789122477532624715798) (lf 1728691) (lf 1728691))) (node (node (lf 3825475609) (lf 139646903238732) (lf 3825475609) (lf 3825475609)) (node (lf 135802505339063) (lf 927843783054819386) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909840411) (lf 1022418281623388198) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 936836689732173856) (lf 3383707) (lf 3383707))) (node (node (lf 10805829785) (lf 963864888861179948) (lf 10805829785) (lf 10805829785)) (node (lf 8523341883) (lf 113258019848270) (lf 8523341883) (lf 8523341883)) (node (lf 1908841) (lf 1022431477373730878) (lf 1908841) (lf 1908841)) (node (lf 3473719) (lf 1153035865627951152) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646725) (lf 3285391) (lf 1646725) (lf 1646725)) (node (lf 12550758539) (lf 810742499248603180) (lf 12550758539) (lf 12550758539)) (node (lf 5973286981) (lf 1022395190134030348) (lf 5973286981) (lf 5973286981)) (node (lf 62129454063665) (lf 7305703364793423233038) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7674638256168252850316) (lf 12080685108) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959873587) (lf 1144013269855060020) (lf 3959873587) (lf 3959873587)) (node (lf 16174948553) (lf 124804636852246) (lf 16174948553) (lf 16174948553)) (node (lf 7986798647) (lf 7969822184643240591382) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738707979) (lf 9060712532) (lf 50031738707979) (lf 50031738707979)) (node (lf 3825655861) (lf 102262903570490) (lf 3825655861) (lf 3825655861)) (node (lf 1712289) (lf 855780692867924016) (lf 1712289) (lf 1712289)) (node (lf 3260687) (lf 1153025969217847332) (lf 3260687) (lf 3260687))) (node (node (lf 55528894275619) (lf 837769596852715574) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228358201) (lf 1080981565829988436) (lf 4228358201) (lf 4228358201)) (node (lf 8855486620552901755048) (lf 1022435876628267088) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490115) (lf 891813887597920312) (lf 3490115) (lf 3490115)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 1153040264211398712) (lf 90119)) (node (lf 88253503491431971867082756) (lf 100066162065462) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228259873) (lf 131948912263252) (lf 4228259873) (lf 4228259873)) (node (lf 893027) (lf 1044959922616074328) (lf 893027) (lf 893027))) (node (node (lf 1646745) (lf 3482023) (lf 1646745) (lf 1646745)) (node (lf 33538124898317) (lf 7896044227642150830124) (lf 33538124898317) (lf 33538124898317)) (node (lf 13490512069) (lf 1022407284762116108) (lf 13490512069) (lf 13490512069)) (node (lf 13577312604388730732592) (lf 6936804512115580141582) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812127763) (lf 1144013270325116980) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 1035926878664048692) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 1022413882771505178) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 1153029266813255702) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671579283) (lf 14362386518) (lf 10671579283) (lf 10671579283)) (node (lf 11511025036863824265240) (lf 9371909862027747311674) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 17248690337) (lf 936845486160740400) (lf 17248690337) (lf 17248690337)) (node (lf 3277077) (lf 7231916401692590342182) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335431) (lf 3244369) (lf 8560181070686570725444) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 10603888716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161584323) (lf 139646433460308) (lf 14161584323) (lf 14161584323)) (node (lf 1958115) (lf 6493947545257412608012) (lf 1958115) (lf 1958115))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577741) (lf 963864886579478572) (lf 130304007577741) (lf 130304007577741)) (node (lf 113263322349706) (lf 1022398488803180558) (lf 113263322349706) (lf 113263322349706)) (node (lf 9445818463007429755056) (lf 8560226076996030562318) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12147925139) (lf 102263507550266) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740197) (lf 100061598548022) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232641470535) (lf 846764697520144416) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826975096895) (lf 7010591495007622332442) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1548443) (lf 15301640199) (lf 1548443) (lf 1548443)) (node (lf 105016045559963) (lf 131948912214092) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076773038304280612) (lf 1022425979412856888) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326241) (lf 7010591507102250238000) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1613957) (lf 3391835) (lf 1613957) (lf 1613957)) (node (lf 7046766629) (lf 126454441230420) (lf 7046766629) (lf 7046766629)) (node (lf 125357547602052) (lf 1144040757645852762) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315693613) (lf 7674674273965792755724) (lf 7315693613) (lf 7315693613))) (node (node (lf 113810124955787) (lf 10604306522) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228210703) (lf 819754094268170292) (lf 4228210703) (lf 4228210703)) (node (lf 100949364644900102929465414) (lf 140754333843470) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007251) (lf 7674638249566820237332) (lf 2007251) (lf 2007251))) (node (node (lf 7895918115861830975622) (lf 1144016568994218042) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1499191) (lf 100063880364086) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068054) (lf 1022420480512458788) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3162371) (lf 6936804522011184791584) (lf 3162371) (lf 3162371))) (node (node (lf 105014166282383) (lf 17046683653) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389107765) (lf 16107044940) (lf 8389107765) (lf 8389107765)) (node (lf 108203214782563297027211302) (lf 972880880249536572) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522861) (lf 1153025970023153712) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335897) (lf 3457383) (lf 335897) (lf 335897)) (node (lf 3020251171) (lf 1080990365010231398) (lf 3020251171) (lf 3020251171)) (node (lf 7896134315035445444742) (lf 15436054630) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1040495) (lf 1153009475066789902) (lf 1040495) (lf 1040495))) (node (node (lf 5436219409) (lf 1144008872278605868) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 927840487606960180) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535523155985) (lf 140752723279892) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389566517) (lf 6789194535126662774806) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393367) (lf 13825515598) (lf 12416393367) (lf 12416393367)) (node (lf 100617327796375) (lf 1144016568389828666) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825607806998102042) (lf 1022425978204897318) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293449) (lf 6789149506826970382372) (lf 3293449) (lf 3293449))) (node (node (lf 1319057) (lf 1144008873956327468) (lf 1319057) (lf 1319057)) (node (lf 69823216705591) (lf 13825163342) (lf 69823216705591) (lf 69823216705591)) (node (lf 62129454227497) (lf 1022431477776384068) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391803) (lf 7231970454783723536440) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 1153030368875036732) (lf 155659)) (node (lf 125905692565667) (lf 100066162343990) (lf 125905692565667) (lf 125905692565667)) (node (lf 3825606689) (lf 1080989262411497556) (lf 3825606689) (lf 3825606689)) (node (lf 1007727) (lf 17181728862) (lf 1007727) (lf 1007727))) (node (node (lf 1006739467) (lf 3473779) (lf 1006739467) (lf 1006739467)) (node (lf 33538124849165) (lf 9371783753541599313964) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399365) (lf 1022418279878557708) (lf 14027399365) (lf 14027399365)) (node (lf 132507191877809) (lf 1153022669206519822) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 100061598367749) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 12080611380) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 1022421579353014298) (lf 14430134467) (lf 14430134467)) (node (lf 1040507) (lf 1044917583902130198) (lf 1040507) (lf 1040507))) (node (node (lf 12550627467) (lf 1144031962157006934) (lf 12550627467) (lf 12550627467)) (node (lf 101717040857256) (lf 1144016568389943354) (lf 101717040857256) (lf 101717040857256)) (node (lf 843875) (lf 1022435874480783408) (lf 843875) (lf 843875)) (node (lf 3211543) (lf 7231952430489609371686) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3424597) (lf 7969930297422576746566) (lf 1597579)) (node (lf 819747502366670982) (lf 131951999451212) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8338874188302428700867) (lf 1144031961552732246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859787) (lf 7674584201973245181964) (lf 1859787) (lf 1859787))) (node (node (lf 42334217707533) (lf 3441023) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707655931444491223180) (lf 125355869110316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531386436) (lf 828740403405979662) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958515) (lf 140747018584078) (lf 958515) (lf 958515))) (node (node (lf 10256632912558071889926) (lf 1080966174210916410) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103916265447589) (lf 927841584836886582) (lf 103916265447589) (lf 103916265447589)) (node (lf 65427317907479) (lf 1022425977802244128) (lf 65427317907479) (lf 65427317907479)) (node (lf 14093884496544902398014) (lf 1153049058291286042) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12684894349) (lf 15435874309) (lf 12684894349) (lf 12684894349)) (node (lf 9224227824150620029082) (lf 1035945568885194828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108474179749) (lf 124806918553656) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195173) (lf 1153022671488221232) (lf 3195173) (lf 3195173)))) (node (node (node (lf 581639) (lf 3539291) (lf 581639) (lf 581639)) (node (lf 11342766245) (lf 139648580960340) (lf 11342766245) (lf 11342766245)) (node (lf 98530627489893313900199942) (lf 1015898) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177957) (lf 7674728317161321299980) (lf 16175177957) (lf 16175177957))) (node (node (lf 927828394321764486) (lf 1294469) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11142328850567661961254) (lf 837768492375031860) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 131405666967751) (lf 1022413882368851988) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023635) (lf 6936804515414115024916) (lf 2023635) (lf 2023635))) (node (node (lf 1677910037) (lf 117656804573260) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855654) (lf 9371972910223507357750) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691760790363645214744) (lf 936838889090973732) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260675) (lf 1153022670414479392) (lf 3260675) (lf 3260675))) (node (node (lf 105014031999119) (lf 139646903238780) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685107381) (lf 17046683724) (lf 12685107381) (lf 12685107381)) (node (lf 128108608413863) (lf 1044959920737026108) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457327) (lf 1153029268558086192) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187975) (lf 3309929) (lf 1187975) (lf 1187975)) (node (lf 352267) (lf 1144046257351671920) (lf 352267) (lf 352267)) (node (lf 8486466157489704943750) (lf 139654083887216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 7305658328797149446158) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940559) (lf 837768495797583924) (lf 14026940559) (lf 14026940559)) (node (lf 131953275011216) (lf 12080283700) (lf 131953275011216) (lf 131953275011216)) (node (lf 12396716465226540187664) (lf 1022408384944848918) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16443547829) (lf 7305703369191469744150) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563877013) (lf 117656804573268) (lf 14563877013) (lf 14563877013)) (node (lf 7010591510958326464662) (lf 113262180548666) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364418639) (lf 124805710594086) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244301) (lf 7010555471708161441828) (lf 3244301) (lf 3244301))) (node (node (lf 11208532131) (lf 927840489888661556) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866551) (lf 126457662455886) (lf 140200551866551) (lf 140200551866551)) (node (lf 132506789404901) (lf 140752723673156) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522875) (lf 1153024871048380472) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548883) (lf 3375437) (lf 1153049060572987452) (lf 548883)) (node (lf 125906229502117) (lf 102265185271866) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441185969645944864) (lf 15435874388) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 811051) (lf 7305550241306580729868) (lf 811051) (lf 811051))) (node (node (lf 2885902347) (lf 3187075) (lf 2885902347) (lf 2885902347)) (node (lf 97318390292645) (lf 1144008871808434220) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638077641) (lf 1022424876948422668) (lf 15638077641) (lf 15638077641)) (node (lf 141303419314353) (lf 7305793436785970806798) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7748434236364146507923) (lf 12214255621) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 837769591886659638) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063486623812) (lf 124804905287706) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056379) (lf 6789194537325686030362) (lf 2056379) (lf 2056379))) (node (node (lf 10805797005) (lf 1106010) (lf 10805797005) (lf 10805797005)) (node (lf 101716906541208) (lf 9371972912422530613306) (lf 101716906541208) (lf 101716906541208)) (node (lf 1892579) (lf 140752723509296) (lf 1892579) (lf 1892579)) (node (lf 3162395) (lf 8560136018197622521894) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 1044943972181196870) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 113260301549646) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 55530505183301) (lf 131955757547606) (lf 55530505183301) (lf 55530505183301)) (node (lf 9224444023323630321834) (lf 6936768482219049484300) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9887797121270329483268) (lf 1089543) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3288686631) (lf 1080958476891324460) (lf 3288686631) (lf 3288686631)) (node (lf 44535523139599) (lf 1022424877082640398) (lf 44535523139599) (lf 44535523139599)) (node (lf 974899) (lf 7969669061156398088212) (lf 974899) (lf 974899))) (node (node (lf 100615985504407) (lf 12483354682) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702591025301) (lf 12214501430) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 1044959918857977888) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304358887615) (lf 6936768493214165762080) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1220749) (lf 1144040758250029158) (lf 1220749) (lf 1220749)) (node (lf 1548349) (lf 131948912263244) (lf 1548349) (lf 1548349)) (node (lf 8707908163813707907236) (lf 855787289937690684) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326245) (lf 846773493277622320) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (node (lf 11879653541) (lf 14362591318) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821735768159698950) (lf 1035953266943115364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211047) (lf 7674512145478718750734) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731791) (lf 10604306556) (lf 2214731791) (lf 2214731791)) (node (lf 1450033) (lf 102266661453876) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 1022421578950361108) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056371) (lf 140747421237268) (lf 2056371) (lf 2056371))) (node (node (lf 2214797333) (lf 1089612) (lf 2214797333) (lf 2214797333)) (node (lf 101717107957911) (lf 9372026953419035902006) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384921) (lf 1044959919126413348) (lf 14564384921) (lf 14564384921)) (node (lf 3482023) (lf 1153029267484344352) (lf 3482023) (lf 3482023))) (node (node (lf 855771900802154638) (lf 837764099294576684) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1564735) (lf 1035941170838667342) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394278) (lf 140754334220348) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522869) (lf 1153030368069730352) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1187973) (lf 3441003) (lf 1187973) (lf 1187973)) (node (lf 12550774955) (lf 6862999537914772619308) (lf 12550774955) (lf 12550774955)) (node (lf 5973286983) (lf 138001326563388) (lf 5973286983) (lf 5973286983)) (node (lf 1144046262788341966) (lf 6936768483318561112078) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 11879587985) (lf 1035926879402246196) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 963869284625989684) (lf 3691421747) (lf 3691421747)) (node (lf 16174948559) (lf 1022425977131155478) (lf 16174948559) (lf 16174948559)) (node (lf 8523800663) (lf 1153018271696814102) (lf 8523800663) (lf 8523800663))) (node (node (lf 7969822190145161576596) (lf 688133) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076653869361651826838) (lf 102260621869114) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2105561) (lf 846773493613166640) (lf 2105561) (lf 2105561)) (node (lf 3162383) (lf 1153018272636338212) (lf 3162383) (lf 3162383))) (node (node (lf 12013854883) (lf 12080889908) (lf 12013854883) (lf 12013854883)) (node (lf 139650796044470) (lf 139651802185806) (lf 139650796044470) (lf 139650796044470)) (node (lf 132506789388457) (lf 1044959921408114758) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522881) (lf 1153029269094957112) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 1044939574134685758) (lf 1335429)) (node (lf 8412526040113556504708) (lf 12483543098) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4765294659) (lf 131949717749844) (lf 4765294659) (lf 4765294659)) (node (lf 1941731) (lf 7674512144379207122956) (lf 1941731) (lf 1941731))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 94566322176044) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107537483) (lf 124803965763596) (lf 6107537483) (lf 6107537483)) (node (lf 9445818464107210014896) (lf 7674737325460087685134) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10182836929063844724740) (lf 1144014369836744758) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 837769594571014198) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775721031) (lf 1022408385615937568) (lf 52232775721031) (lf 52232775721031)) (node (lf 1711436586065690684) (lf 7674638252865355120666) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12684845205) (lf 139646903238746) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550665770) (lf 139650460008506) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 59930430971941) (lf 1022420481854636088) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178785) (lf 891803991993270310) (lf 3178785) (lf 3178785)))) (node (node (node (lf 565253) (lf 3227993) (lf 140751447769168) (lf 565253)) (node (lf 3825541159) (lf 13825720398) (lf 3825541159) (lf 3825541159)) (node (lf 97926681115941660810297348) (lf 1144031961553010774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584194637) (lf 7969786150348663422988) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 10603888645) (lf 1171471) (lf 1171471)) (node (lf 3288653839) (lf 1144008871808827436) (lf 3288653839) (lf 3288653839)) (node (lf 52232238784527) (lf 1022435872199081998) (lf 52232238784527) (lf 52232238784527)) (node (lf 111830139851395718072385586) (lf 1153009475469443092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118208171532435) (lf 102263642095674) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 963870384137617462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 1022408385884373028) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061709118554302) (lf 7674638256163890004000) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 88521357615255) (lf 1015813) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064504365) (lf 1080989262411497548) (lf 33539064504365) (lf 33539064504365)) (node (lf 65428391796839) (lf 891816086956720188) (lf 65428391796839) (lf 65428391796839)) (node (lf 3326247) (lf 7674701315354766327856) (lf 3326247) (lf 3326247)))) (node (node (node (lf 204805) (lf 3506533) (lf 204805) (lf 204805)) (node (lf 15637815465) (lf 1294426) (lf 15637815465) (lf 15637815465)) (node (lf 127008023060679) (lf 139653278580836) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523735143) (lf 1153003977508569102) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 1080958477495304236) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672361) (lf 12080218164) (lf 62125695672361) (lf 62125695672361)) (node (lf 1071971074416623758) (lf 1022431474555158548) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9224480056518695862450) (lf 7969714098252183502870) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972959257) (lf 139646433067015) (lf 5972959257) (lf 5972959257)) (node (lf 101717107859607) (lf 102260219150394) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696389844703002698) (lf 846767996055027750) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178761) (lf 1153035864554209312) (lf 3178761) (lf 3178761))) (node (node (lf 10805829777) (lf 94568603926572) (lf 10805829777) (lf 10805829777)) (node (lf 516151) (lf 1144027563506171982) (lf 516151) (lf 516151)) (node (lf 62129454243941) (lf 1022435875420307518) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522871) (lf 972874282844225584) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1253521) (lf 3375473) (lf 1253521) (lf 1253521)) (node (lf 837764100167843978) (lf 9371756731943835041836) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7047028805) (lf 1022398488668962828) (lf 7047028805) (lf 7047028805)) (node (lf 13577312605488510992464) (lf 7674638246268285353998) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 12080021511) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 125356405981236) (lf 12282405043) (lf 12282405043)) (node (lf 16174948497) (lf 1044959918186889238) (lf 16174948497) (lf 16174948497)) (node (lf 7986667575) (lf 828744801116946454) (lf 7986667575) (lf 7986667575))) (node (node (lf 1270046982567772170) (lf 139646433132549) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 31339772813353) (lf 1144016568389894202) (lf 31339772813353) (lf 31339772813353)) (node (lf 2105505) (lf 1022421580829409328) (lf 2105505) (lf 2105505)) (node (lf 3326223) (lf 140748494979108) (lf 3326223) (lf 3326223))) (node (node (lf 29140078370853) (lf 100066161950774) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228358193) (lf 14362001492) (lf 4228358193) (lf 4228358193)) (node (lf 1049465172316979368) (lf 124808529166416) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3178821) (lf 1153030368606601272) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p30666 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eee4568753108e22a43ae889b0e321ab42af445d8c46165c7dd85b508ba1b042ea504f8cb23ef6387872c9f77188c25190ca8b7b16f44fb4865a1ae1cb22dec9010b7a21947dd904f0e2e08c40fa90c49f770fb411a48658dea16f42c786590e1e088c480825104a60f8c7dd83ed046e07d439688af11621d543ab88650f9e171433b85df14f62bfc32983d105593eee48085bd1f761bd432c870f04463ef4131827704f629ec11b82db0a6643647e2caf50ad62be27dec9010b7a3eec38b90c49f7707dc18382368fcf1654329908e8a671c2c0a183728983130458883e3161e436c29947d1a18222a2299c61d0c4e14cc12a824f161e1f442608b1121a61c3412886550c5a1cb4454875d11361c6c1db82ad079229ea3e8c6e10dc616d457f44c1961e14cc127825504a6094404480810caa18b430e8223120219d4336867115ca2c2c582863d0fa22b2411b802d006a033423483df09822b5c3f38f6f87e227da3f3c66d161619d457282dd1cf23ef42628fc289831bf4386826d05fa0b541cf83b7078642da16ac58f0fce1fac3a987570f96218c43c82d50982171a3e8c671160a19b4585867515ca240438287d107ae0b741ed8ad713ee0c1c1b9814315f22bd42368569089a3f52260c4c10c351f463368b0b0c7a19c4582867515ca1c3432a862d0c52189c30e890105ba437456b83ef060e0eb47e28f6f076e177c85a8aff1f763f0c2da90ab0dc23ef438d84c5114e43243adc75b0fa1437638683bd04da0b3c3e487cb0eba1d4c44d87e70e361abc1cf50d38dea1be4582822b15914346204834ea18f1f3485fc89510c920e613682ce8cef099416d82ce87230e4430d45d1889a171a299c5d1005a07dc57c8677162219d44808671046a431c5828655044627dc382858f15ca24041f990bf025a050c57a86fb089a14242e3853310ce221c41c50c78e0a2b94480856915ea27dc0a183f3217f0dcc1cb807f03c603340eb467795f21c442e8822321ba19dc2b68ae50ce619bc5828b0b05ba0f8c80dc58f0caa18ac39688a9115e22c43ae87550eae21fc43287cf0b8e0b3c169844b0c1602fc26d84e30d0519de2e890dd15f21c440f78655044619dc572866f1616406c869861907c6431a80dcb0b0caa18b430e90df07c61cac45887570f9e438233bc5d121ba1c9457c871103ee07bc32a862d0c3a088c48084b50942434c8718b05046a19dc2c790d114f60ab416b868f07c61ccc85f88af11621d543ab89f710ca1f3c2e382cf097609b480d83ed15ad438e57c84a10ba24374869871103de1954316861d044619ac1168b0b15920fac39988b10eae1f3c86f90e1859e099453d82ad056603cc17850df8c5a187416b82db216d437637a86f9160a08b456450d3876e2be4388865521a62b5c13683e90e6622b43a987e710ea0e7c35d861b161e436e3248adea1a72be41e88a7b04461c4432a826507c6434a86cc73321af42ec16750d58c36212c4438878a1a3099432a90d115ae0fa4869c73311621d5c3e782d9059d43463168629075a0fb44fb50cf87da0eb2866c2fd073d432e22185b6a16f0ab453d472b8e1e1caa80cc175072d1746480822f046219cc3388ae5162217442b68af88ba319c4588867315ca19ac58585d1044642dc80c89f6a193195416e82d2a03318b4314901907d22b5c18390c4a033195438782dd0e6222a4458875d0eae21fc3e782d3059e182c34184bb203142de387865504460f5c4fb90b707ae0fb486450c78e6622c43ab87cf218d432656b826d218f0b7416750c583160ed2861c845218322ac44d50bf8e1e1ccc85d82d2a17b221c3e750bb8f9e221c45850b981a2033c015807f028d42de3e7875711621cc285ac5dd086216842db8afea167042409550b180aa08ba857c06d0fc642b643e8764a157108c23445cb80aa172c1184345808a093c0f7821c86770cec3648344a1530154128822ea14f0d741ca50a58f06061644c87a0830706140078182a147001c004817ea1430c041d6509f828a1c2c0a3509d85fe0dca84dc6d10dba150a84cc04302da022a845c5cf091a422a84bc5970ba218da84ac1ef0435424e02a827504614246128824f0559423e38b82770c6d422e02a908aa11b0154129808aa11708cc01a846aa113015c246808a9ecb3d9433e8f5ea10f0a8c17950858b2e1c5438086dea10706540cc8342a10306a40d78342a0ff1a5c1ca80870c011ebe44c87aea0fb093c83e4011802200041038647041541f602a81ef046541ee02a82510469202e44b880aa0f3125c0455077a0ee1c8444d875d0fca22241cf86170d7d41de303860b0d7e0e7c44688950fd141d645587e4a0e71d4c456505d8b1a1bac323905c882b0df420a50718286151a837c1d9017e07522d9c5950b6541b638586dea0d71c3c33284a10e561ad42af47f78eb61fda834c71f0c160e7a833c6e70c960f2c38d50658e1e1cbc39886a90c0a1c6a82dc3a10d5e416a831c8ad20c3227c3f3505f85f20e7a82ec2050b51416e1d1860b0e3541662498600a0af1c3c42288470eba1d4c44d88ad0e321814395505584ee0ec2829c30707f5414630d88ad0723227c43a438f872202141c7504f860e0c34119504d8e22141c2af504b85b2199c1f184130e5a41263f99047915622a2822c64b07921c7a2fdc7050e8117e62fc80890bf5) (ReplayFast.packedGroup 6 0x22543e1514f85b2453a8b2c2f706fa0d3a8b1c62d0d45458685e87ea8f9322ac3e4515f847635c28a0d14100d945760369141016d456e33784f70d39456613b914aa2af01dc03d82e8a2ab19b439d4f8f808a011c7b38f910b423e3a8a9c66b0bad454683a87f2a29f0994167514d860e0dc28a5c3d105652176443885c8e9301243a4476391261d8c03651499056076c3f887a6a24713bc891806ca24b01b48928206a28f216c44a88a0a28b059c045513590761e3644b878c9117219c425483d913e222c35f47658eca01b23c8c1db226a1e422a9c553024220f43c1c8990f05154e23e8552a28701b40589141a25e1d8289fc10102611db60b48144830b06143b6513d89fe022a89dc351115e1f6e44a87da911b225444686be907f224c41f51398f3e1dde44b8776a26f20fc89ac8930f452f9689a8be5185944d62b5856f17d144ce1ee83e1163d44c6412912f91321db2896c173225703dc045512981f2022a893c0bb05612b561e383bd15a944963d787608ecb1d94090887d0f0d448e3b18893104d4486173808aa23f097417447b191261ec288ec9a91356022a88dc7150e2e0fe288cc0ef011541268248412a22f05d40454be58ada2f9288ad04d0dca182438c50558316213e1e89054906f1fbc3fc884e903f225441b44c78cb6139430d881f098d444e07d808aa2231fe43f7510f8fba219e443886691530b6416847e591521f94396c70f0e5a1adc1cf510da0ea226a885c6210c3a0fcc2fd50cd8e260f6486645d18b1e1742884c5df0d01441e12e8396a20b0f2416c8416a1fb124c04550f783b605fc3cf8797912e1e5a856c7a510eb42b403647e183b60e1c3d188930fc121161c79008903f21d444f881e8ebb173c2ff422f961e2be4388822f21fa21145778adf0eba1b9432490f6a2071964395487990f2186a880c66d0e71227638187388ea71d4c44e50ff89ca1a0a299c3070a653eee388849f0c923eea87ecaef15be43ee24f904ca1f3062c2a450f791361c6287ac8ab10891cc63878730a1cb199439850e18cda1cfa86dc70d0c960f2416c871f082e433e44e889f0fe943162058f6290cb1c5c18390ce8a931c5c18383ed075d0bbe38b83f10e8108be57c854904ee29ec16c82ef16220f8c318862d0ada15ac57289f715ea21948628b0b05d608bc7c290e115920c1c7e250c585de2c442b68ae50a9209dc53d82d907c6199c38786350c5a098c27b84dd161e02fc1e482d121b643043e4486585de2c442b58af513ee15b4572854904ee29ec16c83e30cce1c3c318862d04c60fb456486f921c221927b7c25f05d10bbe2a4827704f618b438b8f6f14f624043a085fb0e7e1c045648b05046e08943a182d907be3e14175c2ef01020baa2a4d0e50a922c4438b89f707e21d0436890c4a1cb439457a8549162219d4572856915f1439687289f6a1cf02fc26e50e58a922c44381871707e21d0439e86550cda19c45858b0521ca0c1c5648225161e0f7c31e870d0a922c441f8871703160ec41db82dd0e3e226c2bf875d03aa1f2405f82d2a1cb1524588871707e243127e2c70b02860de22e3c6e50c9243c22a4c9f70e2e171c7e290c48a8b15243678544a16b199c80dc70f0df20fac3964fc593ee062c38b85c707620edc1838ac907c243922e3d0b521ce1b4436e830d060e0c3c5648fc513ee199c37c83d70e1e240447e8af90ada2b94879901b08961194582858f044a171c864872ca0371be41eb870f0a96073c27086730cde406a879c4a5094600da878c70f0e3243be3e890ed8e1e1bd432f872ca0372c2c58282dd044a406a875c58f0b8d43a616e8682a1c3088c11290e11609439e38b83b313ee0f5c1f68ac9076e439633386f90e1e1cb4454875d1136436c58750e38b2e19cc870c4650e0e176a86dd0db0e3d437e3728aee8e471924372872290e71d74439861aa1bb186c1678875113e1f2a86cc61b113622ac439484d8b2e166c11847598eb22132869c649108f15b438784c10e32226c3ae8845115241aa260c56d0942199438786a90d5a1cac839855e84d7227c423422f91fa09ac0f7824f04320f4413584c1068a07bc47e824f04321f9c13b85950e2e2404118822f21a61c2418385ad076617540548429031a00da86bc72b20e741cc42350d38e2e08c41178709060e0ecc36f8115815210b408a803684d709ac32c870f15be18fc24e8af90ada434c3ae889b161e3eec39586a90e31434e45488faa1970b8434050c9a17e22ba85ac18b13ed3df62cc859b006d23ee38783e30e61206e37b856f0e551f3e45185bd910e206a22ec4e309b909ae22e8ae50b7a2c142cb86590e1e1c5c260822305ba0f8c13586a90de61bdc37c8af51592119418385d50bba42d453d8277075a0edc587863d0e361d5e3408755913a227c440426b87c60b7422e86590cf21c94387822311fe23ec39688a911621d743ab887f0f9e19dc16782d30c1609bc13586810d06036c3aa8247040e1eb43a4c7490eee03023aac7451ef9117657285bd160a196438784c1044623f447f88fb07ae27dc1f68ac905ba1be439688a9115e22c43ae87550eae1fcc43f87db0f9e19dc16782d314f6182c13786810d06177424180db01821ddc3a4875f06a601b42f38aff08ba1f9a1a9c38306a6054420c50b7a08e21fa85ac6410cee1a043e488ab10fd)) (q (ReplayFast.packedGroup 6 0x415c2af86090c221c643e8872aa3c71bb444651dd8dca224c82b855f115a47728f0c7f9104d477e823855f23bb184439551db8fa21c6a8ecc1f30431475e41988a4a3ab108c23351d3a21a0e828e8c4390a2e12bc8e7c5bd106147360d280fca397095485851c984d6157a8e3c43b0fe201b2838c43920e1471605180c8a38709dc1d951c184c2180240fc3cf076514c6298881f1091158e8db8562a37f028c068518ba3163f8a834c64520d141c683890faa37b085c19e51bb915a09ac87d51b9900210ea8dbd0c30e3546d6325871a912709ac3a98892a36700bc06451b18146032a8d7c5a5234b145c419885ea2eb192438c515d8c9243048618718a27f03bc06751158cea2272860c5092173127c2af508784be17f283fc4a10abd41c628b882f109141ae0878144a0d310e42d2505f84be180282dc6750e71412e132886e89b718ac26d5045884611aa455c7470ea10b5633482d4913f00e48ae44c7893a131a44cc70d20ed225e3869068912b01448d248938e1a4452448c70d20b5223e387904a9113097483f48878ada41aa442c70b20e121f638a917490f71c4c82f4879809644fa43bc70f218121c638690448cef197433b485980a642e242ac0f3210d0e8e38983a28b4b16342d2411f8076047a104c03d0411082e01e820a840f00f4103443d807e10f221dc03f087510fe01f843e816b00e405a40b1807202c2059c039016502de01c80b68267012c0994131809604c209ac04b026904be025812e824700ec09140c180920302113c04d044d049601d8124888300fc220412180760482228c04f08a1114e0278452889f013c2274457809e115a22ac04f08a91cbe387872e9053227c42c47ab91561eaa3b4c8ab0ed11d9e45587668e9f21f43a7480590fa20123d9c87d0f651dc643e87708efb21f43be481190fa20a2407c87d10211d36449874c9007224c401478591261e123fcc893101d1f7e3fc87de8faf1fe43eb47c78ff21f1a210c855084120ce42a8832903b215440e486f910e21e20f6c88703d9216e44388848fab22543ea482f912a20ba404c89510b51fc63f8880890a71fc443848438fe2210a415c7f1105520563f8881490a3214c43747bd90a61ef23dac8530f691d2e44c874a90032264400479991321e623a3c8970e8d1ff644b88508f73225c3dc46bf91221afa3fdc88f0d7d1eae44486be8c3721ec30d47a990ee186a210c7fd08411da63fd842083db1eac0f647678f5207b2036c76900d91d863b3806c8ebf1d8403647518ebe01b200cc75100311d3e3a780188e9b1d3400c474b8e9600628d6c4390c8a1ba425980ad056607ec2d450e58e1e43921cfc713073d0e8638983a0874b1c4c1d247198e1a1c6238fc70d0e3d1cce38787328ac71c442b145678e22159a2afc7110abd158638885608acb1c442b245a78b1a169a2d4c58d0b51132e02b84ca8edb014c3b651558e2a45528a9c59722a5213e38b884ea0ab1c5c82a50e18e2a4382880c7152201227638a889ca13f014c84f45cb84a2172a8d5c24f216142ce02190b2a157015c855481b8cca206a850c717214142561279094a1170954845423180aa08c2119c055046508de02a823688d7015c235446f80ae11ba234c05708d1119e02b846688db015c236473d8e2a1cf239dc7150e751cfe38a873e8e731c5439c47418e2a1d022fdc7150bf508d602a82348437011410d43b58e2e0ed20fcc59b03f110be2cc842e819b014406640d180a203422edc5970bb5051e02981468293014c0a4414b80a6052a067c051019d032602880c88197014406540bd808202f2095c0430255051602981448b6b16542da45b98b2a16e22ecc5970bb1175e2cb85d68bab165c2ea4219808a0862110c04504410876022821c843f011410f4443808e110a223c047088d111602384448893011c22443ad8e2e0eb21d7c717075d0ec638b83b087671c5c1d950678e1a419a2dbc5950b6d16ee2ca85baa3271c348c9518f8e1a463a8c3c045230d213602a884c85130a341448e308e8f1d1c00c51a9896a13ba8d3c22514d1469606480a52347029c31b51a185ba0b6455b519f85ba31b28cec46b0b3210ac36f519b8dbe045c05551998c6209f413d86df232f143c2888036815718c4055455382b600fc2a940ab8c5e02ac7be51959ea23fbc2078fb88997132c2148468a3271c443898b8ca323191c10282929f8b0c1c1f68fc4a31f1c443878c52a31b015c2a2518ba012103c7b14f9b9d2a0afc7cd419784ee0f440cb82b0a313129406380aaa30f01cc013821ca2db014c02a83788fdf1fbc3fc916c8b8b163c33186fd0b89461613683e92309171611285c4a30b199c3f2c70d0fc9431e86382cea3071b8c32187218e1a226c39051818dc6190c38dc70d0e351f1644387c4a2ff1284826517d8cde13dc26f517b8f2e05fa7c7c3df05ee0df42c686630dfa08947c7834f0bba1f7c2e287f910d145e613690cc8e3b1c3438e505f84da417a14cc2990c6d45de33784f70d4545d61f79154a18314242b585608fcb1c6c86087e49043221c41051738ad61caa8b8c8a70fee104a877c70d21de1c6a2a9c5150aa545be29a86de8f8708143e1516d916a43b28b5d10f22c94566020804522b145a6021804506020f3c1a1516784d20eec86647c38dd6163432382d904ca0f142d3829310b6) (ReplayFast.packedGroup 6 0x44c7338165009a39d40278ea500a6331c662904503ee174c9898149028a117c0e28e9526d2482c74784031d0a22dc89541f7809a39d40278ea5198e33140fb8033006204441198541011211aa0fbc165009a39d40278ea5198e33140a481450a8207140fb8e9504664da612882531d0a100c7475045809a39d41b4836d1d2a1cf482252898cde0bc2822c3e31395044e0268e75009e3a946638cc503b24a242a0904502260da41af8e95080a3a3a089c04f1d4a33149448cc7009a39d42e986df08564c4c2a081d9022605247478087081e119c2c48e8509ee497a2a0c53f0a821b7a944c04d1cea4da41b381f726d64a24747536b881e42a4742536984a2094c742840f1d1d4d9e3d08783023d044e0b392ff02920c1408986dea08b013473a804f1d4a331c8228e9d26ce41f48458e6b0b723ac44d3c5a1134d4d9e029836d06ce46742448588a6cb094c11950b382c642ca9b1c1ef04314d86183870906e5472e2ed91cb0ba94d7e2dd825b0b654d7607591c4a6b705e42848566a6b30fbc2fd533788724cda9abc26102e20e5a8eec5070ada4772913c6f91f791a9e91390c08d4b1a9c30e86a4a6ab05940a35353a18615929a8c719218641fa9a7d1e50eaa432a9a6c2f70dfe1eaa9a5cfc308023eda7a9c46524924d1c2a585db0eda095401890b09e973cfc7a984031e954d260b3814aa68f11943838542a2e71bdc8b9524b8e2e492a9a2c25705d14d0e0a18544875b0c1c1d650cb8c82432a9a0c5ef0cd61a720f1c1e30aae162299fc66d11394cf643787faa67747a422184230a854ce642e884aa66f16942579335903a217a999c49308914cc632c932f87ba4ada8a8d15108254cb617f86dea6570b84209532984d20e7a993c7090dbd4c96368833c905320a44405323a08e3ef2990c305024e0cfa98fc6e7263b0f0438d531b8316470a911c65324454c660a383f302914c5e18c8206a62b0524989c11302221b7a988c44f0eff20543bf530f805a4c36075930b83860322984c1690a76051a983c10102454c16072914909d94c0e186827b07654c0632985b4a5ff059c129835f07254bf63c6812ea5f700e407087508b5716ac22252f9866604aa97bc4990bfe16ec30092f58c9e17fa979c5770aea1a8a978c6ef0b75137e40a879489b7136c26f52ef8ce21d02976c3e325d70f6c1ef8b20a5d310ec973c7f10ee94b960449278a4bf021492f52e385020baa96fd2df02414b86246846ca5bf1fc43c552dd812a1d22956c63d25594b6e23c8762a5b302241784415882a433c1bbc63d0dce0f1c38d436f86ee1b441b752d782b604042928132a50f03a494352d582020482969c1f304391e262d6821c8ee701a4032806b040e1ed43c4877325a3047c00780b08f631ec43b780b0a59f16bc22252cd82060482965c0a501994b263c7878302414b1e08081210f021e3443c52c584164b0e11387b90f594b063da8788a57f0d2c0f48226a577023c95d4779a25e1de295ec11f24d204c295dc0c10ef244bc05940cb813603a4065472da08e41d439652b98db61b341ba52b78e264ad443787eb11621cb295ac6b30d764ace7de92b1a0c60e7a957c25704394ab63ab8718a557096410d50fd808e43f2953c71714ee1c5c95392a995b20eec53e52a78e2e4a961e283b915194a1e04d80bca50b4a1494352a38c0a3ef2950c2fd11314a7e35b839ea53b041c097529b81b2035c79f433182da0cc41cb5299812a030294bc0e501b6398294ac48108f63f2a949c66704da1f92948c16d06854a3e1a38394a23703b488d8894a51b0d6c0a5528b86b64a260b38394a50f0ef4545528587920eec5ce528380fe0322940cb110dda309293fd1970a8d49f608b8036a4f709b41685279810e0e52822c487208949de0f48206a4eb0a7c10d527381da0ba253bc3c9077a0f1c53b527182ca052a937c0eb019d49b6339822d0bb549ae08f92698f061e3a933c7d50641499617b921ea4c71b948da523d8c8a48f2930c7710f0d497e03f82f0a4bb10ac289525b893e12ca92cc22305a5495e07084f1226202d292ac6490e3d494e087814686a30df417b8350a4a309dc1e883aca49f22cc45287310e5e181435487188e771c141f7873aa49b18b41da524b860e1b7a924c6730e0e11942ea52478932180a922c2050dd6169a921c3c110f549063338730a47f1b9438e4a918c922a422b0c5070ac148f621c85a8a477085c1a1523987f6487291bc3cf214148761e7921c882b0f1c20a5235a1e618da8dec6ef237948ce8cc83b2a41f1cf439f86d1241d47ae33991eaa4631bbc2d9522f8c2a157a916c5dd0b8948ae04d8036a4531bf463152278c9246da912c1630289488e10b85b4a44308941674a918c962a42887d10f069d487e2c786fd1119487618083aea09719a4825521b8bba175a90cc6e51839485e3b1877aa42b18d41584bfd8a12141c5fe521382d2052a908c2530469483e31683ac9f2b08947ca520d85b2104a905c171072948261e682b0a40f0c0419f51c387a2470a902c1190379480e0b28144a4031e0c3af51ff842e194c2dd51fd877609a41d151fb84ee0eb28fcc3010dbd47de3ac88b30e5d47d645687530e3147ce32186e30e3147c605280d0a3df09dc85051ed8a0e47728f5c46509b147a62138442a3cf1c043388738a3cb192c1e4871aa0af))) (q (q (ReplayFast.packedGroup 6 0x52568ed9226998f056c663549387b645449f75491a222229c38e41dd83be0774045548fa0ea0e7aa46d41b0ba920de41b83a4a91741cc39952b38c0a182c95954898e12176a88bc25d222d521e12b8218a90b14f40a447d9907a1f641a754838902039c3a8542d892a1562973d1c305d11106249942c816f0384255844125ce02daa40c1c9238951fe28f84b9089d51f638385d8a4630864918821aa8f709042d0947983d208228d1c0ed019a4b2c8d154778b9e11a2a3ac62309b951ce2d7821ca8e31944350546f807e200c3b1800d087551b607691c4a8d703bc066507981ea02f22e4c25f20f1133e2e484cf08d151a61818036a8cf108c9ea54658c92127c257512982ca44a28fcc71723f1518e8e1908f28c3063c0c68f7ca8bf03b444a545d893a12baa2dc7550d05516616e8680a8af16642cb86d90d9a150c52cc48908d1290652c8a410ad22982358c65d05a1186e35986b10c3551561f6921ca8a7163c32b8872a8a322d4398420f841e07e2a27c63d263d513633585d49edb08147b652c982024b22a02c47b083e12e4a0252d5829e4b52a25c4432836109426c54498c9e16d2a23c08f01aa02caa22c41f2825510e25c9412a88300fc23d8874a87f122c0455435807203940a89434830b0614059543d89121344233543b90ea21064208550a87320540365437a42e4a62a1ac04b286721d415ac7a503b50aae1558625056950c63d081daa85f137c229537f8e1217fa96bc515083e4b5c9bf843ea64f00c4858823106164c9aa16c5af0bfd50ae2e78232a6cf4d9c0ed542982ea4ff2a13c49308895096246846a8673086419c821ca84712442ac542182ea507e24c8558a83b00cc20e81470a3a113aa0dc423090e110aa0cc0e1095602caa0bc25506e1505604880b2a82711d4227541182a21e4409853bb84c2022a964c14f25924eeaa07c0d5095612fc95d540d837e494aa05c08f01aa0302a04c1750729501e2458466a80b14b4227435d8212073c0a3435586ba0d5436f540384b64222a00c7050e794ffe33a873ea7fb09841cb52db809e4b6a19ac01b0046022a193c335064e1b7a968d12f25a14fee2128444a7f30c9c10e433784c217fa194c12b06520cdc36f40a182ae4b3204fc09f014218da9fbc4bf01814b3e24992cea6c7093c9b1476580761d929fac41f0b8611429f9c1cd238902d604784ab01694db6328936c89a713342698636a7e319d43a053ef87720f6c43d53ed87e642c29f5c3dd04d21cb2824c6f907c20df48248fbc89af193c8ad44d589aa135c31b53e98a4a04c29f3c1030632047a89bc1db226e153a9f2c5ad06894f8e0a881070f2204ba663ccc702414f86087876c88df11b42378083005e03329efc23b03d2082a9eec26104b216d2963c14f258d4f6e03f80830ab100164078875000a113a9ecc1db214a048283cc0fb20f14f5e01f847d10e94f562478442a7a7101c2008d78a7a3424411853cfa79e35e42078d9ea79f102c2068d74a79b028c7be53c58c624f129e5c05300aa4ae24fec9fd14460f6450849fd87ba0f844fe53c99996350c6cf831b19a14f1e06b8cbca78b0acc95782b0a78733240ad8d32a78312ac07080b6a77f0c5c0ac811ea77b053c9ddc101025d4ee62cb939508722f1c9d7c5df17852bfe2ca8afea7574eac6f6847b1c01457e9d7915f1aad4ede18d9276a76b1a5c2fc4ce182be055c67053b3808a010415953b181ba4e3604880b0a55f16542cd92ae960b4e345824ccba762335418a8ccaa7630c5c18c8d4692f7107c4bd5291871e4a441ca53af848e090469f53ad807e00f46a553ab890611fc6f3512583d244929d4c15b22814e9e06e80e519354b463c192d0a74b03b417853978d9a1b642a186270c5e13646648d311a5e34cc9b793971a694e8e1999044a743026c066539f8f2604c29cec1030aa54e6e040807f072d4e660438089072d4e5e25c851f17a5335e66b85151bb14e562ca8597272730749c8cc110bbe305a9c7c131226a153a4bdc51f12f54e362ef8b0aa717037404880b1030b06140ed53898b2a165c13085ff010e0e5a822c5950b3641129c3cdab1b4612ac647538589a211a29c1c5a11a594e060a88130a6ff20143c9537d809e012c67b537b82ce4de636686d90a8d4dde24c85fea6eb031426e53738b2a166c12d821ca35f191421c91aea6e337bc28a8e08a6df34b428a8d32a6db0b9c351536b8b2a1664222536990a21d8297fc37b082545ae37e83df0b8a08948b54e678086399a911cd5719ca0c646d84c158b2a165c60a8c210bbe306a3f7c3e90fde21ea895cdb1081e364a822c25904393ac637585a1063d3aae6928d1d0632332274ecd3b1b6a103c6cb4e959bea38142928cfc9cd709441184e67821602747be4e5f8cea17ea72cc6ef24451d76246875c8227012c0898e5e92f7120425c844f116f478427643398ca616ca089c04f1d4a044c45b86ef0ba63aac4bd848d090e3ac419c8e9c92f71bbc0268e75009e3a946628e9d0eba3ac419cc9a712f639ac28a83391cb122de0278ea5116e174c75548b7a16639640278ea512f6145474e8487216639640278ea5084622da663c78b1086153a3aec2550eb933162118444916f044c0268e7525fe3a3c4bd88ff0a2a0c6474e8e6b0b621112089c04f1d4a044c2e9c1690a7607de24585588227) (ReplayFast.packedGroup 6 0x548621c86e90b1a127c31f885d0b7a21bc834867b095d5306a29887ea7bb0f6c13683a282ef04dc0bb53358b1e21ca916d33524b5486e1c58129027605da8fec7fd0ae5442e1e986ef23fe396410b923b237a4f7424982ab0176426287bc14303a5432e18580368bb31c242ec50598aca18641d1501f8862046428d483781ca50423f9c7c50529130e41b94ea884b43dc3a18a71084a1fcc1ea8b9d18da2c3c55d83b905c2130c1f982eb07b63ec23f9cb9d18da2aec1dd826905c2407c38283f31cbe0bfc2fd8bf505d619541ed87f31f8647f40bc81e103a6050c62785691875407e55d8b9d16b20f648b387eb217a19dc1128c670ce21c043e6c65d217a216c33b921b21951096538874321ee10945ce871318da2c3c37682f909860fcc2fd92ef233e195463383db04da524c9f7858f06f61fac3f490bd059e088c1b78143187614143e4c6fb1119130e58794f5292510963a18b9d0e2631b4212870507e6397c88585fb25de2fd48cf865518ce41641ed826d0b1e31742fc863b0bbe442480f888110fe0e443e484c305a110965ac83d918da1c548cf826d0f9a319c3388701245a47fc21282752836472a90dc223243548b662e863b0b1a197413683d90e2648b42ee85d704460b3c3e58391179a127c627522d8c761ba432e8681110620242d2843917991f3632e822529820b3c62e87cd1cb242fc916551f8ba6136a82cc2ff0dde085c82c47f38fd641d485e87f3059e104c111837b06e145461ed826d05ba45441cf41f9860607e2a8ec26310dd546e0ad943aa1ab127c86a41f984ea07e2212c5950ca647fc2129514aa33011402082aaaa2f137424d886eaa2712a434145b5a5e2544c2da5515a3fe3964a89c4930885544651083bb13c948ee377923aaa1f188c350550daa0e441aa85c70722a55426334917f097e0b42a83c08500fe0ba2a82c4bf1f8543de87b874318e5540e07980bca1ab4354a755501833a0acaa7fc64d10dd53461e783010e860feca7c818b03c20ecc312862d04fa447ca7c857b0d4202f413081bd02520e5287bd4d121ee1d12a7ec2dd14d953de1839250a1ef53dc87b905514e153ee1e691eea1ef468487b50ff8cb643fa87bd0f7031629c2a7cc08100fe0e5287bd0f729ef0fc453854f5961e0df45ac50f7a1ee0ec41d7862d29e71b443a050f785d629c478c921d073207840e98f3921663b1408181570af606ec7df8e3901ca024487b54f1844a3e12a77c58f0dfa08943ec54eb8a0e53aaa76c85d0b7a46b2a75c49f0ac953a67678feb0a2a3f9a430c1db22724fda414c8290d01109621286368f8f21843e39190a9cf09741ca54e58a92279aa71c65d0d0108461088036a9c30fec1d74ab985b20b7455c54df96220df45ad54dd82de04aa7b6c3c51ed9534e1298230a00b062ca6994c89ff7177c635414782d2051a77ed0051dfa14b47fd54db8a0e15929afc05300a2075a289d41b0b6612349af442d885a144aa6cc3df16b5535e6288bf70ad230f29afd35f0c0216caa6ac55902d205d41b743ad875a534e31685faa9a3534453854178c820a528e0c7110a0e20f282cc5b50b76124c82c91c1282d53463a294cd299f0f7c5ac54cda6b218b4a65c18b29930c1c1f683b4a98f0f8491351c9a2e614242b591c91159531632886a28fbb0d3c16790bd0fb94c963609324a987177434054c18cc60b7486354bf818a136aa5ec109028d52ee37c904720ea3ef430990cca9731be459b45a78c861b8c2d354598cba516219dc04500f6010c03c8395067552de948833c83f308340fc54b58e12050c23291eb0a9649b428890f2a9670fec1fb94b1831652be18091c2a95b194413b82aca9571b8c61150c7844a431c2e25191878a0b6413291908e771cec31694969fcb0df41ef8fe4a9530ef41369181221a4332a53c3bd0e36226c83a83dd0df2433430991daa91f226c309948e88cf1234233510985ba4422a52c6630bbe51622b1c49f0ac5528e3e388a6a3b7476c7de513d89fa44f2a50d31f221a490a2e2c5df0b894ca617c83bf26514b9e18392e6a4671c5c91950518e1e4142a34c63d28d1525631e9494865305b41944005809e00129ecc15727b1466638b9198a33b015c8ce44c78c7e131a05bc47b016d516631e9458a7d70eec9f55411820e5042993c84d264d4b5e23b92d6a93f05440ed52f784c24bda95ac60d256941c63749070a44f1964913547f88ee51fa894c05322514f9e0ac93e6a7ef036c9fb53f588fe4fd29f4c15527d102d606d80b4a76f08ec9db549d82a24e2aa4dc15702414aee06a92baa62f091498b47698b221da20f6c59303d91d9e2c9876688431644210548582d25212220c25b088151de2469476a8e7096ca3945ab892e16aa267c48d099d1e2612d8788a7f309649fc435d82c60d72a15c255285552662488442a4ef08ec93b53c58c3e4f1297cc16d25f14d063279340a4db1c24936527584ae49d294dc0db25354a5e0739296a51b059c9464a918c7a2a4243cc14f10f1215612e885490fb1c1443e52cb81da4b2a089c049022533162438cc4a74303a49d04e5f87e6397a977c70125dd47fe37791fea3ab121c8ea44cb8912132a8d5c1ef235542ae24390aaa12b011484a50518b1e4144876549387720b74a495171878e0b748b88376a92f0fbc1d65469a3ea489a182c30528d1)) (q (ReplayFast.packedGroup 6 0x1d0c37286490e32226c87a8b8f07ae29841eb94eb02f248745cf4b8f84de1d0c628842504de1d0c48b94cd173e1b943248719113643d4a758179114e1fdc17f83cf295e207c5c78263241a0dec8d354cd884a1b943248719113643d41378743076e0f245c78b9ea217396434b910a971f53ac0bc94af29c9245e48b826f0e865362530cb8f14c24cae0c5921c922f09bc3a18917084a42bc5e7826f0e862e7c137874329be0e3c137874318a2109432486e50e3a229c3fb841305ae228c2de826f0e864cac99ac2d915794cae328827707a20ac405681b70aee496c21894e8a15f0f1c588491784de1d0c5cf826f0e862f3c212826f0e86245c1e78301215e062ca57921d103e534413191a78c921b9438e88a70fee226c87a88a1105e228c3e2831118a22af428394eb05b24414149829503f602bc19e92590dde146c21c8c5ea15f1094372826f0e86245c38e889b21ea0f3c18091a729c1245e212826f0e8642bc21283c904de1d0c37286490e32226c87a8917295e2af248bc17929d6245a83bc3bd0e1a0f6417e86ff20ed4b7683a921e9f2b0bf43728f94a37b0f4c8de52378dca1c3428287c8a43f185c35d839e9f2b14147ca51ef8e8e1daa3f0c2950fc20a4a8d3c17929d6298240fc301103d377e1e383c914fd335e66b8dde89db036c27692dd104545c6026804905a542be1e383c915c62a5c856d4b329f52ab621c952284df09bc3a24917876e0f1c1e48afd155a52cc8f7426f884a09bc48b83bd0dca1c7444d8c4920ea43d41de8a6b03c209b49ee90cd02f22d4c1f98e5f21ee2fc461b906f8ad245fa802d10d23c93f9624e886e951319a44374917884a09bc1ed89170dca0ef431e871b114e1fdc44d9075114642f47f2891714be1b941de863d0e36229c3fb889b20ea228c85e8a891fcb0fcc2fd865505ba4f7493d841702f241ba544c6e5077a18f438d88a1105e141c855889b114e1fdc83a90f51146216c85e88d105ba19749ee927b28b22a2420b84130d06035c1268fb1a5320574a9449178dca0ef431e871b114642f442d889b20ea229c3fb89169f2b1bfc44c49178c7a0ef413682dd2942197493d9459059e433420b84130d06012406b8241122e05741c38483215d2aa602a80570bb52a2632d826d05ba5424341426f884a09bc5cd8a8907de40145354a898dca2aa455a91e511420f245448c490dca1c3428392ef16a6318c90f82f7161648dc1e7827b046e0f7c7ca4aa9951241545354a8987e229aa543c08904611f3616c89e08caf0b6455444b1893e12c2137c26f08490ec60b781f684df0ec431e86e51716141c38c88a3113642f442d90f504de4bbc5cc8657163a1f3454583df2159195e5cc86570c7a1c149f88b6f094241fc2b2856902f217ec50f8b830c3a43dc0a19459221216142a285dd17262a242a347cd8c7a1c6445188a10e1a2e6490f82f715ae216c43394590b8a177472c8b9284df0ec41378b1d07e6287a137c7370e6a0f5c372863d0e32228c1378a8b217a19dc3e68383844a2e62137c7370e6a2e2c1eb86e50c7a1c6444d90f51146216c43390bd126224d416e865d28b21a0c2ee84831f620df41c0838315ae39645c985c517322a1c2eb80db04461d8c167877b0c3209bc06084bf20993ec6372863d0e32228c42d94590bba0b7432e8683114e1fdc44d90f5114220bc43390bd0a0e10648b880e515ae39645c985c51732175c11182cf0c3215945b2925911ff10e428d43b187623f948d388ff299a18f4995889b21ea141ca9892ef0cba18f4386933491ff0bac1ef863d2656228c85e92ef11fe2aac8568c4491ff0f7c16e863d2656228c42d865d0d065164241838307020df4450882f0dca141c855857f1e72102c07288ff1f6142b6112867691ff0f3c0ed88ff21594cae3728718a34f1cd439b83ef07e228341eb863d0dca1c6445190bd13c619dc3e691a69fcb0ec47f294f706fa53ec82a89f69fcb0ec41f783f1141a0df41f8863d0dca1c6444d90f514be27dca9b94ae87631b941d88fe515564cac1ef94cd968a533452f4fe59fca415452f4fe587e2297a1d8c3b11fca53c2a98c7052a564fc40bc85650942533451f54f18dca18f438c889b21ea1c34a9892ef29e22d4432b9334a9e3141ca9d533595022cac5a88265093e4cd27f2c6e51fca1b94977834705ba0f7c175932b1f4e2ac490894f0aa631b947f2c3d707e24cac4f143b187623f92a7bd4f720aa28327f2c6e50c7a1c6444d90f52a723f9428395312a771c14a9593f102f253ac2b284a1174554c659594eb02f2213a7f2c3d707de45c456443b1868e1b9431e87192a720e3c13b88a70fee226c87a83b1078e54c41e88fe487632b7ca75817905ba0f7c20983b713ee0fc41d85539913643d4a7d94af07e254de0bc94eb146154d60f78230aa670fbca7d553187ae45c2995d1e5219e4caa935c0c1227344e40ed4185812203740c2412fa4d604ba9b3c103023d4966081815726cd429685281daa15700ec01f851a95131b1c85585b2950f19c438092ef0bae0f5c92c4a83950e2a249248a82aa5f15cc3fe8822aa5b0bd41da552b860e0fbc9269358a6570f2499543ad87de0eb2212c42518e554a62419216aa4f196c34047e1848a057406e87e08f93163c3e4552589ca5172414c6e90c7e20a483455238a36496c08c80ad0379) (ReplayFast.packedGroup 6 0x1bbc3608c112bb2577caf0c72504de574453255df8dde3044ae78c5f2bba226ca558bc0abbb411c85a55db8df2529aaecc6ef2b9e2e4c1de95932397573c370871ca1b7436c8f245db877a4a4a2eac5db0baa472c1158602abaf05e4aea4f538ce63d4aaead4eb2ba7430ca55472b8cca15b439555bd894256f2ae8c3f10e79573e3778c5cab9b228c42d9458ab971c9413755c98bbe31729b4c285096517b69b485ecab8f43ec99c923cab8b19d426c55c3891611aaae0c2dd21fd449e3289126ab7f03dc17947558eaa53329ddc497277556f633291c8ab770fcca0055b98dee553a8aec56b22b920f617b86ed107956de16e8416ab6b1cc444988acab67411caa755b188b6136a892c23b2249517e06e9432a51303b4a2f9289019d56be7f08ecd0a2a3f3a7b0cf571ec2145475f55ad880e3fd2091c15b0206048aad5c53909b556a68348439245956462a685152b21569e3a7879d02fd5696ad28566aa87550c92855a582f2207aad1c1ad0b11551e3ac9546a0ff14242b4907ea763169c8a391f2a28345049d855a18ad21a9a802d00522cd567e24f886ea0ef142483b55658b2a5592a78c64f29e155fe37b957ea47b1ba491e54ab8dca45d2837c63120dd41a63749068a7f31ba4a5552458c8e49120f9c1f327f15676844808b00a2136aacdc1570ec95666a4880ed03ad55b617e956d22f1565e13690dca9cb1c04a7251cfa39e12caacac5ef0b6d564e8869178a67f1d0c99f5591895e563e2718588ab1b053c95ec1012579562e830958984da0e7a87fc63f21fd54c62a284892a61474e1de91d30e39560e3839582ab0f196433f4a958c7e2a52a78c66b29e148d63379234a71f05549c74fe58c923f92ac2c58d0c8a210aac0c65122ed210e389866704da21ba3dbc8430f6d46ee8dd8732a0e756042b69072a4034a1ca8184a509b9048e9008122ab0711942a555818cca15b4399557f8cca15bc39954a785fa0f9ca534c339cb230ca150c297054218daabec5f10e0e19ac22f85d4a9a3112ca688682827f061c09f81d2aaf7058c0a4557984ee0ba2108c6ef042155de95991da8c0f141c303557584da4a8a95ac6510d3d4a8e1cf910d0e35181e95186070c1a4ad438c54958cb25252ab9c63d0e3155c612e90988c2b09ac28385650c2a4702ab7c461085d499e93388a0aadb08943f487db069d51a632c9468aad709b4ab050cb84d20f0c865910d073d53fe24e94feaad3095411a52a38e1a20f444688ad11424a8aab3c65922e548be388872b115e48bc45655658b2e17e47095563911a21242af55618cd212744394a8989422a22aafc62d056116ce32785b2aabb1944157555b914220bc28c52a3a5461c62aacc6510561555e85981bca1970f0c931487b878221ea184c3092195555606b81da8f834fac3e042118b6a0842910c26505b24882aa9c04500860d0a86dd0cf21b552f60b194bca15b1c94856555188ca1c1c33991caaa9f0f8caa0554d8cbe4142aa5d1bb0e5d552633390d6aa8f22948ba548d8cd65232a8ec707246543762c78663044a43728d6c5bd10ba1634322951d2359435e86b90faaa8b17bc924548d8bde52342d95543922e470aa7bc56d22fd48be446826b245d529e95994a6a3ef1c4c83094f6a3db15ac8f648778ad647dc43b55418cce3ef2a9fc70922a554f632c863d23b54ad6991889a878b0f144475073a0e641fa864d0c921d5185e30b92b4a923075c0e980a3019921eea48887aaa77404c80685151da554e632583c923b551560c59454a18b431480455318a8e15142878468a7a30acc0f793d0aa534e840e8552384a20ba2a84c7030e794b6604192d8a2ab1c141f99154a9ef487c41e54f18bde1a82177c70305dd436e1e490da8bf70fcc2fd412f8202053c097549784ee525aa74c2ff02520e2c19f54e58ce21752a71c2dd29c553662488448a9a3138c26d54cd85ba197434145b5808e01142dd4211842216d29ebc3f1265548760ec81bca34f0fc482a51998bba4922838c50720e1407e1e487e08fe701bc01b47e18c96479416c82650fe6228a14ac1410a22045a137c26f0e860a5462844258e120dc214ac4250dca0a541de826f0e861c7444d9075234e46641a384250dca0a541de826f0e861c7444d90f5114220bc45185bd06220bfc5e78a730c9253ac0bc81e1203e2af413488a70fee228c3e283bd07b60b6488287e10825407e283865107a6407c5568c5ea03f085c978901f2475469e9f78b10a33309bc21286e5052a0ef43a1871d113641d48bc8b5aa1ef0fb40f0818b21ed436e1ef920ca0df1b3418383ed2992064c8b681911ef9377e3859198971f015c8cb8541022d29862a68516922f062c1fd429584de1d0c5e7826f0e860a54628445982ce441a14ac26f0e862e7c5308917084a1b943248719113643d4a758179060e228c3e2826f0e86470c6ef829507ae0ed413186250c5a18d413d827d21b627344e48a7316222e3c0f081d503a6464416c8c3d027a04dc62f829320de15ec01b81fb17ee1364062941b08b2022c2fb85b6a1b709bc3a18abc852b0c1c37286490e32226c87a94eb02f2470c6ef8507114e1fdc450882f11461f1455e89cb1622099416c90db0526104c14a831903fe0e14057851b0a32076c9eb87a4971f1c2c87b8143232e16142a34a6184de1d0c5e7842504de)))) (q (q (q (ReplayFast.packedGroup 6 0x29940578285115a1d4c8f942858f5202bc2ea873314ca190c14286e116f642fc5c1884716de13dc40c8a1e91ff0f848768b98903324dc49983e3216a43b458e94b517311b863d480af0baa299414286c511fe1b843378a4b09ee47cc451889b217a43d440c89e317e2098c31a84dd017e0f8c33388a897e3292ca9b881e9787560c23291eb24da05048794a61a09a1d6492746e1815e299432186e1138628fc16a8a4a938715b451f48ff8f5217541f1954f0cce42d487687310dee15b447f9455166123fe14286c728aa24645a88b3d09ee4d1c23292490aae1554a5f85f32b391ea62ea8733171602bc60487a91136411c52f9455109342d45a247a9a9562ee22eac5d518a217543998b9f0f5229ca40cc651295e423c0bc849b29b51ea605785d5184a09bc53286430dc21b24a2a9543157a0f2493188a3114216f441787a88e67175453280af0c861b841de8733184a09bc628871b114622842de882f14e61ea628381e1179e127c21c86ef2b22145a399c0af077a299432186e12309191e398872f0c264a7a2f2c26d1511175614286c10a35159e8db917e815f1b0414280af18e6146e3a19100815f02bc1f583e914e22d64a2a8b9c815f29c4627851b173a199c2ea870f184629942c685670c8e179455d8c230a0e199c2ea870f138626fc142867914ca16343708bcd0872127c43787a910e620c440488170dde145c91e906924b612bc0ad8485040202bc89145e5a95e05e42f246478c8a2f322b3c5070e1e16342b684a10e6621bc3238abb04ee52bc1e6886502f2159c5ac47338ada22c439986f928aa2d623dbc5ff0d49146e53886670baa1c3c6118a650b1a1b8428d8b590df20bf45e68645189e141c24f933c8a37313c6118a65179a10e42ea89c3137e0a1433c86e10d8e141c28d849f0ad6561461d883114c22212377c50711fd18ee36386c10a9517b62b690e48bcb43545e6451b893e141c32284390e1e1634ae390fb20e2212c424885d0b7a21bc4179069096612bc32f851b048e120c070815b0bd917562ea82651575159e2b386f92915176e21c922d247917561368b9d295e05e41e682850ca2308c62785070c32184c3878a650aca212c8d68bcc8b8b1ecc3f142858b8a30242e286ef168a17942ed8be7050a312432c8a650c76190c37091f321e2226c62290471f7a1bdc2ea8c2a8ddf17942e28c490c760a1437094688bb717145328c490c76176c5dc463b8b8a313a2f2c3e30509176e31d84390bca52aa2e2c2850b8a308c63686590bb630ec37b856b21ae2f322edca650b8a31b41428c230e4a1d142ed87b7179a141c53286ef0dc21b1c3608439235e15349a385430bf2331481647b78bba177c9248c668b8b0a1439287450bb6299418886e10c8620648f988a31136216c82390bf17e217143db94c716561754a528bc28b8b228441788a30b7a141c5e38a6b0872127c28d85c50a2d2fc61428819217e29948f983110dc22fc285fc6f723d92fc661b87b71765206614283e30dc20a142ed8c1d0cee2cdc32c8a650c862ea424f90f12392305c2ea8bfe8cef0f84a3445d58ce61bbc36386c1268e11942aa926d0ba9176e53282850cee20641ee85db17ea23462b690e5115a09aca7b45db94ca0a141ee86e10c86176a40cc3dd18462f6c1de856d21ca1f448c04677850a19dc6118bdb21a62ea233bc2850e1e29942c685070cee31b45fa8b9d0c76196c2b684a1103222c4456886f04d6098cad24819850a0f8c87246778c86211c8f98bf1147e2dbc451889b0cb242f48239173298e2f8c59883ed1f8a53ec1118a9907c619da3e7c6590e610b562839350850b0b5453882d5050a292a3aac75522e917963e79524850b09bc85f86c120b617941428a650c862f9c5dc84e50872517440c880920d2177c8f38c448bcb3124142c2d514d6141c53286430e1a1b8446888cd146210e4aea91f31146228442e85bd2a4220bc91e906928ca496c04b851b0a2e179c2f284eb050a4ea405847b7914220bc45185bd10ba141c321870d0872548491e906924b6146c28b81eb0bce1794142815b040e1edc2a850bf85aa29ca441d069228e1c6a2e2c1e12b210b5616a8c6f18e629944e589c7110617145cf488385ba1974386863b0b1a0ef41ed826d2302228c44d88a7217a216c43790750fee20e493d94cd29c64f7420984170482036c25b85e52532057490b45c585aa31cc3a286c911060fb463782dd2a861712441c2d518de0b74639874529f6171655e82eb07920f3c7dc42d594ca0b541378c23183a17149eb8b7a8b8b0ef4a549181166e228c1f9885b25de529460b42d594ca1b0482d95d10e7a479c39c95bb07ae195416a8bf50b8a2fc216ac2d50b8a467c5ce8c6716b209b486345c58b8a2e64a548b508b8b18ec8848883110242fc3a985c523020ef458e42d598da2e6c6318b530e1a190c1de826d2452089416a90cc955b141c5564a65ab9e1bbca998aaf0792192c8e5889b20ea228caef8c5f2bb22d34608870d0d8209946218a652bc22e4a532c3db243e29945448e5f17d954ce37795df2bb22d3460895cf18be54cc5c983d3077a317c1ed8a6507e609bc80551cb8dde577c62f95d9169a573c37091e523962abc1de95331725577e3778a650dde577c5c995d928aa2d32aefc3dd2b9e0ef4370866704da1cb444d871cabb3) (ReplayFast.packedGroup 6 0xba49d99462a5cf57840e280f703324b9c1fc507187ae076431886db0b2a01ec172825f07f251841d9881f0356488c53f8b0316261b8c838543fa96a189c30f857f287d51d612a8230a87f15f435154039aea350c1458c8ea6f709141248d40a2572e84ae795d8a1d726a4a5a90eb255e4dcc89550eb808a4f2c36686270c5e1b6c2ca861f0b364decaf08257043621341b890eb028651d29bdc6db0d8a4dec19f89a90c62165430f859b287e500c90b543f9b62364c2048dcea6f726a4a5a85950b364f341e99217225744ac69b92298c4e187c34f85870d4144862ca859b008a095c890821aa23b165c2cc853b08d543ae2cb859b1cd657849e586cd0db6165436292af279a49d419f8109297a0d7487580aa9997165c2cd8e6a935352944d4911d2bc227249e585dd296a189c36d861f0d8a332c95793cd04ae0cfc0b1913d2b661a72665cccb18e626a436d86c524520cf48578d46a45326a488e89c9296a1b6c362937b139241bc5394ccb93524f2c36d86c503f6332c91489c90c4e18bc36d861f16220814a318abc999707ec63989a9223a57844e493cb296a1b6c3628b9f077a332c9bdd18507aa06e41a05185a7961b3436d82e505462134a1f8370999707ec4e486310db6187c362833d1b3e2c441028ccb157a04248c282b2a23b52d42ee861f0c4e44724d4c5dd296a189c30f89a9223b56cc34f49a998e656cc4d489cd296a177430f86270d3a09749bd911d1ba54dee9e68d590b4237bc247936aa23b52d42ee861f0c4e1a7436d86c5076e0f1c588838b2aa644f24d4d4b50bba187c31395b30d3a09742ca85970b3631644d48df90b8608c46b949a98b2a26ac4d480fb04ba1b3436d86d30b2e1b14244911d222e4dec8ce55e58b2a26ac4d486270c5e1b6c30f83bd28c62e5aaf1d461076557862cb859b1cd64ae2aefc1cf07f14e0e9c18d1ca87f1b3431886db0c3e0abcaee82e506ea0fe4a1f813d039e02aaaeec6310c3e0abc172884c9ff73fec63055d9877e351aae7cc61040a2afaa5aca6b296a56ce1378c24ab4b0be41e0831eab0b333c28a8d80aaef35646cb828b194555b66ac8db50632339aab5c255109954de1378c1aaa6709bc61354b5aaca165ca5a5525a6d637b2a8dd12b1a6d52d6a5285df18d152962ca8c5ea91f19f46cb548998062f7c2b48c0ca8eb518c1fc543f8d9a1b6c2cb859b04620dc487583f8a8070ac40d493cfa79e34a469284091a414f362ca859b053a49ae12b821aa4cf36d42058d3aa4530f3c19e522584de30828a0cd2d192e344406e81572281461605c8f7c9b43043c9e64c1584de3052695cda11afe103c695517f8ce61194a445119892e4c8a868c6250c5a1a7a867c27d03265322836c0f7223d414624a91189f8b18f44234fa18c3a51d2299c0791f8a0fb4299825328aa0e5a7c2c49328953bae933871a9d5f0ef438f4309861241b2726cea9098a40d2723d03f207212ec7574e33889a08947d04c6f8ce21c045544c6380e201d42ac4c378916125426c4bc7808a500a5cdce331c9a391c1ac825321611c3e132864b07c6199c387849f10e2228c44d886f208e1accaa048a984ca22a25a9c6f907c24592585c05300ae152a55ac6f72a810a4614880b090d3023c9354863881a101c8054839821248923efc057287d1d6e33482fd07b21bfc11285d110c621a4830875b0fbe45e486888389117072c9f0461391161742169c5090f910b361698613059929ae5358ab517362c2c6378bc716a60f646368ab517360ef455a8b9b18de2f1c5a982fd219e3baa60ec66324512f1e1f98f8487870f0c13483e90fcb199c3f2487b8dce21ea585cc6d156a2e6c1de8bc7243219248c2465f8cbe09a43269050956b2c2c1f68f8518de0fb41f1905505d61d1455a82d91f8d2c2e60e8b0b18d9307663783f125de30743818c63186d2c2e5a9866707d6062c90c8b530df21c943a29539156a0f44a578b0b071e0f1c8bf50eb86e2072c1ba4f858e4a1c1460e4eeba4321c72631cb5318c61bcc33183df044a523c43490eb294a2ad417582d91f863e14296851f046e3bac7e08031290952963689250a91f0f7c3ad87df22ca2c2ca7d914f15693076637873d04de3072a45c48908d5517617c86e72545174637d85d0a75313943aa5369845a522299ec6fd2ad9478e28391e2a5bb0384a8d50d98e261c6c451889b25ba179235dc58d0c8643648c046b98d721aac35986bb11314c8e2cb85950bfd12c632484b0a563577444d529f84d20f0c1ee87e58fca4a7c35792b0a53f3ef435487e4a5230f9c913524f8c7a1c6a916c6450dc61c6a914c3e522f208948b082cea42f096c10d520b861a09ec1da51c1915a1bb48e051ed8d524c8a8efc33d2397094c94851ad815e0d0c19f82592415437613282d921b919861458c848ba319842e850578a1215ac37b9056a2ff0df47f75173813a00da892c26907760e7a356c6bd0d6a1ab41de910987ba4accabb948f0e354416057804500860d0286ac18b103d433e8869588a19b013489250c796d241fc5ba5071a3ca433c882504d8e2655aa816c6c70d82155c09c8546998b03b4a914c49ab66226a5f8d0d3146d2916522856b1485299633784d891f707840ea4819a1ea477a3d4c1792471118623084d88e670f7432346e18cce23ea2eac7d10e610a1630c9368815f)) (q (ReplayFast.packedGroup 6 0x4354584455d8db618c41d983b70b2e16541128c5903260b0415b82d9156652bc6358b090e1a0df46848daf0aba311a162c5970b36063c11b8d631ab60fec55f83b7074e165c2cd818f046e341463a81931aba16541be840f05b2347c0e38cad1ade0aec1628abd295e2c0c5898afd0abb157435d4abf832635742048d6093f727ec69741938326063c972936a93f7347c2e18d3693a711fc2428de8920f165c2cd93648d3f325c64e851518fd064ead989d30326241c0c786270c3e1a7ca73816d0fe630924e9c193120e063c313861f02ea27ec0ba86270c3e274a4fdd4e70d3d274ea7385810d4126de4908225136d064e48381930e8a384a0c9c59b0b2a064c12c821b208a0cbc022859714d630544e98dd3077a57942ef89b7128e2e624e9c5950b2e3fea0c9c745032526ae9b78cc89353384c6f785a11ab1064e0c98597031e166c12e8233120e16547098def1ab235cc2d08c59044a2d3a4cfd3831a6d064e48385951c2637bc6ac8d970b420b7462d41918322064c7be48838dd2220a4c6d5851b1d251e31886db2bc5241e2cb818f04c2165493c85fe91d312643f048e78c4e187c34f86a31d3a098488c47e184be4c8a198c5950b3649aa0cfc7532301063e1989533031e26a4709418f8662063c0cf94b50b2a165c13085ff0fc2126447393b5036e1fcc61348e784c24464313861f2a661a8a330c3b917410cc60c7819f135252d4198866088830f1c1de8ada866316542cb88e904c24e242ff9119066201d447389ab0c4e187c22048e98d9a189c36c861f0b2e1664474808904ba1a8434f826f0b0213dc234854329123832474c16d0c621b6c19883971b9e0ef44738947033a0eca473c0410c621b6c73383b3133e02e40938f7c8fc316542cb8261120d198633089a92b66384a330c18f0376067c0c794b504c2189c36d85950c3e166c362938922320d0c93a8441ab661a8a0c7c19f0c62165430f85970b36063c330838911ce0ccc10d832f056223a422087e091d323a40cf818f0cc2239c19789a91b9e0ef45cf47e18b2a165c3f085fe91d3067c0c7866111ce0ccc18889a90b2e2e841ed898d088223a24c6c34719ca378c1ad812f19fd23a60c7859b0b2a067c330838911ce086ca5a832f0c3e18c4158838b13a6448419985970fc344649da84990fc1239e0cf818f0cc20e244d485950b2e239c4748331131a17fc88c849313f62afc5d08bd107762a3e6498dbd095637124fdc5950b2e267c6a38c931b7a37142558a97051635e44d5d3b51ba5267e1de83c9151d26366508d571b9e0a3c55f83bd151d23a60cf89a911d215dc2cb86c5131a4bdc709498d8b2a165c24883371c2523a622388e8920f124c2ff44478b2a166422348e9ab66063c330819f071226a43f091191c251f867018ca31bde1fcc3f048e7831e1984318861f07a60aca441c64311051fce9b88ce68cc3067c4d483470c62187c82293892732198415982af04ba441c198817502ce33947038cff25921454a92466187aa44ac53b8dce831f067c4d494b5031e020c31885950c3e165c9cd833719421fcc33082e7241119863188661103d1fce04085950b360a0410d8d57051e0f3c6e7418f831e067c4d494b50fe60a0488f82d90c4e165430f85970b36364c64582612ad6485c2ff848d0926126401c80dd1ab6350423884971b0a36046c7804d04761a8c6c4841f02be1d7c13784ab23711fce318861f0fe601148a588e68fe741bc4f389a90c62165430f87f3079a52bc15981fb28c226ac9d889d28fe70f449e247e189562eb2169cc851a420a2c68e418f8fc20a040cf86310db6241c1d9818d031e1fcc169911f190a34a41468d2085a706340c787f30502067ca5a86db0d8a41b4474922905a6420a3f9c59b0b3201dc3f949078fc20a040cf94b50c621b6c1e7890703320ed41ad88e900ee01bc4c648e9850223a2483c19f079e26a49c48d368fc31f841e88906931b1b3436c86db0da61b140d5919b01d623a688f935724511f863f086db0c62066c1d947e18db618c41d9819f1352187c69b82d30566198647488e728c10b4e2ca8597008a518403a8336836b341c684840f1a05067e2ca89a921d641c40cf93cf1d3a1b6c36293cb0cc20d0416980ad0fc201042cd8599157a06d405c8037027a250e1378a4e8fc30edc4a187e10f8631823f0c6e70fc1250e5818b130dc61f82169d0eb0db61b14838819f0cc20d049e786310c3e0abc1ea890728060b4c6908d41199e101418c8d2b07da27ea483c8e720de279a3f4c26f154119860dc93ce85a7103c3308d1c836b1b6431886db0c3e166c2cc82af036a02e40d1927c833f41c44d494b5033e0b4c69b86971a750b4e973840b1b621a5c6da419f833e0f4436d86cd296a067c87582a32bba0dc41eb95e10b2e46141fc9105139e241c4da894302861c34373924305f226343f482d3133d067eaf090eb27961b3436d86c527660f548828341033e049c0da80ab198a577c1b853b3a2ae578487593cb135218c42ca8597079e4ecca64946305d249cc04180f3015604242ff943ea8c7097c859943fa44627ea9d9d3cb0d9a1b6c1d3946106e201dca9150718b2e166ca1f8e6b20e14b9e6e786971ba544ae2ca8abf22562c4a838d43f2bc203dc87593cb135252d436686270c5e18c436d861f06e2071483892e707f2) (ReplayFast.packedGroup 6 0x4c5c0588d4b192e2afc0d881bb279d06ae0248cb7009a359414082e1198a36020d1c471090211d456d8de8804b027408c86db0d8a00941a08abf1b02368c20789b6804b02746d180251a5a0e9c0d18d11020602746d181590356047c3c387b302322afc6a585970b3637bc34d8e6b05d635941409276804b02746d181590b2e166c0d780251cd635920d7c3871a96068c6888103013a368c0ac81ab023e1e1c3b88d81035e325c14581c0835f360404e8da3035e0c521c3c1a31a22040c04e8da302b206ac08f87870ee204642ca859b157e087c6c082810382325c1548315881236f20e0c09101be02c20d5c1a31a2202746d181ab02b2046401d86cd0db21b6c36985950b2e166c2cc86c506320c5c6a58dbd008a2afc10e9373230e087c1a282a91b0202246f682811aca325c06f804d271a1dbc3b192db13a637949c2919a8347068c0cd8d2c834702746d181590232070407180dd01ae360464b8cb7157e01040d180511b424f246f58cf5062a4af20e0c09d1b46056401d85970b36102c2078def1b7a360434d93cd034639ac6a58c971aca0c640f482eb05021dcc86641ab8b2a165c11c824d049237b46c08699092e17f204ecdef0af602720c9c2af07a9027608c86d90db6166c2cc83871aca02746c087e31a5a101c6ec82bf196e01440c981ab008203a404d8037038203220d5c1930fc60e1c6b2809d1b0208f402681ab0076325c2ae9140832702746c083871aca00ec02681930f5e26d411e87e31a5a055c6f381ab080e376415f8cb712421d8c41381cd235246fa3f1c09d1b02064c3d783871aca26d489787e30362325a3f1c55d271a066c688455d8b2a166c140828b2556352a04ec1930f5e0e1c6b289b5225e1f8c65b809d192e023c2ae8d2d01620a041988afd1a9515763f18cb7013a325c04781930f5e0e1c6b289b5009a06ac897803b02ae15746a5823b2865027612e80f3013a0a8c174409d8b36165493a8d4b070e35940c987af0f0636f418d93b70502540c04e8d110206047c0ab906d1a59247e081891e8fc7064c3d783871aca26d43c180511612352c3f18d2d02ae2acc020809b1efa03fc0dd8dbd169f0c6c08f4ab380760e1c6b281930f5e26d45848d4b047606ac02687e3192e2acc6de8b4d0502069c8a04b4d81da447a584c05104ba064c89785950b360114822821b24ea0c441408c9725a24e340a78d111b4233d23f1c1930f5e0e1c6b28d4b0fc6325c57ec1b31b7a2ace14793b68fc706bc94387e31b7926d66f385950b36039c06d80e101ca360465b8c971a5a06bc93a92871b7a352c3f1c281276d0e1e129884c835711c41c341938f1e064c0d589068327064c67a878f10f20c546f543878b2a165c559419383261f8c6c04193936a37640c980d301be038c06c8c971a5a32dc04d81c50191064e6b2823d136a37640c98d65009a00ec2ca859715fa1d7c238838695fb18c40ab815b1a5a37a40e293e107ea207c1c74ab3866e4eaa4dac1670326359415e94e71b0124862ca85970cf219f42fc8dec8fc737bc12e816703263594026803b0b2e22244908ded071a50241208de902b61d7c06987e31bce1a6c17847e38db616542cd86c501ca03846968c9724ea42020c9c19306b6376436686270e820f8c0c745c581ca076a1c3c9d3066e37b20c9c3470f1e064a18ac51d0b2e1664291852d1bd2570c6f241ab86be0d1c0c9d3bd19e9064602682410ebd00960c8834706960d245598cf51bb20074012816503260fd40a583fb128e0f4499f82ea832707140e18dd9032632da0c8cdef15fa2c246f68c150322088c57e8b091bda352c0f493ad047e0dec02686cd0db60dd44e985871bce0c541c385c50fc60a044da88748323352c1bd86db0b2a165c3628b51169a2d3c0c882e51502081456481ab0679305657e8d4b03d203dc11f82e905020c542e2c3870b8a081a5a7cd4b06f61b6c3628cd906820c645644b0981ee097c6f7869705e12bf611f804d0b2a166c12b9275255e325c18883870fc637bc01c80f705e21a5c34d8de72756038443a49218b2a165c23889d3124237b24e9c47113a611e456dd11d1bc92afe36d86c5279a0cfc957431586224abc6a5831906292ace1a3834b069233d46ec8165038a05124dbcd2d0b0e37ba18ac31519b206ac6de49b581c2325c94380db196d248612f86970bf9247e0ab811e8abb0cc414080b0874f103c6c0438383123df20c9c5970b360b2411b8d648323177c535418f831e0f7c0c9418f831e247c490819307ae18c436d92ed076a064450842c599a2103c6674193831e064c5ad42338b2e166c12882328217010c2cd85990146042c01b41c1839e045a0cfc5970b36095411941938b2e166c0c7823703260fdc6b1822518d6165c0c7859b046e064c1fb8d630b2a089462c94a90705064e31886db058a07041d993cd033e08942cb859518b21b6c31883b303260f3c8e18b0915660df41028d42833f1b6c31881c107660edc16282d70b2e166c0c78237032616546ae837d079e470c53f8b0916062c4c1328663059e067c3e541c18b2e166c0c78237032615746ae8d6307f60e9c0e08d610816347a2aec18f0b2e26dc11289b528c10b160c9818f0b2e0b144db8225136a15740c883fb1a5635fc9ae82bf196915762cb8225031e064c31886db076a0fec2ae8d7506fa))) (q (q (ReplayFast.packedGroup 6 0x399c66f869b276d0d360728011136e00242cd859524ea35441ce85a11c0211c4028804101363df406986d90db60d3408b43e7880237721a6c25f00821b3436c85970b320f9ca12908902de151a04ec0e5002200242cd89b70b2a49d46a8839d0b4238042388ccb1ad60144020809b1efa03fc0dd806101a61b3431886db0b2e1eb43d98787013a33e497e834d068e0d2c6ee8dab11124fcc066905b07660fda04ecdc5008202721cec0e50b3626dc2ca9275002235442388ccb1ad60144020809b1efa03fc0dd8dc500c20e746ee87270f5a1ecc3c3834d19f2027604e8b4f19bd0d36030834d25f91c9e0f4806301a6082434dc28101790e764db839d04ba03942cd859524ea00446a88471199635ac0f480510082026c7be80ff00c2018c06986d90db62c1493993f307ce33e408b8281213208246ff848b0f5a37f43c685a38a4604c21cec01101ca06ec42640118b3626dc2cb8e6b01ae00441ce8cb9001226dc1a28cc30b36165493a8cab0b4232b42e185950b2e31522c5c06500c621442f5423380aa08cc88b95e08a4f01840328792873b1b3436c8015073a15d42a3439d81ae26dc0088009068a330c2cd859524ea32ac2d08489012e447465f8cc300120e7428a81b7194d0e762ca859709ee4e44607409989a2025a008c1a50136034c00880cc812f165c2cc8a5880232b6c028804101363df407f89b719960d142cd859524ea0164030806500c6034c004803f0d9a189c2c584b509a22bf44e98df719fe35c468c8d5718f6107c04e8b0503d233943a08de3031e1c9c3948e130d36215408f87810f0e202c3cb87470f66113c04c809700224f7c293856b10de168c0c1839d0ff52156672859b0b2a49d46ab831b244621546e749d3936e026c56d84d101a6274c66586cd0c4e18c436d85971a0a33ac6898b050b861d041da8d0f05522e624e9c09b00a201047be80d313a62c1457f80c8960b073c06449d38db21b6c4e94aff8b3626dc2ca9275068a026c02880411efa03fc56d84b509a22bf436d86cd1996076403086270c621d040e983b5031e027457f8cdb1ace35346fc869b160a1ecc3c3811f27ce0c6c6d388551b812c1600492e328f52bfe028804101363df407f89b71996166c2ca927500b201840328009083e2bfc6668d730d362c143c0880b089e147c2c08d6c960b332c2cd859524ea34fc028804101363df407f811f27ce0c6c6ae88551ac12bfe004841f0b2e170c9fa8b99101a2bfc1f48d4895ff002401f85950b2e07a42d0874b02fa310257ec6db136e332c02c8009007e18c42ca85971ade355468b8cfd1bea38340f4841f0b42170c9fa8a63188220340e7874b076a05f45c84345892e0d1256dc09b00a201047be86d90db604b44e947938f2604c2559c41f089d1e4e3c9880f089d26de07180e5136e36224e9c1b7022d26de2bd8d96936b037405092612829248608193d8920f11d443a484d9b56102c6e2476581da4fca35dc6bb062a4df2223c1030ec9002622380088fc7098487e409d80a602723bcc23b1ab51dce0af815119f51aee027804d1acd197e24f83dd0cbd17f6015813d019115760ae8dac88e303949e343e78c4e18bc26c93a0874f098484c43878b2e2c1457f438387ce063a0c3c18707050d162ca85970d32421a18ac35f120d0b06709948f1c050aa61f4818e833f067c6ff84bb1be906be74a81af0a3e148c67b41af9be614b467d41a382ca50320cfc4bf098a37c20c8c7790161002e25d92ba8013002466c81ad1a5a002c0af8de90aee37ba005c00919b206b469681b7192e068468881b91b7a002c9c5413381ba5042085c051245502760848f7c804b014408540158b2e1664a45400b85020a3c1468d4b06623602004c009013a368c08c8249048a360455f8d4a801300946f3809d1b4605640048cf50202005464b8133023e1e1c00587b301ce26d46c08d652bc208ca099c09d1b4616542cd831106320c5c6a58dbd0552087a00ac00919ea040402580251bce02746d18159023231e431385950c3e166c070800b023e0c4418c83171a962afc1a29373043e36046b292b91bda4eac3508281069619f444f8b4b16aa12a416082b70d75002e080804b1bce02746d181590076165c2cc87810f0e1e3443a8471275611d46f2846b0a3a04cc1a3834b033e3592004c0251bce02746d181590076014c0d1800b0f0e06bc0048cb700921d7c3d781911a960c649f3811f1a2203fc00a8207062a325c14781a71b790c562cd8599008245ca0c8c09d1b4605640048cb700161e1c08c86db0d8a0644188833f023e040c0d38d108323027408c8abf1b0216541a282bf1ac900260128de7035e002c3c381a300a602746d18159007616542cd83151b0200246a580451b423444081811f06220c5c1a29373043e36f46b28ded05020aa40c88c97225e0702004c00b0f0e0c546c080251bce06bc0d18053013a368c0ac803b06324f9c08f8d11001200546d0875f00821ebc64b828b040d0c5604e8da302322afc6a593e71a220724a3641af81a6036c07080e5196e325c69681ab81364c2a005c0251bce1ecc00580e7136a36046658d64801700946f381a3013a368c0ac803b10ea01346b2800b01122132005c03b004a379c0d1809d1b46056443a804f1bca002c00387b30ee2204408c85970b3211a425a84ef0356) (ReplayFast.packedGroup 6 0x23f400e807900ee01ec17884d11372242c72f838d12360df41ef8fa707e2524c49d490b89a22352467c9131cbe2322268c01d14d623f41bb88a70fee226c83a88a310b618f403d8079072e0f1c03b801d05e212d40218041008e5164a6693ef090613447608fa91c6a106c25581572609134626889330e0a0fbc9f8401d91fa0d3400e89c88e5314242b2401d808a011c00e872900f601e41cb89c1003a233c4d8801f046226943218f8f1232242c499892387b65282485c70507de4532467c3c70cda007c03d88cf0e02454c4d290b12302226c83a93ef26b224ca00ec07b00f20e5c4e083c7008201142ee801d134a1f0c485918111c6134444d865120ea4fbc499827710fa1a5c157401d80f2007400f8045008e01ec32788cf0b7608c44d886c10d9245ac48c837506e24cfc98c490b878e242c47186512302226c83a93ef22b224ca485c04505020b6410291571ed523d67dc8e43051e3dda3d9c26d183918e611285d08033006474c8e9b09723a5a2dac045008e16d42dc863929850d361a689c08a67138ca66434d87c625e44ab88f5069a1ecca55889b208e413c37b853291eb246447a94690f6523d63728978869b1ecc1a688f5124e242c372867691eb1ecc478c63d11d90d363d9863d069a23b61de87e4869b0d341f187b3124e52ac44d90471146216c372863d21e2413c5cc86f712520b74a2c90ff0bba492449247e587d21f921a6c7b30c7a248c1f487e529420edc1a688f091bb1d4c92747b38f6625e219dc3d306751f9613687e4919f193c46e47b394d61ecc48c88cf0dca0f8c49983bd252619244ab48cf860e233c1a69105079a0edc1bd923f114e1fdc47183e32419233e1f188ed1146226c42e90472a8243b44d888cf0dee259c4c392492a8a255c2ee90691349233e40d8533919e14cc4c348eda95648fc1e388f091bb0114023959491b708945a948b9878e476a3d9c8db0f661be437283e111da22e447a8667078e54e482488dd05ae23661e8951891730f8437c86e50c0e0bd417b88b90cce54e498d88d891db1be437288ed12560bdc30348db8df21b9405787b307c2222449586670c0e54e417a88db07a6554a444c0af22d11ece37287b290ab574c87d484d8dca19248db90fa8fa3141c83947b38df20ef4a5347ad8cb21a023c9cfcf0956390a394c64f0b6d1a9e2b586a68e4f127c8e4469b840a4ec22b1c64f0b75153e31e871e8a4f19242b144df8956511a19dc34d0675134647e837d123111c637491ae87cf07840e9439d887241721c1c63d21e10d3605782ff2aa50aa63e8923e83d303bc0f44233819a00bc01680a5014e425c543846883d31224268850083034b049f3410b81b6510204ec70520b5026632293368033006481484bb2049006626284bf204500560088019002a06c46764059801210c43f94015803206dc00c81a5002a0064020801100c2034c00484310db21b6c2ca859b022e016404c8cc91952040406d80d91a62348424a9275068a08cc68e899f1a3e06ec694831b023e4b049ef40998362006200ac019013206c40088061001234cc6648ca90a2a040406d81211a621e049bc80150f1a4fa469740998032010406986d90db6014402c8117030e471202cc0410b36166408540258a2a4b2200cc019004a15d407080111a62161470140258d9a1b642a380190022009402c809d013215f4676409d8afa34ca04cc0df0022018403280090b2a165c2be8d211a5e0d14665841f0a4a27ec2298baf1862202c21c883b0a9d0166012801901aa038400886270c5e34c467c8cbd1bfa07846ff84d900ca034c04c91b11a29009600c80d501c200440328009002a34c467c8cbd1bfa37fc29181e1013234540128cdf0a2a2ffa00cc011190a006464c80591936036c63e81e1013901662c18058813b00446428065013a1614651409d801210c464f8c810d9a1b6464e85470a46026464180250d3e2ffa04cc52300121654083938f14a610e45144059a6f2005200ccc810032327c2968c7f0202002420f8011190a10c429384b91936160c34f92c6803300440d68c848023019400480dd01ae26dc00893a718fa0d146658ca11912026464c841f0b86006464080591906041c04e845309be4e0204ec099193214b464f40598012026464c841f004a31fc64f852d285e21e200cc0dd002226dc9d383451942035c63e8ccb1912026464c85c300b201446d0801880b300242ca8597008a02744d04019802203744db80d718fa332c64493a7068a328404c8c990b86014400486cd0db218c436d85950b2e320c00c804302c6016464983b317320e6c64a81cf06ba150c828825714c602762d08c8680b3004406e89b701ae31f46658c89274e0d1465080991932170c00485950b2e4f3464385a100b2073c53140598d9a189c31886db0b2e32541da8b990e820aa200cc0dd0022320c4db80d718fa332c64493a7068a328404c8c990b86014406980090d9a189c31886db0b2a165c90e93cd190e168400c89a1160a3df464a83b51732298c09e874107062d2200cc01101ba26dc06b8c7d1996322464381e900124e9c1a28ca118fe040c04c8c990b86107c02c8065007e023400c874f102a1e749fa8453030215a464f4011936e0394069801108e206ec028809b199637146b5809d073a0d3458283e6873b166c2ca92751aa2)) (q (ReplayFast.packedGroup 6 0x12dc1208fb095fb1c44acf4adb8dca2a1c8eb9572912f0ef41ee8fbd115a41843a9871d0d5e225a531c4e50ea9294e3218a53230126fe3728a8692ef0fc48704955932626fc4bb8a6312a92b3e01c803f093e18fc8e78a8695970f848394ab389fe0b9c3524a8987c243b2191c03d00760df417b86ed06451a9e37386a6950f141c8554a53a28e294a531c6e50a0e42ac41885bd14b300e401f864924b5294e01e803f0dc616a20c3c3c7077a2b2a00dc01b030d294600d9050928f006c4a341dd803607723efc01b0fbd0c2600d830893f7006c5e149d7803656724e9c01b2469273e00d951c9393006c6ef49c180362e3a4dec01b227926e600d9128860b006c18249b78036445a2e4c01b0b9126c600d9232934b006c93f49a18036465a055c01b0155045600d8114930f006c8964979803643ca4b6c01b1ef9259e00d908c92cb006c8444037803600da045c01b01152586725828b1ef102a605484a6861b006c36b830f061a09dc91a495d8baa493a4abc01b092a444a3aac6490ea92086027882092771c448f1493381ba527a496c3c128b924ae01e90cc850b182c14245e58e22179216ac6e505a9159e37285668217012408549298dce5692377c6e90ddd249e32295a88bb719142ed43e587ca4cf2492c0af210501060a780409237040c9df491988e62aca185c50f2add0a561858294922702bca74490b815e481a483c0af23f123f60579320867b02bc19e4343815e0d0a19fc0af067d1bc605786f08f1302bc3c446c38d861b1436386c10651181e372860691cb193c88548e38e0e3d4a46fc71115112366327948c91ab1c44a9048cf87c252ea08fd3b9001102ce00d849904be44b2020c101023d001e255946f0ede02cc00380130081109e2139426919322242e7919c911302bc9f2482181ca241a098c4ab02611fb60a781010a5a0d349cf479388722b3a3bed511077a0f244eb467f9ea210147f746698ea6418417c931f0c160e7a301d2b122e917c637b91088b6b43ec99c9068868302bc1a045ad815e42ca146c28d0381134600d93ba899314b4a08440381ae24821a6c77d101e0304009844e864f096436f83270f1216b430183370cd64da219dc03901c21d8218ec16f28450bb606e80e51ca50b1e04180810c010aee37a8c4485731b9460442b78dce437a118c56f14a104c606e941480fb11ec241902680f701ec7aa84031e9d01ee20795ac80f3055409840778fda44443ac88a70aca182438f40478036014c8a240458dca46dca6d40438be21a72020c03f095611ec8e3401b80360cec471804100860f6c4994043808224cc021826505b227041e4804523022692022c01b1136229c83a87f7073e104c17a837b2209010e02283db008501160228047003602bc978864f05b227041e4864b008224b432e85b511021d4c38f4043808a011c00d92f10c9e0b644e083c90c96010c03b90050e36244c45382ff0fee4bfc8824077808a011c00d92f10c9e48644e04043808a011c00d80af0b72177416c89c1079219742da934f11021abcac540419112006a010c7050a35006e00d8956803b57341bb401b803a134400d834d04de258200ec01d00ee0104023807b0042010c17887928087134400d801d05ba2592010c4d1003600744b282dd00ee007403d82f109a2007403b807d0a023f7200dc01b00f1007e2628fd08037007400d84e514d5006e03b801d00f60084176807d09a2140400d80cd11fa010402182db09920a2c00f8e18808719341328077003a01ec01082ed0cd2127403e84d10a0223f402180451b163b1c7b98d87063a0c6c1c894ff1102228c341871b137101e6010801d11be0adc472401f8086010400f80451c3e38bc71e831905860afc5cd402180f20ae41eb823100ee01f400e84d10a02233c00d80cd0082008402392ef08d200642558e1b0972385a118c3d7119e134400f802100f601f425f84bb05924bbc11884691f3d0ae615d801d1372192447e94a1125a01dc00e807b05e2236203cc01d057626e432488fd0dce1c34334807700fa134428088cf0036033403c804300f613241638e5719760c648ba8e8b1146226c7f2904d05e20e344968e7f07de0ae474942c7857600744dc864911fa1b9c386807700fa134428088c90cfe0b0c16388212ac2226c38c4821803a01dc03d82f11b0d19fe00e89b90c92233c47e94a1234e24b2264c01d1372192447e86e70e1a19a403b807d09a21404467801b019a01146a78e69119245d4451889b1fca4134163892d07e23dea15dc07700fa00742688501119e006c066801f008a01ec27282b70576353c6a98e6911aa13247bd93ed1ed20bc415f8f72899318fc16182c721fe558443f42bb803a0aec03b804300f60bc416e8ec6857723f400e807700f60c6415d82f105ba3eaa15dc07900f60e5a15bc63f11fa1c34373871909ca18fc334849d00ee01f400e84d10a02233c00d80cd11fa007c03d88a31136208442d86830cfe177415d84c91976112cab094e5056e08c473842bb89ca18fc021801f008a01ec16182bb057e55846b48ddb19ba353c8588359063236a2467c34d003a26f4268896d11fa273c31e86e727522572268c4d1069a2722268c8cf05ba1342467c4d105ae00740208045119e0b6446f82ab121623f400e887b1371233e00e83df119d242e1e8892c89a3) (q (ReplayFast.packedGroup 6 0x23d647a8e4d1c8d35a60d888949a9315dcadd88950cf207840dd8d67054a344ea0484089907267c96c8d48912b368c2ba85771906344c6b491e727b622548d995c2912b416c36686750e2a225426c4d699906344c9ed80ce9a2715e46678c830aee479c33c899f1aa635a40b49213284650041ad8d0906d2344c3008d811b1625846d74d698aee479c33c86010aee479c4cf8d531906371447a8a3e912b188c44a473f81be03847ee473d8e7e1cf2641c57723ce56ec6b382350cf2180415281e12812320c0de80a10aea32fc6c98ccf1b02076c3d18ddb007232fc2bb91e71aa635a2641c5770cf2479c30082a503c215d46c98d8b199e36040d381571906040c65dd259062232ea6edd3ff039a267a620cc411e0d37661f895d10e7f1cfc368924c9b8b33647868e531daa40d481f87ed1d5136f60e691be808b127c0224cbb81224e2c0ed82810f3e32ec1ea4db5a2c249ea6d7c1571a9535a666c8d689a9701f4a198d511a95369e7a78ee106963cca65dc39922f532a665d8ca89b4719e41524da1847e3e5a66dc151286510262048cda9b27390c72a867d1ca5362e7668ed90cfa3b526c3c2dd0d6136166558fdc9b033d947a2432b865647626bfc7251ad5007e00f8e7e9a3b1b6c36c8d1c9adf0c1419f4d6d821255ea6b5c26f149511ae33a8c3708d5354603e8d512865359e0448d668e6f1cdc33a94909ad3258467d87629a1f00fc01c8d0e8c0312643008d67810a15626b2c26f27210a9696c925f0ab102860b480a085330a9414c4d6384be32526adc61f0c620aca6abc6232429355630e955e99bb0fc40eb4cbf997e33726a9c48b08d92e561be8b30951b29dc1dc8b951eda2a326a8c47f08f2408a661cf4b1986103c2038ff09a9f3d7473284c51eb12a5631e864115293536ae48c669a27013c02680491cdd342601d803f0072387219cc33925a63422667cccf1a25352e81984732055337666e8eb302a63aea6a4c0ed0192033c01780a708d711acae24d2d92f21362695cd2b02a20574773867d1e01343e6878e3a999f038c6674d13999e039c06f8e2a933f136c2458d1285a7267c1698aae991300241558c8b1af2364c6448d409a5705440ae8efa9a3b045c4b64d159f6610047df42b581ca012c0a894410569344e33a882189ba136c251846a80fb03940ed87a30f4a1d8c410807c99f7012c67d4d11898a3fe265dc0e3197532a66548cba997f055c65f4ca981ce32a2687ce510cfa393a684c59b0dbd33f6017846a913f013444f4cfb809e01347714cf980aa09440454cf79dda12ac7784cf5a006101480e4ceb81c203947164cdf811e4fda66ec15902ae053c76e4c9580a2325266dcf451f72102c7d74cd999b2410423c903499b3120c23a903a999f333c06e80e51c79333e71480e11e7d33166628ccf01c2036c70a4ccf9c5603547324cc581ba039406b8e1899873eac2028fbe997f05740a88eb4997b0144074808a99774a6c94b8e7e9973095c12e8340866b123c19a4cb783ca079c0454687880a3c5a342c6870c0a1a1265acfaf1e8a10147e34cad9d0a3d1476684031e490cd607a833488130b5c8ca840d08123d3a655d003081e3d7a223c157088d32a606c8e64971f1804637808a900b015c243808a8d97055c8528124888f056c0a78ede887705440af8eb6866b0cd483c40a1821e0522006c1570142111c3c3800d100a10ea2d8c6d50d9612642468542865b02bc19686de889316c422449c9853e540a4b0c9611392092c11e8f90939325847c082411f59258611f824d04923e222a9c3071391003e2a98515001e005c5c747ed898a1fb247ace47097e12e4752400788f6001a144c8f505122582298c5090a6241fa268c17101f213421e1c64b078529460288a508fdb03543f64c9d82be44da0f9c5af03e6109c36f4c9b81de01440ba84d0993303ec34c84970a01172e0f785cb092616bc84a93fb0541325e08093808be30be41dc86e70be1275ea5f89d6992b03b404544f980aa095404544f389f213cc04544e18c461874028805709c12c0e37486ed1605322614785a1155d321e2918b9099073c94796867d1e5d0d3e37c834e95a72b4c17b8b1a99031b9c1e095da98fb0fa443d4c7b87de500263ccf11251a402263ac4f70b11316e13683e90745316621c91a524791f0632c826905c20f741dd93eb0f824adc43f951298ab0f8437c83bd05fa233c959889b1d5d311e8f6887e98833c342558e24986338b47ab84ab1ebd307612d8261068130561978218841f09d41074c0f812205fa5e1c25d04b20aaa5cdc63f10b6544c4374b9182aa154489a8078861f0ecc98186db061e274a334c3c10cd11836308860d2ac52e3ea0c84ab25d12d2e37b86f516952d4e17f833c969f00ec0ab80e30ea1168e08385a28d7b095c19e43a18d7a0e823e0c2690cb20b843e09416969729a487b8c34960b0f6c5824b49893e4d4c8ba4b098d5e493a582c3bd21b1093e12795348323502c047819095ff04a41a040bd89f64dd204fc09f017908ae11585f32a7d27ee0c49188845b49248bf8255045a11943848673155227ec2a19583028205a44bc8a5109c1194e1e694af04ee0c0491d8653042e540235cc5cd20f912de35c826d0e1a18f432e82dd0e3e228c44d88a7217a216c43790750fee1ac416794cd29c64f7420b841301b6) (ReplayFast.packedGroup 6 0x378466b8a44824b1e0c004843125a21a7c0924a8d8db60d0c31885950c3e0ab453b92a9153e2a3420689aa8ee733049bd82431a8505563b981548abb33b42ae8d329e5f35d4796c009007e50ca6fec5950b364dcc1e992169aeb002423d847d1bf9338667093c29357002421889aa9a4b096c19e4ced82c2057c6924cc1a6f635d20cfc19f046233020aacd3302aa33b2677c04d009633ba793c243047a34fa71dc29f26892abe4d49577155d0dbe17f909d1c760dba78dc3e307b62d9a78cc66d1e213c5e9a08f108f9b0b743e64d69a4d235a271dc7092a6a0d026abc0af0da20bfc98a47e79aaa0aac6ab87e704390de671d89f686e70de41b94f1588ea11448f084ee9e231a9497a86a29be711cc23e8df29e1f056c0af8eb89e1b0f7c59c47d1a9be2da45ca87d11d650e1eab2956d070d3c2e33382d09b8b37147e38f8b05923a12783c62522c53c063378fa10d453bee26292989b4309346d04eeb8b9e51d2723c6f91c8d111e1218249047a3d9a21dc43b088d3b9e16e8a6a934b151402b89a49dcb1b0436385469dc7036c770c4bf25313afe33390ed0dea4322759cebf15dd391e37a8b509bbb37745b445398a7245ba001c04b0f3e1e8c3c680030ec537765ca856d29bd2e565ca8ae49a9f37746a74447888e391c0aa8eb29dbf01347c34e7d897e12e473e4edd87c21be489d901a9db3096c10c4ed59c8a12ac7f34ebf86fa2cda75ec37d167930be37e8663185d3aee1ed8b9e9d6f0fa46f7958885b70b6c6ed4eb59ac61372343c6871e29389e7138f1b09563c7a754c26f18193a961f195412176453a74ac6f71d291f662c782f7044a0df41ef87d89d3705e45a44c2f844a0f7c17b837d0fb92cee61790b5167534b62798d2c9cab30ec5878bf518ce2d64a7a8e549d330f7c33192209d2f0b6413282929d2b1be459e4bad84de2eb2749c26f17bd385e37b856b1c2d39d632c8d8696d32be41be8b44962f2dd45b48b170c26431a734d07f1096219c31c8b1c9ccf22c442d94cc9ccb09b49974d878dee15ac8dd4c6d9a9a31b2448c26d07b6361a356c6f717050e863728b7a80ef1ab41ee80771122430c1d04e638fd6221a309c2250c25305e3ad8c169caf41d41ed921f2099395617b85d0815310a405443a1874241622e8c6ff044a0f7c88785d0896f0f6c25b44ed890613b262dc3e918b5149e373852686f3534c1bc4e538dce415a728d0131e0a148c80a4e158dda3852727c37d05ee0f7ca77467f8cfe402a62dd54120c6316a726c6230c561a72723c43b088e3af271ec29905d138ee1be8a0c9c5f096410c49f98db60cc41a149eb93f20ef41e389ea87770eec9c64e2d8bee17d404541f183e249aa715c48f23d11a1e71584070d0d38ae78c840f1e4d1b76311862b0d4108a636786dd0451389617f833e9c3f3554a384e1d8c4a18b435049c993920a7c016948690c7218c7dc84011f8d386e80a840d1fc52b4e07280e31fb12b1e5638ad29a6f02bc9964aed8dca1b8c3738aec98af192c69b4bc598322f1491e8c569c3302ec07e4a2187d2288270bc65921ad385617c83b923ed286e50b8a1b0872284a54fca9f07762df24fcca21077227e2706c64b253d381e240914909dd37fe06b9139253137e6311862b0d4529e618c828b14f1343ead58d0e8f6f37c43db4df782ea441a6fad0392086170c7d24df1893212543524c9f8012327c69a8ce31a2e37fc4dac4ab1369002e255800a94c31be41f082f70c0d224e53088930c2222b43984defa22251426f6c05100ae136a6f5c14307ed37a61ed887a9bcf0b94173808a95971be45654de58c9a34026f1c66f2a1e13626efc6490fc9221e1ed95888983130438e889b21ea411c4434ac785fa0be45634d378c862aba67fc00908624eac69b8e01194250d467f432b84ae0caa67accf51ebd377625f84b91cc51d5e31e87570a9d376e31e945b0a9d37167cd82bd058639d26d7c09510c1369e20f847308a533de67b8e229b473afc7a78ee11e62369c18c812e959345e456445e78bce10f2186c6db0619001e070800690c30394430495d8cb22572434c15710d1238e11688e2846f484411b40bd8cde02f22d1c15f0b45364e07b93448f8318fc3e042318ada08c26c0c23b257d35a60a793068877055c21d4c15847651e2251c25918290c2e251830a955b191455649c180622702091c03b0245352e3738eea90d303744344d0187be4372114c22906e933a6674958d1a0134ae38f86e52ab5152e8f4941b0a9532d6248944a912b3b5c44a900880f701ec65a4d0f89b645bc317862709b9000e001938097c73c2c78785c31dc9225618c8f7e8adf535c2b7856d0ad62f8a2b7cbe70ade30aa3d6d04f216e1eb2300c0e501c63c7a152ceb902063c4a11bd1ab046e0c0c19e42358aee34ac44a816f0ab2479c33a8c37094a50b44cf93db019222540db85770af205bc2ac849103ee50b433c91e70c02359c1528d0f199e08d26a4c0ef23892f069d78bc09a57368c44a81b70aee22540b7857923ce19e4300942d1aa6359c2ac84911a1e333c11a93db019e362a11acd8123ce56ec11a8d6d19f60e5469589611a95320e5b883b915cd225644a8d490aee479c33c8d930aea320a689c49920bd22566b488950aee06ec6c9905b0e0a359c6894d938aea22546a4857723ce354c0658d8b947e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ec36687390aea15f430f800922b6515c00a4009801216542cb859b1a7638246e98e13002211f40af926718da4e8c73583c7079224aa00dc1b9001b001c2bd861f00b215d40078345001a456ca2b862709fa03ec36687390afa1b6c04b8947037a006c0558abf068226a2055c947031e09740c9808b278a244c1fc89fd0d3d025e003857b0c3e01642ba800f068a00348ad80971ac215f40d2818680b3003c003857b068a189c00685750c3e456ca2b86cd0e72069c2b78ce2801f001c007857b0afa06e455740158ade383a007c0070af615f4473800d8aea15ec0924007801a189c00385770012165430f8597001e23a434e8e131c06328c08f84ab129d003e0068627000e15dc2bc861f25e62abc74e85970b2a0ab2006c1b7000e15dc313861f037600342ca859b24ea1b6c1a188e90d3a37dc1c3400d800e15dc0dd8579155d001e31386db0c3e001c2bf81b3035a06c40f281e703c2251c16081250d3a003419f93c51a05003612f94e70c4e1b3439c818f0c5e1b6436d85970b3625942a184d907f20dcc42c8059033e28da003c00d000e06840dc82951aea002400780150aba048c1408ccb1a2e02ac6988c851a3e0384255889e81570a5400381b90342003400a81230aba35d4055818482471b6c198833d1a8502ae2cd859905024f146ad812704ae00dc055808d001210c49d2840b0cf236ac9c39257191d00569d1816d220e356c0938b4d0155003e2ca8597276a003c2ae92670309003e3f080832746356c88f400d800e06e414a86310c3e0ac40d08d43024e02ac006800f27464f3a007c61f0c4e1a8431882b1001210c42ca8c8905a610345df400d8c62187c158896f1aea002436686d90db616542cb859b242e0cf419b848d0a861aeca69800d001e34c46998d35190a25ec697400f801200fca19815502be0d746908d8e801b3c9c3bc8d40800f0a540038947001a002421886db001e0cfc55f93c514ee4f246e48a8f19aa145456e400f852a001c4a381bd003600346708d750012048c0c980151a6234cc642800f1991064e00486cd0db21b6c36985970d8a27e4198845927320e3c53b8d590a8e46741a38dc919aa370496b8cf2802b004414093c5062251b400a9430824b002421887f3272a5592091c5950b2e4ed49c4831128da33146494015824a005463f808f194d00568978125016231fa006c6310c3e0ac436d85950b36003419f821f14ee29e2006c6310c3e0ac4313800d0d4226145468bbe801b1b6c2ca859b242e0d0c9c44007801a4f346708295001216542cb859b000e4ed400a8e6b1a2e06d40918192836b00242ca804d1ae2269c69f41238022338479740158b2e16540068295034e001c9da93cd19c235d40048ccb22be0054a8683110246064e6988cd11909048e0088123009a333492c8d04824700447964015a79a332c8af8ce1001200fc21886cd0db21b6c36985970d8a0f4c22c9399002a151c6778cff233a35449cb4007a79a3384003400d834e0a54313861f0582064c197896f1aea37f43b9800d0db60d047558122801b06d44b78d75001210c41628339131a362464584ab0019064e1608193001210c431385950c3e166c25182af0d420b4c3a2872504de00249ca8e0119ca32844da8d18855f16542cb85f9066e12343a192e5031e002421893970d9a1b642a186a3062a0d640e9869f055e101c4c646a38d760024218939712de33846ba803f03b633b4a1942af948a327a0c9c6270c621b6c30f91c307a60abc9b98193065f1a843a287250b2a165ca8d826f27250ab62fc832f11e50a566ba81bb036e069414a81878db616542cd92750686251c0c3928714ee32ca0c3c6db0b2a166c93a8343128e00242cb82810172347422c93c9160239ac351818715aa0ef43c94295837606dc0d289470db616542cd8295250e32cc5468a77242e261419f4295928e18c430f80b901760ab44b68d1d279e002436686270b2a059c12c928b072a1d0409e82950bfa063c34f8a2119660ef450d4cb3801234a46e48cd51a1a32cc201c5150805324e00484311a76339c3f986ca800f332c00484310fe6001a5dfc009086216542cb8a8f1ab2373c4a7cbc1177d1a8e66b8d2900223302003c0091c06328c68380068583189c2ca861f0b2e1a8c2fc82c114d506be0d7894e92f712ac4bd4b01801216545788ae108722c0253cc6db067e4f1400484311af233546a38c93151e29e46cf4d5d8772240a6acc0091a8e16846e74d179a2e09341208d5c9a2f36c411f8d709353002421885951ba6339c6ac89a915aa0c6c5804d0394ee374a557cd171a7526ae4d987b3123923ce318861f055e00242188595155d048e6998cc91a0626ac479812299a326ac003433992de35d40048431036a103c6688dad270e1454006432f801210c436686d90da616543628259065e0ce268bcd171b2d34869e9840d1b71345e2068dd299c7338c68b4985801210c430f859b04b248c24b7c0111a62039c69041938c62187c8228192929f00242ca894f12de10e44c24d7383a22312671c0091c0a4e746714d619be600226a1c6310db60ecc8598a7702aa061253bca77254a4aa20c2c009086234a45478c93030a3432683cd59047635ca676c7a11e4e44bc6458d890262341a66bcd2902be3722495cd59125635ca660cd471256358234fc0090862) (ReplayFast.packedGroup 6 0x1d142c484e3299a21fc82394c716b1070616e82250bc60d4ca1b82cc81bf047c06f81c1189a2edc324828311da2e22141cc070dca2edca55889b208e180c5a190f72b7230a20e0c0df055e0a0c06f811f0316532c13b81c10a920edc31b865908c50a0e06f811f0506314432c86a72ae6226c823828d2522243c488801a851b531c58d42838316070414186e5051a19dc593428d8dca52ac451889b10b6411c14683e328d20e0c5a08a6328b24664597428d8cb20f8c59d86f71f790a0e59a94c7115a1d4c1988871295e2a6a0e0cbbd181a3aa436240df94d60a3406f811f03820a0c36986e5217e2b6c16d81430a8a23c431e82ad07c611941c18b9885b7253400d8b608507047c06f828d03820a0caea81790d0a050c2a281d103d20b6a351c15728651a16a55889b208e228c24f863d0d0a1ab4aa7468587d2210c359904e850718f44768b7a83830a34141828d03821d14362428d81be047c0c594cb21ee152413b83b703722a441468bfd0d0a1c7c44d90f50d462e9c85f8bb08d4742e42b5870f15451a161758c211796489455c8723114616f42c484e328ca10c4ad7428d81be047c0c58549076e0a3432c82dd08c7376c27182db8e8a1622146c0df023e532c13b82eb1522062c2a481bb03720edc13d86350c5a098c86783ed231e2ae40e981d5027a04dc01b828d09c615eca3581e909e608e416d86e50e36228c450885b105e26fc7218fe11e8a1a147eb80dd090a3c3c027943285b70b6c550428d8b122eb492a849f1146226c42d945321fe3a4c26c84632a6d037e3a280df14d506be62494aa81bf18f48c7811f01be0a341f18fc50d461b9485f957328d2228c44d858910b6411c27181af2b0e2cc48cc8b3c8d471964a5c889716f50a365e786c50381037e14686a30dca037c33b8b2a81bf062c06f46a38b12138c36f8b36851b30943628bce8507257c4ad801b16cd07065bf897f1302006a06fc6e52ae6228c42d85bd1136228456d86590a0e0e6431e849f16921a8c2c484e30d0612c4a32958701be024421a8439049617ac435886d10a61e5c897817f21460a340e0810300da0a0c695815f1a722bf236fc63d1cce531a36dc97312e2006c5bb46cd965e2f843188b6c823f29c408f8d7f0d990eb61d681a72a551b661e7890a8d9b1b3453546d396be25244a5801a8d9b292c51886c58c7a52ac299c8a30b12216c29946bb96c22d747348b9887032c5c5cc434f870209041a7411f823e297a353c6a90dca225c5bb411f8e8a047a351d0470b1e1bd48769453111a0f5c131952c8a9f19cc8f5934708ca4da4288897886bb0f3c2a7411f823e1a8c1ae8a708caf1a9c87d435d86ba28bc45d88bd0036284a1aec49f0c920d7450e83bd03090d761ae94ab11461624271885b0c92195a1aeca171492230445f801a85b7197416d411f8d46047c1ae8a33144e28bc37290bf0cb23f141f182dd070628a451292ad233228b21aec35d14e11a9e3ac88b30f9d0d7618386490b12138c1ae95d5295605e445191c310b6195c38789e08caf1964874435d8c92292433383e3299a311c3aa411f8d46047c5198a27145e27fc1f08656823f1a8c08f858909c61a9c1ae8a6d1162196431f885b29fa1a0a353c58909c615ac24f864914965754a558179114648e42de838f06f212c47a7900701ba5044ac88f0310723b4208fc6a3023e43ec3ac88b306ba1a8c42a811f949a047c52446a3946a293c2c484e314ea1924a5588a310b6533453746a1abae48e234fd58f0ea9195e372946913fd153e05783010a9e26c42818e9a87d70fac8dd463785ba195a099c1331c8518c61de8f948c5f0b746254627947e15a452b461f8b7a5642307c6e50dc63042306c231147517e642d840d0d05175607791b0800f001c6ab4539800e14e22e5c0071c790cb6003832c8b37001c69b4299800e0a622ccc0070b9507ce00381f2813f001c04f42a1800e0a82193c007064d0c2600383088b2f001c9444595800e274a2b0c0071381157600391a28a9f001c48344d3800e134a26ac00709a90d5600383548653001c1944541800e15022a1c007262514c6003924a89db001c88d44b7800e423a251c0070c6d125600386de870f192c3248a9686ef0b7433385070e6222c445690bd10b609ac35885610abe1824a7184ed29990dce1f1953886bb29b432c901b141d05060a089a4868b19643ab43398dca309219bc6e523e90cc6ab983770dca2baa197d52f09dd0cae312862d0d390c565a28c5517150c3e51889f714be1a9c52b430d902213ba169c3c111050b1691f925517510aa662a88fe83e329c452582a903e10b060c7872e8563254c4a8801b16c50abe4c9899500362e2a156cb67108e2d7214ac6590baa153a10fc26f183d07c652b881b147d06d61378c02835f43b49138b50833f09bc611419384de2eaa0c8cb6f09ca2d920c7c6f714ad003623d800c830f3af457a41858cce39920b6c6671d6d05563338ea480ef0ef403b40d581aa0642093c6510619049614b81f082470a74195411f9f76440c354849f0d6a551c2af40ab8dd22ab202cc059245d025e38b830e80b3183c306401b877a12da00ac48d119100462b48530801f1ba462c400d89560384a0c913109e1001e003805700a61b3436c8b0b18c606ba004c0fb092a26da003c01b001a001c00783450c4e)) (q (ReplayFast.packedGroup 6 0x479c87086f307ae0fc415682b1164a2ccc59682ef2b410ac61568381056e0bf415888990a122ffa156c2b70a0e0ab4177830311320be456f8ac32b422b12181c6bb16322c542b4884c85df0f1c1de8ac0855b141c15b82b1055a2b7c39188a310ce4a845cc8ad10c722b32158c3c7077a2b5a156c5070e1a0bdc44c86bb17321c8c93288a083ff297c5b482b70e864cfc28d8c7523ce438437983d707e22b1c6158af9078e3024366850511322c6c2e88b98817b1bfc37e8bae80b307fc63981ff184601640ff8a7080b307fc5ac81ff023e0ab402c82b109ee19bc181818b29620f3c86a83010c6a0bbc26e80bd09b24a1c24681bd02520e9c5e3833c86070ac427b86f922662f34aa5856b187644cc33780af0df20fdc09f86672a8222c445690bd04d653ac0bc81d5017e031c4548abb0ca20f4c18a827503f208341819091296d0c564bc8461006d016615681ff023e19e418a857b06621be41f082b1024e01645708a7d093e552c326826502aa15acaa6822315ee438c583405987c20e3ca7a86670df20bdc28386ed00b215ac7de8edd115e22b449d86151a4620dc6d442b18a0e0ac2198c38f0a0e44cc56594f507ee3d247f98ff102be0394703431598ea0e3c28386f90cce0f8483987d115ce0bdc7de8db323810ac65658bf4855b07fc627421f8cce0faa0ffc21f184a087c539821f04de0ab419c918f023e31d40ff82b129622f3c5fb83150c922c14590431587a602bc2838bcf093e2f3c324865106724bac5cf82fd077a1c8c44c92a311461bcc37e826318d253b446c8c5e85632d6c0578c750562062c18083cf070e2f3c5fb8abd093e0f24680856718d2273c2b742b1979e2af41e48723113641d48b38b9e83ff09bc1c794df056207fc1e8954305ea2f3c588849f0c920f1c6a587231fd6187c45141ffa9be0e3c137833916b60e1c2838bcf138e272c5888abd093e0f1c17b8d4b20ce047445188a10b7a20bc3ea85892b220c7c27185171e9a07fc258843528bd0ac65e784410e46226c83a8b1127de2e7a156cc51043f0f8c1588a4b05620ab410f8a0d0df2181c51882f72baa1ea44fb42b187c6087c15682b1023d0bbe0c591c3079e435431a8e1d017a447c35e82e88563062c177865104ee0f44a578097056e0ac4332856d21a656d45d442ef862a0bbc54e870f17510c5637c831485df1b94177831595021c3c59542ef8cce180ca9c8a9285632e8c3018b30855b0ae45dc86031689087e18a83e3055a0ac410f8b2b05b70ef46ef42b18dca2c743018b64855b2cdc62a8b7a843f1be417e86068383555c0e9419387c2281a093c1272a85047e08f81c10e4a07a4add83ad2326064c10f95cb1815087e13786db180d064e1f992ef2b76397c39282ad0326087c24f863f04de2df460c8bdd04da5304ae042adab76397c392826f055a48645ec8b79174e192458242ad855a1b4a0f4c1e9189e07a416d8a6b05720ac436d95cb0d3d0b6e392818b07e2469c9eb8dd903aa074c1758637250e0e3c5b490b305b507a60f4872505de067c8f342ef85de29ac5ce8b590e220f645e6919f18ce127c31f959685df1c940c583f1234e4f5c6ec81d503a60bac8d09287071e42cca7a82db8af609bc6678ec11e6a248434342af85ba565a0f4ca6b03d218f439282af0da61b9413785332ae50abe39282ad04de1b12156cb7b0c7a3abc45185bd217a2964141c01b009222420f4c72503160fc48d393d71bb207540e992ef05d64a1c2bd90b3199e06f41db828303d20bbc30e862d0caa0ed4364909b0a26359416e8756850709bc5d441e987e2074c85982eb0e4a09bc24f82b72ae6226c87a838f17fe0b7475987291e6a248476041c181be313c53580df179a047c8c780df0506070415782ad0a0e196424f863f1c2e1d1461d8885028616242a284e31c5607a40e88179034e06842b28f612a7617e442542ad8cb22eac1568b7d093e18fc1ee826d030a22140a1954d07722a7c287854518322bc4a8a844b08ca304c5ee858d0ada131a157c0df18e5070614180df07ee31cc8998745179a308c7aa8657093e18fc16e856d1f8e2fd492f94e703823fd42058184838312d4157863f226624f449c8b1f05ba42d437c87ad116222bc45688b50bba42f442d87db04d61fdc92494cd29d62e6427484eb03810abe8998e750c7e127c59f8b850f821be4a6382dd04da061455388b10f5a0ee446a85dd18662bda146cbb52b7a2e92141c0df231e047c0c5828318a6312c5dd8659051a2d1ca6590f707da152413182770c5e30b40dd82eb07c61bdc6be8e392a9e2e6c458428d9896531c45a87f7115e1f6c458885b217a0f8437c863f1336266431794e32b8253345f484e3090613ac14690d515f60bdc1be8351069e336c20c428d84c618b431a90e70d610a0e08f80df231e0a0c6388bc9183e0a3487b8c390cce0f8c6c3428d8a0e127c638818b16aa1be41f08acb17e6199c6c38c39203622bc3ed828d161a459446d822321c63192146c0af06020f3ca5789cf156e37946324283823e062c06f918f0506532c87b83ed0a92098c13b81b9037631cc32c82ad055e2ed41f195bd05190abe32c82ad152a4684175849f07c6195c79c8e391afa3b142b6886907221f2c78542ad97561c9c600428381be0a0c5e6428d8cb215ac8e4861906ed0a0e06f8c730c7e) (ReplayFast.packedGroup 6 0x1e7c7d78f770f2e059c12c817f01160e6c7e3928d06b6155402c43bf9c86276c4ef89e513b24a1ca5588551d0a228c09985bd096104660bc828900ca3bdc029828102323b342d681b90212058c41c94bd21663ee484f82ff13621df208cc281077e0a242e8811924b10efe06e80d71c864a1c742411982060a040ed879f0f2e046472181bb250e3ee474283bf098d04660ed879f0f2e040c1888119050205e40ec80ad012214a40de428980ca3bdc14481c91e4a12a47668157020612b40dd8e4301ba32ea294c17f07320f52264c4431f9d12b60328ef70512073c43144a980ca3bdc14481cf0372218a144c1d900ca3bdc0298e8509523c9425681b905123f742ba81d500b20d6c2044289836e390c0328ef7216606e404a8fe310c212fc0ae80d505123eba256ce8509523c9406b81d91d9a32b40ab81db0f3e1ddc94c84ad0c0e3f72256c4b500ca3bdc02985751fc60164ad784c50286180a254c0651dee069c0e588628267055c6d740658c2a12a47ee85751fc23f8c2918f4502a204cc7668101192e1e343cf81db00ca2e42099c1a1036e04cc79244a9895206dc72184a90c2a3d14072815103b61e84897852928323f3ca0d8fd71fc613242564529812212b60d08f24895318547a280e502a236646ca8ecd020214a472181db27b21e7c3d087a50eee1e348978783100220449c093bd008214141a386ff05ee20f437687ab0ff6220441684a91d0a014402c854d0a2e11ec25582b528324f0498284f1002619042f395268953511ca05808f095212b482580b08a533b3408086151e8a03946cc8d950c4e3f847f1861f293e49643cf941109924f8c9ec87770a5214bc7eb82f70dda122c3d5882d0a2e0ad411c837f1f5e05d465e860c8c4f1854271854d0b11187e0d28f248c2b15f40cd8f25020e15e47f18fe10a4601e43c7912f0f3206b476686150362390a30ac1070e7e02449c6817f2b1a0efc0d98fb88c1b3b847424607897e3f8a301d1d51fad0a2619982888bf33ee4188831b0fce38bc7bb45d19b36057c0ae815102ae3f847d78ef71d9a159e41c8109297a0d8c1ab86c30a6e12522a4c26112c914ce2998e8d200212ec7fe45338a663a2425c8e8a8a6712fc688418f831e3bf2298c223044a438c6334513844a0b6413287dc89db13fc9b644e98c922bb438d44dd81e638ea263c09502fd0eee1dd8c0e896f150c3b6446ba22a08d402c44638bbe2e4a230c8eb0f6623da226c475095622dc48c444b897e21a2216cd6910f10a4e32591b529460a4a1c0c05323190dd6450882f114616f442e85070c921b9421c923d20d21bbca32925b0a2e091c24192dc86df0f6c6da888686a3470c829884e869b06e41a0430f877a09b458286ab0d5e237c73142ef83aa37ac0e84295a0c21d4c584888683e3036c25d834c831f14942918ffc819f15b481040a9819e02a408f823514d502a60548021019f033c08f93db1ace063c7b182f11fc629cc203840d052a29aa0c7ca73070229140c786e5189255ca067c0cf01520d1c2c484f709fe13f41188a731ec607c480a8e1b078e102c2009009204255c40c6c18d18f107c61db81f0819f02a41a3857527b6359c187830706ea033c11890151ec60bbc2058401078e0ba481091c318f206840c6c12f1dad033e1838d6727b619bc06784350ab205d41b782e90ca2470c92884b7031a0d4421693410e121bc42984375860e359c9ed83d1079e0ba480c8df10ab205a41b7823105dd0dbe6fc86a50cde299478b8f110eba1c241ba430f8aea02a41fc830f06de0fe433784350ab2244c0ba89eb0cfd0c3e1fc857503720c3c1b7c23120420f8c539430f876e0fe46b3866f019e10d42ac817506de0c3c53944358932393461b43eb82d2174c2ac8a6509323932177c6a52842462a067d3db0ba6051c2fe84da81530bbc1d6823514d6479c6b3940927b615d4909866d0a360e1c36883eb05d2033c32891c3096e267c0d080a90db20de447a90091e063ffc2968a3887d70fd487043ad9496295c53990bf14bd0e46aea8c24819f033c064802f014e11aa1c3cdf11e310e0652a856b14b90dde0d081d086a714640bc920486a319bc19884ed01da188c0648cfd14c90cc633788208023113400842319482183452082310ad628e202cc11f00b21d0c8f382ef023e01640ff8743267e438453883f118762d645fa8c670eb62e72177c11f00b21d0c8f3811f00b207fc3a1933f0a36438437982ef14960fc41988bff07022cdc60b8bda866330145fd8b3517aa1d6c5bb42ef85de297c313833085df1b941eb83f105de141c1a8835317062cf41de92a086a715a45b7863116610d46177835105de215435d863116550d4642a8bb285df0bbc615433190aa28c2181c651096d0bbe5a2863117150ab63278e2d0d3902f608f80590e8602f48f381ff267e395205ec11f00b202f40ffc74318e902f605e81ff055a1d0c99f82ef1d662112177ca370ad2290a05ec1ff055a0adc3a1933f23ce162428d90e109ee13f4379846d017a0bbc4ff8a052b42280205ec3d709c6141c1c782b70e1a44fc17780bd060627b43ec8a2c86071c8c45188a10b7a5194258843513ee1f6c3ea82f706fa24ec1a88321195e1fb46d240bd909a02f2177c3c713ed0ac61e489d4817b141c3868a2d13da02f43ec42ad856e1d0c99f851b18ea))) (q (q (ReplayFast.packedGroup 6 0x52bc28084e1072a065c204421b804600a400c8c6f00e601c41c6806f05e2015410d8381135a245447c86fd07be0f1c1be82f70cc608942898f8d07a2238210dc05513762474481837d09b20b747c040298046086c1db826b005231bc1e589ad122a24bc47c837d07c909ae037807307a60bcc13595bb0702232a135c06f00e60bcc6378381135a245449788e122ce1fac85e8e9884372714011802918de01541e589ad122a24bc11283bd1f3100a6add83ee804f3e641a58fee804731bc38a800300e201bc011802900a2014c03984f70cda4cfc46991550a52146c0f081d123260e5436086f321c2129c0bc83d7004e1944251826304360b5c34c83bf05424c94980826b04fe0d3423083a3173230bc48643a38dce0e8c17c91110a9e1afa230c46111dd0d361e385ca84ff24fc6ae89aa8437234c28d86d1004e01cc8aa8071072a01d4637866d256a17fc8de805103c2014c0e881a70b29009e00184f7004600a446984a70a361b44039915500e20e5402881e100a60744294866d0e2a01bc01382e904fe128c327821b034e0d342cac07100e60e5c204454f932e14244c442db8c8a0b6a279c06f00e60bcc1c044d99366089448e43ef8796232a00cc70507de00621c0c2dd00c909ae2c6858f1345000e6f6896b0006014402b88f480330c1c8b6400384d61c94637800304de25d2001c05100ae136c135856300e201bc039874300ea2e3c2ca800309e6015402b854f1f3e090400c81e111a5006602b90310052014403a8f5b056a110c00c400380e201bc039826b0e8601d45c7805100ae136c2b1859500aa16ec26284bf1f3a136412085f513120e042c28d4f01ae0544aaa80030bc229aa2fac0570a3a15a429185f7205d16ee038806f00e609ac3a18075171e014402b84db0ac616542dd84b90bea14742b485231d4217de11a89908beb0154028805709b609ac2b1807100de01cc3a18075171e16ec25c8e6f1d460904241859513120e042c28d4f01ca054400181da8b77015c02a805109b239c42e18e9e8b2b015c02a805100a62f8c2ca84c5097239722cac05700a2014c78484bf1cb5158e392826f12c509ae4cb89c50ac609ac2ca8577070116564c790d3176509ae4cb89c50ac6118c2b484a100a2014c85f881b115a230c13581e126b607422b1c05100ae136c4b5454f80aa01442e18e7309763e8a279c05700a240dc75684bb2079136602b805120661314753449b841e3f52231c26f13050f2e33c806f00e60b741e5445d8cca3832198ca73147e15b452f422d8e0e19cc87192491552095424c8557045a13cc045917d09b203b431192f2845b08b4924849921c6095438386731552155c92384f313ae13647c2862311c646ac36385ba845b492487182550e0e19cc554926d045a14442ab8d2c852f49248718255070204ec279854e841f3a0c25d8fda83ff0bac55c806483bb0df426441cd88c62e6208bc19f1cbe1c543a191e720b6438488a86c10da21b3c08b9115033e479c33a81cd03c207fa0e6c4f727b6359c3db84350bfe0ba4328915a822f13dc6f6864f09ae45dc2fb85f52ad207741988059039a073c6b1927302de083c08b859512f20a5c532941b0ac50dbeac9871c833f29ac33a85f9033e0b741de863d0e26197413683db0c1a1c6c35586af06de221c05f87eb10b621bca66849b08b91836136865d0e26228c44d90bd10b641d435894cd243e02fc271951683d30ef48a884130d5e23743fa419f833e08d472f81e103d1181e05783050929067e33a889d0e4a067a301cee7096d17e62fc8e5f0e4a2dec1379115046a24dc0f080588bf307841f88e5f27ae4ffc9af80bd8aee02f21a6c34d0679179e5898441888219822e8c4411625172e48183bd11dd14be4448494899308bc58742db8a0e127c8e8422f845e2b5c26482db16222b7c32489f7077a3abc44d90752b762b2216dc22f05b62b5a294c18b1bb1132626487250a5229ec2978ad715f224041e88adf13ee43e4587874521a6049c57245298a5229ac2e587431621172e56f8af90e1e2c3a294c6790a521d12297cb0f077a2be42948b1115be127c32481848a531c94264c26f15dd0b6e16d8ade898f0adc38d42e185c212de1758064895b09241268680895312dc29e9212889b190c47640458c920112216c10f2405109e2d78427065902e60848149290a02e21e5c2f100c90efe34785ca87770ccc9b143179c9a2992148c16f297a20e408490b3213e14dc2cd4289a6224a62143c34b0233054494e40d1862210b205dc15f090a50ca05cc5370651028e24b84f880cb01947a2857d0af2066c0f081b1035a06cc7f08e431d9a1cfc0ad8f2502063ee472180a30f0a4d9c48d831106363ebc4f58f7704b24c0c2fc40a38ede1e6c1dd406580ca3bdc6cc8d9503b20a242e880b91e4a043c0d281a1034e390c7668fb901ba076c3d0912f01463a14434808f288e02c4148849d050e558440b80bb1fc2564436583cb149902ee2ba930911e9028e14485d101723c940d28e4301ba076c3cf880b03b2019477b80a32506494c28e80d11a92471425a8fdd010616242e98fd708ea1134a0e84c881730a242e881192716390c0db8ecd077e02ec05c831701923a1218bc2890ba204649c58e43036e3b341df80bb020606ec7dc81d900ca3bdc02980d7012a49640ed83170636) (ReplayFast.packedGroup 6 0x3849c6411b83d6007402e800f179e127c87a85a103fa167c01e82f905021bac2ce858d0e22141c87d94eb0f5605ec0be811b0a5614843b482db0a2e20c441785bd1142496c0f680e1271a27448f7411b83d6007402e800f179e43d4a75817d02f60be4375858d0e22141c3d590fb093e16840fe859f007a0a042ce811b05b6145c2418831105e16f4450925b03da03849c689d1023b1dbc3fc874d0ed212e42e08454823707ac00e800f0b3e16845e790f521f6127c2ce811b095e16f445181ed18e5046e00e848503d6003c101803d05f20e64375859d023604742318161106a20bc3eb88a1064207b42f3411b8aa220ec3fe857309ce272ca1d400f84da003a082c10502061592007c1eb0b3a003c2838ba90236226c100411b801e141c5d48645093e25fc4c0850d0a1607ac17c86eb0b1a1c4483a8873184e0f04496871b074a22840be87d512520c940ac81210f021d1c1658766801f07ac17c86eb0b1a1c4408d800f0f55046e0f5859d10ae226c08d923d0403309c0f6c3c109d1046e5e883c12305003e0f582f920ea003c5e883c102360e7a007c6f3003a1634388849f0c8a21cc2df81ed184e10e491e85db2b8e003c42f84850a42207425780e10cf612f419741ed8c8a1c442c6849f10e619540f590f505f200742ee86eb0b3a0f04274856514a6228c450817b02fa21743ea923d0b520c9418f8981183610cc0ac81210bae1e0411181ed0e8d046e1cc8f1a80bb2f3c0f5805d1542309c83388a30f8a464202ec05d1579026621c8645093e1bac1e3871b008a228c450885d0b7a20bc91e84b328ca118c1018091090603848a1405d83d61f1c1ce401d813207ac02e801d17a1026602e81eb0dd61634388849f0402141c5678439124e16d4834847110ae217c87a883329d61bbc048811b0132147c29084210f560be417d89cb2b4d026610081eb00ba141c2da84710dd6127c04c848120d2217c419846309ca15448fe883a840301740f5801d184d01760f586eb00ba2ea43228c270d360f1c38d88a310ba169c2d281fb040610dc5d483c70e36229c3fb889b20ea228c2de8c211542293c100820727de2dfa103c3d1295908061e3865112fe260416b93ef16fe09dc1e8818b21f2025c15991c316723c345ef80ad05ea0df42588d4b0822139c351405d979e07ac834885f10661bbc08d892710ae43d4a7580910872141c3758463101222842da8471093e026424080e1007219142c6871100ba099c83389d10402448c3ce820684cf41a442f88330dde046c493885721ea53ac04885070dd6118c238849f013212040708039271a1dbc3b587630f2e2744169817e80bb07ac834885f10661bbc08d892710ae43d4a7580910872141c2da8471093e1bac04c848101c200e4322858d0e220174100879d04ce4e343b78775105613bc25e84b902fe21cc21082710e99099e0f59069101222848338c72840f43d4a75849f0e2209a2100c0e1007220443b884ef016212f425c88730842099c3a741eb8b3a16343888ae312122414579849f087219145818507040e07ac493906908e20264070885710be153424090f5106653ac37784630122040c9b387810f0e1e5c408877110ea02c411c82810402088414284ef04d312f40bf826910e50a1614082390cf20b7c08f95bf1eea4ccc7b841eb95c62bcc0f588a329562c4a0f5caf30c8a10e424f885d0b7a48f4257925b048e0384241828f01260a143d881ea851f2bcc21c86450b7a496c24f84af01c2217491e82070b3a2c0c48289090b1a2bf446a84bd09de448c4128b13225e118c416882f21ea2284a6d871b051e4e32231c50708721bbc0ad8516840f2bcc87d8759114a47cc58941eb83d60a14103446187ba287a1f7c05307950f7e84993d084270e241098b5287971c2c2cd4097831609dc04b43bf8cf20e9e16e84b6808719ac27e8042874707e40294295877a0a521c6cf0705e243421aec6e70c9222e21a6c3ed20a90a5e232822d052e151209ac1510f2204d2116c46504590d2e0b4821a862b15fc2bb811e85c319e417040038006181a05ec00301790c26001846a81bf000c06f430580060d72179c00306290ab600182ac823f000c08f405980060162093c003024d02a600180a88013000c00442f180061342150c0031bcd09fe0018d6e84d7000c65b40978006025a112c0030fc5086e00189568167000c059421180060e9a0cfc0030611065e0018210822b000c2a9408b8006239203bc003137901d6001830480e7000c2e44071800643f2037c0031361014e00189a080a3000c08a40378006261a011c003006d006604580038032008c001805103c22312028c05100a635ca02bc6652b69000e001805700a615d42a2401980460064001857d00a2014c0e888d7118642fc46340559c363d8a011c19b11a6062c49b935f02f20f5c00c800300ae014c02a85750a8a00a4011405587ae26741de8c5b0d521adc8e940298dee21da011c0771315006600c846300de006401187430006014c2c38c6f11a61cdc0cf85fb0ac609bc49b8ee712fa0ef401489ad0f662452014c63d061e265a011c05300a20064001858719ba09bc461401980de015403989cd18de008c014801905e2086c1e7807109e626ec4d6891511c208941e482d91f0501c6011802904360f3c037807305e20064001807100ea)) (q (ReplayFast.packedGroup 6 0x56412c83470b26163c0588d5f044e1ee408d8cd3007601846dd835b1b6e01340058dc700b6520c6e1848f1372101c6934159868e164c2c780b11abe089c3dd87af00c236ec0b081670016371c2c68d45182a0a040ac8481090a370c6e6807304c235dc19a828b192105661a385930b1e02c46af82270f761ebc2c68d45182a05841ab811b06861efc42987bd19a600ec0308dbb02ce013402d876101a608946e685e905c611646bb411b82c202c46af83470b26163c2c6810921664be41888d4504764b12030c1610162357c0308cd30212056411d92f91a8901860058dc708fa05841ad8db70162357c1a3805b0b26163c28a811b100e1fc43de878b044e08f41648d77196203b4a40806082c302c46af800b1b8e0d1c2c9858f1b3a08fc11387bb1002058466981bf1b7607ae23e811a837f36740588d5f047e0d1c2c9858f044e1eec3d7816119a605ec6a28e250016371c3df8853023a37340bec4930b5e51cc01a844482f7164c2c68319041505860058dc71b3a0d1c2c9858f0162357c11f82270f7e214c08e8dcd18ee05646dd90b309262d4c213825b0b5e4dfa0acc3470b26163c0588d5f044e1ee4026800b1b8e016c01f847d0ea206b40db8d2702a70374648411d8b1e163412684850bd5046e2c8858d0a2a10fa058c3691b6e0d7c6ce84051a4e019e2bf8dd0801705a400580b11abe0d7c6ce8067049a14dca0f8dcc8163002c63b823f047609040588d9d1a8a373438585370a760d5c24c8326816308fc1208d9d28423732005c00b0236349c1a385930b1e02c46af82270f721e7c0b4805b0b8a50b46e1400b82360d1c2c9858f0162357c11387bf102a002c2c8851d028614ec6e58dbf2886115c6e184b5098a32c406585d50379046e1a385930b1e02c46af82270f7e20542c8811b0a3a050c29d8dcb1b7e510c22b8dc3096a131489f8cb082370d1c2c9858f0162357c11387bb009a002c669803b0b22068c68581030e96023404a930d196102c60588d270b0a3742087c251006d041629d8dbf009e016c02f8479287102c61b48db706be10146ce407d81ca038c6e18d7704a2086a033cc77047e09341228d5f1b9a35141b3836d0a5d01869668d0a80bf16442c7851d0a7636fc23c8452802b08f41208d7701663732005c00b00c2349c63b81e10521002e02f8d9d02d231dc11c8249047e09341228d771abe37346a2821b06ce0db4859842709320cb46e18dbb0032325429b80f319620054648800b1b7d0186859805f1b3a0d1c2c9858f00c21ee41138d5f06d210146db406180be2d4c6ce816900b61e7c2078d7704ae086c2e28dc280bf05a402d8c770ace0d7c0a190b31abe0c741c48333009a4f6c6dd87df1a8a5084a16803f047607846e1807d1a4d016e2c9858f00ce016c693815702ba05446698d9d19e201841a3835f2166357c961805e80c3016c693815119e2055c669815d1b3a057c6e3814d18ee02e202dc05b00c201a4678814f032a334a034c1bf0859018602d806100d2164468580b11b3a05840ac81531b8e334c67888391ada372c0e1851d0a7632c46df84c5051102c60d68cd3029e33c40ad8dc700b631dc05880af03c212a2058c05b071d017e2c9858d00bd016e02d8dc702b602c202fc3110666017a02dc05b19e2053c058c1ad19a502b60d48c9080bf082c6a2405b83c20d1c02f805b00ce164c2c8858f015a32c405880ff021e04246858cd3012a05643a58d9d0f760d7c1138d5e81630d1c0348067029a31dc2c985910b1e4d54984909f0a3a14dc6df859b08a6204c3de8227016102b60348067029a31dc2c8858f01d617f49aa9309213e147429b8dbf0b36114c40987bd015a02c66af835f1b3a42cc0ac8cd2815b164c2c78227068e0324015876c8127041c643405d8882174200ec3db2ae9003e02e800f01262dfc00e834d149d00760498ba9001e2dfc02e801d03d62ce417b8c270c8a127c4c086eb078e0df46a5922d1146228444d88a70b7a1f5487a87f7063e3ac408281fb040612cc257848301c202b4610867d2b36106a056c0ad04ee19448a5409983c20162049cc7303d61bac5e7801d00ba024c0588a870502272c04c40b187a209dc21c8645093e141c2ee86eb0b1a1c44418882d105e21742de94ed21ea228491e925b0c3a1944a7581fb015a05e415591c326060bd436883070f5642a42eb80b10bbe1bf45ab40b1a95631aa049cbcf03d601740078ba1003a250414089450131003e00e81eb0dd6003c2cf811b1136024c98e8bd08127046c44d882d102e007400785a103d6080c2cf803d05f2017414086eb0b3a127c0f68c270a0e496c37784630a2e12bc070831b090a27443af912f271a02c404984c28237007400785a103d607f42cf803d00ba0a042ce90f5179e127c08d8981023a309c1e081ed0a4e42e4451817b02fa142c103411d823626040f5801d00ba003c5e790750b4207f42cf803d05f20a04375859d0b1a1c44100811d0f56142c286855b184e127c17c83c103da0e944518273040f16f43a684af09661dbc07080b0823b260424f90f50d6a309c0f68565114605ec0be85bd095e12cc24180e1023a4e32100c11b130207ac00e805d001e2f3c24f90f50b4207f42cf803d05f20a04375859d0b1a1c442848c270f5607b4295856511461da40bd817d0b7a1d3425784b30ede) (q (ReplayFast.packedGroup 6 0x12ec2284063802a349c3f8878b100e1ed40058cf100c6038c06e80e51aee32446e1800900823674188817b13923512047c00b293e33c201bc0151a4e1fc43c5800b19e200dc66981010a2a526a024c0dd033a324201bc7ff002a349c01b8d0b002a349c40087a1001633c40ce8933192100de3c6800b19e2168c6e540158ffe00fc02480151b8e145401b8cd2802b201c3de806910061dbc3f887ff007e002c678804b00b6164c2c885831b86028c06980f701d603c40368d771962324400a8249048602d40478d5f1b3a351414087470776040466940a38b06370c0b988070f7a01a43ff880b007e002c6788071010336fca028dca80e31fc4403800b19e2012c02d858f0b1a122c3ef823900da036c0738cb11aee358c2c58dcc80d3002c678858f08fa11ec23f84731b8e370c6e68dbf02e603e405182f1178e357c6ce8d811a8901263f8878b001633c402492d519a501263ff803f006f002c678804b0b2616440d481951922342c04881070e8d002e0058cd3035a01c2005c00b00e201a468580371b7600fc2c98591020602040e18cb1009202543a387ff03d615e46e34081801601c40348d0b020600dc6dd805b0b1e49c428e8081101a369c6df853b1b8e145496f81ea8103002c03880691a16040c01b8dbb007e164c2c8880103d6371c29d8dbf009e1d2c04881b1192101c605880678aee3742030cdc3008f16046e8403d81ae3bea01bc06700c2342c00580471072334c01b8d771a4e00f43c3891f081e0c441c78d9c807b011c01e8dc30016164440780712426147429d8dcb288636fa038c80f0016011c693803d1b8600dc6bb85910b1e371c240941b1b7e103c2298d9d0a3a4d22030c00b008e01a49f080711b8d011e01b8d770016011c03481cb00c1011e0238dca80c303fc69340479a16011c02fd41b1b7d011e01e8dc3008e371c24080371aee039c00585910972147c1448cb103860162023c0371aee002c63b8169020a349c0238d0b00be334c05c811a808f00dc6bb800b11160724023405f820a349c01b8d7700be0254087405f82060414693803b007a370c02d85930b2217143cf8747009e018201ec0371aee002c01e8dc700be349c065808080bf00f46e3800b00be0206040876c80bf519c6df80371aee038c01e8dc702d2002c02d81db0f3e202c6e5805f0292020601993d480bf05a42c8858f0a3a017c22b8dcd098a05146588d5f04aa294201ec48f006e35dc06c8d27010202ec01e80ef02ce046a077c00b1072006483580f5037902ee01d803919a632440b180f5003100f601e8dcd090a00dc6bb824b0102036469380e3091e05846df8423022204e400c80ef1962012405d411180b650f46588049286500f606c8d27006e35dc0058c77029604446af811d1b7e00f40b08249048636746a281ef0f121ae40f9403d98ee163c01d803d135e05646698d450b9a00d4213947282c3013c071805b0b22163c3a8880b08a6147c6e54159807a4b3c6a2411d8846133c2d5811c829700dc6bb800b18ee11dc6df8423099e16ac08e81451abd0476a1585cf03ea132c2514081806e35dc06c8d27023a02020a2c2bd057e36dc0e78cb0823b04446af82530237103c6ce4111857e043e65881cf01ff101c6db40818472021404080d91a4e123c01b8d770016164c2c8906b028a052c41c8d0b005603fc0888cd3021e00ec6ce822512ce37346af8485009a03245a78cb1012a1d1a06cc48f006e35dc005805b0b2616440b289b900d203e411c8d0b020a49c49018839005603fc0888cd30076043c6ce822512ce37346af8485009a032465880d9012a22aa087c02b0472043c6e680a31abe0afc0648cb0821f334c015851d091e31dc2c8858f090a0474435886d10161ebc229817b1b7e35142248560820b00dc6bb80cb838a070c023cdb7058632c201bc00b0b26163c01b848f01f6011c6ce80cb1a4e05944dc807319f208e412b8dcd1abe35142c18dc7023a21ac43687b90f5e089c0bd834919a636dc0e28838819700dc0238d9d0016043c6b68cd3020a371c1a580a10472095c68580cb1a89043e01b810f020a371a087c169069601cc11c82571b9a05646a2404784ba011a082c1d9001601c62a68058806f00dc03880b180160162038c0371a4e02c46ce8dc302d212440828dcd04be358c0388cb101e632442ac85910a3a14ec6e58dbf19be1dfca21410582d20394005805b0b2616441268483021e351412b8019192a03cc6588c91009200e497d808f020a1d1c07f8148821f0934005803d020a02846b68d0b19a6032e0c0817a806f02c46ce800b0236371c24880b3006e043c6e68da104ae357c6a28159242607140e180cb1b6d056601e858f0b1a017c082858b1025046e07b8165016236746e1805b0902046c67c80191abe08e412f8257009a37346a2811d007a214c428806d0676036c64881ab1961046e2c88493090e37346df811d10d6202ca3f8dca8163002c0b394e680c3174c6df400b8162357c0b0816706b636dc0308dbb001608e4120823d1b9a35dc03880ed01970b24658400b8236334c01d80611b7605840b380b11abe01340058dc7068e016c2c985910b1e089c3df87b90f7a20540ac8259037e35dc0238dc309024bec3b08c9101a6039406d88051a4e32c46df81c3019612d42284047891e03ec02341bf82c2) (ReplayFast.packedGroup 6 0x53c6ea80090af23d44010802727b2076c3cf87a10f1a1e0c43c93bd0082147428286ed05ee0dfc9a68fef0fa6508418f8247202d009e2bc8f5100420014782800b1da6053c01d804b2866009c2ba9010804f15e47a88021000a3c140058ed3029e11d4241900f202e076c3cf878d10f24ef428e8026801706b400580330a3a40540028f050a5a0ec48074027868e001478294212116009a019c0051e0a3d44010941103423caa005c0051e0a3d447288059004200da002c0052026174c01a8f510042001480981690072016c807804f00be404423a800b1ada02840a480611da63cac01981db260a00ec6ff879f0f4a50cc748880b1022526411c84ef201a107c25584511c96178c65e8499202d002e8078475009e00d47a8802102d200e402d8559284612648069017007e107c024943302ba055c7f78ed306be04242d68f99001606dc97c85c31c9616e478a84ab1781012612682410091017e002901302d200e4a1640499fde0d7c7cc402181ca017c80840058072016c01a8f51202a15340af858900b2047c02f84ff09fa13dc010806b026e076c23680190f4a403c11c84770a3e001201cc0351ea200e4769815700c6162429d900f2022147402d80351ea217143cf880b288a504c806841d293100e60319011006a162429d900f08ea013c29b853d1ea203946eb810905220ca485981b702863fbc1968e4b00c23de401c804880c700d47a8805f0aea404c02c811f02be050c385813b09fa13dc03b933b0472403401f847d227e044ca19406182d200d47a88dd702ba055c7f780b91da5017e07180dd01ae3ee4725805f1d21016e0338575006a3d4425a806700c6016c030851d2026016408f870b09fa4cec806953b08fa3272030c4b5006a40540308021028e15d40199011280e12e4807402180b2047c010823080c300d425a901500c2072474884bf098a4044807848908da15d4035c059023e04dc115807680c300d47a8805b1da612d480a8f2b0206019c03193d90aea54ec0de91d500c2403c2628e9080cf00d480a90110b1212e42e9900e80c7037406b8e4b27423a4202dc05b096a00d40318059202a050cadd856e80c742cc02d8163006a40546eb85d3201e12e426290111d22073c528867f071202e202dcdd7297a12d480a805b202244fc74884c5201e14fc031405ba97a00d480a84e30972403c29d8588806b06b47698579202615f48088481006a14740cd8f2b0206331ca9d81e10362392c2be901101c2040c02d879b0122019c0bf405ba02a15f4808857920261204a0d900f0972013c0ad803b02ca1fe43c28763283a4d9c02d844306224e62033c579202600d428e857d2836019c1cc926f222a01ac80583dd14e501ae01a911507f1019e808900f02b6120474881f1108100d62be857920260784a5e8ed302b600ec938935503463cac80a9011090201ac0898e91012a036c25f80c10ef61d8c11c803525160d7c033900a80d707849aa927101d617f201acfef047e0924126824500b63e647dc90171ef200d48064063a97a018c41c406985020b8202dcfef048a016c7bc406785923e62031c3cb2165018604d80e90192078402f928701d2026c06695810aea047a02fd2871bae0a6c15384d32741016e7f78dd7047e09241268f991f72166480b4049848a50ca023c19b1e5500d6444843104ae375c07b80b32026011c769953b006a3fbc0b88549201e01242a18f050a4a03441cb404986c21ae2023c88904ae375c0869326806b02cc1bd802b006610c412b827f2a764d8c14f80350afa404201ace4b03de08742ce9363050202da00ac16b0031002ea3e85d91ad900260338dc7008e002c678803519a604040048dbb00f21e54a0d801508ee36fa01ac0670069011e0058cf10a46372a00ac0091b76002c6788815002900de1a38134802b017c2c8858f0a4a114a004c0151b8e00240f58cd3006b002c67881a11a1606b46938059068e06dc0a993e2802b018400485910b1a11ec21e84ab192200540d28d0a802b00242c8858d08f610f400a8cd3095632440d88d2701ca00d46ce800b19e249649f1837f056900d62c8858d001211ec21e84ab192200d40d88d26806b16442c6800908f610f42558c91002a334c01f80e502ea002c678804b00b6069468580350f06247c18881db0f3e1e8c3c68763023208e41a38392806b012c3c7875f023208e49474015801216442c680151b9a11fc21e8047006d0056030858d0b22002400a8035087900de6e18035895606dc648401582de164c2c6806b08f611cc6e18dbf00e635dc00a8d2700d203e43dd8bc70f5e3514104828b015900560b780731aee00546588c9b023500560b780731aee126400a84f90069005600a8035857e357a00ac5cf002a13ec1634015a8ee00d47754009801211ec6e1847d0aea371a004c0151a4e1ffc3c6800b19e200dc6e3806319a605bc03680e301ca01f40248d771b86357c6858009050e3672036c06319a600fc3f880371b8e002c678804b00b601b411c80711aee09241218d9d1a8a0ccc80c4071801633c4025805b0fe200fc0368239006e371c0318cd302de1ffc405821b1b8601c465880ed0fbe0202038c0371b8e018c669816f10061dbc3ff880b007e023c6df807101e6137c648408f8b22163c0514063802a349c01b8dc710021e84031808e8147))))) (q (q (q (ReplayFast.packedGroup 6 0x5c730817f039e0f7479c40919e263cfc04980bd036e024471440bd89023ae41528f0f0a2a30240908cc70f0e15a41864093828632a466781cf037606dc79c90f91e6e3ae41cd851518122dd42b58b7e804b014c0f0809f019201641a380bd03a2009476d8f411e863c4c79f84810125009633c80cb01a2036466781b7004903669f181351e46148c790402581ca2b4c7e480251d8d0346a0d80d1199e4e8406bc66f1f0a378a068d3e3026a3c8c2968f1c81973bd47788ef301ca12040af81db0f4a204427884ef096a12e49d08eef283633da05ec6790342069c0d2818b0876333c05e80d1062229dc14082ab1c3e05f406b81db0f3e1e843c6912f01963bc471193c11dd9032e09a93bd0195035e7a08edb1d72009479d40d1999e10ec0688edb025e3ae2068c1db0f4a20440688ef51de23bcc24084f109de33dc25c941b1ddd0346097813501973b242918eca817b3edc79b8fb51dd2148c09a409181220032029c09d00a602f452f40c98aee019205ec06514e2292c37295b320ae295a029c05300c902ee72084ab1f99014e029809d0afe15dc02c8297128629c41f18a3114d2171c52540538a3a0274032857f0af615dc02c870b066236447ed8fdf0902297c0298e93175a54cc19c864910aa4d44281850d0796151c66390b31d95014e0298a70803f126c73e801e813f0c54032409d80ce0192008c6fb002100de33c82ea806b19e401b80350e8900de01b84c914e202741e780051496297c1e489e3295e575c518409d806a29cc32c8037099229c450f8e0d077a278c01cc3d3000900de01b8a5f14e2287ca27889b20ea411c01a8a73190228341e086e70c7a559c52b8461007243bc4e1829714d100de5388679078e00141e88602806b297c03380bb017a28fc04e8035006e0764538809f0192287c83b80c18dca292a05dca5f00ce19e425080cb023e08d4525889d0a0e18b4538863d0dca02ec38c817926a502ee28391e714d2163c388863d0dca1c6445188a1217a17940608a1f141a207c05d40cb94be019c0ec8a710c7a027c064830f143d032633c873d2a56180c1eb8a0d295e1054264409f8332065400283c9077a0f1c4f18a1f0992525c04f40c1919a31ec1418a1e817b28fc88a8a568177499426440b98d4a29aa05bc55d03a102d654f83bd07922a12059d5051cf101060208efd1dfe147c77c409f860246b204acb4927f23042041c3e3012901be14b8465045a554426d8545261e0162028c6890d22128a010c02100a237c418080151e0e0ecc85086a51bf202bc38b81a1067e508429c8a65183a50240568dbd239901460288301016602bc01081a1295e0ecc041957927b64cfc03781150a7a0744a704083860202cc939405186020cfc0598015015e020c336887d013e0e5497295070ca61944028869d210a17fa04fc301067e02cca5795070729020e1808343010613740de408386020d0c19f80b3002a02bc04f94fb2142541c174812501064d041ca824f022a53542c4409f802a162448b8301013e43dc38b80af002a1d946878539002a362a04fc301067e1d941d5837b01660054188802102ea0e540fb834710ca136c118818c81130d54a0440218b12005618085750042005407d80b301120cfc27e809e811304a403b4015804200542bd8089016a4344850840909fe13f405683fa816b15ec01084090aea125c27f809f815a0162010c57b060213f413580b3016e0ecc868838d1a4900562bd830128aa435405a90d1092e008407c838d235a005419e4021a1aa02d42bd90d104ee18b43129455092e1c5c0c5932b004253e4108809f0379005612d801481131d0c28d80890aea1c1402c40898a361c1418091ad032a04a41d99303016a0ebca578625071a43440448d2504d5014618080af0606014410691df03f102260448497091e48c4853833c816f06544928259067d02d618080fb016655e2011c27d004502ce12e86bc80430c0419e83ed07e2550c01081c7081202c612b92728043062c86a827b04fa18d43168625121604a418083f107da550c47e833d015e1c5c05982eb24d6364c058869d0b5e074401181490a820082059c1e1081102c607d9344815b0e241c580188147396411291fe81430f1c002409b8542531204bce21063238c204ac3db144501f60d8807d04ee55643a28ee700c902061e38745000901f613b80810da20ecc0cd807c811f0f1c264407da92e01f45e1940900b101f60408d5500fa1cd420440819aaa019c39c407da9e647ea03cc65107bd01c615092b4806300ac018870b028101b64f389df0ad62772035c6f70a12206444d871f0c0a18248e440678e860c52031c1e1023d01862ba857d023d017e146805b180243ec3ac88b30dc1016e24f86672391014e518885517e1013e1ea8a77000901261e88096808f0b740f44041825a063a01dc3e1069d00e61de8732806f045c5064035813a0c22019c57f0179001e36b8006804f31840078c528043014c217400ba26631ca004c49909f10016002803500423d42002c00920260014782800b1da6053c0138033201e11dc01b883f0aa100de0058ed3000a3c140a787a3006a076c7a84035808e00248098033201e11dc0028f0501264052019c02700160024019941b2a7500ce0028f0500164b1c7694027801200147284009800a3c140058ed30202) (ReplayFast.packedGroup 6 0x78408b83f323ce016411b8b990a9a29ac99f8d5300222db45c08e33163500461de8b6f00220342072c04107ea1c140338739077a038c3368a1c81c719e407180e5011e0ef432e82dd255a177472c806723ce0732072c3bd0741038e03383a681c3073ca8f406b8ad601aa049c3bd0cce024c44b889b0d521c7206cc4f700dd035e886887081ab19a445683c10c8e443483240a18056433c0a44035806a13240658679062a467c1e880a0806b032ca57818b0069032e33c80ca817b02f461e80d101662e0c61d87e50c922eca068c0b317060ef461d40bd80ce02cc5c18c3b077a001405e83d3154a295c0688b3d00d2455453540d181662e0c61d82fd07b2432c5ff40bd81662e0c61d83bd23ce30d452b95bb167a061c1f240b3816630f43338a5718760f8c05e94b128aa2a9474a8bff0dca54e205ec0b3187a30ec52b84c9017a0d345528c2b0e1e2eca05ec0b3187a30ec1f186671d2a0d745d940b380820fc452b409384da0fa4333872c8083019c8708a6b00ce542411a80630069004e03391e700ce14a401a80670a52299c049801f00ce416c2948a3d14ba004c52a856907a228bc39d90c10c26282a009c041003e019c294801305d60f4400283c7006a297490c8a2f060a27d2020c0670a5229c200fc0bd07e21c0c033801f015229c200fc01f017a0fc4382870324e202cc38080d109ee13f42c1846d00820f3c00a4041871e0de402040d18336079c00f80670da2470c06481b3076503267838f6f0655007e0cd80bd07e2019c36891c3003d017e02f8a0c817b1c1406a80bd071e53e4a7d911e817b1c1438080d520f61b4406480bb017a019c068925105d600841bc8ff51d1e0b247c940d180ce034206ac06701aa01ec068c0d10e79035603386d1019202ec05e87050e0248446e240d18332483a02fc05f13c5032e18a860280430f3c01040c980ce4ffa05ed1f1237e0ed2059c0b30177062c0338dd881671c0c52b409fa34212da04ec39907ba4baa049c2eb002502461de8a1e80fb4cfc53581e1006901c6116805880bf29c41e4805f24c6292a02fc8a3113642f48238e99216a29a4539806723cd004e0098a71267e019c52b8a4b146252ac45091e72202017c5348705143e48dc17e8a0c80bf29c403380651496017c16c8a3f2b02278a02fca310c924cfc52b85050dca019c43e8a0d0e1a12748f38a691a02393c4f184c9079a01f40104057a9ea2da402b8b9480a71b9c17c910880a3140c1e54003800614440cb4023a416008c1da404d8ce2019c44e403f8cd600642f98070807b19e418a40259e063d3c9f18f28803f0bac3e68064802f09bc0338c24802700d45354007800e15ec03240078192009402981e1013e19e404e858900b2050c00381a1034e06940e581c9199e005c009941b09b6007c749803d1e863cdc7148e6117ca0f2406a403da6962f9401f803d1c6e100471c403f9cee100473c403d889603541e48ec2802f345479f401380263d0c7148e61281e3cea009d295002620ac3d381db02be055c764401389de13c405980bb097e100473b400780a600940f08059013e19e404880132836005c0af80071e3e18042e284810f4a00f44088e2709e1001e029802503c201640a1813d00264974048809f0cf2506c00b8137000e36347e4803f0b3604ac7638515080624840498e7e807f0dac1b18cc2800f014c01281e100b2050c09e801324ba024404f86792836005c0af81370b12039424081db0f421e94897881109de12d401e803f039e013402f80070e1211ba003c4b5028604f492e859b038202f423392e10852173c02883710752001a05ec143027a49742cd81c11c3a1b74a65800707aa1944aae9097049d017e1af83630b364e649fe915308d901366c181311919001e09b814306e2001c0e083d505024e2c71c84051c6900fe072867903b61e9440884ef096a04dc0a180fd03aa0d6c1b4803f25c208ac4b2403f81ca25544b09433007e3b7a01ec0e50cf2076c3d2881109de12d4a0d8137028606ec0db93a103aa0d6c1b5836506d2389401e8961007e39ec25f8fcc807f03940ed87a5007e50cc085804d1cd900f6246846725c210aca78822b0de2006424a8e19254e35ea00bcfdf1fb22b4c7e58f21252a00f427784f1097e12ac7408e3f039e06ec00b8fc0807b2094415912f0f4e04c40ed8e3f02ae06dc76440138122014c0f08025013e19e405e80131fbe3f647908fd3097211d4277882310561ddc3d38ee303b63a040ab81cf1d923f040dc801788023ed2009c05303c2009402c8091017a050c04f85890cf202740af81db0f3e1e943cb881100263f6c7918fd5090213bc278820f039e3f0c00b818307ba3aa200bd5b3096a434c02f401380a607840128091017a057c0ed87a51022027c33c80131e3e3c7424084b909dd004e029815f03b61e94408879f004a078402c8143013e19e404e8013090213bc25a856e80271ddc029802503c201640a18589013a3f4423b803d0a3e39fc0da81cf1f7e0f743cb880b030615b42278013002e05fa05ec0e51952024e66781cf03763452048c053004a078402c81430b12027c33c809d1e863d0479f8f130902024479d941b1e7a12e428f81b5012613bc6548ccf039e06ec79c90f91e6e0e6c06b8b6a8127506c79e8f3f1e86209c41187f90eee1e5ca3f8ee30026)) (q (ReplayFast.packedGroup 6 0x1a7453540af870a1322050c4f703160caca648008804352c486a802103be032204cc01129e90236337843480931944024404787b6011a043c01119050216033905a80ff01041f9809880e7196487688b110b642f4167860b059a02fca688ebe80af1bdc05e402d815e29c2015c0731d69009ea3581d48013062c0f080590aea15dc0108529004e0f5c00481270cde038465a81d1018a4a1c02c85750cde15dc21a838f005a1564156851d00de00aca6f94f51d66391caa08c57066d00ae7a782ed005500b602c85750cde15dc21a838f010a155c0b795071bf2001c3528f1714ca08843ae84471b4600347819003056a3fda006d4df29ea2da475990bf030d00260f080590aea15dc0138021071e062c33c80572742073c0048087010a01fc0b780cd037a00bc016808d07a2110c858821924e600340034057871e074485985d311ea2e5479490091e9e3b4480181331d1d00260f080590aea15dc01383d7004214a40c593a1039e028428e8009019a034c1c7802b29be377402b8eb280573ca47a794111e0500260f08059031615dc2ba8027274202842aa81cf00420e3c33c802f005a00ac04680c30886537400c81bd04720f4405880070d4a002476c800d9b463614207800c8163110c684838f2152358c058950b08d233ec65f8da319b20bb4a1940a18042359c9ed8559019a37c401582e929ba0f440de402783c2062c0ea81d302d2009c9ed83eb01420332013c1e10042062c82a81d5250e07040e98169241614a409f853d0a6e037401386c9076a4b2c78340278e2e009c24a40dd8cde031c17940278aaa0e3c03d9287071e19e409180ed1ac633d40669449011a53640138c57001a537c5b4884717290036724800d1fed009e1c794f5004e0f8c7fa402587b60f8c5d0402398e600440118025157a0f44028c0330009009601194df05020092011cc732502004453994cb069a098c028933501960a4c8da8a6b114200942648c73069a01441028c5f03f64a041bd83130c9e0c1c639870d03160fb487b80bd18a214243e48c690bde1c249b0944d0b6e04f42118022804b31cc02880e314e631440c594cb0c6a56cc63980512502407c0089335236a229c3fb841b01ba076413288a301c60d1c0658a6b0c960194a8391071b66009446f8bf718ea13dc2e98a6481c731cc9408b5b29be436a054c1b3015102be05783ac80bf019c43e8011000a0f4402f40df8c92004472b87208167004400240af94e600a652580df005202bc0088725247e130444d8a0121ea411c46783e114c21be47de8a1513de18443d494da815f00440c98a07181228ec37c86e50cca02cc8ed402981be004439280e70052064c50380af181222b437287532bb646d4a4a8a1913be049c52e402981ce037c00880e50052280c0718a8880531bd4008802881cf0364030806e81cb037c00887251412291c53086e513e6576c5cc86a11459037e00880e7052e0394523923f1136411c04980df1731039e52f8011098228fa072c01107c643b4071c8ad0ea60b1206fcb4b2a9d02ce3248a2a815f296c5448a06812b43dc424406da8361c2c2a284910a95014602887e9008607fc028c04300ce180a021c05100862af45558a9d13c642fc05e90f701262a2a028ca8100862af437c80112a9e22b43a9923f1539010e4f1811700ce4cfc8aa897723ce2a045458a99154a1d6c5584029989248fa00fc3f3008100461e480291556010c1e48029003e1fa402183c90052007c1e38a7f002207fc01081e113cd010e01480110792010c0c589e28087010c1e4802915021be40288a9923ba2a72021c02900220edc87c830700860eca028c011076e014418383b3076e004487c80290087010c1e48011076e43e41f18725005202bc08a806d11260b047dd8ba880a31c9401480110e2e0f1c1e484c9015e0c0440f92390c6a07840658a6b153a13dc85f8a6500b214e40594029878e13240088029215a037a014c011076e00a487c8a5e805300a400883b701be1c9487c835102f20f1c4f695d513e100a600883b701be1c9487c835102f20f8c38b8653005228c4aea809500a2290a06fc011003e314485794af02f20e445e7401f8022007c28d8012814702bc1aa83590745023e27a95b081070b9c8934043878e0ac2008c3bd00862d94008864917162dec16a8b6e80230ef4008804300f32e2c5cf856d16dd010e1de8011173e0ef40418b650c920e845bd8079008643c45cc8b8b011e02bc1db90bf017a438c2328297045a426c8e54079877a4a145b28011011e085c03c409183c201c614b8070808702440f092850022023c1de8b65008615dc02c82ff237a01e61d0917517162e7c49a893116f62e4c85f8374808702440f083b70812037c1de8083250a0044047804307ee028a021c2e50ca2244c5a98e2500ee0a8414f95a30086122c24c8555173201e418b856f1be9037e04881e101064a14008808f076e0c5406f840901ca038c7fa40e5876e0c54204801101064a14047840b1eaa038e96c925f296615641098e2502864e941bb40a39fea102c7aa408387fa0ffc20083d7250a004404783bd076e0e8404181e107c631445bf826f00ca3d3c5b291752baa228c45081790b7a20bc0ea81d3015603b40b380a28107004404140a381462e5a068c3f500810046071808f077a0edc020806701ca) (ReplayFast.packedGroup 6 0xc44027401d8022310c321801c80e3359c2c1858504d600040464047800202240238c7280cb015c05e8c4f16b215ac10f4063800202246394047804200f602b80bd189e15acaa4403b8c4218a4058403581a6013a00fc0e5250e480408c4001800200a2009c4c907722e72000c013003e0004639401f808e004c01a801f015e000462780211c2e02f200fc03b05ba011c0578001007a2b645c681e107c6018c5b8807100422e6400f863f0dea1eb2031c56d0cae008201ec03b0992018c1ee80010076011c009803d00ca313ca5980cf17e9019602382dd00ca0f4c0f0851d04260bfc0a181252b3207440d08189012e02d4051406383c2196416e8047015e00040388021007a007c03280631052042c72c8c5c8077000401d8c4e80970be41dc816c8077012c023803b069a000404fcb9d05f20ee40b6856d17e9012e0578507008e00ec1a680130002008431f849f1c2e027c012804a813f2e141dc826d2661012e0f0807100961bd487688ad1c2a2e72025cb990772061201dc03b00022d6201dc65905ba02bca6383e106fa0bdc82488af116a3b743ea87f700960c8c20c803b0041011e01e8001013d00d6023803481a3184430c82f907720f746f7839e81972f945fc8c3f0ad23142057cc230003000432d801100420b742728dda800300dc0008c5105720f8c008924f114e1fdc451885b0cb218f48ed895d0dee15c43fe82dd299a56dc3cf841302ba1712000c001007a03cc0594047a962032a000c0af006e2e7c16e865d002218f4136829507b6011c3e587f5110212b48b882d1082e1a0c34080db02ba120c0ed94330f3e00043a440af819600f41c083e301660a8c16b83d3002219640f0863d00421c7c1a28ddb1146229c2418ceb0b7a42f442d87f714b245c42098417095a02bca194073a1ee0092010c037179e01cc0144015802a0082039c0d101c622b43a98049175201cc5e686e523ca010a071c0d10cce406caa786f7176643dc595407387c62ea40398029179a1b9407680e281e70f441df40ed979a1b94068856b0ada2ecca34838321ee2ca40488b2281c703445e68011292a54f459386f721ee2eca039cbcd0dca01ca068cb6501262f3205ac14319d100de0098088800f29dc01490f9000e00dc004400794ee00a487c800905ba001a04bc341053a0cfa03fc63304f209d41f7407d860e1092033c01100d5018604b8e48809b02d400240419972307405c401f8bba39646a6401b81da3e82009c02900fe045c32e801f00ce2554020801300fa013403080d1032213944ac801a81a3032c00880b31bb60f4c1c78caa809b2dbc4b4801a8083313c0099193179a127c31f8029009a319c0098b9d0082007c1eb82af16b10136014804d00ff08d403f40c1856e1c72044c0e30e2a010403380fd005203fc09383f3022e1b0436886cf0e02078403f8d530aea4f6c6b38089023a0ba406980b10aba4ddca0f91bd02d205bc00680b70a6606940d380871fda3a1c7f48ecf1e8e112c72240a985320f52053c1e10051020617480f727b61622039c01112b9014605384cd28d5012602494b10051012601a91a7005100d613b80a900e600d41e88050806b00d46278c230a0e02ec5ac8acb17ea0124014407398e60f4413b80a900a30044028403587a2004c264808104ee02a40608c4f179a2d6406885dd01e615ac2b68029017a2fd482a853124920f5c01a807318cd03ce37c8c4f0cb203ca068cb5901821be45e6863f01a200a2079d0d71845034682a83d7006a1eb2060c01318e502ee13b80a9a99600a2042c62b0222026ca81402d805a2e1200ac3cf0029017e0e98028805b15ac5c640298052287c538802d0026017a034c0572a9d00e602b8c48805300b40338a5f005a00a438280f314e218f41878085147d00a61cc83f5008200a453880a90022576c5394029807229c44f48069142217c40148a0480d30e64068403980d2278c01c80bb140629c45088029140a42fc503403994e200440338038817729c405480112bb601a44f183d31ad60012054c0c114e101a6016806714e2004403480fd01520012034c02d00ce01a201dc63f0df20f8482788af0fb622c442d8659081a054434187ad090613ac01d94328133192438d400d86f20034a7a82b70176132404c871d113641d40ee93ef163900361bc800d16d20784a6f94f5056e004438e84c111362e5482380710257391caa740a1814229aa010c02114d5004e33c801280bf017c5354043808629aa06cc0d914d5049e4bb8a6a81bb03745354009801229aa047c08f14d5020e0418a6a813f19e404f41258cf24e9201fc03f14d5005600a8a6a810319e4040409b813629aa031c67900c5048e1958a6a80c319e40304049809229aa090c31714d5047e2768a6a823b0e1c535408d811a29aa08dcc7514d504667808a6a822b3c1c53541139c9a29aa088cdf914d5043e1508a6a821b5314535410b8cf2344a084cab314d5041e1158a6a820b43445354103aafa29aa080c5b314d503fe28d8a6a81fb4cfc535408b811629aa03bc07714d503ee26b8a6a81f3456c53540f5a2a629aa079d10114d503c62f78a6a81df1a5c53540ed8d2a29aa075c69314d503a63468a6a81cf1a2c53540e58cde29aa071c66d14d503863358a6a81a7194453540c98c9e29aa061c4f714d502fe27f8a6a8163))) (q (q (ReplayFast.packedGroup 6 0x126034813126522e2a017c049005e012c034887b1715012e1f180e2805f0124017804b04de0f6c05a404b87c600be02480690dce00bc0108649002e43c482b8033805201a405e809129422e62017c04900d2005c00884c101262dba016c92301e5009e06f80b4801b00040068009005100361888033001a0e3c05180ff1fe9008eabf8be6803b14242af400b8622002c031802301da045c43d400b8002002c2ee8311005a1adc37a801d189e2fd4633856d01e2317403780490f862aea00ec001005a1bd4013800b0bba007402483e30086419c451889b10ba411c922802f0bda2fbc0788bec805f0254014401d800200b435b86a9005e2e2c15d80f1003900be000802d0dea002c01783dd01aa15b45f780f1089a2fb2017c011028100b6005802d005e012c5b78b8b23ba2dea025c01100a500be3738049027100b6013800b062201a46278bf50ada1cac457802d005243dc04b402d989e0c445ce801305f20f7430b893b1845009e05e8029009607840178589004e002c0168055062250a428e800b00a10156000849901a60a040f080e9021e05340b480b72a52329469e938b1a3500b6188804b03c200bc2c49429004e012428e81a7000a02cc1dc802d21890146088918a805f147402581e1004e01240058c99005e0c440d3800500aa00441dc802d805a0172017c02f00163264013804903c2012c188838f014601ea017c001004e034c025800b005e00040f0804b0a3a002c18881d503a20d6c859813700ee096c0888894805f00042ba80e7017e147406680a500a200bc25184671c16384428f8dfa804f00040f0804b0a3a002c188804f03160184013800880c3018412f808080c30004027811529960022025c02100d21b9c00b915d00e24574042400b8042002c02586e700c2020c82b80168107002c02586e7010a038c038c5f11715018600080c30106002c28e8071062250a424c800b00961b9c030808520ae008a042c04901c61bdc09c406180021924373851d018603941888559005205bc0b48cb5009e0a0408680b3076e0a8c14e81a70e360f9c44d83d721ea411c042849f0e520184618949d1881021655a80e280fb1b9c188905700ba0012025c00b0a3a00ae0238c228017012c00580471801002e00083110056012c010800b018603941c7800d00523e140f081e300b2002424c809b14ee007c1ea8ed51fd1012e01080010c921b9c0158311017a036400884c71136411c0258085002e01f2042c2a916a22c7404e90f0809704ac011402b8002030c0728347009603bc12f80bd00423e1404585890932155c0158c95094a021426d85d3198a30c409a8c4081170004075825f03c209ac2d88597011d020e05385888097012c01490f70179012e0418311009e000401080bd01b2012a041c0010186039408680bd0002036405d80210097012c18882b722ea226c823801707c643b40498b9880ff0ee457d40158002005203ec011000a03b407e811905fa01f408e83d3056e0dba03ec0d7224901a6010804b0092002c0318003189e132455d849f0c9a00a4a6590f707da0f8c1318057078a0554aa6837b044601f4633404b973a000c26483b90016018c627804b0ad615b405e8bf5052e1fbc633404b8096018a005c063000601a46278b0f00162d6417b806f973a004c0b6400b80c615ac05e8b5900020bdc03186f90ada2fd400580d918ce308c2c791c121d901a601080490006003403183e3000e313c0318667093e2aec16c8265111e193420987f70c35001e1db8006800701a40018c4e80b7199c031403d83c2049a00dc3e300c5000e014806900064cac012803d003600c602d8bf48037000406181e1027e15dc03f888524364d0c0a1845b0106075a001c0010052078403483d7007a15dc2bd807f0042221490d803105fe51543858143093e140c36a850f0a8a016c5fa806f08b6020c093801b02f2069c0c481a100060d0c0fd856500c6212c3ac885d116643b45e240838002050c06280dd003202b4114405b80c62344611403d80d2018c010803d00b6300201ec069007a018a034c069005101fe2bb857f00b101a6034807f28aa038c0498b8a80ff07840a34069802e00040f08133027605140218011058a130401088a31142226c2de882f208e052437295d50aee05e402c80ab00d2000417f808b0266084c48980210c92034c0f088850e16050c03f81270daa0f8c2a2808309aa08cc878896501ea2faa0a4c0010022130401082c51136411c32481e10aee016417f89130426022c3078069028601fc1f18545010643c400c845f08b62f5a0a3c57700b10516000813b0092010a0a0c4c116dd04ce09983d3002e04f6000804302771c3c01041398002199c1b9804282670f3c1e9812d01c504c60008042825f038c5c58aab08ba2f9a096cb8b07862aaa065cabb189e2e7432f8c66804f433c1f68026806f00dc0654073806e01ca012c0370049008e01b802280f300dc03c409d806e0272005c0370015003e01b800e80bb00dc02e4127806e0bba092c0370671047601b8abc823300dc9754117806e3aea088c0370add042e01b948881ff00dc97640fd806e2d6a07bc037170d03ce01b8b7281db00dc5cf40e3806e314206dc037172d033e01b8af2816b00dc5bf40b1806e2f7a057c0371805028e01b83f6812f0e3c00690088113) (ReplayFast.packedGroup 5 0x228441780450a0e145c28c84310045003600080290006005c002801501c6003c092801103c2008404c88a1105e002c07280c3023615342aa8cb501360c2c00f800d009a01142838352801b000406181e10236155400a800b034e06e401e80c5018e006403a8040800b001c117400380420044014800f00260034001800507a604f2009c0010022192438f889b208e0f8c876801301b23112009c0070002002c876809509923114097800301c2040c08f803e801f0084007802b01c6015c0d78c08801f004c034802100c6002c02b8029003a006caa5800f006d007661180138052004c00e826f00422154005800f0221008e61882ed24b100760098011007248fa007c001001d004e010800700020044005801300ce434c5748bd30052000c0074013800e000492a889b21ea127c06780af00060074014810b001f0784061811b011a1562005c00b1846003c2ab80470017004c006800b12260f4c007816f02ea1b642ab80bd00ce04b2009c001001a002c48983d30086192c007817505fe2bfc0fd8011024a1c6c45187c51d2d003e00384c900160794094838b02ee00a2005c00b03ca0162006c0070991002e00384c9000605bc0ba86d902d2079400581a70146017a005c557000a0084008806300ca308a003c029000e004c0198023001637a4031400b8002038c188800d001e050c036800b01b6013c06485b70202042410a863b205a1f7c7724023802600cc03180231bd203da011c00100260c44019805d00c61b9c07180070016008432495a10046039406180b90076044c054807c804700cc009802d00c5004e000800700520034005802f000e004c0118c4f004a012c18880c111360084823864917ce439447680788047008c00380350052027c00081e1001a002c07280c3023603ec07c8121017200ec09186f129b2034c90089fb017a0c2c29a819e806b001c0098025098231f45b740258002002c188803501f1004e0088029062200341db90f90025008e00080070052003400583110dee008c1db90f914ee034c07c80490a1201440129073010d01460148311001a0edc87c8e530093004403f8b8c80470004003800b062200cc024804b009e034c07c8c4f0182226c8238022809300042b58033000e002c02480d301f201acade866716e203448e440498066001c04440338002001c014800d001600bea6583ed0316028408292cb11f5001e00383e3002d001e00b802900d20c4401780070182226c823800d2a82015c87b8069062200bc00380c11136411c028924121da41d4005804900d61304541864b006601e2028c00100d20c4401780070182226c83a93290085)) (q (ReplayFast.packedGroup 2 0x308c00780290006001c02d8bf500c615b4a7b8759116601cc39840078006533c01840038052003c005800d00060004002c0770aea00040f080590e16050c0839530800700140148003002e0784010812501c602cc0dd8006800b00340148003002e001400a8021024a009c0584007800e16242a680110132) (q (ReplayFast.packedGroup 1 0x1a400480070b12155400580e5013600340274009800243dc004400d8002078403485890aaa002c072809b01b2008403180150195001e0018c4f0006) (ReplayFast.packedGroup 0 0x2000c00780290186002c00240038002003c01481e10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30666 : (runProg 6 (evenMask 217) (s30666,get4 s30666 0) p30666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h60 h64 h78 h87 h96 h106 h110 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30666 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R Z7720 u111 111),(R u1 Z4 1)⟩,⟨Z877,(R Z4955 u15 15),Z877,Z877⟩,⟨(R u32 Z1609 32),(R (R Z5759 u106 106) u126 126),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2717 u124 124),Z6666,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z169 68),Z3827,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1076,(R (R Z5099 u60 60) u124 124),Z1076,Z1076⟩,⟨(R u4 Z1836 4),Z5962,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2881 u64 64),Z6977,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4304 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R Z5406 u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2079 u102 102),(R Z6232 u64 64),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z3036 121),Z7246,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4587 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1399 32),(R Z5551 u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u112 Z2497 112),Z6462,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3412,Z7567,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3684,(R (R Z7795 u64 64) u111 111),(R u65 Z23 65)⟩,⟨Z916,(R (R Z4977 u15 15) u126 126),Z916,Z916⟩,⟨Z1680,(R Z5785 u106 106),Z1680,Z1680⟩,⟨(R u117 Z2739 117),(R Z6747 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3876,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1115,(R Z5156 u106 106),Z1115,Z1115⟩,⟨(R u53 Z1885 53),Z6022,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2908,Z7017,Z2908,Z2908⟩⟩,⟨⟨(R Z462 u14 14),Z4368,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1311,Z5430,Z1311,Z1311⟩,⟨Z2195,Z6302,Z2195,Z2195⟩,⟨(R Z3183 u46 46),Z7338,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4674,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1470,(R Z5586 u126 126),Z1470,Z1470⟩,⟨Z2576,Z6498,Z2576,Z2576⟩,⟨Z3470,(R Z7617 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3729,(R Z7842 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),(R Z5011 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1738,(R Z5823 u109 109),Z1738,Z1738⟩,⟨(R u53 Z2757 53),(R Z6826 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4083 u15 15) u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u23 Z1136 23),Z5313,(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨Z1990,(R Z6090 u111 111),Z1990,Z1990⟩,⟨(R u121 Z2930 121),Z7107,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z535,Z4417,Z535,Z535⟩,⟨Z1338,(R Z5483 u109 109),Z1338,Z1338⟩,⟨Z2235,Z6354,Z2235,Z2235⟩,⟨(R Z3263 u111 111),Z7429,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z734,(R (R (R Z4722 u60 60) u124 124) u126 126),Z734,Z734⟩,⟨Z1507,(R (R (R Z5695 u60 60) u102 102) u124 124),Z1507,Z1507⟩,⟨Z2621,Z6542,Z2621,Z2621⟩,⟨Z3527,Z7655,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3783,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),(R (R Z5035 u15 15) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1802,(R Z5862 u126 126),Z1802,Z1802⟩,⟨(R u53 Z2818 53),Z6934,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4176,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1197 32),(R (R Z5361 u102 102) u126 126),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2029 u111 111),Z6150,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2946,(R Z7201 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z566 4),(R Z4514 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1376,(R Z5523 u102 102),Z1376,Z1376⟩,⟨(R Z2318 u46 46),Z6410,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3352,(R Z7482 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z4917 u15 15),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u32 Z1560 32),(R Z5717 u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2672,(R Z6590 u111 111),Z2672,Z2672⟩,⟨Z3583,(R Z7681 u64 64),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R (R Z7731 u64 64) u111 111),(R u1 Z9 1)⟩,⟨Z887,(R Z4961 u15 15),Z887,Z887⟩,⟨(R u32 Z1617 32),(R (R (R (R Z5765 u60 60) u106 106) u109 109) u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2724 53),(R Z6686 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3833,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1087,Z5110,Z1087,Z1087⟩,⟨(R u68 Z1851 68),Z5978,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2890,Z6985,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z415 65),Z4311,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5411,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z6250,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3040 121),Z7272,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4612 u60 60) u124 124),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1422,(R Z5562 u109 109),Z1422,Z1422⟩,⟨(R u112 (R Z2505 u111 111) 112),Z6470,(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3418,Z7576,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3692,(R Z7805 u111 111),(R u65 Z27 65)⟩,⟨Z945,(R (R Z4993 u15 15) u102 102),Z945,Z945⟩,⟨(R u65 Z1698 65),(R Z5792 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2743 117),Z6781,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3880,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1119,(R Z5168 u109 109),Z1119,Z1119⟩,⟨Z1928,Z6042,Z1928,Z1928⟩,⟨(R u57 Z2914 57),(R Z7026 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4386,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1317,(R Z5449 u102 102),Z1317,Z1317⟩,⟨Z2202,Z6310,Z2202,Z2202⟩,⟨Z3231,(R Z7352 u64 64),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z689 78),Z4690,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1478,(R (R (R (R Z5669 u60 60) u102 102) u106 106) u124 124),Z1478,Z1478⟩,⟨Z2585,Z6509,Z2585,Z2585⟩,⟨Z3477,Z7635,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3737,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5017 u15 15) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R (R Z5832 u60 60) u109 109) u124 124),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u53 Z2761 53),(R Z6838 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4106 u15 15),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u23 Z1146 23),(R (R Z5324 u60 60) u124 124),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2000,Z6110,Z2000,Z2000⟩,⟨(R u121 Z2934 121),Z7113,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z543,(R (R Z4473 u102 102) u106 106),Z543,Z543⟩,⟨Z1346,Z5494,Z1346,Z1346⟩,⟨(R Z2240 u111 111),Z6366,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3318,Z7435,Z3318,Z3318⟩⟩,⟨⟨Z742,(R (R Z4726 u60 60) u124 124),Z742,Z742⟩,⟨(R u32 Z1515 32),(R (R Z5703 u102 102) u126 126),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2645,Z6550,Z2645,Z2645⟩,⟨Z3536,Z7661,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3792,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z5048 u15 15) u60 60) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1814,(R (R Z5867 u60 60) u124 124),Z1814,Z1814⟩,⟨(R u53 (R u23 Z2822 23) 53),Z6953,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4188,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5373 u106 106),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2042,(R Z6168 u64 64),Z2042,Z2042⟩,⟨(R u57 Z2954 57),Z7228,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4543 u60 60) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1384,(R Z5532 u106 106),Z1384,Z1384⟩,⟨Z2412,Z6425,Z2412,Z2412⟩,⟨Z3359,Z7495,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z814 1),(R Z4937 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u23 Z1568 23),(R (R Z5730 u109 109) u126 126),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2689,Z6610,Z2689,Z2689⟩,⟨Z3593,Z7691,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,(R Z7758 u64 64),(R u1 Z13 1)⟩,⟨Z899,(R Z4965 u15 15),Z899,Z899⟩,⟨(R u32 Z1627 32),(R (R (R Z5776 u60 60) u106 106) u124 124),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u53 Z2728 53),(R (R Z6708 u64 64) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3841,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1096,(R Z5134 u102 102),Z1096,Z1096⟩,⟨(R u68 Z1859 68),Z5989,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2896,(R Z7000 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z427 65),(R Z4339 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R (R Z5416 u60 60) u124 124),Z1288,Z1288⟩,⟨(R u121 Z2125 121),Z6262,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7291 u64 64) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z637,(R Z4636 u109 109),Z637,Z637⟩,⟨(R (R Z1443 u96 96) u124 124),Z5572,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6484 u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3425,Z7586,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R Z7820 u111 111),(R u65 Z31 65)⟩,⟨(R Z966 u87 87),(R (R (R (R Z4999 u15 15) u60 60) u102 102) u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1712,Z5802,Z1712,Z1712⟩,⟨(R u117 Z2748 117),(R Z6805 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3884,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1126,(R (R Z5184 u60 60) u124 124),Z1126,Z1126⟩,⟨(R Z1948 u46 46),Z6061,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2919 57),(R Z7036 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4409 u60 60) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1326,(R (R Z5461 u60 60) u124 124),Z1326,Z1326⟩,⟨Z2210,Z6326,Z2210,Z2210⟩,⟨(R Z3235 u64 64),(R Z7410 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z4698 u60 60) u124 124),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1497,(R Z5676 u102 102),Z1497,Z1497⟩,⟨Z2606,Z6526,Z2606,Z2606⟩,⟨Z3491,Z7643,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3750,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5021 u15 15) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1788,(R (R (R Z5836 u60 60) u109 109) u124 124),Z1788,Z1788⟩,⟨(R u117 Z2783 117),Z6861,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z333 u87 87),(R (R (R Z4111 u15 15) u60 60) u124 124),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u23 Z1153 23),Z5331,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2010,Z6126,Z2010,Z2010⟩,⟨(R u121 Z2938 121),(R Z7127 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4481 u102 102) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1364,(R (R Z5500 u60 60) u124 124),Z1364,Z1364⟩,⟨(R (R Z2267 u48 48) u60 60),Z6378,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3327,(R Z7452 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R Z753 u111 111),(R Z4731 u126 126),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u78 Z1534 78),(R (R Z5707 u102 102) u126 126),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2658,(R Z6565 u64 64),Z2658,Z2658⟩,⟨Z3543,Z7667,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3800,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1041 53),(R (R (R (R Z5054 u15 15) u60 60) u124 124) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1818,(R Z5871 u126 126),Z1818,Z1818⟩,⟨(R u117 Z2843 117),Z6965,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4266 u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5380 u106 106) u126 126),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R Z2056 u48 48),Z6193,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7232,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4557 u106 106) u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1389,(R Z5540 u126 126),Z1389,Z1389⟩,⟨(R (R Z2423 u15 15) u48 48),Z6442,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3376,Z7504,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4942 u15 15) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1595,(R (R Z5747 u60 60) u124 124),Z1595,Z1595⟩,⟨Z2698,Z6630,Z2698,Z2698⟩,⟨Z3613,Z7699,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3674,(R Z7779 u111 111),(R u1 Z18 1)⟩,⟨Z911,(R (R Z4971 u15 15) u109 109),Z911,Z911⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5781 u106 106) u126 126),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2735 53),Z6725,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3868,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1104,(R (R Z5145 u60 60) u124 124),Z1104,Z1104⟩,⟨(R u68 Z1864 68),Z6002,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2904,Z7010,Z2904,Z2904⟩⟩,⟨⟨Z440,(R (R Z4358 u60 60) u124 124),Z440,Z440⟩,⟨Z1302,Z5422,Z1302,Z1302⟩,⟨(R Z2159 u46 46),Z6286,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7334,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4641 u109 109) u126 126),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1447,(R (R Z5578 u60 60) u124 124),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6491 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3443,(R Z7596 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3721,(R (R Z7831 u64 64) u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R Z5003 u15 15),Z970,Z970⟩,⟨Z1729,(R Z5812 u126 126),Z1729,Z1729⟩,⟨Z2753,Z6820,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z262 78),(R Z4058 u15 15),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u23 Z1131 23),Z5189,(R u23 Z1131 23),(R u23 Z1131 23)⟩,⟨Z1982,Z6074,Z1982,Z1982⟩,⟨(R u57 Z2926 57),Z7070,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z526,(R Z4413 u126 126),Z526,Z526⟩,⟨Z1334,(R Z5472 u106 106),Z1334,Z1334⟩,⟨Z2223,(R Z6345 u64 64),Z2223,Z2223⟩,⟨(R Z3258 u111 111),Z7425,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4714 u126 126),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u32 Z1501 32),(R (R (R (R Z5684 u60 60) u102 102) u109 109) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2610,Z6534,Z2610,Z2610⟩,⟨Z3498,(R Z7651 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3776,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1010 68),(R Z5028 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1792,Z5856,Z1792,Z1792⟩,⟨(R u53 Z2808 53),(R Z6900 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4126,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R Z5338 u126 126),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨(R Z2024 u111 111),Z6138,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2942 121),(R Z7172 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4503 u60 60) u102 102) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1372,(R (R (R Z5506 u60 60) u124 124) u126 126),Z1372,Z1372⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6398 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3337,Z7468,Z3337,Z3337⟩⟩,⟨⟨Z758,(R (R Z4909 u15 15) u102 102),Z758,Z758⟩,⟨(R u32 Z1554 32),(R Z5713 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2663,Z6570,Z2663,Z2663⟩,⟨Z3574,Z7673,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3806,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),(R Z5076 u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1828 4),Z5923,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2859,Z6973,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z378 68),Z4300,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z5394 u60 60) u109 109) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2065 112),Z6210,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z3012 57),Z7241,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z599,(R (R (R Z4578 u60 60) u106 106) u124 124),Z599,Z599⟩,⟨Z1393,(R Z5547 u106 106),Z1393,Z1393⟩,⟨(R u112 (R u110 Z2493 110) 112),Z6454,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3384,(R Z7530 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z859,(R (R Z4950 u15 15) u126 126),Z859,Z859⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5752 u126 126),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R Z2713 u124 124),(R Z6650 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3620,Z7712,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z7722 u64 64),(R u1 Z5 1)⟩,⟨Z879,(R (R Z4956 u15 15) u106 106),Z879,Z879⟩,⟨(R u32 Z1611 32),(R Z5760 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2718 u124 124),(R Z6670 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z170 68),Z3828,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1079,Z5104,Z1079,Z1079⟩,⟨(R u4 Z1837 4),Z5966,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2883 u64 64),(R Z6979 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4308 u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5407,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z6234,Z2083,Z2083⟩,⟨(R u121 Z3037 121),(R Z7247 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4588 u106 106),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1400 32),(R (R Z5556 u60 60) u124 124),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u112 Z2498 112),Z6464,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3413,Z7568,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3689,Z7797,(R u65 Z24 65)⟩,⟨Z917,(R Z4978 u15 15),Z917,Z917⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5786 u60 60) u106 106) u124 124) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2740 117),Z6752,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3877,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1116,Z5161,Z1116,Z1116⟩,⟨(R u117 Z1909 117),(R Z6026 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2909,Z7020,Z2909,Z2909⟩⟩,⟨⟨Z464,(R Z4374 u102 102),Z464,Z464⟩,⟨Z1312,(R Z5443 u102 102),Z1312,Z1312⟩,⟨Z2196,Z6305,Z2196,Z2196⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7340 u111 111),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4676,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1471,(R (R (R Z5660 u60 60) u102 102) u124 124),Z1471,Z1471⟩,⟨Z2580,Z6502,Z2580,Z2580⟩,⟨Z3471,(R Z7620 u111 111),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3732,(R (R Z7852 u64 64) u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5012 u15 15) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5825 u60 60) u109 109) u124 124),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u53 Z2758 53),(R Z6828 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z309,(R (R Z4084 u15 15) u106 106),Z309,Z309⟩,⟨(R u23 Z1137 23),Z5316,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z1992,Z6094,Z1992,Z1992⟩,⟨(R u121 Z2931 121),Z7108,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z538,Z4418,Z538,Z538⟩,⟨Z1339,(R Z5484 u109 109),Z1339,Z1339⟩,⟨(R Z2236 u111 111),Z6358,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u112 Z3298 112),(R Z7431 u111 111),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨Z736,(R (R (R Z4723 u60 60) u124 124) u126 126),Z736,Z736⟩,⟨Z1509,(R (R (R Z5699 u60 60) u102 102) u124 124),Z1509,Z1509⟩,⟨Z2623,Z6545,Z2623,Z2623⟩,⟨Z3530,(R Z7657 u111 111),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3786,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1023,(R Z5042 u15 15),Z1023,Z1023⟩,⟨Z1803,(R (R Z5863 u60 60) u124 124),Z1803,Z1803⟩,⟨(R u53 (R u23 Z2819 23) 53),Z6939,(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4178 u60 60) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1198,(R Z5362 u102 102),Z1198,Z1198⟩,⟨Z2030,(R Z6158 u111 111),Z2030,Z2030⟩,⟨(R u57 Z2951 57),Z7220,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4516 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1377,(R (R Z5524 u102 102) u109 109),Z1377,Z1377⟩,⟨(R Z2319 u46 46),Z6414,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3353,(R (R Z7487 u64 64) u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u112 Z791 112),(R (R (R Z4918 u15 15) u60 60) u124 124),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R (R Z5722 u60 60) u124 124),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨Z2673,Z6594,Z2673,Z2673⟩,⟨Z3585,(R (R Z7686 u64 64) u111 111),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3642,(R Z7740 u64 64),(R u1 Z10 1)⟩,⟨Z888,(R Z4962 u15 15),Z888,Z888⟩,⟨(R u32 Z1618 32),(R (R (R Z5766 u106 106) u109 109) u126 126),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2725 53),(R Z6688 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3835,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1088,(R (R Z5112 u60 60) u124 124),Z1088,Z1088⟩,⟨(R u68 Z1853 68),Z5982,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2891,Z6986,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z418 65),Z4314,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R (R Z5412 u60 60) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2100 57),Z6253,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3041 121),(R Z7275 u111 111),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4616 u126 126),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1423,(R (R (R Z5563 u60 60) u109 109) u124 124),Z1423,Z1423⟩,⟨Z2507,Z6471,Z2507,Z2507⟩,⟨Z3420,(R Z7577 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,Z7806,(R u65 Z28 65)⟩,⟨Z952,(R (R (R Z4994 u15 15) u102 102) u109 109),Z952,Z952⟩,⟨(R u65 Z1700 65),(R (R (R Z5793 u60 60) u109 109) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2744 117),Z6787,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z225,Z3881,Z225,Z225⟩,⟨Z1123,(R (R (R Z5169 u60 60) u109 109) u124 124),Z1123,Z1123⟩,⟨Z1937,Z6046,Z1937,Z1937⟩,⟨(R u57 Z2916 57),(R Z7030 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4390 u109 109),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1319,(R (R (R Z5451 u60 60) u102 102) u124 124),Z1319,Z1319⟩,⟨Z2206,Z6314,Z2206,Z2206⟩,⟨(R Z3232 u64 64),(R Z7361 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z690 78),Z4692,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1487,(R (R (R Z5670 u102 102) u106 106) u126 126),Z1487,Z1487⟩,⟨Z2598,Z6510,Z2598,Z2598⟩,⟨Z3483,Z7637,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3738,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R (R Z5018 u15 15) u60 60) u106 106) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1765,(R (R Z5833 u109 109) u126 126),Z1765,Z1765⟩,⟨(R u53 Z2762 53),(R Z6847 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z329,(R Z4108 u15 15),Z329,Z329⟩,⟨(R u23 Z1147 23),(R Z5328 u102 102),(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨Z2004,Z6114,Z2004,Z2004⟩,⟨(R u121 Z2935 121),(R Z7115 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z544,(R (R Z4475 u102 102) u106 106),Z544,Z544⟩,⟨Z1349,Z5495,Z1349,Z1349⟩,⟨(R Z2241 u111 111),Z6370,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3319,Z7438,Z3319,Z3319⟩⟩,⟨⟨Z743,(R (R Z4727 u60 60) u124 124),Z743,Z743⟩,⟨Z1518,(R Z5704 u102 102),Z1518,Z1518⟩,⟨Z2646,(R Z6557 u111 111),Z2646,Z2646⟩,⟨Z3538,Z7662,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3793,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 (R u23 Z1036 23) 53),(R (R (R Z5051 u15 15) u60 60) u124 124),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z1815,(R Z5868 u126 126),Z1815,Z1815⟩,⟨(R u117 Z2833 117),(R Z6958 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4256,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5374 u106 106) u109 109),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2046,Z6170,Z2046,Z2046⟩,⟨(R u57 Z2955 57),Z7229,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4544 u60 60) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1386,Z5533,Z1386,Z1386⟩,⟨Z2413,Z6426,Z2413,Z2413⟩,⟨Z3372,Z7501,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z817 1),(R Z4938 u15 15),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u23 Z1571 23),Z5738,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R Z2690 u60 60),(R Z6618 u111 111),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3594,Z7692,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R Z7762 u64 64),(R u1 Z14 1)⟩,⟨Z901,(R (R Z4967 u15 15) u102 102),Z901,Z901⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5777 u106 106) u126 126),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2729 53),(R Z6710 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3854,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1098,(R (R (R Z5135 u60 60) u102 102) u124 124),Z1098,Z1098⟩,⟨(R u68 Z1860 68),Z5990,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2898,Z7003,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z428 65),Z4354,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1290,(R Z5417 u126 126),Z1290,Z1290⟩,⟨(R (R Z2131 u106 106) u109 109),Z6266,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7295,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z639,(R (R (R Z4637 u60 60) u109 109) u124 124),Z639,Z639⟩,⟨(R Z1444 u124 124),(R (R Z5574 u60 60) u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6486,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3427,(R Z7587 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,Z7821,(R u65 Z32 65)⟩,⟨Z967,(R (R (R Z5000 u15 15) u102 102) u126 126),Z967,Z967⟩,⟨Z1718,(R Z5805 u126 126),Z1718,Z1718⟩,⟨(R u117 Z2750 117),Z6812,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3885,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1127,Z5186,Z1127,Z1127⟩,⟨(R Z1949 u46 46),Z6062,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2920 57),Z7038,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z517,(R (R Z4410 u60 60) u124 124),Z517,Z517⟩,⟨Z1328,(R Z5464 u106 106),Z1328,Z1328⟩,⟨Z2215,Z6330,Z2215,Z2215⟩,⟨Z3237,(R Z7422 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4704 u126 126),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1498,(R (R (R Z5677 u60 60) u102 102) u124 124),Z1498,Z1498⟩,⟨Z2607,(R Z6529 u64 64),Z2607,Z2607⟩,⟨Z3493,Z7646,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3756,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5023 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1789,(R (R Z5837 u109 109) u126 126),Z1789,Z1789⟩,⟨(R u117 Z2786 117),(R Z6873 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z334,(R (R (R Z4112 u15 15) u60 60) u124 124),Z334,Z334⟩,⟨(R u23 Z1154 23),(R Z5332 u109 109),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2013,Z6129,Z2013,Z2013⟩,⟨(R u121 Z2939 121),(R Z7136 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4483 u102 102) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1366,(R (R Z5503 u60 60) u124 124),Z1366,Z1366⟩,⟨(R (R Z2268 u48 48) u60 60),Z6379,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3331,Z7455,Z3331,Z3331⟩⟩,⟨⟨(R Z754 u111 111),(R Z4732 u126 126),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u78 Z1543 78),(R Z5708 u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2659,(R Z6566 u64 64),Z2659,Z2659⟩,⟨Z3563,Z7668,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3801,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z5055 u15 15) u60 60) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1822 4),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2844 117),(R Z6968 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4275 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1234 u96 96),(R Z5381 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2061 112),Z6194,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2999,Z7233,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4559 u106 106) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1390,Z5541,Z1390,Z1390⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z6446 u64 64),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3378,Z7506,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z845 65),(R Z4947 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1598,(R Z5748 u126 126),Z1598,Z1598⟩,⟨Z2699,Z6634,Z2699,Z2699⟩,⟨Z3614,Z7700,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R Z7784 u111 111),(R u65 Z20 65)⟩,⟨Z913,(R Z4973 u15 15),Z913,Z913⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5782 u106 106),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u53 Z2736 53),(R Z6728 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3873,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1105,(R (R Z5149 u106 106) u109 109),Z1105,Z1105⟩,⟨Z1871,Z6006,Z1871,Z1871⟩,⟨Z2905,(R Z7013 u111 111),Z2905,Z2905⟩⟩,⟨⟨Z450,(R Z4362 u126 126),Z450,Z450⟩,⟨Z1305,(R Z5423 u109 109),Z1305,Z1305⟩,⟨(R Z2161 u46 46),(R Z6292 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3180 u64 64),Z7335,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z4643 u109 109) u126 126),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1450,(R (R Z5581 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6492 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3445,(R Z7604 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3725,(R Z7832 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5004 u15 15) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1734,(R (R (R Z5814 u60 60) u124 124) u126 126),Z1734,Z1734⟩,⟨(R u53 Z2754 53),Z6821,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4073 u15 15) u102 102),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u23 Z1132 23),(R (R (R Z5190 u60 60) u124 124) u126 126),(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z1984,Z6077,Z1984,Z1984⟩,⟨(R u57 Z2927 57),Z7071,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z529,(R Z4414 u126 126),Z529,Z529⟩,⟨Z1335,(R Z5473 u109 109),Z1335,Z1335⟩,⟨Z2224,(R Z6346 u64 64),Z2224,Z2224⟩,⟨Z3259,Z7426,Z3259,Z3259⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4716 u126 126),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u32 Z1502 32),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2611,Z6537,Z2611,Z2611⟩,⟨Z3500,Z7652,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3778,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1012 68),(R (R Z5031 u15 15) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1796,Z5859,Z1796,Z1796⟩,⟨(R u53 Z2809 53),Z6910,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4134,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u23 Z1186 23),Z5339,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R Z2025 u111 111),Z6142,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2943 121),Z7190,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4509 u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1373,(R (R Z5507 u60 60) u124 124),Z1373,Z1373⟩,⟨Z2308,Z6402,Z2308,Z2308⟩,⟨Z3339,(R Z7471 u111 111),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4911 u15 15) u106 106),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u32 (R u23 Z1555 23) 32),(R (R (R Z5714 u60 60) u106 106) u124 124),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨Z2665,Z6577,Z2665,Z2665⟩,⟨Z3575,(R Z7675 u111 111),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3809,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R (R Z5085 u60 60) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1831 4),Z5947,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2865,Z6974,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4301 u60 60) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1244 57),(R (R Z5395 u109 109) u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2066,Z6214,Z2066,Z2066⟩,⟨(R u57 Z3013 57),Z7242,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z618,(R (R (R Z4579 u60 60) u106 106) u124 124),Z618,Z618⟩,⟨Z1394,(R (R (R Z5548 u60 60) u106 106) u124 124),Z1394,Z1394⟩,⟨(R u112 (R u110 Z2494 110) 112),Z6456,(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,⟨Z3385,Z7533,Z3385,Z3385⟩⟩,⟨⟨Z864,(R Z4951 u15 15),Z864,Z864⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5753 u106 106) u109 109),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R Z2714 u124 124),(R Z6652 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3621,Z7713,Z3621,Z3621⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,(R Z7724 u111 111),(R u1 Z7 1)⟩,⟨Z882,(R Z4957 u15 15),Z882,Z882⟩,⟨(R u32 Z1612 32),(R (R Z5763 u106 106) u109 109),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2721 53),(R Z6678 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3829,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1082,(R Z5105 u106 106),Z1082,Z1082⟩,⟨(R u4 Z1838 4),Z5970,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2884 u64 64),(R Z6981 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4309,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1271 121),(R (R Z5409 u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),Z6242,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3038 121),(R Z7256 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4600,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1406 32),(R Z5557 u126 126),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u112 Z2499 112),Z6466,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3415,Z7569,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3690,(R Z7800 u111 111),(R u65 Z25 65)⟩,⟨(R u23 Z935 23),(R (R Z4991 u15 15) u102 102),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u65 Z1692 65),(R (R (R Z5787 u60 60) u106 106) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2741 117),(R Z6763 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3878,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1117,(R (R Z5162 u60 60) u124 124),Z1117,Z1117⟩,⟨(R u117 Z1913 117),(R Z6028 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2910,(R Z7021 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R Z466 u14 14),Z4378,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1313,(R (R Z5444 u102 102) u106 106),Z1313,Z1313⟩,⟨Z2198,Z6306,Z2198,Z2198⟩,⟨Z3211,(R Z7342 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z4682 u60 60) u124 124),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1472,(R (R Z5661 u102 102) u126 126),Z1472,Z1472⟩,⟨Z2581,Z6505,Z2581,Z2581⟩,⟨Z3472,(R (R Z7631 u64 64) u111 111),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3733,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),(R (R (R Z5013 u15 15) u106 106) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1762 u106 106),(R (R (R Z5829 u60 60) u109 109) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2759 53),Z6829,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z316,(R Z4088 u15 15),Z316,Z316⟩,⟨(R u23 Z1139 23),Z5318,(R u23 Z1139 23),(R u23 Z1139 23)⟩,⟨Z1995,(R Z6098 u64 64),Z1995,Z1995⟩,⟨(R u121 Z2932 121),Z7109,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z540,Z4419,Z540,Z540⟩,⟨Z1340,(R (R (R Z5485 u60 60) u109 109) u124 124),Z1340,Z1340⟩,⟨(R Z2237 u111 111),Z6361,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u126 126),(R Z7433 u64 64),(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩⟩,⟨⟨Z737,(R (R (R Z4724 u60 60) u124 124) u126 126),Z737,Z737⟩,⟨(R u32 Z1511 32),(R (R Z5700 u102 102) u126 126),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2635,Z6546,Z2635,Z2635⟩,⟨Z3531,Z7658,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3787,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R (R (R Z5044 u15 15) u60 60) u124 124),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1808,(R Z5864 u126 126),Z1808,Z1808⟩,⟨(R u53 Z2820 53),Z6940,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4182 u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1221,(R (R Z5370 u60 60) u124 124),Z1221,Z1221⟩,⟨Z2033,Z6162,Z2033,Z2033⟩,⟨(R u57 Z2952 57),(R Z7224 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4538,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1379,(R (R (R Z5529 u60 60) u102 102) u124 124),Z1379,Z1379⟩,⟨(R Z2320 u46 46),Z6418,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3355,(R Z7488 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R Z4919 u15 15) u126 126),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u23 Z1564 23),(R Z5723 u126 126),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2678,Z6602,Z2678,Z2678⟩,⟨Z3589,Z7688,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3644,(R Z7747 u64 64),(R u1 Z11 1)⟩,⟨Z895,(R (R (R Z4963 u15 15) u60 60) u124 124),Z895,Z895⟩,⟨(R u32 Z1620 32),(R (R Z5767 u106 106) u109 109),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2726 53),(R Z6702 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z175,Z3837,Z175,Z175⟩,⟨Z1090,(R Z5113 u126 126),Z1090,Z1090⟩,⟨(R u68 Z1854 68),Z5984,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2892,(R Z6989 u111 111),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z422 65),Z4316,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5413 u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),Z6254,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7282 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4618,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1441 u96 96),(R (R Z5564 u109 109) u126 126),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6472,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,Z7578,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,(R Z7817 u64 64),(R u65 Z29 65)⟩,⟨Z958,(R (R Z4997 u15 15) u102 102),Z958,Z958⟩,⟨(R u65 Z1703 65),(R (R Z5794 u109 109) u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2745 117),(R Z6792 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z228,Z3882,Z228,Z228⟩,⟨Z1124,(R Z5171 u109 109),Z1124,Z1124⟩,⟨Z1940,Z6050,Z1940,Z1940⟩,⟨(R u57 Z2917 57),(R Z7034 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z493,Z4406,Z493,Z493⟩,⟨Z1322,(R Z5454 u106 106),Z1322,Z1322⟩,⟨Z2207,Z6318,Z2207,Z2207⟩,⟨(R Z3233 u64 64),(R Z7387 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z4696,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1495,(R (R Z5671 u102 102) u106 106),Z1495,Z1495⟩,⟨Z2601,Z6514,Z2601,Z2601⟩,⟨Z3488,Z7641,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3739,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),(R (R (R Z5019 u15 15) u106 106) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1782,(R Z5834 u109 109),Z1782,Z1782⟩,⟨(R u53 Z2763 53),Z6850,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z330 u87 87),(R (R (R Z4109 u15 15) u60 60) u124 124),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u23 Z1150 23),Z5329,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2007,Z6118,Z2007,Z2007⟩,⟨(R u121 Z2936 121),(R Z7117 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z546,(R Z4479 u102 102),Z546,Z546⟩,⟨Z1358,(R (R Z5496 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2242,Z6374,Z2242,Z2242⟩,⟨Z3321,Z7439,Z3321,Z3321⟩⟩,⟨⟨Z745,(R (R Z4728 u60 60) u124 124),Z745,Z745⟩,⟨Z1531,(R (R (R (R Z5705 u60 60) u102 102) u124 124) u126 126),Z1531,Z1531⟩,⟨Z2648,Z6561,Z2648,Z2648⟩,⟨Z3539,(R Z7664 u111 111),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3794,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R (R Z5052 u15 15) u126 126),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1816,(R (R (R Z5869 u60 60) u124 124) u126 126),Z1816,Z1816⟩,⟨(R u117 Z2834 117),Z6959,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4258,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1231 u87 87),(R Z5376 u106 106),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R Z2052 u48 48),Z6174,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2956 57),Z7230,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4550,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1387,(R Z5534 u109 109),Z1387,Z1387⟩,⟨Z2415,Z6430,Z2415,Z2415⟩,⟨Z3373,Z7502,Z3373,Z3373⟩⟩,⟨⟨Z833,(R (R Z4940 u15 15) u102 102),Z833,Z833⟩,⟨Z1591,(R (R Z5740 u60 60) u124 124),Z1591,Z1591⟩,⟨(R Z2691 u60 60),Z6622,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3595,(R Z7694 u111 111),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R (R Z7767 u64 64) u111 111),(R u1 Z15 1)⟩,⟨Z903,(R Z4968 u15 15),Z903,Z903⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5778 u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2731 53),Z6716,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3861,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1100,(R (R Z5136 u102 102) u126 126),Z1100,Z1100⟩,⟨(R u68 Z1862 68),Z5994,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2899,(R Z7008 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z431 65),Z4356,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1299,Z5420,Z1299,Z1299⟩,⟨Z2151,Z6270,Z2151,Z2151⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7296,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4639 u60 60) u109 109) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5575 u126 126),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6489 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3430,Z7588,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3715,(R Z7822 u64 64),(R u65 Z33 65)⟩,⟨(R Z968 u87 87),(R (R Z5001 u15 15) u102 102),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1723,(R (R Z5808 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u117 Z2751 117),Z6818,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z251,Z3886,Z251,Z251⟩,⟨Z1128,(R (R Z5187 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1977,Z6066,Z1977,Z1977⟩,⟨(R u57 Z2921 57),Z7042,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4411 u60 60) u124 124),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1329,(R (R Z5465 u106 106) u109 109),Z1329,Z1329⟩,⟨Z2217,(R Z6338 u111 111),Z2217,Z2217⟩,⟨Z3244,Z7423,Z3244,Z3244⟩⟩,⟨⟨(R u78 Z695 78),Z4706,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1499,(R (R Z5678 u102 102) u126 126),Z1499,Z1499⟩,⟨Z2608,(R Z6530 u64 64),Z2608,Z2608⟩,⟨Z3495,Z7647,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3763,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5025 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1790,(R (R Z5854 u60 60) u124 124),Z1790,Z1790⟩,⟨Z2806,(R Z6883 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4114 u15 15) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u23 Z1155 23),Z5334,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2016,Z6130,Z2016,Z2016⟩,⟨(R u121 Z2940 121),(R Z7162 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4501 u60 60) u102 102) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1368,(R Z5504 u126 126),Z1368,Z1368⟩,⟨(R u112 Z2273 112),(R Z6390 u111 111),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3333,(R Z7460 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R Z755 u111 111),(R Z4905 u15 15),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R Z1548 u96 96) u126 126),(R (R Z5709 u106 106) u109 109),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2660,(R Z6567 u64 64),Z2660,Z2660⟩,⟨Z3566,(R Z7670 u111 111),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3803,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),(R (R Z5056 u15 15) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1825 4),Z5903,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2846 117),(R Z6970 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4282 u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1235,(R (R Z5387 u60 60) u124 124),Z1235,Z1235⟩,⟨Z2062,Z6202,Z2062,Z2062⟩,⟨(R u57 Z3010 57),(R Z7235 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4572 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1391,(R Z5542 u106 106),Z1391,Z1391⟩,⟨(R u112 (R u110 Z2491 110) 112),Z6450,(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3380,Z7510,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z849 65),(R Z4948 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R (R Z5750 u60 60) u124 124) u126 126),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2704,(R Z6642 u111 111),Z2704,Z2704⟩,⟨Z3615,(R Z7704 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R Z7786 u64 64),(R u65 Z21 65)⟩,⟨Z914,(R Z4975 u15 15),Z914,Z914⟩,⟨Z1659,(R (R (R Z5783 u60 60) u106 106) u124 124),Z1659,Z1659⟩,⟨(R u117 Z2737 117),Z6740,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3874,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1113,(R (R (R Z5154 u60 60) u106 106) u124 124),Z1113,Z1113⟩,⟨(R u53 Z1874 53),Z6010,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2906,(R Z7015 u64 64),Z2906,Z2906⟩⟩,⟨⟨Z456,(R Z4364 u126 126),Z456,Z456⟩,⟨Z1308,(R (R Z5428 u60 60) u124 124),Z1308,Z1308⟩,⟨Z2189,Z6294,Z2189,Z2189⟩,⟨(R (R Z3181 u46 46) u64 64),Z7336,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4644 u109 109) u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1459,(R (R (R Z5584 u60 60) u124 124) u126 126),Z1459,Z1459⟩,⟨Z2560,Z6493,Z2560,Z2560⟩,⟨Z3446,Z7612,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3726,(R Z7840 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),(R Z5008 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1735,(R (R Z5815 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u53 Z2755 53),Z6823,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z277 u102 102),(R (R Z4075 u15 15) u102 102),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u23 Z1134 23),(R (R Z5191 u60 60) u124 124),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z1985,Z6078,Z1985,Z1985⟩,⟨(R u57 Z2928 57),Z7077,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z531,(R Z4415 u126 126),Z531,Z531⟩,⟨Z1336,(R (R Z5478 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2225,(R Z6348 u64 64),Z2225,Z2225⟩,⟨(R Z3260 u111 111),Z7427,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u78 Z699 78),Z4718,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1504 32),(R (R Z5686 u102 102) u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2613,Z6538,Z2613,Z2613⟩,⟨Z3505,Z7653,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3780,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1013 68),(R (R Z5032 u15 15) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1797,(R (R (R Z5860 u60 60) u124 124) u126 126),Z1797,Z1797⟩,⟨(R u53 (R u23 Z2810 23) 53),Z6911,(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4158 u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R (R Z5353 u102 102) u106 106),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨(R Z2027 u111 111),Z6145,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2944 121),Z7191,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4510 u102 102),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1374,(R Z5521 u102 102),Z1374,Z1374⟩,⟨Z2310,Z6406,Z2310,Z2310⟩,⟨Z3341,(R Z7476 u111 111),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z785 78),(R Z4912 u15 15),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u32 Z1557 32),(R (R Z5715 u106 106) u126 126),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2666,Z6578,Z2666,Z2666⟩,⟨Z3577,(R Z7677 u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3823,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R Z5086 u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),Z5954,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2878,Z6975,Z2878,Z2878⟩⟩,⟨⟨Z384,(R (R Z4302 u60 60) u124 124),Z384,Z384⟩,⟨(R u57 Z1248 57),(R Z5396 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2073 112),(R Z6222 u111 111),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z3014 57),Z7243,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z619,(R (R Z4584 u106 106) u126 126),Z619,Z619⟩,⟨(R u32 Z1395 32),(R (R Z5549 u106 106) u126 126),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 (R u110 Z2495 110) 112),Z6457,(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨Z3386,(R Z7538 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z873,(R Z4952 u15 15),Z873,Z873⟩,⟨(R u32 Z1607 32),(R Z5757 u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2715,Z6654,Z2715,Z2715⟩,⟨Z3629,(R Z7715 u111 111),Z3629,Z3629⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R Z7726 u64 64),(R u1 Z8 1)⟩,⟨Z885,(R (R Z4958 u15 15) u109 109),Z885,Z885⟩,⟨(R u32 Z1614 32),(R (R Z5764 u106 106) u109 109),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2722 53),Z6682,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3830,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1084,Z5106,Z1084,Z1084⟩,⟨(R u68 Z1848 68),Z5974,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2885 u64 64),Z6982,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4310,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R Z5410 u126 126),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),Z6246,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3039 121),(R Z7271 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4610 u60 60) u124 124),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1418 u60 60),Z5558,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u112 Z2500 112),Z6469,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3417,Z7570,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,Z7801,(R u65 Z26 65)⟩,⟨Z941,(R (R (R Z4992 u15 15) u102 102) u106 106),Z941,Z941⟩,⟨(R u65 Z1694 65),(R (R Z5788 u106 106) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2742 117),Z6767,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3879,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1118,(R Z5163 u126 126),Z1118,Z1118⟩,⟨(R (R Z1919 u102 102) u109 109),Z6030,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨Z2911,Z7025,Z2911,Z2911⟩⟩,⟨⟨(R u78 Z472 78),(R Z4382 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1316,(R (R Z5446 u102 102) u109 109),Z1316,Z1316⟩,⟨Z2200,Z6309,Z2200,Z2200⟩,⟨Z3230,Z7344,Z3230,Z3230⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z4683 u60 60) u124 124),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1476,(R (R Z5668 u102 102) u106 106),Z1476,Z1476⟩,⟨Z2582,Z6506,Z2582,Z2582⟩,⟨Z3475,Z7634,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3735,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z5016 u15 15) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5831 u109 109),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u53 Z2760 53),Z6833,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z322,(R (R Z4092 u15 15) u109 109),Z322,Z322⟩,⟨(R u23 Z1143 23),(R Z5319 u109 109),(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨Z1998,(R Z6100 u64 64),Z1998,Z1998⟩,⟨(R u121 Z2933 121),Z7112,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z541,Z4420,Z541,Z541⟩,⟨Z1341,(R (R Z5486 u109 109) u126 126),Z1341,Z1341⟩,⟨(R Z2238 u111 111),Z6362,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3317,Z7434,Z3317,Z3317⟩⟩,⟨⟨Z739,(R (R Z4725 u60 60) u124 124),Z739,Z739⟩,⟨(R u32 Z1513 32),(R (R (R Z5702 u60 60) u102 102) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2639,Z6549,Z2639,Z2639⟩,⟨Z3534,(R Z7659 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3789,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1030 53),(R Z5047 u15 15),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1813,(R (R (R Z5866 u60 60) u124 124) u126 126),Z1813,Z1813⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z6945 u64 64),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4186,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1224,(R Z5371 u126 126),Z1224,Z1224⟩,⟨Z2034,(R Z6166 u64 64),Z2034,Z2034⟩,⟨(R u57 Z2953 57),Z7227,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4542 u60 60) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1381,(R Z5531 u102 102),Z1381,Z1381⟩,⟨Z2321,Z6422,Z2321,Z2321⟩,⟨Z3357,Z7490,Z3357,Z3357⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4920 u15 15),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1566,(R (R (R Z5729 u60 60) u109 109) u124 124),Z1566,Z1566⟩,⟨Z2679,Z6606,Z2679,Z2679⟩,⟨Z3591,Z7689,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R Z7753 u64 64),(R u1 Z12 1)⟩,⟨Z897,(R (R Z4964 u15 15) u126 126),Z897,Z897⟩,⟨(R u32 Z1623 32),(R Z5775 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2727 53),(R (R Z6706 u64 64) u111 111),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3839,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1093,Z5114,Z1093,Z1093⟩,⟨(R u68 Z1857 68),Z5986,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2895,(R Z6991 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z424 65),(R Z4337 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5415 u60 60) u124 124) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),Z6258,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7290 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4620,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5565 u109 109),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6474,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3424,Z7580,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,Z7818,(R u65 Z30 65)⟩,⟨(R Z964 u87 87),(R (R Z4998 u15 15) u102 102),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1706,(R Z5795 u109 109),Z1706,Z1706⟩,⟨(R u117 Z2747 117),Z6800,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z244,Z3883,Z244,Z244⟩,⟨Z1125,(R (R Z5180 u60 60) u124 124),Z1125,Z1125⟩,⟨(R Z1945 u46 46),Z6057,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2918 57),(R (R Z7035 u64 64) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4408,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1325,(R Z5456 u109 109),Z1325,Z1325⟩,⟨Z2208,Z6322,Z2208,Z2208⟩,⟨(R Z3234 u64 64),(R Z7397 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4697 u60 60) u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1496,(R Z5675 u102 102),Z1496,Z1496⟩,⟨Z2602,(R Z6522 u111 111),Z2602,Z2602⟩,⟨Z3489,(R Z7642 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3741,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5020 u15 15) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1787,(R (R (R (R Z5835 u60 60) u109 109) u124 124) u126 126),Z1787,Z1787⟩,⟨(R u117 Z2780 117),Z6857,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z332 u87 87),(R (R (R Z4110 u15 15) u60 60) u124 124),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u23 Z1151 23),(R Z5330 u106 106),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2009,Z6122,Z2009,Z2009⟩,⟨(R u121 Z2937 121),Z7118,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4480 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1363,Z5498,Z1363,Z1363⟩,⟨(R Z2264 u48 48),Z6377,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3323,(R Z7443 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z748,(R Z4730 u126 126),Z748,Z748⟩,⟨(R u78 Z1532 78),(R (R (R Z5706 u60 60) u102 102) u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2649,Z6562,Z2649,Z2649⟩,⟨Z3540,(R Z7666 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3799,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R Z5053 u15 15),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z1817,(R (R Z5870 u60 60) u124 124),Z1817,Z1817⟩,⟨(R u117 Z2835 117),Z6964,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4260,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R (R Z5379 u60 60) u106 106) u124 124),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R Z2055 u48 48),Z6182,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2981 121),Z7231,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4556 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1388,(R (R Z5539 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2418,(R Z6438 u111 111),Z2418,Z2418⟩,⟨Z3375,Z7503,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z840 65),(R Z4941 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1592,(R (R Z5744 u60 60) u124 124),Z1592,Z1592⟩,⟨Z2693,(R Z6626 u64 64),Z2693,Z2693⟩,⟨Z3596,(R Z7696 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3671,(R Z7768 u64 64),(R u1 Z16 1)⟩,⟨Z908,(R (R Z4969 u15 15) u106 106),Z908,Z908⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R (R Z5780 u60 60) u106 106) u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2732 53),Z6724,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3866,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1103,(R Z5137 u102 102),Z1103,Z1103⟩,⟨(R u68 Z1863 68),Z5998,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2903,Z7009,Z2903,Z2903⟩⟩,⟨⟨Z436,(R (R Z4357 u60 60) u124 124),Z436,Z436⟩,⟨Z1300,(R Z5421 u106 106),Z1300,Z1300⟩,⟨(R Z2157 u46 46),(R Z6282 u111 111),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7332,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4640 u60 60) u109 109) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5576,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6490 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3441,Z7595,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R Z7830 u111 111),(R u65 Z34 65)⟩,⟨(R Z969 u87 87),(R (R Z5002 u15 15) u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1724,(R (R Z5811 u60 60) u124 124),Z1724,Z1724⟩,⟨(R u117 Z2752 117),Z6819,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z3963 u60 60) u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u23 Z1130 23),(R Z5188 u126 126),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z1981,Z6070,Z1981,Z1981⟩,⟨(R u57 Z2922 57),Z7048,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z525,(R (R Z4412 u60 60) u124 124),Z525,Z525⟩,⟨Z1330,(R (R (R Z5470 u60 60) u106 106) u124 124),Z1330,Z1330⟩,⟨Z2219,Z6342,Z2219,Z2219⟩,⟨Z3246,Z7424,Z3246,Z3246⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z4708,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1500,(R (R Z5683 u102 102) u109 109),Z1500,Z1500⟩,⟨Z2609,Z6533,Z2609,Z2609⟩,⟨Z3496,(R Z7649 u111 111),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3775,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z5026 u15 15) u60 60) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1791,(R Z5855 u126 126),Z1791,Z1791⟩,⟨(R u53 Z2807 53),Z6895,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4116 u15 15) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1182,(R (R Z5337 u60 60) u124 124),Z1182,Z1182⟩,⟨Z2022,Z6134,Z2022,Z2022⟩,⟨(R u121 Z2941 121),(R (R Z7171 u64 64) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4502 u60 60) u102 102) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1370,Z5505,Z1370,Z1370⟩,⟨(R u112 Z2275 112),Z6394,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3335,(R Z7467 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R Z756 u111 111),(R Z4907 u15 15),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1553,(R Z5712 u106 106),Z1553,Z1553⟩,⟨Z2661,(R Z6568 u64 64),Z2661,Z2661⟩,⟨Z3570,(R Z7672 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3805,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),Z5074,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1827 4),Z5914,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2857 u87 87),Z6972,(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u68 Z377 68),Z4296,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1239 57),(R Z5388 u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2064 112),Z6206,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z3011 57),(R Z7237 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z595,(R (R (R Z4577 u60 60) u106 106) u124 124),Z595,Z595⟩,⟨Z1392,(R (R Z5543 u106 106) u109 109),Z1392,Z1392⟩,⟨(R u112 (R u110 Z2492 110) 112),Z6453,(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨Z3382,(R Z7511 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4949 u15 15) u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5751 u60 60) u124 124),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2705,Z6646,Z2705,Z2705⟩,⟨Z3619,(R Z7711 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R Z7794 u111 111),(R u65 Z22 65)⟩,⟨Z915,(R (R (R Z4976 u15 15) u60 60) u124 124),Z915,Z915⟩,⟨(R u1 Z1663 1),(R (R Z5784 u106 106) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2738 117),Z6742,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3875,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1114,(R (R Z5155 u106 106) u126 126),Z1114,Z1114⟩,⟨(R u53 Z1879 53),(R Z6018 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2907,Z7016,Z2907,Z2907⟩⟩,⟨⟨(R Z461 u14 14),Z4366,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1310,(R Z5429 u126 126),Z1310,Z1310⟩,⟨Z2194,Z6298,Z2194,Z2194⟩,⟨(R (R Z3182 u46 46) u64 64),Z7337,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4646 u109 109),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1469,(R (R Z5585 u60 60) u124 124),Z1469,Z1469⟩,⟨Z2573,Z6494,Z2573,Z2573⟩,⟨Z3469,(R Z7615 u111 111),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3727,(R (R Z7841 u64 64) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R Z5009 u15 15) u60 60) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1736,(R Z5816 u126 126),Z1736,Z1736⟩,⟨(R u53 Z2756 53),Z6824,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z281,(R (R Z4081 u15 15) u106 106),Z281,Z281⟩,⟨(R u23 Z1135 23),(R Z5192 u126 126),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z1986,Z6082,Z1986,Z1986⟩,⟨(R u57 Z2929 57),(R Z7081 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z532,(R Z4416 u126 126),Z532,Z532⟩,⟨Z1337,(R Z5479 u126 126),Z1337,Z1337⟩,⟨Z2230,Z6350,Z2230,Z2230⟩,⟨(R Z3261 u111 111),Z7428,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z732,(R (R (R Z4721 u60 60) u124 124) u126 126),Z732,Z732⟩,⟨Z1505,(R Z5694 u102 102),Z1505,Z1505⟩,⟨Z2618,Z6541,Z2618,Z2618⟩,⟨Z3506,Z7654,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3782,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z1015 68),(R (R (R (R Z5033 u15 15) u60 60) u109 109) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1799,(R (R Z5861 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u53 Z2817 53),(R Z6916 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4174,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1195,(R (R (R Z5360 u60 60) u102 102) u124 124),Z1195,Z1195⟩,⟨(R Z2028 u111 111),Z6146,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2945 121),Z7197,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4511 u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1375,(R (R Z5522 u102 102) u106 106),Z1375,Z1375⟩,⟨(R Z2316 u46 46),Z6409,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3351,(R Z7478 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4913 u15 15) u109 109),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u32 (R u23 Z1558 23) 32),(R Z5716 u106 106),(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨Z2667,Z6582,Z2667,Z2667⟩,⟨Z3579,(R Z7679 u111 111),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3826,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1070 u87 87),Z5087,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u4 Z1834 4),Z5958,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2880 u64 64),Z6976,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4303 u60 60) u124 124),Z387,Z387⟩,⟨(R u121 Z1265 121),(R (R Z5405 u60 60) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 Z2076 112),Z6226,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3015 57),(R Z7245 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4585 u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1396,(R Z5550 u106 106),Z1396,Z1396⟩,⟨(R u112 (R u110 Z2496 110) 112),Z6458,(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨Z3390,(R (R Z7565 u64 64) u111 111),Z3390,Z3390⟩⟩,⟨⟨Z875,(R (R Z4954 u15 15) u102 102),Z875,Z875⟩,⟨(R u32 Z1608 32),(R (R (R Z5758 u60 60) u106 106) u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2716 u124 124),(R Z6662 u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3632,(R Z7717 u64 64),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30666 ok30666)
