import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s31761 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195205) (lf 7010456379322219577356) (lf 155653)) (node (lf 8486285992611741450374) (lf 138547525812308) (lf 6936723459416915230756) (lf 8486285992611741450374)) (node (lf 6107537483) (lf 138546787221548) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 1022421578413490188) (lf 1958125) (lf 1958125))) (node (node (lf 1646761) (lf 3539315) (lf 7010456380421731205134) (lf 1646761)) (node (lf 8781442908838841073806) (lf 5637505052) (lf 8117540273311982485564) (lf 8781442908838841073806)) (node (lf 102762974726246480931749908) (lf 837769592960401462) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023635) (lf 1022418280549646358) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 15033491552) (lf 7969786154746709934100) (lf 12013723795)) (node (lf 3825655833) (lf 1135033558256893980) (lf 3825655833) (lf 3825655833)) (node (lf 9224362949183415074970) (lf 963883575726948428) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1121531562716496056) (lf 1130504672680280102) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 51129505521691) (lf 1008906381149601846) (lf 8117288053041151606810) (lf 51129505521691)) (node (lf 12819308705) (lf 117661569302606) (lf 12819308705) (lf 12819308705)) (node (lf 53332555800609) (lf 126450683117652) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162391) (lf 1022438074443595838) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3490127) (lf 8560009903114404757516) (lf 1597575)) (node (lf 11879653543) (lf 1135026961791287386) (lf 8560145024297365651492) (lf 11879653543)) (node (lf 12249124504285601153036) (lf 1144037459110920236) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8389501029) (lf 1022407284896333838) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624369291) (lf 3441023) (lf 6936804512115580141582) (lf 13624369291)) (node (lf 1450129) (lf 1135007169977434140) (lf 8560289170271767347292) (lf 1450129)) (node (lf 135804250415255) (lf 8486466144289054965814) (lf 135804250415255) (lf 135804250415255)) (node (lf 1024117) (lf 1022408385213284378) (lf 1024117) (lf 1024117))) (node (node (lf 10256632912558071889926) (lf 100064484048940) (lf 8191210134026410508308) (lf 10256632912558071889926)) (node (lf 94905178124558541550600218) (lf 16912449580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057741) (lf 1117012562409111628) (lf 68725987057741) (lf 68725987057741)) (node (lf 1139548161054703836) (lf 1130504673351368752) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51131384569869) (lf 102263507681338) (lf 7010609509406131847194) (lf 51131384569869)) (node (lf 55530505150531) (lf 123159664394326) (lf 55530505150531) (lf 55530505150531)) (node (lf 811075) (lf 1135024762163855446) (lf 811075) (lf 811075)) (node (lf 3522851) (lf 1022439174492110918) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1613957) (lf 3473755) (lf 7010591487311040937996) (lf 1613957)) (node (lf 11745452171) (lf 139647037456484) (lf 8191210143922015158310) (lf 11745452171)) (node (lf 122609439662223) (lf 837765193840148526) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958063) (lf 1022435872199081998) (lf 1958063) (lf 1958063))) (node (node (lf 113811198713999) (lf 102258473926661) (lf 6125012668180596998164) (lf 113811198713999)) (node (lf 11363716799950966112292) (lf 136347495530524) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 66526963769429) (lf 9371981917422762115126) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 1022420480244023328) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797333) (lf 6711246853) (lf 6051252714582900473878) (lf 2214797333)) (node (lf 8389107771) (lf 12214435894) (lf 8389107771) (lf 8389107771)) (node (lf 53332690034767) (lf 981897974504915022) (lf 53332690034767) (lf 53332690034767)) (node (lf 9408965512754617893054) (lf 1022421581366280248) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 87650737709102135901454371) (lf 123154228576332) (lf 8117306070738196004896) (lf 87650737709102135901454371)) (node (lf 98531217785703672605851654) (lf 16912449636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 9372063002007264231514) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506479) (lf 5903597691702104670220) (lf 3506479) (lf 3506479)))) (node (node (node (lf 598057) (lf 3539303) (lf 8191246158425383026700) (lf 598057)) (node (lf 34637904994319) (lf 622620) (lf 7010609525898806263864) (lf 34637904994319)) (node (lf 6107619411) (lf 1144009971320127534) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 1130506870495608852) (lf 958547) (lf 958547))) (node (node (lf 1187983) (lf 1105964) (lf 8117288049742616723476) (lf 1187983)) (node (lf 105015777091751) (lf 117654455762972) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117015867454455960) (lf 1135009369000935482) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121131097) (lf 1022420480512458788) (lf 8121131097) (lf 8121131097))) (node (node (lf 7969822190145161576596) (lf 927837189810274350) (lf 7969822184643240591382) (lf 7969822190145161576596)) (node (lf 1432213954964701238) (lf 123157785346106) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 122610245099727) (lf 1135020364117344334) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178761) (lf 1130512370738184252) (lf 3178761) (lf 3178761))) (node (node (lf 56628003266595) (lf 1135020364721520718) (lf 8117414157129253093408) (lf 56628003266595)) (node (lf 7047028807) (lf 1135007169977434156) (lf 7047028807) (lf 7047028807)) (node (lf 15638257833) (lf 138001326563388) (lf 15638257833) (lf 15638257833)) (node (lf 3522871) (lf 7305577262904345001996) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 8559982881516640485388) (lf 155659)) (node (lf 1384489) (lf 981902375571374166) (lf 6936768495413189017636) (lf 1384489)) (node (lf 13893198019) (lf 1144027563506122796) (lf 13893198019) (lf 13893198019)) (node (lf 1941675) (lf 1022435872064864268) (lf 1941675) (lf 1941675))) (node (node (lf 1812045835) (lf 3187075) (lf 7969714093854136991758) (lf 1812045835)) (node (lf 1450033) (lf 126450682658844) (lf 8117450202418946539582) (lf 1450033)) (node (lf 52232775720983) (lf 927841584031563830) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056371) (lf 1022421579084578838) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 15436128358) (lf 7231952420594004721684) (lf 7748434236364146507923)) (node (lf 12416639145) (lf 1144052852273938460) (lf 12416639145) (lf 12416639145)) (node (lf 53332555817037) (lf 117653516222540) (lf 53332555817037) (lf 53332555817037)) (node (lf 1040507) (lf 1022421580158320678) (lf 1040507) (lf 1040507))) (node (node (lf 33537051025421) (lf 1035927978913873974) (lf 8117306067439661121562) (lf 33537051025421)) (node (lf 12685025441) (lf 136353267253326) (lf 12685025441) (lf 12685025441)) (node (lf 15101321437) (lf 1117019159478976596) (lf 15101321437) (lf 15101321437)) (node (lf 3293463) (lf 1044959920871243838) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3490133) (lf 7231862344203410636812) (lf 1335443)) (node (lf 12416524453) (lf 123152013983749) (lf 8117360117232259432486) (lf 12416524453)) (node (lf 52232104534087) (lf 1144040757645852716) (lf 52232104534087) (lf 52232104534087)) (node (lf 8389500973) (lf 1130500273023090702) (lf 8389500973) (lf 8389500973))) (node (node (lf 42333143932939) (lf 3178881) (lf 8191210130727875624974) (lf 42333143932939)) (node (lf 417827) (lf 963872580610506780) (lf 417827) (lf 417827)) (node (lf 9076798002144061571270) (lf 981884781036519478) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980582645) (lf 1022424877887946778) (lf 16980582645) (lf 16980582645))) (node (node (lf 118207768879251) (lf 102263641554988) (lf 8560172037099036901396) (lf 118207768879251)) (node (lf 103916399648923) (lf 11677564974) (lf 103916399648923) (lf 103916399648923)) (node (lf 51132995575837) (lf 1035951066443415628) (lf 51132995575837) (lf 51132995575837)) (node (lf 9335178535360133824700) (lf 1022421580829409328) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1318945) (lf 1035930177937129530) (lf 7969849208440028119066) (lf 1318945)) (node (lf 55531042054213) (lf 139652339056726) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859747) (lf 9372062999808240975958) (lf 1859747) (lf 1859747)) (node (lf 3211559) (lf 1022438076188426328) (lf 3211559) (lf 3211559)))) (node (node (node (lf 581639) (lf 3318163) (lf 7010609501709550452748) (lf 581639)) (node (lf 24741897609229) (lf 1144040758115811430) (lf 8117396151526836600880) (lf 24741897609229)) (node (lf 1695945) (lf 9297996778346138517550) (lf 1695945) (lf 1695945)) (node (lf 17114718415) (lf 1022439170734014478) (lf 17114718415) (lf 17114718415))) (node (node (lf 927837190414786694) (lf 5637373957) (lf 7010456383720266088468) (lf 927837190414786694)) (node (lf 1499191) (lf 113256409186332) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 981886979388571706) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130743) (lf 1022424878290599968) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972959257) (lf 126452897726508) (lf 7969714098252183502870) (lf 5972959257)) (node (lf 4094009373) (lf 119858981978166) (lf 4094009373) (lf 4094009373)) (node (lf 69825498701903) (lf 1135020364117213262) (lf 69825498701903) (lf 69825498701903)) (node (lf 8389599329) (lf 1022438074040942648) (lf 8389599329) (lf 8389599329))) (node (node (lf 8338730055520019054755) (lf 126452763508812) (lf 7305658338692754096160) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 139653412798566) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076843046387410583718) (lf 1144037459110953056) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244337) (lf 7010402336126691033100) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253511) (lf 3359083) (lf 8191345237617185357836) (lf 1253511)) (node (lf 91277957943849737030778894) (lf 14630469660) (lf 8560145035292481929272) (lf 91277957943849737030778894)) (node (lf 14698569923) (lf 9150566940944269787182) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 1022435872601735188) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 12214919222) (lf 6493992585651732906004) (lf 11879587985)) (node (lf 105015642841255) (lf 119853479051292) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961290) (lf 9150566947541339553850) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66527500640313) (lf 1022424878559035428) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50031738707979) (lf 1008901983103090734) (lf 8117423158830949711894) (lf 50031738707979)) (node (lf 12819292335) (lf 138550948364346) (lf 12819292335) (lf 12819292335)) (node (lf 9371954918371161194702) (lf 981902372551442516) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3293449) (lf 990895278759051324) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120682653817520134) (lf 119852807913477) (lf 8117423164328507850784) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 102260219002924) (lf 13490512069) (lf 13490512069)) (node (lf 16712016041) (lf 1022398488668962828) (lf 16712016041) (lf 16712016041)) (node (lf 3309881) (lf 8559955859918876213260) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 6789122472035066576908) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1035945571099918422) (lf 7010591500505180471332) (lf 7046766631)) (node (lf 14698504331) (lf 126450682986540) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 1130525561656688652) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 3416479) (lf 7969732108252646506510) (lf 9597722763)) (node (lf 11215841098488869093392) (lf 819750793317302300) (lf 8560280146579838173246) (lf 11215841098488869093392)) (node (lf 103367511432038939215151174) (lf 8043708257722201391158) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056518695862450) (lf 1022435872735952918) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5704458261) (lf 16912523388) (lf 7010609506107596963860) (lf 5704458261)) (node (lf 136901614297241) (lf 622636) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718605909) (lf 126450682986572) (lf 68725718605909) (lf 68725718605909)) (node (lf 2089211) (lf 1130512369261789222) (lf 2089211) (lf 2089211))) (node (node (lf 33537319477269) (lf 1144014369970962486) (lf 6789194537325686030362) (lf 33537319477269)) (node (lf 104466222547104) (lf 14630469716) (lf 104466222547104) (lf 104466222547104)) (node (lf 15101321377) (lf 1144050653250650196) (lf 15101321377) (lf 15101321377)) (node (lf 3490077) (lf 1022438074846249028) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3178841) (lf 7969741114352389636108) (lf 1089541)) (node (lf 15637881001) (lf 1135030260460388448) (lf 7969822193439333613606) (lf 15637881001)) (node (lf 12322920488879339945998) (lf 6863008546213539004462) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449927759) (lf 1022420479036063758) (lf 7449927759) (lf 7449927759))) (node (node (lf 81000833945388945089052676) (lf 100064484048903) (lf 6051207677487115059220) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 1144016568389681180) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 9298167919530025418806) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 1022407286104293408) (lf 8121147495) (lf 8121147495))) (node (node (lf 963853893275631750) (lf 5637505029) (lf 8191345242015231868948) (lf 963853893275631750)) (node (lf 9224227824150620029098) (lf 119858445107246) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553499295962) (lf 138546787418188) (lf 138553499295962) (lf 138553499295962)) (node (lf 8523735103) (lf 1022425978875985968) (lf 8523735103) (lf 8523735103))) (node (node (lf 1297089471455658008) (lf 1144016568994218042) (lf 8117540254620284813338) (lf 1297089471455658008)) (node (lf 109964384813188) (lf 138553095848026) (lf 109964384813188) (lf 109964384813188)) (node (lf 107598678076771388835266596) (lf 9298167939321234718810) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326247) (lf 1130525566756962392) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1630343) (lf 3424613) (lf 7231979437793722482700) (lf 1630343)) (node (lf 59926403915789) (lf 1144050653720461432) (lf 7969849220534656024624) (lf 59926403915789)) (node (lf 1843401) (lf 1135002771931103278) (lf 1843401) (lf 1843401)) (node (lf 16040927409) (lf 1022401787740766228) (lf 16040927409) (lf 16040927409))) (node (node (lf 2214731791) (lf 123151744991239) (lf 8559982885914686996500) (lf 2214731791)) (node (lf 31339772698647) (lf 123151745450012) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043033) (lf 1144016568389828666) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577781975) (lf 1130524463487221792) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393367) (lf 138547391594540) (lf 7010501420816051503126) (lf 12416393367)) (node (lf 16980091067) (lf 136351656640566) (lf 16980091067) (lf 16980091067)) (node (lf 69825364418639) (lf 9150548944137946316878) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195139) (lf 855787289937690684) (lf 3195139) (lf 3195139))) (node (node (lf 6778363941) (lf 138547391594572) (lf 8117360113933724549152) (lf 6778363941)) (node (lf 7896134315035445444742) (lf 819750793317302316) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498697) (lf 1117019159478976612) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424565) (lf 5903624713299868942348) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253509) (lf 3539307) (lf 7010429358823966933006) (lf 1253509)) (node (lf 105015240155279) (lf 16643981340) (lf 8117540271112959230008) (lf 105015240155279)) (node (lf 46734814781461) (lf 9371954891426951331886) (lf 46734814781461) (lf 46734814781461)) (node (lf 111830139851395718072385586) (lf 1130525562193559572) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1543675923) (lf 1089612) (lf 8117306064141126238228) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1035951066443415580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350227) (lf 9298167921729048674362) (lf 122610379350227) (lf 122610379350227)) (node (lf 136905641238745) (lf 1130522264732368932) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 119857170497674) (lf 1116988374160179246) (lf 8560289131788860375062) (lf 119857170497674)) (node (lf 140200551866551) (lf 14362001484) (lf 140200551866551) (lf 140200551866551)) (node (lf 1144037465621446862) (lf 119853479051348) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3244301) (lf 1130525564877914172) (lf 3244301) (lf 3244301))) (node (node (lf 100617059377319) (lf 6711574533) (lf 8560172043696106668064) (lf 100617059377319)) (node (lf 1646789) (lf 102261292744748) (lf 1646789) (lf 1646789)) (node (lf 892971) (lf 1022407284762116108) (lf 892971) (lf 892971)) (node (lf 3473723) (lf 7969669056758351577100) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 7305631306099873546252) (lf 1597573)) (node (lf 3825606697) (lf 1008926172358901850) (lf 8117414159328276348964) (lf 3825606697)) (node (lf 51132458688525) (lf 1117010363385823276) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056363) (lf 1022399588314824718) (lf 2056363) (lf 2056363))) (node (node (lf 10403045515) (lf 3539325) (lf 8191102044336818536462) (lf 10403045515)) (node (lf 11879702673) (lf 100060658843676) (lf 8191345268403510935620) (lf 11879702673)) (node (lf 122610110881991) (lf 1116992771199762486) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131093) (lf 1130525562327777302) (lf 8121131093) (lf 8121131093))) (node (node (lf 83572884127876) (lf 17046683655) (lf 8191201126827155750932) (lf 83572884127876)) (node (lf 1531963) (lf 14630469676) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 1035945568885194828) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389369917) (lf 1130524463889874982) (lf 8389369917) (lf 8389369917))) (node (node (lf 51131384602653) (lf 102263507550266) (lf 8117360110635189665818) (lf 51131384602653)) (node (lf 13356277955) (lf 16643981396) (lf 13356277955) (lf 13356277955)) (node (lf 15101272225) (lf 1008923970986836054) (lf 15101272225) (lf 15101272225)) (node (lf 3244321) (lf 1044959921273897028) (lf 3244321) (lf 3244321)))) (node (node (node (lf 565253) (lf 3342681) (lf 7010555458514021908492) (lf 565253)) (node (lf 3154468899) (lf 138546787418117) (lf 8191201136722760400934) (lf 3154468899)) (node (lf 14966972615) (lf 819750796404375598) (lf 14966972615) (lf 14966972615)) (node (lf 7449731119) (lf 1022424877082640398) (lf 7449731119) (lf 7449731119))) (node (node (lf 9961448974183116652550) (lf 8925839388) (lf 7010438369321756573716) (lf 9961448974183116652550)) (node (lf 4094107685) (lf 119852807847964) (lf 4094107685) (lf 4094107685)) (node (lf 66526426882133) (lf 1135007169977810998) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800663) (lf 1022413883174158368) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677910037) (lf 117656670355500) (lf 7010456384819777716246) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 136351119769646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16913244378) (lf 1135043453861691468) (lf 16913244378) (lf 16913244378)) (node (lf 1148555360443678942) (lf 1130524464560963632) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15100813465) (lf 117656804573260) (lf 6789140497428692369440) (lf 15100813465)) (node (lf 1630279) (lf 138553498501216) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 1144034160576069722) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522861) (lf 1044959922884509788) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335889) (lf 3359079) (lf 8191210129628363997196) (lf 335889)) (node (lf 1433647) (lf 360476) (lf 8117450194722365145136) (lf 1433647)) (node (lf 5839167571) (lf 1008901980485746734) (lf 5839167571) (lf 5839167571)) (node (lf 1941681) (lf 1022413882368851988) (lf 1941681) (lf 1941681))) (node (node (lf 3288604689) (lf 136347495137285) (lf 6936696429023057936404) (lf 3288604689)) (node (lf 93696104730989123407855638) (lf 138546787287068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905540248) (lf 9371873833230728282170) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147449) (lf 1022408385884373028) (lf 8121147449) (lf 8121147449))) (node (node (lf 14563877013) (lf 819750798618968110) (lf 8191102048734865047574) (lf 14563877013)) (node (lf 69823216705591) (lf 113262180548666) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862875) (lf 9150566958536455831630) (lf 140202833862875) (lf 140202833862875)) (node (lf 3482023) (lf 1022424880169648188) (lf 3482023) (lf 3482023))) (node (node (lf 11074289796) (lf 139646903238732) (lf 8117396142730743578656) (lf 11074289796)) (node (lf 8486466157489704943750) (lf 1144009971319816236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757367775272) (lf 1144052852273938532) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3408183) (lf 6789068428839538032652) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384593) (lf 3391859) (lf 7305586271203111387150) (lf 1384593)) (node (lf 105015105872015) (lf 100059182366748) (lf 8117423179721670639676) (lf 105015105872015)) (node (lf 51132995510293) (lf 9298276001523035996206) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007251) (lf 1022408384944848918) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 1089620) (lf 8117315071340380995604) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 136347495727132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 1144016568390025274) (lf 122610245001371) (lf 122610245001371)) (node (lf 1121531563521933528) (lf 1044959919126413348) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 981886983751221386) (lf 837769595174993974) (lf 6936696432321592819738) (lf 981886983751221386)) (node (lf 12819341497) (lf 16643981388) (lf 12819341497) (lf 12819341497)) (node (lf 6510338137) (lf 123152013983828) (lf 6510338137) (lf 6510338137)) (node (lf 3260687) (lf 1022424880303865918) (lf 3260687) (lf 3260687))) (node (node (lf 127005338427555) (lf 126452897726548) (lf 8117540257918819696672) (lf 127005338427555)) (node (lf 1908937) (lf 5637767212) (lf 1908937) (lf 1908937)) (node (lf 811083) (lf 1130500272888872972) (lf 811083) (lf 811083)) (node (lf 3309887) (lf 6125012663782550487052) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 286725) (lf 3293509) (lf 7969687071156861091852) (lf 286725)) (node (lf 8486322021408760414342) (lf 139646433132549) (lf 7010510435711887654948) (lf 8486322021408760414342)) (node (lf 6107553867) (lf 139646433067052) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 1022424876948422668) (lf 1941731) (lf 1941731))) (node (node (lf 7379454317793767374980) (lf 3252619) (lf 7969687072256372719630) (lf 7379454317793767374980)) (node (lf 8781505959783715651726) (lf 117653515894812) (lf 8191327249606954909756) (lf 8781505959783715651726)) (node (lf 102762974726248130400518164) (lf 9150422830154240180278) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023603) (lf 846759199962005526) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 819205) (lf 8117360107336654782484) (lf 14161207443)) (node (lf 8120639543) (lf 1144040757645852700) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956382669815962) (lf 1035941170838618188) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121530463204868280) (lf 846767996055027750) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15944730714125) (lf 100064484425782) (lf 8191075029336124031002) (lf 15944730714125)) (node (lf 12819243169) (lf 119860592590926) (lf 12819243169) (lf 12819243169)) (node (lf 6510321697) (lf 136347495727188) (lf 6510321697) (lf 6510321697)) (node (lf 3211543) (lf 1130524465500487742) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3375445) (lf 6125057699778824273932) (lf 1204363)) (node (lf 12416524455) (lf 1135026961925505114) (lf 8117450188125295378468) (lf 12416524455)) (node (lf 100344827939107644646129676) (lf 138546787418156) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 1022408384407977998) (lf 7315693645) (lf 7315693645))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 8117414147233648443406) (lf 7453250302387237781643)) (node (lf 1466419) (lf 1144014369366392860) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 9150548930943806783542) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564565) (lf 1022413882771505178) (lf 7852564565) (lf 7852564565))) (node (node (lf 10256777027746147745798) (lf 100064618266668) (lf 8560145015501272629268) (lf 10256777027746147745798)) (node (lf 94905178115550791936065562) (lf 17046683692) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555702301) (lf 1135026961187029068) (lf 53332555702301) (lf 53332555702301)) (node (lf 1139548161054703804) (lf 846773493613166640) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 85837127663781805736280076) (lf 102261292744711) (lf 7969840201240773361690) (lf 85837127663781805736280076)) (node (lf 55531042021443) (lf 14362116182) (lf 55531042021443) (lf 55531042021443)) (node (lf 811043) (lf 1144031961552814166) (lf 811043) (lf 811043)) (node (lf 3195173) (lf 1130525565549002822) (lf 3195173) (lf 3195173)))) (node (node (node (lf 122887) (lf 3490139) (lf 7969822179145682452492) (lf 122887)) (node (lf 12550758563) (lf 1117019160485757030) (lf 8560145025396877279270) (lf 12550758563)) (node (lf 131405532684431) (lf 8043618181331607306286) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718439) (lf 1130522263255973902) (lf 17114718439) (lf 17114718439))) (node (node (lf 783705509597364358) (lf 5100503045) (lf 6493947549655459119124) (lf 783705509597364358)) (node (lf 11363716799950966112276) (lf 138546787221532) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 103971162662587912732344344) (lf 9298276005921082507318) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114800375) (lf 1130506871300915232) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825410069) (lf 8926298156) (lf 6125039690877872898070) (lf 3825410069)) (node (lf 33539064438813) (lf 113261912113206) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701915) (lf 1008919572671791182) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523849849) (lf 1022424879901212728) (lf 8523849849) (lf 8523849849))) (node (node (lf 11208532131) (lf 123154362794060) (lf 8191093047033168429088) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 17046683748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 9372081016405773746266) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522863) (lf 6124958620587021942796) (lf 3522863) (lf 3522863)))) (node (node (node (lf 79791760605869320014184452) (lf 3178857) (lf 8117540246923703418892) (lf 79791760605869320014184452)) (node (lf 61026184060943) (lf 13825064988) (lf 8117414170323392626744) (lf 61026184060943)) (node (lf 14698602707) (lf 9150548926545760272430) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 1022421578950361108) (lf 958515) (lf 958515))) (node (node (lf 10805715085) (lf 11678031918) (lf 8191075026037589147668) (lf 10805715085)) (node (lf 105015777091735) (lf 1035945568885194780) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 1144016568389894202) (lf 1794139) (lf 1794139)) (node (lf 8121032793) (lf 1130506871569350692) (lf 8121032793) (lf 8121032793))) (node (node (lf 1269787) (lf 95666437783598) (lf 8117396137233185439766) (lf 1269787)) (node (lf 12819325111) (lf 12483067962) (lf 12819325111) (lf 12819325111)) (node (lf 140202699612375) (lf 1144027563506303054) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211529) (lf 972880880249536572) (lf 3211529) (lf 3211529))) (node (node (lf 56628540203047) (lf 1135020364855738446) (lf 8191201133424225517600) (lf 56628540203047)) (node (lf 5973286981) (lf 1144014369366392876) (lf 5973286981) (lf 5973286981)) (node (lf 136904835915977) (lf 1022395190134030348) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178809) (lf 7969660049559096819724) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 286731) (lf 3260743) (lf 6051252709085342334988) (lf 286731)) (node (lf 2751782949) (lf 1008923973335646294) (lf 7010555471708161441828) (lf 2751782949)) (node (lf 14698537163) (lf 117653516222508) (lf 14698537163) (lf 14698537163)) (node (lf 1958115) (lf 1022438071088152588) (lf 1958115) (lf 1958115))) (node (node (lf 5033271307) (lf 3219847) (lf 8117288046444081840142) (lf 5033271307)) (node (lf 26941189365801) (lf 136347495268380) (lf 8560172060188781084734) (lf 26941189365801)) (node (lf 48934106488855) (lf 1008906378532192310) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 1022424877619511318) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 15436144742) (lf 7969822183543728963604) (lf 1220629)) (node (lf 12416639129) (lf 11677319212) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057755) (lf 119852807913548) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007707) (lf 1130507971215212582) (lf 1007707) (lf 1007707))) (node (node (lf 51129237069837) (lf 1135007169977434117) (lf 7010510430214329516058) (lf 51129237069837)) (node (lf 12416589985) (lf 138552290541646) (lf 12416589985) (lf 12416589985)) (node (lf 123710025212065) (lf 1135033558256894036) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326231) (lf 1130531062570352702) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3424599) (lf 8117306059743079727116) (lf 1597587)) (node (lf 15637749925) (lf 123154228609120) (lf 8191147093527231856678) (lf 15637749925)) (node (lf 43435743043599) (lf 1135043453861691436) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315497005) (lf 1022418280012775438) (lf 7315497005) (lf 7315497005))) (node (node (lf 42333143965709) (lf 3244417) (lf 8560145012202737745934) (lf 42333143965709)) (node (lf 3959873587) (lf 981886979388424220) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 8486484158687564480566) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16913465589) (lf 1022435873004388378) (lf 16913465589) (lf 16913465589))) (node (node (lf 118209782161559) (lf 5100634117) (lf 8117459186528457113620) (lf 118209782161559)) (node (lf 103916399583387) (lf 113261375242286) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556701) (lf 1135030259721961548) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089087) (lf 1130507971886301232) (lf 2089087) (lf 2089087))) (node (node (lf 53328528777233) (lf 1135009369605242938) (lf 8117423161029972967450) (lf 53328528777233)) (node (lf 55531042086981) (lf 123159932829786) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 9372081014206750490710) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 1130524467245318232) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1171591) (lf 3514795) (lf 7969840193544191967244) (lf 1171591)) (node (lf 26941055082509) (lf 1144040758250029158) (lf 8117414165925346115632) (lf 26941055082509)) (node (lf 1843407) (lf 9371783754641110941742) (lf 1843407) (lf 1843407)) (node (lf 17114718383) (lf 1130525561790906382) (lf 17114718383) (lf 17114718383))) (node (node (lf 927837190347636870) (lf 117656804573212) (lf 7969687075554907602964) (lf 927837190347636870)) (node (lf 34638441930791) (lf 1135020364117164060) (lf 34638441930791) (lf 34638441930791)) (node (lf 136904298930391) (lf 1008908577555447866) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783975) (lf 1022425977802244128) (lf 17114783975) (lf 17114783975))) (node (node (lf 5973155865) (lf 136347495268357) (lf 8117288050842128351254) (lf 5973155865)) (node (lf 8389107757) (lf 123157516910646) (lf 8389107757) (lf 8389107757)) (node (lf 52232909938767) (lf 1144027563506171982) (lf 52232909938767) (lf 52232909938767)) (node (lf 211114689265784) (lf 1130524465097834552) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 3020202019) (lf 126452897726540) (lf 7969741125347505913888) (lf 3020202019)) (node (lf 127008023060679) (lf 138555109113976) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 9298194964217533874272) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260721) (lf 7969633027961332547596) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1384583) (lf 3391851) (lf 8560280119092047478796) (lf 1384583)) (node (lf 97318524510375) (lf 15033171996) (lf 7969876246530466807864) (lf 97318524510375)) (node (lf 14698569875) (lf 9298140893534214635566) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 1022438071625023508) (lf 811091) (lf 811091))) (node (node (lf 1319057) (lf 12483338298) (lf 6936714443421567451156) (lf 1319057)) (node (lf 105015642841239) (lf 1117012562409111580) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357961242) (lf 9298140900131284402234) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643491687329514818043960) (lf 1130511269615927332) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 120409073868947) (lf 95666437914670) (lf 8191237156723686408214) (lf 120409073868947)) (node (lf 17114325175) (lf 139650460008506) (lf 17114325175) (lf 17114325175)) (node (lf 1008928926708973774) (lf 117654455763028) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326217) (lf 1022438074309378108) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120685952419553286) (lf 119855693643860) (lf 8560145022098342395936) (lf 88859811120685952419553286)) (node (lf 1646791) (lf 963872580610506796) (lf 1646791) (lf 1646791)) (node (lf 1117020816129196200) (lf 1022399588180606988) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3359035) (lf 5903633720499123699724) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 6936696424625011425292) (lf 1138821)) (node (lf 3288670245) (lf 1117010364392734806) (lf 7969822192339821985828) (lf 3288670245)) (node (lf 981897982089117834) (lf 136347495596076) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859787) (lf 1044959917515800588) (lf 1859787) (lf 1859787))) (node (node (lf 10403029131) (lf 3441021) (lf 7010510423617259749390) (lf 10403029131)) (node (lf 1369121227842846736) (lf 963865983540641820) (lf 8117459212916736180292) (lf 1369121227842846736)) (node (lf 103367511432038389123694614) (lf 9298086854736732602422) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 1022438071759241238) (lf 2007157) (lf 2007157))) (node (node (lf 5704491029) (lf 16912449543) (lf 7231970434992514236436) (lf 5704491029)) (node (lf 16711622825) (lf 13825065004) (lf 16711622825) (lf 16711622825)) (node (lf 51133398294557) (lf 136347495596108) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056411) (lf 1022435873809694758) (lf 2056411) (lf 2056411))) (node (node (lf 51129505521685) (lf 102259682131973) (lf 6936768489915630878746) (lf 51129505521685)) (node (lf 104465954111648) (lf 15033172052) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101305049) (lf 1144052852273938516) (lf 15101305049) (lf 15101305049)) (node (lf 3522845) (lf 1130524465903140932) (lf 3522845) (lf 3522845)))) (node (node (node (lf 106501) (lf 3211609) (lf 8117315066942334484492) (lf 106501)) (node (lf 1400875) (lf 126452763508836) (lf 8117396146029278461990) (lf 1400875)) (node (lf 13893198023) (lf 819750794793762862) (lf 13893198023) (lf 13893198023)) (node (lf 7449927727) (lf 1130506870092955662) (lf 7449927727) (lf 7449927727))) (node (node (lf 79174300680324) (lf 1089564) (lf 6124994653782087483412) (lf 79174300680324)) (node (lf 12550824099) (lf 113254932774940) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 9371954895824997842998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 1130493677161185312) (lf 8121147479) (lf 8121147479))) (node (node (lf 963870386017198214) (lf 8926167084) (lf 8560280123490093989908) (lf 963870386017198214)) (node (lf 9224227824150620029082) (lf 123156980039726) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15034196186) (lf 139646433263692) (lf 15034196186) (lf 15034196186)) (node (lf 8523604031) (lf 1130512369932877872) (lf 8523604031) (lf 8523604031))) (node (node (lf 1297089471455658000) (lf 113258623778892) (lf 8191345245313766752282) (lf 1297089471455658000)) (node (lf 109964384813188) (lf 139652607492186) (lf 109964384813188) (lf 109964384813188)) (node (lf 1892455) (lf 1035947767908565082) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 1044959922616074328) (lf 3375405) (lf 3375405)))) (node (node (node (lf 204807) (lf 3457381) (lf 7305766414088694906892) (lf 204807)) (node (lf 90673421238059478307651620) (lf 1144050653854679160) (lf 8117423173124600873008) (lf 90673421238059478307651620)) (node (lf 1843345) (lf 1144009971320061998) (lf 1843345) (lf 1843345)) (node (lf 1958065) (lf 1022405086275698708) (lf 1958065) (lf 1958065))) (node (node (lf 3288473615) (lf 6711115781) (lf 6125039689778361270292) (lf 3288473615)) (node (lf 34638307581975) (lf 6711574556) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930377) (lf 8043708259921224646714) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577781943) (lf 1022439171941974048) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563877015) (lf 138547525812268) (lf 8191093041535610290198) (lf 14563877015)) (node (lf 16912982202) (lf 138550679928886) (lf 16912982202) (lf 16912982202)) (node (lf 12913153249393756520526) (lf 9298122896727891165262) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3227907) (lf 1022421581634715708) (lf 3227907) (lf 3227907))) (node (node (lf 88255274378863047984037892) (lf 138546787221511) (lf 6936804522011184791584) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 837765192095219756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738633) (lf 1135033558256894052) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473717) (lf 6051198665889813790732) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1384581) (lf 3285391) (lf 7969660050658608447502) (lf 1384581)) (node (lf 105015105904807) (lf 16912449564) (lf 8191327247407931654200) (lf 105015105904807)) (node (lf 51133264076869) (lf 1135002771931299886) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023669) (lf 1044959918052671508) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 1105996) (lf 6789149498030877360148) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 1135030259721961500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350219) (lf 9371954898024021098554) (lf 122610379350219) (lf 122610379350219)) (node (lf 136905641238713) (lf 1022438072698765348) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 119859250946194) (lf 1135002772669693998) (lf 6125039693076896153626) (lf 119859250946194)) (node (lf 140200551866543) (lf 14630469708) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144036915530088654) (lf 1035947767908483156) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3162383) (lf 1044938474623098940) (lf 3162383) (lf 3162383))) (node (node (lf 127005338443943) (lf 8926298196) (lf 8117459193125526880288) (lf 127005338443943)) (node (lf 14564270277) (lf 1116994970222805036) (lf 14564270277) (lf 14564270277)) (node (lf 909411) (lf 1022408384273760268) (lf 909411) (lf 909411)) (node (lf 3506491) (lf 8117243009348296425484) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3539277) (lf 7969714092754625363980) (lf 1138823)) (node (lf 7046832169) (lf 119853479051269) (lf 7231979450987862016036) (lf 7046832169)) (node (lf 51132458639373) (lf 1117012562409111596) (lf 51132458639373) (lf 51132458639373)) (node (lf 1663147) (lf 1130485979371716622) (lf 1663147) (lf 1663147))) (node (node (lf 11476787339) (lf 3359103) (lf 7969786151448175050766) (lf 11476787339)) (node (lf 1450159) (lf 1008906378532012060) (lf 8191345279398627213400) (lf 1450159)) (node (lf 135804653084887) (lf 1135007169977679926) (lf 135804653084887) (lf 135804653084887)) (node (lf 991349) (lf 1044959918186889238) (lf 991349) (lf 991349))) (node (node (lf 10000416900) (lf 17046757502) (lf 7231979442191768993812) (lf 10000416900)) (node (lf 33539064422427) (lf 15033172012) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555767885) (lf 1135024762163740748) (lf 53332555767885) (lf 53332555767885)) (node (lf 114852565098911132447113276) (lf 1130525563401519142) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 33537050976269) (lf 963872583899070522) (lf 6936804518712649908250) (lf 33537050976269)) (node (lf 13624729795) (lf 16912449620) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764448) (lf 9298167937122211463254) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277089) (lf 1022435875957178438) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1155205) (lf 3359067) (lf 7969786150348663422988) (lf 1155205)) (node (lf 3959808043) (lf 138547391594596) (lf 7231979452087373643814) (lf 3959808043)) (node (lf 13893165199) (lf 9150404811357684154414) (lf 13893165199) (lf 13893165199)) (node (lf 1958119) (lf 1130511268139532302) (lf 1958119) (lf 1958119))) (node (node (lf 9961593089371192508422) (lf 95666437472284) (lf 7969669061156398088212) (lf 9961593089371192508422)) (node (lf 4094107669) (lf 123151745384476) (lf 4094107669) (lf 4094107669)) (node (lf 53332287348809) (lf 1144014369366769718) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800631) (lf 1130500274231050272) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797335) (lf 119852807585797) (lf 7969687076654419230742) (lf 2214797335)) (node (lf 1548349) (lf 138550143057966) (lf 1548349) (lf 1548349)) (node (lf 16913268957) (lf 1144050653250650188) (lf 16913268957) (lf 16913268957)) (node (lf 1148555360443678910) (lf 1130525564072607792) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15100813457) (lf 119852807847941) (lf 6936714450018637217824) (lf 15100813457)) (node (lf 56630687899719) (lf 139653010145376) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 9298194960918998990938) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408175) (lf 1044959923018727518) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598033) (lf 3408231) (lf 8560145011103226118156) (lf 598033)) (node (lf 26941189349391) (lf 11677319196) (lf 8117540266714912718896) (lf 26941189349391)) (node (lf 6107603027) (lf 95664223191086) (lf 6107603027) (lf 6107603027)) (node (lf 1908913) (lf 1022418280415428628) (lf 1908913) (lf 1908913))) (node (node (lf 9731956877) (lf 136348502523932) (lf 7010483405318030360596) (lf 9731956877)) (node (lf 93696104730988573316399126) (lf 139646433132572) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117015867454570648) (lf 1008908577555513402) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 66528440295481) (lf 1022413883442593828) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12416458905) (lf 819750798753185838) (lf 7010555464011580047382) (lf 12416458905)) (node (lf 69823216705583) (lf 12482936890) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025162959) (lf 9298140911126400680014) (lf 123710025162959) (lf 123710025162959)) (node (lf 3514795) (lf 1130511271226540092) (lf 3514795) (lf 3514795))) (node (node (lf 11275640964) (lf 139646433067015) (lf 8560118000500578123808) (lf 11275640964)) (node (lf 1646665) (lf 837769590141796396) (lf 1646665) (lf 1646665)) (node (lf 13282196222757233557544) (lf 9372063008604333998182) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3424567) (lf 6936642381429482881036) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646737) (lf 3424627) (lf 8191029986742780477454) (lf 1646737)) (node (lf 131403384938639) (lf 102258474057756) (lf 7969876248729490063420) (lf 131403384938639)) (node (lf 102762974726248130400632900) (lf 9372062977818008420398) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007219) (lf 1130494776001740822) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 1106004) (lf 6789194534027151147028) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 138546787418140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 9372062984415078187066) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121531563521933496) (lf 1022413883576811558) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18143888236565) (lf 837769595309211702) (lf 7010483408616565243930) (lf 18143888236565)) (node (lf 12819341489) (lf 16912449612) (lf 12819341489) (lf 12819341489)) (node (lf 53332690018337) (lf 1035951066443415636) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293455) (lf 1130512370872401982) (lf 3293455) (lf 3293455))) (node (node (lf 127005875298467) (lf 136347495596037) (lf 8191327234213792120864) (lf 127005875298467)) (node (lf 15638143177) (lf 117653516156972) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 1022418279878557708) (lf 811051) (lf 811051)) (node (lf 3350935) (lf 6493947545257412608012) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3342661) (lf 8117261023746805940236) (lf 548869)) (node (lf 8486322024707362447494) (lf 139646903238740) (lf 7305658340891777351716) (lf 8486322024707362447494)) (node (lf 6107521035) (lf 113255335444524) (lf 6107521035) (lf 6107521035)) (node (lf 2056429) (lf 1022425976460066828) (lf 2056429) (lf 2056429))) (node (node (lf 1138699) (lf 3424633) (lf 8117261024846317568014) (lf 1138699)) (node (lf 8781505959783715618958) (lf 119852807585820) (lf 8191345264005464424508) (lf 8781505959783715618958)) (node (lf 1761367) (lf 9297996782744185028662) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 1022420479572934678) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 1089636) (lf 6936804515414115024916) (lf 12013756563)) (node (lf 8120639513) (lf 1135043453861691420) (lf 8120639513) (lf 8120639513)) (node (lf 1810525) (lf 1135020364117164108) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 1022420480646676518) (lf 2056315) (lf 2056315))) (node (node (lf 33537051025429) (lf 100064618643510) (lf 8560009910810986151962) (lf 33537051025429)) (node (lf 12685090993) (lf 123159127523406) (lf 12685090993) (lf 12685090993)) (node (lf 6510288929) (lf 138546787418196) (lf 6510288929) (lf 6510288929)) (node (lf 3227927) (lf 1022439173955239998) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3424597) (lf 6936714439023520940044) (lf 1335435)) (node (lf 15637749927) (lf 1144034161046044762) (lf 8191345250811324891172) (lf 15637749927)) (node (lf 12249124504285601103884) (lf 139646433263660) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7315693613) (lf 1130494775464869902) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155085) (lf 3506559) (lf 8191201123528620867598) (lf 1155085)) (node (lf 450611) (lf 102259682131996) (lf 450611) (lf 450611)) (node (lf 122609976533143) (lf 9298122883533751631926) (lf 122609976533143) (lf 122609976533143)) (node (lf 958565) (lf 846761398985261082) (lf 958565) (lf 958565))) (node (node (lf 84023517546404981246148614) (lf 102258474057733) (lf 7305793440084505690132) (lf 84023517546404981246148614)) (node (lf 94905178124557991190806554) (lf 100067235512366) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057693) (lf 1144034160575987788) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548161054572732) (lf 1022420481317765168) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85837127663780156267462668) (lf 102263641899066) (lf 8117414153830718210074) (lf 85837127663780156267462668)) (node (lf 46734412161093) (lf 136353804124246) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892579) (lf 9150621006130030886998) (lf 1892579) (lf 1892579)) (node (lf 3309861) (lf 1044959921408114758) (lf 3309861) (lf 3309861)))) (node (node (node (lf 188423) (lf 3539291) (lf 8117396131735627300876) (lf 188423)) (node (lf 12550758539) (lf 1135033558861054054) (lf 8117540261217354580006) (lf 12550758539)) (node (lf 8781650092016033906830) (lf 837765194913890350) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 1022438071222370318) (lf 16040911055) (lf 16040911055))) (node (node (lf 927820697673220230) (lf 9060319260) (lf 6789095454835348815892) (lf 927820697673220230)) (node (lf 11363716797751540088852) (lf 139646433067036) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 103972048137830297584074776) (lf 9372062982216054931510) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130791) (lf 1022421579755667488) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972893717) (lf 6711246855) (lf 6789122477532624715798) (lf 5972893717)) (node (lf 68723570860077) (lf 12214501430) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001999) (lf 113256409235534) (lf 53332690001999) (lf 53332690001999)) (node (lf 8523849825) (lf 1130512370469748792) (lf 8523849825) (lf 8523849825))) (node (node (lf 11476967587) (lf 6711508997) (lf 6789149504627947126816) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 136354877866086) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394278) (lf 1035951066443448416) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178801) (lf 6493893502061884063756) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1106053) (lf 3309929) (lf 8191327223218675843084) (lf 1106053)) (node (lf 34637770711055) (lf 688156) (lf 7231979461982978293816) (lf 34637770711055)) (node (lf 14430134467) (lf 9298122879135705120814) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 1022424877485293588) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 11678048302) (lf 8560009907512451268628) (lf 11879456909)) (node (lf 101717107859607) (lf 1117010363385823260) (lf 101717107859607) (lf 101717107859607)) (node (lf 52233044189211) (lf 9298122885732774887482) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121032761) (lf 1022421580024102948) (lf 8121032761) (lf 8121032761))) (node (node (lf 50031738724379) (lf 95666572001326) (lf 7010609507207108591638) (lf 50031738724379)) (node (lf 12819325103) (lf 126456320278586) (lf 12819325103) (lf 12819325103)) (node (lf 140202699612367) (lf 9372062995410194464846) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227913) (lf 1022435875286089788) (lf 3227913) (lf 3227913))) (node (node (lf 88858040197222780681601030) (lf 117653516222469) (lf 7231979448788838760480) (lf 88858040197222780681601030)) (node (lf 7047028805) (lf 102259682132012) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915945) (lf 1130481581190922252) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227961) (lf 8117234002149041668108) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 6125039685380314759180) (lf 286739)) (node (lf 3288670247) (lf 117656670470230) (lf 8117360116132747804708) (lf 3288670247)) (node (lf 13893197963) (lf 119852807913516) (lf 13893197963) (lf 13893197963)) (node (lf 2056431) (lf 1130524462145044492) (lf 2056431) (lf 2056431))) (node (node (lf 1812062219) (lf 3375485) (lf 6125057700878335901710) (lf 1812062219)) (node (lf 26941189365777) (lf 138546786959388) (lf 8191327250706466537534) (lf 26941189365777)) (node (lf 52232641470535) (lf 1135007169977614390) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859763) (lf 1022425977131155478) (lf 1859763) (lf 1859763))) (node (node (lf 1946329107) (lf 16644104312) (lf 8117396136133673811988) (lf 1946329107)) (node (lf 16711622839) (lf 12214255660) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 123151745450060) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007675) (lf 1022424878693253158) (lf 1007675) (lf 1007675))) (node (node (lf 51131384569883) (lf 1135007170716205110) (lf 7969741122048971030554) (lf 51131384569883)) (node (lf 104466222612656) (lf 139651802185806) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101321433) (lf 1144040757645852756) (lf 15101321433) (lf 15101321433)) (node (lf 3375389) (lf 1022425980218163268) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597603) (lf 3473751) (lf 8191093036038052151308) (lf 1597603)) (node (lf 12416589993) (lf 123154362826848) (lf 6936804525309719674918) (lf 12416589993)) (node (lf 52232104501263) (lf 1144050653250650156) (lf 52232104501263) (lf 52232104501263)) (node (lf 2072813) (lf 1130504671069667342) (lf 2072813) (lf 2072813))) (node (node (lf 42334217805837) (lf 3277185) (lf 8117459183229922230286) (lf 42334217805837)) (node (lf 12550856883) (lf 102261292744732) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571222) (lf 9371927874227233570870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 1022438072027676698) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 8926101548) (lf 8191246162823429537812) (lf 118209782145171)) (node (lf 105015911276699) (lf 11677630510) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725718491165) (lf 1144037459110920268) (lf 68725718491165) (lf 68725718491165)) (node (lf 8523800687) (lf 1022424879364341808) (lf 8523800687) (lf 8523800687))) (node (node (lf 1297054836503805968) (lf 1135009369739460666) (lf 8117450182627737239578) (lf 1297054836503805968)) (node (lf 97926090784102505085681668) (lf 14630551642) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 1008926170010091610) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260711) (lf 999917871176597592) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 3375461) (lf 8117414146134136815628) (lf 1237127)) (node (lf 33538393350157) (lf 1135043453861691397) (lf 8191201142220318539824) (lf 33538393350157)) (node (lf 15101190289) (lf 927837185985052718) (lf 15101190289) (lf 15101190289)) (node (lf 16040714415) (lf 1044959917650018318) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187857) (lf 119852807454725) (lf 8117261028144852451348) (lf 1187857)) (node (lf 34638441930775) (lf 117653516222492) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709622509721) (lf 1116994970222952506) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783959) (lf 1022435873407041568) (lf 17114783959) (lf 17114783959))) (node (node (lf 10268893333) (lf 136348502523948) (lf 8191075027137100775446) (lf 10268893333)) (node (lf 8389107741) (lf 12214632502) (lf 8389107741) (lf 8389107741)) (node (lf 69825364451415) (lf 963883576666538062) (lf 69825364451415) (lf 69825364451415)) (node (lf 211114555015264) (lf 1130525564609478712) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 6778298403) (lf 136347495530501) (lf 8117315077937450762272) (lf 6778298403)) (node (lf 127008023044291) (lf 139654620758136) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908841) (lf 9371981940512506298464) (lf 1908841) (lf 1908841)) (node (lf 3309873) (lf 8117206980551277395980) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646727) (lf 3457387) (lf 5903624714399380570126) (lf 1646727)) (node (lf 105015240155303) (lf 819228) (lf 8117450199120411656248) (lf 105015240155303)) (node (lf 48933972369477) (lf 1008901980754280494) (lf 48933972369477) (lf 48933972369477)) (node (lf 811059) (lf 1130524462681915412) (lf 811059) (lf 811059))) (node (node (lf 1450129) (lf 12483354682) (lf 7010501419716539875348) (lf 1450129)) (node (lf 105015642742935) (lf 1135026961187029020) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357895706) (lf 9371927876426256826426) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456473) (lf 1022425978070679588) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120409073868939) (lf 95666572132398) (lf 8191246163922941165590) (lf 120409073868939)) (node (lf 17114325167) (lf 13825065036) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465621479638) (lf 1135024762163740756) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178765) (lf 1130524465366270012) (lf 3178765) (lf 3178765))) (node (node (lf 88859811120685952352403462) (lf 123151745449989) (lf 7305793446681575456800) (lf 88859811120685952352403462)) (node (lf 14564270279) (lf 981886979388424236) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 1022401787203895308) (lf 893027) (lf 893027)) (node (lf 3391803) (lf 6124994649384040972300) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 7010483400919983849484) (lf 1204357)) (node (lf 3825541157) (lf 1135024762902249558) (lf 8117396144929766834212) (lf 3825541157)) (node (lf 51132458688581) (lf 138546787287084) (lf 51132458688581) (lf 51132458688581)) (node (lf 1859755) (lf 1022398488803180558) (lf 1859755) (lf 1859755))) (node (node (lf 11476770955) (lf 3473789) (lf 7305658328797149446158) (lf 11476770955)) (node (lf 1369121227708629008) (lf 95664222879772) (lf 8117540277710028996676) (lf 1369121227708629008)) (node (lf 122610110882003) (lf 9371873831031705026614) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389599349) (lf 1130524462816133142) (lf 8389599349) (lf 8389599349))) (node (node (lf 83418980732527781374738436) (lf 16912539772) (lf 7969840197942238478356) (lf 83418980732527781374738436)) (node (lf 16711622809) (lf 688172) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605901) (lf 138546787287116) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056379) (lf 1130522264866586662) (lf 2056379) (lf 2056379))) (node (node (lf 33537319477261) (lf 102263507484730) (lf 7010555466210603302938) (lf 33537319477261)) (node (lf 103366442483872) (lf 819284) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709890961569) (lf 9150566962934502342742) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178785) (lf 1022439174357893188) (lf 3178785) (lf 3178785)))) (node (node (node (lf 172037) (lf 3227993) (lf 6789194529629104635916) (lf 172037)) (node (lf 3154485291) (lf 126452897726564) (lf 7010609516003201613862) (lf 3154485291)) (node (lf 14966972619) (lf 8043600166933097791534) (lf 14966972619) (lf 14966972619)) (node (lf 8523735119) (lf 1022421578547707918) (lf 8523735119) (lf 8523735119))) (node (node (lf 9463480452) (lf 1105948) (lf 6789077440436839301140) (lf 9463480452)) (node (lf 12550824083) (lf 5637767196) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1035927976699265078) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 1022408385615937568) (lf 8121147447) (lf 8121147447))) (node (node (lf 963870385950048390) (lf 5637505031) (lf 5903651740395191353366) (lf 963870385950048390)) (node (lf 9224227824150619963546) (lf 11677761582) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553499295962) (lf 1135033558256894028) (lf 138553499295962) (lf 138553499295962)) (node (lf 115457101795695841518534718) (lf 1022435874480783408) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1297089471455625232) (lf 5637767173) (lf 8560280126788628873242) (lf 1297089471455625232)) (node (lf 13222035588) (lf 15033204832) (lf 13222035588) (lf 13222035588)) (node (lf 65427989127207) (lf 1117012562409193562) (lf 65427989127207) (lf 65427989127207)) (node (lf 3440941) (lf 1022439175968505948) (lf 3440941) (lf 3440941)))) (node (node (node (lf 204805) (lf 3506533) (lf 7969849200743446724620) (lf 204805)) (node (lf 90673421238059478307651596) (lf 1144052852743716988) (lf 8191210149419573297200) (lf 90673421238059478307651596)) (node (lf 123159128375440) (lf 9298086850338686091310) (lf 123159128375440) (lf 123159128375440)) (node (lf 1941737) (lf 1022407285298987028) (lf 1941737) (lf 1941737))) (node (node (lf 2214731789) (lf 9060515868) (lf 6493974571253223391252) (lf 2214731789)) (node (lf 65425170161703) (lf 126450682986524) (lf 65425170161703) (lf 65425170161703)) (node (lf 136904298930329) (lf 927843784531230778) (lf 136904298930329) (lf 136904298930329)) (node (lf 16577650871) (lf 1130525562998865952) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805780629) (lf 139646903238700) (lf 6936723451720333836310) (lf 10805780629)) (node (lf 1564735) (lf 139650191573046) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 981897975176052814) (lf 123710025195735) (lf 123710025195735)) (node (lf 3416479) (lf 1130507972691607612) (lf 3416479) (lf 3416479))) (node (node (lf 92370051022980) (lf 138547525812300) (lf 7010591498306157215776) (lf 92370051022980)) (node (lf 8486466154191170060422) (lf 95663149137964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282128667113555558440) (lf 1144040757645852772) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506485) (lf 6124985642184786214924) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1646725) (lf 3482023) (lf 8117234003248553295886) (lf 1646725)) (node (lf 96218744414351) (lf 17046683676) (lf 8191345261806441168952) (lf 96218744414351)) (node (lf 51133264076821) (lf 1144009971320258606) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056437) (lf 1022405086409916438) (lf 2056437) (lf 2056437))) (node (node (lf 1812127763) (lf 13825531982) (lf 7010510426915794632724) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 1144037459110920220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350171) (lf 1116994970223149114) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905641107641) (lf 1130524463755657252) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 119859250946186) (lf 1144009971790233646) (lf 6493974574551758274586) (lf 119859250946186)) (node (lf 140200551833775) (lf 15033172044) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843297) (lf 1135026961187029076) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 1044959920737026108) (lf 3211535) (lf 3211535))) (node (node (lf 127005875314855) (lf 9060515924) (lf 8191246169420499304480) (lf 127005875314855)) (node (lf 15638012101) (lf 1135009369000722476) (lf 15638012101) (lf 15638012101)) (node (lf 909387) (lf 1130494775330652172) (lf 909387) (lf 909387)) (node (lf 3522875) (lf 8191029985643268849676) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 8117288045344570212364) (lf 1204359)) (node (lf 7046897705) (lf 119855693725786) (lf 7969849213937586257956) (lf 7046897705)) (node (lf 12249124504285601153092) (lf 1135026961187029036) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9224444023323630321834) (lf 1022405085873045518) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624270987) (lf 3383707) (lf 8117360104038119899150) (lf 13624270987)) (node (lf 11879702673) (lf 100062269456412) (lf 8560280160873489334360) (lf 11879702673)) (node (lf 122610110881943) (lf 1144014369366638646) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566565) (lf 1022405086678351898) (lf 8389566565) (lf 8389566565))) (node (node (lf 10201768068) (lf 95666437472300) (lf 7969849205141493235732) (lf 10201768068)) (node (lf 94905178124558541550665770) (lf 819244) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057749) (lf 1008926169741606988) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664395965) (lf 1044959919260631078) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51129237020685) (lf 1008908580172857402) (lf 7010591495007622332442) (lf 51129237020685)) (node (lf 14161600707) (lf 17046683732) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 1035945568885309526) (lf 827491) (lf 827491)) (node (lf 3293473) (lf 1022438074980466758) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1220741) (lf 3391835) (lf 8117360102938608271372) (lf 1220741)) (node (lf 11745452195) (lf 138547525812324) (lf 7969849215037097885734) (lf 11745452195)) (node (lf 14966972559) (lf 9297978763947629002798) (lf 14966972559) (lf 14966972559)) (node (lf 2089199) (lf 1022425976594284558) (lf 2089199) (lf 2089199))) (node (node (lf 81605370723237347941498886) (lf 95666571690012) (lf 8117243013746342936596) (lf 81605370723237347941498886)) (node (lf 3825508373) (lf 6711509020) (lf 3825508373) (lf 3825508373)) (node (lf 66526963769431) (lf 9150620988537844842550) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 1022418281220735008) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410071) (lf 123154228576300) (lf 8117261029244364079126) (lf 3825410071)) (node (lf 4094124077) (lf 139649654702126) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 1144052852273938508) (lf 1826911) (lf 1826911)) (node (lf 1148555360443547838) (lf 846777891659677752) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123156108083344) (lf 119855693643852) (lf 7010501426313609642016) (lf 123156108083344)) (node (lf 56630687948871) (lf 15435874404) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 9371981937213971415130) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440943) (lf 1130531064717836382) (lf 3440943) (lf 3440943)))) (node (node (node (lf 335897) (lf 3424615) (lf 8117450174931155845132) (lf 335897)) (node (lf 34637904994343) (lf 12214255644) (lf 8191327243009885143088) (lf 34637904994343)) (node (lf 5704933443) (lf 1116988373153251374) (lf 5704933443) (lf 5704933443)) (node (lf 130857723297968) (lf 846758100450377748) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10805715087) (lf 139646903238684) (lf 7305631310497920057364) (lf 10805715087)) (node (lf 101717107957927) (lf 981902372551442460) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117012018962432152) (lf 102261292957754) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 66528440164409) (lf 1022418281489170468) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14563942553) (lf 837765197128482862) (lf 8191147084731138834454) (lf 14563942553)) (node (lf 69823216672815) (lf 117660227125306) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862871) (lf 9371927887421373104206) (lf 140202833862871) (lf 140202833862871)) (node (lf 3547567) (lf 891816086956720188) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 963883579015348302) (lf 7010609512704666730528) (lf 1368103)) (node (lf 4899528773) (lf 100060658843692) (lf 4899528773) (lf 4899528773)) (node (lf 16712016103) (lf 9372081023002843512934) (lf 16712016103) (lf 16712016103)) (node (lf 3473719) (lf 7010429357724455305228) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384601) (lf 3473779) (lf 5903651735997144842254) (lf 1384601)) (node (lf 7010555477762724118670) (lf 5100634140) (lf 8117450201319434911804) (lf 7010555477762724118670)) (node (lf 102762089264516544363790356) (lf 9372080992216517935150) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056439) (lf 1022413882503069718) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 14362402902) (lf 6936768486617095995412) (lf 14161191059)) (node (lf 1515577) (lf 139646433263644) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 9372080998813587701818) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121531563521802424) (lf 1130500274633703462) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 18143888236557) (lf 963870384875814966) (lf 7231844337501482516506) (lf 18143888236557)) (node (lf 12819341473) (lf 17046683724) (lf 12819341473) (lf 12819341473)) (node (lf 6510338081) (lf 1135030259721961556) (lf 6510338081) (lf 6510338081)) (node (lf 3195157) (lf 1022435875420307518) (lf 3195157) (lf 3195157))) (node (node (lf 127005875364007) (lf 136348502523988) (lf 8191345248612301635616) (lf 127005875364007)) (node (lf 1663051) (lf 119852807847980) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 846753702403866636) (lf 614443) (lf 614443)) (node (lf 3547567) (lf 6789095450437302304780) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3162439) (lf 8191048000041778364428) (lf 155655)) (node (lf 8486322024707295297670) (lf 139647037456468) (lf 6789194542823244169252) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 1135020364117164076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941707) (lf 972854491970469900) (lf 1941707) (lf 1941707))) (node (node (lf 1006739467) (lf 3449251) (lf 6493974567954688507918) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 123151745122332) (lf 7969876249829001691198) (lf 8781505959233624260750)) (node (lf 52232775721031) (lf 9371783759039157452854) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056403) (lf 1130506870629826582) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 1106020) (lf 7010591491709087449108) (lf 14161240211)) (node (lf 11511308765289750265880) (lf 1144050653250650140) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555817045) (lf 1144027563506122828) (lf 53332555817045) (lf 53332555817045)) (node (lf 1024123) (lf 1130506871703568422) (lf 1024123) (lf 1024123))) (node (node (lf 51129237069845) (lf 1035927978779656246) (lf 6936714446720102334490) (lf 51129237069845)) (node (lf 12685090977) (lf 13825245262) (lf 12685090977) (lf 12685090977)) (node (lf 123710025212121) (lf 139646433263700) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277079) (lf 1130525565012131902) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3473749) (lf 7010501415318493364236) (lf 1597579)) (node (lf 11879653541) (lf 1144034161180262490) (lf 7010555472807673069606) (lf 11879653541)) (node (lf 1695823) (lf 1135033558256893996) (lf 1695823) (lf 1695823)) (node (lf 8389501005) (lf 1022413881966198798) (lf 8389501005) (lf 8389501005))) (node (node (lf 24740957888523) (lf 3539327) (lf 8117423154432903200782) (lf 24740957888523)) (node (lf 483379) (lf 102260219002908) (lf 483379) (lf 483379)) (node (lf 135804653068439) (lf 8265123229802647207990) (lf 135804653068439) (lf 135804653068439)) (node (lf 958549) (lf 1022420479841370138) (lf 958549) (lf 958549))) (node (node (lf 10256777044238889312262) (lf 102263507337260) (lf 8117450179329202356244) (lf 10256777044238889312262)) (node (lf 105016045559963) (lf 102266258800686) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718556749) (lf 123152013983820) (lf 68725718556749) (lf 68725718556749)) (node (lf 1139548160517701820) (lf 1130506872374657072) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 85837127663781805736230924) (lf 1035930177802911802) (lf 8191201130125690634266) (lf 85837127663781805736230924)) (node (lf 55530505183301) (lf 138552827412566) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859779) (lf 9298276023513268551766) (lf 1859779) (lf 1859779)) (node (lf 3162407) (lf 990910671921840216) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3162463) (lf 8560117989505461846028) (lf 319495)) (node (lf 837765199679471754) (lf 1135033558995271782) (lf 6936804530807277813808) (lf 837765199679471754)) (node (lf 15101190345) (lf 9150422825756193669166) (lf 15101190345) (lf 15101190345)) (node (lf 16040911023) (lf 1130524462279262222) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842263877932630150) (lf 113258757996572) (lf 6936669407425293664276) (lf 7600842263877932630150)) (node (lf 11363716799950563344404) (lf 113255335444508) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 103972048137830297449857048) (lf 9372080996614564446262) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712130775) (lf 1130507970812559392) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825475609) (lf 126452763508780) (lf 7010483406417541988374) (lf 3825475609)) (node (lf 68723570860061) (lf 117659958689846) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701911) (lf 1035941170838667342) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523817057) (lf 1022435875017654328) (lf 8523817057) (lf 8523817057))) (node (node (lf 11476983971) (lf 8926298188) (lf 7010510433512864399392) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 138553901154406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8781695141208057757862) (lf 1135030259721994336) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211569) (lf 6936615359831718608908) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1187975) (lf 3342697) (lf 8560262104693537964044) (lf 1187975)) (node (lf 91277957943850287122169894) (lf 14362001436) (lf 8117423177522647384120) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 981880382990008366) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 1130511268542185492) (lf 974931) (lf 974931))) (node (node (lf 1187981) (lf 12214902838) (lf 6125057704176870785044) (lf 1187981)) (node (lf 135802102669463) (lf 1135024762163740700) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398278171) (lf 981886980059775034) (lf 51133398278171) (lf 51133398278171)) (node (lf 8120901689) (lf 1130507971080994852) (lf 8120901689) (lf 8120901689))) (node (node (lf 50031738707987) (lf 963865986829303854) (lf 8117414151631694954518) (lf 50031738707987)) (node (lf 17114325179) (lf 136351925076026) (lf 17114325179) (lf 17114325179)) (node (lf 140202699579599) (lf 9372081009808703979598) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260681) (lf 1130522266342981692) (lf 3260681) (lf 3260681))) (node (node (lf 88859811084653856798556166) (lf 117656804573268) (lf 7969849211738563002400) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 927843783054671916) (lf 7047159881) (lf 7047159881)) (node (lf 16712016073) (lf 666609717308719116) (lf 16712016073) (lf 16712016073)) (node (lf 3277113) (lf 8191020978444014092300) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 6493974566855176880140) (lf 548883)) (node (lf 3825541159) (lf 117656804687958) (lf 6936804524210208047140) (lf 3825541159)) (node (lf 14698504387) (lf 123151745450028) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 1022439170599796748) (lf 1958091) (lf 1958091))) (node (node (lf 5033287691) (lf 3391869) (lf 7010501416418004992014) (lf 5033287691)) (node (lf 11215841098488869093392) (lf 139646432804892) (lf 8191345265104976052286) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 1144014369366573110) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 1130512368188047382) (lf 1728691) (lf 1728691))) (node (node (lf 1946361877) (lf 16912449541) (lf 8191183112428646236180) (lf 1946361877)) (node (lf 136901614297257) (lf 12482723884) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398294605) (lf 6711574604) (lf 51133398294605) (lf 51133398294605)) (node (lf 2072827) (lf 1022425978204897318) (lf 2072827) (lf 2072827))) (node (node (lf 18143888187405) (lf 1144014369836744758) (lf 8117315074638915878938) (lf 18143888187405)) (node (lf 104466222612640) (lf 14362001492) (lf 104466222612640) (lf 104466222612640)) (node (lf 123710025179297) (lf 1135043453861691476) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440925) (lf 1022435875822960708) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7010510422517748121612) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 1135030260326170720) (lf 7010591501604692099110) (lf 15637815465)) (node (lf 12322920488879339946054) (lf 1144052852273938476) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8523735143) (lf 846754801915494414) (lf 8523735143) (lf 8523735143))) (node (node (lf 80999653353768227677749252) (lf 3309953) (lf 5903633724897170210836) (lf 80999653353768227677749252)) (node (lf 12282388643) (lf 1116994970222805020) (lf 12282388643) (lf 12282388643)) (node (lf 9076770979996205891734) (lf 1008906378800791606) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523817079) (lf 1044959918455324698) (lf 8523817079) (lf 8523817079))) (node (node (lf 819738705199775878) (lf 9060319276) (lf 8117540251321749930004) (lf 819738705199775878)) (node (lf 105015911211163) (lf 117659421818926) (lf 105015911211163) (lf 105015911211163)) (node (lf 139103322218715) (lf 126450683117644) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523735135) (lf 1130511270421233712) (lf 8523735135) (lf 8523735135))) (node (node (lf 10625756950164750401552) (lf 1144016568860000314) (lf 8117459189826991996954) (lf 10625756950164750401552)) (node (lf 97926681115941660810297348) (lf 136354072559706) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280612) (lf 8486511200076538052698) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309863) (lf 1022439175700070488) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3391845) (lf 8191201122429109239820) (lf 1368199)) (node (lf 33538124849165) (lf 1135043454599921784) (lf 7231979457584931782704) (lf 33538124849165)) (node (lf 1695889) (lf 963865983540887598) (lf 1695889) (lf 1695889)) (node (lf 1958121) (lf 1130531059349127182) (lf 1958121) (lf 1958121))) (node (node (lf 1140973581) (lf 119852807454727) (lf 8191048004439824875540) (lf 1140973581)) (node (lf 65425170178103) (lf 119852807913500) (lf 65425170178103) (lf 65425170178103)) (node (lf 136903762043081) (lf 1135009369000869946) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783927) (lf 1022438072430329888) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805780631) (lf 138546786959365) (lf 6936714444521079078934) (lf 10805780631)) (node (lf 68723570745373) (lf 126456051843126) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364451407) (lf 8486466157483194499150) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162371) (lf 1044959920468590648) (lf 3162371) (lf 3162371))) (node (node (lf 6778331173) (lf 136348502523980) (lf 7969786161343779700768) (lf 6778331173)) (node (lf 127008023109831) (lf 139654889193596) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755045) (lf 9372081019704308629600) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375413) (lf 5682263784414951669772) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1187973) (lf 3506539) (lf 6124985643284297842702) (lf 1187973)) (node (lf 97318524477583) (lf 15435874332) (lf 7969885253729721565240) (lf 97318524477583)) (node (lf 51132995625029) (lf 9298167915131978907694) (lf 51132995625029) (lf 51132995625029)) (node (lf 679987) (lf 1022439171136667668) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 622597) (lf 7969732111551181389844) (lf 1204243)) (node (lf 135802505322647) (lf 123152013983772) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584816600607743361050) (lf 1008908577824047162) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136905775456441) (lf 1022435873675477028) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 102264984453258) (lf 1035923580867362862) (lf 8117540252421261557782) (lf 102264984453258)) (node (lf 105015911309487) (lf 688204) (lf 105015911309487) (lf 105015911309487)) (node (lf 1144037465621479630) (lf 1008926169741606996) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195149) (lf 999902478013808700) (lf 3195149) (lf 3195149))) (node (node (lf 100616656707747) (lf 123154362794068) (lf 8117450185926272122912) (lf 100616656707747)) (node (lf 15638012103) (lf 1008908577555300396) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 1022405085738827788) (lf 893003) (lf 893003)) (node (lf 3440955) (lf 7010438364923710062604) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 7231844329804901122060) (lf 1335429)) (node (lf 7046766629) (lf 1144031962157006934) (lf 7010609514903689986084) (lf 7046766629)) (node (lf 42336231399437) (lf 139646433132588) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056395) (lf 1130484879860072462) (lf 2056395) (lf 2056395))) (node (node (lf 13624254603) (lf 3506557) (lf 8117315068041846112270) (lf 13624254603)) (node (lf 11879702697) (lf 1144009971319816220) (lf 8191327254005001420868) (lf 11879702697)) (node (lf 119311441748119) (lf 1008906378532257846) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131109) (lf 1022439171270885398) (lf 8121131109) (lf 8121131109))) (node (node (lf 83572884127876) (lf 17046741118) (lf 8117414150532183326740) (lf 83572884127876)) (node (lf 1116994424628641944) (lf 14362001452) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 51133398229021) (lf 139646433132620) (lf 51133398229021) (lf 51133398229021)) (node (lf 2072701) (lf 1022438072832983078) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521677) (lf 102260219002885) (lf 7969786158045244817434) (lf 51129505521677)) (node (lf 4765294659) (lf 15435874388) (lf 4765294659) (lf 4765294659)) (node (lf 15101304993) (lf 9298140915524447191126) (lf 15101304993) (lf 15101304993)) (node (lf 3211553) (lf 1130525565414785092) (lf 3211553) (lf 3211553)))) (node (node (node (lf 303109) (lf 3277145) (lf 6936768482219049484300) (lf 303109)) (node (lf 3959791659) (lf 136347495727109) (lf 8117414160427787976742) (lf 3959791659)) (node (lf 13893197967) (lf 8264961095818015064110) (lf 13893197967) (lf 13893197967)) (node (lf 8523735087) (lf 1130507969604599822) (lf 8523735087) (lf 8523735087))) (node (node (lf 9664831620) (lf 2953019397) (lf 6936651393026784149524) (lf 9664831620)) (node (lf 3825623061) (lf 117653516156956) (lf 3825623061) (lf 3825623061)) (node (lf 53332287348821) (lf 1116992771199893558) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800679) (lf 1130494776672829472) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253401) (lf 9060384812) (lf 6125012669280108625942) (lf 1253401)) (node (lf 9224218816401005428890) (lf 126455514972206) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138553499295962) (lf 1144040757645852748) (lf 138553499295962) (lf 138553499295962)) (node (lf 140204310257855) (lf 1022438073504071728) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10625756950164750401552) (lf 8926167116) (lf 6125057710773940551712) (lf 10625756950164750401552)) (node (lf 13423386756) (lf 136354475212896) (lf 13423386756) (lf 13423386756)) (node (lf 57731273252903) (lf 1135026961187111002) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457325) (lf 1130525567025397852) (lf 3457325) (lf 3457325)))) (node (node (node (lf 204817) (lf 3539301) (lf 8117423153333391573004) (lf 204817)) (node (lf 90673421238057828838834188) (lf 1144052852877934716) (lf 8560145030894435418160) (lf 90673421238057828838834188)) (node (lf 1728595) (lf 963865983540953134) (lf 1728595) (lf 1728595)) (node (lf 15906709681) (lf 1022408384810631188) (lf 15906709681) (lf 15906709681))) (node (node (lf 3288473613) (lf 126452897726492) (lf 6789122476433113088020) (lf 3288473613)) (node (lf 93696104730989123407855654) (lf 136347495596060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117015867454570696) (lf 9298086856935755857978) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2039929) (lf 1044959918857977888) (lf 2039929) (lf 2039929))) (node (node (lf 12416393365) (lf 139647037456428) (lf 8117315072439892623382) (lf 12416393365)) (node (lf 34638576148527) (lf 12482871354) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195727) (lf 8486484171881704013902) (lf 123710025195727) (lf 123710025195727)) (node (lf 3449251) (lf 882808887701962812) (lf 3449251) (lf 3449251))) (node (node (lf 92370051022980) (lf 139646433067013) (lf 7969822190140798730272) (lf 92370051022980)) (node (lf 8486466157489772093574) (lf 1008901980485435436) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108807751456828358694338600) (lf 1144050653250650212) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522869) (lf 6493920523659648335884) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1253521) (lf 3359091) (lf 5903633721598635327502) (lf 1253521)) (node (lf 105015105904783) (lf 95660598984732) (lf 8560289150480558047288) (lf 105015105904783)) (node (lf 48933972254741) (lf 9298194936729743179822) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007267) (lf 1022407285433204758) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 688133) (lf 7231871355800711905300) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 126450683117596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733373595) (lf 1135009369001066554) (lf 121510733373595) (lf 121510733373595)) (node (lf 136904835801273) (lf 1130525563267301412) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 981886983751221386) (lf 1144009971924451374) (lf 6789122479731647971354) (lf 981886983751221386)) (node (lf 1144019321196298414) (lf 819276) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6510338141) (lf 1144034160575987796) (lf 6510338141) (lf 6510338141)) (node (lf 3244303) (lf 1130531062436134972) (lf 3244303) (lf 3244303))) (node (node (lf 100617059360931) (lf 126452763508820) (lf 8560181050895361425440) (lf 100617059360931)) (node (lf 1777865) (lf 1144016568389681196) (lf 1777865) (lf 1777865)) (node (lf 909355) (lf 1022413881831981068) (lf 909355) (lf 909355)) (node (lf 3162431) (lf 5903651734897633214476) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 8191075021639542636556) (lf 1335431)) (node (lf 11342766245) (lf 119855827943514) (lf 8117423166527531106340) (lf 11342766245)) (node (lf 12249052438445024641036) (lf 1135030259721961516) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1941613) (lf 1130491476929937422) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 3408255) (lf 8191147080333092323342) (lf 11476885643)) (node (lf 1450153) (lf 1116992771199516700) (lf 8560289168072744091736) (lf 1450153)) (node (lf 119311441649815) (lf 8043744286519220420662) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566549) (lf 1022407285701640218) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237015) (lf 95666571690028) (lf 8117423157731438084116) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 16643981356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767837) (lf 119853479051340) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104127525053) (lf 1022418282294476848) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51131384569877) (lf 102261292744709) (lf 8117396139432208695322) (lf 51131384569877)) (node (lf 1613893) (lf 119861129461846) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 1117010363385938006) (lf 843875) (lf 843875)) (node (lf 3359011) (lf 1130524466037358662) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1351813) (lf 3440987) (lf 6936804511016068513804) (lf 1351813)) (node (lf 12550791339) (lf 139646903238756) (lf 8117423167627042734118) (lf 12550791339)) (node (lf 113813078204559) (lf 837765193303277614) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958095) (lf 1130512367651176462) (lf 1958095) (lf 1958095))) (node (node (lf 9961593105863934074886) (lf 100064618266652) (lf 5903651739295679725588) (lf 9961593105863934074886)) (node (lf 4093943829) (lf 126450682920988) (lf 4093943829) (lf 4093943829)) (node (lf 53332287332425) (lf 9298194941127789690934) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986798647) (lf 846764697520144416) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893719) (lf 123154362794028) (lf 8191048005539336503318) (lf 5972893719)) (node (lf 4094124061) (lf 102266795671606) (lf 4094124061) (lf 4094124061)) (node (lf 53332690034775) (lf 963883575726997582) (lf 53332690034775) (lf 53332690034775)) (node (lf 1148555359906676926) (lf 1022420481854636088) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 2617548835) (lf 123151745384453) (lf 7231862355198526914592) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 16643981412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 9298276025712291807322) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457327) (lf 5460875833932270125068) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598041) (lf 3457383) (lf 8117459182130410602508) (lf 598041)) (node (lf 26941189316623) (lf 12482723868) (lf 8191345257408394657840) (lf 26941189316623)) (node (lf 5704933395) (lf 1135002771931168814) (lf 5704933395) (lf 5704933395)) (node (lf 958563) (lf 1022420479438716948) (lf 958563) (lf 958563))) (node (node (lf 11879456911) (lf 1089580) (lf 7969714097152671875092) (lf 11879456911)) (node (lf 101717107957911) (lf 1008923970718318620) (lf 101717107957911) (lf 101717107957911)) (node (lf 9150593986187843141784) (lf 1116994970223018042) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121131113) (lf 846766896543399972) (lf 8121131113) (lf 8121131113))) (node (node (lf 14564139161) (lf 837765197262700590) (lf 6936804516513626652694) (lf 14564139161)) (node (lf 1432179320012849198) (lf 119859250413626) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 140202833862863) (lf 1035941170838798414) (lf 140202833862863) (lf 140202833862863)) (node (lf 3383707) (lf 1022425979681292348) (lf 3383707) (lf 3383707))) (node (node (lf 56628540153895) (lf 113258623959118) (lf 7969840204539308245024) (lf 56628540153895)) (node (lf 5973286983) (lf 100061195714604) (lf 5973286983) (lf 5973286983)) (node (lf 15638257865) (lf 9372081032898448162936) (lf 15638257865) (lf 15638257865)) (node (lf 3506487) (lf 7231790286609372577804) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1646745) (lf 3506547) (lf 6125012664882062114830) (lf 1646745)) (node (lf 8781505959783715651750) (lf 113254932512796) (lf 8117459208518689669180) (lf 8781505959783715651750)) (node (lf 102762974726248130400632852) (lf 8043618185729653817398) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023651) (lf 1130500273559961622) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 14630838362) (lf 7010555462912068419604) (lf 10403111059)) (node (lf 3825655849) (lf 1117019159478976540) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956933029609626) (lf 113255335444556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9187586568371679461560) (lf 1022418281623388198) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 33537319477275) (lf 981884783251111990) (lf 7969714100451206758426) (lf 33537319477275)) (node (lf 12819308721) (lf 13825114190) (lf 12819308721) (lf 12819308721)) (node (lf 6510321753) (lf 1144037459110920276) (lf 6510321753) (lf 6510321753)) (node (lf 3326229) (lf 1130522266477199422) (lf 3326229) (lf 3326229))) (node (node (lf 6715398561535624495238) (lf 138547391594580) (lf 8560280130087163756576) (lf 6715398561535624495238)) (node (lf 5302231115) (lf 126450682921004) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 1022420478901846028) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3178821) (lf 6936669403027247153164) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p31761 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x368c6c384590d7a1a7c9c54a1f835219d433e86fb0bba179c2f486fd06761c4c3a28caf07260d549c88bb509961634225859308a628749c98fb70a224e3250eca1f143a020a9c9c54d0a9e35329c8c7130e0a1c5426a84d119de37146d68d991af21adc22c869f0a224e2e15392d89d8f208c23f4caf86761c4c38286890cfa1c541bd829b1d8e1354268815319de37146d68c6d1b320bd46bc86b706b61164657869f0a220aac96c4ec785423b1c516ca2b145a020a763c713270e1c5478a8f8706b6132c97885111d8e15345078a0d26f14e1e50f8a1d26f14bc64fa89f326f13e1e14d896d12d64de278ac9a513424de2763cf870b0e3e0a721cbc1271608c42f385dd0dee0c5476387130e0a1864306871506f20e141868e430e8a3c54978939104fe28744d08a331456260c4b583590476078c9c94f158c32183438a806708a603849cb82831e5638dc1028c6d04be3c2a721c7110c321834520938508a603846e482830b0a081463a8e431efe099478a4ec7862a4e2c2f3823117821c4430c860d0e2a0de41c38385061a3b1c9c38cf9270a32ec0708357050631d29c3cec7061a1c4c38a87450e663b549cb84530b124e1c7688a1d0a2a271a9cbccef06b232ba9cace251dfa098478553938d6e18bc22589c713be189c2008268a723183430c827f01064e1c025896d271f3cac785825f1c6d4e1e3888315270a1c5496e9387134a0d6c4b6476780c61d9c41b538d9ae21454687538b8c1a4e261c2865ca70f186430692fd0106012c1435385947e29040415383870a1bea9c0c0e101054dfe0af8082a6fb0a6c1c941758e261c540b9c17302e94dee389853482e7008c0b94d538a9e354a9bcc2a1053e020a9bbc64105054dd617d82f301fe0544098533d8e22192c99e53738fea1ff442253718e221b2c321873aa69b4d3439d482b910e20aa410c84b10414dbe0768082a5c71c340b2851725c54db63fe87f4a6d71f749b4c87510bd4c86386835926414d9e1e785c2a6cb4b344465363a6561872991c59f26454d8606f80c4a6bf184c3458500a6bb0ef42dc535b8c5a1c8a9acc52326af18ac98a53338e2a0ab41b18338a5570fd404152a98e2a4aa419b92ab05660ad499953558f364d4e3b38062a5531c5430d8243048a4aa29a8c8830fc91fa642487e8a69f1c541b9873e8ebf1d7c3d944ab8e2a18f4255534d8d060cc29a5c86d0bfd4d2631e8738a663190413f47258a5e1c9433c84faa51b1c5434782b3056a4cc4281488f88ea4a323aac755111d4d1e38a823f06ca0cd29a2c23f0c3920ee44e883aa6871c54122816d066d47de03d807f0379136e1e791f689af18f439f413581fe04d2258c4d700fe136a255c3670e7d10362588681095510262068409005d4d062cf85bca67f1b3439c533d86e61cea99dc3750e754ce62d285a9040121a641d886909d219ac2ff533788424c6c409866b266b1d7c43485fe90871c6c2ff888d113a21a23adc75b108520f6448883ca6671044998c40f005d4b26964883ca65f00ac0b8532da64a2282995c5a70b5200ba994c895102f21d440b531587fe02b421047ed88b6143c27447c3847e0a0a3ddd315113509a62cf85ff10d61d543dd885b113e09a42de842d0e691d662cf87ed0fe21d543ac87bb10b621b413485bd085617fa3aec75d0f854c9e31285fea64b221c42e52b3a56617fa991c3bd0b7920b642f887510594c86155831ca63f08ec1558324a63b054c097531b89d2108441d889d10254c6607080c8a62f20ec98ac89d11194c4e43a87bea623032c064802300ee04c2987c1ff0c8e080a986c30700c61f9c3b3c8730ecd4c2e01f821f0386075a984c04f044209b40ff53078efa222c3cb530588c613f2981c0d503594c0607e80fb0d214a9609786d50261047601e811ca3ef1b4c952449b8d061a3c2544495892a126c34851f1807a055c04145c18b4a170430e51eda3da47dc1ee91f0a3db0f841f291eca5ff09cc19781c7048d4bf602782230105045e07c8116a387470c27a91c0a5f705bc0b8832f09f2187297cc0f902ae045a97bc05107de020a059c03b01651e8e44587a2a5df013c97752f5843e013c0e18202a5e709b497652f1809e088c977c203002e020a976c04f04420812403c889100d4bae38886c325c9198e38392e709da0c7c41d866325d31d7c446871aa5cf1c1c3f587f30ebe1d6c446884309d613b433085ef0e354b96325836d0e754b86386840102ca4b843af87eb10764b8e191866f09dd4b864098420a5bf07441a48756a5bb0c4c18a8082a5b70fe404152d9a5b21c6c446875f0fd621dc18e85fb0ce14b662f685f10ce20c7496bc87b110e1fba96ac0f702354b16389855725891d5e29483ab0d4602b42ce85b110a21d5c969c7b5102a4af42fe8422a5a301dc26c52cf903217fc3ad886ea56f118c38992b70a06103c1e952cd913a1faa965c48b085d4b263aa889ea54f4a9c28152bd8c564af295cc59d0d4a189495c52c78e26118c2b092c5881613ea961c71308c615842058502a583227c95fc8910fd94af60568256a5770a9c18e52b983a216c295bc40b08c6140a95ac5ff113e4ace448886aa5630aac19152af8e16116c28884e887d30e641f483b2a55b227444d52ab8a021a3c19b52a98a024a9e234846b005d4a962d2864703fa172a951c6cf0e81) (ReplayFast.packedGroup 6 0x1a2438287110e26301c1d8874b10d6023c45683bb0106113c3ce825f0ade3cea3cec7130e2215bc72543bb808e1c4c38886890cfa1b5c09b84d102ba054c0ac82f70f3a387c7168e291c36392c70b80d9041e0b442b48439006a32fc6528e3f07764c323cec7130e22097c7908ebb1e7639fc068856908720b441db879c915b19f433a86fd0e961c443448715115a308c227808302a622be17b8376915b21ac38984d10106039c07583b70a6222bc12f8ebb1e723cbc4568df8915f387c6f28e471c7622b62be841b1a551e760238f211d763cbc799820f028e00e41ee930c8e9721ac38987110d0e19f430b860d040a0bb4100802d04c615bc1e9825b84b612cc611426390d6113c04184d10ada0f54222425b8e261c44343867d0ade0f4c2598fa3174e2f1c1de8b8a811f19f433a86fd0c1a186434487050e221c4c60383b110d61b5c7808efd1c4a0864131825b01a6023c6e7874b115a22bc43988490f961e7414a8a310106039c0758df51d6e34f40a380ad2605023e435859d0e261c140478db11b761adc2dd885d110e228439a857712e5023e43587130e0a1b5c0478dcb1462020c0758a2294631c4c0ae8a239d6e160c4b9c5311e3121ae26a877388a6020a047c0d30086167435b85bb10b62174448888710d6228439a854f0a861d3445488ad111221cc3b987cb01760a54047932687631674026804b009e288c52b8a4705020bdc1d8862f0d6e25cc4c68a3103c6150c5f885ba983b19f433a86fd180e18643068f2b0726057407580830096013c1418e371e16097c4b94c0786aa301c60e808302ba0e4a60ec355147703ac1c9493f9402269451d830d180e0d5430c860d127e0a0c07092dc927f1c4438a893f183a33f41ae8c48983b0d641ab8c7c927f1c4438a8c85127e331a603c3550e221a2433e8715009a013c52b89ad05f60d644c64a3b83aa1bdc50085dd0bd217344b689a5062a0c340ed8c07010603ac51d4c078e2a26b472789529477076c2ce87110e0a1a1c33e808301ce114c2278dab07ae301c708811f1c86309c51d8c2e980f1c4c3888e43183a30bc2a78c069b571a1c33e8dab023e384429e84a91845384617e87110e0a1c547088e439c86393e19e81d11dc60de47734e438e2a33c40e88ef10b0a3aca708cbf5184e2f8461786bb055618bc39a82d9114236de44387da9b571c4c38886870cfa36ac25785691dee3cec7d88ed51c22092c2c28c1e9b571a1c33e853d095a308a6cbc6a51acf221c43d8670906b220c41a4d5b91121dca6a9c835195f220c3cc4c238e261c446118dc31ace152c6d54c239846354c6cb4c238a9a15446ad4a3b8d6e18bc2578a3b09592fc69968734947714f41dc8735265a16e250fc35b143d28369b487f09403196c0ea482d8d7a124441685b88edf222c3b7499d82ba03a4041493f86b630f20eac96d134a1a1433e860d0e2a19d432e86fb1c8608b407681d5127e020c97e8051135a17145238385141a0cf44a943b180421634225859313aa0ec44f1899d140124fe33a867d127e1bea4cec3ab0a9e143c94c493f8e2a26ac1c2899d067a25420eac6750cfa1bec38a81d5007e0e14186829b06fe26741a0893f124e0744773499d807e01047bb8ee30b563d6a49fc715127e0d044ae835d12f124fe388871512aa0d144d741d581da19d433e86fb045a390c37c87110d0a183438a808325fa007c02885c5070a0c3414d837f03aa28ec5068bf1127e26444d8835712ed24fe38c87150e8a1ccc6118f190b2626741a2893e984701440258caf0b6e3e7c71f8593184532be0258fbd1c9e1634611c26512d12fc67c58f0b0b6e3dea51dc9a9149626244a481d106820d6490b4a1f83c63c2a0eac22d03a928367bb8f070b6e3d824b6c9a50c1a28344b6822d0bd219724d2c67d0cea26162f383f70df125b65068caf143e25b47b687110e2a261478a82a11f0e0dfc9c2835b1ea92616150898492db28346578a1f0c1a1c5432e85dd0dee28ec4b6834117e126164c292dd068226824c2c341134925b630c860d1ece0c3461192ef1e0e36dc0258a35130a0a040f1896c9b6f3d9c96e91f1008239847ad847713e5308e38880eb08a63b0c9c585851b9128ee38987110e0a1c546ec8db719ee28ec51e8dd3010618bc229844f1b8e35846988c2303b6150c20185090c5608dc19e8ee3266e092c7934a1d81d6020a506d393143e32bc33a867d0df617a42f386fd143a28347b6ca3b147a4de2506c7130e220a849c393850e8a28b426592f10a223db42c38f710a9a283c5068082943b287c65786750cfa1bec2f485e7272228740d48394a72328ec51e9390a727287c65786750cfa1bec2f485e727260cfc1a08afaa7271c544d289a11e2a4e46041938d81d60e52721c67d0cea1be40af86fa995f287c6574bf186962fc26d6c65b072932be18a867d0cea1bec37e865b02ba0e5250fc7130cfa19d45e08e430df61bf42ee8a1f272213540ae865b195e1d146d68d790a224e32657c67d0cea1bf40ae84d50e261c446dc8dd51b92142c657835507254e4650f8e431782287633a867d0df6179c2f486fd0e261c4450e80eb08a64e2c6dc8dc90a164e362988ed0a7171d145da4a1d8e261c449c28a1d0e8a28b426585990b1a3b542259392943f390c5e08711143e2f0a657c7150e2233e419d870509a2)) (q (ReplayFast.packedGroup 6 0x32b62d28a2099171b2418682ad06c625b417a93390402177431d87010b86127c26c844b07a13216361896698d7167442687b30b5e094c611c5cd0512197260ed20f229e0b449004c078fa62fc643a87b6948b100c9574a3183063a72517d17521aa060c8074a2784764aea511d173201a060c8694a218bba1b144344a1f9412077450cc28904cd28262ee89ff8c7619724fbc37112cd27ae310859d0d421c1c4ba89af04760a9c18e87eb113a21343e7888d13c316c4163871b08f2281240fc875103d27464e09013030645e24e0c17b031e3ffa4dece631c02063c76249ab8e1a08ec1ab831c935316640de49a58582266e42988750fa5262642888870f69260698987f092fb446c15e926492f74b5c338497383a23b824b7c20b1e3925b6186836305e5259e31e873a92bf00f402090f7224a16dc8944951913a1fac18e4269846a18940e8826890d318ec2e2485d8d8e132c37c442b8c820a6c32e42698d6e18d4384835d03c64234902842b04d11c1618686c90df5075642e88871039023e04781d512da17742ce87130e221c1438a88690c46257c5108a55135629144a88401046e18bc2ff886d10ea21044b3844b13c227fc2a787ec92cf100451785430fda27fa4afc6230b9a167438987110e0a1c5434e895f12cd25a643a885290d316744ec89c9132a274449689bd0c5e08dc310869d068a1d144e0844b1366259c2a784030a224ba4434493d92aa1d1449e4967933224cc4db8a0513ee27ac1a282370c5e100428a884292bf1a74310803d007e01042ce87050756149c2d68e671dd621444438893057e1c6a4adc62f0b711d96441876500c522b64288887112521e60a8808284db09b41004781836a354c262477b8622020a33ec8310c1b22243c0446d89aa020a1ddd36910810ec644888790ce1023e4b6808f03aa17744d2867d0e2a19d432d83bb0dfa11b44b9830d07620de44568341069624a21d8c60d009e186402582810e2a0ec44d4896f13120d5c9c743b18d0e013433e8051095e1834027861900960a04388871512ce25a44bb895f0762256c1ac877a92d31834027861900960a04343804d0cfa014425789670e221c549ca81e3132225ec4b4835b0ef7112c7bf877b1ef5259e02787110e2a285c4cd897d143e259a456c687009a19f402884af0c1a013c30c804b05023d9c7198f071e4e3d844568e8692e719f433a92dd0df925860d78caf0f0922b612f848b12cd1df6445877c8ef7183402586190502013424583bd1cfe386c73d825f12c111b633e8675134a25b40ea808f07761bf434e85dd0e261c44382871501d6114c22783b70a621dec7d58f931da21614456846d075634a46968ccb0d6e0c3464582a706820d6496c48ad8e261c446b78d431afe153c2b788ac927f354c0db47e586822fba3cec34117ed185e3cc81b68777196c2ee85e90e261b5c37b83bb00ce033407380eb08a603842278531127e22b43bd8f391e96391c7688e0d0432010c0a3857d010e185c0da82590f3a1e64102888305921f94183493f8e261c442b748ad9f6e1dee49f86898a1622b230bc29301721f34424877a87771bdc32d85dd0bd21864306861709aa163422584cb10d64bdc026804b009e0a044b983bb1cfe3a6470d8e8f04be10b44b043bb80960eec71f89811c950eee4b9804d0cfa1a2402782f70c1a18640258281141226047a683bb1e75260624789809413013433e8689009e0bdc306861900960a0479983bb1e892606389871113ba285c2a78a0892e7013c025804d1c4a39ec7888f1b091e10b44ee496993021d144c8479d9e72391c12f8f188c2f1c4c29883b70dae185c041813709a205740a9815912e624fc7c98e951e723d2c7688e6d0f3a011406c8968927f1c4c49f8a019ade149c68e493f8e261c4429087451a491e7633e868905ee1c4c3888f930f3a24fc3a28cac92e71c44344867d12e6142c3a28f931d2a3ce47a58ed11cda00e4022821901b225a417b879d193a0ea49864973915a3e4c74a8f391e963b4473680d9127e01144b4c21912d2096414987c911061f9418382c9057a4bd477a49698072081410082c9005a4c341ea83dd1f3d24fe344867d05ee1e7464583ab192d22b628a85111a191e7678c8e9505a23d2a30bc7110d1219f430c860d0e2a0134025804f05ee0a041bb86171202013433e8689009e0bdc388850b0e8a3e0c78c8f4b0596264230bc7130e2228643a28a2687770b4412f895a876325dc3a2896884c703c4091408f83aa17742f485cd12da2694500893f011d096e12d82631a56143c6be42638a0e142468a425b9b62348c28d8d74811f19f433a86fd0c1a186434487050e221c4c60383b110d630743438617011e0da41dd8281040600b4014826307a615bc98e825a8777096433e86750dfa21ac38987110dae038413c8083026e13440ae81530ada0eec7a68f3b1d323b5478d821901b20b443a5c293060e4d443e443bb8e261e72047c67d0cea1bf430686190d121c143888713180e0ec443583bb011e038404184d102ba05643a5879d8a621e742be85771da11e7638987111b9e36c42a68d9a8e971c4c98c843d076e14c476a8e711f2e3edc2c184791af90eee43584b518fa31ac6378c770a8618bc35b8735113622744118c5f0a0e1a8c22d847b07563142047c67d0cea1bf460e860d0c32) (ReplayFast.packedGroup 6 0x1c1c436448d807e12324a8c71326bd251e027933887d301041f4474f8e9e00424a1c0c3013624f604e861c927313d40b9439d87aa169c1ce869092673fac85781832269028e3488109014511962328467005d028e30a861301464caa493c02b0046104a490c4350b1211522ddc62f0b7510de070843711d510ce219891d87360f4a484c6770cfe1be2475c09d0189239e025804f0501238e2d281fd144122e6385870d19d522c65c58551174d226e31281d104a521ee5dc8543176121b638587091b85217e363863f0b4a17749b347038e060c46028840c861f0c441874853a54248942d592988feb47bc2d591c08e071b1c20684ad073a0f4a380c7010ce61c0a3f5c6f30de205823edd057223e063c8f4446d89a611b2032c065158634542898d228f7f05ec0c790048f6f054c0a886fc861f0c3c04147598eb2064c0cb8fe68eb344c40c7906889cf1b242f4830f0df51236035801f03ad11be80a90db033a47a2214c04d009e0bea146d07d1f82060c83642698a520eac0184073803600740b8406580ca01be29485171ae9019656c850f15d900c689391ad0306417200bc07500e60194009806f00e2244400b842b0bba00c4146808f00ea01cc032801300de01c400b842b0bba00c42e692eb12221c1c237862904d212344d08983146628fc11b83590d7e4c842cf862f0fe21fd443a87fd0e8a217c43688a71456256c2ff8735089610a44ef448d80de01cc038842b0bba01d4977806500260a6c32080310b9a4bac3ac827f0466186c47587b70d3a1674314870703a20a9c24685af18d60d64428889d130e221c3f588770d6e224c19186710e36058c27384570a0a14044bf47b78d3a16743148707131e292415286bf03a216bc6358851113a221c3f5887711264ac4338871b02c6139c22b85050a0228923acc69d0c5219043838355091a23aa134c07500e60194009806f00e2005c14d842b0bba00c4134448d846e0744153895118d511be03a807300ca004c0378071002e0a6c21585dd0062173497589110e0e251c49389550d42167c15386b70c5e09a4490835908de2254449888d10ea221c44e885f10f6226c4ad86710e6a0ee424684570a7a24f449c84cb0d8e12a2237c7db128509a61868369116100c614d8641047e0d94141827f25de0c341c981bd0896031200cc59f0c661afc3db4017811e0064642891108de0a343838031002e25ac4d08a3f06b6242200bc911011e11bc146801900623214032801700e607443df82c903fe09a44ae897506b21d62134c269046a32b40e886290d421c1c01f920303c629244d393210fd6257c97447bf811e2444237828d003200c447181d1122218a40478c85051a08d43df88eb054e0d6c4c7830d10a6094c14488b186a60e32429c59d0d421c1c3da87b9110e1ff442887d1113227823dfc1d112220a343acc03f06a6485a134c35706ba26ba018c91d190a11bc45c88eb06b6245a00cc06500e6005c047891108de0a3401882c903fe32b41aa870711ce18a400c896b134228cc11a8a270b3e078c35f86330fe21d6443a89df0f7e217c31f8267184616ea00cc911011e11bc146803111ce0a941aa870703a20064429895c8033023c488846f051a00c447381d10b3a005c00986290d42019403982c903fe32b41aa870700de006401f8075046a22c451387eb113a21343d9888d18d616c412b871b0c7a18fc20d80c707a627244d9826913b122c60e88cad12220a3401f89a703c60d4c90047b783c616ea146c3410696249a018c46f11ce18a41aa870700621b5c35087b712f2260c458895904760a9c513859d03a21fac44e884d0f661f3c2d785b104a60b04163821b07ca0a34496c14326191ede1aa87070f6e25ac4d08909944e1fac44e888d12651ede1aa870703a21edc4ae82a710a708dc18e87eb113a24b44b147b783a216741aa836b12121a8431487070c6e08d44af871b112a223443a889d10a61edc43687eb0b62095c2ff8a27082e26524afc23503a2167435086290e0e257c1538a270fd6227442687b3125a16c412b841b136d257e4ca852713311d7e3af87ea921328fc0e889ea91cf0d5445cc46f0e0e24744938943144e1fac44e888d0fb516f633c84970df911be0328073002e01d400c8071191607fc6568909190a239c237834b007a00fc48e8955128e0d740f19203057e43d2237c06500e6005c0ff85bd122e0194039801703fe00f401d803f08de25ac519835d03c6480c91a902f21ea092c15e9227070a48ba237c6bb0c520194039801703fe01c4037801500260744061812f08de0d74471446f854a1a8401f92172406423c8a882d105824844237838504be482a237c59d0e0e1f4c3eb88750ffa214c44c88810b621c6c338846f12c516f6383803d007600fc48e89551286251c31b835d0d761a8431081e3240640bc87a85bd0e36067445c490980ca01cc00b8075003201c464588e712120d2c1a688b892132424482493393e618a435087070e36149c4e3490980ea01cc00c801700ca01c464581ff195a237c0e88908925b1a74310859d0e0e21343e7888d0b620b1c23c871a921300f401d803f11c624240f1920121ce408c1be91b7031e22ca3edc92d126516f6152859d112a224c43a888710be1f6c2de85bb05ae0ee42e685ab057a257a496c69d0c421c1c38d85271259))) (q (q (ReplayFast.packedGroup 6 0xab41b183309f57191436883cf0b853e8e0e886a50b5d3e7e1528d669e3319a439a4f1586ce0d4478a8f190e4521f6367864b10f93e5e18686a90df93e4e3588d669f170abc1004f878be21c6a7c1c1d105813dfe22d84ea9ef70eac2d84f7786521a427b8d2c909d91026204861c9edb0d1c0b28f269ecf17e42744f3b8d4218a479d4f618d861cf2747c6a11d1d3d6e313871a9eab12e423d4f4d8c4e38ea7a5c14d025d3d1635f81e300324dac16b4f3b86961c6a79cc59f0d7e359a4e4c63913913cce9aa81ac9e5f020403e84e09e570aac18f4f27a5ce0c7a3ebc153026519c63eb86709e43088c1024f1b80f201f40de4f198c0218244414f158ce619ec39d861106613c460b6816b065e4d8a785c32702e53c1e0a7812e9e0308dc1904efd8136032a77bc79103453bd636586430e713bc61b28e669dd71a9c6b34ee792d216b2771c75b09d53b56089834d09021c6c761c829112d3aee07082829d6f188c25b86a308b2146c759c3ab08f6107440b88269d2b08940ff498381fe260a747c34d0e35308e1d58c229d0f0264061484387fe210a73fc0ff1cf705440974e7185060a1411e82029057118425c92af09231244415883e9cdb055c08c4e67847e0cc2730ce3b09d9393e04c80ca9c974c0408c4e478ec61f341494e438b9e27de31189f69c7f1b9c37192769a5b34b49394c238a1e308c3f64e3ba62e1c6a71bc6290e3538ce10e820f0b7538b60928e298c1a1d4a712c0990189387e30387209c371b0c39c429985320a5c0414e1786da3846325873e9c1b16b4700c47b1bf320a442a4df58a661c826d5c23b1b553796205852f09f536ae1a3871b26ca0c826a9c0e10191350e32489869a5b1b9494f4d2988c21454692c40109d133ae324855f0e71210e383823b068e210a665c219261932be11381da99171aa437d4c8588b631ae20184e8984711ec515c825107d289e07f812e944b1d8c3e682949443155423184fa93ef0eac2d649f38c421c6a4f5c0e90379278636189df8c921ce24ecc0df0191272611a8866938f4acc42d49c1828e4c324b6c74f0ea51fb620087ec92b7145c97049438e164c6a44ec70725b122460258942905b167c416486b88a221aa445c40125c522262149374910f1c4c95348858d7a4d72392c7130e49220e388934c9103014495b47578c561d5a2ddc59f0b7516f634085bc90ff1c444fb487d8e224cea3dfc1930f7d21de0c889c090eb1c345134263808a098a439c59f12b509b6027826c90e30ab44b6486f809a4c4242cc357263d1fb638587ec86431c3419045ad8b3a16b22dcc59f0b71074e01b81d2875b00e41d643af80720eba057c033015d02c601980b0824b01140924123808a048a093c045024d048602281208173010c05c40bd808602f205dc043017502fe02180be83cf011c0f341e9808e07a20f2c04703c907b602381ec83d7011c0f54115806a0452427c70d25610f0602483c0878701241e143bf80920efa1e3c049078d0f1602483c490972244427479f913a1e7a3b4c89d0ed1202e44e88588f5b21cc3d647cb90e61f2a3bcc8730ef11ff6439880a8023220c00847ab91061eaa3c2c8830f0907063fe81c08fc31ff43f047d78ffa1f5a3dcc7fd0f711e4e3fe8792905f212c4174829909620a240cc84b10311e46425879090cf21d49a54851910e22123e8c8870fa120964438824900b221c42847fb8ff62012432c7fb10cd20e63fd8838901f1fec4074849909221923fcc8490ff11f3642487cc8f5f21243d747a590921e923a8c88b0ea1200644588008e9f22243a748479112211a3fbc8890fed1e9e44487a68ce32204338481190fe19c23d0c87d0ce11e7e43b86708bff21c42ff476b90de17fa203c811080d07063d081c08ed31e7c0e040638ed6018a3b1c76900c51d863b180628ea71d8403140118ea600423a8c75100210c76386831c864b1c34192431f8e1a0c7a191c70d06451c6e383871a8e6b1c2439a44ed8e1613b2274c70b09d113ae38584ea89df1c2c27745af8b3a16ba2d8c59d0b6126de31592de923b014448e443380a210ca475c04b11d526ce026931c935f1c4464249678e22259a4d3c04b26c121a62d28868811f1c3c04744d78e22135a4d0c70f26b526663889348932b192c9a749878e224cfa4c1c04d254925fe027930e826b013409a49798e264c124b5c09f25fd258e01e92f8822f00f408b495f812602ca4aec71125c907fe02781fe8403013c1004203809e080a103c04f040d0f5602883d487b301441ec43d380a20f4a1e8c05107a10f5e02883d68e7b1c4439e473b8e221cea39fc7110e7d1ce638887388e831c443a049598e224a8a102c04f040913fe38984fe89fb1c4c27e43398e2a0ce2281c7130a0513ee38984fa8a031c4c28040b5807602d20e4c5a90391046e01e811a818f012c06340cb8096032a2e5c5a50b95255601e92d4826301340984133809a04ca064c04b0191030e02580c2818b012c06240b7807602da08cc03d023104be026812e8b9316942e445c78b4a171a2e2c5a50b89170e2d285c283b700fc0ed41d7807e075a0ecc03f03b10ed602083b4876701041d943b780820eda198c71506610cce38a8332866b1c5419a43378e2a0cda394c70f0e511c9e38787268e471c3c39147218e1e1c8221bc04b086d22e638388b890db) (ReplayFast.packedGroup 6 0x20aa32c6490e7d512607c9448a8c7005400e8082a8c3004c00d8082a8bf01dc03d84e0a8bb0fdc0758454a8b70ec442d9340a8b308c42f540978c8a171204ac095012e1872a2bc49d1a1551561fb8153093a1362003c035036e1e5c3cc877d0eca001c08a4d43872e16dc1e04d0b82a6408a500ca6314d2153c53a43ad87ba0e5c1df83ad10022022344c5671a85096e344825b140214742908d0a8d131a2412d406580ca5154a2b852b0a4e2ae2a2bd455159e14b468554558a32144428a8ab4887f10fc221861ca8a7122c091545180ee01fc22a544f8b1606f2a26c153093a04c2251c7af03d1040e25181030261512e07f89b2a893056408c544788820f42968c07b25a100163fe9353000a0efa9e7c0d9279d4c1e0c981af260e045296dc0ed25b5511601c83e326a5510e04680b890ef21dc7e7817f1fb5510653a8a5f06b6296a6ffcdff032a05fc6f6543f89163a6aa1ec84b10b53eee7d9857b1f754aae06892aaa877013402792e8a8733e142bd8f7ca86f3b8476e8f3f057e396aa1ace53028a3b32a12c13901e204824b7d42512de3be2a19c149028239a26ffcea702fa37faa18cf3f032a37eaa17c0d5285b0224057542b8b524b9aa14c15909c13b867708e5f05723952770c2bb057a3b82a13c07d0239509610b82111db1508ea11819102fe3942a11ce5f02f63a9aa0dd41b1bfe063c72f541b8322506aa10c01b00ce02caa0fc0470086388aa0ec091018d506e0ca8de8a7c30fb49f054199d9205ec754541790ce1fc41914d3f890e34faa0ac4771cdd504e2cb8720a823398c23b8f78a81f055408e540d8f221fca688cd131a22173c687540b824619f4261540981f2046aa03c11700d24f5aa02cd5b0171500e2d492e4a8034b343e753ff804602ca9fec5ab1d914fee09d8122a7f3036451253f7804604629fac15127e719fc34585a50b4e12bc25693f188720f4a9f7d3ef0dc61b947a353ef9e9e1b9c7d953ed8b524fae11581d69c1b188c1d58e0ca7d33b2423b8ecca7cf394c2c28e68a7cb169c1d953e390921d8a9f0c5a50b4e12641ea48bb917622f404153df85a239d29ebc03d27ad4f760ab811ca7b74f6c705818f1cd54f6e0c981971bd14f6676e85ab1e8539ce7dc81811ce54f3e3b293ce9f43039c22a49858cfe19dc4c24eaf8aa22e12154c6a50b560b0211ccebd1d620af472941e19f423ebc2458e96838308e40f081cd05520702739ceaf1f72064c0cb8e731c264f5e07c809326554f5633b8720a7a721149b6831e8ecf1d9c26153d18c02182414153cf8f3206d29e6c22304054f2e15686d305e94f26159824306614f1e7528dfd030605f472e93491d7d3a562e58e950b854f168c39025030643aa9d5c6c327554f0e07580ed07214f0606e8e86a77f1964329861ca51b1a3c94653bd8c36090c1228886a7774b7404185e90e014ee61d585aca76f132c363845308a24b7437e87010cf2177421984a8a76b08a40ed53b38c7a4eaa7a6c6c905e934a669485151e994ec6229858d08a24b7438048858b3e22129d7c6a913414eb60a78130a7570d9c39d53a98d9a1cf29d3c15102654a36281841125194e9623184a88c2f1d9430b53a386a23ec29d0c55512f14e7e10082f2a73b18f44c3539b8dc611ea9ccc8670f414e5e2af8ef49f2f1b247cb49e18abe27829cac969108116b62d69393883a4e4640c8854a71f156439c538b8456076a9c3c3f5076d4dd6152879ea6d70bf425a86fca6cf08dc18e53638da61a429b0c1c303fd4d762aa84a88fc300640f188610fc20b6a378d35d02a604c44d9849705d61bc29afc5e9002e020a9aec10102061bc29adc0eb13511bc637886ed0d2104a60148023025211929aac26503c94d3e08181010d214d36323827e83ef00a401280dd029e030c0fb812ea61b054c986534b8566090c19b534982aa046299fc25901854cf632a864f0c394cee0c78114927f018402e8059127e130a99cc6f707f617aa99bc3f5076545b6407878a8f9b0124022916c85231d8c3e68290a64f01f426f531f824200340f24c199832130425e8c0a9833304c25b8c18a63b057426f531b8d9e1cf217cc6d30c8e07f42e242f185f21a0c1785319828a03c42458124a62f4da43d0531181e20452987c59309b14c3624f8130a60b0b9c16f8690a60703cc0c18114a5ff10e425283d0a5f30b440df81e887330e641d952f18cb60e4a05ec08701794bbe04880db01894ba6346867f05ed4b9e11381d6a5cb08a40eb52ab82764b7c07a87770f0a048a020c0412555003e9a980630f0e203c092800f077d36be6d78d7b0a1635ca6d7c51d0a2236ba971c46309594b864bd8874a5bf023405d52d99f363c4c2db8fb28bb71d8c42485daa5af1a6c3538d9088cb11942564ed58d423b5296ace73057e3be295dc1651b554ade0ac811ca56302b40d341cb8552072c16352a7856a0cda952c23f26654a8e25b811308b211fa94fc0e3016d49de0a78132a4cb037406452258c8a1872907c09302e1481606d80b6a40318dc39a51b782260b0a8d6c2a51e7145ce15e90109eb71a7c7ad513586e608fc99e8683067144a61568363066544961a78e378d3e38da87bc333066a1a0c308873a9ef7188c7bd50e7847e0ce2869c401084542360898480a0fb20ec3c6502381fe04c27dec61106713ede08981a49f63)) (q (ReplayFast.packedGroup 6 0x102c27f554988b25522971c6c725c5554e33c8500aaa3060c80e554f87565322a08d4111ef955361f18836aa971b142e148438c4e18e442155498d822272aa3c55916611e9602780510b95074e3d281d2aa8b07943d6c7ad0f0d550e0408200aa831004210553f9c4a0a0aa9ec03500721202a8fc59f2a3d4c06980811a8aaf102c2ab84feaa7720a43ea4df99bf216c2a9cc47723f154de9c890d2aa6b11ec4148810a6e70594a979373064154ce2318690aa6315549d250d38a1e434a158c2b1005d3d5622c8f54aa5f05944ac507d92b241f40d247f98ff21e22a96c165176537066e08958aa3f1af46b3526b8c861b2c2e25109897211fa6e0c70d107e21146b3936d0bf60c924acc50f2a3d08f693591091b8107e611e81f903910dd6325837512b154ae013802b02dd3e7e35a8f9ea32b1b444344255815a18ac12a50ff81ca02ca81cd0ff232a060c81c5529a22e41340c791e0aa4f18ac4335525833606748f0526b9b8211d423c926aa2134424239910aa51b4ef49468336aa471a042815521a20646640c1903ca1cf0dcc873551f88b65462a8ec113222d546e8cf91d902fa4112a8cc40109dd545e04a80b2aa2b039405b55138d8a1712a88c1132221399e1b78e66a65f009c99747db8056046a237c7db08de064c0cb8fdca9ff44348cf818320890f3602883cd005d49c61118200a4df09fc13e864d1c4949b6a7f84faa2c349cc8b0848f24dd3706938910d08ee49b26d4cdc11aca152c6d443298d1e0ca428049a784fe269c143550f804e0312a86c2b329260ce2a85c70b08b60ec2417d3bd251a0ce2249c6c10b3e0ef49b1881105a620bc2495259a4b6440c23b9258aa1310042ff886726da210444555078eb613b2989c23b0556078c3eec2d704ce4c4c3ee550595ae344c0568c12aa071044017446988d2103c27d55018b4a27e499554ff8d161872a7ed4932695505e11d8633282d53ee31689670ce61c8aa0bc70d282d53e6311859d03a208d41a493350f664af2a7bc6c30e7553d62e78018943f287c65654f387de0f42a49c025005205c2730c4010a2a3982392c7270c0e1c92a2dc0ad069240923b9c4510ee54d9e153833d26cd16be35287f10fde25a43e885af0dca0b029b1c59f28b5001e0a08006a6bf179c9af43f387e60eda788c7151e2100061ef8000a60f0504983477d82821df2415c6b310550e76028839c928710044a1496181ea258299cc211292504a64a3936280e301c40944f6d84624ce23f0c6bf0fc138fe28c8f6c98471a8c6114d2d9c7e34b2a78c2ab29e1001609f8004898f0f9c2634a1d809a28726a1c3e51a85514e09f9452a95b103ca5641c18b3a07023b4c5a30ed1538e21e8d52a9130fbca715469829a51a2a2ac58d28a951761189488a85f1664a2e541d82fa50ba442c63111094bfe1f592fe817b033c05e51258a564492719c6b71c6537962ab8de48b771adc2dd42638272098a439c6b710e509b6110826c90e31b2443848598e1a2162a02c0d3052650143e2487f8d9e21fa9b0c21f26c118160aa811681b7036ca0e443387d610ca047c605011d53c611b8359063953be3618998a9db1b4c2e554eb87f6138269fc42d1a7d4dfe116937ea9d30ec43ec82d6a9cf039c05b400f87ee1372002c48b01ea0492000c0490916003c00280010f0e0492a72c1bf03a509ee120827b1279538e2df83d2a9c3038421e8e24898f052c37484c6a9bf03944af54dd81be3a1aa6dc0eb03795366073895ea9af05740de535b82ba4d6aa51c6f70729510e12f9442a60f11e498347cb82b2528c08c479b8f961e6a96dc22f25b5027e050809f0c3929de12f8a76a9ab10f4a69c0e108a95346443816b005d533e31384010a2a107250ec14f143953363668966a997037c44854c987fe1072a63c6790d021bf22dec40d0d8e16f425454c58b4e1694345867f0952530e1f583d2a9832ea45c6854b176552fe94d86e30dce4a841189274850b356c30680bb0012048213ec2850c2209f2a5ec55d0abe2e02a58d4b1297752ec5c948838c960db411f82830712220aa5dd4b1296e14ac5dc54b98bba1c02a5bd4b114d5448615683632241399e1568e66a96352c4a5ac51d0a3e29caa59c0dd1c4952c65cd852514c952be14d9376a95b009c015846902de1402a55c67b05e9529619f831e81c7038c4af450ba94a141c286850b15b1448618682f4911f223c89054a98c76170aa53c6810cf21be2a52d4a515e6144456854a58a32144c6be531182724c4241bd353106e131256ec4e515b9025e1e8809707a9524e1329492a947007400a815907ee020aa50c3ed0105527e36392d0a93b165c0de549b8b2206f2a4cc3eb08760f42a4bc44125dd525621e80e10189524e2db81eaa9230fb40ae84990b1e1362a47c43b01894cee2ca815d09c11df6043818f00b61dbc3be80b1074a4ceaa46c12522da0f0aa45c4f50a694d8e01481ff04020ac49b1548982be1bdc18b5487840625fc2e1548587d610e41e8548387de0f52a40c15f0dee0fec26e547f81c602caa3ec87d0c964dc49e6827ea8f72eec5dc94798e862eda4b0c13b12c2048aa3bc231010551d609e821d02420c1ca39c7e90f1151c62b5856d0c9251be367873aa8db021c177c0cf01750bae17582ef0d2151ae1f683d0a8d303dc098546784564bda48bc91b122e) (ReplayFast.packedGroup 6 0x379454186350e6a14f42328163063e1fbc6b3859d17292a0e00a833b055630146a285af29e11e863d086e31dcd16be0e886250b5d005600a874716e921a6316842a802b2a0c00a86990e860d6435a82ab10d20cec576844b08b62b2c5c286350a9e5672574c6350a9e1cd2541c44b0c5a005434c833b0d6a0aac434885129e21fbc3e883030582074453fcac92b5a2ba2434c33b002a0d644348f2b29e224460b28b1890d31fbc3e8958490a32a14ad68a7e8dd7214434c84590972547c6b386eb0b3a17344348af6802b1d0c00a891088cb13f427f86791c3d005618c852f295a0cec31687210ce619e46f28a830aaa4e84510860f082205bc0148015003a03fc23284b3099213341e993792a221972541c52f0c5a1c8433c869906b21ad4155870d2bd23caca7893212aae058c2fb84fd0a7a1cd445087d11ace1164ac28a82abd31fbc3e895e92b0a299aaf4c7ef0fa21a6435a82ab0e1a11646b395850b3a29b2aefc6350aa21cd2488c91114e5561634c82ab2bbd54462f0877292232decaf48b20911f18dcafe400f8e862dd4afb800f111e503c1c586b50d320c0caf68910911f003c14d888ea3a740fc8e9817d23352446155870915ce2a3422c95f1067a1fbc79e8d66911f0d6439582c92be629cc1bb93dd2a21003e1ac82c90dae003c0dc940f12220e0418b808109ba112c2cb85911162223c947491192222c82007c39505fa0d6415586b50d32003c29e8a73067e3b1c3e792ad259a1cd42fb9320801f0e5436b800f0896164c1ac82ab0e121ad44588ba7171618d439a88a12b0a0cf45905511867e5442007c00f02be166aafbd5f716ea580caff940f071657b453955ff85920a7c36b96052bfe0c5ab02c2c90e5657cab01d5f705922dd436b96030372581418b82310b2e2884b03c6070c1e1972b02d40f03761a6405b95ed2c093bde77b87f2ac0b0aac5468303067a57c481f92470fde092caec560396ea57dcb018b20abff0544aff560385921cac1c883770dae0e54af582fd0aaa118c1ac82ab0d6a1904af887ef1b6e0b6416b811f03ba57fc18b82310856181c304844b0a06389414055ff8aaa118c03f84cd081a12b422586d1110254ac1e955eb80f201dc18b4911872a06e415587090dae244404084dd174e29ccae483432bd524460dc89112bfd003e007859aac031b441e584a8abff24543b955e9abd22f02afec63518a957ee1bb838cabf30e54984838eabef1d0c5d853178b3e4c5c00c55f58bbe1b4431d83cb0b8557ce1ca838f05360ddaa9ac59d075654d2af8c35926cd57be36884acaaef55dcab355ed8606044c19f9104abd756143f755e98a525724acf87f0abcf13e478855d58d325752af2c23b2bb5578e31095daabc314ccaca55cbab961c82aefc3031d8f044c19f82c290b308ec15586b50d3211646b387ef10b20c740c681851d8d5776a7a943d1c854e6e34c939aaa471594205952313bd576e18e9365a6ca1c6a9ccc59d273157663e882c0a2131a6488455d7845a47c2aeac303054a0d348db55d3856a05ac19955d182b606f2ae7c3f928b157360898bb4ab9719e427d55c9868653c2ae3c1e30fde36dc16b55878a26561aae2c5cd0855570e4508734ab830cfc53555bf805205baad6c3590556153cad655b182261e7cad84f678ce62682415c403105506ce449888d1ace20ec7b341b18362015c0d944938c62124aad9d5b319e156f635a81e300321b9416b4f87a57e1d547c3831cab772164506ca0d003156e629583472a9156de13e82251ce156d61fc8454ab671d0c67955b18f9e0b0aad7c70d046e549e1ff9526ab5b116c31a8735113e20f45c28c85067614143934e438d32390a128c22504090926124825110cd56ae312876aab5317e427755a782aa06f24c4c9891135569615382c6ab470a2417e8392ab43044c1538bb583a23e8c4cdc99b058d2dd65ba8bb4a8030a9c11b81d1064650041634b7594d62c6c4db8b74ab3f02b41d58625102e1092875c1d1069243aaa06d40d0349567644f8734ab371acc7635599813e05ba763c69908b212e43cf8ec6ab2f1894acb4a2b88fe28ac2745597854e0cf49b381d10b5d4e6e1d5939b13ed56563168726ab274b3442655918c720ffc99a558788b6044c34c82a702ca0cfcac384ef0bfa17e44bd8322ab1f0a6c13e44078022101a158c68f0562103c281550388d2540c27d53418c5e4d02ac6c54d1741562e1a6951cab13399c9e48200ab0f0a9c34c883f108a1d6c41287d126da11fc16183230dba17ec40855858d32116425c86b31ec6359a415c3bd1055505e2cf9416ab07037406255818d9e0dac4b342b1855e0ac2abfc3ab23dd55de3079576aafb158c9ce557b8d9a1a42abcc62d0e4155de23185630a0555d6123861caae7058c9614c858a9e32125c2c70d257e2e12ab8cd5b017d55be36988689d5f3abc5d052c9a59231aa9a2c641268955b633c84b2aad71c443259344a65705b40b5932a93bf15944ef55698cee1c8aab3c563130d5596195861c970b555c1d84567970a159c5d0556387e20edaab0c66f08fd557e0cd8ff6a6eb1ad49ba54c98a0e557a967d2cf2991370622d8dc0aabf15046424c2388b6308a884c45922113e4e2cf8f92812b025405a555d8c261a42aa4c2ab0d3e5522aadc3e7106d556622c951eaaaf17ec336831caaab)))) (q (q (q (ReplayFast.packedGroup 6 0x27daaefc62513914d7633c867326b9576607c816eab8f15bc947554f98ca0be4652524ba722553a623d24b2146097c91b4c3b98760d6462352b3846a4acaae0c54f171156f62e585ea980b0eac6024a45948a144471d46638a320d1c33155ad88b60eac28784809e331c2431a83ff10ce1fc44518f19063954de1d59537189d346e1a383591a35369e25b8da6908714b442155a98a4e27dc456871aab3b102c28155878cae1872571c049008e2b8aaa4c63d271d54965b185ed1699543665d85ed19f152f69568dc09d6f0ffc75b53e38fda210440b84010756188c20e45d9a7c61762a3bc3ed07a9510e1fc94769287145c31580ad1285502e96887a0a73714642f85365854a1a9c1d8426b8442071c13581fea63f1e143d5931ea68b021c05c5341826604bc363934ea5a718b4964c6a90e413e9e37a84970d21271e15a8338934b40440ce90d6909f02b431592d2903711dc20e478d938e006205ac0b529b2091419b45f188c2152c63541a38802059429185f11026206c41d879309da15f40d145f188020594291878d09da21149b6884f0be226923c6c1650a4615f40d189a50f1a17c4966884e9f47152c6944f878e2a4d122b3d4bd0acd3dee0c795249ee3090ca864f2b81a6510a038c06900e1370635c95de989f1a8c7bd4ae38d6e4d024fbc6a313ed2a4e3128fa2934b1004284842090b318947d181d1134917b634c940b10b21d245ba8f710ab23cac2f6852b068e370454986270e36223496689ab09ae0d54aa48b2e95271a64a0588590e922dd47b88f2b0bda14ac1a38dc10ab23bd415584d706aa3e1caa487d910b63464ade8c4e8bdb216453085271f4e3dc4a05874916ea15647958ef50d6a0aac38685ed15c62a4caee8ae09f4f3dc4a0588590e9237045ba4f2b9ee221643a4885116e9346e9b28f2a90b33dc4a05863d2ace4b2436b83191a3656742ac8b750a7612c4260851f295a3e9c1da92952736561c9b8835510b20eac5e05587a8163dc4964959d0ab214ecac3939b8ab20b244ae836d05364e6c340860727a253842804d1ba59229ca42cd2c90e1a314442c8d1aab3b4b247b88ef51c2e561e5bd958597822f1caee8b3aa593502c7b895110c7a559c5ba95870a3e5674ac292c90fa62dc4acf8ba2ab3b502c7b8951116ea561c28f863d2ace4b2458b5587a8163dc4a88863d2ace2dd435a82ab0e1a298428d8a670bdb11642f6553b8c46553a964c1132b0a54ec8844f71801e3dc49649557978626dc59147598eb247f4871819d203d547e15595c7135554462ac852f2a221c84ae586730c1e4e3aa88c5590c02181c9c7868109f5502ea88940b16e654665d689b716315446534940ba8161ad4a52c70d2b0d502e35a845b14c2143c38682ab0bdb17b4536539b8c7a25741b6829b08561b2cadb92cf87f25352964c00f16f94abe36892ae8bdb1a642f652af8c763eac32e85c305420f2c22a47a187ee11522f6c59d2a6a0eac31187a08367116c28881b30e3617b42f78d67107e4aba7b8c00f14e93b9e1ab8b3c9c3f0d5caa445fb907e21146b3936d0bf60c8a6f2c33d185d37062ac8e168ebf1d7c95e4c0587fe4b3a55ec7ef0645126e38886cd0d2212cc24d815314ff4d3c09749ab855626aa428c55d27391cbe11d831c8e4b12f46b646eb8c6a549a2d7c6270c422af2204c63f08110c6e09f940a85870594a5241d38d2e0aac18181d126ce0cf4aec87ee802b2ba42a792c8801f074c3a18747001e2dd46be400f8b5e112c161800f02ca003c0e9874306b21ad41558065002a0c942fe831b15d2153c7b8431b9a0a352434c8dc0802b003c3f9831b0eb600522d7c1d30e8629ca00ac66b2b51003e0e987430e8e005418c800f1ae90c6e0e9874306b21ad43f7936d114e0c6c6ba8ae91a910c6e0e98747002a1ad4155870d06321a64007845b1acd0b0e3a181d30e8e005418c84e3001e2e6a0e9c1d30e8e570400a81d306b21ad438695950a0a14bc161833f159e2b4c55a859d0c4610042258ac70c6a2ba42a788a3113e219c41e831b09d90b0e00a95950a5e14144d086930c5a074c35a870d05860cfc2d7859d0dd6116cad69375109a208c9cd844b15651baeaca852f150916be316844b14fd0b0e19e81d38e4a0054af085af0e4a0d6435a81d305863cac532816517210b0e9b688a7180a30320e9c69b0b5e1c9435a81d3058618b4225885085870d644888f2a83a71a6c181872505561fbc3e882c3058256141ac82ab0d6a36dc16b81bf03ba082c16c80150e1a268433986eb150a116c6b382630b3a074c3c445afa9e21fcc3ad8725055616bc6f28d0f15a61cbc6b84de5855653c43f787d10b5e561453647258e8e1c94541cb7517251c9600a852f2b29115e2978724802b1d0c00a845717351cbe28b816508021cbc33584ee88af1a6c22b472f82ca08dc38684010c561cba22bc0150e8e115c5418b928e5f542439784ec9507005419d83590d6a0aac5418c0d1502059418f936d114e3016574844b18092a0e35a801506760d6415594f126da16bc4538d7115d2112c5414b8582ca145ca8c4457970a115c3358747002a0cec1558e1f002a37945418b150c6a005419d82ab29e216bc3f895af1a1d2e163a3801506760aac3168b851c3f303ca7885af1af12e1619d82ab06b21ad45c2889f002a1c3429787210cf2) (ReplayFast.packedGroup 6 0x5a2e2d28c2527da1bdc3bd85a90462080c30a868d0c0619dcb408ed9070e1c8c198965d1e0937363bd85a51b9a37246388cb303c63b640e88c20ad133ae42c28f34ad0f309437b85cd05fa1dec301867706f20e049f687232d0e5a246e48cb31b9e308415286a506962162b44cc2527da0e0437b85a50ef616a411882032d125a047d881e31caa31d2b44c77b1976309437b838127da3ec40e88be2ad0f16946ea8dcd185207447d856819e26161475a4fb19dde16147584e5583a22f62679cc8f1a2e34ec2f68cd08fbb0d1c5fb46b1976e30846e68cf318e232cc35882ab046e18cc0f183570fb91dee33b877b13425a047d8877b0cee2684b4086030e4219fcb2c96712d0e593c7cb87b70b263954a6d8392ad0f1dec33b89a12d0219fc346822505e639563bd867713420df4b40965912aa16a40ec8239164639545e156858a5e05ca72ac36906aa1dec33b89a12d02173419d85a903b218549d186252ca607445498ab11896395442b8235031e5a0e3dc8256ad03182c301865d280e59c2b29ca932b264d9a4d8d653136159fea3080b2acfb0fec52a4a31946239460c7817d1ca13096118964e94ab08bcb0d4a418b4a2954612477b94821dec7d8c231061a593a3bdca410ef63ec4a03967d1ee93ec65208fb1280f182c30193889f6329043bd86150d1a3dd4a018ef91f62501c19b965dacba1e761a5879c9f631dec52094031df23dd430a8e13049e30bc7d8879cacfb500c96a567b8c4256a2b3ccdef1d72092c758567784be3ad2b3ac225040128c65188e52acd30fecb0d566180f601e4b0d4a41acd2290433f868d1dca0e0c1794a41acd2290430586032cea0df432e96612cb159d6b34943ba87619fc34682f505e6053c30586030b4a19741fc80eb044a4d7c2f55669acd259c41a9967386c60e4ab38c67f0d1a0dec77282f2acdf3cdc779824b1c1559b678f8edd049637eab35c21504323b6a772c5a50b520a7c14d82009cc73b947a082bd1cc54df61b4937cacd30e549748a412cc1599e19e8cfc948316a49738a412cc608acb2756658cfe19dc37e4a418cee4fb438242958432036414a477b8cfe19dc2e68a410df61dea528c5a50b4e127c1ea45d98b6e176251fced90b563c324b9c51d0a42345a3bdc5cd0c16180c32e877b1bae28fc52085cd12e51dee52085cd0b4a2944b32877b1bb625ceb3393ee8ef72904b32877b0b9e19fc34685a50b520a7c14d81d7128e2954179836306f633ec1a28972accf4ba40a9943b07ee4de2b32c5cd2cc7182c301865c94a329242e78a5094831734305860314821972b28c34b12e5295661685cf1851290617e877b0b9a19fc34685a5051208b452a830b070a0a6c1c582a106fe59444a3842927ea28fc6ea8a41270a30943b983f70696372496c965b8b0a3b029fad65b0b9e2d949fa8c28acb730b467d93f58696594a520ca41147e03b4116867f0d1a1a142d2867707d64e149bf93f5073937666c685cf1b2129562e6965a8ef7173433f860b0c06169433b8dd914ae29546ee85cf1bbe197427386fb130a03b43bd52e98cfe1a342d285a905ea09b497453fda7fa3ac2b30c955286d55a63019568acbf2a3c0e88afcacbb37640e88c2eacb719dc38256598cfe1a3417a92e906d25952b2bce5908ee3cb2b2ac225128d57de2d285a72bed594e15386a5046e074444d8c070581486615d82bd2431237608988dcaca30c2418686030c2a182c7d883850cba593e1fc961aac9b1824308865cac9703540a0818f035959265ba8d7ea7030fdc9c046f5a3824744125901c892b1bd424a5647abbe2102b22c5e70bd2020ab12c40b2c49590e036806909b14ace32186cb0f491376034806d09b920b62ee954a8dc318a495946df82be1362249c6df0dc2124a36fc631077a20b436f8492a8cf00fca335641844607fa22bc35108ad58fe0268051096558f61d585292c5d0abe36a82af0d2158ee16881e89e9703dc7a554a180a25282b1ccb5106ba2ce2a9dd27920ae066c88f4ef7868602b477b8f008a37146ca9d474b84321d2a161c2a705853c061a18f0087770eec991563782a2408a93ed27d222e11dc94056358c66099ab19c83b0cd631aaad8c70b08b61a9cad856318c520d3c38d562f8226449ab16c55d0e7958aeaf58392ac530cbc1c85627831e4122b12c6490889588e2fb8734ac43044c897540d854e044ca068322ac3f0fac1ea561d86da4df2aaec2a70d42576a991c6bd2645547e389955d0a053bae35b873483f707eca76489d8d7e547a2f7c45b1dd51096335865f0cca19b444e441f884a17bc20f561b8b4a17aaaa0c6270a2a5502b0cc89512d22a4ab0bc34529e156ae2ce870d046e56aaa79c59d0c460ffc3b5498188061daa1cdc5cb0b8a0e6ca79426786ae26ac0f1898104cd5856118831684870acc1218338ac27074477253238c624c8ab08c0ad03a240aab07c6a702260b1ab06c52d0c4e3a3ab05d5230c921594193873eaa671c4ca99531b86d64c6a93dd11508f249eab04cb5d0bda2d1ab02c5ed16a5580e2f68c42abff2d7c2f68b48abfb0d1c29295da9d2b18ec74a55f787de0f4aaefc59d2bbd492e31189f70a36492aa67c817299d57ce32e80ed08a957c61688124992f336c0078c96abdb2e442a68b8e84a7095c06b8252abd313045ba4c238fda308c42086e312d2)) (q (ReplayFast.packedGroup 6 0x3be41658a4b1db11a5e33f86770df61bf40ac964485ff1dec5aa42678ef6099c65d86b10cfe19dc17f86970df617344c7897706a22f8cb298c8692ef099c17f8697131e0cec3bd8c8f0ef619fc33b86b10df632ec663869d0c4217344bb498f8cfe19dc35886fb0dfa1dec4c886030e460e540ae89758c0603ac9af469785fe1dec1338cbb0c16180c33b86970e46331c32e964f045659445f1469786761dec1338cbb198a1a5c2d28cc10b9e25d46638621191e25dead48c9c92eb1dec1338cbb06a22f8cacb8c8685ff099c358877b05fe0dec4ba8977198925d6358867f0cee237632d86fa85ff1dec4c789910d6219fc2d4867705fe1bec37e822f0bce0a8404181d702b250da17fc77b0cee180c3918cc70b4a330465d86b1198a173c6e6834b17c5099e358826705fe23744ba837b12ee0a6c63d49779e821b9452a49758ef6237467e82ff04ce1ac433f86771bb225dc4ba837b1e823c2437d82d10bce4de43db8e889bb30a6c46e4cfd8b4a16a41108202940b281475e48dd99fa376446e836516d5376667e877b1bae37626eec03d0b52169c04c80f9005d237646e82ff06320d4a6edd52d14e93766305861504fe292c7c440178c06005a6ebc6032b89375611b95da99fb099c59e4bc9ac8a598a46ec8dd0d620bfc5e48f4091bb16a40ec8cfd0d621dec2d28e6312aa3a241688f09040e292c46e4cfd85fe2f261a882ff054a0cec1bd837d0b5207643bd860b0c2a0ddc46e85cd14960a049028b232cf22f2467c8ab10d4a18940e88bb5031e37c25e4d6531785292e2d285a9044a080a46ec60308550bfe13388dd14960bfc7a94b038f2a06b217fc6b11e7e1dec2d285a905fe2c0c7828203040e09e497992f500fa38c479294371792045c7534bc9811a5012581c6b11e7e0c0c3bd85a905a23a14581812f00fa05340eb8ee096071ac479f867f0b5219dc07b8ee127da075c7ba80810b6e3d7c52886ff1799292e133868d2ad2292c778879c949731f41a68a968f3b1e746f28cfc948339e474d85b71d1928169ef8eb491bb16945e442678b4a16a43bd8259040e1ac430a868d04ce23745028f091df629047828395066e292c3588eff0cfe19dc0718df3049a066c72b94490dfa3c4c3738c2c94971a3430a83371e0a3bec0718a8f049a37ca520c6b11dfe08642d4832706fa3a840ec8eb51db2051cb2f85a903b23b6401b8eb50b4e05ec0be8e571be64adc1da92051e265a04786941f07c64f3a502c8dd04ce16942d481e31baa2904502832706fa2c0c0ec8c2903a23b6c7588e9f04be05f471092051be128162d282590d62185434686030cee1c8c1ca83371bba4f04581834d1e4a097c71848dd84ce0964358877b0cfe185434686030b4a19dc46e8a4b03c629041bd83830e460cdc6ee8b031bae0b441818a050dfa512c742834f1851375e79f8ebd032250c49eb8e5a91bb16942d4877b040e3c241bd8f050d623bfca1582b91db1099e13385a50b521dec12c820711ba3c2412c877b06ed29062d28dd50b5230a40ec961284cf2904155826706761cbc3f893690032375a133c6b106321dec12c82672bf5312e34e8c4a84cf19dc3018723148208ec18c85a50b521dec12c8207051250ac6eb863303c6099cb2e8ed89baf16946ea9653185129567a08f890dce29541fd8f7c9b9b3cfc7ba86e714aa0fec7b24c4b8c4257f2520c5a50b521dec12c82070d6219fc30586030cee173437d865d1482312c77f8f090dca0dec3918f05068a377a625c67f0cee1ac42e686fb04b21dec2d28a050bda376246ecb6503c6312a358c8dd0c16180c358865c93631afc319835726251ac611686b102be1dec18b868d1b9a18541bf8331051219dc301872305fa0a8400b83f726f24e1452b8957069626c26e6c8dd280d28166ed8cc503c631ea358c6770cfe237437c82fd0ef6182c30a868d0c0616942d485a7280e197421589a105120a7c1bf80ed0662075c7d886b108a20ed45028e5f0ef616945208dd91bae37349fa96669f6316a446e86030c16197414f81d70d1a501c30a837f06620e2c33b89a11f625974b2d8f64940b1dec6bf91f100a228129f4cecb1d6a16dc76b4dcf87ca0f9c7c74d7f8b4a16a49e64af59afe2b6c584851d15e935fe9f48d7f0a56373a9f4c5250a3e364a6ebd50d1bad4b561e98f8c9ddb3e342d58eec9e53380c70484771bd137662d28dd91b0d292e4c88a4b03c625da72fd2d51ee939569f48e529c6b4ff476b4dcd9eca3d6423b8e5e94931a8cb3d4a17acae3cd246ec65b184a179c6e686f70b4a1dec2d482310406112cafb8e3511ba28163bd85a5009a2644525897727e6078c50b8f131cf2122c78748dd984a38d42f38dcd08a616943bd85a90462080c8f892dd131e29244ba8a0503c6237472b4e359b9a182c3018c2508a616943bd85a90462080c30a867711ce09fc18a83792d190a763058615053a03841404dcd9b9a30942d2877b0b5208c4101860b0c2a180c33b83151c6a0dfc1bc88e705021c8c070935e9c6b16943bd85a90462080c3058615053609fa6e6cc250dee16943bd85a90462080c30186772d0e0c549f68dcd07f2196cb458e552d223df4794858504be3b14b478e349cab31d44ba89771caa020c0758fb0ad23196c18a86f70c0619dc132825d2d12389cb47c38701d6012cb46c72326bd) (ReplayFast.packedGroup 6 0x1f1e112828083c30784243c7c7090e122474647c79f36123c7484783829e408a009c01307e24f923b7ce531d9e06746f742ef8b1a06c607594d680271dbc0d88ea90026512473241b18ede396c2c682ef0f0638e43b78f911cb615d42d285a71f2a398c764818107ee06c4213842d25a906c606892df1ab606c23c1c2ef0d16184c02580131cca37742808ea90ede3e4472d867f0c16180c33b858d0e721c847ca826709ca1e0c74594691762132c3c5c743175d1e0e72d876f0b323b2402580131cca3774754858d1f2a0bbc7c881810aea03d473c93fb0c1a06c63ca81b08edf0bbc7c880131cca1dbc07c8ea90f06060445e47839f1e0bbc34580131cca2554745878b0c261dbc07c85011d52008c7c88e5b0cfe1e0c76485911f2a12b456e478b890a122c6e747839cb615d44b080cd01aa02cc701476f8026046c73242ef9cb61dbc0098e650f163aa4a248dd71c721e0c72d858929b23e5470182ef0eee20d44aa89768f17396c2c480131cca25547ca8dcb0f063a2c3e3878b107225de7ca8e8b1cf23e3c72d85750b4a25dc26286d70dce1b8c7a195cf1f31372e2c98e5a8f07004c3c18e649b7719fc3458daf809a01442574d8b9b5e372c6c585071b753a861fb84d89d0b0984a024c5996ea316272dce850026399474f8ec927ba396c2c292b71f1d396e33f86771cb53a7e0aa94da9d0b1b5c0098e651d0a3e643718f8f1d130fdca144e858dae16947428f8f0dce573c7a14e85802639941fd94289d031d1c3a18af29cc7004ca078e649cb72edc95b86fc9caf148c2928d229bcb180c9ea4dd9895a12cc1fb83d29baf012c6ee4dcf9f1a239e2d285a72c3d22f6a078ec88f8f03d473c81228f0704ec4aa8e8a8ef30d4449c476f8b2e3b220f2c22104de251a057c08901ae02ba009c0131e860af47748017a8564fb4b31401380261dbc3c18f2d1bae3b246e780d90f8e1de43018677117a08c4b2783f9002e0c5439183510e425184a31837902ee13d40f248bd8f06598a00bc60b0c2a1694118964f07f2005c18692dd00ea239c46b88bf1e1a078c45e47c781ce03847018e390f8e021c0574dd781d60e047bc95d10cfe182c2c88dd71f29373e3bc818f29b2380a6e6c2711d0d1e0ea018ee9057e1e0a3bccdcd1d92004c3b78ea90ef2380c0c18dcf07163cb26e7c0d70f8e50b26e6cea90ef2380c009876f283a395c3e38e851eb11de67548e5b1cc6500c77487791d02084c10b8de48ef316942d383db00b6373c52a8f991bb20f846e68f8d0f0e0f4c3bc842708764b7c71c4dcf81ce00ec7c78dcf12ee0f7c7cc81511f1a08c497b4e5b808e396c6bf8f0c9cc7398c72bc2bf1cad3a06a018ee9057e3d647408e85870a3cb2740c0351d92050406c94191e65398e1c38f588f8f16a412592e51dd11e0e1c28f5880271e0c0098e631afd004e0098e8b01e21f1c3c183f707d63e3ca298f8c8f8f3c340098e8b02723a1401a80470f0637343b0867f0d1a1a142d286771d023e3c9f9839d1f1a1f1c98c4e819e1a004c74581391d0a00d402387831b9a1d840af8e81090a39e47ca858d09b13a060788139024a1f1e1698f7906fe1f1c7964dcd9d1616942d383db12ee29547cc83e11f1a0f54242826294ab08c437b964e92ef0f6c33f868d0d0a169433b8f8f07be4fcc6e6401392ee3de4009837f1e59004e4bb8f7900261f1e06c8a5480273c3410680130f8e0a4a52ac3811d91004e0a880131e1a096452a8f2d04be38e409780231cbf03840614a5592ee0dfc7bc497780263c3430a868d06aa25dc12e8f2d14aa099c1ae835b070a0cc459f4a558cfe182c39d49779e1a25dc796820d0c1618541aa827f0f8e19fc39d82670e663e54a718e3901a60a4a4bbc3550cfe182c4bb873b04cd25de1aa8f0d0f52185434685a50b4e1ccc7ca838506623a1432d92ff1f323e342db81eb06b22d92009cf0d0cfe182c72f82e31ef2004c52a41e59f2a3de433f860b12ed004e1718f7905921ea42d2801300ba05040a28ec91f1e5244a268f8d004607947b68f9883cb4ce42db8e3903d6037499f401385c63de416487a9006a3a0474280131f3207940df8e57a8063ba20f2d35503d2079471c85b704b203242208f8c80273a041718f7902a20b2402387a90462500c77481bf26aa079471c825904ba030c79680130122518470183db1cae1d826f2cde51e593a067408e8584160834774942b1e593a061718f7905921ea4a018ee9037e4d540708e389cbf0b243c18e5e9cf312142d285a70912123c7c794771f19398e17282c91cbf50947454e5b808e011478682e51d15395e0678e3900964b6a718c0f72691379632d8f989bb30f6c6e783e114a23e326ebc35512ed0bbe04385a50b4e0bbc213842d29863e326e6c39d1f1929567ca89778e821ccc133477b81a2036471342ff8c16180c77282ff2caa197217fc2ff0c0610ac358c2252c9d0bfe14d867f0c16185434686030cee01d437d8a4b06d20bd414183930f6e0384a1d9413037901d61868d7e802f169403a80170bd5099e13382ff1b9a2f0c1aa86b10ef62dac7738a55164607446eb89769b9b16a4346826706aa18540ec833905fe1ac43bd867f0cee2f0c59181d11dba25dc16683030b9a39dc5e6944b0dfd3306025804f050d295630586150b4a4bd4a15827e931f0b4c74049779dba))) (q (q (ReplayFast.packedGroup 6 0x33f41c58e751d9a3b5c9f48ecb09163674a0193fc801b06ac01e80cf007600340f2838b1c3900360d5865b007e0efc473803b00ae016c02c8013073a0e2c7668eb527d23b2c1cb848b07865234406800d09450e760d5803b071639d20d5c03f007606ac9748cfd0cfe196c33b86ff077e239ca1593ef0b4a32dc65e8ca31d1a372a0d5d2e919fa196c1df88e7140a163ca15867f0cee1bfc2d284e51d223a6c520839d0355139633f86770dfe1504272458fa5d233f41c1898e8a83004c1cf82d11e1e3c7451f848b0dd2367a1dfc67f0d160efc25744e59e8e0b44789403f86360334a6b803e873b004c1cf85ab147e4f641688e76807f0fdc01e80d7019e00ec0668013073e169470e8eb900963a9c32d81e51d6a4fa41ce937f007e38d4519439d9dae39d433f85a50cee3af497486fb05a21b9465e431b807a035c067803b0026169418d839d0b32239c2c9858d1cea387475c8ecb1d9e3b4c32d81e5091e106c9f48d18873b19fc34585990b1a387475384b2863719fc345831b095e12b42ad8e8a863700f406b80cf0076004c47384e5063639d42c8859703c20e7474944e5802616947668e411e6a16442cb865b03ca07847d492d90836346218dc57501ae033c01d805700b6004c2d2831b1c3a3ae4765865b03ca0e5c24593e9078634646ce8807075620c4261431b8aea004c33f860b0c261a2c2c8859703c21ce427d8267073a3ed472280132bda0c6c23b8dd71cd50c6e009831b2bda11cc756439d883611cc684403d807637bc01e8e05073a1664272431b8912004c07a831b17460eac5b844e591ce0efe1f593f2873b00f470288e7007a38141ce8e0f27c200ec6f791f727e50e7601e8e05007637bc066867f0d1614f41ce94d709590e7633f868d0d0a169433b91f7073900f66f580130cfe1a2c1dc8397007a37a407883bf0a7a123c25984e50a82163c6f1842d0ff9163e2478013072e033471284270ff91506247853d00260e5c33f868b0d1a19dca8f87fd174215045cf44e58a7a37a401d8def002619fc30586130d1613942ca873909f6382c13384792bd913962478013073e3ca45c743bf9c1e00ec6f783bf1bc616448fb94d4877f383c01e8de900260e5c6f5803b1bde016c0698df70b22196c70983bf09ca382c2c785ab285637c22c7c01308f20ebc6bc8d0f0ff6148c3bf9310877f37a40ad83be89cb00ec6f780cd289d00f66f5803b1bde055401e8485091e122c7078e090b1e3a8201ec03b1bde03342728de301a637dc3bd865b1c26378c01e83b9002619fc30586130d16169429e842d096611146a689dd1a9e16ac2e78e651aa20bf434b44e5807637bc0aa8013072e0ee46f580cd0cfe1a2c34686771bae37b407a87fd084e22f470784b32a3e52740098e0b285e139470484731ad122f60aa949a8ef7258470743bfa85637ec15e8df08077035401d877b01a2378c0f28df30cb6384c7538e050b6e004c2d2942b1be216ac5de403b8b521dec97380d1002619fc33b865b240a393471085ab14a200ec72083bf196a22f437f8e2b0dd22efa65ace411c7a19fc3458e19095e122c5d143bf81a2481401d8e4114a238f4009877b0cb639342d492e71c4216ac33f85a50cee388c2db83bf0df237421dfc65b0dc639320d5c6e91ba100ee068920514a238f4009877b0cb639342d492e71c4216ac01d80cd0b4a0fdc0d58e191d52388c2db8a3526fe4ba471582d1196906ae1fb81ab002603449028a511c7a0e5c3bd865b1c9a16a49738e210b5600ec02d80cd0cfe1694026815326fe020c71582211c4616dc6af83bf28aa26644068e4904ce15441e143bf837e016c02c87af109207a418185d6835703449028a510ef616a49738e210076182c30984450356515401d92050b521dec97380d11c4229440d5804d084e38f432d8e4d00b603347208449077e388c11088bd010638ac0a682bd1c290efe00983970b56350c40488011db60eba0d5c42701a238f4009877b0cb639342d5867f0d1638641df83f7088e3904257848b1b3206ac57043bf81a2386400983970ef6196c72685ab00b603342d28ec91c824fcc24583bf1b3a283c40485b71002388c1d78cfd044211dc974808302ae3852764c0d11c32004c2d5877b00b203342d28ea91c46350c2db880d146a1ebc9bf92f91c553aa60278cfd26fe4ba23fec05700b61ff2528c0130ef6196c06892051c9a16a49738e210b56033402888e707d63a2c21c8ea901a21dec90280130cb639342d492e71c4216ac1f58e8b087239245288e410af639040098ec91db711dc4aa8e149d93112c6bc4ea9807619fc3458e19095a4dfc9748e2b19fa388c1688b4c9d4f10ec7454e8d80260e7c77685b7147d3a2e2d285a729851ff63fe81229c07551409047fd8f0e1ff41df477b8ef648147014dcd81be373273cc6e7176d0106118804085c3182c30a85a50b52088c100820325fa0b840768eba9ccb37c4a018dfa95ab2b3456a83bd158d398e756817b1cd5396e7d481931cd138e671c818102fe3daa71ccead03323a9a5dac6a51769380e06c80d51bed377602480471e1d20e641c8f9c9b9f051c7a349478412251c4b74d7b9af6173c6bc4dcb9f6650fc7d2498f9dfe263c7a04d7f846247c256ec14f037925de043940492c3164474f48bd85ca35fa41ccfa909163a4a240c4590901) (ReplayFast.packedGroup 6 0x23bc2118623087e29347928855103200cc01c89fb0a4e107a240c6c72a61108e47788d90902188c79288551032108c0198039083e141429389e513d2132c3638a210aaa10cc9d244818d3a188c79288551052120447b4423806600e420085150845120601c80350a4e120246cc43f121d23362aa859a916700dc01a83412b4910fe21f89cd087e28dc4a589fb136e236221fc43f1166286c45989c50d5227c420080330072143c3538f31104e208c40b883b0846187c3158723116e0d44a978924916722cc3118625125522ce21f8033006e22cc466893b1cee24c2466c8b3087e00dc9d7833b119a1d5c4f480370072145c42788051e7d23360198037119a39dc46448b3887e230c4dd892b275e00d41a888b313253cfe01b80390d4a16c279ad39125713cc622d953c980f0b1c60382569e5b20943e8953d0cde0b1a456c8ad1e493ca699495409e4b00dc01c8db18d3a16c2285c50b1cae36c22c7c13f028a42f2170c58f05c12f262c78bc89e27163c9c04f118b1e5912787c58f294120be2c7882e8813163c2044f0d8b1e4a32784c58f2bcd3c162c795028563163c15843cd8b1e0f3277dc58f2a011dce2c78772943b163c50e4ef98b1e5342776c58f26fd3ba62c793bc9dcf163c96d4ee58b1e4eea770c58f276d39ce2c78e729db7163c9d842998b1e0a6276ac58f1e21028e2c780a2861f163c187446d8b1e11b24cec58f133921ae2c7886a9d97163c9bc4ec98b1e4aa2443c58f110d3b1e2c792fc9d6b163c97b402f8b1e00ba753c6830df9320e0f18ea6987730ec1ae835b1905104e050841293e71a744f94ea98e2255ea753d323265a3702751c59d0d4a0a941d84ea18b1e0fdc9b74e9b827a0482331c1650cc53a663638fa683671c1c0d945ef8e1617ba459c6a511651d7e11b875e9a130a9c6844e978512598a748c3412ab91b8638386e0992f2dd464b4e8d8a0e4f8a5dac625176937de28f8df68b8308dc2e04e81870a59c272bc50d1cad0e6e307839a855f16a415746998d323d5273ec6a32b5939de3119536913b0d5c44e4e2b8d4e38aa711c33d1c4539d6070948e89b70dbc26d4e658d9a58b2730c5652c49396606793448137011404d4e4d82ae05643804e4986d20a5c0f8827c9c831a8ca9a4e3b813e4bea716c51720f91bae38486ea90b31a9442c4e2b854e3b1a713c6a7236d388e35294009c431a6c9ba4e198d363e7a70ac71324d9000609f80009c2714ac76a4e0d8b1e0fec117899c9c0b08649e74dfb85ca39ea6fbc6a7254537ce2c7932b12a1246e48d89010e8a1d1c48a92d3121937c63398679095d37ae028804d08c61b1c2574de38fda4e544fb4dd7893a1f5a6dfcdbf2bd22edc25b8ba49b7f2e4c5c784bd173134e60a88103260a04bc09984a7269d27fe2f089fe81230244a3f4aeb8b1e4b72560c58f28851fe63fc8b051b7e145c69c47f9958214b428a8aea83f74faca2c863b03f50d7e09087f906bd07562dc81d5085d37561788f8b05e937462a88b9e9b3f00d40198fd09b33083c168830728e6049a6cbc26104be48fa6b4d09d212e09748534d4f81a6035c7e6466197762d2c1ac8b60890704fc091447d8906198423e4d4d847e09fa6a1c58f01da4b6c9bf86fa90f3163c02688789a330b34a124ac1958214646904d098d420d04af244158e0e08d43198414983b074460e4cbd831e05ec7fd4cb7847658d265ac6a51f0532162718532977b1a9408988b294a31c2ca844a458c5a18f432e4a418a2632123afc34303a21d7c9b345ff875658ba20dc2bf057a40fa0bbc4f702ed10660899108882b0d2c313859d03a2106495c84151e7622545f88a4110cd105620a841b2d0617fa20cc34b0c4e213442b8805266a1ee4449825708323cea520c41704ad20b631d882c947f1a7c2a78a449467144434f86271c761fb2272c29b06d213924c7c3ab0a4e263a50bc6a30c4a5682502c6a70c4a57324eec2ab2bb5263e79d88ad257126261d581d12445222637386e525391b4e0228e2c89b74a9415684db03fa1b4c44442a985524ae24b0c59d1b2d25160e8945a920b437c80d818322fd23e63138e6091e3161c39c44eba7a613aa46fd0e12aa2460245ed1ef2a724382459c34902ca50023fac7f523fd20c67ed90d902fa431a3fec14722151f363148dd48ef708dc44d46ff8d46383234bc3d309651706549833d1311020e041858f91f223c448288df136e22ca2a0c3ab2571139618683928887013c025861b0c1e0a1a21fc62d0a5e4b221ccc8fd0aa223d213dc8f50a9e23fa04dc04722b2026c985915304f63fd43e683eb0cb219541cc915d22e245ac12585ab128909ee021920520f5026e021907b01c2010c83d804722b21f3474c8e9704f6026c2218890818f02041e482008137031c0138025013602742e0954307a509ee021907b008e45643e68e991d2e09d413d843f0189128e1d68e810e8a2c121d6cb7515a10e7635f93168637153c61141ab8c464ee202bc6030cee015a02cc4fb00c9015e39094b0807f19fc305873904ce004c1cf94110e6650547d7400da9ce003201ec4391d15003601e80d7063600fc1df88e7001a3cc473e80d71e6a122c01d8eb9019a569c06b80cf1c4e0334009839f1cb2285c566818301563a8c1d684271c49003601f83bf11ce00ec009839f0b4a196c0d5800d0592)) (q (ReplayFast.packedGroup 6 0x1c024dad203238e490c91d90f52126085c2d583e50282010c2ed499f80fe02041fb811d040a1c041bc923d247611dc87a498ba75e29141bd89ae90330a9464344e78bd2139c7cb427784ee10dc30e44e786d2206220fc8c30d520d5420f8f970d920c3438284e707f620646ea804d0f6e3c447658a3a9303296c5028c4490330fec18684e501d628740ae82f1009e3c4220fc98113160d645a2898113160d6c1ac899f169a4b4c28293af06762c342e6841f142e2a6220fc5cd13ee215440c8a5d075602b420f499f8c5a10ac5488bd1186626dc61c498b9316266e9d78351167d262e9d783511326265c4c58b0e932f4ebc1a88a5e93274ebc1a88b5a93170a944c0835d02264ebc1a8833b0c5a262c2158c3f136e31124c5c5cd176a2d8a4c0c355135e4ebc1a8898117ee2ac46718cf9136e33424c0c355135e26045f18aa3193a32ec4db8c8e93030d544d793af06760aac4c085cd178629d45918a05173926061ab8355135e18b42158c6117b22a5c62989b718e9253e0b285ef1579252e5f1835717b125061ad835917a124c623185551dc2140a495d21724c20af488848e389ee05c2469d627222123262cc81bb0372114477248c188a6114457592f10e01229610c8616864308ec1ad832090bf0d9c73247df86a257823e0d0db032a3f723d2c40107564e4c627441d903210723bbc3ab1c02313a3b5c3512b29136e78a876b1a2e2b6c6c384db182d1dae3b58f1517851dae3b58f1514e91dae78a8b7d136e3c5459144db936e2e721b7c0ad022614a47f241fd8c8e08fc1b781fd254a136c396c9a701320a1a33ec3571a1107de1538960818f053c0fb8083018e03222fcc03301ae4d4a262c045000a0f7c7144483827e131433e84828bef147c5ba4325864a150c771400b841a4c7c3bb80b90012002c70145f58dca51d2091c0f50912048a286c35b240113a611f83650505126635d83250eb6150c384850708b613a42fa85f90e6a4d9444f43258e8a230428688c9093224ac3958543064a2cec65685dd105a15d4271829b08564c2c1f485f327a20d946678cf70a12214c21c856e8be70fac2b4c43b29a5126619288c90a1a23042a188a50cd215d427186370e6a1aec35c8499197e2d9443883631ba6362c613930b03a2487a24cc5430e5620b42ee8cad093215a46728ca51ada0d8c283930b2522487c1f48da10b564a222b4c57509c6217c6498cd71a920d8c28395c68933150c39587090be6109c4168cad0bba15d4271830d07d252e498584990ad2141c4298bc08ad335b4670849f06c64f2a24cc4990ad117ce2018c9b299232e4b238be0864b23242868543114a19a43e087090ed60c9431b823b0e6a199435d86b9197e329450f885f0c3e260464943258ed614344528543064a1cd435d8cb919363a3464643258c6a17cc4648325195a07742ee86c50ed614343ef87090e5a17dc4698c3d08c20aac16b881105fa1a4c37d45f78e5a232465681f30c6a17dc3b5930b0bba20b428688c10a860a6c1f487a5192632e464684390a12214a3d2c82d07d632b40ee863b0d8a1e943ef87f305560b5c99082fd067652e41ca815d01d6020a192c76b0a1a150c45286690fe632fc35d87350bee0c94580476b919214344608543114a19a449884031b8218d43b588e31ba656ac61348e3859220b42ee8cad11c6553c62f830d0a0e0fa463994b926161264429476b914a24c457486650c6a100c46487c10e1208ec4958a1f0c3e1daa498c9310a1a150c6b08d051d1a3522498c50d114a150c49889410c6e1cd435c8ba69283232428685431282238c6288c731d1a317a4a0c8c90a1a150c452866918ee0c3414d8369071a34d419d8509063e2c02498c8c90a1a150c452866910be2f1a495c50d0a8622943348bc691931d1c286874517950c9615581650649143631688c10e4e0cec96985430e8e1fcc1a888c90a1a0c7c66f8bf319ea26dc666431f82ca0c7a275c1651e010c7e45287f3063e19bc27548c3a75e18b446149258e8a363a469cc5510be3192464ca8b26ce2aba461c6c50bba28241c28c8a918315d464246698c5e3baa275c4eb064219a4b1148b790461f3c35381131c564dac23f48b38e1e18ec316861c83eb07d42f0956e8fab0d44123478f88461e3c19d8037006a1f54459894f116e23044c582a514723cfc352899a918300dc01a830d0d920ab4438836326160bd44aa853b21e122de3128a38916722b44598629128122ce45b88b30d423a3c449894b13d922de45b8f3b0d42224c4a588c891671a84747889312961d14501884f8d864eca3eac78f0676243c3ea88c10d42213c74788931296265a427c621133d1f563c7890f0faa213c3e989691376234a3eac78f121e0cec0198035109e1f4c3ea89690f2220a44dd81a7145200e401a858508fa27c2427c6a111651e3e19d83510f1e0cec01b8039136a2324498884f0c56201479f89f08f1f00dc01c878f1326230449286a71296213a3c7c033006e00e401a86a7054e252c16387b50faa20a423e878f118622dc315823704ad1e3e40a803300721e3c20f892a8f1f00d4019878f034e00dc01c884f0b0a26fa4ddc037007218846d84093812605ba4a5c037006a3cb249dc6c32a9123de994871a915b188445689f291df50f443944238846240a46cc2fd0e0110fe1ae8c828847) (q (ReplayFast.packedGroup 6 0x1afc22d897b05850a8e15185cd014e107c04592d30a0a4ebc19d9653073a2c4223ec2c31631117675785490a8e2e02151d2d305461174150845f8b261e8222ec8c3275e18b4969841f014e117464586c70b264b444dd445d87e64adc36b85050f1e0c4c186945d070e0de41c281db08563c84a7385931376033407089b508ba11f422f91eb0b56479223ed1230b56446a22fc1d1039e011c0a0845f0b56493c82893f9031e1744544445fa0b6495c855818f14ed11760239221237a43b4905921b211e0f9410d814104be391a151c62d275e18fc151830d28ba4e22151c62d275e18fca7392d3014e0fcc95b841f0dae230c282878f0d520a8c382842b0cba322c976829f07120dec36381db08ba25f491092032422486c81383e5043a011c06a89c105a21f5c8a8445da3aa46f415e90da854711242e685e90dda113c15184078b9a029c045841f25a614149d7833b2ca60e7658a83258d4a0a9c31189f7075621342d692cd0bfa0c72151c0a70b3a022c386841f25a6141446186a905460a9cb2986a5125e2ffc04184d117f22fec22c86bd0f3e22da15bc10f12d90a8eb298a7c8493009c016824683970f7451241c187ee020a0d2c6350e6a370433486bb1941029e045841f11862c7405381a515fa2bdcac092eb13164d9c54e81c11529069658e808b083e4b4c28281a50396059427587f30eb60924a77853d1efe13b42008d0e84932c74045841f034a072c0538237275e0cec69993731b0d06960538b1d0116107c9698505275e0cec5bb852f015a09246e48d8726ce044c3f887ef0fe6205c412879126b237dc0d28d632ae6368a124d2d30a5e1aa49d786c3135e55f44ef837928161bf20e5c0a7163a022c20f88c31b7236ccac092eb13164d9c6548c670383173450640a7963a022c46180a715a6070412481cb1a1d0926969852f1ae1072e461841f01162c740538ad303824b4c2828d811ae2167c31793670fe24db4ad788a71a8a19a46bc85470afa35acab98ef6838336049d7833b0b3e18bc68781a7846e18ac52840a794da022c58e8237083e4b4c28293af0676230c0e082a3014e36cc6e29367022634bc3f887ef0fe602b440b88250f224d646fb81a51abe55cc6ce40a791864ebc19d92d30a0a107c0458b1d046e070415186d70f1e18bc35b859f0e1a0a9c9b386a702261fc43f787f326da4da43e88d670f22229c57182c70396117422f84590cd20adc2be85492562069c053840704910ade317859f0e2e1d344548d27108e56bc2a942a388b605941928dc50b3e1adc153894e838308dc29781c11b664dcc69741c18b3e1adc317844b046e1c341539367129e1fc468f95271aa9022e9d7835116c64ebc1a8839d167e12342e693af06a20e7404581c11526215441489930d464b4c282833b1f2e560425a8ab1022655845da41c197b656045fb408b873a12349c585cd13264ebc1a888c316ca1b5c96985050f1e0cec387899b1f2e139c25a808b14f6044c5f289f707562154414847c811718bc35b87090d4617342cf86d7152618940e8884d10aa215c40588290f722b8c2dd81dd054619bc22e845f10b22ed44c08e33028608d40e08307266a095c3f1808b0e9d0a8e25a830d0d921e7c23f82a3056e0bcc17b8edd0de10e764c986a3091a17349d7835111862d942cf86bf054a0e74384875708b61e7c4268a9313ee2f923abd3af06a2230c5b2839d0c5e1afc24685cd1326107c96985050eae29ec5f681130a5e2fbc5f289f70756213442a92ad10521cd42bc847c8eaf4ebc152848d0b9a264c19d8bb50226265a1cec2a5091a17344c993af06a2230c5b2833b073a1d5c5498bb5109a044c4058ab100324bac4c0475797ee2fb436194ef0ab2158c4ef8bef17ca2fac75b8be6873b0a9435f86a30b3e1c2c22d879f073a21345498bd325d62fda246c993275e0d444618b650b3e0cec3548705131612343ab8ced1032321c5fb8ab10e16116c35f86a7022633e43cf81d10f9e0b1a3abc48d0d521c144c993af06a2230c5b2859f083e0cec35b862f1336268c4e286a3054a27345558bed0eae33224e6c70908b617bc3cf88a10f9e1cd416082c70a9a0bf40898c8b0d8e2aa24e2c6b70b3e4ebc19d82a519ce1a9c384845b0f3e1f3c16381131559268e3548705132612344cd93af06a2230c5b286b7083e4b4c28289a319ce116c24c801519de112c66a49a38d521c144c9848d13364ebc1a888c316ca1adc2cf841f1346322c36382a503a22fb45f585ef0a9a228433449a386760bf415281d114f656c45f6448d8c5a10ac354870513264ebc1a888c316ca107cab1848d134627344f293dd06f227140e88bdb03c62f4a4f2d3af06a2230c5b286a90e0a18b421589932ac612344d189cd25a614bc20f8c8b0e021b1c95b92d113760dec4be89c5a1da486c08983ab154925f64e285ab12f9273664081e31889271689182bd24d126fe2d583e50bb526ee32e863f0f411236969852f091a076c040807900fa0c4c77284d90d8e322a4d1c62d0d52264cab1842b0e0a107c36b93af11864b4c282878f06a2267ca8a838507120dec976922f2406471c921902f2476087406a81470b560f944d185da933f558c35492d30a5e18b42158705083e1b5c9d788c30a0a1e3c32e863f133e115403c8077019a03840758205023a26d41bc8c8b293e) (ReplayFast.packedGroup 6 0xd1c605c34316412ffe83a8fcd030642125f3c18717cd2fee01280b297f303e49074a8987ca17f253dca8923fe29ec872473f84ee224239ec73d0e7e1a0c7de49e596220d0c5ab40cf93ca033a571c52d0a562dba557caaf02fa05ec7ec4a7995c629e25f9c20310fa08025f7c2ef07250ace159802e97db067c5ea818722f12ac65388a6514ba17b452f41c7838e07fa517cab1145d06ce34f81b295c72b8c87d82b921d1028e33b868d0d16028a5f5d6771c391efe3df88df0302065c7e749e581b227925f3c19d033e3ffa5d5c183030e0614826406f975614b40378baa84e309c44ec4aa58f1e2a948f044df80da01a426f4be589be057c1c94be184323cca5edca6914ca29845198a729317022c29d48df9316237a33eca5b14be297433e8a72960717940414a97952e35a4581925297ab064c0cc8181218d2ed6234932e955304f455e478f95521e3c826817d234906860c681a11fed2aa60bf819915512eae5bd851916e52a265449133031e41aa53eca7d1756065c0c98fd6975b05cc4184aab95562eb48684ab1956232f40be8fd6975b063c8044a85950a41d25d5d03d031e440a581c2652451142e72b850b0a5a146468e4b01830a4602571ca79057e0aec9034abd85a2002a4f4c04513d1262e3df90cd02fa3f9243bc15f062d20c643b88311316557c85f4ab1997a430a557cffd031e4312556c081264d2aae0bd817d1fd128c65188def1ca237a40bd8dec8f1f065c0c08ffe845f08bc3c74aa9832a4012552d01d0312460254ecff3031e42f254ccecf1d82063474e4a979b2e35a254ac18f0326417a53ed1d114fa4352548c0791c4927ee54a89fb15223f440d090e0952b2a540ca819103323f9254ad5290326065c7ed4a91833e3dec80e49fba0263dec86c49f193f627c2545d0e52042060c8c24a898326065c7f44a85831e064c7e64a7d833a403a53dc19d204129e69049247057a43f253bd15f24c20b4c9164a51961e0d045904a4d96ce0cf458f4a3b82823cca51cc049008e010c84a4179804a05e251bc035007200cc7ef49e9809227a24f8c9f1215e04f486b4037806a00dc0198fd294530b34169923282f300a40bc40bb811a02ea50fc219041a47124fdc14113f5280e0228a029437013c1108082941b45cc8054a0985760af48a74a03808641da3fec9370ff927c60a18141027245123c7c04b0f1d033e4f89087019e403a4fdc147027642d24f6c3f113d927c606a80d11f891f063e0873493db039cb3f49df8282277a49ec241127a0a020d6c141035927a6021907893cb034c06b8fc093bf051409c9148817702ec6ad8b0293a304ec0a490ba939b0974130906e938b406c0c4917e938326ec9248213242926ee10a8219241926d60e193089347473410791d8933f0aec15f9210878b122ca29916d0789266e11081fe932f29c40568b1e90ef20c40ca887693271b4425745c1854e0cf42e095a310b1262e0c281891fa120c64e888308017097c005498194b6044c596497d827a36624bdd03521f6060c8c8449188c212442f8496d8abe5192460cea3113d21ae460845108a621ac575829f0725253e353908c9297056c0758ac09283012c78941c5838a075a49bc1450292052c86b492f8046030a469d017049646fa466c0dd288e1104a8748b782ba1362454c0290046091a453c52f08c9211e864917b031e4002192c11303a243c216bc2d70649206e1d5836f163920566ed8b6a902306040bd9130901700a408c47c18d761adc35c8ca0864b0c945fb47b7830605f486d478f81be020a276c56d0ad61924a7b4407880e13b45dd47578eae41a47f38187200d1d5e3ab91b3033a433a3abc183031644c2382c9b716c51bc629788cc8ddb013c11280828ce319c4b0745fd828e381218fc165067e541c18f45bb83b64e2c18987008a37146c1d58f348b5b26dc5d645ab833606548714553889a111c04144edab1a2eaa275c4eb202a47740cd90da89d7234c0c887c089cf37445c1448da09e44640c791e288fb0eac420883f102e2094869819b1cf9093e12785ab1639107e2448482834f0d0c0d34407880e2ecc29f8ba8880f151c2a18b9e873b18243008cc0864b2f4c1ae8bda85af25044a542c3807200dc019902885530d6459e42a386b60d5c5aa40a78d760b5a045c2c3275e0cec20f808b014e0a8c1548b1085870a8c053808b083e4b4c28293af06760e74161837906490b0e053839d275e0cec20f808b05464b4c28282c3064b0c9438042c3814e0e741d593af0676107c04582a30552101c18981db275e0e141c392d3058614cc151841f0dae230c282878f133e558c023928b23ca4a1c927921b042e0f9c0a493f8864b1734192439da75e0cec20f808b014e0a8c1548b1485870a8c7cb80a70b3a022c386841f25a614149d7833b11861aa4297839d0c460aa415386a508fa2a0449b8c1117be303435f8401058605943f787f3282e359c3ad8bd508c213b44348c0b0a7a17a42f3844b0ee61b1c3db870288fb1a9415386230b3a1c3423e8a89150a29e435f845b080217bc7208811102a20a440d8e7c88fb1234966847c891b21343e789f71c56173446c439da5a614bc1518f97014e022c20f93af0676230c1ce82a9854e594c9b385cd0fe21fbc38089690fa20bf4154439d8b3a1c345ee8a7d17fe2fe45fe82a70d4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11242278aeb15db36b43804acb86160c240414ac393a62f2a55ec5851f5126fea0494d913f507de38681f68aef15dc4df4abba4fe122c8b34ab5846e3c6254ecf110df1176e10d85da937f2a742bc857d23f1085e10b89be8a4352d456c852115692a3607c95988aef15dc5464a9da53616148fe40bb81a202ea546c57f0b0647ea542c74714e128b65e68b6b16aa17b45ce4a2b965a2c942f68b2693a72da40078b52939b197422786ec93871d644af881093772a748a5497588de24941328600924b2a148454601a06643e40c791cc852b0a5406c86009237447c8d5818320ad240648090e3203e060c8c145579236155c12e82611f85155e2ab8fc89237246c0c1892504ba098483f4925a102097c8c5491b939a43d412f907092032404867817d1fcd24060c7817b200d22be45787490e8e2c22457cb050e8a2c1a37fc6ff0e8e1d246c946ff924a36422e1c6412b6e197225ac63b0bc2170a24cc49923a2035c80e449981b2035481e429d860622720e5c01d003605c451888b4821f022c25a8901099e043c309868b09a214ec0e58543258e13ec6f9849d1d96182c30195f30dee4d7c17f965917de0a741bb41cb84b614ec267810f09a21b1c00980390b4a169c33b89c31d960bfc37d8f4917923cdc78b897509324fb44dd80cd1f42011c76783d31de6382c0a38f9d0496072a25ac10f096a213c37f853b123637ca37fd2b7021e1b1c33b89c30df64fb429a825b1e923bcc15e8e6a896b1b1c087867713861bec2f482ff0c16184c30a868d09a2133c457854304ce1bfc4a0828129b60e4c1bb82f7093a12d2457c10f13860bfc36b8485115e53bc24e853504b63c5c7a4897d1d2522be363810f0cee270c37d85e905fe182c30a868d09a2133c133853504b61d1437f887b1f6a536c4a0849d07260a0445749c38dee501a2a1c56329dd043e2a1810f09a2133c4808eca9037116c51547778e8a245a18ec72f063a08dc58545438a861b1c4b3837b021d150e045810f09a2133c2a186ff9d961d1448a4543821e134426782a1053e245a298c3ff29f112d6231853b09f512662278f10821f1b1c267833b0116043c344863d1332259cab3853d06fa4adc78585311f421efc5ed432996b62dbc59683258c4e3422087c08b199232fc29d810f064a1264b0383290e8a2b446868c0f1ade58340568f2889330c940878cc90b9a1d145688d0d181e35e4b0c960c864b043c65f83f3011614ec66492b7067612d434f83252c0e539c194825b0e8a12642958893104a044c893847f1036116c68e449995762bbc4c78a86864b043c2678cbf011614ec66492b709a20cec2e686f70e8a270c66794e701d6319c1c9410f899e32fc1f9808b0a76332495b84d10dfe581ca73832904b60c9468a8d7d182a2b646c28d75015a07442a18fe5207a41a4815810f093a535498593b51fe6353c7e69033157a4112192c08b064a3332194c4630a020ca427d4325811652d4a738a37096a28b43bb81132206443489991271fca086c1f280d7103634c46008499064a4c2c438449993a63234691830109320d7472347778d4e2b0c5468afb15da074422d8776945b539c045838706260de49da8941145a044c53e8a7b08de3f9483a821b12ef09844bb4a2d95862a344c48afa8dff022c5cd938b0b9a0fcc045853b256e12d466686ff296a044c8789103224e539c7f2824b163a0eac600452b8a5644944f98b1c8dff52d45618afb15961bfc963845b15d9270e2f485cd1e2228b452489c2999f2aec5248aee999b2bcc695963d1b8d2b2e5618afb24962b2a286d2c10a192bf615595e2958b1d144804a8f951e2b144c78afc99932e740458bcf14ea022c57a833b096a2c8c34f9125112620943e88bc30226074423f866f2c1d33063108b1c997f022c1a94cbd804a56fa65cc2a51c4d1a5e2e2869699530aa41ae8b26872f0e5c1ee83c2856310441584ca5811614d2650c7972c95327607a93fa992f2d0c2a48b54992729c453a8a5f001e29720d7c0d1035d1ff60a087fc90330a9c40c42a986ae0aa20bbc0a102ed048e0a48122990f153c6e84c8584164be24e8c14113a122ce2d288b29907082ca72448189961202640c5292b3d31de1fb8d4283ab18c40ea4c75864e0e4a639ca6914ea150c5354495a372092c80843298e260ca4193849517dd319e19387be98cb06040be8e0a98c357ac4af4c5f8092010c8564c5584560722629d12b235e060c82f4c518ce655b2627cbb7192e5922622c7151eed30ee7e0819d20d92fb67f5824b228123ae16682cb22ad155e12f902e89ff155c47584fe95c72b8c5bd852917352f568f191fd033e438a0ccd119033244c254acc3b152a33ec1ab8cc4952b30ec63d48df952a237a3cdcda90f36153c2a68d508f3735642a88d948c031e6c0da427f8c02182413f4115828204520c6cbd5031a460c0cc91b2831b05fc0c691fc97ab478c8d3818125092c066228b0117aa43840bf90cc97ab2f540c690be960331145f681911601311662290d917aa445a622cbed23c205ec8d24811988a20448c1818721c520464088193219d31168d9913102f647f261fc0d101aa3f1a049c09313f530f6a6f89fa987305048864c339ce63b5a46fcfe1032e44aa3dfc8df0f7e30cc7fb819d217d30ce0c581871fa1309e96f946d1fed24b601a892c981b) (ReplayFast.packedGroup 6 0x348c8d24187a9fe1e3c0c581871fb11e3e7fe819d2189163e1ee83df2529002e4ad858f13762494005860083432a943c781a119c11c964ef8725027e42ba6b0c6e92ab535666ac8fe302fa432a6acc18f02f6400a49bc9371faa05f48604937831e05ec7fc47fd8ffa24dc6ac4d35a31a05f48184cd9a3be34d48d14c95992a33626afd11d030a46a216bc34905ad35668eb8143028e437a6a8c21b2ab534c669891de9607134426780828bc7178c5814d49a346412c0c191149a8b30540be91a9231a0b4c89d4d439bfe3b0269ac17d20951e060a48780933f267c87682b9220d106e20d824b278934c688a818f209534be90c91169a5748dc93c8265214501c608e811b256e01c2693cf671331348e0c191169a3b43f481b8183232534560e8862504ad344e0c1912e9a1f0d2460c4cab9ae617b46554d0d8afe160c80d819d21bd34166c487471b1933ee67d87471a25256e89791f9031e418a4a1c343046e02b4315895a8a7f14fc230894299f7147c2918d1697eb0d2419f834d17e9222e1a6888a95d33b2c1c649c993922ba40cb81811ff52ba68cc817d207927268ba91d10316403a335d51b0cd6065c0c08ffc8cd719ac8bb49a5934a44348ec818f208926964d28193032e3f62335c18b2021191632287b68ccf50244fd44eb8f7e0c9c237448f891a0ec639984ea85b7078c1ae862f0b3e0a9435c8cfb07624d8c3ec848f05b5199611a84030e161994333866b256a2ba2332c4030e1631ac00a88410cca272267dc63706ba0a9479c95c299f318a44e446718d4e0d243384c918cb61c02445c349185d0a0e32382829037044c40d483b9c42208a12ac23704aa1ecc41d92cd1115069e20081a70686197a602cd590bda324236ec6dd1c5517ee19f82a70d4e17ea338c59d03a219c2336c59d1809197e32f866c8c8b1ccc48045e58b26512423743c98c8a0f242f1954a83e707cc2f295128cdb19ac332866d0bf613ba67bc70d054e1a9c9704cf5a97a223264acd651a9617b464a432186b60c82678c0831d9627fa2f8c3470a5a333a1ddc5190be2078c1dd4cef867e1432676cec322111ace28c849188c21acc2a583bd18d6124442093690dc62212672c5330e4d0bee93882fa8d370a9c34d85fb8e1a17ea5c2c46117092abe29d84fc8b572abc2d54ce3813e55d266bc8df23e52bce3a18af2999f10944214be587ee2f92664c6c10556359a646ce631d9d21d6a118ec08a1b0d6c2868874985705649fb4c0183e64d32190c3211b812f5629994e70f7d211e7698e6f031e383a3dbc8470f6e40540bd8fdc977347d4896818f20c12aa60a082168b57435c808818322ed12362d5848c86434b0419045ab8b56407c0c88fe681a7034c5544ba184c209949154b1b8cf21a0437d4afba34244440c1904895e70d6c6374adfa07e44140c1919a9577155c81c4a878e26181c307951694d75904afc472593a2277c86f44c18e4a13046d347258e4a363a20dcfdb08364092515ca2b167129465288c2f0e9230b2528c7470e8a30aa4dfc08d1d09025e7638096915f1774b3a47e58d921bf433d82f68e530fd437645219cea009ca4c4475a49a429412f9238850b0a6ca6e41b58de61bbc348419fa1fe009497340e581ca545a0ccc2cd1d350636528833d06962da2049c0930cee180c394818d04b6101c2b68fb4831b024c33b86030e5237cc0c694bb0fca3daa0c6c0930c2a184c301860b1c2a15c44a886770c061ca44df8afb0a4230047d44093ab2a22bc049818d036a335c53594091772562c5c9418d812622bc0c68093115e0664a049285199229aa0ccc093115e502414294b717aa067c0cc445d95e6338c54341b5880e55540da418d831a29aa220cccf24f90a16942928323c6502488c847503262b420dac45d1775024eaca88af19ae024c14281b5240a2a941d641b58fca47849408149234a428c06881b50f2a356c96f84270ae10a16764856c8127335c45782850ae211040498abb026a2c6a55dce6706c653741c84093991a024c3f28adf15764a02142ccd7115e0a1458d9637026a0d8c1c74b1b8ae2335c4578bb914d62e8458d834f2502459c245843924fd338e1a68af2850b15c42138093050a19843f2928123c2428c93c814901a206d41bb879504b255c2049c0ff28d2024c5354285859215c421387e5250247840a491e122ce428c0688285036931c6638874318dd3386809818b22f1335e45794ba983f2bac1ca4a8786962a1a579cc1f06922bca66ac6c922411f9666a834b0fc9335660f833d19e1333e93d847308ea444a457c8af0aed300660084c1096e2b92600cc0115ad22be457856c980312f45664b099802473c84491d722922aa48e54a8f951e2c22666d16f05a649125edd00d17b64082664cbd5032244c2660ca5b14ea0d7452e4c8da40a0264aec89fa98cf14746844285850a1e5262bcb3d05462daa60ad0431fe20b448184c0198020364068909a9803473c069908897df2e3cb048ba497b716dc80c4bc99792130425b8c629793317425e8c5695b70c3438048af8aee2b6c76489bf115e15c2583c23f06ca52ba457d59515f622ba56dc5770ae22b6c205850108d62becaca811b160222ba56dc577160e15c2547ca8f15b52c1e57d844f12be18fc3898b0712c603e41ca86592b312c1eaca89fb115d2c163148cc095f7)) (q (ReplayFast.packedGroup 6 0x566404f89e90052091c12c80bd0a46147c67d40bd806e270405e9259207a496c92486e72a0902f66a782931c8e1f146ad858f20be02f48564127817e034c13b84f5058629f44d2821913f6049c20585610e2618fc1a9862d2af20e4c32e8de50962538421c86730cf64e2c71d809f0c3a1ff4067819d006e00a407f896b048e012417b8259189e391c68683df12b5067666b88df21ba067480c42c3a9b209de05f94e701a6049c2b0827389621982093c0bf01a609cc27a827714fa269410c84f907260e542b884850e26538406783530c5a3794abc86730cf65144ab1812704b221a43208369052653ac71d861d189e289c3e487fd01de25ac6868785137657c43004127946e18b4a7080cf14fa269410c84850a7a0ddc164812701fe515c25282ed058638ec3fe8a390fd2193c3b18a7b23da0f8446f412786ee0b243168a7d134a08644f882f712d61874459864f14f61b945db830718ba1f8c2fb860d024e26ea174c749179d0b0e4d280ff28ae38ec3fe864f198e0c1a13bd4d904e70e4c1ca80d3017e539c3df84950c5a1c74a288c7928a228bc2d582190f7e13cc518857108c61c4c3fe89050dce2edc2c2827305920da436a82eb0586354ca9984af14061f8c3f380cf051a0ba41f48d5b288a0ad4795917c84e728bc518837704b2190413b861d019e09cc3a582b505a224cc2538a7e892b14ec3df42c38b561ff448286e7060d06fe5928b3f0a1a2d5205fd409281e02fa090cbcb0e8a2f3205fca2912aa034c481811b023a4adc0158029004603bc03f807d0766075c09b807700fa01fc1c9862d19d217ac2d994d528a2033c2138561034610e4123825906d209cc4e281211b7e288c69a82930f921f143d58d5b03ce02fc0df9090824327a41618a1f0526391c3e487c50f0a356c0908d99092a234c5f683dd05a247224e2cdbf132f2a1c584490381a6046c08e853b01fa22b6280840b28a104860908c2720ed0c161828e46879f240c456890e83471694389840b2449034e0b980d303460e2c1c283cf27ba20c24becbf3050d25ee6ca8b6690ef03a4ad346879a8a475a285ccd902ff27140ca817f2005068e06981a3079e1a1c1c4850a8ad715aca66856e8d0f068c5ea453587060dec41843cfaa2a034a0d1c0d305360a7c4aa853506f6068cac094710ade1a1c67092b7079d068e069853506a60dec0d189670ce614ccabc475f8b0a1d7c37186e723b51d7e21e8bdb1789068e069853506a60cec14d8d751b421d1c54a81a28a6b034c15095a7145257840b98535034119866df89048a7f2ab443b40d38a7e034c5ea855781d6574229fd3dd01a714fc06994e702e6155c227856b0ade53341be8da28aaf4e34069453f9b2e034a21ec99716f1034e6d394d71e36034c3af94e702e6560431e850b06760d4c1be8a4526e25334ada843d2b6e0814330897b0aae2ccc5948b0b166214fc59746618cc22ce45e28b5116ce155c65b46618dce1fe42ab86608ff344048cb81832075142eaf081730a1519861818b2481a7539c3af856f1b4e535c3fc870f15ba3c6c2b6862d0c7e197421e843508720efc99e81c519ca0df406986791be9034e3fc862d090a0f3c25786d50b8608140b980d31a42198454a87471b41034e6ba8da10e8e2a54069897c8ff305cc1a98bf51326352437387f90a6e1e3a6d3c75f17ab05cc5ea4da38a661efa6d0cbb316d62df44a18b228ebf569c1c9875f06da0e541a9870f148a56d421a85331bca4cf4454811a9b3b3b34755817d1c111d7e2b689550d0e15bcad3839506a64adc3168439095e19cc6fa41a396f21d7c5b38b51132e068a6cccb0f16462c340078b1e9b2f01dc08e41818302400c0cb917e830306040c5901a9b2b05945d74d938046046a6b8c25b19192b7e0988133005204049cf49939ae22b7a285c5370a162fd43c743cf879e264a6c7cb7d16f2362e5ab800f168136265158a2d06ba0d6c59f4d8586f227ea6b7c53504b627ec2378925070a29f4583826118e1002e067846f001629f263cc3f709c131c663c8c71176d3566545842b0dc62a52005c9bb00160b4c3004bfb97f608026a8c3491c593486883904103064672682c95528124adc08e807f11012fae3718d5094ef35bc53b916505a248d22bec57d120124166ac890495572fac75c480b840a081c03e880a95172aac54546878cf21a1c340868b260133a632e863f08a9331e3728a7a998b1b1ca6384ae98fb01e422a4c1b88ba0d24528475f9a4236d4674875f183531766828b9d0d6e317263dccc7198a1d246594c7998fa31ec63c4c7d8e8e1d2463e4d7da0aa4944125921c98f71d1463d497da44e25f48ad40d39afa0af4847915101a6480a6bed0b920e2034c87a4d758116313a2bec57d0af2241266fc17d20c5317666f8cef18b935c66b88189033643126b8cfd9030a3ff26b7ca77059a0b2c8aa4d6d8b7e59d2514c11d023601dc9ff48eb945223ac8b14d6ba20a40fc0ce926292ef08644bb4c399ad6051c61c4d6ba3b2050c8704d69832e064c7df4d678dea1fd458e488188c6103425686d11101348e6b38d232021359e0bf81951ff9359685a90f305a6441a691c18922ed338636a8dd4954b055cb0a4a87a32e05f481d4a23841a086491849df8e2a5592392c9d10e4924de3098a86856b24dc511410988ce0ad4084478fa09a) (ReplayFast.packedGroup 6 0x39b4b2692a685ef348c8e942f18ae218fc067812110624adc285800b268e4d2c8948a6b05fa1b9c5db8dad0872171c3af42eda28e3fbc0be913885d30ba435a86bb17990ba65a886af16a90abea0d8def1d82066c729428585f60bd20dfc7472c71028605084f902e1033e0df80cf0d1a1854005833106a2522c14291f71e360e24b0d94b11d2e3cda142d40904ef4f6c3b741bf801606fc0058327019e182c301866723ee3c6c1c1961b0cb9033e067800b037f13d43ef948a819f06fc78d8605019e002c18c959504ee4f2415782a105360a141c58add29ae06f416b813703fe0ba4a6694b12a760bb48b3911714ee34ac078835e85db11741a684c1199a1304b108c9a85d356543028272855f09dc0df80cf055d0b5e17893cb04010abe2ab838c84ef033caca800b037e18141b38273983609da0dfc667019f002c1a8948b019e0e2478d91f70c0a002c193835102424eccac093710d9a4c74a7094b11106081454b8c5917922604897412180160d44069d47b02421d1c17440cf80161c5419581bf064e15ac1a8825b29264cbca04948b08de538421a93bf089210e406980cf072629f41d9933d033a317c1308d6f25ca28dc53d83e10d5653346b3821b1a7212c44e88e46837f502400584f9064e0cac38a93bf037e0e4cb0595812bd60bac22a41bf864e13d423784f906560d4438a94e1277e2c1c53e8c7102530984069c9251ad230ea05fc3eb1f41002e06980bf037e28a4094871300160a8414d95a7034213cc15789a1023619dc13942af81a606fc09480bf1452002c15095a7034213cc14d871317ea350c08d82738052008c12393be825302fc069800b145206fc1a9811d02364adc5418023005201dc03e829b0faa18b4235807f07120e14389865b05ee194c490871d2be61874459812908721d7c6ce41bfa81202fe0059515001602fc1c481bf01d2535c1c180d304e653ec2b18bf51b7e3522139c00b053602fc1c58389037e264c07494d715ba0e0c8fb80d304e62684339867b05ea313c15782d71abe11549618d0e855f352457d86e7152909ce005829b017e0e2c1c481bf132603a4a6b838317ea352457d86e70242106a0dfc00b29be24e405f800b071232f41c58f1b2b2a2fd40eb8d6b296234ba05fc0bf01a6002ca8a883109ea27ea05fd4e70016034c05f837b0f6e0e142d5829b037e158c9b8958109624bb448282b50dce0b2c5db8c99096e328a0dfc00b05360dec05f87b7070a16ac19d853d04e62a5436c8303037d09ce069800b06a602fc3df871f0e3a0e14389829b05420a7c3df84f10b56196c54586e5176e09cc2b082af255e115422f820107d61d7c48240bf81a6002c1a9871309f213d465e82ed053618f405f42ed8016034c27a8385134a0dec2378cbd09f20d4c38982ed053602fc54a8651198d0bb600580d309ea0d4c65e84f90e260dec1c2829f053602fcabc863b0ce619ec9cf42eb80fe020418b40bdaaa61c82005d4e7001500de59d8b3d0e862ce2005c0bd27ba02f401b95812bd6574406985630a7e1984ae895810aca158c27a8cbd2c6e38941759371279a2a0c686800a806f02f42ab80bd27ba02f406982ed10621efc1a9871f06f21edc01b95eb094e56d43d08d591209129e2b082dd97ca198201bc0bd01a61c4c1768a3110621efc1a9871d1a721c7c1bc87b709e228bc18584a70ae21b54157869125ca0b7401b82b504ba12ec4348c5916162ca45968b2b0a362cd225dca2f0f6e0ad412e820d008e0fe4ada94eb29aa0334482872504fa391c54184bf1659129e31f84390892273432e94ed28b10bb605e855705d9106e5db95b315e62eea176c0d309ea02f44b182eb197a4b9423782ed09ea54ac29e94e1076a2a0ca288c79019e00dc53e8d0d12b624942c2804304c2470c87086f523de084c0a283e305210bb606980bd12c613d4175856117ca2a0c6868dbf12b50bae1c08d84838b053c56f40bd81a602f40e2856505d50a360c08225a362071e66f91f8838b02f41ca81c5148a0d4a0e2c0bd07261cdc1b6863d2b02071406985650ac60fe411284f31f42071a112c3f91f420bb20e3c7131aa6195425882250fb6509c1fc83d12c3618740e395bc844b033c5188a2f0b56187410c87fd120a1b9c5db85851b3e0a34021841b04be0ad411281c68837391c25d8c6285db1efca28811c838b034c05e856505d60e5465e80d309ea13e405e87130c7a0e4c1b680bf06a5049e1ee83e31f3502fe3168de519c502f6a7380bd024e47dc05f80d305da0714aca933b1e36076c4c994db28a215842538e7918320d2420d8a78894f352415d82b921dd0716093837d05da18b406980bd024e47dc78d80bf0e26536c075815d05ee13cca2894d519d21584b27933d038a12566df87f9092a129c28f82190426484a28fce85137e021c80144a7a35241540c1911c892b420c7e5818320e50bdeabc867911590bbe5f38fdb0316431a176c353017a049c05f8bf529b605746a48f1b17ea34744c986e7176e29440ed841a85d75144a6d42c380d2536a05ec12701c602f2149d45f29ad02f605e80d309ea02fcaca8bf504ef52c4a3d951d0dfd02f606984f52a56049c8fb8f1b017e0df41a98de50c5a55e40ed83b30ce619ec27c84f523ee3c6c3898a1d29c2536c07582ef08aa0bd409b8ce9084e18fc21c8c4f267a))) (q (q (ReplayFast.packedGroup 6 0xdec1c2829b007e4fbc4a385c71b0616dc71a41b780ea180c30581b70cba1144a13961a836f164c2cb8075002600e430586030892114432e844b08d6114cb0d86b11d16082411581271bba02dc0e787650f320e542c985890b2e11242ba85fd0a5e0d442fb81b68bfb184c345853906a612fc28145f782e628c22e3c8470e6626f22e1c74304cd16de00980390b0700ec30b41b7836e08e2278c4770ecd048603a801316f22e641d58bbe80eb048403a859909e115be1a287cc89e30b0c278412189e236ec028804d00ea048446581e10b2213c40348067037a01d2278c07526b6599403a80eb09e20fdc57544f180ea056c0758ac112110b8679b8f1704be3912143c56f002508b6116821d04223bfa116cf4f041e3c7203ac5830cfe19dc46e8583045a01d40af82fd051213c4090867f0c16185434685a50cee03b41fb82e118ee2504186837f06620a1c47688bf117626c446b45838c06182c32e84f1294601d2278c4f10cfe19dc32d93828aff004c01c8ef31cd62aa47dc44f180ea043c278857f2c86180c964858304b6169e6f983528b0715fc79b8075021e3b3c30586030cba004c2d285a728ee3e741ee804900761b5c01c86f71e92051c66582c914963c5c3eb82d11d2513c633f86770b0613c403a857f0c064b242c1944912a215d42d285a7021e51dc37b8065002600e47678f491f3a3cdc02483dd0bf9160e03a85750afe16942d3810f28ee048400980390c261a2c30192c90b1a13ecb3186f700ca3b3c7a48f9d1e6e30e401d804907ba2292087c4cb021d15fe04580750b2614ea260c6150d1a0d4c1bd833880eb01d4b3241e58a7e07946ee44878982004a03ad3dd00e9062e7dc85811f6501d603a818b07530ea4766857f1d9d0ea62c18abc83bf16147b241cf80763ae406b8dee8317022c243853a80eb11242438121002600e42d28ad115de2344578818b075200ec03a830d0c2e500c54d81df039e3b622b7c47308f239a22b5cde504b5158e2528132890f19fc33b84870df9155e00989b913ce0eac5074487862a048433f85a50cee1be44c285cd0462112c22987731d1621e446b8dbb1196231c46286bd090e0ef40eac3ff03a9049e0938012897712ecb3582131db905260a48dcf1d9914fe02480431c791126a1994348317004c1cf8e548243062c22481b108924adc090451f80260e7c2d28ecf1d824fa471a87191ba513e671c8a9889e7043c26c41919ed63b3c0c88e6a89e34f7437d44c19d623b046f7824f1dad112633f86770dfa4f7409080eb031619fc33b95d10df90486090844929b209da224c08b031614ea090c449031619fc345868d0cee547c65281208893112413b94d90243062c04581208893062ca738a3109ea14ca0c5c4c10b321124260944929ce164c0c544c1889219fc33b86f90dfa2614118815708a6518c08c41498296052475e44bbacd63c7a224d4e7097609dc2cc94e7097609dc30986030d16112427d867f0c1619dca098e1b0dfa01941338fb507021ccc7c044bb8b2612ea25fc6130b52169c0b68ef88977165ca7382af089219fc33b86f90dfa2614118844b08a65314745887903c219dc33f86fd06f22bac01f89e6896f396c76644498b2212ec2248587096e062a224c67f0cee1bf425f8157022e112225fc4bb0b22162413b44bb8b1a5364224c61508921a3419b86770cfe1bf41bc833888931624224418590ea508c74e81851ca5112625d84490b22163430192c912a219fc33b86f90dfa0fe411880e7284201948f88c8c89775364224c5910976062c2c38a310cee19fc9ee86fc831711246f78ecf03163a7225dc591127212de13b867f0cee51244b186fc84ab0d0c12a44a7976e2dd46bd4435803a10d2178cb8905e22d0a24ac5b7142111ae3058603184a197222ec06d00d6586a224cc651d5a065c6f6443580d2046220dc60b0c0619746128392879b30b40568d3a86bf4f442e1432b8ca2561a17dcac3179d0bc65ac800f17190bb614b897c85bb2c2460a89971a6a05f412f9082856b31ec3a2874719850a4e30886190c122a32139c17d206509168318d13236104864a88d708017539c0054109a53e02dca8a962a819f033c16682cb1fda44dc0be9142819f0bb4168902f238e05f48c5400b8212033c00593b306ce1a0c36690f7226a090c19c82451cbe04848fb8f1b07120e1c98e81d71d3e1252090c00b0212033c89a836727661a0c19c86092b021b2c87b86cd1e2a18f41398121070a2a9432e412192aa033c0058243040e048495b82931b7e1a1a149d2b7019e25546df8d4522920b348f3427380160424067913506ce4eccac086cb0486081c87b86cd1e2a0ad43db82dd070a16ac165812196a22d2c3a48b5282130bc474f82730016033c09082f10656002c067934b1e364d1c89481ff23ee0e0c50e810901a60a4c4d082fb0cf637c42b7833726860f342f5964c84e70bc4a078121019e002c139832b866619ec4d080d284e7033c090800b05e215c489491f726963c6c9a381ff070609cc17dc63f134218b421c86732b7a1972139c1210a76565413942f18242033c41893dd05e204840678831256e002c9a3934b225229ac6d6919501a625544d0811b023a37c4015807f27e10bc609080cf1062002c2b682f1071e574c73642f18242033c418800b22520bc417b837f154a) (ReplayFast.packedGroup 6 0x3ed4a62803f0f3500ee94f800780ea004c1cf85a50b5200ec035804f00a2117400393e91dae28d40eb93fc800f00ec21a803b00d201b4003800d00ea138401e8121050e12dc2c089ee80b301d47978126807700ec02c8007001a01d4258945f0f424b1c2b54149801a3c5c0238f37002600e45128e472cde4814170403b801a3b3c01d8059000e01d4258945f1e5e12140e08013001a049c7dc83e5007216942d4813702b2057c0a98e6b1e923a4c078821d0da60b2416882031e2d049e03a966880b3003400380750b4a01641d484a680b30164006800718663b5c0c583ac80b300340038075184a37941d48bb7297600fe0068fa90dce3d22003c0750cfe1a2c00380170b1a58fc26e401780ea1174028804d001a004c33b8dbb007a005c2ab8dcb007e149c1d59579147900fe00e801b00ea3bec4fe85cf13e900f66dd807508ba0144027804d001a16947dc8f171f3a20e424a401780a2013403a845d1b76155c6e5804f0b4a273c4e5801709724b62003c00d1bca001c01e858d0c261a2c0068058807b182c003867f0b1a1ce4133800d002600e430185a50b523b3c7da803b0e66112c7c08e8b1f3a01241ee803d1f721974051826d1e923c5c11681470dca176201ec013001a3a2c7ce83dd00923b3c01d8075007259f452a964f0d623cdc7a482090456051c9fc8e472cde4bbc170401780ea16946884007801a166c01e80130cfe182c2d2803f0896001c2ae938f00ca3e747d4801712aa20e40938ad515c20eac55b4127801a3dac76784f9032a2fe47054017801a004c2d281910395001e006803f000e25541df844b030a166a003c00d0896114c2cd8575002e00342ba80130c26121451080651d9e06447d48e6b08ee24fc0034017889200f4093800d002600e4301857312a253844af853f04ee0bfc0a4842b002e147c4a38582807f00342cd803d024e15d433f860b007e15749c78ceb0e763c2c0db93dd12aa01947d48ead1e923a4c41c80f50dce120a0dbc00d0b3600f400985a500ca3e747d48e6b191a06da0e5ce6b036f11dc56a403f801a166c01f8955077e112c0c2c5732812254201fc00d0b3600f42ba8613089600fc32d81e52856061451080651d9e3ea47dc803b0dc615fa0c2c00d0b4e15ca01fc449007a049c0068075002600e430586030cba593c35882091bba00fc2b98065090a3b3c7d48e6b007613c201fc5a7001b061401f82c3001906162cb803f801a01a40368075007e13840068075007e06140058120830b01d422e8051009e013433f868b0b4a58fc26f81e11426282c5078a110b9e3eec9f441219b7601d422e8051009a169446588db11aa235c2e78dca807f0034033801b007e14bc21a80b3039500fe03a800d00a2013433f860b0d161624b1f859303c21ce450985c31429003609081b7001a21dc10b824f03be04840db803f001a01d4a73823927de2edca1581848473180c33b872301da500caeb818507d608e210bc121071204841c2824f03be00fc00680750cfe182c39c93ef04ce2edc1bd829b1d0258e410b424f8cb6048211cc67f0d1612a4305873904ce01d45db946903c21d0c6cd4121acc606dc090800d039e569a0efc1b7007e003403a867f0d1612c4a1483ed12aa12ca0dbc1b703be0e2ca158389286d077eb3181b7001a01d478d964e836f180c33b81b70e46077a10bd4391d89077ea7381b7001a00fc157860b0cfe1ce41338075094506de090800d007e539c33f860b036e1ce41bd83511d02077c305867f0e72171c13341b78cfe182c2608353097e0c9c3a0826705363a042e381b683bf01d464941cf80ea59820dbccc118e63e12090c60b0c06048432e814980ea30946d6412180ea106c1aa800d007e182c33f873904ce05241a881210e8e2dd466d8d792b2e303a0c2c013090e077c2c28fb31c12093c777403f807e180c33b87230293003429d40a381da073a01fc03f071200fca15800d00ea002c0c2801300720e7c05183851d1200f40a481e527de2edc57c8e35007616147d982171ddd028e0db87790145073e1fb8eec8147061401e803f29ce003403a800b0cfe1a141c2829f05360bfc0e78ea102a6538c05141cf80ea004c2d293ef075a2bfc56b93e708ee4b620dbc03f001a522c26041858cb600feb31803f001a55a403a964f00fa536c03a800b08360d541a885cd14da2964b298a5e807f00fc0c2800d1d3d06160c2807508d60e520c2c00d007e01d4005966308d64fb4744964f0d6200f425d814900f201f46ee81270836539c0e7801300720d4c08c836514b6008c0618f33155500feb318075007e0fecb0d800d1e5d001e009847707c600ec2c28006807f182c301865d001a01d4005964f00f201f4a7381bd007a073c03a84492c9e08ac10486b108d6004c01c81271bba08e42db93e72d122894b368585057a3bba006c5750b2e164c2c481b70cb603b401f84512bae3b2ca15814927de053432d8075002600e42d2800d077e4ba44738cfd03ca07844b78da52a9a4b6201fc1b70cb616242c985970aea16a4224844b1d16531409381e5007e0a7c14d81d7128e0614a6c82af0b6e121a0c2c4490c1619fc39c80750d161a3433b951f030a16dc7668ed31dae17de371879a807f06dc32d844b1d1607942c981270b12165c2ba94e728561124305867f0e72099c03a8013073e)) (q (ReplayFast.packedGroup 6 0xf547304127832229cc1278127047206442c4844b0a722f2c5bd845308a20b6c2298b9b08c61c242c48b53158634141818113052a2e2c28294d90b8e2c1c5908b3b0c564c5405682351026379cac8424f849e049c11c81910b1215d4225845308a22b2c5bd8b9b174e2e2c5e584b90aa2539c133424f824e08e438481910b1214142258b9b16a62e9c5c58bcb08b2154425c8fad10761062093c127049e0c3a190c8ef13ed0c3e0c884a31761049e18781910472114c228844b00b22bac38094b91b5a0d4c1b2812685b70ac423581e0852b140c4178f0d126e0de42d5423983222f3a0f0d52b077d064611c874303c2064429c824f14e108e653a819183c2114422985890a0a14e4231824f032208e4440850312aa0ff449b88310e860cec5bc86a10c4e1c6c44a8817087a108211cc19103c214e40b1824f0a0a1d0c350834d047258c42958c128473225c3c881c08323078429c824f08c6114422985890a0a06441df88810a060ac44aa83fd126e24145168831105e0de42d586e7052a36420c8c1e10a72093c224844b0b1214145e681912a560ac4679823919290ac6231844b08a21b549d284ad07a604ac25342398c4e08e438d8895102e4c54591419188961144229846b092a0ac4445871b112a224c40b87d105b64c540c88d1685b7305caea8be28563352c6838c092c6222546408d62852b34ec31382db079a121c7ad424f889611442298aeb297224c4240870107a6196c2e1952a83c30784215824f0a720784225845108a61624565829526fa0c84158874316f22e245cc8b6716721a7c1ad85f0864311442298acb26fa112c2c48163091e1d0c5c48ba516ce2ce41a3832085633ba499942958a0a222c1584267a4e647ec8328d2d028e02b432d829524b9093e133853903c2112c2c4824e891f170c3298659091d093e28286030e862e945cc8b51049e2d9c0c595b8849f20bc1b2824e8c0714143a185c702c62de45cc8b510c4e1a7c68d8b67160e093a133c1e10a0a2f341a682668bfb17f40b946018c9e195432d8175265e05cc20980070b4a58a22fec715265e170c2098653097619642d2832f071d17de3c58bb283c3114422981e115d61c020f0c1e10a0a29d42ee85cd089611442298aeb00b236b41aa833b0bee17f20f0c30f03c1123e27b94090b4a3b54247430f88a2114c187870100b236b41b18352891f536424741e188961144229850515d60164a5c87010b9a36b419d860106a60d541b281e10bb222349568dc1171e2e8c5248b7083c31a8438381df03c1180638085cd024117f65638ab314922b222fbc5f715c22adc5248acc8bef3704451889f26d21d5444289f315ed176629580c68b8f0384712433186fe0e1419845c398ea0e522dbc59f04761e322d4c54f1715169e0b28b68800f001c99e432b800e0caa149c0070525169600389de8b0b001c72540e5800e03920dac0070369160e00395988b03001c622457f800e1cfa04ac007012915ae003893c8aaf001ca8b453f800e34e228fc0071d5113e6003953289e3001c9a044df800e3a6224dc00709351026003840889bb001c98044c5800e3e1a04fc007013d1306003956a897f001ca6544bb800e4efa25bc007112112a6003861c894f07d43b944a389c614e224ac6290c4e300a243d3290841120e3a18b6688fb1d0c5bc446b855a0d8c56586d507260bcc17a812b143510ae2158a7488bb57fc5d740a796b20d1c5c08b591686387c59540198032078c2e688d9014d112634a869f1b2110ae3a18a7088370dfc380440f97622f1c5d38b8b09222f2a176c2ed0f850bfe17f8b2a834f05940d343c5869a0d2459043bf804e00b420788868753046c08e802b075104c607f8983274a04c21d4c07f07650d3e5ab8b7316822ca415583571c7d0abe1a782ae873f08ec11a8b0e85ff2ce459b8b3109222cba170c45911810b6e616834f1bbd0b0e25c910902162412158c26717990abe1a38b0e850f1a7c2f84277920a1b9c2d54267973a2ea45e78b7d022633b47ad424f979a58e45e68bcb163e2e945c48cf51e75090e5d3854d176108e61a787dc845b2c7c5bc8945177d085e0938bce83e71f043348637166d0796438830d06c64a943808243115d078667f8c4d19123404681845905b5077e5bf8b87136e2c4a0e7c34711f1072e5bc8b7122122dba0e0cb99087a3eda0dbd13f1fea05f48a64195979a0c0c5aa4191abaa323a0c5cb6706b22d420c2c2b10a05052633d8ea6824f2e2c5d38b3b16a610fc5e3412196fa2e745e18a49179d031e5ca89f3173501d600386f31a710166464886a807b037401e40578a0e1e9201fc64703e500f602780c6807704fc2624017987a2c02009c3df07890036311847c800f01d4003806d00d2004c270800c802700fc006c017000f0034003803d00ad001e01d8013000e182c301865d07ee0a7c4ce403b807a0164009c0070242503c006803b1c163ea40098e6b08ee3ee403a86e32a090486006803d000e073c09095a71cd50486006803b1c1601d40098fa907c6051432d964f0d623cdc104822b01ae052201ec00d1bca003401e80070c261a2c032859109f500f6006803d1f7200fc0068fa9000e01d433f86130d161644225899909f63ed4a6285f6807b00f401fc599000d00f603a8007001a19fc309868b0b22112c4a5899909f6) (q (ReplayFast.packedGroup 6 0x32a0d9c36b06f6078c0d9836b16a5078e0458b52826b0dac1b38135167d06ce4d08673082a2662065c9a12b2a19cc065417988da2bb209ac34103c632bc1b3838306d60dec1bf817925e60a7c150808b065604d47a58248826b0a840f1834106fe1c0478886c30dfa0e0c3f581e306fe1c042e6836707060dac1b6837b068205e45b2808b06aa047c0d981350832297a0d9c543054a1f8462481b318850cae0458b030fae09265878b63031a30720bcd4ef053e0a8431e85dd2a2620b4a5c95f907da3c3c5818159005a00941e880b30aca05e44188a5e83c70d9c0f18b651dea104c383871706fe0dec1b6838316ce2c9c1cf874916c221449cb855916ba2d645af863908c209240ee83d9031a1ef41818f3d1c310926365863d0e2249ac2e5839b0bbe0f44124832a884302542cd441386f60d9c209867313422da220cd5150a691056005823888270e0c1b3837b03c62d941a08b690c863bd4aca80cb0016297a0f1c36d06ce2c9c1b38b670c66078c1bf837b06ce0e0c5b194f510c21d741cf83d886830d9c476837f06f60db41b58383082623a495983410832105420dc9710bda259220cca430bda27e220ac23b03c618cc1ec87bd264a2434a7a89068683022c1a0891488270db414484150826239220ac36b11d1104e9598cb7121506cea77853d18622f4c15286bf069606cc620440f8e0e33e21fec58b0b0e029a1ecc38f072a0d5450c4311809a0c421eac0d108610f36583843709890efe045800b2635032e4788094813b3bf404e80ca86b72a9c569965315010d3e4ae8e170ce61624abc42399e2a08e218fd581053621a41b68e17259e0d7a187c4cf021e134457442f78992133476542dd88ba2e4216dc58701290b0e111926e85270e3c6e6839484ef530413b84e6850f164c04a4277a982321c2a68b80849f18e433641b780b2114c22881b7183d005635b8669002a22848d68c888033189c596824f0c6e00646a386651821006631b84010b3e19a445188a1113e4da46db883d0dc2349400c8bde849f36346c38415182d00663378018838308ec4ee41a7980a334a093cc352c0631a204ec09d0951025604a8127034e07042978b912b02022c22e4095824e069c0e080950473022cac08ab0812b049c0d381c1012a2d5c5b795810116093a04ac127034e070404a828702ca1414ac0827704710a1e0b28851171e56040458461170a2d145cc833f0d821a6a04ad58116b61c2c316863d10a21c3c2828b5d167e022c587809516ce044c15280ad0972381cacd4277867e02b411b940c84cf2d5c127cb410bda2de211ccb0f162a2c342f6822d81162c7a0e0c1271e2a069e093852f045a069c5348127045a069c297870b011629d45328a6114be29c4127845b0fda0a9c357883f12c229b20d3c1a70a5e2dcc58c85ad1721069e29785050472022c0d3845b03822d5c14389e516f205947bf86af0d35070604581a708b6099c0b2952f108a1e4c19f85fb0d5e0702133c705161d069e5ad8b6f162a099c20081a70e620c7a11cc505173a20545be8959107e209422d808b25ae044c23f8239107e1f445fb8c2d0dba17ea116c1270a5e08b41278a6914ca298452c87ed108225a42a08a6c849f112c500422d824e14bc127822d0526044c5fe834906a209dc68f42938a5e5462116c127049e14bc116811316220d241a88b7704ef2684a7e81d10cf607648dd80b504ee05f481242878a9e112c5b64277869207448759409230d08b626d852f01160d444d094fd0cf6076477880b5045a09dc056811306923f6c825940927ba1b9c17b42778802116c3848b1d1616044c2ce86230c6e39f4413882310ce388411993a31619093e5b781270a5e2c540568349049d099e2a7844b16fd093e58a8351172a2684a7e81d10cf6076405a9024847302b46a841cb81162e62093c0a7024e16240e594ef13321b3c55841cb8b1212ac093417f89ee4cbc20940a782fe08e42c481271dea141470b8d53049e4c6c1499577077e0f6416d845309ae02dc1aa8a2b17de0a54143869504ce072c03e820504ee029c16184b9104e142c9b4837b06f24584372888505ba2d3a13bcb7f061e2dba0e5c17f049e1624093931b05260b6c11c8e170a0a55dc22884530c7a02dc4cc8681052a135c1aa8a2b050e1a545f785030c0e3b2c32e8ac11b5a09dc19d810b0bb2224c41282c303962dfc187c5f116b50b6e1b3873c85271624093931b049e08e470b817f1dea1c4428294d909ee12ac428863d09ae04d45f7829514560d540b1828705b60d3c2548293061e05821a7c6950c3e36ac5ad8b3f16ca2d5c194d5dd16c50b6e1aa8451022e3b2c16d830f86f20d3419484b91a610b6e1a98394850f2e245cc8b67050e2de214acb69179658145cd424f824e24ec0bf41b78cb6106a0bfc17f047216240938ef50a0a093c428840e82ff08e42c481271dea141470b824f08a6214426b84ab2b0202dc1aa8173052a1a5413381b705b605fc2018b7116ba2cbc1a381650cbe210a0dbcb8316e62d7c5988347199d05fe14a869505b6100c9cd854b10820d3c17f8d29036e207c31c92cb02fd0b6e5b68b591656189c95d429596a22d9c5c48baf174a0d1c0b282ab0a963c9a133d469274e09da127c58929de049a11cc589024e111c22685390323548ca3286891dea385c1b38e8703c2) (ReplayFast.packedGroup 6 0x7408c94211061013e06780bd009e002c45a40cfab0202f400f88b5135e0d54159884f11ca2a0c47488ed04760aac6258906817b013c959801f116a014400e801b0ab215742af8171017a242c47e88f511da23fc1de851902ca16248d740bd809e15642af855d2566007c1b88373116a23a448588fd11ea23941dd88fe809f12ac45a804f0896135c1aa94ef003e23d448688ed05661a5447285f111e5013ea77801f15061d24486401f916a01a40338051003a006c00f804b00d601b40278b07122a022c1a8876b1342046405986730cf602f41b18e950bd6033c2978171066e14d4b2640cf80d601a41b18317116a007408c871500ce06f4418839500e60cbc27b84ba817b0d44045806900ce01ac199842900e60c5c29781bd071d013e1198915017a007400d816f009e560447088ed11ca243445a834300d2019c035806d122e033c124c7471505033e357850d0a7a112c453827a809f02f445a804f123e09244948923129a4acc19f8303113a2522027c8e9116a019c00d80b311da0d0c0358069062e00740b78119009e012c026828114ee033c1c483571576106a1abc35711c9033e45a804f009a033c2d54281916a019c00d80b300d600740b78069023201b429a8377256617ac52240bd85660dac1b48249017a23b2124c95712a6248c045839a817b0dac1b482b3017a295c4c8808b14a617b450340bd817a08ce0458914817b02f45418747121902f6025829b009e1904140861b0c12007400d836b02de0da4225964d0b9a08cc1ce80bd04f6092205ec52f017908ce14d804b009e1904140844b04660dac1aa808b073e278a1d2c74312190e764c689ad001e293a1cdc929001e25321b9c37307390c86311832086e31b3c1b8839a873b110c1ce84c0873f01444168a470b3e001c4ea8a150dd6228c6e0439b855a10a21b5c04f0096563a1a0c051009e18eca7642b3ab0218f4959804b00d60a6c1b68e70836b06d4b0a4105820a0acc0b7424797862efc3a18bc080430084013802b005a091c128432b8d4e5562190c45b08023aca16dc58b05b50c464aa8df085bb193427442af92862c7a04ec09d0ad60312149c5a50b050946387862d081108f6975800b1c2d079607f8f0683ab03dc73641b7821e22da0a6c3f90dd902de1188eb480eb06ec0dc8082802b149c7ad400789961b1c003885d0cf236bc380845108a62baa003c4cb0526001c2aa8075055d001e003801505262ae4045853908962324229823d0c0202dc4aa87be802b022c0038b7b000e2dbc14984cb0bce114c35080b70a720abc2c885e90ee614f4225806503aa1c2c00385dd08b606dc300805915d60d4c1aa814d08d6255400a87bf157d07564288b7d000f022c00340198d421c6a003c1d50a720b741a982af0a7a132c2258065000e179c1db82930dae177421185e910a2023c2ba88c90c02539c2dd84530cb61954327877300b20794575813706aa15fc1b2814d13820944252895514721efc188801915b106de46481b685bb075429c82af09960a4c2c881b6855f132c22585e70bd217742cd8a1d0e0507562f382930bba132c240855508960f4c234807591920252003c29311920b742ad853d055e0a4c2f385dd0b9a2144265808f08a61624969886d00ea2bac66283b9123a001c11981d5064236f46e18db91aba18c4313866c86430cac6aa83211aad0cae1ff8635085e2074410932529e621cc6d941d59ae635dc6a086b703a908f614984cb0bce114c2f487730bba2bac0a6ccc502c21f6c1e9407585ba162414985e90ee604dc26585e708a6193c32a865b0ab60abc1db86d70bba108c242808f0aea01d4252814d0aae08f456785fd0f7d08f624c9259047a0864195819d12b601242c788368657233c188c8bd24b2036430b858f074a4a4a16ec29311920a4c2658420855f141496980648527173426583111bd614f4124c8f311f623fc6f1890683c71b0c065896683a70c34026804f0fc9064646481e3072904d65c485ed16fd032e065813506fe0dec1b6836b06ce0e0c14481d3032228ac32d824925da57e477a86cb295200b4a424249a4d606cc65b89b1060629320c8c34106fe0dec1c1819103c72bb426a84d31d950646065813506da0d9c1aa808b05560a240c6831d0fe24db45f888992962031c0f18bc103222c720f1c9f30ef62c820e9c0cb026a0d041bf837b06da0dac1b3838306aa1a24150829f273a55f4428853d04922a0c16e81e317322c540e98b9483c728ac38685ed0a0e116c5c48b1f18d6100c42095df177d06ce5e285ed172d064634f856e82f30abc60540cb86d6032c0bc81b302f20644065813506820dec1b5836707060d545a5844b052614f45a48b43161a100c314866314b905e60c880cb026a0d041bf837b06da0dac1c1835503c60a8414f8179160a2e4c6538c370a2234220f1c191019604d41b6836b06aa2c140f182370aea2c1438b825b1d2109265818aec83230924a77824906820dec1b5836707060644149cb4b08420a1c2288ecb02b2005c558419184920d041bf837b07060cac324952308160a4c22280ed07d60642195c24906d60cacabe865b06fe2d446968b470a8a2d0a195c5752afa12c2124c36d0ab2032c09a836b06aa2c145a58b2518ce2d120f1cbd118ce2f7a0d9c74916a1032e1a0837b06d60e0c0d98b530c7a))))) (q (q (q (ReplayFast.packedGroup 6 0xac7b18145027e39744aa8e8283cf1d4407bc08d011202de7178097a40a37f2015c02b1d0604e495b8e5c80570b2402a805300ba168c2d0859f005638bc04b80ef01fe03dc7528e5d011a050c3a88f3d0f520b940f48f02812f0b2402f805d0b4616842cf93ad261a12147ae83c3101a1ebc0f480968057017c02e85a10b3e037401593ad261a12147ae83c3101a1ebc12b80979e060b9479e895502863972015c05f00ba04dc2d185a10b3e00ac011812d125e03dc06282591cba109c0a18f3d05ca0b9c78181e70f62203c1e08f5d07da02dc04b42578b46167c0f381e904b20b2406180231365093e27685010c1e102ca7b857083ef022c7b084fd080e096c94741ab8d0616120b4c2190bf1059e23193a50a7e12ba088c0f5083d02c60e88b2280af116c289894e802306ac352859d0e160ff45ce845b00ae276c4eb8c0319a218940e882a7067a08dc5de82f903ee226c1298257043605a412780b102221dc41638e230f561f4c3e7816712d24b343cf85b126ce0e8c008876905aa097419141f7867a0a9c0e8862508b6173435287b517e220143e881f7112a16c416382c10d5a11e417e86db1e7634ec6458d3c82d32ef411b833d054e0744312845b0d4a1d943b881690642095c3da87b30fa207dc96682c126ce1b6c167892c864716d40f54321977a093c0584169846e0cf415381d10c4a1a947118c0702d202c217cc45b0ba60f9c1f285d11a760e7c69b8511118634f2127c33d011210141914057973a015c2a088550c46100428783ab0839015e1fe8b9d0a1e0eac31186a500ae1e7461784090e35015e1fe8bf703562e7402b850f0e16093c0458c2c849f188c2e685cf0bda30a45f182f908962f64604823b049d015e35283210c46074402b964886430db460b832118411026a67889487fb138c1fe80b5151d0ff626d8b7d0c462e7422d83ab136e384c61741ab973a06ac5be436bac323cea0d5c6a50802143c0d5432388b608dc1538e2306461fc43f989690eb64ae423c84ee83df07bc0e443498eb25364408431b9a4e0b6caca42bf81162de205ac7df06d61f7c3b582db07fa0d44a7e81d909b6268433d80b508960c6c5c88b6f162a02b415f854f03bd0afe7f3904f057e40b218dc3510896136c045811306922c7458f8b1316320c6c5884349869243ac7ed80ad16ed0ff695b940f01290f661b2823f18010db6284850f172504662278118863f0db49b8831e8777148c2948517150654445c843b78d9a002c4cc430f861e043c26793c300390e9633994aa873f1a8c6fc847a86433a342bc8320869f03842bf431f869e0c7a1cec23326f90a66228829900f2020a007cbdf001e304a110c3412c9906de2aa859312f1014666a8871061a0d8c02881b7072608841cc8c90836f03ac0a7814d15b60fdc2cc81b680a321c41868363071a196c110805083bf0dcc0ef8b6c87370a8408c439982a605e2028cadb061a0fdc028838e86e729641b98a7314c229944c78a6c86e7041453a836b1506022c542436b820a022c538836b14ca14bc5348a61089628046118a6c86e3165c04a436b811629640828a7514e218b4532872714da0cec3b58a5f054e565c1aa8733288221a42e6938714c221642e083ab0dce16642c89296820b29940828a6710a22a0c31e956714d2261c29e8a6d1d1a2982082c1051506299422c823914e61a7cac08a5d0d820dac5388ab127660d9c25586cb12da14f42ac8a6f14c620ac534436bab02297431e823914e61c1c4f093ab25d6298c52f8a5b14da16bc53083ff0c720aac11d9398820b18f4532823914e61474ac0810527564bac53686210cf9041611c8a730e9229c200dc01b02090b6e00d82da8323006c0c843578036108203ac01b00e9094600d82508687006c1fe430f80360c3a17bc01b05ed078600d81e08563006c158409580360252143c01b050d029e00d80a6830b006c0c240a38036028a1a0c01b12950cde00d85e28567006c5814299803633c2140c01b2bad09ee00d8a9c8127006c049423380362b2a0e9c01b0aa5016600d8058833b006c4644041803601020bcc01b1d4105c600d8e0c82cb006c6bf411980363c42067c01b1e1102f600d8f048107006c3b9407380363bb2036c01b1dcd01ae00d8eda80d3006c14c4067803611b2028c01b1339013e00d8eca809b006c8f8402f803600ba025c01b01050076575801b803605e42cc80cf03a605e42ba804f00d2019c035806d02e2245a00dc0bd00e6006c00e80510096007e31f840b0889007600d88b500ce01440269421003a007c206843508be1d6200fc01d2842059400f88f511fa0e9400d88b500a220b448583bd086a2ee200ec165073205e40288481019d006e05e84f502f2112c2aa80cf003622d403380b300a220b400e806911ea23f448583bd023206720bcc165158a007a0b2c04f00d2019c035806d122d02f6027806900ce01ac0368917017a05940b8c01f00a223a45418743121a20b4003890b11e6112c00f86270b3e23f438b88b5009623d41cc843f11ca2c1c1b588e111da05e41aa8ab482cb007c027806900ce01ac0368776817b033c05e804d19a902f61a0804f003e01a4033806b00da02f419d8917121623b406786b709ca074c472810f0a1a1d141cc844b1505033e027801f00d2019c035806d074a245a05ec8b500d2) (ReplayFast.packedGroup 6 0xebc2398f6900a63afc0208e83022e3a9407a8039008a00ac2d185f307d602fc71784551bfa30fc04680ed02fa1d443a78f230eea1d843b680af05163962009c009008e3d8c0a38e5d0b4216741f183af08e63da40298ebf00823a0c08b8ea501ea167c21380131eba17cc21c8e2f00b73dbc24492aa80a7165ca6d4047801216842ce92b71cba0fdc0238ebf02ba166402983af08f213847b493af0a75014e0238ebf02ba03ac95b8e5d07ca0f747b98f5d0682519c02e8f3c808f010474192b71cba03c400485a10b3a011c2ba85931ed211e4983805b075d011e1fb803900823a0c022802b0b3a011c79e815f0146138479186d70dee03647b983e50bb5011e0238dfd01aa010474192b71cba03c401c805307ba3d742f98e2f0efa3282023d2b71cba011c1fb8039005653647d08ea5084e018402983dd1eba17cc05d8e2e80a7011c0208e83008a00ac5f080531e46087402f40618c7e378406c8f230cb20392029c04700823a0c0228a3a8013200c3ff88010f5e356c3cb80531d7e00241ed806100b60f8c1f283dd1ec63dcc7ae80771e46033472e808501c2039c7178dfd1cb251b412c825f084e3c0ca44802d1ad902160208e830b46167c0ac81650dda3cf4b1d8f0280ef00241f2805f8cb63dca004c05f1cba002495b8f6280c705640bc405f80721fec0048f630ffe18340208e83008a00ac131848500ee018c02f8f23010a028c79e408580823a0ca1282c9042a083c68c8edf1e0626d47a8407780a63afc06c80d51e4637f40518f3d057a067c76f405f8432086c04b400980a63afc3fd877f00823a0c0048e5d01e211dc02381148013167c0208e830ffe201c0448f5d00721fec0298ebf00be3a943068d5b10062124022802b010a01dc0ab8f3d02763dcc0438063042a083c10c8edf1e063c8c0e185bf1ada09b412c826f1ea238bc0cc8009017102262458396810f03544af8dfc810b00e43ff80531d7e017c08b8ea480bf18340208e83008a168c2d08c9d01ea048c245874f1ede3d7404680891c5e525c6fe405390061ebc01c808700be02147b184771cba055408b80531d4902160ae88030f5e021c3ff880710920104741859f0b3a03ac1fb85990096138445b82090dae12142eb83971ee63d741a086ed0109021e0208e830b3e0f8c1f283dd1ec63dcc7ae815d01d605341a08085a8ce3c0c79e8c851dbd017e3fd877f0ffe201c01c80411d0601142d185a10b3e017c72e80f126221d3c04280911d4a02dc6fe80871c5e52cc21383c11cea3d7205bc05f0ff61dfc0208e831cba4c442d080390ffe01142d180f10e9e02440718ea4812339740c1808d016d017e3ff803900823a0c02285a30b424d2407780f90e9e03dc75240538ffe010474180450b46168407a805e8083014c0208e311cb901060208053029e558c7ab802b0b3e49dc2428091101220cc1cb8f5d093e3d8c1f18477098615d4a6d40918082014c0f28ea501e6558c7ab80390b46168440081471ec6127c7ae80490ea202340448e2f012237f2029cebf00823d2c02940cd808e06b202ac599116d014e72e8373008f063c0bd8dfd29b23a92020c1391e0605040a88041042208347b9806d1e4501060a0804104520b242d1859f02723c0c0f487a70f2a255472e80551eae0fc450e88791d7e039cb258dfc80830b242d1859f02723c0c0f487a90f4601547ab814102a2014c7b1859d1dbe320c02083e71ee601b41188f2313da092c6fe40418592168c2cf81391e0607a42ce814112aa1ec443287af1cba00d402a8f5702a2011c0298f6300561d8c06680411ee61b8c2eb405580aa014c7b183e302820b8c7a8815102723c0c164802b0b4616842cf847701a2200c3ff87fb0f5e201c3bf81e903da0844106825904ca3dcc7918e2f045e037c1f78e871eba3a941e09303084e036c6fe414182723c0c0298f630592168c2cf8f3d041e07a43d4880112aa39740a08f57028f0f8c068414185923cf409c8f03041e168c2cf81e900a63d8c3d8886502763dcc4aa8e5d057a3b7c1fa93eb005a0eca09dc59f0b3a1ba410e83e70bad03462d0859d08ee0eba02ac9551cb9014e02980d11e060b9479e821500a903460298de1041e082c10880d11e7a3b7c7b9849f05be137c1fd81fa81a3083c10880979e7a52047b9405392aa397401a8153059200ac2d1859f02723c0c02381e90f4e1e540298ebf0276025c71780d10ea60f6c26c857502a600ac0a08f69032606ba04bc13b0592168c2cf81391e0607a43d4804712aa397401a85a11a163a9407987510112025a0a0c3f7261d04ee16485a30b3e04e478181e90f62203c2d08485093a04b424b849f1ede3d741e38427085a38bc97784370b8e354c9e3850306ea2802029c2c90b46167c09c8f0303d21ec440785a10276121424e849f00a63dbc7ae8f73078e0fec213842d0b32534c717413b8592168c2cf81391e0607a43d4804712aa397401a85a10f063a9407981e682730b9479e89551cba4c2c02ec2bd1dbd01569858ede80a716842cf8485093e3d741f083c2805700ac75f813b1d06050472e814703aa3cf2015c02b00a6079474181390c0a3972029c02b00a63cf40a1813d1cba3d2c74140539d4a015402985a30b424f7472e814501e63d8c02e886300bf03dc3a7405d8056017c02e859f0b3a51742ea8f728057)) (q (ReplayFast.packedGroup 6 0x1fc54a8add0749023601f838301a6017c26b4089856a32c4a3c8cb2810f4f2473382d680db2c6c12781f680bb01b40bc8700808f011c0aa805c808f011c1c4838b070601fe657804080ef52e4416815d1e1d015619b8700808f0b2414d838b00aa0e0c1c4807f007e2a0c043804700ed021e04581bf09b501fe1c1838b0712015414d807700fe0e241c194fb031902160458b3a81032d9c0458b6880ff0b2403f4077810201dc53b40818592266c97693c926e201fe6548c5680ef0b2407481e524ee3c1c01480230202266c0618333245a42841328b27299a0aa2030c1490cf61a0c0b886fa80ab0a6c02a405f80160dca02ac2cd00aa0b241c4838b07060aec02f8a0926c229da02ac05500bf053c02ec03f13d501561b983830716015402e838307160e24985804080bb0e0c1c5838900ba015402f90b526160ae4858405f87060e2c1c4805d00aa0b2401f80e9059a535c885805f0116002c88785791505017e1c4838317ea4f2414d899a80bb441488882cd216d01566b2805521ea0b4485c4055859a0b2c859404991d60172023c3c506e5011622b80b48083267c495403f853e06e4041403b85de1e3a01ac03f066e019c3804005825e04cc23381010a3d000e5878b57131e2d8a000d20500064014019803512aa44f4022800501ba0554ad3803b231e011c8cc80d7041a00041c0837d233e469409e82d1049a0ae48c4804904b20102024c291051e0f6c3e4807526a208ac18386e52369000601a800502aa4fdc0018047233200d4002803b231e46ac4aa913d05a6083480280d701ba569cac184270b3210ec00091b0808f00d400280dd02aa569c9a480232b06030c2238068807703740aa803b04de01069fb80c2807703740aa95a712aa44f480280332332035c2ba80450b2216640a691b3236246d409f848917d5001601a8d930009000600091ae800b525401a8003256e46cc8c091b10af6166c5414003809201040d083790006001401a94d500fe0472002c041000a000c013c5771505001695b803480070104335844b0082012413889c90432126401a8955008e04f407a80e11aa6031412c8279004e01541688061038e000c02f8521298612142d981250f5a07aa001c03b000a000caa24061806a038461580c480bf47cc0be905e80bb48fc475916905a2499a024c0350092415c0be940f23d1016e4888b0e80ab09cc8e64049808200d402493dd0cd50126020803512aa011c07a82fd059a04f40cc87890fd2012402a8307041e4c2c13989a280ab010402a80348093010401a8955008e03d40cc87890fd204f41668049042a0c1c02ac6e7256e071a024d1c102fa40aa023cff302fa452a020d40f006900f62d38bb0806b1efc06e8035008e0e241c3837d2a42061c48d8049007a053c0de805505920b2c09792770082008c08093a11cca030cac182750ab60ce43ab8733102901563df803501ba011c1c49521070e061c1be891b009200f40a781bd0432016c12286e702960c1c3f187f70b221d5c27f80550e66376c399836080b71efc01a80dd008e0e24a908387030e0df448d8049007a053c4d4405592da385c732886e809308643df80f5027a0b340cc87890fd20c1c37382450b32535a023c78f175606247f24041a066060c87c403da17a060c7f9403580824334802819b0f1e00d43df80dd07120e1c1be9521030e246c02a803d07f246d201ec7bf01ba401486680350082066c3c783892a420e1c0c3837d123601541ed8081008e44f40a180d700661b943a58ccb04b20974024918f007a314a02ac14301ae012c02a82bd2311015610f822b231e46d412e86e50e95011e86687bf200a066c3c78387030e050c1c495210432010401a80dd008a03c415e91890bea50948da8787045617e41ed804a80834334802819b0f1e00d43df8137029e056c89e8187008a03c402081250f0e011c1c481692a41011e02387bf02ba091403f83df0ad2314a023c1b90f7d01063df815d048a053c89e807f090a122424591b3119a314a01ac10b014a066c3c787bf0306015448d8035227a0b341c38186806b042c052818303361e3c0208047048a015448d87bf01ba0b240a7812f037a49dc0118389090a3994ac195210ab6035c3ab80350e662462023c05512361efc1648047227a375c93b8757070e4ea40878733032a061a023c0551236011c166818680ab0df43df4047870e1efa020c0a502162ffc08580a503361e3c05287bf07120e1c1be9521030e25dc48d4035828a15d408580a503361e3c3df8183006a0e241c3837d037606e4a908187123608643738d61059655348da918f0e5200c201cccbd03b100ae29f867b0ce6040c17282231bf6158c0da8029290d004e1fb805480130024ab18f568013011c7b180411d06167c0048ea501ea00e40158f5c801300240238f63028e397400981551d7e16742d083e3075e11cc7b480950a7614ccaf493af09ea2edc2bd8f6e807300240238f63028e397400981551d7e010474180390be6514471784270872016a01cc009008e3d8c0a38e5d0026055c79e859d0b420f8c1d784731ed2010474185750b123dbc37381108027011c7b1859d0b4200241f183af08e63da40a38e5d00823a0c2cf81171d4a03d4029802b1eba0254009402ba8a645b40444013802600240238f63028e39742d0859d07c6) (ReplayFast.packedGroup 6 0xe4021956300b5025e372822d06de072a03bd38b270e00e4021805b86de17fc58e4043962a58445ca40398a52064c0cb8b15172a07447e94031801e06a43879409023a4f741d492b700fa19ac0ed803109ba1aa4019852903021b9c5cc4033844a1b9c5cc8b1f13122efa018c6732af1003e01885170a52148caca876b29ce2e4c5c883bb089652b45ce8033001e1bc422883d1171e00e40568b148073406c80c848b1fd625543df8fd1007258dc506400f806256543b5808b0c5a539cabc8679077614a42918b930a2e2e442258b9d295a00cc01f838706fa06e414c85912986119427d935d0262171c01c861b074a4ddc6c4800f015a35f48298fc91a7e4162007c00f17d100cea1792b70a52148c5c987bf08a6163401c89c3162a1ccc056846f1fa20de45064031812e016c05480ad163a02ac0528033011600fcaca838706fa503cab180772a42061c48d82690062010c10c826118260e9c18240b78b22002a054c05b012e02b458e8605162a0eac0899127076a1daca95405b812e016c05480a528120d444fd40a9812e016c05283510341016e02d8097015a2c74a958cbd03b247041da91ef0fea0e9c1d583a10cb6474410980ad015202ac0199409126a0734870810d056d016e04b80ad163a460402d94ad076a55fc58a4097812e539c80e4097a53e03ac04b8f1b2ba2569c0ed90451fca0af4815409783724a7c2cc90630aea1c5c05b906b0dc61d34aca956311560e1c08e8097106a41147f28477098d02de9c583412056047482282bd1fc9025e8f7929f20b9024e049808500820144186808b012e1c042e68353072a02dc0ce94b118da2f5c1b58c6e812f01440458353012d024e028830d01160da4049408580a2022c0428353016d0216042874500062cf205dc0c90c7e12da05bc30d00820e540ce808b012e14ec1868041072a067404594b129723c6c0288259016e4f0465e8201031a311a05bc30d0e021734a5c8041072a503c0ce80471e3647dc1aa8051011603ac50e87e504022fec016818d266e110401d835a812f0c340208395033a06c2035c089025229f200ad24124aa097c854400380d602ec2ee85cd2b021b0c4cc884f25d6022c08280030e1a00545e08b5316762f1c31186332b7616dc01e83ff0aca2e2a00ac003017604142e6958101160d1c0578003002a02ec0828347033a2a0c035852325d617344d78355109e022c05b406b909e022c035809716d102ee00a819d135e0e0438083f7285e1a2445b406b80d608ec00a819d135e0d54ac0808b150602ec5a98b4d0d3a188408282a72bf902ee00a819d150601ac11d89af06aa022c1558b7b16ee1a7431095fd06e501ae9758b28802b02fc36189990a7a26bc1aa9581109e4bac04580b900d62d4c5928b41167e2d1438384250476189c00a8a33111a2d24ac88565168501ae04586c3133202e405f80bb135e0d5442792eb008202dc2e680c3072a01ac38083f709e5030e04592eb135e0d5405f86c3133202e417e800305560c743f7936d0fa222640638cb9020902fe427808b031902ee0208315072a022c4278352817301942ac94b0816f02dc5968b9516b62e6c11d869d15f902de05b8bc116f62da459d89f72b2626aa05bc69f016e2ddc59a8b630c4e070205bc69f1492188459481c116ad02be5a98b41168a29245a640a3962e2c545908b0d2b722c3a001c84f0116000c5b44097909e000e0018b5a8083078c020409386a6011a048c71302cd02363868cc8811313ac4fd408782ea160a03bc00117fd01b633d81aa80c321441db405d852e0f62027c68f030901262c98370808f0e3401f838e80830a8414f804f00c2262c04392b7008200fc03b4041810e0a7c1cc808d0c7e0174027803f29ce0dec150829f0082018414d808b008e0224024899b25da09aca4986590345011ea73805d06f60a8414f803f0082013c0308047011e0a6c74384bf0f7e195c660806c809352c4024837312ea2c92046d4e700ba0dec150829f010e00fc020804f00c2011c14d808b0ae202245da946b105a4bb41b98a83042e11bc3ac852511d6325a044c7bf06e50176043829f009e056402e4087809e3242030c0671921013e18a8385008e0a7c045803f010605e429d8092808f010414f82a1011600fc00386c70566011c1c2837f003a0c5413d867b07e20fac6f889550a76005c5418a8f009e063473f8332809f14ec220874515b1011e150829f05663242020c29b061a0a84020837b009e0184045803f053e011c29d807680ff20c41b94077802e0dca030c11d02364adc7268029115e1f92027c29f073200fc186804106f62bb2023c06715d90106186803f071e014465f403f87060e2c074829b053e01040308077007e1b247a6814f07361c0418781c4807f0e0c02089af0116011c01f80e90716013ca6b87010b9a2a0c5a987450a4a32ec1b58be2809f2a8c54d874515410106023803f07060104027958109ae002c54d8aa10e922a7a020c041053600fc1c480e907160e0c4d084db1506503c3a38add00fe0e94b1c404f80820a7c023803f07120e2c1c18089010e44a4156814f0f06260c179804f2bea5622020c03f15060e24046940f195e0e0c14d803f01d20e2c048874700822684a7d81bd18ae053c1d2401180222f0a048c389011a503c4d0838329f60a6c01f80e90716))) (q (q (ReplayFast.packedGroup 6 0x7bc01740bf914e14bc23495950b320e1c05f82b1003502feaca95790cf619cc3c180bb0ed60df41b982f5001e362a05ec52f012a14bc2aa85910b1a539c5b78b7106e6044c05e87bf02c62c445bb8e230ed62d5a05ecb6f0a5e502414684b901750256007837281172ec42d48bce810311441eb407381762f2a022ce4f0001006e061801b0aaa022c02480948037030c00d84a10aaa0204231816b009202fc05e401b81021324265855508c6030c0b680450b0213e400d832d176a011c2ca95eb00e60e42061c555009225e2022c4cb0aaa020402286aa810313242aa846303c2030c3668ceb1dea55dc1e9944b18a20202061c55503c2132423180c3036e022c25980c708960f4a063c4cd0532181c06440c38186133417b80c70193012451040c7ac0e020c9ad82311b59030e26680c3018e0ddc1bd844b036e190404180791c4a0124510861b0f8e581a063c2f70b320e4a061c6d1099a132c1bc83850186362422581b706be2a4404140c3a7ba0e1c1bc83730186132c63081b6818717943db40bf88a2114c510860f0c36181c2aa8469258e118c04a84cd0106030c05f868313fe3762061c60f0c3602fcb03814d18a902fe32d8a1b044e1a5c34181c8812b155423492c708c657bca61840c81170794a2583568103157424d401581020052033c6c50b910186033859a809f4e2c657865c803f02ec124800586e6001400f95571739007e030801f09c60014027823880c300140308239001e0c6c2c9837d012901860028239001e0b6c26b401f84720184045800b000a003c29984db03c218b400f406181860014007850500c202fc311859d09b602ec045951105b631fc5c88ef51c2e1c3465583ab024e390c11d884d10aa564441481a70d321a2464f40c3817e030c002800f09b602ec2998b9105b617b477a8e17164e57745b240c389b6022c002800f0a5e002c0f080c30e3e007e77a808b0e1e18f4abe801709ae2914a4183f9069e17ac00f8c7c8187022c002800f0a5e002c69340bf800a031c11c8061169a030c064808b0016385c77a84db017633746c080bf18b5032603084db2a4a02ea061c005017654440618b910bda031c16d931b1699031e00782388187544426d8ce6800b00145bb40bf867e0a72030c3bf05b64c6a002c4db16ae136c0028b7c8043099c5b74005847202ec045862d0c7a560400b80610cba0fe418f8b71017e2a0c00584bd1dea26642f594590ce601e403e8aad08aa0014010948316820c0c8b040bf8c5a005c31e865d0b9a560405d831b16de0cec2f68a1717b902ee1168373057e022c5cc89b7177d02de265835681431c5421b80e1098a02ea04fc56d089615ca040cba12132097484f406380c602045b38bbf163e2ef45cc408189c602d45e5834d08960202043c9f3177d02065c48bcb163e18a451f8b9880c71cac06984e30e2e02d4040402982b600a2027c533001d012e03b8700807700ec37386e3208d00ee82186e520cd00a60148387070200fc110937729b6014c075845100b202dcaca8ec709ae00dc5718a96805300ec1c393c101ba52cc01481bd0612074a01dd29f070e0e0401f804b27ba088419a818d00a600ea025c38700a65652014c381007e013c11f8063062e012c014827c80c701e4161404fa9b60e040dd8cbd007e014c1a0804f04fa088c101897f1d8e0c5c1f5954a809f05cca598099258a041c0b7404b862e03740ce81bc806707fc4bf84e8805300fc1c093c903fe080c11f9347050652cc06e83c90095009e0d98b6480470dcc00bc0410046009c04f9515002e0e141bd8023009e0a7c1508041007e196c3e5846f134a270c53d87330dca2f32013c58d0015005e011804f053e00fc03180168047013c14f8041004e002c32c94e70ca6020c011803f002e1efc1c2817502c203fc05082928047021c01f8041004e002c027845105420a0414d844b0cb6539c14f940902360ea40d0866b0052008c49381d7017e025c444803316f102fe38787d50975021e01f8041004e002c027845105420a044aa94e70ab2502408d81a101f603f41bd85010c360ce41a9800f2af20e946c74027809e00fc2cd8026809f013c01f8041018e027c14380d2809f539c0648a8301861c741a8837b0c5a1c3c043803f0082031c04f829b0512034402784f70ca6033425d404f817e1edc2588d890daa013c27c40d182e60342064c0c306a20dec043803f0082031c04f82890a5e0324a8a80d18c8a0342061c087007e010406380c3008a14bca8a8bac818718b43878087007e0104063829b0186537c2468ce509ee194c25d80cd065e0ec426d40c3810e00fca738830810f00fc02080c7256e025404380c281a32ecc5b58b7d04aa2c8a040cb7901020abc5d740c38236047429980fd2b3a514204fc0cb09ad021e01f9449012a021c387937a810f00fca2480951506258c01f94490cb2194c07c8087071e027c4718292810f00fc02080c70cb2194c04a837b010e12ec06184f729fa05fc1288536810f0cbc04340cd9152021a064c3512d09031e16d800a818715dc0bb84ba817f002c2be40ab80820e4a054c243179d029628292d3012d01de1898076812f2b8c1b94077862a020a009c453002616344e1405b8a26206a021c7430b5100e65e695c1175d00c65b7800fa9ce003c0d4803100ee29ec04b89a5276a) (ReplayFast.packedGroup 6 0x17c00b837280bf2cbc59b807116622cac59c84910a32041202ec63d28de26bc02e80bb00ba135c2ac80850a7a18f4a3789af26e239944b6805f164e2cbc59b8b3116562c9459c846105561a542488f9309261c643f7831c80bf4dc431e946f25da135c2ac82db12da276400b810480bb00544b340439cfe271c73d401586ce135c02e810500861a0c4b6805f002a1b3c365855905b63dc41038017802e01bc54b404380be1b0c02e896d00861b2c0388b3716562ce435995470955017e02e896d0d961a0c325823f21ce26542ac805f013238944d380791ee22fca02fc05d132a15647b8823f0c961b2c176405d86ce135c361805e8087010c3668b16802b0054727833880871b2c341836700da192c11f90e70086385c4b68559292601745f9872c80bb01e414b953e808701b402186c300ba385a036c6cd16e2010c54180430d9a12ac29e85670ab201f45978b9f0a2a01b202ec00b0759010e36185750956002c02186cd0e922b92021c5750d861b34255800b00b900e60148372802b08fc77e401188a61144119805b0896006c2fb8515003617dc1b980150072010c0084005800a022a054c0050151031e00288b0806f001401b4043800a010a061c005078902be00280ae8147001405140bf800a091a05ec0051819029e00280a68177001414a40b9800a048205bc005079d02d60028aae81670014a58406f800a01ba04bc005031902560028af4811b00144474087800a21ea042c0051171020e002891281030014487407d800a2e9a038c0051675018e0028b5280bb00145734057800a2e6a02ac005179d014e0028b68809f00145e34045800a0d4a01fc0050a75009e0028b7a80430014590400f800a2f02006c00501a50006000800510a22f2c5cd8ba7001e00345c5836709564dc42ac80b9178e12445d8400f800a560414a400d800a21fc5a98b7b0abe4e5c4ca958480030014428958106e6025c006836709564dc44b6855906863dc40008045040e2a5c17f400d800a025c1b9958110a22fbc01086270896003c0068b99168a2d6c34a83471f461c6c5c8888d0ab24b3470b89ab1455003634f95810042189c4288bef06e60ffc01386cb1dea4dc4aa4853d06aa1174331939b1a5200345b14027800a109cac0802110a22fbc04b83730102009c1de803f0ab20d0c0b9845d235e12444bd403f8d3e0dccac08e1709ae28ac1aa85f116ce0ca459f4027804e2d3a01acb1f0e862c8a018c34b1645005601880150036012423480350b320ac200ac01510a2018a00ac851002900f600282fa802b001c00a8173006200f402491b2807b001440a803d0e8625ea01ac0310b364adc1a44015800a109c018885f002a1b4401a804f00e207d4afa8075007d013e018804f099602dc0dc81bb00520152027c0050da200c4afa8247009e06e403a85e1096a46541f4936100a6214a027c00500620d5c95b803f8a720d2201ac6d100620d940fe805d00e200d458395f5021201d42e38900806b00c405b81b9037600a401a4015884e00541b28f71007e00061b2823f002e4cc45838203279a01f41c98053000100fe95285c7160d0056002885f084e00c401f86d5055a0d8c02880711ee200dc142812b00ae005c0289265002a59d4100964d2666014c2cc94d9297e10f4834403f8062013c041800524ca00c400a8007006d0056002803f002a0df41e28474810700c41ab92b700af01241a4404f840e081401294fd29263dc403c837d101602cc48040318aba156c2aa8031009e001c002853d006e17dc02b8743171a1464591806d88063cec44a888d2c66103a031cb890e862e3202bc0631799013e2c8804e800352cc000404f800a00c42ae855b0686155429e8007009e015c1788d8f07fe189c2fb806d179a20545b58695039d01b63a1818b0cc62d9a02bc017160e0f341b292ef072609fcaf582eb009b088c712804d0f7d00c6002855b0686001c00b80830062015c2c8804f010e1c54583823f06ca02142e383930672055c0364087800a2b0a042cb0725de022202bc0050aba2f3a018c3550061013e027937c806300140418017000e15742ad83430aaa16440188057179e01bc1c989d32bd62c1c712800081070014003855d0106015c5a9803706ba2f3a041c0050aaa2ec4002855d0ab614f45c58031179e18d43578735113e20f45208b9a80cb00145d8405b88fa2df2018c00500622f2a02bc0050b2215745e780310a7a00145e586af009e001400b839326fa0d8c59d8cef16d1013e1858309010500c6002855b171615745e7855517622e6c520883f104a210440f80650d8e132c36b84030c6a0d0c29e84850aea1644353811300b6015c1f1842f077200c41ea878080633b44870831109b900be2b092e2803f1164351808c8027007c009874916a20dcc292802f003e1d244d5936d1132021a017c34706e5007e001874506321c5c3ce83190e8a004c40c82a30e5e4db444c801f13e60c94699401f8e8a25ca009d5810aea096438b808501a50016002801e801f2d6409a8b42800b003c27180b5000a004c5ab80490129004e05d86af0092003c1b994a50061003e024801306e6003c5b94013800a02f4453862d089614bcae5860f009e50242349579017e166c01783730b36003c0098b710aa2077a017c4110c3619ec00d84cd010607d42198c51025a)) (q (ReplayFast.packedGroup 6 0x5c02a800f011a002200bc69d003a00d2003c5750126001c02580a50082067414387d707e6581c03b844b0b1a2c6c1ca84fb067609dc05b809b23fa49d492f929915124a82008c003002d0006008802300320002008c019017e0dcc00f869d0022006400d8035068a0076314844b00b6077c29688f726ad004600a8019003e008c22884530caa016c1e68037003a00441199672803b1954050845308a206e42cb83730dda14b454b837d069a311a008c015003219541e680370c9e1c5422985570142008c143801107260dcc552806a80230a1c32787150caa114c2ab835500220d5c1b992b70111004600f8019002a1a84143844b03be19541e680370c72016c313864f0e2a114c2ab853d0022007401040118c9e1c5432a84530aae005400c801f00460e540088aa5013e033c03f402186aa0ba419d832706f21c6c1b9888d0cd64ab439a81948033007c2e680030126001c052819d050e17742f48077160a0644055833b06aa00841b2845300c214f405c80190f7607ca010c19d00ee02ac1aa80930322007c2f485dd050e000c2e684530896018429e81df067602940038373017202bc05181a51146227c40b92bf26ae585c5ab401f80be00142e68021003e01c401380bf004a014c32a83cc804b2a4c42b87b903a208dc19e92bd06e5007e02f805504b218dc004401d8a5a0dca00dc48316d5003e010800500be00340138373015a0a6c320845108a6112c02494e7001e0e7401e8365160e35340268392801f017c002800d0896114c228807326b601d4007803d079a00e432a803a801f0a6c320836903e2392413f93310c320272004c05f000a008405f837300e20154384800903be14c40134009800a017c225800c800b006c00e835500be015404980630d76007c038863700121cd400288a28013017c54180550a8e1524043807d03be00fc9634005800a030c1b94005801e00140048bf112d2008400e801f00e208d402f80550c6e1c2431292b91a2a219c20b8026803f024c03182a500420d5402f80550102020c12c836500a6025c007823729e2594c0e886250fe21fbc4b48bf10fa24ae444d8253196a0f9410d83011c8d001600d801d000a043c541801f06ca011200fc05f00aa01f42a386b906aa01c431b873506e622844128df700ad006e00284cb00fa015c22c805f00aa1ae400e8355003e014c1b980bd00360094038401b803a017c02a800500ae132c03e8373003e014c010836900c6572400d87ee803f014400284cb06e6018c010807d00ae116402f80550d721c24152801e803b010400e8059000a0fdc36f88b70725007e338800e803b0c3c002401b803e003a002c05f00aa006c002805306b200aa002c005001e006c1aa80470676015c38085cd00a2018c0108373054a2812002c01b06aa001402f8055061a018c1ac835d00a601c411f8077003a003c2dd8021279a009c01683b500ae00fc0598988803b0104998401b800a013c02f80550e1200bc3808adb00c60a941b98029003601f401983730a7a151c02e8a82803700bc56d80630e020a9417e94a700be0154002804f0c5e1adc2cf86c7003a1be402b811f1cfe1a4c16c87d91b6e542c45080650e6a006c29e80b4803b00bc36386f9003a0fac6f8402f8bce007600e802b8126018a00ec01d005601f402f80550e120a94002804f298e00bc019c0430cd100be03e805f00aa151c05480c715060124962402b8e02173402f8055000a013c31786b700ae003c01787350a7a16f41dc887310b6212c015402f914625a4015c9f7004d0076164805f00aa0014027862f0d6e167c17e8315003a0a9401585cd0dde1bcc7a28071006600bc45188a126d216e41dc8057012217bc032402f862a017c02a8005009e18bc35b87350a7a023c03b84f1010e00bc381403380d2173402f8055000a013c317807d00661f0408c80c68067228c44f9369257e22140ef80c10065010e450832b00ad00ce16e802126ce014a015c00f003a015c0258a83089e009c0ef851b0041001602f80550bba1c0456d82fd00c6015c35d800500a60d64037845908b601f40328fab0036077c54186350a921cd445087d11c560dca002c6c50bba1be4007805715b6018c3808315062619ec33a94a703b6001403d83c9006601b49d39601079600ac033403380c6017c02a835506ba01c4323823f03f2171419883391c4a00ca002c0210bba2b6c03182a500be015435d800f00ae1c24002807d08b219c41b940058042177456d8701294e017c02a8fab03be18d404295ef008601e42a4800500362a0a021c06300be01541aa835d008608fc03840858bba1c0400e802115b6018c18a805f00aa14f403c835506ba01c4323823f00d23aea03cc6c50bba1be400781d115b6018c152805f00aa1aec02b870105fa1a4c0378735114622844b487d1257211c4162406f8d8a177437c800f0b3a2b6c03182a500be015435d870105fa1a4c38494e903ba32b2036c05f00aa1aec36287090792077c036807d05c23702036c3cb095d017e00a9581000602ea00bc01700010176053859a802b00549d9401f8b3a007a012c045001233da00bc0cb002e0a6c00b887d1c224dc44b6835f01c203142c88025048251f4b0e4017802e1b3c4b3401780be135c2ac82db1cca4dc44b6805d135e0e4c7908d53002d017e2c884d6802f) (q (ReplayFast.packedGroup 2 0x5470b800e8007000c002c00516aa001c00282a5164600c45ce80951c6e224c3e88373002202c45e14011869a583a007c0070e922d9c0098b388013000c00a8a83000e1d245b38013167208f41b94007800e0004002c72b150600343a28004800f017c02a400186e6030c0088001000e02fc225801106e6) (ReplayFast.packedGroup 0 0x80030012024c0064003800a2a0c00183730016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31761 : (runProg 6 (evenMask 217) (s31761,get4 s31761 0) p31761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5980 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6096 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h26 h64 h78 h79 h86 h90 h96 h102 h104 h106 h114 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31761 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,Z6770,(R u1 Z5 1)⟩,⟨Z966,(R Z4584 u106 106),Z7491,Z966⟩,⟨(R u53 Z1879 53),(R (R Z5136 u86 86) u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),Z5994,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3841,Z6923,(R u68 Z173 68)⟩,⟨Z1178,(R (R (R Z4758 u78 78) u86 86) u106 106),Z7759,Z1178⟩,⟨Z2161,(R Z5425 u114 114),Z2161,Z2161⟩,⟨(R u121 Z2937 121),Z6190,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4096 u15 15) u79 79),Z7113,(R u65 Z427 65)⟩,⟨(R u26 Z1397 26),(R Z4896 u78 78),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2346,(R Z5654 u102 102),Z2346,Z2346⟩,⟨(R Z3103 u128 128),Z6408,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z656,Z4344,Z7303,Z656⟩,⟨(R u96 Z1638 96),(R (R Z5003 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2467,(R (R Z5774 u106 106) u114 114),Z2467,Z2467⟩,⟨Z3422,Z6586,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3686,Z6791,(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),Z4642,Z7537,(R u68 Z1002 68)⟩,⟨(R Z1948 u40 40),(R Z5177 u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2758 53),Z6046,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3883,Z6982,(R u65 Z219 65)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z4811 u78 78),Z7849,(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2225,Z5476,Z2225,Z2225⟩,⟨(R u57 (R u26 Z2953 26) 57),Z6242,(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4130 u86 86),Z7142,(R Z514 u15 15)⟩,⟨Z1471,(R (R (R Z4919 u15 15) u79 79) u86 86),Z1471,Z1471⟩,⟨Z2362,(R Z5684 u102 102),Z2362,Z2362⟩,⟨(R Z3205 u128 128),Z6452,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z672,(R Z4398 u114 114),Z7353,Z672⟩,⟨Z1718,(R (R Z5022 u15 15) u79 79),Z1718,Z1718⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5805 u114 114),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3486,Z6642,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3738,Z6830,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4692 u114 114),Z7602,(R u117 Z1065 117)⟩,⟨Z2021,(R Z5225 u106 106),Z2021,Z2021⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6082,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z317,(R Z3993 u78 78),Z7055,Z317⟩,⟨(R u26 Z1310 26),(R (R Z4846 u78 78) u102 102),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2254,Z5502,Z2254,Z2254⟩,⟨(R u57 Z3015 57),Z6310,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4165 u86 86) u114 114),Z7188,(R u4 Z557 4)⟩,⟨(R u26 Z1507 26),(R (R (R Z4954 u15 15) u79 79) u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2403,(R Z5709 u106 106),Z2403,Z2403⟩,⟨Z3263,Z6498,Z3263,Z3263⟩⟩,⟨⟨Z833,(R Z4486 u102 102),Z7407,Z833⟩,⟨Z1788,(R (R (R Z5045 u15 15) u79 79) u114 114),Z1788,Z1788⟩,⟨Z2658,Z5836,Z2658,Z2658⟩,⟨Z3542,Z6716,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3792,Z6866,(R u4 Z157 4)⟩,⟨Z1137,(R (R (R (R Z4739 u15 15) u78 78) u79 79) u102 102),Z7688,Z1137⟩,⟨(R u57 Z2095 57),(R Z5276 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),Z6132,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R (R Z4052 u15 15) u79 79) u86 86),Z7078,(R u104 (R u68 Z367 68) 104)⟩,⟨Z1372,(R (R Z4870 u78 78) u114 114),Z1372,Z1372⟩,⟨(R Z2294 u106 106),(R Z5549 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u64 Z3064 64),Z6362,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z595,Z4212,Z7243,Z595⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z4972 u15 15) u79 79),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2438,(R Z5741 u114 114),Z2438,Z2438⟩,⟨Z3351,Z6544,Z3351,Z3351⟩⟩,⟨⟨Z930,Z4546,Z7449,Z930⟩,⟨(R u4 Z1828 4),(R Z5100 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2699 120),Z5914,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3579,Z6741,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,Z6777,(R u1 Z12 1)⟩,⟨Z970,Z4592,Z7502,Z970⟩,⟨(R u117 Z1909 117),(R Z5147 u86 86),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2741 117),Z6010,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3866,Z6941,(R u1 Z180 1)⟩,⟨Z1182,(R (R Z4763 u78 78) u86 86),Z7772,Z1182⟩,⟨Z2196,(R Z5443 u102 102),Z2196,Z2196⟩,⟨(R u121 Z2941 121),Z6198,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z436,(R (R Z4102 u15 15) u79 79),Z7120,Z436⟩,⟨(R u96 Z1425 96),(R Z4903 u78 78),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2350,(R (R Z5663 u102 102) u106 106),Z2350,Z2350⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6414,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z660,Z4352,Z7316,Z660⟩,⟨(R u96 Z1646 96),(R (R Z5009 u15 15) u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u104 Z2482 104),(R Z5780 u106 106),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3428,Z6594,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,Z6798,(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R Z4649 u114 114),Z7574,(R u68 Z1010 68)⟩,⟨Z1988,(R Z5186 u86 86),Z1988,Z1988⟩,⟨(R u53 Z2762 53),Z6056,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z237,Z3887,Z7006,Z237⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z4817 u78 78),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2236,(R Z5482 u114 114),Z2236,Z2236⟩,⟨(R u121 Z2973 121),Z6262,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z523,(R Z4136 u86 86),Z7150,Z523⟩,⟨Z1479,(R (R (R Z4925 u15 15) u79 79) u102 102),Z1479,Z1479⟩,⟨Z2366,(R Z5688 u102 102),Z2366,Z2366⟩,⟨Z3209,Z6458,Z3209,Z3209⟩⟩,⟨⟨Z758,Z4404,Z7365,Z758⟩,⟨Z1726,(R (R Z5028 u15 15) u79 79),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5815,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3500,Z6674,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3756,Z6839,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1082,Z4706,Z7639,Z1082⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5233,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u117 Z2846 117),Z6090,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4009 u78 78) u106 106),Z7059,(R Z332 u79 79)⟩,⟨Z1341,(R (R Z4853 u78 78) u114 114),Z1341,Z1341⟩,⟨Z2273,(R Z5524 u102 102),Z2273,Z2273⟩,⟨(R u121 Z3029 121),Z6318,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4172 u86 86),Z7197,(R u4 Z564 4)⟩,⟨(R u26 Z1517 26),(R (R Z4958 u15 15) u79 79),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2409,(R Z5715 u106 106),Z2409,Z2409⟩,⟨(R u64 Z3276 64),Z6518,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z859,(R Z4494 u102 102),Z7416,Z859⟩,⟨Z1797,(R (R Z5050 u15 15) u79 79),Z1797,Z1797⟩,⟨Z2663,(R Z5842 u114 114),Z2663,Z2663⟩,⟨Z3547,Z6722,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3801,Z6878,(R u68 Z161 68)⟩,⟨Z1155,(R (R (R Z4743 u15 15) u78 78) u79 79),Z7703,Z1155⟩,⟨(R u121 Z2126 121),Z5289,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),Z6150,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4064 u15 15) u79 79),Z7083,(R u68 Z377 68)⟩,⟨Z1378,(R (R Z4877 u78 78) u114 114),Z1378,Z1378⟩,⟨Z2316,Z5563,Z2316,Z2316⟩,⟨Z3072,Z6370,Z3072,Z3072⟩⟩,⟨⟨Z619,Z4228,Z7261,Z619⟩,⟨(R u96 Z1584 96),(R (R Z4977 u15 15) u79 79),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2448,(R Z5753 u106 106),Z2448,Z2448⟩,⟨Z3357,Z6553,Z3357,Z3357⟩⟩,⟨⟨Z941,(R Z4557 u106 106),Z7457,Z941⟩,⟨(R u68 Z1848 68),(R (R Z5105 u86 86) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2710 120),Z5958,(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3586,Z6746,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,Z6782,(R u1 Z18 1)⟩,⟨(R u4 Z980 4),Z4604,Z7513,(R u4 Z980 4)⟩,⟨(R u117 Z1917 117),(R (R Z5152 u86 86) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),Z6020,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3875,Z6954,(R u65 Z202 65)⟩,⟨(R Z1205 u56 56),(R Z4769 u78 78),Z7792,(R Z1205 u56 56)⟩,⟨Z2210,Z5456,Z2210,Z2210⟩,⟨(R u121 Z2945 121),Z6214,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4114 u15 15) u79 79),Z7128,(R u26 Z456 26)⟩,⟨Z1430,(R (R (R (R Z4909 u15 15) u79 79) u86 86) u102 102),Z1430,Z1430⟩,⟨Z2354,(R (R Z5667 u102 102) u106 106),Z2354,Z2354⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6424,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z664,Z4368,Z7332,Z664⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R (R Z5013 u15 15) u79 79) u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u104 Z2489 104),(R Z5787 u106 106),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3456,Z6614,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3725,Z6813,Z35⟩,⟨(R u68 Z1016 68),Z4668,Z7583,(R u68 Z1016 68)⟩,⟨(R Z2001 u40 40),Z5208,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u53 Z2818 53),Z6062,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z250,Z3915,Z7039,Z250⟩,⟨(R u121 Z1277 121),(R Z4825 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2240,Z5492,Z2240,Z2240⟩,⟨(R u57 Z3001 57),Z6294,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4149 u86 86) u106 106),Z7167,(R Z541 u79 79)⟩,⟨Z1495,(R (R Z4929 u15 15) u79 79),Z1495,Z1495⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z5696 u102 102) u114 114),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u64 Z3220 64),Z6466,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4420,Z7388,(R (R Z781 u15 15) u32 32)⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z5034 u15 15) u79 79),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2585,Z5821,Z2585,Z2585⟩,⟨Z3506,Z6680,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,Z6848,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1095,Z4726,Z7655,Z1095⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5256 u102 102),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u120 Z2892 120),Z6106,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4023 u78 78),Z7066,(R u4 Z339 4)⟩,⟨Z1349,(R (R Z4861 u78 78) u106 106),Z1349,Z1349⟩,⟨Z2278,(R Z5531 u102 102),Z2278,Z2278⟩,⟨(R u121 Z3039 121),Z6336,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4182 u86 86),Z7206,(R u68 Z580 68)⟩,⟨(R u96 Z1530 96),(R (R Z4963 u15 15) u79 79),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2418,Z5722,Z2418,Z2418⟩,⟨Z3319,Z6533,Z3319,Z3319⟩⟩,⟨⟨(R u26 Z882 26),(R Z4506 u102 102),Z7430,(R u26 Z882 26)⟩,⟨Z1813,(R Z5058 u86 86),Z1813,Z1813⟩,⟨Z2669,(R Z5854 u114 114),Z2669,Z2669⟩,⟨Z3566,Z6733,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3809,Z6892,(R u68 Z165 68)⟩,⟨Z1163,(R (R (R Z4748 u15 15) u78 78) u79 79),Z7723,Z1163⟩,⟨Z2145,Z5297,Z2145,Z2145⟩,⟨(R u57 Z2929 57),Z6160,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4074 u15 15) u79 79) u102 102),Z7091,(R u1 Z389 1)⟩,⟨Z1388,(R Z4884 u78 78),Z1388,Z1388⟩,⟨Z2322,Z5570,Z2322,Z2322⟩,⟨Z3092,Z6384,Z3092,Z3092⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4244,Z7290,(R (R Z647 u78 78) u79 79)⟩,⟨Z1592,(R (R (R Z4993 u15 15) u79 79) u102 102),Z1592,Z1592⟩,⟨(R Z2452 u79 79),(R (R Z5762 u106 106) u114 114),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3375,Z6560,Z3375,Z3375⟩⟩,⟨⟨Z948,(R (R Z4565 u106 106) u114 114),Z7466,Z948⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R Z5109 u86 86) u114 114),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2725 53),Z5974,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3594,Z6759,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,Z6786,(R u65 Z23 65)⟩,⟨(R u4 Z987 4),Z4624,Z7527,(R u4 Z987 4)⟩,⟨Z1933,(R Z5162 u86 86),Z1933,Z1933⟩,⟨(R u117 Z2750 117),Z6034,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3879,Z6968,(R u65 Z212 65)⟩,⟨(R u96 Z1216 96),(R (R Z4801 u78 78) u102 102),Z7812,(R u96 Z1216 96)⟩,⟨Z2220,(R Z5470 u106 106),Z2220,Z2220⟩,⟨(R u57 Z2949 57),Z6224,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4119 u15 15) u79 79),Z7134,(R (R Z490 u90 90) u106 106)⟩,⟨Z1447,(R (R (R Z4913 u15 15) u79 79) u86 86),Z1447,Z1447⟩,⟨Z2358,(R Z5675 u102 102),Z2358,Z2358⟩,⟨(R u64 Z3174 64),Z6436,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z668,(R Z4382 u106 106),Z7339,Z668⟩,⟨(R u65 Z1689 65),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2498 104),(R Z5796 u114 114),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3471,Z6622,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3732,Z6820,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4685 u114 114),Z7594,(R u53 Z1036 53)⟩,⟨(R u104 Z2008 104),(R Z5216 u114 114),(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u53 Z2822 53),Z6070,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z3978 u78 78) u86 86),Z7044,(R Z302 u15 15)⟩,⟨(R u26 Z1299 26),(R (R Z4841 u78 78) u102 102),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2245,(R Z5497 u114 114),Z2245,Z2245⟩,⟨(R u57 Z3011 57),Z6302,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4154 u86 86),Z7179,(R u4 Z548 4)⟩,⟨Z1499,(R (R Z4934 u15 15) u79 79),Z1499,Z1499⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),(R Z5705 u102 102),(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨(R Z3258 u128 128),Z6480,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4480 u102 102),Z7400,(R u96 Z803 96)⟩,⟨Z1765,(R (R Z5040 u15 15) u79 79),Z1765,Z1765⟩,⟨Z2634,(R Z5827 u114 114),Z2634,Z2634⟩,⟨Z3534,Z6694,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3784,Z6853,(R u4 Z153 4)⟩,⟨Z1129,(R (R (R (R Z4733 u15 15) u78 78) u79 79) u86 86),Z7663,Z1129⟩,⟨(R u57 Z2086 57),(R Z5270 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6122,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4037 u78 78),Z7072,(R u4 Z351 4)⟩,⟨Z1364,(R (R Z4866 u78 78) u106 106),Z1364,Z1364⟩,⟨(R Z2290 u106 106),Z5541,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3059 64),Z6350,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4194,Z7224,(R u68 Z587 68)⟩,⟨Z1566,(R (R Z4968 u15 15) u79 79),Z1566,Z1566⟩,⟨Z2430,Z5729,Z2430,Z2430⟩,⟨Z3335,Z6538,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z4510 u102 102),Z7440,(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1817,(R Z5072 u86 86),Z1817,Z1817⟩,⟨(R Z2691 u56 56),(R Z5862 u114 114),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3574,Z6737,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3835,Z6910,(R u68 Z169 68)⟩,⟨Z1172,(R (R Z4753 u78 78) u86 86),Z7737,Z1172⟩,⟨Z2154,Z5310,Z2154,Z2154⟩,⟨(R u121 Z2933 121),Z6182,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4082 u15 15) u79 79) u106 106),Z7103,(R u65 Z418 65)⟩,⟨Z1392,(R (R Z4891 u78 78) u114 114),Z1392,Z1392⟩,⟨Z2336,(R Z5576 u114 114),Z2336,Z2336⟩,⟨(R Z3099 u128 128),Z6394,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z651 u79 79),Z4314,Z7297,(R Z651 u79 79)⟩,⟨(R u96 Z1633 96),(R (R (R Z4999 u15 15) u79 79) u102 102),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u64 Z2460 64),(R (R Z5768 u106 106) u114 114),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3386,Z6570,Z3386,Z3386⟩⟩,⟨⟨Z956,(R Z4572 u106 106),Z7479,Z956⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R (R Z5128 u86 86) u102 102) u106 106),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2731 53),Z5984,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3611,Z6766,Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3639,Z6774,(R u1 Z6 1)⟩,⟨Z967,(R Z4585 u106 106),Z7492,Z967⟩,⟨(R u53 Z1885 53),(R (R Z5137 u86 86) u102 102),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),Z5998,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3854,Z6927,(R u68 Z174 68)⟩,⟨Z1179,(R (R Z4759 u78 78) u86 86),Z7760,Z1179⟩,⟨Z2162,Z5428,Z2162,Z2162⟩,⟨(R u121 Z2938 121),Z6193,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4097 u15 15) u79 79) u114 114),Z7114,(R u65 Z428 65)⟩,⟨(R u26 Z1398 26),(R Z4897 u78 78),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2347,(R Z5658 u102 102),Z2347,Z2347⟩,⟨(R Z3104 u128 128),Z6409,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z657,(R Z4346 u114 114),Z7304,Z657⟩,⟨(R u96 Z1640 96),(R (R Z5004 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u64 Z2470 64),(R (R Z5776 u106 106) u114 114),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3424,Z6588,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3707,Z6793,(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),Z4644,Z7542,(R u68 Z1004 68)⟩,⟨Z1949,(R (R Z5181 u86 86) u114 114),Z1949,Z1949⟩,⟨(R u53 Z2759 53),Z6050,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z225,Z3884,Z6997,Z225⟩,⟨Z1235,(R Z4812 u78 78),Z1235,Z1235⟩,⟨Z2228,Z5478,Z2228,Z2228⟩,⟨(R u57 Z2954 57),Z6246,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4132 u86 86),Z7143,(R Z515 u15 15)⟩,⟨Z1472,(R (R (R Z4920 u15 15) u79 79) u86 86),Z1472,Z1472⟩,⟨Z2363,(R Z5685 u102 102),Z2363,Z2363⟩,⟨(R Z3206 u128 128),Z6453,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z676,(R Z4399 u114 114),Z7357,Z676⟩,⟨Z1720,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1720,Z1720⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5806 u114 114),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3489,Z6644,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3739,Z6834,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),Z4700,Z7603,(R u117 Z1067 117)⟩,⟨Z2022,Z5227,Z2022,Z2022⟩,⟨(R u117 Z2843 117),Z6084,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4001 u78 78) u102 102),Z7056,(R Z328 u79 79)⟩,⟨(R u26 Z1311 26),(R (R Z4847 u78 78) u102 102),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2264,Z5506,Z2264,Z2264⟩,⟨(R u121 Z3026 121),Z6312,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4166 u86 86) u114 114),Z7189,(R u4 Z560 4)⟩,⟨Z1508,(R (R Z4955 u15 15) u79 79),Z1508,Z1508⟩,⟨Z2404,(R Z5710 u106 106),Z2404,Z2404⟩,⟨(R u64 Z3265 64),Z6502,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4488 u102 102),Z7408,(R u65 Z840 65)⟩,⟨Z1789,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1789,Z1789⟩,⟨Z2660,Z5837,Z2660,Z2660⟩,⟨Z3543,Z6718,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3793,Z6874,(R u4 Z158 4)⟩,⟨Z1139,(R (R (R Z4740 u15 15) u78 78) u79 79),Z7693,Z1139⟩,⟨(R u121 Z2121 121),Z5282,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),Z6134,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4054 u15 15) u79 79),Z7079,(R u68 Z371 68)⟩,⟨Z1373,(R Z4871 u78 78),Z1373,Z1373⟩,⟨Z2295,(R Z5550 u106 106),Z2295,Z2295⟩,⟨(R u64 Z3069 64),Z6364,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z599,(R Z4214 u106 106),Z7244,Z599⟩,⟨(R u96 Z1580 96),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2439,(R Z5742 u114 114),Z2439,Z2439⟩,⟨Z3352,Z6549,Z3352,Z3352⟩⟩,⟨⟨Z935,Z4548,Z7450,Z935⟩,⟨(R u4 Z1833 4),(R Z5101 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2700,Z5954,Z2700,Z2700⟩,⟨Z3581,Z6743,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,Z6779,(R u1 Z13 1)⟩,⟨(R u4 Z973 4),Z4596,Z7503,(R u4 Z973 4)⟩,⟨(R u117 Z1911 117),(R (R Z5148 u86 86) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2742 117),Z6014,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3868,Z6942,(R u1 Z182 1)⟩,⟨Z1183,(R (R Z4765 u78 78) u86 86),Z7774,Z1183⟩,⟨Z2198,(R Z5447 u102 102),Z2198,Z2198⟩,⟨(R u121 Z2942 121),Z6202,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z440,(R (R Z4104 u15 15) u79 79),Z7123,Z440⟩,⟨(R u96 Z1426 96),(R (R (R Z4904 u15 15) u79 79) u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2351,(R (R Z5664 u102 102) u106 106),Z2351,Z2351⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6416,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z661,Z4361,Z7323,Z661⟩,⟨(R u96 Z1649 96),(R (R Z5010 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2484,(R Z5781 u106 106),Z2484,Z2484⟩,⟨Z3430,Z6596,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z6802,(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R Z4650 u114 114),Z7575,(R u68 Z1012 68)⟩,⟨Z1990,(R Z5190 u86 86),Z1990,Z1990⟩,⟨(R u53 Z2763 53),Z6058,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z243,Z3889,Z7007,Z243⟩,⟨(R u57 Z1248 57),(R Z4818 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,Z5483,Z2237,Z2237⟩,⟨(R (R (R Z2998 u90 90) u106 106) u114 114),Z6274,(R (R (R Z2998 u90 90) u106 106) u114 114),(R (R (R Z2998 u90 90) u106 106) u114 114)⟩⟩,⟨⟨Z529,(R (R Z4141 u86 86) u102 102),Z7154,Z529⟩,⟨Z1481,(R (R Z4926 u15 15) u79 79),Z1481,Z1481⟩,⟨Z2367,(R Z5691 u102 102),Z2367,Z2367⟩,⟨Z3211,Z6460,Z3211,Z3211⟩⟩,⟨⟨Z773,Z4414,Z7366,Z773⟩,⟨Z1729,(R (R Z5029 u15 15) u79 79),Z1729,Z1729⟩,⟨Z2576,Z5816,Z2576,Z2576⟩,⟨Z3501,Z6676,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,Z6843,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,Z4708,Z7648,Z1088⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5234,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u117 Z2847 117),Z6092,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4016 u78 78),Z7063,(R Z333 u79 79)⟩,⟨Z1346,(R Z4857 u78 78),Z1346,Z1346⟩,⟨Z2274,(R Z5525 u102 102),Z2274,Z2274⟩,⟨(R u121 Z3036 121),Z6322,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4177 u86 86),Z7198,(R u4 Z566 4)⟩,⟨(R u26 Z1518 26),(R (R Z4959 u15 15) u79 79),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2412,(R Z5716 u106 106),Z2412,Z2412⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z6520,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u26 Z869 26),(R Z4496 u102 102),Z7418,(R u26 Z869 26)⟩,⟨Z1799,(R (R Z5054 u15 15) u79 79),Z1799,Z1799⟩,⟨Z2665,Z5845,Z2665,Z2665⟩,⟨Z3548,Z6726,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3803,Z6879,(R u68 Z162 68)⟩,⟨Z1156,(R (R (R Z4744 u15 15) u78 78) u79 79),Z7707,Z1156⟩,⟨(R u121 Z2128 121),Z5290,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2926 57),Z6154,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R Z4066 u15 15) u79 79),Z7085,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1379,(R Z4880 u78 78),Z1379,Z1379⟩,⟨Z2318,Z5564,Z2318,Z2318⟩,⟨Z3076,Z6372,Z3076,Z3076⟩⟩,⟨⟨Z644,(R Z4230 u114 114),Z7269,Z644⟩,⟨(R u96 Z1586 96),(R (R Z4978 u15 15) u79 79),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2449 u79 79),(R (R Z5755 u106 106) u114 114),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3359,Z6554,Z3359,Z3359⟩⟩,⟨⟨Z942,(R Z4558 u106 106),Z7459,Z942⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5106 u86 86),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R Z2716 u114 114),Z5962,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3589,Z6749,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,Z6783,(R u65 Z20 65)⟩,⟨(R u4 Z982 4),Z4612,Z7517,(R u4 Z982 4)⟩,⟨(R Z1919 u102 102),(R (R Z5154 u86 86) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2747 117),Z6022,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3876,Z6962,(R u65 Z206 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4775 u78 78),Z7799,(R (R Z1207 u32 32) u56 56)⟩,⟨Z2215,Z5462,Z2215,Z2215⟩,⟨Z2946,Z6218,Z2946,Z2946⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4115 u15 15) u79 79),Z7129,(R u26 Z459 26)⟩,⟨(R u96 Z1438 96),(R (R (R Z4910 u15 15) u79 79) u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2355,(R (R Z5669 u102 102) u106 106),Z2355,Z2355⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6430,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z665,(R Z4373 u102 102),Z7333,Z665⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R Z5014 u15 15) u79 79) u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u104 Z2491 104),(R Z5788 u106 106),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3458,Z6616,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3726,Z6814,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z4674 u114 114),Z7584,Z1023⟩,⟨(R u104 Z2004 104),(R Z5210 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2819 53),Z6064,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R (R Z3974 u15 15) u78 78) u79 79),Z7040,(R (R Z275 u78 78) u86 86)⟩,⟨(R u121 Z1279 121),(R (R Z4838 u78 78) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,Z5493,Z2241,Z2241⟩,⟨(R u57 Z3002 57),Z6296,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4150 u86 86) u106 106),Z7168,(R Z544 u79 79)⟩,⟨Z1496,(R (R Z4930 u15 15) u79 79),Z1496,Z1496⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R Z5697 u102 102) u114 114),(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨(R u64 Z3221 64),Z6468,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4470 u102 102),Z7392,(R (R Z782 u15 15) u32 32)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5035 u15 15) u79 79),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2613,(R Z5823 u114 114),Z2613,Z2613⟩,⟨Z3527,Z6682,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3780,Z6849,(R u4 Z145 4)⟩,⟨Z1098,Z4728,Z7656,Z1098⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5257 u102 102),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6110,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4025 u78 78) u114 114),Z7069,(R u4 Z340 4)⟩,⟨Z1358,(R (R (R Z4862 u78 78) u106 106) u114 114),Z1358,Z1358⟩,⟨Z2285,Z5534,Z2285,Z2285⟩,⟨(R u121 Z3040 121),Z6338,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4184 u86 86),Z7212,(R u68 Z581 68)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R Z4964 u15 15) u79 79),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R Z2423 u15 15),Z5723,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3321,Z6534,Z3321,Z3321⟩⟩,⟨⟨Z887,(R Z4507 u102 102),Z7434,Z887⟩,⟨Z1814,(R Z5059 u86 86),Z1814,Z1814⟩,⟨Z2680,(R Z5855 u114 114),Z2680,Z2680⟩,⟨Z3568,Z6734,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3823,Z6896,(R u68 Z166 68)⟩,⟨Z1166,(R (R (R Z4749 u15 15) u78 78) u79 79),Z7724,Z1166⟩,⟨Z2147,(R Z5301 u114 114),Z2147,Z2147⟩,⟨(R u121 Z2930 121),Z6162,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4076 u15 15) u79 79) u102 102),Z7096,(R u1 Z392 1)⟩,⟨Z1389,(R Z4887 u78 78),Z1389,Z1389⟩,⟨Z2323,Z5571,Z2323,Z2323⟩,⟨Z3093,Z6386,Z3093,Z3093⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4248,Z7294,(R (R Z648 u78 78) u79 79)⟩,⟨Z1594,(R (R (R Z4994 u15 15) u79 79) u102 102),Z1594,Z1594⟩,⟨(R Z2453 u79 79),(R Z5763 u106 106),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3382,Z6561,Z3382,Z3382⟩⟩,⟨⟨Z950,(R (R Z4566 u106 106) u114 114),Z7470,Z950⟩,⟨(R u68 Z1859 68),(R Z5112 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2726 53),Z5978,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3595,Z6760,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3679,Z6788,(R u65 Z24 65)⟩,⟨(R u4 Z989 4),(R Z4625 u114 114),Z7531,(R u4 Z989 4)⟩,⟨Z1942,(R Z5169 u86 86),Z1942,Z1942⟩,⟨(R u117 Z2751 117),Z6036,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3880,Z6977,(R u65 Z213 65)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z4806 u78 78),Z7843,(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2221,(R Z5471 u106 106),Z2221,Z2221⟩,⟨(R u57 (R u26 Z2950 26) 57),Z6226,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4120 u15 15) u79 79),Z7137,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1455,(R (R (R Z4914 u15 15) u79 79) u86 86),Z1455,Z1455⟩,⟨Z2359,(R Z5678 u102 102),Z2359,Z2359⟩,⟨Z3183,Z6440,Z3183,Z3183⟩⟩,⟨⟨Z669,Z4388,Z7343,Z669⟩,⟨(R u65 Z1698 65),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2503 u128 128),Z5800,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3472,Z6634,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3733,Z6824,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4686 u114 114),Z7597,(R u53 Z1038 53)⟩,⟨(R u104 Z2010 104),Z5219,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6072,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z303 u15 15),(R Z3982 u78 78),Z7048,(R Z303 u15 15)⟩,⟨(R u26 Z1300 26),(R (R Z4842 u78 78) u102 102),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2247,(R Z5498 u114 114),Z2247,Z2247⟩,⟨(R u57 Z3012 57),Z6304,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4157 u86 86),Z7183,(R u4 Z551 4)⟩,⟨Z1500,(R (R Z4935 u15 15) u79 79),Z1500,Z1500⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),(R Z5706 u102 102),(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨(R Z3259 u128 128),Z6484,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4481 u102 102),Z7401,(R u96 Z804 96)⟩,⟨Z1773,(R (R Z5041 u15 15) u79 79),Z1773,Z1773⟩,⟨Z2635,Z5830,Z2635,Z2635⟩,⟨Z3538,Z6702,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3786,Z6854,(R u4 Z154 4)⟩,⟨Z1132,(R (R (R Z4734 u15 15) u78 78) u79 79),Z7678,Z1132⟩,⟨(R u57 Z2089 57),(R (R Z5271 u106 106) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6126,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4040 u78 78),Z7073,(R u68 Z361 68)⟩,⟨Z1367,(R (R Z4867 u78 78) u106 106),Z1367,Z1367⟩,⟨(R Z2291 u106 106),(R Z5544 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3061,Z6354,Z3061,Z3061⟩⟩,⟨⟨(R u68 Z589 68),Z4196,Z7229,(R u68 Z589 68)⟩,⟨Z1568,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1568,Z1568⟩,⟨Z2432,Z5730,Z2432,Z2432⟩,⟨Z3337,Z6540,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R Z4511 u102 102),Z7442,(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨Z1818,(R Z5088 u86 86),Z1818,Z1818⟩,⟨(R Z2692 u56 56),Z5867,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3575,Z6738,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3837,Z6914,(R u68 Z170 68)⟩,⟨Z1174,(R (R Z4754 u78 78) u86 86),Z7743,Z1174⟩,⟨Z2157,Z5311,Z2157,Z2157⟩,⟨(R u121 Z2934 121),Z6184,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4084 u15 15) u79 79) u106 106),Z7107,(R u65 Z421 65)⟩,⟨Z1393,(R (R Z4892 u78 78) u114 114),Z1393,Z1393⟩,⟨Z2342,Z5585,Z2342,Z2342⟩,⟨(R Z3100 u128 128),Z6402,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z653,Z4316,Z7298,Z653⟩,⟨(R u96 Z1634 96),(R (R (R Z5000 u15 15) u79 79) u102 102),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2461,(R Z5769 u106 106),Z2461,Z2461⟩,⟨Z3388,Z6576,Z3388,Z3388⟩⟩,⟨⟨Z958,(R Z4577 u106 106),Z7480,Z958⟩,⟨(R u68 Z1864 68),(R (R Z5129 u86 86) u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),Z5986,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3613,Z6767,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3641,Z6775,(R u1 Z7 1)⟩,⟨Z968,(R Z4586 u106 106),Z7494,Z968⟩,⟨(R u53 Z1891 53),(R (R Z5138 u86 86) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2739 117),Z6002,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z175,Z3860,Z6928,Z175⟩,⟨Z1180,(R (R Z4760 u78 78) u86 86),Z7763,Z1180⟩,⟨Z2189,Z5429,Z2189,Z2189⟩,⟨(R u121 Z2939 121),Z6194,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4098 u15 15) u79 79) u114 114),Z7118,(R u65 Z430 65)⟩,⟨(R u26 Z1410 26),(R Z4901 u78 78),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2348,(R Z5661 u102 102),Z2348,Z2348⟩,⟨Z3105,Z6410,Z3105,Z3105⟩⟩,⟨⟨Z658,(R Z4348 u114 114),Z7305,Z658⟩,⟨(R u96 Z1643 96),(R (R Z5005 u15 15) u79 79),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u64 Z2473 64),(R (R Z5777 u106 106) u114 114),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3425,Z6590,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,Z6796,(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),Z4646,Z7561,(R u68 Z1006 68)⟩,⟨(R Z1950 u40 40),(R (R Z5182 u86 86) u114 114),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u53 Z2760 53),Z6052,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z228,Z3885,Z6998,Z228⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z4814 u78 78) u102 102),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2233,Z5479,Z2233,Z2233⟩,⟨(R u57 (R u26 Z2955 26) 57),Z6253,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨Z517,(R Z4133 u86 86),Z7145,Z517⟩,⟨Z1473,(R (R Z4922 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2364,(R Z5686 u102 102),Z2364,Z2364⟩,⟨(R Z3207 u128 128),Z6454,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z677,(R Z4400 u114 114),Z7358,Z677⟩,⟨Z1723,(R (R Z5026 u15 15) u79 79),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5808,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3495,Z6646,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3741,Z6835,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),Z4702,Z7623,(R u117 Z1069 117)⟩,⟨Z2029,(R Z5229 u114 114),Z2029,Z2029⟩,⟨(R u117 Z2844 117),Z6086,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4004 u78 78) u102 102),Z7057,(R Z329 u79 79)⟩,⟨(R u26 Z1312 26),(R (R Z4848 u78 78) u102 102),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2267,Z5507,Z2267,Z2267⟩,⟨(R u121 Z3027 121),Z6314,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4167 u86 86) u114 114),Z7191,(R u4 Z561 4)⟩,⟨Z1509,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1509,Z1509⟩,⟨Z2406,(R (R Z5711 u106 106) u114 114),Z2406,Z2406⟩,⟨(R u64 Z3267 64),Z6508,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4489 u102 102) u114 114),Z7412,(R u65 Z843 65)⟩,⟨Z1790,(R (R Z5048 u15 15) u79 79),Z1790,Z1790⟩,⟨Z2661,(R Z5838 u114 114),Z2661,Z2661⟩,⟨Z3545,Z6719,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3799,Z6875,(R u68 Z159 68)⟩,⟨Z1146,(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),Z7697,Z1146⟩,⟨(R u121 Z2123 121),Z5283,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),Z6138,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4056 u15 15) u79 79),Z7080,(R u68 Z372 68)⟩,⟨Z1375,(R Z4873 u78 78),Z1375,Z1375⟩,⟨Z2299,Z5557,Z2299,Z2299⟩,⟨(R u64 Z3070 64),Z6366,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z609,(R Z4216 u106 106),Z7248,Z609⟩,⟨(R u96 Z1581 96),(R (R Z4974 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2441,Z5751,Z2441,Z2441⟩,⟨Z3353,Z6550,Z3353,Z3353⟩⟩,⟨⟨Z938,(R Z4553 u106 106),Z7453,Z938⟩,⟨(R u4 Z1834 4),(R (R Z5103 u86 86) u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2701,Z5956,Z2701,Z2701⟩,⟨Z3583,Z6744,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,Z6780,(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R Z4598 u114 114),Z7508,(R u4 Z976 4)⟩,⟨(R u117 Z1913 117),(R (R Z5149 u86 86) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2743 117),Z6016,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3873,Z6946,(R u1 Z186 1)⟩,⟨Z1185,(R (R Z4766 u78 78) u86 86),Z7788,Z1185⟩,⟨Z2200,(R Z5452 u102 102),Z2200,Z2200⟩,⟨(R u121 Z2943 121),Z6206,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4112 u15 15) u79 79),Z7124,(R u26 Z446 26)⟩,⟨(R u96 Z1427 96),(R (R (R Z4906 u15 15) u79 79) u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2352,(R (R Z5665 u102 102) u106 106),Z2352,Z2352⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6418,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z662,Z4364,Z7327,Z662⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5011 u15 15) u79 79),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u104 Z2485 104),(R Z5782 u106 106),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3451,Z6602,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3721,Z6803,(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R Z4652 u114 114),Z7578,(R u68 Z1013 68)⟩,⟨Z1995,(R Z5191 u86 86),Z1995,Z1995⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6060,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z248,Z3890,Z7018,Z248⟩,⟨(R u121 Z1274 121),(R (R Z4820 u78 78) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2238,Z5487,Z2238,Z2238⟩,⟨Z2999,Z6278,Z2999,Z2999⟩⟩,⟨⟨Z535,(R (R Z4142 u86 86) u102 102),Z7155,Z535⟩,⟨Z1485,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1485,Z1485⟩,⟨Z2368,(R Z5692 u102 102),Z2368,Z2368⟩,⟨(R u64 Z3216 64),Z6462,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4416,Z7373,(R (R Z779 u15 15) u32 32)⟩,⟨Z1734,(R (R (R Z5030 u15 15) u79 79) u114 114),Z1734,Z1734⟩,⟨Z2581,(R Z5817 u114 114),Z2581,Z2581⟩,⟨Z3503,Z6677,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,Z6844,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1090,Z4721,Z7649,Z1090⟩,⟨(R u104 Z2065 104),(R Z5247 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u117 Z2848 117),Z6094,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z334,(R Z4017 u78 78),Z7064,Z334⟩,⟨Z1347,(R (R Z4859 u78 78) u106 106),Z1347,Z1347⟩,⟨Z2275,(R Z5529 u102 102),Z2275,Z2275⟩,⟨(R u121 Z3037 121),Z6330,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4180 u86 86),Z7199,(R u68 Z574 68)⟩,⟨(R u26 Z1519 26),(R (R (R Z4960 u15 15) u79 79) u114 114),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2413,(R Z5719 u114 114),Z2413,Z2413⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z6524,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u26 Z873 26),(R Z4501 u102 102),Z7419,(R u26 Z873 26)⟩,⟨Z1805,(R (R Z5055 u15 15) u79 79),Z1805,Z1805⟩,⟨Z2666,Z5846,Z2666,Z2666⟩,⟨Z3550,Z6727,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3806,Z6886,(R u68 Z163 68)⟩,⟨Z1160,(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),Z7708,Z1160⟩,⟨Z2138,(R Z5292 u114 114),Z2138,Z2138⟩,⟨(R u57 Z2927 57),Z6156,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z4068 u15 15) u79 79),Z7086,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1384,(R Z4881 u78 78),Z1384,Z1384⟩,⟨Z2319,Z5565,Z2319,Z2319⟩,⟨Z3086,Z6374,Z3086,Z3086⟩⟩,⟨⟨Z645,(R Z4232 u114 114),Z7275,Z645⟩,⟨(R u96 Z1588 96),(R (R (R Z4991 u15 15) u79 79) u102 102),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2450 u79 79),(R Z5759 u106 106),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3372,Z6556,Z3372,Z3372⟩⟩,⟨⟨Z943,(R Z4561 u106 106),Z7461,Z943⟩,⟨(R u68 Z1853 68),(R Z5107 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),Z5966,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3591,Z6751,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,Z6784,(R u65 Z21 65)⟩,⟨(R u4 Z984 4),Z4616,Z7518,(R u4 Z984 4)⟩,⟨Z1929,(R (R Z5155 u86 86) u106 106),Z1929,Z1929⟩,⟨(R u117 Z2748 117),Z6030,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3877,Z6964,(R u65 Z207 65)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4778 u78 78) u114 114),Z7808,(R (R Z1208 u32 32) u56 56)⟩,⟨Z2216,Z5463,Z2216,Z2216⟩,⟨(R u57 Z2947 57),Z6220,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z462,(R (R Z4116 u15 15) u79 79),Z7132,Z462⟩,⟨(R u96 Z1439 96),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2356,(R (R Z5670 u102 102) u106 106),Z2356,Z2356⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6432,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z666,(R Z4374 u102 102),Z7334,Z666⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2493,Z5793,Z2493,Z2493⟩,⟨Z3469,Z6618,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3727,Z6818,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4676 u114 114),Z7588,(R u53 Z1027 53)⟩,⟨(R u104 Z2005 104),Z5214,(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u53 Z2820 53),Z6066,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),(R (R (R Z3976 u15 15) u78 78) u79 79),Z7042,(R (R (R Z279 u78 78) u86 86) u102 102)⟩,⟨(R u121 Z1280 121),(R (R (R Z4839 u78 78) u102 102) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z5494 u114 114),Z2242,Z2242⟩,⟨(R u57 Z3003 57),Z6298,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4151 u86 86) u106 106),Z7173,(R Z545 u79 79)⟩,⟨Z1497,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1497,Z1497⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z5700 u102 102),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3237,Z6474,Z3237,Z3237⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4473 u102 102) u106 106),Z7393,(R (R Z783 u15 15) u32 32)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z5036 u15 15) u79 79) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨Z2622,(R Z5825 u114 114),Z2622,Z2622⟩,⟨Z3530,Z6690,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3782,Z6851,(R u4 Z149 4)⟩,⟨Z1100,Z4730,Z7657,Z1100⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5266,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6114,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4028 u78 78) u114 114),Z7070,(R u4 Z345 4)⟩,⟨Z1359,(R (R Z4863 u78 78) u106 106),Z1359,Z1359⟩,⟨Z2287,(R Z5536 u114 114),Z2287,Z2287⟩,⟨(R u121 Z3041 121),Z6340,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4186 u86 86),Z7217,(R u68 Z583 68)⟩,⟨Z1553,(R (R Z4965 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2428,(R Z5726 u114 114),Z2428,Z2428⟩,⟨Z3331,Z6536,Z3331,Z3331⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4508 u102 102),Z7435,(R (R Z911 u86 86) u90 90)⟩,⟨Z1815,(R (R Z5063 u86 86) u106 106),Z1815,Z1815⟩,⟨(R Z2689 u56 56),(R Z5856 u114 114),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3569,Z6735,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3830,Z6897,(R u68 Z167 68)⟩,⟨Z1167,(R (R (R Z4750 u15 15) u78 78) u79 79),Z7727,Z1167⟩,⟨Z2149,(R Z5302 u114 114),Z2149,Z2149⟩,⟨(R u121 Z2931 121),Z6174,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4080 u15 15) u79 79),Z7098,(R u1 Z398 1)⟩,⟨Z1390,(R Z4888 u78 78),Z1390,Z1390⟩,⟨Z2325,(R Z5574 u114 114),Z2325,Z2325⟩,⟨Z3094,Z6388,Z3094,Z3094⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4250,Z7295,(R (R Z649 u78 78) u79 79)⟩,⟨Z1597,(R (R (R Z4995 u15 15) u79 79) u102 102),Z1597,Z1597⟩,⟨Z2454,(R Z5766 u106 106),Z2454,Z2454⟩,⟨Z3384,Z6562,Z3384,Z3384⟩⟩,⟨⟨Z952,(R (R Z4568 u106 106) u114 114),Z7471,Z952⟩,⟨(R u68 Z1860 68),(R Z5113 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2728 53),Z5980,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3596,Z6761,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,Z6789,(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R Z4626 u114 114),Z7534,(R u4 Z990 4)⟩,⟨(R Z1945 u40 40),(R Z5170 u86 86),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2752 117),Z6042,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3881,Z6978,(R u65 Z214 65)⟩,⟨(R u120 Z1218 120),(R (R Z4807 u78 78) u114 114),Z7844,(R u120 Z1218 120)⟩,⟨Z2222,(R Z5472 u106 106),Z2222,Z2222⟩,⟨(R u57 Z2951 57),Z6234,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4122 u86 86),Z7140,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1469,(R (R (R (R Z4915 u15 15) u79 79) u86 86) u114 114),Z1469,Z1469⟩,⟨Z2360,(R Z5680 u102 102),Z2360,Z2360⟩,⟨Z3203,Z6442,Z3203,Z3203⟩⟩,⟨⟨Z670,Z4396,Z7344,Z670⟩,⟨(R u65 Z1700 65),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5802 u114 114),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3473,Z6638,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3735,Z6825,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4688 u114 114),Z7600,(R u117 Z1062 117)⟩,⟨(R u104 Z2012 104),Z5220,(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6074,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z304,(R Z3984 u78 78),Z7049,Z304⟩,⟨(R u26 Z1302 26),(R (R (R Z4843 u78 78) u102 102) u114 114),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2248,Z5500,Z2248,Z2248⟩,⟨(R u57 Z3013 57),Z6306,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4162 u86 86),Z7184,(R u4 Z554 4)⟩,⟨(R u26 Z1505 26),(R (R Z4936 u15 15) u79 79),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2401,(R Z5707 u102 102),Z2401,Z2401⟩,⟨(R Z3260 u128 128),Z6493,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4482 u102 102),Z7402,(R (R Z806 u78 78) u79 79)⟩,⟨Z1782,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1782,Z1782⟩,⟨Z2639,Z5831,Z2639,Z2639⟩,⟨Z3539,Z6704,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3787,Z6859,(R u4 Z155 4)⟩,⟨Z1134,(R (R (R Z4736 u15 15) u78 78) u79 79),Z7679,Z1134⟩,⟨(R u57 Z2091 57),(R Z5274 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6129,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4046 u78 78),Z7075,(R u68 Z365 68)⟩,⟨Z1369,(R Z4868 u78 78),Z1369,Z1369⟩,⟨(R Z2292 u106 106),(R (R Z5545 u106 106) u114 114),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3062,Z6358,Z3062,Z3062⟩⟩,⟨⟨(R u68 Z590 68),Z4198,Z7235,(R u68 Z590 68)⟩,⟨Z1571,(R (R Z4970 u15 15) u79 79),Z1571,Z1571⟩,⟨Z2433,Z5731,Z2433,Z2433⟩,⟨Z3339,Z6541,Z3339,Z3339⟩⟩,⟨⟨Z917,Z4520,Z7444,Z917⟩,⟨(R u4 Z1822 4),(R (R Z5090 u86 86) u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2697 120),Z5868,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3577,Z6739,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3839,Z6917,(R u68 Z171 68)⟩,⟨Z1176,(R (R (R Z4756 u78 78) u86 86) u102 102),Z7744,Z1176⟩,⟨Z2158,Z5312,Z2158,Z2158⟩,⟨(R u121 Z2935 121),Z6186,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4088 u15 15) u79 79),Z7108,(R u65 Z422 65)⟩,⟨Z1394,(R (R Z4893 u78 78) u114 114),Z1394,Z1394⟩,⟨Z2344,Z5586,Z2344,Z2344⟩,⟨(R Z3101 u128 128),Z6404,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z654,Z4336,Z7299,Z654⟩,⟨(R u96 Z1635 96),(R (R (R Z5001 u15 15) u79 79) u102 102),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u64 Z2464 64),(R Z5772 u106 106),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3413,Z6582,Z3413,Z3413⟩⟩,⟨⟨Z961,(R Z4580 u106 106),Z7483,Z961⟩,⟨Z1871,(R (R Z5130 u86 86) u102 102),Z1871,Z1871⟩,⟨(R u53 Z2735 53),Z5989,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3620,Z6768,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3642,Z6776,(R u1 Z9 1)⟩,⟨Z969,(R Z4588 u106 106),Z7501,Z969⟩,⟨Z1893,(R Z5146 u86 86),Z1893,Z1893⟩,⟨(R u117 Z2740 117),Z6009,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3861,Z6934,(R u1 Z176 1)⟩,⟨Z1181,(R (R Z4761 u78 78) u86 86),Z7771,Z1181⟩,⟨Z2194,Z5430,Z2194,Z2194⟩,⟨(R u121 Z2940 121),Z6196,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4100 u15 15) u79 79) u114 114),Z7119,(R u65 Z431 65)⟩,⟨(R Z1419 u32 32),(R Z4902 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2349,(R Z5662 u102 102),Z2349,Z2349⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6412,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z659,Z4350,Z7310,Z659⟩,⟨(R u96 Z1644 96),(R (R (R Z5006 u15 15) u79 79) u114 114),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2481,(R (R Z5778 u106 106) u114 114),Z2481,Z2481⟩,⟨Z3427,Z6592,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,Z6797,(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),Z4648,Z7569,(R u68 Z1008 68)⟩,⟨Z1977,(R Z5185 u86 86),Z1977,Z1977⟩,⟨(R u53 Z2761 53),Z6054,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z236,Z3886,Z7005,Z236⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z4816 u78 78) u106 106),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2234,Z5481,Z2234,Z2234⟩,⟨(R u57 (R u26 Z2956 26) 57),Z6254,(R u57 (R u26 Z2956 26) 57),(R u57 (R u26 Z2956 26) 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4134 u86 86),Z7148,(R Z518 u15 15)⟩,⟨Z1476,(R (R Z4923 u15 15) u79 79),Z1476,Z1476⟩,⟨Z2365,(R (R Z5687 u102 102) u114 114),Z2365,Z2365⟩,⟨(R Z3208 u128 128),Z6456,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z678,Z4402,Z7359,Z678⟩,⟨Z1724,(R (R Z5027 u15 15) u79 79),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5814,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3498,Z6673,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3750,Z6837,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1070 u86 86),Z4704,Z7633,(R Z1070 u86 86)⟩,⟨(R u104 Z2061 104),Z5232,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u117 Z2845 117),Z6088,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z330,(R Z4008 u78 78),Z7058,Z330⟩,⟨(R u26 Z1313 26),(R (R Z4849 u78 78) u106 106),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2268,Z5508,Z2268,Z2268⟩,⟨(R u121 Z3028 121),Z6316,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4170 u86 86),Z7193,(R u4 Z563 4)⟩,⟨Z1510,(R (R Z4957 u15 15) u79 79),Z1510,Z1510⟩,⟨Z2407,(R Z5712 u106 106),Z2407,Z2407⟩,⟨(R u64 Z3270 64),Z6514,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4490 u102 102) u114 114),Z7414,(R u65 Z849 65)⟩,⟨Z1791,(R (R Z5049 u15 15) u79 79),Z1791,Z1791⟩,⟨Z2662,(R Z5841 u114 114),Z2662,Z2662⟩,⟨Z3546,Z6721,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3800,Z6876,(R u68 Z160 68)⟩,⟨Z1151,(R (R (R Z4742 u15 15) u78 78) u79 79),Z7701,Z1151⟩,⟨(R u121 Z2125 121),(R Z5286 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),Z6140,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R Z4062 u15 15) u79 79),Z7082,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1377,(R Z4874 u78 78),Z1377,Z1377⟩,⟨Z2302,(R Z5560 u114 114),Z2302,Z2302⟩,⟨(R u64 Z3071 64),Z6368,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z618,Z4220,Z7253,Z618⟩,⟨(R u96 Z1583 96),(R (R Z4976 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2444,Z5752,Z2444,Z2444⟩,⟨Z3355,Z6552,Z3355,Z3355⟩⟩,⟨⟨Z940,(R Z4556 u106 106),Z7456,Z940⟩,⟨(R u4 Z1838 4),(R Z5104 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2709 120),Z5957,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3585,Z6745,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,Z6781,(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R Z4600 u114 114),Z7512,(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),(R (R Z5150 u86 86) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),Z6018,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z188 1),Z3874,Z6950,(R u1 Z188 1)⟩,⟨(R Z1203 u32 32),(R (R Z4767 u78 78) u86 86),Z7791,(R Z1203 u32 32)⟩,⟨Z2207,(R Z5453 u102 102),Z2207,Z2207⟩,⟨(R u121 Z2944 121),Z6208,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4113 u15 15) u79 79),Z7125,(R u26 Z452 26)⟩,⟨Z1429,(R (R (R Z4907 u15 15) u79 79) u86 86),Z1429,Z1429⟩,⟨Z2353,(R (R (R Z5666 u102 102) u106 106) u114 114),Z2353,Z2353⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6422,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z663,Z4366,Z7328,Z663⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R (R Z5012 u15 15) u79 79) u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2487,(R Z5786 u106 106),Z2487,Z2487⟩,⟨Z3454,Z6610,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,Z6809,(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),Z4666,Z7579,(R u68 Z1015 68)⟩,⟨(R Z1998 u40 40),(R Z5192 u86 86),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u53 Z2817 53),Z6061,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z249,Z3891,Z7038,Z249⟩,⟨(R u121 Z1276 121),(R Z4823 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2239,(R Z5488 u114 114),Z2239,Z2239⟩,⟨(R u57 Z3000 57),Z6286,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4144 u86 86) u102 102),Z7163,(R Z540 u79 79)⟩,⟨Z1487,(R (R Z4928 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2377,(R (R Z5693 u102 102) u114 114),Z2377,Z2377⟩,⟨(R u64 Z3219 64),Z6464,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z780 u15 15),Z4418,Z7379,(R Z780 u15 15)⟩,⟨Z1736,(R (R Z5033 u15 15) u79 79),Z1736,Z1736⟩,⟨Z2582,Z5818,Z2582,Z2582⟩,⟨Z3505,Z6678,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,Z6845,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,Z4724,Z7652,Z1093⟩,⟨(R u120 (R u104 Z2066 104) 120),(R Z5249 u102 102),(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6096,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4019 u78 78),Z7065,(R u4 Z335 4)⟩,⟨Z1348,(R (R Z4860 u78 78) u106 106),Z1348,Z1348⟩,⟨Z2276,(R Z5530 u102 102),Z2276,Z2276⟩,⟨(R u121 Z3038 121),Z6334,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4181 u86 86),Z7205,(R u68 Z577 68)⟩,⟨Z1520,(R (R Z4961 u15 15) u79 79),Z1520,Z1520⟩,⟨Z2415,Z5720,Z2415,Z2415⟩,⟨Z3317,Z6526,Z3317,Z3317⟩⟩,⟨⟨(R u26 Z879 26),(R Z4504 u102 102),Z7429,(R u26 Z879 26)⟩,⟨Z1808,(R (R Z5056 u15 15) u79 79),Z1808,Z1808⟩,⟨Z2668,Z5852,Z2668,Z2668⟩,⟨Z3563,Z6732,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3808,Z6888,(R u68 Z164 68)⟩,⟨Z1161,(R (R (R Z4746 u15 15) u78 78) u79 79),Z7713,Z1161⟩,⟨Z2141,Z5296,Z2141,Z2141⟩,⟨(R u57 Z2928 57),Z6158,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z387,(R (R (R Z4073 u15 15) u79 79) u102 102),Z7090,Z387⟩,⟨Z1386,(R (R Z4883 u78 78) u114 114),Z1386,Z1386⟩,⟨Z2320,(R Z5566 u114 114),Z2320,Z2320⟩,⟨Z3087,Z6382,Z3087,Z3087⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4236,Z7283,(R (R Z646 u78 78) u79 79)⟩,⟨Z1590,(R (R (R (R Z4992 u15 15) u79 79) u102 102) u106 106),Z1590,Z1590⟩,⟨(R Z2451 u79 79),(R Z5761 u106 106),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3373,Z6557,Z3373,Z3373⟩⟩,⟨⟨Z945,(R Z4564 u106 106),Z7464,Z945⟩,⟨(R u68 Z1854 68),(R Z5108 u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),Z5970,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3593,Z6755,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,Z6785,(R u65 Z22 65)⟩,⟨(R u4 Z986 4),Z4620,Z7522,(R u4 Z986 4)⟩,⟨Z1931,(R (R Z5156 u86 86) u106 106),Z1931,Z1931⟩,⟨(R u117 Z2749 117),Z6032,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3878,Z6967,(R u65 Z208 65)⟩,⟨(R u96 Z1213 96),(R Z4783 u78 78),Z7809,(R u96 Z1213 96)⟩,⟨Z2219,(R Z5466 u106 106),Z2219,Z2219⟩,⟨(R u57 Z2948 57),Z6222,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4118 u15 15) u79 79),Z7133,(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1444 u90 90),(R (R (R Z4912 u15 15) u79 79) u86 86),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2357,(R (R Z5671 u102 102) u106 106),Z2357,Z2357⟩,⟨Z3158,Z6434,Z3158,Z3158⟩⟩,⟨⟨Z667,(R Z4381 u106 106),Z7338,Z667⟩,⟨(R u1 Z1663 1),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2495 104),Z5794,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3470,Z6620,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3729,Z6819,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4681 u114 114),Z7593,(R u53 Z1032 53)⟩,⟨(R u104 Z2007 104),Z5215,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2821 53),Z6068,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),(R (R Z3977 u78 78) u86 86),Z7043,(R (R (R Z280 u78 78) u86 86) u102 102)⟩,⟨(R u26 Z1291 26),(R (R Z4840 u78 78) u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2243,(R Z5496 u114 114),Z2243,Z2243⟩,⟨(R u57 Z3010 57),Z6300,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z546,(R (R Z4152 u86 86) u106 106),Z7175,Z546⟩,⟨Z1498,(R (R Z4932 u15 15) u79 79),Z1498,Z1498⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z5701 u102 102),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3256,Z6478,Z3256,Z3256⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4474 u102 102) u106 106),Z7398,(R Z784 u32 32)⟩,⟨(R (R (R Z1764 u102 102) u106 106) u114 114),(R (R Z5039 u15 15) u79 79),(R (R (R Z1764 u102 102) u106 106) u114 114),(R (R (R Z1764 u102 102) u106 106) u114 114)⟩,⟨Z2623,(R Z5826 u114 114),Z2623,Z2623⟩,⟨Z3531,Z6692,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3783,Z6852,(R u4 Z152 4)⟩,⟨Z1101,Z4732,Z7658,Z1101⟩,⟨Z2083,(R Z5268 u106 106),Z2083,Z2083⟩,⟨(R u120 Z2898 120),Z6118,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4032 u78 78),Z7071,(R u4 Z346 4)⟩,⟨Z1363,(R (R Z4865 u78 78) u106 106),Z1363,Z1363⟩,⟨(R Z2289 u106 106),Z5540,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3052,Z6342,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z586 68),(R Z4188 u86 86),Z7223,(R u68 Z586 68)⟩,⟨Z1564,(R (R (R Z4967 u15 15) u79 79) u102 102),Z1564,Z1564⟩,⟨Z2429,Z5727,Z2429,Z2429⟩,⟨Z3333,Z6537,Z3333,Z3333⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z4509 u102 102),Z7439,(R (R Z914 u90 90) u114 114)⟩,⟨Z1816,(R Z5066 u86 86),Z1816,Z1816⟩,⟨Z2690,(R Z5861 u114 114),Z2690,Z2690⟩,⟨Z3570,Z6736,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3833,Z6902,(R u68 Z168 68)⟩,⟨Z1169,(R (R Z4751 u78 78) u86 86),Z7730,Z1169⟩,⟨Z2151,Z5305,Z2151,Z2151⟩,⟨(R u121 Z2932 121),Z6178,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4081 u15 15) u79 79) u106 106),Z7099,(R u65 Z415 65)⟩,⟨Z1391,(R (R Z4889 u78 78) u114 114),Z1391,Z1391⟩,⟨Z2330,(R Z5575 u114 114),Z2330,Z2330⟩,⟨Z3098,Z6392,Z3098,Z3098⟩⟩,⟨⟨(R Z650 u78 78),Z4252,Z7296,(R Z650 u78 78)⟩,⟨(R Z1605 u79 79),(R (R (R (R Z4996 u15 15) u79 79) u102 102) u114 114),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u64 Z2457 64),(R Z5767 u106 106),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3385,Z6564,Z3385,Z3385⟩⟩,⟨⟨Z954,(R Z4570 u106 106),Z7472,Z954⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z5114 u86 86),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2729 53),Z5982,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3606,Z6764,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,Z6790,(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R Z4628 u114 114),Z7535,(R u68 Z999 68)⟩,⟨(R Z1946 u40 40),(R Z5176 u86 86),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2753,Z6044,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z218 65),Z3882,Z6979,(R u65 Z218 65)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z4810 u78 78),Z7846,(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2224,Z5473,Z2224,Z2224⟩,⟨(R u57 Z2952 57),Z6238,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z493,(R Z4124 u86 86),Z7141,Z493⟩,⟨Z1470,(R (R (R Z4918 u15 15) u79 79) u86 86),Z1470,Z1470⟩,⟨Z2361,(R (R Z5681 u102 102) u114 114),Z2361,Z2361⟩,⟨Z3204,Z6450,Z3204,Z3204⟩⟩,⟨⟨Z671,(R Z4397 u114 114),Z7349,Z671⟩,⟨Z1712,(R (R Z5021 u15 15) u79 79),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5804 u114 114),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3477,Z6640,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3737,Z6829,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4690 u114 114),Z7601,(R u117 Z1064 117)⟩,⟨Z2016,(R Z5223 u102 102),Z2016,Z2016⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6076,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z306 u15 15),(R Z3992 u78 78),Z7053,(R Z306 u15 15)⟩,⟨(R u26 Z1305 26),(R (R Z4844 u78 78) u102 102),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2253,Z5501,Z2253,Z2253⟩,⟨(R u57 Z3014 57),Z6309,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4164 u86 86),Z7185,(R u4 Z555 4)⟩,⟨(R u26 Z1506 26),(R (R Z4952 u15 15) u79 79),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2402,(R Z5708 u106 106),Z2402,Z2402⟩,⟨(R Z3261 u128 128),Z6494,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4485 u102 102),Z7403,(R u1 Z814 1)⟩,⟨Z1787,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1787,Z1787⟩,⟨Z2649,Z5835,Z2649,Z2649⟩,⟨Z3540,Z6713,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3789,Z6865,(R u4 Z156 4)⟩,⟨Z1135,(R (R (R Z4737 u15 15) u78 78) u79 79),Z7682,Z1135⟩,⟨(R u57 Z2093 57),(R Z5275 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2916 57),Z6130,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4050 u15 15) u79 79) u86 86),Z7077,(R u68 Z366 68)⟩,⟨Z1370,(R Z4869 u78 78),Z1370,Z1370⟩,⟨Z2293,(R Z5548 u106 106),Z2293,Z2293⟩,⟨(R u64 Z3063 64),Z6361,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4200,Z7238,(R u68 Z592 68)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z4971 u15 15) u79 79),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2435,(R Z5738 u114 114),Z2435,Z2435⟩,⟨Z3341,Z6542,Z3341,Z3341⟩⟩,⟨⟨Z926,(R Z4530 u114 114),Z7448,Z926⟩,⟨(R u4 Z1827 4),(R (R Z5092 u86 86) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2698 120),Z5872,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3578,Z6740,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3840,Z6919,(R u68 Z172 68)⟩,⟨Z1177,(R (R Z4757 u78 78) u86 86),Z7750,Z1177⟩,⟨Z2159,Z5423,Z2159,Z2159⟩,⟨(R u121 Z2936 121),Z6188,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4092 u15 15) u79 79),Z7109,(R u65 Z424 65)⟩,⟨(R u26 Z1396 26),(R Z4895 u78 78),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2345,(R (R Z5653 u102 102) u106 106),Z2345,Z2345⟩,⟨Z3102,Z6406,Z3102,Z3102⟩⟩,⟨⟨Z655,Z4338,Z7302,Z655⟩,⟨(R u96 Z1637 96),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u64 Z2466 64),(R Z5773 u106 106),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3420,Z6584,Z3420,Z3420⟩⟩,⟨⟨Z964,(R Z4582 u106 106),Z7484,Z964⟩,⟨(R u53 Z1874 53),(R (R Z5133 u86 86) u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),Z5990,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3632,Z6769,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31761 ok31761)
