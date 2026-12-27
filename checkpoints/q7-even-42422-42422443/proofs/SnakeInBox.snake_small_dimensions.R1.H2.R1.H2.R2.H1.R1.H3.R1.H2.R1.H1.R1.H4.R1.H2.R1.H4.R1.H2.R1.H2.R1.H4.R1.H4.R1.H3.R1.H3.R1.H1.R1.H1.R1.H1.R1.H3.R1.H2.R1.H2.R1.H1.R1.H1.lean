import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s33460 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375437) (lf 855787287454646304) (lf 90117)) (node (lf 125906229502117) (lf 1134993975838244894) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369543875) (lf 124803965157388) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243881) (lf 1153025967607234572) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1646761) (lf 3375485) (lf 8117396151526836600880) (lf 1646761)) (node (lf 103915728511147) (lf 117659824472116) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793849541) (lf 1022431474689376278) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449927759) (lf 8117414147233648443406) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 13691297868) (lf 1153049062452035672) (lf 1204243)) (node (lf 797232803100295312) (lf 927843784262795322) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134419) (lf 140752723427366) (lf 14430134419) (lf 14430134419)) (node (lf 136904768684216) (lf 990895278289027092) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 6241394701) (lf 1035953267681312868) (lf 6241394701) (lf 6241394701)) (node (lf 103916399583387) (lf 9150512914241415659596) (lf 103916399583387) (lf 103916399583387)) (node (lf 8523620431) (lf 6493893502061884063756) (lf 8523620431) (lf 8523620431)) (node (lf 3162391) (lf 891797393312579610) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3359067) (lf 140750642249760) (lf 1335431)) (node (lf 1035923583082487942) (lf 11543511084) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7896134315035445444742) (lf 140752723214348) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129196200) (lf 990869989521260558) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1155085) (lf 10603446277) (lf 1153042462697816112) (lf 1155085)) (node (lf 8707709976289488486564) (lf 98962489688116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 1022431474957811738) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510992432) (lf 140747554865172) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118208171532435) (lf 15301910628) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538930286613) (lf 138552156323916) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839151127) (lf 1022431476971077688) (lf 5839151127) (lf 5839151127)) (node (lf 141304224653501) (lf 140753058463764) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 34636831121423) (lf 7600833264370896437278) (lf 34636831121423) (lf 34636831121423)) (node (lf 4094074925) (lf 113256140849230) (lf 4094074925) (lf 4094074925)) (node (lf 6510321745) (lf 140746883760140) (lf 6510321745) (lf 6510321745)) (node (lf 3326245) (lf 1153022670011826202) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1613957) (lf 3506533) (lf 7010555471708161441828) (lf 1613957)) (node (lf 15637749927) (lf 11677384750) (lf 15637749927) (lf 15637749927)) (node (lf 13490512069) (lf 1022435872199081998) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 6493947546356924235790) (lf 1958115) (lf 1958115))) (node (node (lf 81605370723245044590043142) (lf 1135001673023848492) (lf 1153025970828460092) (lf 81605370723245044590043142)) (node (lf 105015240155307) (lf 14362001462) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071971074416656582) (lf 138001460477984) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056371) (lf 103358119804948) (lf 2056371) (lf 2056371))) (node (node (lf 12416393367) (lf 17046757502) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930775) (lf 136353804124246) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691900407449987383320) (lf 1022431477373730878) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141304291885304) (lf 972859988789952534) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 105014031999119) (lf 102265185058846) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576082975) (lf 1035945568885276758) (lf 34638576082975) (lf 34638576082975)) (node (lf 1859747) (lf 792710503452639244) (lf 1859747) (lf 1859747)) (node (lf 3244337) (lf 1153042461221421082) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598033) (lf 3441009) (lf 8560081975002093977638) (lf 598033)) (node (lf 11745452195) (lf 918829987938271278) (lf 11745452195) (lf 11745452195)) (node (lf 13893198019) (lf 138001863180308) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 972855590743441422) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731791) (lf 1089590) (lf 1153049060707205182) (lf 2214731791)) (node (lf 8781505959233624260750) (lf 139646433230902) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901350691461298454544) (lf 1022431475628900388) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523800631) (lf 990883183660941332) (lf 8523800631) (lf 8523800631))) (node (node (lf 102264984453258) (lf 117656670568534) (lf 102264984453258) (lf 102264984453258)) (node (lf 136351858458792) (lf 126459138850916) (lf 136351858458792) (lf 136351858458792)) (node (lf 68725718605901) (lf 1022435876628267088) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260681) (lf 8117414151631694954518) (lf 3260681) (lf 3260681))) (node (node (lf 12013887651) (lf 7896134291938117009438) (lf 12013887651) (lf 12013887651)) (node (lf 139650795946142) (lf 1144039658134208608) (lf 139650795946142) (lf 139650795946142)) (node (lf 108203214782563847118798886) (lf 6936768482219049484300) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440955) (lf 828759092217905184) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548871) (lf 3490125) (lf 1044938474622779424) (lf 548871)) (node (lf 8412526040113556504708) (lf 9298185920734395400222) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 1022407284762116108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227497) (lf 1153035863212032012) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812045835) (lf 3473789) (lf 8117414165925346115632) (lf 1812045835)) (node (lf 103915460059277) (lf 126455917625396) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323589) (lf 140754333909014) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449731119) (lf 1153029266276384782) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403111059) (lf 14362001413) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 102262098313274) (lf 1466419) (lf 1466419)) (node (lf 14832836805) (lf 1022421580829409328) (lf 14832836805) (lf 14832836805)) (node (lf 1007707) (lf 990896377800671252) (lf 1007707) (lf 1007707))) (node (node (lf 6241624085) (lf 1135032459349426276) (lf 6241624085) (lf 6241624085)) (node (lf 9224227824150620029098) (lf 1026932871938179148) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8523571287) (lf 693631310173995020) (lf 8523571287) (lf 8523571287)) (node (lf 3293463) (lf 1044919782924877850) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3490139) (lf 972891874627551264) (lf 1597579)) (node (lf 3288670247) (lf 138550008840236) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 1022401787338113038) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892971) (lf 6124994650483552600078) (lf 892971) (lf 892971))) (node (node (lf 112709673787531) (lf 963857190736281630) (lf 8117414170323392626744) (lf 112709673787531)) (node (lf 8707709976289488437388) (lf 98963563479092) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 1022438072027676698) (lf 5436465223) (lf 5436465223)) (node (lf 974965) (lf 828746997589819412) (lf 974965) (lf 974965))) (node (node (lf 963857191877664902) (lf 917509) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93091568025198314593337380) (lf 13825212494) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748119) (lf 1022438074040942648) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606910140) (lf 7010456384819777716246) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 34636696870935) (lf 7895990176750040891422) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916399665325) (lf 1026933971449806926) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510223393) (lf 693631310576697356) (lf 6510223393) (lf 6510223393)) (node (lf 3260711) (lf 8117414153830718210074) (lf 3260711) (lf 3260711)))) (node (node (node (lf 319495) (lf 3457383) (lf 1153018272636338212) (lf 319495)) (node (lf 12416589993) (lf 112161863598126) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 140752723230734) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 7674539167076483022862) (lf 1859787) (lf 1859787))) (node (node (lf 113811198713999) (lf 11677319175) (lf 7969930291925018607676) (lf 113811198713999)) (node (lf 105015240155279) (lf 15435874358) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074416623758) (lf 124809065988128) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 137454121795762) (lf 118753161642004) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 3959676955) (lf 1135019265209892940) (lf 3959676955) (lf 3959676955)) (node (lf 93696104730989123407855638) (lf 15301640282) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762043081) (lf 1022425980218163268) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249059064) (lf 7010510428015306260502) (lf 17249059064) (lf 17249059064))) (node (node (lf 104464276177038) (lf 113260301500446) (lf 104464276177038) (lf 104464276177038)) (node (lf 69823216672815) (lf 8486529212276024311894) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280612) (lf 882782497342226444) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473717) (lf 828752495148040224) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253511) (lf 3359091) (lf 8560118003799113007142) (lf 1253511)) (node (lf 12550758539) (lf 8486430111093989425198) (lf 12550758539) (lf 12550758539)) (node (lf 42336231399437) (lf 124809334456340) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484325) (lf 1153011674090078222) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473613) (lf 8926396470) (lf 8560226106682844512324) (lf 3288473613)) (node (lf 62125695688749) (lf 113262180548666) (lf 62125695688749) (lf 62125695688749)) (node (lf 941365585509941392) (lf 140754334023716) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 66528306077785) (lf 855780690384781332) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 4093911067) (lf 8926396506) (lf 4093911067) (lf 4093911067)) (node (lf 1116994424494424216) (lf 139653278580836) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510321741) (lf 140752723771472) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 8560145016600784257046) (lf 3195149) (lf 3195149))) (node (node (lf 55528894308389) (lf 9371873817837565493278) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 9298194966416557129828) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 1153018271025725452) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309887) (lf 936845484885409824) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286739) (lf 3293521) (lf 990896377800671264) (lf 286739)) (node (lf 88858040197222780681601030) (lf 95669054717996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 1022420478901846028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 1153042460281896972) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476770955) (lf 3383707) (lf 8117450194722365145136) (lf 11476770955)) (node (lf 103915728511117) (lf 139650057355316) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 1022408385213284378) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718415) (lf 1153040261392826382) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161240211) (lf 1089626) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 9372062984415078187066) (lf 12550840499) (lf 12550840499)) (node (lf 14765670596) (lf 1022438073504071728) (lf 14765670596) (lf 14765670596)) (node (lf 2056379) (lf 140750642249748) (lf 2056379) (lf 2056379))) (node (node (lf 1302559) (lf 126452763590758) (lf 1302559) (lf 1302559)) (node (lf 9224227823600260169882) (lf 9150611993433217990732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523571231) (lf 792710503452540940) (lf 8523571231) (lf 8523571231)) (node (lf 3244321) (lf 8117315074638915878938) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 990910671452045344) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 963864884297777196) (lf 3825541157) (lf 3825541157)) (node (lf 5973286983) (lf 1022407284896333838) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 7010438366023221690382) (lf 811051) (lf 811051))) (node (node (lf 918813498284261508) (lf 11543085061) (lf 8117423177522647384120) (lf 918813498284261508)) (node (lf 26941189349391) (lf 9150611980239078457396) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364581849158054887438) (lf 140754333941786) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974947) (lf 936833390257324052) (lf 974947) (lf 974947))) (node (node (lf 3825410071) (lf 16644087928) (lf 3825410071) (lf 3825410071)) (node (lf 103915996995749) (lf 136353267253326) (lf 103915996995749) (lf 103915996995749)) (node (lf 118761685926038) (lf 1022424880169648188) (lf 118761685926038) (lf 118761685926038)) (node (lf 14093884496544902529086) (lf 1153006177068728342) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228112411) (lf 7896017198347805163550) (lf 4228112411) (lf 4228112411)) (node (lf 103916332548268) (lf 1144027563506270286) (lf 103916332548268) (lf 103916332548268)) (node (lf 53332287299617) (lf 7010456379322219577356) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457325) (lf 8560145018799807512602) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3309929) (lf 8560136017098110894116) (lf 1368199)) (node (lf 1400875) (lf 11677728814) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 15233974292) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 738668406630514702) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 113811198828687) (lf 1026916381478387758) (lf 8560280145480326545468) (lf 113811198828687)) (node (lf 105015105904783) (lf 17046683702) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843434573) (lf 17181728800) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566565) (lf 828752495148040212) (lf 8389566565) (lf 8389566565))) (node (node (lf 6107389979) (lf 1117005965339246599) (lf 6107389979) (lf 6107389979)) (node (lf 66524279136281) (lf 16912449626) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117012018962432152) (lf 1044959921273897028) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3326211) (lf 6936768487716607623190) (lf 3326211) (lf 3326211))) (node (node (lf 6509830161) (lf 125354929586206) (lf 6509830161) (lf 6509830161)) (node (lf 105015911243935) (lf 7516979290) (lf 105015911243935) (lf 105015911243935)) (node (lf 1062977070778040516) (lf 990868890009731084) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3473719) (lf 1044925280483049504) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1253509) (lf 3252619) (lf 7674701309857208188966) (lf 1253509)) (node (lf 24741897609229) (lf 95665028546606) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132458639373) (lf 17181925396) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484269) (lf 1153012773601722382) (lf 16980484269) (lf 16980484269))) (node (node (lf 5436219409) (lf 12483338298) (lf 1153035867104346182) (lf 5436219409)) (node (lf 91882494582086001678942224) (lf 125356808634426) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912656949392) (lf 1022421580158320678) (lf 114912656949392) (lf 114912656949392)) (node (lf 13872496543863466033208) (lf 846777889042399252) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6241345557) (lf 125351037239301) (lf 6241345557) (lf 6241345557)) (node (lf 94905178124558541550600218) (lf 139653412798566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16913244364) (lf 140754334449752) (lf 16913244364) (lf 16913244364)) (node (lf 3244303) (lf 1153035863883120662) (lf 3244303) (lf 3244303))) (node (node (lf 88255274414891845003001860) (lf 9371909846634584522782) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161633475) (lf 9298276031209849946212) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 1153022669072302092) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3227973) (lf 140749299908640) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 936856480001851424) (lf 1204357)) (node (lf 127005338427555) (lf 112161729380396) (lf 127005338427555) (lf 127005338427555)) (node (lf 118211393151171) (lf 1022431474018287628) (lf 118211393151171) (lf 118211393151171)) (node (lf 1117020816129425608) (lf 78067473219598) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13624270987) (lf 3539327) (lf 8117504237917893689392) (lf 13624270987)) (node (lf 130304812884133) (lf 8486421107193269551156) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629901) (lf 1130507970409906202) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856716849) (lf 828744798566531092) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47832447049751) (lf 1089632) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824083) (lf 125358016593996) (lf 12550824083) (lf 12550824083)) (node (lf 5973401671) (lf 1022420481854636088) (lf 5973401671) (lf 5973401671)) (node (lf 14020088513050675216444) (lf 140751447654420) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2214846491) (lf 138547391594608) (lf 2214846491) (lf 2214846491)) (node (lf 68723570860085) (lf 963883575995449422) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523472927) (lf 882782497342128140) (lf 8523472927) (lf 8523472927)) (node (lf 3195173) (lf 1153018271965249562) (lf 3195173) (lf 3195173)))) (node (node (node (lf 303109) (lf 3375461) (lf 140753058463776) (lf 303109)) (node (lf 7046897705) (lf 98967723868206) (lf 7046897705) (lf 7046897705)) (node (lf 7047028805) (lf 1022424877082640398) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 8117243010447808053262) (lf 1941731) (lf 1941731))) (node (node (lf 43433863553039) (lf 1026915281966759980) (lf 1153040264211398712) (lf 43433863553039)) (node (lf 61027123601455) (lf 12482723894) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912858267791) (lf 124806918242336) (lf 114912858267791) (lf 114912858267791)) (node (lf 679987) (lf 90162369658900) (lf 679987) (lf 679987))) (node (node (lf 5972893717) (lf 16912539772) (lf 5972893717) (lf 5972893717)) (node (lf 101167217918116) (lf 14362083414) (lf 101167217918116) (lf 101167217918116)) (node (lf 66526963769431) (lf 1044959920737026108) (lf 66526963769431) (lf 66526963769431)) (node (lf 140754603163838) (lf 846759197344530454) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 4228112399) (lf 10603642910) (lf 4228112399) (lf 4228112399)) (node (lf 1564735) (lf 1035945568885227606) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 8559982881516640485388) (lf 843875) (lf 843875)) (node (lf 3440943) (lf 1153035864151556122) (lf 3440943) (lf 3440943)))) (node (node (node (lf 335879) (lf 3539307) (lf 1153049058962374692) (lf 335879)) (node (lf 11745468587) (lf 136351119769646) (lf 11745468587) (lf 11745468587)) (node (lf 6107537483) (lf 124806918242324) (lf 6107537483) (lf 6107537483)) (node (lf 7584194637) (lf 846754799298019342) (lf 7584194637) (lf 7584194637))) (node (node (lf 7600842271574581174406) (lf 1116991672560844852) (lf 1153035866567475262) (lf 7600842271574581174406)) (node (lf 8781505959783715651750) (lf 7516930102) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192781) (lf 1022418281489170468) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147495) (lf 1044925280483049492) (lf 8121147495) (lf 8121147495))) (node (node (lf 837756402512576650) (lf 1026938371710943318) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11511308765289616048152) (lf 917600) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1810525) (lf 1022435875957178438) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 7674674279463350894614) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 138549069316126) (lf 11476967587) (lf 11476967587)) (node (lf 105015844126878) (lf 139646433362010) (lf 105015844126878) (lf 105015844126878)) (node (lf 1062975421309026468) (lf 7674584201973245181964) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3277113) (lf 936839987327189024) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384593) (lf 3449251) (lf 1153035864956862502) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 12080037940) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939107644646129676) (lf 1022418280549646358) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523751535) (lf 1153018271159943182) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456909) (lf 102263507779642) (lf 8560280156475442823248) (lf 11879456909)) (node (lf 97318524526761) (lf 138550948364346) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761491) (lf 1022431475763118118) (lf 1761491) (lf 1761491)) (node (lf 136904835801273) (lf 1044936275599491092) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214764557) (lf 8926396512) (lf 2214764557) (lf 2214764557)) (node (lf 105016045559979) (lf 138555109113976) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510305311) (lf 140753059471464) (lf 6510305311) (lf 6510305311)) (node (lf 3195157) (lf 828746997589868570) (lf 3195157) (lf 3195157))) (node (node (lf 125905692565667) (lf 1144001175227154462) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681079912863791333380) (lf 9298276032309361573990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498697) (lf 8117414146134136815628) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211591) (lf 972878680487821344) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548869) (lf 3391821) (lf 936852081955274784) (lf 548869)) (node (lf 6641602578041397330052) (lf 1144001175227203614) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758963909) (lf 1022399588180606988) (lf 13758963909) (lf 13758963909)) (node (lf 66527500754985) (lf 1153029266142167052) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7379454317793767374980) (lf 3391869) (lf 8560118009296671146032) (lf 7379454317793767374980)) (node (lf 97318390292621) (lf 12080332852) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 1022435872735952918) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 1153024868229808142) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 13825064965) (lf 1153049062720471132) (lf 1543675923)) (node (lf 97318457409680) (lf 963872580879171642) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832836819) (lf 1022418282294476848) (lf 14832836819) (lf 14832836819)) (node (lf 1153058409375531192) (lf 1044938474622779412) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 6241624097) (lf 125353251962980) (lf 6241624097) (lf 6241624097)) (node (lf 105015911276715) (lf 963882476483821644) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510207007) (lf 7674485122781442850828) (lf 6510207007) (lf 6510207007)) (node (lf 3211543) (lf 936833390257373210) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3391835) (lf 936857579513495584) (lf 1597575)) (node (lf 1035923583015338118) (lf 125355869110316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486430125394151096454) (lf 140754333827084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020815994978472) (lf 140747017977870) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5167751181) (lf 10604290078) (lf 1153049059767681072) (lf 5167751181)) (node (lf 8707655931444491223180) (lf 98963563429940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 1130517866014703642) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510795824) (lf 84664543035412) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 711652314142883974) (lf 15301640199) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339638464533) (lf 139651667968076) (lf 31339638464533) (lf 31339638464533)) (node (lf 47834326425623) (lf 972878681226281016) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304224522429) (lf 693636808134836246) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2214846479) (lf 783713200205316126) (lf 2214846479) (lf 2214846479)) (node (lf 68723570810925) (lf 113257214591054) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321697) (lf 675616912067182604) (lf 6510321697) (lf 6510321697)) (node (lf 3162407) (lf 7010609509406131847194) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3359079) (lf 7231916400593078714404) (lf 1105927)) (node (lf 11879653541) (lf 95663954509870) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 1022438071222370318) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 6789095451536813932558) (lf 2056431) (lf 2056431))) (node (node (lf 96216999387275) (lf 837765197128482862) (lf 1153029269363392572) (lf 96216999387275)) (node (lf 97318524510351) (lf 737334) (lf 97318524510351) (lf 97318524510351)) (node (lf 936862535504150670) (lf 124807723647008) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1859795) (lf 104457765650452) (lf 1859795) (lf 1859795))) (node (node (lf 14563877015) (lf 112159112298572) (lf 14563877015) (lf 14563877015)) (node (lf 31339772698647) (lf 138552827412566) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 1130524465500487742) (lf 14564384969) (lf 14564384969)) (node (lf 141304291885304) (lf 990874387567869974) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 87421510402190) (lf 837756398552432670) (lf 87421510402190) (lf 87421510402190)) (node (lf 69823216705583) (lf 117655261151318) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 828739301008474124) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 1153049058291286042) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598057) (lf 3457393) (lf 1153018272770555942) (lf 598057)) (node (lf 12550791339) (lf 7896134300734210031662) (lf 12550791339) (lf 12550791339)) (node (lf 13893197963) (lf 124807857881108) (lf 13893197963) (lf 13893197963)) (node (lf 8389501005) (lf 990869989521358862) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473615) (lf 117656670355510) (lf 7674737355146901635140) (lf 3288473615)) (node (lf 1450033) (lf 1035953265466703926) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461164236816) (lf 1022438072698765348) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7986798647) (lf 140748628738068) (lf 7986798647) (lf 7986798647))) (node (node (lf 837756402512576650) (lf 1117010364392734806) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 136351858458776) (lf 15301738596) (lf 136351858458776) (lf 136351858458776)) (node (lf 6241869901) (lf 1022438075651555408) (lf 6241869901) (lf 6241869901)) (node (lf 3293449) (lf 1153024868766679062) (lf 3293449) (lf 3293449))) (node (node (lf 8338730055520019054755) (lf 927828390697353246) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1144019321196232862) (lf 126451354222688) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108203214782563297027211302) (lf 7010555458514021908492) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473723) (lf 846773490995822624) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155659) (lf 3457359) (lf 140750105313312) (lf 155659)) (node (lf 8412526040113757855876) (lf 9150620975343705309214) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 1022408384273760268) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 8117540246923703418892) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812062219) (lf 3506557) (lf 1153024870511509552) (lf 1812062219)) (node (lf 103915728511141) (lf 12080513076) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 124804904779802) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 1153030365788028942) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 14362386518) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 1135009369001033786) (lf 3691421747) (lf 3691421747)) (node (lf 120960776290500) (lf 1022424879364341808) (lf 120960776290500) (lf 120960776290500)) (node (lf 1007675) (lf 1044939574134423572) (lf 1007675) (lf 1007675))) (node (node (lf 6241624077) (lf 1144039658604183652) (lf 6241624077) (lf 6241624077)) (node (lf 9224227824150620029082) (lf 112157703012428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6107619359) (lf 76967961591820) (lf 6107619359) (lf 6107619359)) (node (lf 3326231) (lf 140747823382554) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3539291) (lf 990906273405468704) (lf 1335443)) (node (lf 3825541159) (lf 139649520484396) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 1130488178395004942) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 6493929531958414721038) (lf 909411) (lf 909411))) (node (node (lf 112711552835723) (lf 86870479028254) (lf 8560136028093227171896) (lf 112711552835723)) (node (lf 1433647) (lf 1144013269855109172) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 1130524463084568602) (lf 44535523106831) (lf 44535523106831)) (node (lf 958563) (lf 846761396367736852) (lf 958563) (lf 958563))) (node (node (lf 963857191810515078) (lf 1089648) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93091568025198314593337364) (lf 125358150811726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 1044959920468590648) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606779068) (lf 7674539171474529533974) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 2080595991) (lf 810734797969588254) (lf 2080595991) (lf 2080595991)) (node (lf 139100906021045) (lf 1035941170838765646) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555800657) (lf 6493947545257412608012) (lf 53332555800657) (lf 53332555800657)) (node (lf 3309863) (lf 8560136011600552755226) (lf 3309863) (lf 3309863)))) (node (node (node (lf 581639) (lf 3539303) (lf 7674674287159932289060) (lf 581639)) (node (lf 15637815465) (lf 113261375242286) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 140754333843470) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 8117261024846317568014) (lf 1859755) (lf 1859755))) (node (node (lf 96217938911371) (lf 963865986695086126) (lf 8560226102284798001212) (lf 96217938911371)) (node (lf 131404458762415) (lf 917558) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071970524325265550) (lf 124809334456352) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389599349) (lf 120952453333012) (lf 8389599349) (lf 8389599349))) (node (node (lf 6107160603) (lf 113258623926350) (lf 6107160603) (lf 6107160603)) (node (lf 93696104730988573316399126) (lf 15435874394) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136903762043033) (lf 1022431477776384068) (lf 136903762043033) (lf 136903762043033)) (node (lf 17249042680) (lf 7305658333195195957270) (lf 17249042680) (lf 17249042680))) (node (node (lf 2214846489) (lf 117658348077086) (lf 2214846489) (lf 2214846489)) (node (lf 69823216672799) (lf 9371972927815693402198) (lf 69823216672799) (lf 69823216672799)) (node (lf 107598382910851810972958756) (lf 891789696731185164) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3359031) (lf 846766893925957664) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1384583) (lf 3391859) (lf 1153022670817132582) (lf 1384583)) (node (lf 6862972516324592599178) (lf 963865983809404974) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132727140421) (lf 138003473989652) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676941) (lf 7305658328797149446158) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957261) (lf 136348368306230) (lf 1153035866970128452) (lf 5435957261)) (node (lf 62125695672361) (lf 117660227125306) (lf 62125695672361) (lf 62125695672361)) (node (lf 941365585509941392) (lf 1022413883576811558) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 66527500640313) (lf 936845484885409812) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6241394715) (lf 9060614234) (lf 6241394715) (lf 6241394715)) (node (lf 1531963) (lf 15435956326) (lf 1531963) (lf 1531963)) (node (lf 8389402717) (lf 140754334384208) (lf 8389402717) (lf 8389402717)) (node (lf 3244301) (lf 1153025968278323222) (lf 3244301) (lf 3244301))) (node (node (lf 55528894341157) (lf 963857187716382750) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 9371981942711529554020) (lf 13624713411) (lf 13624713411)) (node (lf 1071984270166999238) (lf 6936804511016068513804) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3350935) (lf 972874282441244704) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 1044939574134423584) (lf 548883)) (node (lf 88859811084653856798556166) (lf 98967589650476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1022421578413490188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835916005) (lf 1153049057351761932) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624254603) (lf 3408255) (lf 1153029268558086192) (lf 13624254603)) (node (lf 130304812916909) (lf 7600977391653600460852) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306960629957) (lf 1022418280818081818) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718383) (lf 1153049057485979662) (lf 17114718383) (lf 17114718383))) (node (node (lf 945853788618670227) (lf 737287) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12148170915) (lf 113263388508236) (lf 12148170915) (lf 12148170915)) (node (lf 14765719748) (lf 1044959919931719728) (lf 14765719748) (lf 14765719748)) (node (lf 2072701) (lf 140750776483860) (lf 2072701) (lf 2072701))) (node (node (lf 18144022454295) (lf 1117019159478976517) (lf 18144022454295) (lf 18144022454295)) (node (lf 1548349) (lf 9298185946023162839116) (lf 1548349) (lf 1548349)) (node (lf 8523538511) (lf 828739301008375820) (lf 8523538511) (lf 8523538511)) (node (lf 3277089) (lf 6789194537325686030362) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3408225) (lf 140751984590880) (lf 1089541)) (node (lf 7046766629) (lf 1026915280557473836) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 1022408384407977998) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 7231799294908138962958) (lf 614443) (lf 614443))) (node (node (lf 918828891447050372) (lf 11543814188) (lf 1153025970560024632) (lf 918828891447050372)) (node (lf 34637904994343) (lf 1035926877858742324) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300615) (lf 124805575901216) (lf 114912858300615) (lf 114912858300615)) (node (lf 974899) (lf 990876586591076372) (lf 974899) (lf 974899))) (node (node (lf 5972893719) (lf 16643981319) (lf 5972893719) (lf 5972893719)) (node (lf 103916265447589) (lf 138552290541646) (lf 103916265447589) (lf 103916265447589)) (node (lf 118761685827734) (lf 1022425979681292348) (lf 118761685827734) (lf 118761685827734)) (node (lf 141304358887615) (lf 738672804677025814) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 34636696838159) (lf 810734800385507358) (lf 34636696838159) (lf 34636696838159)) (node (lf 138551150198964) (lf 1035941171509903438) (lf 138551150198964) (lf 138551150198964)) (node (lf 12986944727638820388896) (lf 7674539165976971395084) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522861) (lf 1153025968546758682) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1630343) (lf 3359083) (lf 7674728330355460833316) (lf 1630343)) (node (lf 3154485291) (lf 125356003328046) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 124805575901204) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 747675606019473422) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 12080021509) (lf 1153042463503122492) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 113256140750902) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434569) (lf 17181925408) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389566517) (lf 882795691481792532) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738740763) (lf 117656670388310) (lf 50031738740763) (lf 50031738740763)) (node (lf 11511025036863824265240) (lf 17046683738) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6241869851) (lf 140752723673156) (lf 6241869851) (lf 6241869851)) (node (lf 3416479) (lf 7010555464011580047382) (lf 3416479) (lf 3416479))) (node (node (lf 10625756950164884619280) (lf 126454441230366) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 140200551866543) (lf 138546787385434) (lf 140200551866543) (lf 140200551866543)) (node (lf 1062977070778040484) (lf 1044912086343483404) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3522871) (lf 140748494503968) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1384581) (lf 3375481) (lf 8117423167627042734118) (lf 1384581)) (node (lf 33538393350181) (lf 95665028595758) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947140) (lf 1022401787874983958) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906480301) (lf 7010555459613533536270) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731956877) (lf 12483354682) (lf 1153049061244076102) (lf 9731956877)) (node (lf 11216124826914795126800) (lf 126456320278586) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 1022424878693253158) (lf 1728595) (lf 1728595)) (node (lf 141303956185305) (lf 936849882931986452) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 4093861901) (lf 125353251864672) (lf 4093861901) (lf 4093861901)) (node (lf 94905178115550791936065562) (lf 16643981424) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510305367) (lf 1044959922884509788) (lf 6510305367) (lf 6510305367)) (node (lf 3260687) (lf 1153040261929697302) (lf 3260687) (lf 3260687))) (node (node (lf 88255274414894044227608580) (lf 86867861782558) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8338874188302428700867) (lf 9372063007504822370404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 7010609501709550452748) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 846777889042399264) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 972885277557686304) (lf 1335429)) (node (lf 783718705347707014) (lf 113261241024556) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127007486173379) (lf 1022435872064864268) (lf 127007486173379) (lf 127007486173379)) (node (lf 1117020816129425576) (lf 792711602964168718) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476885643) (lf 8926265351) (lf 1153035865627951152) (lf 11476885643)) (node (lf 130303739076749) (lf 927840485727911988) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 1022424877887946778) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722695729) (lf 936831191234035732) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 84022336846697872777953286) (lf 786439) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 837768498751226002) (lf 126457528238156) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5973401623) (lf 1022421581366280248) (lf 5973401623) (lf 5973401623)) (node (lf 14020088513050138345532) (lf 140751984590868) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 18144022421519) (lf 1144050653250650119) (lf 18144022421519) (lf 18144022421519)) (node (lf 4094124077) (lf 963883576398102606) (lf 4094124077) (lf 4094124077)) (node (lf 12913288357932333383710) (lf 936825693675880460) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 3227941) (lf 6936804518712649908250) (lf 3227941) (lf 3227941)))) (node (node (node (lf 565253) (lf 3391845) (lf 8117315080136474017828) (lf 565253)) (node (lf 11342766245) (lf 7600869301964008489006) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 1022425976594284558) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 8559964868217642598414) (lf 2056429) (lf 2056429))) (node (node (lf 81604190059559036492267526) (lf 94566926385196) (lf 8560280143281303289912) (lf 81604190059559036492267526)) (node (lf 34637770711055) (lf 102261024309302) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967695) (lf 124807186710560) (lf 131405666967695) (lf 131405666967695)) (node (lf 111830139851395718072385586) (lf 91262015504404) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825475609) (lf 17046683653) (lf 3825475609) (lf 3825475609)) (node (lf 103366241173668) (lf 125358687682646) (lf 103366241173668) (lf 103366241173668)) (node (lf 12691792317210438467608) (lf 140752723607612) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153061709118554302) (lf 855766396733489174) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 87421577519247) (lf 86867861487646) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638576148527) (lf 117655261102166) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876195) (lf 1153006176397639692) (lf 1876195) (lf 1876195)) (node (lf 3457327) (lf 8117540254620284813338) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598023) (lf 3285391) (lf 6789194543922755797030) (lf 598023)) (node (lf 11611234467) (lf 138550143057966) (lf 11611234467) (lf 11611234467)) (node (lf 13893214411) (lf 124807186710548) (lf 13893214411) (lf 13893214411)) (node (lf 7584194605) (lf 855761998686978062) (lf 7584194605) (lf 7584194605))) (node (node (lf 7600842271574514024582) (lf 1116991671687872519) (lf 1153040264614051902) (lf 7600842271574514024582)) (node (lf 8781442908838841073806) (lf 125351037239350) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192777) (lf 1022420480512458788) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147479) (lf 140748494503956) (lf 8121147479) (lf 8121147479))) (node (node (lf 86871821664394) (lf 1026938371845161046) (lf 86871821664394) (lf 86871821664394)) (node (lf 136901614280873) (lf 16643981408) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332555817037) (lf 1022438074980466758) (lf 53332555817037) (lf 53332555817037)) (node (lf 3178761) (lf 8117396137233185439766) (lf 3178761) (lf 3178761))) (node (node (lf 12013838499) (lf 139648580960286) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044462) (lf 1144050653250650202) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892455) (lf 6494001588452941152268) (lf 1892455) (lf 1892455)) (node (lf 3309881) (lf 990883183660941344) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646737) (lf 3473785) (lf 1153049059096592422) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 102266661453876) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114897932) (lf 1022420479572934678) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211023) (lf 7010591488410552565774) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940557) (lf 1116994971095728186) (lf 1153042464845299792) (lf 14026940557)) (node (lf 97318524526737) (lf 139650460008506) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728707) (lf 1022435873809694758) (lf 1728707) (lf 1728707)) (node (lf 140754200363224) (lf 140749836845076) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 4093911061) (lf 7516979207) (lf 4093911061) (lf 4093911061)) (node (lf 105016045559963) (lf 139654620758136) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510272591) (lf 140754334580840) (lf 6510272591) (lf 6510272591)) (node (lf 3277077) (lf 846761396367786010) (lf 3277077) (lf 3277077))) (node (node (lf 125906229436579) (lf 1026907583170740254) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940561512800755716) (lf 9372063008604333998182) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731273498665) (lf 8560136003903971360780) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227975) (lf 990893079265738784) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90119) (lf 3440973) (lf 972880879511109664) (lf 90119)) (node (lf 8412490009117514285188) (lf 8486529181489698734110) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840344261) (lf 1022401787203895308) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642341) (lf 1153030365653811212) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1138699) (lf 3416479) (lf 1153022671488221232) (lf 1138699)) (node (lf 103915460059301) (lf 12080382004) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849485) (lf 1022438071759241238) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735119) (lf 8117423154432903200782) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 13825515598) (lf 1812111379) (lf 1812111379)) (node (lf 97318457376912) (lf 963872581281824826) (lf 97318457376912) (lf 97318457376912)) (node (lf 14564352197) (lf 1022420481317765168) (lf 14564352197) (lf 14564352197)) (node (lf 1024123) (lf 140750105313300) (lf 1024123) (lf 1024123))) (node (node (lf 4093812749) (lf 1117018059967332357) (lf 4093812749) (lf 4093812749)) (node (lf 105015911276699) (lf 112157702963276) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523620383) (lf 8117206980551277395980) (lf 8523620383) (lf 8523620383)) (node (lf 3227927) (lf 972862187813208090) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3440987) (lf 1044943972181000224) (lf 1204363)) (node (lf 1384489) (lf 11543642156) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 124804099375118) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 5682272792713718054926) (lf 909421) (lf 909421))) (node (node (lf 81000834017446539126980612) (lf 10604306462) (lf 7674692312553558081592) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 1135006070466101300) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 1022435873004388378) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488242360368) (lf 747682203089190932) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7895918115861830975622) (lf 15435874309) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661720085) (lf 117661569302606) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839052823) (lf 1022435875017654328) (lf 5839052823) (lf 5839052823)) (node (lf 139104127525053) (lf 6493947550754970746902) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4228128799) (lf 95668115193886) (lf 4228128799) (lf 4228128799)) (node (lf 8389107765) (lf 1135020364117262414) (lf 8389107765) (lf 8389107765)) (node (lf 6510288977) (lf 8117243009348296425484) (lf 6510288977) (lf 6510288977)) (node (lf 3211559) (lf 7674692296060883664922) (lf 3211559) (lf 3211559)))) (node (node (node (lf 122887) (lf 3408231) (lf 8117360116132747804708) (lf 122887)) (node (lf 12416524453) (lf 102266258800686) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 1130524462279262222) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 6936669404126758780942) (lf 1958091) (lf 1958091))) (node (node (lf 96217938927759) (lf 11677319173) (lf 7674737350748855124028) (lf 96217938927759)) (node (lf 105015240155303) (lf 786486) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781587041621250719886) (lf 124807857881120) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859763) (lf 107756703186964) (lf 1859763) (lf 1859763))) (node (node (lf 14564139161) (lf 112159112429644) (lf 14564139161) (lf 14564139161)) (node (lf 34638307581975) (lf 139652339056726) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885015) (lf 1044959920871243838) (lf 16711885015) (lf 16711885015)) (node (lf 141304291885304) (lf 1044917583901622294) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 104464276209814) (lf 837756399626174494) (lf 104464276209814) (lf 104464276209814)) (node (lf 69823216705567) (lf 1135024762163822678) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731139018789) (lf 846753699786391564) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391797) (lf 747687700647411744) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760605869320014184452) (lf 3482023) (lf 7674674288259443916838) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 927837186790375470) (lf 11745452171) (lf 11745452171)) (node (lf 927853687049044106) (lf 124808529051668) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389500973) (lf 1044913185855111182) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957263) (lf 8926216246) (lf 8560181070686570725444) (lf 5435957263)) (node (lf 26941189365801) (lf 139646433361974) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912858316945) (lf 1044959919126413348) (lf 114912858316945) (lf 114912858316945)) (node (lf 7986667575) (lf 828759092217905172) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214813717) (lf 8926265434) (lf 2214813717) (lf 2214813717)) (node (lf 1116994424494424216) (lf 136354743648356) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8389369947) (lf 1044959922079203408) (lf 8389369947) (lf 8389369947)) (node (lf 3326217) (lf 7674701301061115166742) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 927828391100006430) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 1144040757645852768) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 7674638245168773726220) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506491) (lf 855780690384781344) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286731) (lf 3244369) (lf 936853181466918944) (lf 286731)) (node (lf 1368103) (lf 9371981904228622581790) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 1022413881831981068) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642313) (lf 1153040261258608652) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9597722763) (lf 3539325) (lf 8117423173124600873008) (lf 9597722763)) (node (lf 97318390243469) (lf 136351522422836) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960662733) (lf 137999044313114) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040911055) (lf 8117504219226196017166) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 14362402902) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 1144016568389992506) (lf 3959857203) (lf 3959857203)) (node (lf 14765719762) (lf 1022431476434206768) (lf 14765719762) (lf 14765719762)) (node (lf 2072827) (lf 140750239547412) (lf 2072827) (lf 2072827))) (node (node (lf 10478164998020239933452) (lf 1144039658738401380) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 9224227824150619963546) (lf 1135019264605683788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523571279) (lf 738667307118788620) (lf 8523571279) (lf 8523571279)) (node (lf 3490077) (lf 8117306067439661121562) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3162463) (lf 1044949469739221024) (lf 1597587)) (node (lf 7046766631) (lf 918828889500385324) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 124804099473422) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 6789077437138304417806) (lf 909387) (lf 909387))) (node (node (lf 112711552868493) (lf 86870344859678) (lf 1153024871048380472) (lf 112711552868493)) (node (lf 26941189349415) (lf 8486529193584326639668) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465167) (lf 1044959918455324698) (lf 5436465167) (lf 5436465167)) (node (lf 958547) (lf 855768595756695572) (lf 958547) (lf 958547))) (node (node (lf 1677910037) (lf 917511) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025196665124454420) (lf 126457662455886) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 140752723574840) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139548160517701820) (lf 8117261029244364079126) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 34636696870927) (lf 6862999530218191224862) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021037) (lf 113257214640206) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555800609) (lf 6789095450437302304780) (lf 53332555800609) (lf 53332555800609)) (node (lf 3375405) (lf 1153024869035114522) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1171591) (lf 3211625) (lf 8560118002699601379364) (lf 1171591)) (node (lf 15637881001) (lf 117659421818926) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 124804636262420) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 8559982882616152113166) (lf 2056395) (lf 2056395))) (node (node (lf 113810124955787) (lf 95666437832750) (lf 1153035866433257532) (lf 113810124955787)) (node (lf 105015105904807) (lf 16643981366) (lf 105015105904807) (lf 105015105904807)) (node (lf 1712209) (lf 138003473989664) (lf 1712209) (lf 1712209)) (node (lf 8121131109) (lf 127550328406036) (lf 8121131109) (lf 8121131109))) (node (node (lf 3959644179) (lf 113258758144078) (lf 3959644179) (lf 3959644179)) (node (lf 1515577) (lf 917594) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 1022435875822960708) (lf 16711885001) (lf 16711885001)) (node (lf 3195139) (lf 7674593214670058078230) (lf 3195139) (lf 3195139))) (node (node (lf 6509830175) (lf 10603937822) (lf 6509830175) (lf 6509830175)) (node (lf 69823216607263) (lf 125351037239386) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598678076771388835266596) (lf 936825693675978764) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408183) (lf 936838887815544864) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646727) (lf 3424627) (lf 7674692302657953431590) (lf 1646727)) (node (lf 1417261) (lf 963865984212058158) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 127558583386132) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 7674593210272011567118) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 136347495350279) (lf 1153049061109858372) (lf 3288604689)) (node (lf 62125695672337) (lf 12482986042) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912791199888) (lf 1022418281623388198) (lf 114912791199888) (lf 114912791199888)) (node (lf 13872496543863466164312) (lf 990888681219162132) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812111373) (lf 136348368306266) (lf 1812111373) (lf 1812111373)) (node (lf 94905178124558541550665770) (lf 136354877866086) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389369933) (lf 1044959922616074328) (lf 8389369933) (lf 8389369933)) (node (lf 3162383) (lf 7674737329858134196246) (lf 3162383) (lf 3162383))) (node (node (lf 88253503491431971867082756) (lf 963857188119035934) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 1135032458745348196) (lf 13624729795) (lf 13624729795)) (node (lf 1071984270166999206) (lf 7674674273965792755724) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3547567) (lf 990888681219162144) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 140750239547424) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 11543167020) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848774) (lf 1022424876948422668) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835899593) (lf 675618010907705358) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403045515) (lf 3441023) (lf 1153030368069730352) (lf 10403045515)) (node (lf 130304007577741) (lf 918833286473154612) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 1022420479841370138) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040714415) (lf 693636807732150292) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182836929063844724740) (lf 1106010) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 13690945612) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 140752723509296) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675347548) (lf 990906273405468692) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 18144022454287) (lf 1117019159478976519) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064504365) (lf 1035940071998275660) (lf 33539064504365) (lf 33539064504365)) (node (lf 5839118367) (lf 846753699786293260) (lf 5839118367) (lf 5839118367)) (node (lf 3326241) (lf 6936768489915630878746) (lf 3326241) (lf 3326241)))) (node (node (node (lf 106501) (lf 3490145) (lf 1044956066809085984) (lf 106501)) (node (lf 3825606697) (lf 1035922479812231212) (lf 3825606697) (lf 3825606697)) (node (lf 5436416069) (lf 1022413881966198798) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 7305586271203111387150) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918828891648401540) (lf 918828890909671468) (lf 8560172056890246201400) (lf 918828891648401540)) (node (lf 26941189316623) (lf 9150620987438333214772) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 124805710135328) (lf 114912858300559) (lf 114912858300559)) (node (lf 811091) (lf 1044919782924828692) (lf 811091) (lf 811091))) (node (node (lf 2214797333) (lf 16912449541) (lf 2214797333) (lf 2214797333)) (node (lf 846777897163571364) (lf 139651802185806) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 118211594469526) (lf 1022431477239513148) (lf 118211594469526) (lf 118211594469526)) (node (lf 140754603163886) (lf 792716001010778134) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 2080563215) (lf 810734800788160542) (lf 2080563215) (lf 2080563215)) (node (lf 138551150198956) (lf 117654187360342) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859683) (lf 7969687071156861091852) (lf 1859683) (lf 1859683)) (node (lf 3359023) (lf 8117450182627737239578) (lf 3359023) (lf 3359023)))) (node (node (node (lf 139271) (lf 3391851) (lf 1153035864822644772) (lf 139271)) (node (lf 3959791659) (lf 126455514972206) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 124805710135316) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 792711602964267022) (lf 7584194661) (lf 7584194661))) (node (node (lf 7600770206283894702214) (lf 12080685108) (lf 7969930293024530235454) (lf 7600770206283894702214)) (node (lf 131404458745999) (lf 1035945568885194806) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192783) (lf 1022408385884373028) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852564533) (lf 936838887815544852) (lf 7852564533) (lf 7852564533))) (node (node (lf 102815008776339) (lf 117656670437462) (lf 102815008776339) (lf 102815008776339)) (node (lf 94300641405253634983526424) (lf 15301640288) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6107586587) (lf 140754334285892) (lf 6107586587) (lf 6107586587)) (node (lf 3514795) (lf 1153018271696814102) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 10604118046) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866527) (lf 139646433230938) (lf 140200551866527) (lf 140200551866527)) (node (lf 8707908163813707907236) (lf 140746883858444) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211577) (lf 792724797103849504) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1646725) (lf 3408249) (lf 8117450189224807006246) (lf 1646725)) (node (lf 26941055082509) (lf 1144009971320225838) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 124804636344342) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 7674638246268285353998) (lf 1957999) (lf 1957999))) (node (node (lf 11879456911) (lf 918836587491065914) (lf 8117540284307098763344) (lf 11879456911)) (node (lf 11216124826914795094032) (lf 12483166266) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107619411) (lf 1022425978204897318) (lf 6107619411) (lf 6107619411)) (node (lf 141303956185273) (lf 972878680487821332) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6241345549) (lf 125351037239303) (lf 6241345549) (lf 6241345549)) (node (lf 94905178124557991190806554) (lf 16912449648) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510305359) (lf 140752723869788) (lf 6510305359) (lf 6510305359)) (node (lf 3293455) (lf 1153049058022850582) (lf 3293455) (lf 3293455))) (node (node (lf 95119098552483) (lf 1026907583170691102) (lf 95119098552483) (lf 95119098552483)) (node (lf 1613893) (lf 1135033558256975974) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 7674692288364302270476) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342661) (lf 855785088431357984) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3293529) (lf 990899676335603744) (lf 1138823)) (node (lf 8486285992611741450374) (lf 117659287601196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044291) (lf 1022438071088152588) (lf 127008023044291) (lf 127008023044291)) (node (lf 1049465172316979368) (lf 846754799297921038) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624369291) (lf 125353386082309) (lf 8117540266714912718896) (lf 13624369291)) (node (lf 130304812884109) (lf 9150512901047276126260) (lf 130304812884109) (lf 130304812884109)) (node (lf 8117504253868195217548) (lf 1022425977399590938) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454063665) (lf 972859988789870612) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517438318590189256710) (lf 1106016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 13691125836) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 1022424879901212728) (lf 65426915254343) (lf 65426915254343)) (node (lf 114852565098911132447113276) (lf 1044956066809085972) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 34636831121431) (lf 774706000950558750) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723570860077) (lf 963883577471844430) (lf 68723570860077) (lf 68723570860077)) (node (lf 12913288357932064948254) (lf 990868890009632780) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3260709) (lf 7674674281662374150170) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1155205) (lf 3424613) (lf 6789194542823244169252) (lf 1155205)) (node (lf 11879653543) (lf 7896017207143898185774) (lf 11879653543) (lf 11879653543)) (node (lf 7047094345) (lf 936826794463068174) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 1153003977508569102) (lf 1941707) (lf 1941707))) (node (node (lf 81605370651179753903570950) (lf 94565516541959) (lf 1153042463234687032) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169894) (lf 13690830902) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 113813078204559) (lf 138001326243872) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056419) (lf 96760244731924) (lf 2056419) (lf 2056419))) (node (node (lf 5972959257) (lf 17046741118) (lf 5972959257) (lf 5972959257)) (node (lf 103366442524836) (lf 126458199326806) (lf 103366442524836) (lf 103366442524836)) (node (lf 12691900403601495359512) (lf 140754334220348) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 140204511707326) (lf 882787994900365334) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 105014032031895) (lf 1026907583170396190) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576148511) (lf 1144031961552732246) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892579) (lf 738667307118886924) (lf 1892579) (lf 1892579)) (node (lf 3522863) (lf 1153040262198132762) (lf 3522863) (lf 3522863)))) (node (node (node (lf 204817) (lf 3375473) (lf 6936768496512700645414) (lf 204817)) (node (lf 12550774955) (lf 139649654702126) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 124807320944660) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 882783596853854222) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187857) (lf 1144013270325116980) (lf 8560280146579838173246) (lf 1187857)) (node (lf 8781505959783715651726) (lf 126450683084854) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192721) (lf 1022421580024102948) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147447) (lf 792724797103849492) (lf 8121147447) (lf 8121147447))) (node (node (lf 102265185853586) (lf 1035945570965700694) (lf 102265185853586) (lf 102265185853586)) (node (lf 136901614280857) (lf 16912449632) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725987057755) (lf 1044959921408114758) (lf 68725987057755) (lf 68725987057755)) (node (lf 3211529) (lf 1153022669743390742) (lf 3211529) (lf 3211529))) (node (node (lf 11476983971) (lf 7600977379558972555294) (lf 11476983971) (lf 11476983971)) (node (lf 139650796044446) (lf 1035953265466703968) (lf 139650796044446) (lf 139650796044446)) (node (lf 57731273252903) (lf 8117315066942334484492) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 1044926379994693664) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384601) (lf 3187075) (lf 6936804530807277813808) (lf 1384601)) (node (lf 90673421238057828838834188) (lf 112162266251316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301387) (lf 1022424877619511318) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584210991) (lf 1153022669206519822) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027202705) (lf 1116994970222804999) (lf 1153049061915164752) (lf 14027202705)) (node (lf 797232803100295312) (lf 7600977394952135344186) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728659) (lf 1022438072832983078) (lf 1728659) (lf 1728659)) (node (lf 140754200363192) (lf 855787287454646292) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 6241394709) (lf 138547391594592) (lf 6241394709) (lf 6241394709)) (node (lf 103916399648939) (lf 139654889193596) (lf 103916399648939) (lf 103916399648939)) (node (lf 8523620439) (lf 639588114242846732) (lf 8523620439) (lf 8523620439)) (node (lf 3293461) (lf 855768595756744730) (lf 3293461) (lf 3293461))) (node (node (lf 99517413531813) (lf 1035914782559698974) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758931139) (lf 124805710831654) (lf 13758931139) (lf 13758931139)) (node (lf 66528037642343) (lf 1153024868095590412) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260743) (lf 1044936275599491104) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155655) (lf 3457357) (lf 990895278289027104) (lf 155655)) (node (lf 8412526037914533249156) (lf 9150611968144450551838) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369609413) (lf 124803965255692) (lf 15369609413) (lf 15369609413)) (node (lf 62129454227529) (lf 8117504218126684389388) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1006739467) (lf 3441021) (lf 7969840213335401267248) (lf 1006739467)) (node (lf 95119232770189) (lf 125356405981236) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 1044959918186889238) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 1153025967741452302) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 13825531982) (lf 1812127763) (lf 1812127763)) (node (lf 97318323159184) (lf 102261024571450) (lf 97318323159184) (lf 97318323159184)) (node (lf 14832787653) (lf 1130506872374657072) (lf 14832787653) (lf 14832787653)) (node (lf 1040507) (lf 936853181466918932) (lf 1040507) (lf 1040507))) (node (node (lf 6241296397) (lf 1117018060839911524) (lf 6241296397) (lf 6241296397)) (node (lf 105015911211163) (lf 1135019264605634636) (lf 105015911211163) (lf 105015911211163)) (node (lf 6107619407) (lf 1152999579327774732) (lf 6107619407) (lf 6107619407)) (node (lf 3277079) (lf 990876586591125530) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3473755) (lf 140750776483872) (lf 1335435)) (node (lf 2751782949) (lf 136350985551916) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093574) (lf 1022399588314824718) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 893003) (lf 675618011578810382) (lf 893003) (lf 893003))) (node (node (lf 95117487743115) (lf 927828393717252126) (lf 7969840217733447778360) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 1035926877187604532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 1130522264061280282) (lf 1695823) (lf 1695823)) (node (lf 13577312604388730732592) (lf 792718200033984532) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 963853893275631750) (lf 15436128358) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93089501971846011145191444) (lf 13825163342) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441748167) (lf 972878682836893752) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609606910172) (lf 6936669408524805292054) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 17044242358287) (lf 7600842271570151194654) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107757) (lf 1144027563506221134) (lf 8389107757) (lf 8389107757)) (node (lf 6510288929) (lf 1153003977374351372) (lf 6510288929) (lf 6510288929)) (node (lf 3227943) (lf 7969840201240773361690) (lf 3227943) (lf 3227943)))) (node (node (node (lf 188423) (lf 3424615) (lf 8560081973902582349860) (lf 188423)) (node (lf 15637749925) (lf 837765194645454894) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 1044959917650018318) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 7010456380421731205134) (lf 1958059) (lf 1958059))) (node (node (lf 113810124972175) (lf 11678031918) (lf 1153030368875036732) (lf 113810124972175)) (node (lf 97318524477583) (lf 15301640246) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074416656526) (lf 124808529051680) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1728691) (lf 114354578259988) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 1117004866700378188) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855654) (lf 786522) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384921) (lf 140752723623998) (lf 14564384921) (lf 14564384921)) (node (lf 17249059068) (lf 140747554947094) (lf 17249059068) (lf 17249059068))) (node (node (lf 104464276209806) (lf 112160789856286) (lf 104464276209806) (lf 104464276209806)) (node (lf 34638307647519) (lf 1144031961552781398) (lf 34638307647519) (lf 34638307647519)) (node (lf 107598678076773038304280644) (lf 855760899175350284) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424565) (lf 792723697592205344) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187975) (lf 3506545) (lf 8117396146029278461990) (lf 1187975)) (node (lf 12550758563) (lf 927837187193028654) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 124809065988116) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 140747018076174) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731789) (lf 8926265398) (lf 1153030369411907652) (lf 2214731789)) (node (lf 26941189365777) (lf 112162668904506) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912791199944) (lf 140752723410980) (lf 114912791199944) (lf 114912791199944)) (node (lf 2039929) (lf 846773490995822612) (lf 2039929) (lf 2039929))) (node (node (lf 2214813709) (lf 125353251864666) (lf 2214813709) (lf 2214813709)) (node (lf 136351858360472) (lf 138553766936676) (lf 136351858360472) (lf 136351858360472)) (node (lf 68725987057741) (lf 140751447810128) (lf 68725987057741) (lf 68725987057741)) (node (lf 3178765) (lf 8117423158830949711894) (lf 3178765) (lf 3178765))) (node (node (lf 55528894275619) (lf 927828392173748254) (lf 55528894275619) (lf 55528894275619)) (node (lf 5570601027) (lf 9150621013826612281444) (lf 5570601027) (lf 5570601027)) (node (lf 128108608413863) (lf 8117360102938608271372) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522875) (lf 891809487940616224) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3260753) (lf 972881979022753824) (lf 548875)) (node (lf 56628540203047) (lf 9372062969021915398174) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 1022418279878557708) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642281) (lf 8560280119092047478796) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 3359103) (lf 1153025970023153712) (lf 10403029131)) (node (lf 130304007577765) (lf 138550545711156) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301325) (lf 1022407285701640218) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911023) (lf 1153035863346249742) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 737285) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 1144016568390123578) (lf 3959873587) (lf 3959873587)) (node (lf 14497235140) (lf 1022435874480783408) (lf 14497235140) (lf 14497235140)) (node (lf 2089211) (lf 936856480001851412) (lf 2089211) (lf 2089211))) (node (node (lf 10478164998020239884300) (lf 126451354222597) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 9224218816401005428890) (lf 8486529206778466173004) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6107553823) (lf 747674506507747340) (lf 6107553823) (lf 6107553823)) (node (lf 3178785) (lf 7674593216869081333786) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3277151) (lf 140751447654432) (lf 1597603)) (node (lf 3288670245) (lf 927836087681400876) (lf 3288670245) (lf 3288670245)) (node (lf 5436416071) (lf 137998239006734) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 6936651389728249266190) (lf 909355) (lf 909355))) (node (node (lf 774698310208405636) (lf 837764097616855084) (lf 7674701319752812838968) (lf 774698310208405636)) (node (lf 34637904994347) (lf 1026919678603984948) (lf 34637904994347) (lf 34637904994347)) (node (lf 5302181903) (lf 140752723329050) (lf 5302181903) (lf 5302181903)) (node (lf 958515) (lf 891797393312530452) (lf 958515) (lf 958515))) (node (node (lf 2214797335) (lf 16643981317) (lf 2214797335) (lf 2214797335)) (node (lf 103916265447603) (lf 13825343566) (lf 103916265447603) (lf 103916265447603)) (node (lf 118761685926086) (lf 1022421581634715708) (lf 118761685926086) (lf 118761685926086)) (node (lf 2089087) (lf 8559982887014198624278) (lf 2089087) (lf 2089087))) (node (node (lf 2080595983) (lf 98966650126366) (lf 2080595983) (lf 2080595983)) (node (lf 139100905971885) (lf 1135020364117311566) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555735073) (lf 6936669403027247153164) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391789) (lf 8117423161029972967450) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1237127) (lf 3260777) (lf 7674692301558441803812) (lf 1237127)) (node (lf 8560118009301034123428) (lf 11677679662) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564335817) (lf 124804904730644) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 1153006176531857422) (lf 1663147) (lf 1663147))) (node (node (lf 113811198697611) (lf 95666437881902) (lf 1153040264479834172) (lf 113811198697611)) (node (lf 96218744414351) (lf 16912449590) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412365) (lf 127558583386144) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131061) (lf 17180131348) (lf 8121131061) (lf 8121131061))) (node (node (lf 3959644171) (lf 1026933971449659397) (lf 3959644171) (lf 3959644171)) (node (lf 66524279136309) (lf 16643981402) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711884953) (lf 1022438074846249028) (lf 16711884953) (lf 16711884953)) (node (lf 3293443) (lf 8117315072439892623382) (lf 3293443) (lf 3293443))) (node (node (lf 6509830169) (lf 10603986974) (lf 6509830169) (lf 6509830169)) (node (lf 11732696719070832541726) (lf 126450683084890) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 128108474179749) (lf 972854491231813644) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424567) (lf 990882084149297184) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1187973) (lf 3539315) (lf 1153024869840420902) (lf 1187973)) (node (lf 26941055131685) (lf 95663954804782) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132727140365) (lf 17181728788) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484301) (lf 8117315068041846112270) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436088337) (lf 12482723845) (lf 8560226107782356140102) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 12483035194) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912791167120) (lf 1022420480646676518) (lf 114912791167120) (lf 114912791167120)) (node (lf 13872496543863466164280) (lf 140749299908628) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4093861909) (lf 138547391594586) (lf 4093861909) (lf 4093861909)) (node (lf 94905178124558541550665754) (lf 138553901154406) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353229) (lf 140752723837016) (lf 16980353229) (lf 16980353229)) (node (lf 3211535) (lf 8117504223624242528278) (lf 3211535) (lf 3211535))) (node (node (lf 88255274378863047984037892) (lf 9150548917749667250206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 1144039658134306916) (lf 14161600707) (lf 14161600707)) (node (lf 1044962122311188646) (lf 8117396131735627300876) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3195205) (lf 1044931877552914464) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 891820483057057824) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 102266124582956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118211393167559) (lf 1022425976460066828) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835899561) (lf 693632409685622798) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476787339) (lf 3473791) (lf 7969930285327948841008) (lf 11476787339)) (node (lf 103915460010125) (lf 8412634130898297126964) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 1130506870898262042) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712428351662) (lf 82465519747092) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1237015) (lf 786437) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 13690994764) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587159) (lf 140754334122032) (lf 48934106587159) (lf 48934106587159)) (node (lf 14020088513050675347516) (lf 1044949469739221012) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 34636831121435) (lf 1135033558861054054) (lf 34636831121435) (lf 34636831121435)) (node (lf 4094124085) (lf 9150621000632472748108) (lf 4094124085) (lf 4094124085)) (node (lf 8523538463) (lf 855760899175251980) (lf 8523538463) (lf 8523538463)) (node (lf 3178789) (lf 8117360110635189665818) (lf 3178789) (lf 3178789)))) (node (node (node (lf 172037) (lf 3514795) (lf 140752253059104) (lf 172037)) (node (lf 7046832169) (lf 9150620983040286703660) (lf 7046832169) (lf 7046832169)) (node (lf 5973286981) (lf 1022418280012775438) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 7969669057857863204878) (lf 1958125) (lf 1958125))) (node (node (lf 1171471) (lf 94566926254124) (lf 1153035866164822072) (lf 1171471)) (node (lf 34637904994319) (lf 1116991671688364084) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967751) (lf 124806381305888) (lf 131405666967751) (lf 131405666967751)) (node (lf 811059) (lf 140747823333396) (lf 811059) (lf 811059))) (node (node (lf 3825410069) (lf 16912523388) (lf 3825410069) (lf 3825410069)) (node (lf 103366442524850) (lf 14362034262) (lf 103366442524850) (lf 103366442524850)) (node (lf 1777753) (lf 1022438074309378108) (lf 1777753) (lf 1777753)) (node (lf 1153061709118554302) (lf 828744798566613014) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 4228112407) (lf 9371756724247253647390) (lf 4228112407) (lf 4228112407)) (node (lf 138551150149804) (lf 1026938369496268886) (lf 138551150149804) (lf 138551150149804)) (node (lf 827491) (lf 8117261023746805940236) (lf 827491) (lf 827491)) (node (lf 3408175) (lf 8117504225823265783834) (lf 3408175) (lf 3408175)))) (node (node (node (lf 204807) (lf 3457387) (lf 1153042461892509732) (lf 204807)) (node (lf 3959808043) (lf 11677859886) (lf 3959808043) (lf 3959808043)) (node (lf 5302231115) (lf 124806381305876) (lf 5302231115) (lf 5302231115)) (node (lf 8389533805) (lf 828740400520101902) (lf 8389533805) (lf 8389533805))) (node (node (lf 7600842263877932630150) (lf 12080701492) (lf 8117504245614475083838) (lf 7600842263877932630150)) (node (lf 7010555477762724118670) (lf 6443188278) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418185) (lf 1022413883442593828) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523817079) (lf 990882084149297172) (lf 8523817079) (lf 8523817079))) (node (node (lf 102815008776331) (lf 117656804655190) (lf 102815008776331) (lf 102815008776331)) (node (lf 11511308765289750265880) (lf 15435874400) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584816600607743361050) (lf 1022431477910601798) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3547567) (lf 7010591492808599076886) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 136350046027806) (lf 11208532131) (lf 11208532131)) (node (lf 140200551768223) (lf 1144039658134208602) (lf 140200551768223) (lf 140200551768223)) (node (lf 1044961022799544484) (lf 6493992581253686394892) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3227961) (lf 828753594659684384) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1253521) (lf 3424633) (lf 8117504232420335550502) (lf 1253521)) (node (lf 33538124849165) (lf 837768490630168628) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 1022413882503069718) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211047) (lf 8117360104038119899150) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940559) (lf 1026922978548154426) (lf 1153040265822011472) (lf 14026940559)) (node (lf 11216124826914660876304) (lf 136351925076026) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107586627) (lf 936839988602601510) (lf 6107586627) (lf 6107586627)) (node (lf 141303956054201) (lf 990893079265738772) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6241624091) (lf 126450683084807) (lf 6241624091) (lf 6241624091)) (node (lf 105016045559987) (lf 17046683760) (lf 105016045559987) (lf 105016045559987)) (node (lf 8523620443) (lf 140754334482524) (lf 8523620443) (lf 8523620443)) (node (lf 3326223) (lf 792718200034033690) (lf 3326223) (lf 3326223))) (node (node (lf 99517413499043) (lf 86868935524382) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953832472922519257092) (lf 1144040757645934694) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500755045) (lf 7969840193544191967244) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162439) (lf 936849882931986464) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3342681) (lf 1044942872669356064) (lf 1204359)) (node (lf 1035920284480454790) (lf 11543461932) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023109831) (lf 1044959917515800588) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150634525732254580904) (lf 936826793187508238) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7453250302387237781643) (lf 126452897726469) (lf 1153040263674527792) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 963869282344288308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 936833391532834842) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992464) (lf 990874387567788052) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118208171548823) (lf 15301640197) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538930286629) (lf 136353133035596) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 1022425979412856888) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304224653533) (lf 140752253059092) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2214846487) (lf 94568603549726) (lf 2214846487) (lf 2214846487)) (node (lf 8389107771) (lf 9371909873022863589454) (lf 8389107771) (lf 8389107771)) (node (lf 6510321753) (lf 1044912086343385100) (lf 6510321753) (lf 6510321753)) (node (lf 3309861) (lf 8117396139432208695322) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1351813) (lf 3457381) (lf 6936768495413189017636) (lf 1351813)) (node (lf 12416524455) (lf 810743596478529582) (lf 12416524455) (lf 12416524455)) (node (lf 7047159881) (lf 1022431474152505358) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 693632410088325134) (lf 1941675) (lf 1941675))) (node (node (lf 81605370723237347941498886) (lf 1116987274514333740) (lf 7674701321951836094524) (lf 81605370723237347941498886)) (node (lf 91277957943849737030778894) (lf 13825065014) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405532684431) (lf 124807320944672) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056403) (lf 101158828113940) (lf 2056403) (lf 2056403))) (node (node (lf 5973155865) (lf 17046683655) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930791) (lf 14362214486) (lf 34638441930791) (lf 34638441930791)) (node (lf 103972048137830297584074776) (lf 1022424880303865918) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141304359002361) (lf 936831191234117654) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 105014032031887) (lf 1035914782559354910) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705591) (lf 1026938369496318038) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 747674506507845644) (lf 1859779) (lf 1859779)) (node (lf 3211569) (lf 8560280126788628873242) (lf 3211569) (lf 3211569)))) (node (node (node (lf 335889) (lf 3408241) (lf 8117360117232259432486) (lf 335889)) (node (lf 11611234443) (lf 7600977388355065577518) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 124807723646996) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 936826793187606542) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973581) (lf 102263507337270) (lf 1153042463637340222) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 138546787385398) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553310987325458780586000) (lf 1022424878559035428) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 936839987327189012) (lf 8523800679) (lf 8523800679))) (node (node (lf 102265185853578) (lf 1035945571099918422) (lf 102265185853578) (lf 102265185853578)) (node (lf 101716906541208) (lf 17046683744) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510321755) (lf 140752723689542) (lf 6510321755) (lf 6510321755)) (node (lf 3227913) (lf 7674692293861860409366) (lf 3227913) (lf 3227913))) (node (node (lf 12013854883) (lf 918821191845249054) (lf 12013854883) (lf 12013854883)) (node (lf 1144019321196232862) (lf 125351842578528) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108203214782563847118798918) (lf 6789194529629104635916) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391803) (lf 140748628738080) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646745) (lf 3219847) (lf 7231952435987167510576) (lf 1646745)) (node (lf 97318390292645) (lf 113261777895476) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 1022425977131155478) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 7674692289463813898254) (lf 8523735143) (lf 8523735143))) (node (node (lf 936845489248256140) (lf 13690830853) (lf 1153042465382170712) (lf 936845489248256140)) (node (lf 97318457409704) (lf 918836585008037946) (lf 97318457409704) (lf 97318457409704)) (node (lf 14430134467) (lf 1044959919260631078) (lf 14430134467) (lf 14430134467)) (node (lf 140754200232120) (lf 936852081955274772) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 4093911053) (lf 1035953267547095140) (lf 4093911053) (lf 4093911053)) (node (lf 103916399648923) (lf 8412643151291691417676) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510272543) (lf 639588115048153100) (lf 6510272543) (lf 6510272543)) (node (lf 3326229) (lf 882790193923620890) (lf 3326229) (lf 3326229))) (node (node (lf 125905692598437) (lf 86868935573534) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840311491) (lf 1022395190134030348) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243913) (lf 8117423153333391573004) (lf 62129454243913) (lf 62129454243913)) (node (lf 3342663) (lf 140749836845088) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p33460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x192c10382a2a49f3e640b38de8a49b3bec0b28fa0a497151437f5249a03a17147e751fd8052118c8fe524789f2143a6ffcdff1e1205e4808524582ca05e46db52438286050437f52418df61bf40a2835ea47f116c263402180d60084103523d9b8e3b0c0c39010a47738fc6bf816d1c3148e67c38f43034e398a8ecc01d003e056a41fc9d9039a2d723f3c7e70fda20fa8e5c70523951f762dc86830dc61f72441c5b323b2220a3eec20f0bc11ace38286b286af04dc1ab47598eb21f723dcc7b9057948de368865d0e2f1c1438b47b190ca1ec291ac16d191548ce01f8c5b19b60c8c68c5231807e4472917cf771d7a05b46e047198e0a1c62886c257221948b61408650a4573b3c8becdd502da3e2a359c71722fa1aca405c865101548a69138dc502da3dea913c16502f236ba762c03d00823b146e4816d1efd472e8e587dca44b128c48045278a4e1b22609cc5d182605e465f522386361b22910c70b04ae0eec1b6483f913246da3e4c329107e21943e4521f8f761f8a90ec22719fd486e2a2852ea433219441f43df8e1e1c4416483dea42f27041e58ab8a42b19fc2ef475f90e21d7c032521389c247a68f48064a3df01948f781eca4231b4432e85b706720cdc0f283930b921c5c907c83d10f2221a906c52b0391482e40a878190fa1e02435c88510d61aea904c0650ebe21c43e082f4a3f347e43c2477990fe1de23bac7c310621dd2903c10302392e7e90385730aea15dc5cf5207a40e2ec42c38bc6a40f16242c68b9aa40b2e842c98bb4a4072ef42bd8ba6973315f42c08b98a4032d7c5a385891671450e3879142a3ff050c09151fd884a132a8fdc8950f9f21e43e7486d90f221b435d47c5865222143e2481990e220623b6c87d0ed947e64388790a3ef21243f1476990fe1da28fac44f0df52ede2bb8bb6a3e7153c37f51f180ca07bc8f7c7990eb91f363ef87cca3db15043b0c0650ec2206a8f4d1e90ebd47ae40c91e990e220324c6c04d05c11e6e438879a9317262c4c68082a3cf03dc04151e5828a020a0afc5450a6105760af802502b9478e18c831723551cde38786930e6d465e3f387ed1055214e31a869f232e214a8c1c0fd010544a638581510ac644a2447c7ed0fcd1f463e8884990ca2122398c70b077e460a359c88f0fba1c1c39886b306d947862768880a3bf0b8c16c51dd81fa13c48edc081060d47664428832a3af09dc6f151d581ea03528e9c16b02fa3ab28e8c44d0105473e3b080648faf21c43eb51cd848e18823edc8310fb51d663ac87ac90af215c31a47538ea6220a8e5c75911021c5a8e4c2630ca1471e06884c6a38b101c24d51c38d8e143241ac71107a61a4c39e4821912220823aac75510694706084815aa37f042409551bd89f613f401843038e220f5439e42ff860601e417f51bb8d0e1c1c37083c90e6146e62318461006146de38386df0cfe1cc22f1c5b90bc546d62de868d083e17c28d9c45b23291cde1e98736a363090411d85d2a35f16f42e0821ca35b1d644298634a20f16ec883912d0482174a414c7551051208e4428822a357117c22e8030a35300b40ad51a78d920fc604e83f1022200c28d2c3ad0ce20a828d1c2c5060946862fa85e0a33f211c44a519d8b7e1704018480790ca201a8cdc6a12333220c442885e8f6b196c8c386a10f6a465e448885ca32b19cc8ad51938e0e1cc28c8c5bb0cd2174a700d0151e1a05e4700518f83be088a8c6c0d104c60f4416e518b8b7619b48ad47bda2fa223a3abc7570f791ee63dc884790f2211a8c4c2570579461e12982e905790d8e1b18634a30b03e41825183861e0db28c0c257061e0dd28bfc82122fb224444047bb90ca1eea8bdc21b0d1e087a1abc35722f301943ec876190b61d828bbc3e9084545d601f823b03ae081a057c03d052202ba8b9c311071145c6363852ea2df45bc7f082391fdd45be11a82371ff945b621f843b205945ae2f38447229917a62de85e90ca145a60eb8204a2cf014c1f6845b084145962dd85bf0811458e11e823b054145768ae901f086a40b280bd017085e10b480c5017a04610d480b5161998a10bc663515fa2be4094216901ea2bf10cc21c9016a2bb10f421c9018a2b71c4412e8650a2b305142299150a2af1a348aac45b0ca13f167e28fdd044e3f427e2c22d04663f128a6c0512299454e11b82331f8d4546028823f0105453e1ec869307b900060068001046207b2897d12f05dd453610f802f0849452e02984470105452681c869d205d451e1488306a28b04440ad51438e220f728a0c5bd227f1c3c364513d852e44c289dc33b06bd44e689880b10ce60a8289bc37b02b144d637a836700fe1882899c4510dea1882898c03d015d44be3df879990fe1e62896c23b00a2075c10f512b80a208f41104005801e00140008065081e1d6c3fbc87d0fed44a61b986b90aad449e38686690e5144962288082a2471a5426544ed91221f72273c4e700f613b2890c4190061447e12c80d105b9443e333910ea23b0c4419d511b838a0b240e145d18b76174288cc3ff0061445e10091158b76101c2ec51138da619941d18716a223224c3efc8850fbd443e051827ca21b0c341b6510b86c23ffa42ac44d0c410d8e442885486c30d8c03e8360a2130c3c1b95107862e087a882c891111d186e03b807d060d186630c80810c35) (ReplayFast.packedGroup 6 0xeb4394532d82120492995c6710e514ca6346841f0bd54c9e2298622a64b07ac36a85c8a6470e6443b5321a5f61ca298fc25905494c7612c82dca63709643284a2d8cc628b298cc24306094c5e1bf86c8a62b49741c7531388b64b3634692cca6230234018530f8cca1c52957c6d3255d4c3610085d2945b199451647d18fa20d1a985c5b90dc621b2984c5f30bd94c1e09591bf02160e2a982c75f0ee14c0e3659272a603193c15252ff861e0dba97ec14302514bee31b873aa5f301ec20451a78e66469c8ad52f789f2143297ac07709e14bce0a4836ea5e30c4419b52ef86f60572976c2990ca14bae100866d0bb14ba612a8370a5cf1a5432852e586f60f72971c25d07114b8618886c8a5bf224c3a98714a5bb19743688714a5b7025c06d52d984ba45ca96bc26725ab09a48de52d3812244c2968c1f705414b3e3c6818ca59b107c26052cb8c2649ba964c68b0e694b1e3f6880ca58b009c18d52c38c2617ac2f786370d1e4afe8d892bf04351ef63de8716a583076c10152bf83ae174a95ec3e908414aee38b91e106dd4ae6345844508a617aa95bc68b0be217ac95ac2410c45030e13280c305b94ace091802501b54ac6120821aa55f0e9438e52ad87ee1fac03252ab8cd21c9a954c445088e1bea953c83710e5101633584050ba14a9613182e0a5470d3419a52a18cd2174294fc09501a54a7637e84530dfd4a6e3a98874a53305040915297849a187294ac6cd0bee1bba949c24d0c414a46323838ca51f09241af528d85ba0b7c130821ea5171f0c3ae52898636009c0ac5287812a036a942d03920661bac7ff528384020cd2940c4070a1549fe3c08750a38b19ac8e2527d8cde1c9a8eac09523a949ee04a80d4a4f304240ac52778d261cd293ac6930e7549ce2b392718cc61c52937c66b080e1742935d1e106e149a607b80d8a4a319bc2b78726a48b399c0ce8e3ca44f092c30e52158212048a908c75d0f860bda903c5330a5e140409151fd8a721bb28c3c25706e946061258620a28f1a4439a513981ea0362261c645098544de1f48424a26b012c93551298e0a4842886c04d24d144262dd9250a20f00748fe489188b244a23dac2e90f69221601e913890ff092489a487d82fa491243cc17b244d21de385910c90e3011c903486f8b724852434c051220d21960a0835e90c719f48c3485b8776460242cc08f226d215e0479144909f03e48a343718e160dc22e3c5b70b8d177e2dc85de83df00e40f741f1807207c20f6c03903d90fe601d83f887ef00ec1fb40a5806a029208ec0470239046e023811a822b00dc08a40bb808a02ea05fc045017d02f602280bc8183011406042138092084a10ac04904290846024821087f700ec1fd41f3807207ca10bc049042d210e38591088823012c20844138096104a207c04b081d105602584148bc316e42f047af910a1eba401c885100520ee442883a8ec722443b148379122210a3e5c8910f951ea642d87a88f3b216c3ce480f90b6213a3b9c85b0ee51ff642d880e8ff7216c3fe47f190e21fc23d3c8710f4d1e1643887848fdb21c43fd47d38fda1f4a3d9c7ed0f65202641b88088f1b20dc3c6485190ca215a41ec86510c520c643c88768f8f21e43e347f590f220f23f5c7eb0fe9207e3f5881e90271fac40947ff8fd61ffa416c83110a11fa641887e88f8720c43e147ab90621eaa3cfc8310f3d1d3643f874c8fdf21fc3f747a390fa20b23b2c87d0f451aee43786ba8ec721a435d463590b218d2032c76500c91d763b180648eb71d7403247518eb6019200ac75100291d3e3a780148e9b1d3400a51a18cee16e48d0436d8e160db21bac70b06e90dbe385836e86e71c2c1b947158e0a1c5238ec7050e391c6e382871a8aaf1c242ab45c98b6e17222e5c5b70b9517362db85cca4af014c92b5255809a49528ffc04f23fd475602691d4a31f01448c7517b80a245ea057c0f9015d46c62dd91b0a2ef014c8bb51a584ba46928c6c695231946fe02791bea2e71c448b95169847645a28b5c24122d544ce1269132a4db023c89e421b80a2086a10ec0510439087e028821e84470144111442580a61092214c0530851108e02984228843014c210442780a6109a39cc70f0e711cee387873a8e6b1c3c39a473d8e1e1cf2110c0510441081601f820487231c441c8472b8e1a1caa059c03d016502c601e80b083c717040f143f38b7e0fca06bc04d01ad036e02680da8be316f42f84125809e0492093c04f024d04ae027812a8253013c09440d9809a0362069c04d01a5035602680d4816b00f405a4123809e048a2e9c5bb0ba5175e2dd85d68bdf16f42f745ed8b7a17b22f5c5bd0bd5080e01f8202841700fc1054207807e081a104c03f04111026020840887131c441c4438b8e220e2a1c6c71107190e3e388838ea2271c1488945d58b7617522ecc5bb0bb11cb6386872c8e531c3439447278e1a1c9a92cc04d24b1008601f8020a35f01448d7516580824592935c0f1085e484a934c0d3012e499e04c8650a0f741ec34e9078a4cb3a4c0ca8fc2a4c72dd452d82e91451498621285bf07de1b2292fcda31d2e05b4791525b8d92044c92d525d8c9609a413386c909ff13fc2808030a4b7192c324809f2339496607b84b524a9495e1f68422a4ab026406a5253809a014416d42798cc207ac13c52518b82)) (q (ReplayFast.packedGroup 6 0x16f403f807d0c39203e5af8b5b0c821cfc39a476188a214f607e84ee8a5b19e436b919286cb16242bb8b0480b72c0c2be8b06800f011c0038e3c80b31d8429d40578ff6206a003cc4b1892012c0248e8b1ce214b42f380070df61bf429593e2800f3124625804b1d16043400387031d21001e02b85c3000e012473883651cfa3124625804b1d1614b408685e71d26176c02d80590dd61844407881b0a7a45ac0934057800e012473883651cfa012c745852d0bce3a4c8ba8e69102e015c74848db83be0c6a40bcc491896012c745810d0e051dfe8ba94430a7f19b42e8452d809239c40258e8b1896312429f821f0056077c296914d024d015e37580568e07050c9c3453f809239c48968e6900963a2c040807d0a7e3a442958425005a049a29fc0491ce208fc73e82411d26001c29b86eb0e06015e46d83231c45001e0248e7100963a2c08b8c4b18921dfc003852b0a5a3a4418481df0622015c10f8223048208fc93b8e931cfa1bac47688fd1336265437083bf069647ec8db405780963a2c003852b0a7e399a003c0491ce2012c7458007288a05040a1914d1cfa3a442f386eb1d25001e18e800700ae51148b58e23102e1de408a5445989631249f0516b80ae016c0a18e671d22169c2a0477f863a0124738804b1d16001c02b8c4b18921b9c71181150efe207c29e916b27c205040a187028a7b012c745805700b61454295853d1d21254627e81268a5b14b436449338dd624ca29fc04b1d163124625852d0d92145474885a7009239c420f85e7288a4b24749853f0dd639f41b2832f1d0605ec711453f80aa015c02d899b0a7e254440c859928931e440e9514d80fe01f48a65447847e087aa22c5e70df5510e0eb8202a88303e4898543f847a092c2f7543d862e099c1c4543b8be24ac42f554398bb2091c2e84a5f89b2135452f54378ce60a9a9fdc6cd27f550d607c80fd093d50ce3709192a86316f4a15542f8a1e1254286542d87561ca2a15c4f90d9145fe8bf8556a8531a4418154278db6157429c94258e2a4a6c37654238bbe1bb420585370a5d508620f9329282e14d42f891ff0482507e015821aa78308cc9e0541d828204a2a0dc889107a1a7aa0cc0770245505e20f852ea82b17cc34f54138c0a1bb2a08c56f0e59455e2de91569133223c44c9192a7f34fe4376540f8dda4a9c2ef540d862a0ceaa05d1930c5e0db2a04c6ef10622182420d1ad0f5920264048840a80f184c38052d58d8e4f4496a838ea80b225c44a92a3a43220c42e486ef03ca4a8aa01d3f714a1500641d885ea7ff18142e493f90ddd4ff627c8550a7f718142e353f9907621d29fbc577149d4fd615482a503ee097c01853f38ad60e7c38d53f18bea171a9f7c6d307321c5a9f6c56b0e35445e3399116a7d7101c288530d8cda4c329f4c7dd041e4f9e42587d306954f9627384f101ee132a9f1c14127c3049c086c10d02161b229efc08d01e644c4058937701a64f7622d869527554f6e3ff8776a7b31a3c16c53d7a7961d429eac1030229129631b8645093d1276252863d09394f4e24c84850ca14f4618b8267071d4f3e2ee8212a79b19b42e94365828208fc1b253cb8f021d9408d821103220aac06953c98c7e193c25053c788a213c29e2c7690fde02941fd826d0b86082a9c2c453270913263ff878a8987130c26453c38d161cf2178c75d0f860bc29e0c049007207548f882130eca1e5c3a8860703dd4efe310937b80fa15424d4c08726f602ea4d3c9a70b06269c2bd89a8a77b1144227808100fe1bec1b353bb81fa13c29dcc0770aa14ede24784f0a76b03ec27753b3a73213c299bc07d266d298e08d80110421269e531857f134d4ec61248304a47f1a4491f53af8d260f5c39d53ad8c6e191425053ab8ce64c6a532d3ab0ae615ec53253ab94d615d453151f1807217fc2fa91f0a753020403c84eea74f17d41fc53a5821247fa9b5c65726d54e8e219875ea74303f4277939f81020c129cec63d0c9e0a829cdc6710e594e6623f84910ca14e5e12684530df2188a9cac5050d914e4e087808f27230dfc0b0538f821e1b229c6c4b909dd4e2e0ed8206a71308ec10d45cf8b9e188a9c3c52b024d4e1637c8620a70701e430e537ba6f60292417c773105d4e0604780b0a6ff026c0ad537d842a1d943cb537b8ed21dba9bcc087017d4dde04680f301a94dd635886b726e7464c9b8d11106d94dbe04880fb0161448627f919f0a5e0484890536d8486081a9b5d19b0e294d168dc9344a6d3066c0979361020e1dc43c2811ca3a301048e84c61806e00ec630536787b603441ee50c9a19216a48025365a37a143a5e6c57d0b122f323b1c76310e54d8e07180e11fd14d8604580bca6bf03bc0728e54a6bb10ec6b2535b85920f8267dcd5919f617746b6535981ea0b241ef910ca60b4c14060535780fe02041b3535180f24d429aac14106cd467e27f853090df1b7c8db919f10dd4d4e0898030a6a301dc1b3534f80fe0d9a89bc441226d4d360ea81ec97970a341024bbf872e0e8450b4bb797962edc5df534b859203d417e44cf963a133c597534984ba0e329a3c7790f054d163468650a687023c0ad5341834e396a99fc3ab06221ca431f838ea67b0c8c6e1533b8466473a99cc6cb0e314cde03b8304a66b116423c5333a39e206c29e525da4ba0e22998c671265f) (ReplayFast.packedGroup 6 0x534396864b289e0a92689d4551a2608a467f5455846e08b4675545382f634e2432c04910ca33faa28cd3502f63192a27c6410c92131c079808d0ade02c2a26d44b19921694663544b8b52169c6b0544598ce16c463251358f0e04725d9c4a9006e16f45d98cb519d604d489a53b78b7a31b46328c5718aa1a746318bb3895217745d953879986059464d52a9998e0594650528b80f201dc1b4520580fe02041b44d478d3a34425efc5f516e52ade2fa8b6c829f17d455b414d9a8e0ebc0a78bdf029a333c83d8b03150905360a7814d23f716ec2de91fa97bf053c2de8b571a8e0ebc0a686e7240a333c0a785bb17bd48162dd85bd049a187c03f8368989716ec2e08c4aa3f72f7c5ee860517c52f7e2fb85fd17bd351e8fd814f029a16ec2de8b5516ae17dc6a388fca3f705343738e90a3eb0d3c5624a998936266e01280b083a3324c6478323189d053e0a686e70b7616f430c81d1029a1b9c1d7899b1532333c1b08ccb12ea0a5c2b48b030d86053c2458510a2d717146614a9993362a640a65109825e047254cca990b4635ca4cdc1d12212113c33883af133645aa8f9c14506d147c6025804718fd46de0769210a21307448848449124545ae2b784f0a2131b0c49191650ade1432748c5bb0b7a18626a3c7231af134b60a085fa99af32e42d68d288bf71b0c29841d1829a074437385bd0b76186454c8d7883a31c8c2fd81d095332a642dd85bd16d617dc5b14a998b7616f42fe860516c12a5e06384c692f707344ea48d78b7a170410f45fb8b52168c6b141d199961684663414f8b7616f454c85f7152d05360a6814f0e4617ec0e8897b075a235c01e8d46954f18cc2ab48d7829e0ebc39185fb154e074460e8cd718de3a4469688d723e6020a748c671029a053c3918aa7075e17ec0e88c1d19ae31bc83d864b04963a441518cd102ca34b4545925114fa02c426c808f194141ee2dd85c1048e081a696c5bb0b7a18741238ce7064634b2748c64b0b7616f430e9227276e35be12382a299af1be4491c6c30a1d074633885fb029e1c8c553814d0c9616ec2de826d0dfa1bec66b808100d601cc112823f0492091460e8e7d276e33446738d531af217144918b6316c2073c0e891f103aa41ec6754d4791e2006400b816112220544687cc8b189e05e46024cd78bf6053c39183af24812a9e0a78723154e334260ed25122c92a9e0a6814f0e4619c41d7899b0b5235a24cdc06f00f203ec07e910892f73a44229880f9ade35a42d88cd08dab121c22484088bf7053c39185bb0b7a18645b68b6516e617d46bc41e7868631d20a7c1e7029d17e622793b909dd053e2de85bb0c322db45b28b730bea053a0f3c6710e4e1cfc0a683ad075e079a2dac0650fd60fea186c44901f6122c27841e78d8616ec2de81e716d22dc42da8b7683cf16ec2de81e716d624b44948b63061a053c2fc85fb0daa157c5a647e791261f7c1b746d584da332c0e781d124223444148897483cf1b0c2dd85bd03ce2bc457985b58bea053c1f3c6f30a19079e0f3830d8de607a20f3c14f03ce25d20f4c6c30a19079e1c985bb0b7a09b414881e7123e248c5438b610bfe18040f48ccb1a22073c0e8875f0f820bbc1e187e710ed07a62dd855f1691079e2fa85bd0aee2d2a0a6c3ad075e0e4c2dd85bd04da2d6c40781e90e462d545ab8aef16b217d44ba8291029a053e47e8cce829b2d6454286c30b7616f4379814d12f618720a6c5bd16ae16ec5aa891b122e190432585b5044a09040a683b907860b64528414d8bea195433f86df0daa0c3438391b7112e22544499219107a21b43ef85c70b921a7c35083e710ee0dbc0f380f105de053c0a6874d0f7d25ee226850a92ef25dc0be8181180125d64ba8ccb12ef30740bc8c6892eb25d4603817d180125d60c0818718a121962dd85bd12ea25dc2fa897a83d32a9c1488865133619c439383af0c82192c2dd85bd03d21bf494e861d04820b648b541e9950a0a4414b826d0b7a2d5c2dd8b551236245c5ac85f503d23a4462441e98b7616f46bc86f9252e10ac6a38d09196e335c6868d0f078a03bc0f4813d229b1d7ca244d479a8e331c6708d411ac203b48a64d4781e233446a38ce71ade45361e181e9027a4a2c1774aa7875e2a9c432899b075e19c48a691fb123a47d28fdc9190b7616f403c9109244e2d545ab8b5914a217d41e18d44a3eb45344cd88651232192c2de85c10ce247ec73e91f522d71bf4432899b048245aa73ec1450106092473e51fb8b7a170437d86ff049a47d610e916b8b7a2d5c5288ac50786083c678514d90ca0ebc2dd85bd0ce245ac17c914ca2d7190432585bb054645d416c514da44e490273ec245054513a607d84e8954f01fc040835f253921961d786410c922a9c040929d10ca39f49548e9109822c12748c45123e939f636185490a61164e2c989e49ce316645cd4e698c821924361804f009a014c29a84cb12ae164c4a64c4b848a081a553c3b918de2a9c6684c49891e2f0607d84f0954f266c33887270ab20ebc1c985bd17822a9c0b291b71126208c3ef836f06e21ae4319855715412f064cd8393061a312436185bb0b7a16fc9288bcf081216242878545178131260b287e706dd2c163978b9f24092c0e65c8cb3064631424cdc3ad15dd2656126835e91fb35cc0be8c6c91db023c8ce48178b76))) (q (q (ReplayFast.packedGroup 6 0x536e2298550a9b3080c29f8206905f1254058459b82ca3f8a2a9c0e5095a16842a980bd105e166aa6bc42f081d53563ed8788a9a718f426554d1810e037c05e54cf821a0492a66c4450841532e0848126a993023407980b0a98f4ddc1e894588e771a4439d53a380964e8aa62c019003e020aa61c1db0635007600b801d0105530621784a909bd52fe03b807b27f952f61f58408a977012c1f292aca973093430f54b7833e4422a5ac3e9226e1084a59c68d0bd952c60888160a95f02440498650a88703bc0728e56847708eca2154ad895602f2a55c1a726c152a61f285dd0821529e0df929ea94b0a4c17f54a382864cb2a50c0f32261527e27c8534a93b12d425d8650a937113c27847f9885a0f9420783f70fde1fe2a4cc6910e7951a6261845b09824eb434a9468a92f0f5c10d54958d961c5aa49c3af2735524625e84bf0ca1523e13a80a48b9f11342e7548d8fb60d4aa44c02901ad521e11381d503e151e627c85450a1d51b63fd91cf0006103a8a6c0ed2299449604b82c301ad23b607e912490f300ec21b91ce86d321e46c481691b2907ce15082a701f202c20a6c671029a23b4012946d28f20da439486c503e6520637b8336a8f3192c2dd85c10eca02c403c80f9040e0a820f9c8ed03e60534a3c8109131d51e6a3688ed0ce2053439686c30d8a16ec2df811328f24e0403d946b0a1d51e60f9814d1821321e28f8c86a8e32d542fa8b5691db19c40a6872d0ade23b29e7c5a71ad923b60f98671029a192ca3c898f11da30429b4c0952339485e0709368a36f32942d88ca091db518c47647658c961d928a5d14b15f62b441de89daa297485c1df83c5137134b61e289ae987f314c66c8d19064a31625d9c6410c9213046898d031a56348468f869d0b522eca491c0e1187d205e2158c4928b51d961539477054907ce338814d0c961cb465d91b705420a9c07c81f319861254a3841f3a36e32cc136814d0ce21ca4325947906d20a8415380f9102e333c119873f0e5a1b142de85c10b8a10e48a58249060a0aaca40831d03e6248c10f87970f420e3c65a876d0eca1fac0ea93cf198a34b466394870162119c1fd5487855619043258085011a30b417080e5017606441ee5481997652041928c50a90316ec543514b999e32cc2e28cbb0d8a16ec65c8335063e2a1a40bccb3007232ec37386c50b7616f437a92270de6205c125914b19720cd421584511992331418f8231198e04fc025835915162a143ec84dd239d46de0a686710e520da437385bb0b7a46dc1468cb7290e330c01d9489199e1bd483d824719720c74a40861d046a0d64215844708a21f646628cc7009603c48e75489a90e330c8db828d196e053465d86710e520da439685bb0b82522465c9483040e3144040832118922a2ca45c69d198d522637b9484a90f46dc1468cb70ce2053439685bb0b7a16fca35844d089211046678cc7198a44b434e8cb50bba2daa8dbc14d236d521636183f50a1d520e3628336a9031b1419b86f718a204e4664547f825a040c08d547d8b7616f45b28b6328f717f45b054658bea2e5a558c5bb0b7a2ab455885fd155d516ea2d8d51086a359290ed465243a3392a3ac325269951ce0799469811a034a1b4d473029a192c338836928d20a9c12182a4a8d319c40a6836900f2248c39643698b7619c40a683690c961b142e0947528f603e4a34547b8ce2053439689230ce205341b485bb0c961b142e09469a8d20a9aa3cc03f007a0a9aa3ac64b0d8a16ec2e09469054151cea39814d131d51ce1b48671029a1cb4a3a864b0d8a0cdca3b82a701f215bca3954778b7617049b654758b7619c40a686c506d20cdc32585c1054a0a84103807928224e04a37d46f197551ce65d864b054e51c69c0946f991605bc628546d8ce20534a08546b8ade1022a34c337040d2ad61eb873c829f053c55a4c53a8d2316c18f8c52a8d30c841918cda86d30da49a7c5bd0b7609349a7861ea8cf123c0585465846608b466a545b887a10e46a551ef83aa47ba4c7c98f02f605a4627498f98b6059464a49238ade4e02432c0e701de30621b4c671029a1cb4325886505420a9c12486c50b7616fc19d920506d205144918495081121964328671029a1cb43208649131e515c24780fb09ce02c404684ca931f05344c7828d28af30448db545181ea0b241824c11a8a230440bc8c5aa8a305eca2b51b7997631445f1c185180d263e1228865029a16f42e0826d043e16f44c78ccf198e331465a8cb70bba1a745b5498f9a2616f4a28945b009251946318c6d18ae1774217869d131e2f8c0e791b6a8cb01240778037026a514c21e817b1a0a1a749085463803a019c05853b78c82192426093b6a8c3473c3bd811490cb19c40a6872d1a5a2192a2fc24906cd39f66b285b11ad934b6029864b0b7a16fc221842518920a9c152803f048a03f473e8d2d0105516e677817b18a9516604680d690cb16f42df886526ae108a432c671029a192c2de85c110ca513e8b1821e90cb129c0a6944f28b62192a2bc17f18012196432945928a2515ca2ed45318d9515e12486c50b761704a2e8c5b02fe515c600545d887a03bc01b813502f205ec0b28c1119de325407c822d27021d7c233880d09bd516ea2c85a928a1516612486c50b76170465d8c51030a301ca2bcbcb28ab0cec1b0544f8ce2) (ReplayFast.packedGroup 6 0x1b8c2ef55dd8d261cf2aedc05100a617c23d4c64f0545084610887a90f0d57661078862abaf44dc26045e18cee17f436c85e08c5b18b423b55d58bfa1b6437755d38cd617524cdc0771335488e016802f2445171e33085c6aba3155c3198370ab9f023c0b055cd901a5302ae5c695098157266838160ab8f01fc03e8622ab8b0fd4266849aab871954302869eab83134434f5401a7f6500434f4f9f82ca3e7aadfc61b28bd55562f695550be1477e35091df0bc156f63dd883d057a1a84984c20d26111d3e3cf874eaa8f0c4caa355bb8d1617b2adcc70b104a20ac436888f0c620dd2adbce65036a3d12aa3c25b2a8d56d626395b38c7a193c15355b1807e00f414f55afa7861862ad6c20d0bd956ae01495aa9ce7068c7394b938cb219545c955ab805a058aad4c6b710a1569e0d18ff4ab4b52840e3427b8146199c13d55a39e0237e40bc9006ab433ddc0d58f349e7b39740da8f3c9cc33d040da8e60ab3f39640da8f38ab3b06140c39006ab370fac23255999cc606d47a14e2f833e068c7175597ab2e3cdc0da8e56ab2f067c0d18e2cab2b3a5c0da8e18ab2735fc0da8da2a5b305bc7bc52a784ba0c441d4838e9f3b0ea496c4f93841e4a9a5facfe103323e4a5f6cbed0bee2fd25fcc60517f1125e24184970ca137b67ce8ded02ce3fdaac8cf9f1ff6059c6f753ff8caa4ffaac7c17b02fe367aac6c4590aad562ea5780b0ab1305ec0bf8d92ab0f07cc04782a6aafb03e405a557b87ea4feaa7cd4f9071d48f6abd957d02fa48f2ac2c67d0d413d8630985ec9d033a04803819b1ec1446633585d12232174a7cacf951fc546a601491a8ab070f44aa855819eee05cc6e04f959f2a3782abfc0651026137a91ed57d02e23dda6ffcdff247a05f40c08d96aafb3a9c0b58ebcaaf73fb477681651f2d55e6029841d0061477e10691deaaef03eca79555da2d20b6417082432ab955d641b885caae7092c1834beb8bfa2faaab8c09d011e1282ab7cd0702b555b6027804d039155ae2239438aad303f41835567a2e247fc29a5565862e55041c85439a87218842e852a78db219dc2fe85e1254e1bbaab1c49d094201048d555618ba621542ec555f85c2557607a8306a23307ec88c555b8bb250e410151c78d2a471a448c26307a20e4231ac4590c6a214444788271121556604780b2aaaf46b442e5555888e188a968c25b25a1554e2f986a0aaa3098c8b9554f818e130a06dd28701b6025c1c7541da83a0cdaaa6c65d0da21722aa5d455066954fe01880532a7d552601783ef2a7d551e0fb81e2aa8b55049e847b9841e1ee4a5d5543849a188aaa0c0270056056aa04c7070d0e095c1e188510fc6209c1ba86b90aad21061748253108209ea9f7d4090d41444e013825b03e51ece1d1825305d2444c13c87b311191ef63de91928fa31b8c10787d129754c8e9f791e1264552ee2fa87dca91b0d3c36e86eea76703ec9d953458b7a4d1298ac71126294976388925ca5bf195c96f53b983424ee2a36c23129194fa621694baa4c316f43644899809651b2370c05324c1154e370889886cb022c2a9405b86ca016a9c2c24d27094efe22993bea6eb1b8c9f4462b8c564dd23dac67d0f6954ee187953aaa7f1a2ca1d54338cf250ca1fbc43f07ed543e229950ea9c30394a70548f81d2523aa56c0e5295952a621c94a8a96b1104a5a5475844e51d294ac6d9252954ce07c9532a98f03cca6345cf848e173a2f3c2410bcd4d36113934ca7f719549fd47658c721d929bcc0df26f12f2e1218bcaa6c703949b1535f81e24d7a516c657145921c6096887090b71c2c42d484f8492213aa50c08d2941449607a9124800f0114003545981e65162a08c66f28214af622092bca2ef11048bb5169807e45a2a9ec69501a20b8244cc3bf11321cc2a9dc255077e0db296fd2df2865541e18a9506aa7305e47785537911e223438c5535875e1ca28cbd19706e518a6312862926e5479612491e4aa67090c1468306aa63092c311552f81f602d2a96c1bb24f5015e28c85a52a5a015c29d552d8a3212a4207552b8056049aa94c5d10409549e040807b060d549611685c503aa07baa91c0f501ae449493340bf801e02faa90c63d098d547e124933706cd0fde09f86eb0a81002600483f6aa3b03e4a79551b81ea4a7aa8cc6470c9e132aa8bc0fb091e4e02a8ac2d10ca1544e31b8647054154460f0826aaa1f1bcc311550d81ee035a476c24b11d9542e04e809b0ca154268d8821eaa0f0c4c018538983ae4e22a82c30f06961f341b652e18e224b82a81c313062a46e2a80c0f5221953fe8cc86a2a893110c21153b981c2512216fc07b27710b5e16f864705ad53f62dc8677235953ee334872ca9f318fc39654f791261f7c97f54f1a9e2126aa7ad19d07d21b2418b80308b9b222490c85cca7e319549f854f3811e44c2a78c67322621272a77c42129661092a76c619222b19ac88a54eb850e1942a6bc3e529ad53a621c91cea9cf4e6405854e5807610d48e74f9582ce3e52a71c4450105538604594ac8b373e542cd8ee6a8cf12e4210538f88721d7a9b2c0fb28cd0aa628a9108853f0a7c31f82a89a0f04449c744c9804a007c00c802b26c9104e26484129a0b3b9c00f8019005600948de8d051a0e1b24087859b1f29179e2f3821ea9bb537488454df828a0d9aa6ed1f903a5)) (q (ReplayFast.packedGroup 6 0x5a1c591866701462d4c2b481510ab616a40c656878dce1d24928567586560ca451582550736210c94ac15116a50ca61958b5f061e1b74b3a96870fc21f943e3883110525a2c2b78b53164615ccb288b4509e61ab42ba8b352d1a59cc54886f10dde0ca429b85f303ca505c8c88b71252a2da2b46c6e72d115a2eb4387e110620cac5af86dd292659cc54886cf0de214dc29c850d09f22d12b43d67506560dac373922114ba5a1c2b78b5302a25a241b09673164605345af870d0dce2ddc3a484d91f4242dc273891508c65722b44c7490cfd5a1e33886e70e921c9ab3ac32b0e261b9c3a49674a66b158c99a5685880e144aaffc3612bfd5a0e41e87e2ad031164428561f8b76587aaf2c4392bc956760bc959caacb099cab24365835e0d92b3fc5bb25c14c6e386931a9727195c5c953d780924f5a8d3c711234d50163669404a9eb014ca7a567d80f213c2992c0790c45156e22c855b08ed1f26330932503d61f223e2c7c510e959ee2fb8beeacf354dc07a81c8acef095450851f7a44247dcb115639861e58e49105675872e0e6c5488b7d0cfe28aab39c34f152159c631b8728acdf2094415886d111e18c41b9566d83ba088a557c5fd0bee2abab35c68b271217b2b34c6692bd9599e039803f00e20d9c19e56658c5e1a7ab31c0d1224559868f09220a5e70c3c1de92f2acbf19ec26a869eacbb19dc34f565b828659660868122acaf0fd42f992a0acab2a2c51c82e91425488618792208ec716dc3b18a92ac8f2da43028b76ab87095c1b6553b8cf61354ae1432b877e0cac296953596b215dc5a64a7d964e15dc594432b8656224c3ef953b143e15dc5104517869e29f2195c32b0a2e19c4373872f0e921ca228bc5172a69586e12d821aaa6b2d442bb8b5ca91b0fa42045413818e03fa9b9c4d50d451d3e01c874f290d145e1cf85169ce319142514b7f8d9e5232551c14913ed2a4e366941294e3135426c8b7e92d7136454949158e1a591a40ed4c903851f9e22585108b931b3432f85c88cff19c4a9a432b865615dc33f46bb907e4052342c69526390cae19583930a2e2d7233fc3930a2e0cac5a8462b82a22d42314d1770a1d145e36e86cb0c510cae28b832b0d9e0efc18787e68a2f0cac36783930dba0c3c9b9870d04aa154c33c867f0d0a145c5b5857d0b0a15dc5d18aa3177629c44b589692c3627da28bc39304aa154c33c8b5886570e4c1df830f0dba1aec41887cf0f8e4dcc39786e706d618ac2798915063a0d3ca46832b0652145c1b086f106920d1c1168103025a075429c85370a1a156473883b107ba09b40c8881d023924561df830f122a1f9e1c99655075e28943f38a1eacab0e4c54587e7150524561c982550aa619fc3428915150a15dc541491587260c3c36e93730e1a59542be85850aee293c5a58b27139a2454488961b166d59561c986dd077e0c3c31593730e1a2d1c48c8a5116522d5c48e84f50b222ce44e7961ba862107c0689503224520763c487ab0f3e084c94a81ee8fcf05443f3852c8a2f0e4c36e83bf061e18ac35d88310f9e1f1c9b9834f291a0cac19486f106920d1c1168103025a10fc28b81d50a76207440a87ab0f02084c08e867f2c35594e35a8556ab7356e42ab565182a256362b1958cac9b107c29a47bda6522daa398c2552c9918a618783bf0c521c5c39887bcac9f096416d564d8cf2154a967d2cf0fc9592e34785ec84ff09fc1478650ac9305cc6ea47bd8c521ef2398c8810c5e13b439847b5841e1ed2b23c695263559160a889f2ac8717f44fe5641821604aa38ec36d23c21c72a00c605280156b634595acac7b18dcb1e563f8cae1c52b1ed3ad09461124277537f8c96191c38883031a0e4dfaa9dc39b2a7558ee12a8552ac73083c3f087cf068d58de2fe86dd108e20c42f0833f0ddd58d603c80c5251958c64448887109220c4b185633821a04aab18d5d5067e1782b17c5fd2c5b216c8fb87dcac57050409352df8cf24b7ab14c2572c2d589e89682d8954f05445538374a7f747841b653f98c0a4fe49fd5625875645cc31f942cac47083c2f05621aa160582ad4c39b04aa196cad4561f8b7a18646bc561d82ca3c6a9b9c3c30d0e095c9b9561b82920f143f39192ac33034434a91c70c9e0b72b0bc68908ae46b2b0ac6470549584ea2c81c6a4d716244f64bdda4d61c6243bc60517b90e661cc8876953719544284a9595362a52b08d3af2c1d2aa60ed86c895372aa42688a9aac1f1ce48a78734ac1b0794194560b86621b22b04c74b0e71581e29a844524ad502e20f868d28752ed62cb8bb49ce342cc39190b08c571c1c31548958d0e464a2c9c8950b2e164a44ace7113d91aee3f088948c5718ac35d886d111e225644a940a8c5718c43155601ac025816b0285990b222e82b02cbd50b1e2ec2a9bc1c9038a025406b4877aa6e21dab01ce830346402ab00ca0313e616344f251c98e1e1a4c8e455ff876642b29cfc07b273d57f681b8f1f02f2384256ec5fd15b957a6af48390abf7116c24f55f987ae5262aa8c3ab2aa157dea8595c8abeb06146d45579aaf250eaaf9c3ad25c557c634585eaa63719c40a6931aabdf19a42ec55ed808200fc2ec555187a6554255ac693156957aea5780b2abd309741db55a9ab520dcaaf3c391071a0c441db55e58b8a0fe2af1c16d1ba157861f08f9cabbf) (q (ReplayFast.packedGroup 6 0x317666e8d1b06463172b70c23501da0bdab6fc48b08115b762de85bf0a5610928b5d16b19655b6e0bd8c6cadb303cc04156d7a9420b6a6a3cd471ae55b560f58a2aada716ec2de938380f64e0a3cec3550f3a4d325f5c5bd17d55b4611e8306ad9f16ec2de8b690bea2dc25fdca5d05d228aa5f9c57316a52f5e2b98bd697d72fac30285f517f52fae2dd85bd17d62fcab66c69d1a295b162dd85c10516090c102548b999e522c65b4bef8b762fbc2de96c517ed5b2e225850cad93330c60a816719355b1e37f8453244d4da60849368ad8b1bf45b985f71af15b0e2dd85bd0c32090437f96c188a61872b5fc44f09dd5af6b5e8f8b02ea3752b5ec16b030236eab5cd6b91d9e06046d056b982fa5ae28f3c44f23cd5aee7e98dd504ea3fc2b5cc1871ba91ebe3d787b6ad6f293c1748a1ead6b40dc2d490faad6740dc87f85b121f55ac684d905504ea3822af4d5e90715548631b9520ad5f3084637817919a149fe21c927ead5b19b430985d28b5b16bc2d690f6ad57151437d54d38c6e534ab54ce8f095e43c2951c6cb25455a9e348845b09955a967048fb902da3c62b51c68b2bb549969329038ad43111422784c0ad3f471cb1c9662ad3b0e94b46569b888a1c0c295802d08415a6633681f922255a5e02780530a694afe7b0866d0c264afab4ac5a520195a4e391874aa9c7014ca7152cf8736028c96792e987364ba205fc0650ebe1ffc3b880bf082157fe0fb95fea7cf4f9c2f142bd8d060af2354c6870d515a461b090b2a4e315849384df382f237cab1cc443084950b63578716a6e31b8cb1c51cb8b7a107c346964d0d9217c408688da953716dc54d5193a3960dca313c88f111a1c6a23dc257285911d623d862708e91ace2de85bb0c3d1aa635986a90d5e4dc2354d1930d521acab47c3bf28655a3632b8716a43f1abc1b942bd87764884107921f05795a2e9c4821b047e0cd2b43c247040959d618b8267072159cea5780aeac8f1cdc17f563788021442b14c08f0061583601f8338952f139454b5203973e480aaffc1fb22d2111e2f884470bd943562d490d4a9af4784ae153098cfa195c38a88890f760ba4431930926d5508e30285f716d54df60ea937d2699503e02487a690bb478491b46818b6e508c42e94d6881b1b6c2068681281d47f636d91fca9af19eca6b54238e1658a2135c1d904d51b6636c9422a92b424c2e2904880af015c5684ba78b062e9a94dd29b29295706346841f2c9a06ec265555587962b3aaa6c3c32a99503e2fb940eaa9b0f2455c54d78c0a5702a1dc673093550b61e08370a84f05749c0825d0549509632784bd05c11e763ce87d8a58f535c96394c0941717d45055421883650ea223c447048e188a99ac68d28414b9e9c481fd2aa94a8e36c86570bfa5092941d199246d2fc62fe85f517e10cb618587c7065949e634884c0a41f025493c51ef898244a62228424a21f02540ac4a638e7e451a436c65103c20c6a20bc417098520e69d688258a1212923e4c3932821057e27c815e8f8b009c01581608f4f089c8f747858f0a1e9c5314743810e02ea32fc2912a3918b62258041009a03d48f245c9875a4e6a2b6c4590cce028c23b84352669041609c810528c110c607c83068653370c0c38ebe80af2d4c1948b7d031a2bec373805716d219a42188a910e9250b227bc0b32ab209a41c7443180ae2da41948b7d0dba0c2c1a786cf086250449379115072617cc0f287c50ddd10c65af86e7063a0d841a7832916fa063457d8b230dce2ddc3a484d9266242dc515952f014637c21a8c20f16e1015e1948b7d031a2bec02b967315220c2c36685c30dce591c1378a2b0e924cc2137c3a10f91015e0c68afb06522df43738057028e1d2499f40578dba0ca45be818d15f60eac18894111646197c2e196470ada2ddc22c85630d9a16dc38487110aae13dc27a8b4528622dc433b805727fe1bbc9f781e510f60b8c42891a504de28aa02bc6770cbe1b3436e834d06a20cd40f285c910721fd490c883710c221ec2ef869f0dda10c402b456d8d9a209c951882486531b2c389818d15f61c443738b770e86195c2b6862d1456097433987190e2a0ca44448b351092455c5b885fd2c46587c9ee8a5c8e3315ac5af432996ee195c3658715110e1f1c444883d16ee18b451586570652597c5af462d874e18b2131c26325cd18b65bb86570d961c5c44388310ada1b7431686ed0a6e1c645b48887106215b43168b7f15221b2c36e86ef069a063457d831122511c665af8b53080e18b45bb86570d96509c9238b448c5b17cc93796468adb2ddc32b86cb164615b49388889100e1ec441e8b5f09b21c6451583a7014611dc23d862d0c660fd42f99647221e07942eb47198e322c8a316c62d0d3d1c66365856d24e2221c41887c7111248640c68afb0dba0ca45bf86ef15220d3418883a9066a4a0c0f285c916d10ca636585f32c8e0ca433696731522174c18583a52c1918c6aa6920f25b9156e05994a12a5e024c263418d86562d7c2ad86e7031a1d141958b7d073e0dacb3995fe8ab70cac94a832b031a2df45bb8657073e1b2c2b58719110213b44438831111220f4187870b0dba210c1b7863104aa58dc4368a2b16e213cc19486ed2cbe14dc29c8b35282e2d12194c5f3261a591a0c6c32b065228ac1cd8b5f2cea1f8c3f288070f1a) (ReplayFast.packedGroup 6 0x2bec4a0893d0e310e5656880cb0772203c32586c52c1a0e541dd83c713b62bec4a08719adf60e421caca5d02a6032c1dc86410c9616f41ca912d05b21d1c4c643e78d424664b464395901e1b1419c415395a2032c1dc880f0c82192c0a68153072a2bec1dd96f914ba1bf45ed8c7b05b10e562e0814d0b76032c1dc81532c4a0824568880f2df2283c37e85f307cd054e1ca871902a60eac57d4153872a054c38cc0cb0772192c362838915f50e561ca80cb15a20eec0a683b9101e190432586c50b7616f45b88b6914ba28ac371866104aa2ddcaae96cf0cee0cd41c9929510861f8c424883d23bd0f9e66c8ce5067e2f6c66a4395829a16ec2e0820914562a44507839519b6054e39183e681972b44065871902a62fae2dd8b6916fa19741718393246e222441e8b770b7a2dc4b678c90931b203c2dd85bd131a18645fb498d8b7616f4b6386fc91bb16f42e0823d043d2246448805111b9079e0f38cb891bb190432583d1131a22421a8cbdb18b9032e1a88beb0d8a203c5fd88dd01962a425f5c15317f60d44325864124a61b1440788dd1122276c64a8beb06f62d7c0e68c53191523f647e8cea91231b144484c958e3217cc62ec74718b92376b0688dc8197203c36280cb067131de63a81a71859032e325864124a61b0c36285bd0b8216fc89682db05b20f7406581c1037e4d4a62ec80f0dfa2fda5fdc31d0e32054c1a88bfb18ee31746294c7797f6051c18e871902a6192c3628391076531761e883b297f70c741a881530c82192c2dd85bd0b822fec896820905b20a5c38c815307660dec6874bfb863a1c640a9880f18ba07445f7c37b07652fae320864b05b22f6c6a2435186a2297247ec34318ed1c660a9814d17f60eac38c83db17ca0bfc6844719adf22fac0a98bfb075605341c9880f0b7616f45b88b6914562bec5bb86e30bea0954187836d0fc621248d0820d06861c6463d88fd0df91c6640786410c960b6416d83dd294206fc0e08c030e32059c63a4beb901e2facb848d2a97d7054c5fd83ab101e346c1ed970b17d61c8c2dd85bd0c321bcc6928cd716bd2fae4078beb17b632525f5c80f1a562fbc37e8bea992b0534320864b0b7616f42e096870c324a7491396d72dc5323e0e0811298f75b4cab94bfb8b8205342dd820917f6283c66e43e78c721c9c2e0814d0b76082436196f9141e2ddcb6783e719c92fee2e0814d0b7608240a9835117f60dec52e8a0f07a2323c629c9db02962d4a5fdc153029a0ec25edc5bd0b82090410f4153ae2a33c40a98d2e941f2a44b6a8b6882a7203c68c8bfb0c961b140a9838f141e48ccb7d96db19752c460e68b5e941f203ca418a9082a7203c36283371522203c2de815319de44b461f4153901e34641a7831d0b7617041a18c7b02a634ec03e820718a5054e18e880f1a3216ec2de85c10b7e04246298c9520f6081c69c80810bba34cc21296dd02421c045078bdb02a62c4269dc123037a263c65d4bfb809e01445fd4cf199e233ec0a68a91074228aa67dca91074a2df2678c80f2905324633b86a08e33324463983431925148e2fa863083cf079c65a43518b7a1704155822306a20f6cb7b8cf086a30aac32586c50e32148c1c785bd0b82088c1a88c91196a059c6058bfd85220bfa38cc5bd0b820aac1118941127a0d44b7d83e119e1148e15585bd2dee16f45b886e30d065be42dd8b690b820aac1118cf107c233ec1bd8bfd101e34ec0a692a70e322df45488889110e1b4418588490f9e0d2c98587dd0bc6148c2f98b45255f15143804d3b8b7a0aac2e0822317ca33aa38cc5bb16d205349538b7d1522197438c92ae99f7192c36285c10b7e0e3c0ab8155128224f40184c1d9a3232e40bd8c5897f731ec1a18cee97ef2fdc6bc4be597f62dda407cd3b17ca203c2dd85bf088251ac60e86c30a1a1bdc3a4480f9a765bf440785bd2e2e5c64224844b16e25c4467d85b116bd5c6669d8be50b7616fca358c1d0d86143437b96f8ae2f5bf4407967b2e295c46b898d56acf75c446624be596fa34ecb3d844b0a125bf440786c50d7a16f43a38d791aea2fdc2a286e11a0215ac5f2567b901e1d1c6bc86fb17ef2fac2dd85bd16e659ec5fb535da6ba10fc21e8d60a6bb4d746b657158b7a2dc236ac5bb0b7e1b52b89cd650bba33e2b88ccb50bba333a680cd011af1173632e86d10b9a4b72b87c439087e3532b86c1450dee0d9ab7ec5bd0b82511ab6dd6db16bd357e2118d489a0334042ee8d5e91235bec4484d3b8b8216ecb7e8245040a053462583330e8e34ec637817b19a15c26b678b76ae0f0924ab456fd96ee5b3c4078ce52dfa1b14b838d392e120534a08970b073609dc57d84f7183d5c2e0a68a2aae131d1cb7e5707ae065c163918746ae071b0c28857018dee0d82673cd791aa6171467356ffa2d6333ab7ec80f0b7635e46a98ce70b8a2da2b7dc15502ae4672b7cc05716f55bde52e835186a22b42b7ac141298a4a629a7cafb07762b42407cb5f269e1be437a85bb0b7a203c2289296ade703e4b78c01d22615bb622996ecadcf5b9cb77c17902ce313ab76c24b0d6509ce65b827319755b6e0e689da91fb333cb6d88fd0e4634e230fc5bb0b7a093430f56eba85e102230fc44d0c3d5ba66038cb704ea32ca94dd29b0ddd5b9e91a8c50adcb01cc03782fcadc7340c66c8275181d))))) (q (q (q (ReplayFast.packedGroup 6 0x2fb42b584e299071b0c2dd85bf0096011c6628c7508825b74b754be38c9218e45fb8be3199631445fd84a10312528414b8cba97c7333c5f18cb917ee142466487010dd6263463dd48b16e52f8e5fb824518960ccc6288c7b03d22f8c63ec49529912f8e5f18cba98f7013402086490b7618e42df844b0a12051420496d909412fde5fb8c5098ef16ec2e0826d2d0e5ba20a7c5bd029e2ac262fd1fb16b5317633e8c538caa500261cc4a70b02580261ac6410c92131a60ac5bb0b7a18725fdc6c30b7616fcb658408929b085c4a68c8b175e2fec665817118a12fee5cc8cc701ca01142dd85bf0a1212546648bdb18a210248b68139199e00dc0b7807b197602d41368297052232dc8a9948b24212ebeb738c06974b35e4b668d6897432e945d08565175d2e962b5855f17492e662dd85bf08925b7a582cb9916092e6e5cd85190a3631fa5cdcd590a4a320a4a6c0b7042e190432486c30b7a31445fb84c7198e45dc2568cc5129a1424664944d0a5e14645cd4b8d8b7616fc047849525f220ba4a6c5bd22ee31445fb8cc71996061c2d0894d180d1c660278718929b1b0c5c6894d0a6a1c66084871897ef16ec2df84490daa1024665848b030e301a5f5c5bb0b7a489a5efc6f30c312f6e36185bb0b7e1134b754b8d8b7a17045cd8b0517562e842c580cb13ca2ad4533822315a6083c65a4b87895a12bc6ab4b69809a4c42507c2a3076d22462b2855f0ac62e323ebc48f2a5d1e3e2b4856b170d142eb6e850a842f085c62f476f8b7a16fcb1c42178c82085c68e8137141e22446858b69182a00f43b78cc3270e03b40be808f1a9e545c6a585a90f1e34fc39e81a50196074c7348791233a1f5c0848353068231f23c7ccc302f634c44488d0b01da085c68e938716d2305409b878f10b204040848c7d033e2fdca6e478f9122342c66180ed042e34749c38137032206f40e98c7d0f1e040c5fb8781296d2b4619f8a4091232b444484b6982f2330a568ccc3270e05ec32f8d30941f085c68e82350462342c4c68cde8edf085c68e85bb0b820c74191832119be34c414b82088e3317042df803d2c510bf611e82c7235d085e6619387042e05e40be8c152a2e353a17ac2c9294d085e10b8799006e1b0c36285c10b7e352c17a96fd19e6012438c82fd1a1608a4661813515a234fc50782ab056a30e4026876f16d200f4079808d0062323c0694b69ad921dbe17e8d0b2dfa33cc01b8049042e1e6438c8229198604d46a582f515a234fc50782b518720aaca5380f30edd283e6a58a0f05ea4822568c22900920acc9048a0f97b6354a17eccc30ede283c61c8249042e1e64b7e8cf30e32012417a80370b7617045e580f919be089c56882910cbe0bf464d82ab0116330c09a81950ebe1dc405d4ad18b8216ec5e58cdf2dfa33cc10b87991a6251d41369441011e05bc64d4a0f99862244421817b1a612246661876f82f2305238ccd4b0b76170407880e501d6342c61c8c1510862f2c4488d3119be09b4a3a42f588560bd210bd6fd042d0bd62dd85bd0e32352a10bc21718fa04b4081878305ea067c66142f597ee047210bc76f0282085c69f82f5141e342c5688bdf182a2da461c81c10592034c012812297bf283c685824902821b142dd85c11796213c89d4b698ede085c69f82f5141e342c5b4842b0282517c6798049006e037c3a18191025215246a6813917bd2da656882490282013cb7a80830322070401e8cc3187230545b4874295a316f42df807b01ea03f407c8c391a9630549bc84a70956357a507cc3519e608a40248037141e2fec3ad4a0f8b7616f42158a0f252e354217ac2171a7e05046798049006e16ec2de82ab05ea342c11482b518720704091802501a601ec06e80f71986352c09a875b0e3310eca2d8d4d0df252e217ac2ab042e34fc17a824919e600dc32085bd0e6a21fc568970d060a35446a680dd02722faa17ac2ab07c206f49c3421799e6085c1558719056630e468580f52761085e67987bf042e342c1148c531a9603c46a982f517b716ec2de869d17b63542629cd5319e6085c6858229009200dc2de91331aa2283c5fd875b186b03b46614bfb826a330a10bc3b90c82085c39e80ca842f085c6a94bdf97be1d6a10bc2490772050467980490f4a00dc2de887f15a235441af970d045a353409c875b01ba2fec6a59707060a30d47ce8d490bba085c1df8af2986b192c2de85bf08865314211953d02452fee0778cc297bf08b45ef8d5097ef14542de85bf0a3614946a691291a912fae024822d0eb52f7e2dd85bd1aa62f6e37a861896d303840738c39182a0704164808d01ba034a568c5bb0b7a10ac50792271aa1283e215970f08665b746a4498d8d8a5b1419b947692830a5ca504891811a5102421c08d015d0b8617088dd05b9203e1df8a448e3316f42e082ab0576088c679439581c203b461a4351ad861bf216cc5f717bd054e63b8193032a309a065c0cb02a60d42065c0cb07721c641ca8a5d02a62b44320864b0d8a0b644ed83bd15f62fac1c443958e320e5406583b914ba203c320864b0b7a44b4a3b82d8901f054c1ca8cfb15a2032c32585bb0c7216f42e0880f067e210c66d8cef289e283a421c3951086054c1d9480f82a60e5467d8843101e0ecc68c48438e32297449e88908e332b4406583b90c961b141dd83c713b6) (ReplayFast.packedGroup 6 0x44dc2a28619042e000c2de82d9226e1514178850918d2168c5ad91fb18d90b661788217000618e42848bfb0c92318c16c84a100861c64626812f011e119c0328c5701da31942178c690b5e105427188130f2a20443e181d30322066c61280f301a65284155826d05e51056032800318ae16ec2de869d18de2f7c63642d985e2085c001850903d32e644bb4065842e000c28482f112ee010c32f806518d2060c62d4065842e000c28482f102fa05ec69b4043842e000c284860b05e1000e10b8003089a2fac10b8003089a16ec2de9297042e07a4001844d05e216ec2df8409092a51ac32586c50c72304460a82470672283a001c00305b201940018043045a0b6417896fd18aa05e4605404380060b641788c6d0086312c199945287ef03d417a4065808616ec2e08bcb2dfa344a021d6fd2439000e0018c6705e2085c0f48165194a010c5c68c1a8087000c178817918cd000e44e82d9042e07a436a935d0c5a010c178813d0006119c03283f7082a0164262851918c51316021813d082a01640bc8519182d0fde0f482170daa4d7416c862d0b7e16ec001846700ca137c204807f00f6010c1fb82f1027a0d343208649171a532405884c5004a0214270803702ca1d7c02c8c9d18521dc428a851f295a31cc0c8812489c304f42dd8c63189e30942558ab30ee21ddc40c875f102614ec2a08039129e138428e86e927fd137e02182f1027a085c36a889918ca00dc02c4065842e1b54178892329922192001c21703d21b54178881b03d2085c36a935d07ee18b4001806518c61b542548c6480cb07a410b86d526ba0b641fb862d00860bc409e803700ca204c44f84df092a01648f688990dce138c2fe877c89bf085c36a8c192982305a20ac037006a3002021d6fd1469000e178813d042e1b5402085bb082a20bc44c84df101a204c40c85410086000c631803702ca019464e804523e24da461d40038fda4e8c00184110bee25c244cc2170daa14646ab482f842e1b54178881b81ba248c432808d105d105609e853b102a1fdc40d80ef01da248c6ab8d0d082a0bf4b89481b8a76206c58188991aad18b610b81e90daa0bc42dd85bd0b7e45dc2209137094e102428a8467092a2274432813d160630640bc8c6487ef0bc409e821703d21b542dd85bd0b7e359473e80ef07ee45dc2209137094e102428a846716050fde1fb8985183d0fde6ae804b05e2085c0f486d51aca03bc73e813d26ba31b401b83f685b3085c0f486d526ba0bc42dd85bf1466264c31682d91ada359460f8e7d01de12546368409006e11046ae804b07ef016445e871902ca32b216cc21703d2264c31682f114661b549ae85bb0b7e0b646928d21181e31642d880ef092a00dc20484411a3e012c02c851f18f2059438c8c9285b3085c0f486d505b2264c316870105e228cc9ae893303d2085c36a82f1172a35846338c1b01de2e341fb8165236d2e560f482170daa0bc43758b5b0b62511460c8b8d25510b6638085bb0b7a00dc63386eb05b124ce10b81e90c5a1c040228933183631f462043f783d20bc410b8065103e0fdc6338c1b02ca2e3465249938c9616ec31c85bd0b8208944c98237047208cc1168d0319b233b410296c5289d264e11285bd0b8234ac115821f19fd18b6316898585e205e4636462d85e218b40bc8c588c5b2274380889f0c5a319a44fc17905e12276178821703d21b54a2542d993260b644c2460b8c1632a40b28c688c1705ac0be8c4e8c07358c0be8c648087010c2dd860b0bee180c44e80648c17010c2dd85bd1302227c3058064960710ec26f91eb0a752ace0ca94e0956303b40738c0c946b012c0248cf4946704f409d8d24929b08948d7921c924703bc49148bd9ada321c6ae477d8b7616f45ca8b970c0a2e3a0a7c5bd1562053c16c860515650bc6668894d042e30b4178844d17d622f45fb877c917b1bd430f477d842e33444a68c2d0b760bc422685bd0c3a32e465b8235198e03c46288137006e16fc2dd844d0812013402086490c7217041208247196a32cc5818049117a332428484a1011a00c408081150ef61df48e7946d22c20d0cb6e8c74917b012465b80f118a200dc29b843b17b631dc3d342f197ee0bc2316c6eb16b50bc66678cc7087a31445f68c0701d60bc445e8137027232e43168cc8917b2f8c65982fd196a075466782330072010491a82fd196a03d402685c10b7e02549b4803118ea04049eb834505ea32fa178ccc717da301c0758c51199e10f45f18cb3046600e402680410c9616ec31c85bd0b8232dca4596e9054628cc45e8a3505b22ebc9b48c75025a0bc41558187030a332c65d85090e461c041db831d06b61e9c10e8cb497db3144026804101e602345f6812d190631d25f6c04d0b7e1704020808d006203cc6288cc7199e2f8c659823317da03c465b8c7b059229dc641d369191605c44178cca94ef32fc65982fd196a0754080808d01e63144361864b0d8a31d408983450cbe4f2c65d833b07121e5c1929475073629da63dc04d0b7e1704020808d006203cc62886c30d8a516406994c9092a332c63d81130cbe062465d4c7b8c8219242de81212bad2fb6a648ccf17c632cc1198039198e10f4641875f101a1d6c3bc804d0b7e1704020808d0062040462885bb0b7a119c24a8ccb03d2045458194a10dee18b40a68c7b2916)) (q (ReplayFast.packedGroup 6 0x1642cb91c71159146600c86d704ea0004397806f007a00fc0208075124259a42ec87410c16194c33684f10ab214644a488b5128a1b2c987867926d6221c17188312d62169437645198e0e00f401f80410a3218b44cc82718cf21364704905521d6359c34f846904e2555a316c6d700821b2c981888710621bb48fe85370a1e13e42bb89528a33230445d93030cf21364a0d4275807e01042f985d71241000600c872f0a321d1400c800104ea1b54375803f222a18b2375c0190b1a241236ac2750be600fc88a862d0b121b544ac898326521ba62fe897e8dab17cc30285f70f7a2582316c9690c0a259a000c019000209d65ad857712d9000601f807300ea44543118019000225e42bb8968800300fc82c8f21007a384c28c8019000225f42bb896e8003006433c86d708ce0aac36586570c5a182c2ac963f26d6221c13a80e9045e0bbc41887c10f7e1bbc3cd876900020292316c6cb064a0c8c94d451980e2010403a856f0a31182e038804100ea146628993fd0a21138627084a2803324f400c8ab51145006600b80190322146441a81588a3301c40c889190a321c4c01e8019008257741e9812311c2073492f8119121651e4305461f9d92373c0b68f848c23195c38d4519923201bc0c8803d0032005c03a8937039a14642b7891102b624040a58ec51b5211b42788f828a33006400b891102b6157c28c460b8e965842301c1ab1c4d17ee7e483251fe516be020960d0a831b1c288451f8d8e143a28ecf7d26823cea28cc03d0a173b2caf18f8689c719cc15144e188b613ba26fc3ab246113166ca8ec102ce3aaa20ac13b1de9104e06895192a790e5632e8665117109e62db91ad0f5a09e217ec45b2d3d0bd607482752a4a1e843cd87eb0ed6579400780a485e31104a4642d981ee110c9c6421781ee110c25c9489084507be34e843d2411079e52e8153878a291205cc70d0e220eca02ec28325a501561918f02802b010c63a81ef00861b0c362805d05b2010c02e8c8b020e1b0c36281130086322c0f7803d01ba000c1fa85bb0b82085c616815301c6022c65b8bcb042232ccb7f88dd002a014c3b784430bf6070c8f281e7137900560018043198a0f94667805500be00ec65a967b03aa00543a687ff0f4a52a405c821280bb000c02181ef00ba0bc4663405d83de010c02e805f01ba16ec2e080e501e230b465b821717960bd453b42f187ea1b0ca8b851085b3331c0728c2d0226085e01e85c10b7e2da20f7c06103de085c0758043198d085e0f780e901be010c6168cb705e2010c10882fd2cf6333c662804d18ea113c06e800307ea1b0c2dd85bd0a6a14945e4895d22d647944c641ef8086301a030d4850005010e03080e701c2010c0f7886517fe084417e8c1f18160bc460b85dd042e300c00182f1182e0f94600819f0a4a104c438421781ce07bc02188650422307c0708bff05fa302c1788c170bba0b640269369042d0b6600185bb0b7a00fc4bf85c51811085e07381ef042b30140b28c0083df010c07782151246210c17e8d3519f207bc10b85c10b762f2c6708c6528ea09b4a8e421781de08540218923108634d40b48ca083df03bc10a80030b82010c2dd8bcb19c207bc2e28d6512460bf467c81d5009a00f4046919d0202210c02e805f01ba192c36285bd0f2e0e5464093cb05b20d0c6a08d21059221fca5380d7228e0e3c9b341ef81de170402185bb17960854670892305fa33e40ea804d007a02348ce81011086085c6a081ef0f2e0b6464083958e32263a16cc05d00be03741a293ca83df075402f81ef04da510210bc043042a248c026803d011a467406e86c30d8a0b2410b94a70225085602188dd01c20b6410a83951876000c0218211188e17042dd8bcb18621714030805f1866177420a84c50c2221343cc970704da5492262c5c10b762f2c36286e7109e515220acc41188e16ec2de8701186e1bac5f3421581c20b641ca8c3b0006010c1088c470b8216ec5e58c310b8a00f406e85bd089e085461388dd186617744c091e5186e0d0c5714215889e105400180e105b20e5461d83e50086084462385c10b762f2c61885c5007a0374027814323ca020c61b823d1866177410a87f32bca119c274421583aa018402f87ab0f3e20b410a9487069e184220ac2d9072a190432484ca872b000c021821101c20b6462385c10b762f2c61885c501ba1dbc2218c4900a6000c1fa86c31886168c285803d0d8616ec613853123ca30dc46e8c3306862b6a178c4b905e10b6616c8351aa2e0bce00183f52e050bc62de85bf28910b660468043015e263a10bc1c10592034a108c45117d507a61f2840e80cb084408d404381da03bc1ca8ab11a1a023402193651a21010e076817d18ad000e02182f105b2085c001850912ee05f45cc85a91ac5010e1788217000614240f48351082a0d441798639042e000c2848bfb0c92128417882d9026a00dc03284670086180c0be8719087a34446a38c85046e138c02391e8882b0b6410b80030a120bc40be8d7286a3000c10b83510df2187a1a8c2f30c72085c001850917f6192425082f105b204d401b844b0b7616f430c96d30c3a1bcc2a28351048e44dc51a8415008605f4a798d2919c633f46ad826d064610bc3d3441585e2085c00185090c050bce03282f101de03b468642d9842e000c2dd85bd05b2) (q (ReplayFast.packedGroup 6 0x249cadd86f5259101660208001118e09bc01fc8e104ee00f401f833d072621749104041802e23c201ec01704de0004037803d003600fc020807300b2230c47b85190bae4bac10d88df11ea22bc18088f905d201c447d861315e6028c1078dda80e3005c00080591186010413788f725d622bc01f85d911f20ba433e85d70be6194c46f82770d961b749b593ef0ab20d342d7405984de010402c92eb1241016645982b104ee0e741ca8277073a165c000801b00e6086c1f3885f00b223a41dd9221111e223438b86cb055e261a02cc01900e201bc03980750cfa0ba4350862d0be6262c4c395bb00b10f9e13b87df0ea6488438b86cb11d50e5600b803f008224842eb86130c1624aa158c277007e010432985d907290abe01f80410bae17cc13b86af0d96570c5b987e30c26212447487dd1321005e00c893d002e09bc01f911d00020ea446382b11165005e00b826f007e447400083a92dca231c47088a312320f1c0e68fe506f61aa200bc26f00e6000400d821b007e44741d496e500de00f400b807528520f5406b84ef1232231c482892b09aa0abc6f281791fd10e8e72a82bb1fa90abe70d8edd05763ba2156c253073609ec3ac922084df09bc000801b00e6154c15683a30be60abc4cc894909ae26242fa86d5132d0abe1568901055e22cc00088c711aa0e8c2f984d712561ecc49043a39256165c15688d504de19f449b89010da6195c15788b307460ba41f342af800201bc039830504de0abc31a42ad8e0e2414156859685630ba449542ad925609dc268865900de01d4383846709d6235401f80410e0a1b4c15687170e2a0ac42389053064a3c3a158c03d007e366c1928dd8855b134432c868908ae01bc03a870708ce13ac2a980170002035c00d807311122204405883d0d461a7c2f982b1096230f420596172be20ab410e8e6c8563134432c8001003601cc15882b52c2e086c67b476b8c9e127a3a6c6d32c7d1c1e00c893d125609dc46a94990b2e195c1dc932311e22464a1488a30af22442377c1a103663cd2376c6cf1f251ba61918fc68c6b0eccad8446989ea155a13bc93704df11a4137800100de01cc39486710602231c459892b05d211a4137803d007e422c6f48277209111a613785532cd20004037803d007e01cc39f9667060a0a7c03980750c460004463892111aa22cc498892b0c0a18d2137c55304de1cfc234426f8aa64b24137966900e601d430e426f925609bc2a983af0dd20eac1c9860b8002231c45982e90c151bae0bc81651b551ba6000801b00e61b5610d95ba8d031c9c33883b08cc31954340460b8002231c49388f111c20af612b82bc84df182c39286d5000201bc039830504de154c01e803f07620a8c323873480b30164374460b8cc2182a36ac66108d109be03986610aa659a4000801b00ea0eb4311821b2b7624c4490892711aa238445986cf0bee0c2c1a7826e8d5300f491746618aa61cfc03992412cd201d430e85530e7e4b2202ac05521560c9477c4635800201bc01f807304da0ba40f58301208d154e00c893c89bf1c2431a42799dd2378c0bc8fe48033165c36a8597003224ac000806f00e60c14343872f0e0e00f401f85531166094c174827909be23c447083db2c76475c8204279acd22484000806f00e60c1401f88d503d6412413c83a1207d09e61c9872104f1154e2cb8019000201bc03983050d0e00f401f86712b624694151839311e209442a988e08c5b00fc02095ed0bae194caa944698e46182a13cd66904da000401e803f00825b9446a89210cc207ac13c903f2092375c82184550e4611a49124019803224da02ac31f00a9135e01f80412ba50abe000806f007a00fc039867304ba0c14151427587861aa200cc0191102441400082750dde233a13ac275000215dc46642758032220488291bb0aee239200cc041003224ac376855925ba58fc3658275007e251c88a898680331bb42ac892b0cae1c4c397806f007a00fc020807508ce13c400c84d90dd61d0482a8e09055e2224981927309ae1c6c316898704ee4bac45f42af80de01d4495846709e200f400c84d90e261cbc37587411c1201048758469007e41546b386790dda15643a686570e0e000441e88510d3e1a8c2f985c50bae261c46882af0a591bae00c892b0cf21bb42ac874d0afa000402094790dd51d3626c8657000200fc0208897112620f43a9869f0d46135c38d85f305c60e4c2eb95b111a20ba445c401980821d345ad9479003225523a6c001119e1bb42ac892b0d9658fc44091050ddf46ec47346ed8c16010413a46eb919646ec47146d587922382354c2570d5118b636586d311b1165e00088c68b13049c0e44519807e010433585d889af1b4493940198b122592000c0190082000413ad479121615f448c427180e201cc1b3403385ba45ec16b4001806600044804033806624c41388605125509c601985c300020064397806f00e601d431184f10e9200f40208e1321da11b487e40598bee249a019c27500020064397870700de00f401f804100ea00cc5ad8987128e59a42ec87410ca619b45b984f104e222fa019c27500020064397806f007a00cc01f804100ea1b5c28c889b12e6250cb3485d90e8225f4305863d0cda25e427886cb0ab222dc33c936b261e0b8c17582ed110e5ac441884d109ae1bb4377894b027e) (ReplayFast.packedGroup 6 0x27c2480c57d0aee27aa47fc3bd161923ee2d485a721ed23e647c8b0d15c20eec53a48f991f2291c1e48aba91f30f0c1df8a428b27164c2c285810afa2782478cb9f11e123de016802f0635204e40985770b0a278a47ac01d298a0582478cb0524062f52477c2550cce137a476c2d124b21942475c311075653e2474cdf31df9239e189820491cb095c1e1837091c753dcb4748e180ee0d7a469cec302fe365a458cebb02fe363a378c34f0dba1bc2450c1851b8508fe10d823f04821bf21b1c65b0e12094c33e82e90d46217c411965306c5222e8d8821a901f01fc97a4809848e093419c48058cb21364b2e47e78fce1432400c54516b5003600680ba8fa30964b0d4763a95e539a08dc34103a647e408d4555949e201452886050b861b9c40085790aea15cc3a489a51496293427c86910ec60c0ca4c8a49148229141dc866f08b615bc36e830f10121f44ae28554901314dc2d3859f282e186481a476394a218144048a4d149e15e44d28a410dba52641ea8a45061e13e41dc85c30dce13642aa85370b4e505c2988619037a05447c445558e12181432a86cd15261d8c43d88750aaa20f43ef966506e920262b98a4e900b29443738a5b0e962014525914727ee2972402d53b10be1d4c96e855d149d200652885770aea29748a38a4a8feb55344078a408f8f2c741748a488f0b16ec36441ef846e07ba032c2290f0a1dc405d800b001a01923d0c1c526ce070a19ac24306691e36187815106e91ae635c836e8cc705442b287a08b9b1164938856122fd172e174958488f31c24b40447590fe0fca193c035007200ec01b8ed71b1a1254769418f924a245c49785cb1252243c0c789350e1a198c4708909122e11e4391856f11fe11d440287c7072600ec0018039006e13e492586c9069a0cbc184832711a511e623c91270e52247c337880911fd11e639f85771275063e48b8035007200ec01b890f125219dc32b85cd123e11e447f926f0be622c438d8889111620f43c6869f0b52063a23cc65708b211e2331c8e11212245c48788e3126a198c47f80390076173448f84f90a8a4a02331c8e3126a1164331847988f220043fa893b0e1215d42bc8903114224a4a4c83d5156a53f447782571189238e49488e311fe202447348e38cde239439345cb924a238c2ac85cb11cf247c95588e58e7e24ec3fac577121d172e49485cb0fea21842fa86550cee168434f48e38ad624d2404c5cb101211d601a803b08e923864878573122d11e6331847891630e4c1d2839f074e234c47788b10402445c12e866d2b0e4a9a46fc08f02b1172e32a85ca88f300d401d84590ac211e223dc39f08f5172e01c803b0bea172a23ac4d908e92376336825d07524a9c10091172b0d23661108223010200bc211489191221e3c5e940018002479a46ac0012df5234600094e2919f0004abc48cd80024462465c0012a7d231e000950291870004a8348c18002479245fc00129e922f600088ec917700049fa48b980024b5a45bc00125a922d600093449167000489048af80024c52456c001233d228e000925c89ff000427f489f8002469a44ec00124b50fc600083f0913700048f14899800246e244bc001235521fe00091bc90cb00048ce48638002454242ec00122b100c600080308107000404148598e220572426c09d08c9210e16f949a90831b0c35f9632843b1a4c345821c905f00042279182905b49140d981a11e8d046e098811a8e9f19f43a7403f887600fa3bbc6650eed206e3639566881b00e4a0743cd8d9a10320eac04903a9098e388826282a70f340a9478f8abe1e3a409c72f18712046369969c844f089c9be480d88b62a5a405c695284915b62b1856c8fff0eec9b841e9885a07a213bc31104ed01ce2318072807b111401e474381be1d0a3fdc4f92d2d1fce38595a88e9f196c42041d583aa1d3a3f5c6452c791ee633b87b88fa31b349fc43998da60e623e7c6cd27fd1f0e01d93e88f7f08d48a647bd851a54723d7c1b5025a040c292800f226900fe2d2803e8f5b1eb44ec47a78f4e40540dc8e668f5b27041ce899e8f4f06940d18e868f4b0e9c1d28a128f430e7c5ee479b873e4bca23dc14908f51e5e27c85450a191e561c281588efb3744815846d20391dde12a839d243e1c5a3b9c10928324a7a3acc3b5076e0dfc19c47078946128422480f709dd1b562538c392c0215d44fc46af860a0c1c155826d1351103e0c9811c801f1dcc3fd80bd001e103a354c13706460d4a329c03501be1d4231ac25305d2218c3d7827a8c5b04240de88588c1713e490d45af8e220c44a18459780f601e4310455381a21a541e892a48a33113c9dd44eb886a10f487244d7806e00d46c544b1939615ec4e7445791124fca1f3c8310f9e1b741a78b7f068e17ccad64395856e0ad483943019cee39bc1598e8485633c140bc8dfc855f00a4016816084ef0ea419a42718ce6097c05582a284df280c4dd83bf138501d601c933a80e70994067809e80e313642688b0080df19c414f82a503b2081a02cc0010106479412586fc8083000407e88ed23ca1bf201fc1390a3606d429d920b10e100f62958703005a109200dc34128fd006674682bb20ed005e31b8647054d000600b826f0002231c478803f04e200f400c8001003601cc10d8041125624f446388e1061e0eec02c834d0fa2)))) (q (q (ReplayFast.packedGroup 6 0xc8c7e549e393c63be41198ed093c708c411c8ed886ab309c74b8ebf1d9a3ae475d89e3026210f403a87d906a9309e07280ef1c31306e73d819d1c591bbe3778c19833e38aa4ddc74709ce1a444b480790892303ca4b94b527c920b64168e87202a066c7b5441592b210520b1c095037e058a075c0eb01de37524c8c99110ef21dc5ad460fa2ba278c307875a935304dc09a812d1e6d183e4dd89a88c13345c68a86c88c03183c304860117cd245e026891698030374600804d01053056379874a931306a44c481a1033a3892607d4990e8d30368a7951507b10d561a183549817302c87e843321e1302e21e842f21e530261218249067926666c48e951d623aa470b8eb51d5e3a9401a8c09026217744cc4c0981be03ac7244c05980a039c0778de4980b37040758fe89807226489146a78d4e395406f8dc0980330046028c0293bb136426a89dc980b03ac0728d7e9807373406f8e5e9803039c07780e11b052ffe43f8511022625ba5fdcf8b1cce069c7a34bf79d8e386476583651d452eae4c28baa97db4e542514beb836a3cfa5f1d49b11a25a9c2774bdf9d1e066c7b84bdd82fa3a325edc13b025e3a625eac5a30b5242625e9c2050671253e4c2894e979f4d8c9af8e7490ef17f443b4991932218145384bcba27e1c343a04ad18486092419c47779caa06d479a46ef8dde066c7a946a781ce03846c046a59dba3b94774877715a112c625889c88c4b1a9c31286a497933ba40be8fe48eef3b7415d8e1a8ac32c5c2b08b468c270ba43bb8a44889b11341f482f10c26108a5e3c09501fd138627084f0943318ec32684a08f8f1f1c50c4bbd85d229625d8cec71d36066c70f48558b9e0ce45de8619176221525dec68f175d2ed6b5195ff10fd2ec6035840111852ebe22695db11860fa420092b50be1232e387868b2a16232a571c13515c52eae70b8ea303363a525d3c9cf139615cc4e64a6184ca499c16d46318c62136452fc4d11651242652f890914c12e7e0718e5e91ff2e7c47f8a18973f0ba43e384d1149518c6590863116312e66029844101052e5e0128126972b251c896833a971b3c5c0be90f895fb014457e4a378c0a17d451b4b81859a0f625bfc0451c692da607180e91afd2c1e37b874a87df4af421083ef0a212c1655a80d68ca7011458287710eda1d7c329803b1b312c169b094d11b112bfe7ba819b1d252bf6461803103ae0cea571c139025a3d02570c12f027a3a7256dc5c10c721b14a94833895a71c3c9f04ab394420ba45284ab18a0a582a54bc0f712d11c76368855d0e391f56521874a801300ec1ac87d50fb21fbc00491ce952701ac1024a7785e61d2c3a387010a9e1e5c38794ce94eb168c78a4a738286049a534c1bd237d291e624830d089e143a521c7010a9e15140934a358fea29724f9ca0f13e528ce08495ce945f111429581430aa1283e387870d0e8d280e2bc8ba693f315d42c08b5293e735ac2d48cd293e318e4324849e895712aca7093db03d127ae6e781731f09278e02480451ca527864f089e3046e08a483449e393c2416c116908293c308ac11c823520c127168358229210926ee11682391fad26a67ee822b1ff9266602284ab085e02fa1a9c12d0682006ca6a8352932f19a4ab592a093270c6440d4369898a05fc1b4499196e6136426a8b80931705bc0b98d8a898b48a426249899e523df40cd8e46835326240d681970352389a4c4c51d032a064c7184065856a01924c3c16702ca36824c2c1990c05260e4e789a51392135449a4603930606bc30149839c7e06d4791497f935e0734542479d9b7e362c6d18dc31b7a04b41a1822b06461e724bec0dd1b7e372c26b8dc11b16368c6e48229025a4fa2044c089010e38fa17ace551ca2399472982f51cb925e621784a90f5d25de74d8f2b02e23dba3f6c4af0fd925ce25684a91d1525c69c494b292df0ff4018496d85560f624b4c44909e1259e81b81711d9d19961ce82550cca50b41b646d98bfa1b62239c659107a201c23996570d3d259644b9194915b581c45649618d1e4c6a3f8c4f90a86143a000c04d00011fb606f87ae88230f943f687f1274e1042183c24305160c1a0f0c0531ec244dc27c85450f0a0784459495d88924eea4acc139027a04fc75f495585020a4ca48495388a213ba4a7ce411eee066c792494b9d5a3df40bc8db09293404478481651f5d251e0ef821e928b045c91c81930336392a4a1d01908e2373247bc6e111ee109249ec9fd1756163c5e749379f7216a47c549359cbe3f6415a8fe8926705444e2492b89ea24aa498d28d2c6a02042784635841e18d2497c5b11f7124ae0a891972ca123fe26c88fe924f05b40b38ec2922f03d404149019d9e3adc0b38da091d3341c48b482b904e59144e148278292052c58347f3920223a45018bc70b162f5213dc8271056201c3d8888f08ee09ec34c87f2924b01441208082924716a478c47bf82761efa490c1412cb1247e0ed82089233341c3648917a58a0582488c67d0cf619dc534490ba8f20bc430548e991d22ed44f948e98b2249aa469c8d31b8e40040c28ec291a723a40bd88d2921329cc2688a6691ff1344517426f84de0f1447f407180e22bfc26a8afc920b3e647dc869d1f8523be1cd88ee92072b4c1df8bb091ff23fc5704901920216142bf85791779240648089f90ae6) (ReplayFast.packedGroup 6 0x495469cccc313f612c2654c74b029a19c416f8a99188225444f685c907b127ee43e8baa93db1ccc38781c307ae035c12f9266879b32a44eb89ed165227f41e689fa98831d2c9e193bf15320b7cb5f8d4112a207146a282851a7203640d489d7188217f44e94c419882351e65489ce9a8b071433882a304b24b6c68d4951828615444a887e69a83577469fd337273e154254cc74b153234ee338814d0b921c3c39995f695331d2c67b82df15312f565ea8b569a734f0c34996269533172469a815c936b0b7c0a18551136a112c582873d038e191454c81249a6f023c0ae8161021234d655a9536990f278464385fa98cf34c415784089883374c81a81751f112a7604794b08dd30a2424b8c668c031c3cadd95f1188217a2192c601189a0c946218c87026e1ba434e901f204a11ac3e146e99fce3fbc72a86e9095e2a72698c673094134be43e8f1d1a5705f40c08d9e9a5305e40be8d849a4b230c1d94d21929e12c268fc49d08ca026407f801c9a3b1a7491e4d1b835212c2556c70f17de1ccc1bd83392c16542ca584a9d955a2a725e3c3b302ba582c0fe956d29622f1c0414d15a9960722688d0351ba6061c7664d0f830e370267ecc4d206a061c6e945558aaa294a426c84d2b3633f25decbbd144d3436b1b803094cf1a4c16d4a3fa07e41f41918ee6947b2af426c8ac4947728fc51d8587147929965328a6714de161c536491d920e135448e4d0b853653aa684c54d0a7e4f340fc81ff272a531418d471d950e29ec542871d1505340e575857315d91ea631e87a891ef1c3c47b8c7b2d4e526a3f6ceff218a432c7af8e7f1bea10cc3f64cff88ca33f627d851099f7141464a840899df195c32a8b66955f2bcc2fa8af0955b2abc3028aac8bbb341434e8054817f33bc85f90cb20da42948628eff1cfe0acc09b84330bba12bc01b80e3017d2cee59d8b2b0b0e2d2223ac475006133e621c843321c52fe60a194db0aa20204225952b29b124d63798ce48bf733bc626902d126a3fdc8118e5f17f231b47ec8037026e10cc2ee80be864b2adc816431f8bf63ae475f831f1d810c8619083251dfe0c8c8274cf78286532a679ccf31d8d1ba675e86e91fc12fe672f84af20450c861928321063e3b5202ac05520a12fc632b941b19e12fa65f88bf917d133ce7fb83231f993386328849708c92a262de8c3f12d6338469a8d2115123592678c6d32d190c968258ef3064a4292677c04b009201147354ced8486557c17f4ceb85160bfa672c4532399338e9508453190132fe01b803b006a3662628d43903f21444b51887e980b53649c58c5096ff0fd4001870f0516090c960939485eb0bd46bf45ff980a32fa216c5ff09d643bc21690e89353012c5bf447193523a5c0988ebe87cb337c80b9023203240ac6e68ff71e7e0f94238823502624ab24efc9dd13bd337e02580471ed92a560e181a9140925ae54a84d512d52ade55b947b16c933769d49568995b186c6564cdb834a067c7b44cd9844a08844f04cd781ea245c17c80d301b200a404c8cd5884a49e2627cc57189d332e2de8619291533267bf8dc902ea4072661c603096130160768c04844f0d0c1134cbf980a03c40748dcc89c3113c28894bf09c132ee01b8039006a363265bcfe5036e3cd2656c2df23b61542654c5a90b4643e2652c3850d9132864d282e9133d326eadd88db2281324e0cc819f1e5d253e4c2894f19261a7463b4c37889e1382619c4c3088a31ea60cd6ff2dd2288a5f3c095098d2f265f38bc897d7176431b873c97cf2f9c5f5869d1e0e05f486b4beb9e1605f486e4be7a0261a748064bc997924232505cc190eed281e26a84d916251836732860d1e8928165058a070bfa2812306c1b3202513ae21784ea8bff181c30685ff17cd07560ea89fa94133b1c81589f582e23e0a1a2c345215e3d941a19070868b0d147ac833f1e990d161a0834520c926261a0834520cd07565048a0713ea28142ae92a28117406472f8f3f1fee3e0c801902d1f9a408c7ec808b020e0c7c2e283e503a906a64c481a8941718145054bdd97622fac0d18bdc97d72fac72f49b5889e03eca4c84ee8c03186461b86011ff9039607284dd288630cc4da48658226219264ac5bf24452ade3028ab69927068c7264c9183563e0a3d9c99f135e27643d989a4991f3d0c79183651c4d2c16079808d160a4dda63bc19918ed315662a907e99173cd434e8f44990f3fb434e9034990b08ec29f91749873011c61c4c8383463892640c6210c32091caf74c7d93ba273a63dc691098e130c230842498ef067c7954c3b808e30ea639d4ef098611925e7c0ed179d14769e18693251906a628e81a91c7e06cc7914c4d989a3b1a636cb9f179d31a60cc8f2497b704d45ed4c1983463062633c3f500060a5c14e82890ba652f43284c658e1e316e1bb86c8973f03c45cf4c57846e08bc11a877f2099315634e90b4989f1dfc627491f923e0824628c5c10d911dfe112877f13c1313e1188239208d313675e869d1d99311e772869d1df1310e7f0869d1ff931061f68420987b05e46fa4a89863e2a1c2fa8a88963340b481590191b9a12742e28471163121b638786c9239221b261dc04b00923d2a61cc049008a38a261bc23104723f42554d47704862aa4a6c4c339ca20c7c72c4c3180a208f40414c27a67a36f22fdc5fb0642)) (q (ReplayFast.packedGroup 6 0xf342a782f3043a2b4c399854d07de006437b86f30dce1ea42c4831d07520ce418a83130a82181c27793e500ce09c44b746078f5211c4af88c67079e337c3f4889105a6181a448c3cf19be11c4111860793c217fc65d8d2f1bda2cec1ac860722f11fa61e78bdd1a8d162665d87a9079a153c1798ad30e6615341f7873f0dee1bcc1d98bef18ca0c0c8ca850509ce0f3c1f28c7709610f3e91e869d1a5d08761e6854d0e7a006410e8d53276a2c14a8986f307de57c42a786f7079e0cdc18a912d024e072462089bc879f0f342a6873d003208746a993b5160a544c34986470c6e1bcc1f795f105e6153c37b870f15a607248ba802107de0bcc1e793952716076c03c858901560ff405f80308b1333eca13838c879f15042888389153a26f21c8c34515862b142b98ac0843b162414b83cd0e7a191431b86f30a9a0fbcaf882f300321cfc2a786f70e1e0e441d4960b03fa07dc27e8505043a32fc25184e7024e2f1c5e481c5247a34bc448869d034a0f921c8c6450c6e0bcc38783912752139c9c58bec87230ecc8ba86930c8e0fbcaf882f30e1e1cbc9d683910a221b24204938b06fe0c640148079024e54dc06b89bc872317fc4f0836b0d8e13f42828391024e32fc2388bc9187627749438191079e13ac26887510f021fa46268c430036322a3f4c9ab1a550f3e61d8471197e17fc4f083e5068a2e3467c875d0fd20f3a4eecbc9039226fc2b08c86937f06942584589879a1cf431b864700320a8c58286930de615341f795f10a9e1bdc2c48339062a0c4c09382230a824e4c0e4830d137b06a44484589879a1cf431b864700320a8c58286930de615341f795f105e61cfc2a786f70e1e0ecc2c485110d920c349c98319231e049c0d481c5112348f45ed89a70d3a0d122c4c3cd0e7a18dc323801905462c142a786c709fa0e44047858922891586448856b0ac126ae34e85f517a9269e4df85f513791abe26c8b1a8c0308f44a340e5a72a52f41f5889b08be3492011d5e9076500661e686f70a9e0bcc0118ad30e6615341f780190a7a1bcc3878d51160a03e41468283052a52bc61886510162120c2a0851103c621fc03591851aae0f5c48e808b867a0c844bf808a80470f3439e86932742191432386370de615341f795f105e600642a786f70e5e008cb3c8cd71aa203e414691851862089461d8601093635b40d486af1ab60cf4238843d127a2fdc072831f191e00dc4ccc10328c124f62d489ce8d5f0cf4190834513551806ac38d1a80470bcc2a78ad280330bcc00c83cd0e660a4c2a686f70516153c569870f050219444d393590de6180469b82910dce09b4688893d05560b141e982fb05f25afc041801d1802008c639846708e234bc4ee89990c061e74357923a933321f42d489e3105626624eecba927823e3c7ec81651dbd24f62a782f315a61cfc37b854d0de64e8449e849d0a0a31941ec493d92224e8417194bd0a820ce45c98d2f163213442fa893d0b52180c4ee4b198d462ea442f8b190ea620fc408897e9a23341c1bd9620934f0bcc38783d707aa548cafb81c280330f34379829305021804148828b0e7e153c37b854d0e7a1a4c9d093ad1b0629dc66b8d1b274246a4204912b00321e3e6958d10803337fc00c84d10bea24f42d485a1249100661a28ac5134e1e3c00c4d838e7a1a4c179854f0e1e4f84b3c4d2b9a563c740bc8e0e97533b547e681791bb12e269cd874a94e356ec210802f043513465388ba914e213445c44d219a42330a6b3c6390c960a926b2cdc51ef605d48034d639ac635946fd81831c1d35960bf818121a1358e6e99009031640d2620c1c91f3a05721e6c3cd188253ec3a54c419882359c16f96bf079a4efc6b181431b0635446c283658e5e0d926b1c3cd1b06359c16f96bf079a354416f8d85277e0bcc3978d6306cb070c1b2894f140a2f6a6b1c2df1ac60a6c6b24d859b024e026c1cb051aa13606a08874a9acf0f346b34d6d8e1e023c1419381092e1a4c3998d072a6e056a6b3cd51052a3596396874a9ac71c3c9ce8127004a042c058939529e1358677f81651f4934160e392fd1a3502fe6ad8d61017e05ec0c186a50d3a3c5205fc9e11a0a1a7405f4d619ab631346af8189190d356e6ad8d6102f6060c78e4d61a1a205f47814d5f9fc61a748014d5ba0123b340c490349ab318f49804d57810653148ec830302c1354e31b96149a1b21fc6864d519aae35446a98d8b03163b2a6abcd5702fe05ec0c18d9c9aaf568c0be81811b29354e0c4959d1ba135466e2959d1d81353e1ea81c89a9b402476681851ba52e3e30285fd171d352e0a6874a9a93524c3a54bdb97b635247df81651e3935260be816b1d692f6e6268f8902e240d2300d2b90c0111c65ed84709a8f070c2584d4582864f82697cd2f1d9a374c0b68f889a8319b43e882a29a6f11142134ca9850a4bb254cc1cd10ed0f962ff83e51fd127b69ca849c936b3e0c0b68dcc879b2a6414b828905221d2c16f8671029a172438789b50e6652bc3288b050162120c88a8511153a2a544f683cd18834ae41f792b6879b0b7cb5f872f0a6e4efc1b2894f156e0f321b2c603140a0d9254ac14315a526d616f96bf0e5e4f0c69b89b5277e07148c89377152a06a46a383659f1240b481a83651cc92a66620873315321d2c16f8671029a25444f68ca92636) (q (ReplayFast.packedGroup 6 0x784179888683af0a4414b83b3049e20d4111408980321a4439e873f0a9e1bdc2a686f303c21c3c17981d70156116c33980ad23664f74328825105120a1c141825b0112141443f81d900d601345f14089a4de0bcc1dc870f0a221b242458309247e529c19e8d5b011248f4190869b151e29ec1cf871c83af0064348873d05e62a542a686f303c21c3c5e094632992131c63d863d0c9e118ca5980b100f203e43df81f303ae2264a4b8d0701121c123dfc1e1003215345e086912992131c23180b101f21bcc31e873d05e62a543878d11038648f45ed869d0e0b2f745d342858b7e16f432484250509194e80185a1200d145e0bf8db6844f37e40b38fa882e735946e881731f0d078600c86910e1e0bcc0f0822708b619cc9ee96a1094619442a8840707fa097c12d807d00d2188c018941f2b76145a2e4cda502f23a7a28bc70f1a0e2adc697422783c2089c5c443e5989a33f40fa869d065b37340c3902a844f07846a4839310860bcc00c870f29321d2c69d8a95065a114ca6d93bf00fa176c3118705044e34fc1eb82c907c9089e17986710bb24e5418485c910ae09b46a082a304a2194c113887d0f7e145c53a4227a4be089c28bc5170f7d089e5d48ded1fb233cc1134517947a168426c85172b211efe58b8b4715de24ac59c465396b62d04200c573169d0cb600c949903c21d2c69d85c9108607e469f82c5059252cc61941f9a47a34bc34e81f910fa29d47588b4702a22bba0fcc9b51899078617980190d221c3c2a7873f0e7a2b4c0f0845b0ce646cc9ee84a30ca20ff49ca825f1aa21a4438783b311860f640268053112107862a786f70a9a1bcc17980190d221c3c0fc81e1065a146420082f10a820cdc37094b3047a45d448b95b4880349e426195b30486245a196c70f053e356414282f10a820cdc370917529650a16348865283c31a4439e854f0a9a1bcc387866d0a7e4f34b4c81ff0802078428c827f122e118c63982c51115078633686910e7a3564152918b04b20f6412f869123161bcc9e681ff0a7e4c3439e873f0a9e1c3ca4b89bb1a120784aa741f98032153c17986910e7a2b4c387894703f20a4c9ac8d1107c907e62a682f30de61cfc00c86910e7a0cb44a3854f15a61bdc38781f900a60bc42a085110dc213ec27e94b3050a0ce45f783e528ce1ebe91e8d2f0d3a2e9c63b8c9124bd0f965d3829993f6180a142c299050a075c45a41f98a9a0bcc379873f00321a4439e854f15a61bdc0fc83e50f52194e9f2927887cb0134179832d0d221c3c14c828519523444a4e8463297a144443f81d7187632fc91e8d2f0d3a33e44bb83e51bda067c43e8a750f7d0cb6986853f0766141463241f98de657c400c894707261bdc2a782f30d221cf456984710e7e1534253870f0986132c883949b0c7a1ea403380dd1a2207940fc94bd0a2221fc0fb877f1a5e0cb491d925f22be180c32987af1f0205b46e541f985e64c3429f81f91a1a0ecc18c9394928f153c17986910e7a2b4c39f86f70a9a1bcc38795f928520ecc98689711122251c0268519051649e4463833892e30bc42a086e112e20ce24a3c6910e1e224402680c70106526c0fe87a924f1224626581c30c7a3442443c74b10d319c439694af051245540584395872a0c0242bc145240a1542382c6710e5a0534348870f0b9e32a42318c508da70cf44d7808906410f3e4e989d1134a52ec4dc43cd85660adc729429b9b36060478a40bf872e0e9457c401985360f3437980190a7e4af4af8926f09ce4f340ff81f90b761c3c9ca8505261a19b42a786f70a9a0f3c14b8b05050e518c04180a71a1a043c0868319128e070c53383d9017d0f3e6a886f324de139c2dd873f0a9e1bdc1d98ad318ca21a41bf83cf068a2afc560858715850a6e1e686f3003214fc98693cd16fe54cc6a8421d877628f20facfed1a1e3af20ecc0ab015a53c2044cd1d1ab5008e19c80228043070c690401980320f342a6870f05e6022401093a909de139c9da80670ce60a7c6ac82a5094607649ca83fd040e0c5445d4021879a1bdc00c854d0a9e0bcc10e8ad301123544399870f0536008419b833d0a820a1c24b4021815a19cc0558b050e660bcc38786d3050e008432884970106117428881f509fa00c2369c6730e660bcc387939d093646549d5939507b2162638788e903850a6e1e686f30dee00642a6854f05e6087456980891aa22c14399870f05360cf42c4429b85e60a6c1438651295e52f467f45898b12144420486d323523482369c70f07aa33ea2c4c58910ae330c4bf894f064216a452f89de8c0f25fc41f8321074a1a7451f458987aa039654e81c281130e4c1e6854f05e6087456987330de615341f795f100321cfc37b870f01120a741448297160a1ba49d985410a220ce455684f3038648f45ed869d17ba28244d3897f107e0c2c369870519e2221c98589d28113087439982f300320f3439f854f0dee1534379870f0b120a1414c86510112582c0fe81f709f613f42828d1f09de139c0338896811307941798ad308e20e4c39983ef2be21c3c1d98bef22ea008441a8c6506062784072891109f612c426693a909de00042738467011225fc41f832d17e1022606e8cbf187625f48af8cc901124f143ad432d92fe20fc43e86d319e22eac443832d134d12c624e8465079e02645ee84b08b13) (ReplayFast.packedGroup 6 0x189c3cd41d78e7e15c40eb8d5087230aec82f41d78e7e1bcc00c83b5106a0bfc0eb837b07aa4bf42b884e70f5d075e37b873f00320edc1da83110672079427386f30e1e1cf49e180230c6e19040eb93950ba21f548b485610c620e42011c3b50046192caf34023876a0edc18896752bce4b849ca80230c7e22e42e88a9292ef1c3c68395f707aa056a432c6c50d8621924a7cc3f12fe22a24a2c16f1f0d1abe46183368c63134431894710bea1aba455c34300c922a62de8cb9198a31d465a967b0a4a0d0c56a48a7808e26a23cec6930e661a44a9b460786260ce2269c9e118761d7a210c985128a3cb21e7cde502f23baa1aad2b914e257c218dc94f0c050a360cf8c68850f30dc24e4283852648b2119cc4f18ae40f411990828163582c602406f89a6136c4f2404390fa3acc0b38d9c80330064037804305be02c43e893808163006402187d10086352c037801900860b7c058809304be532438785710e3e194439986911a09075e3878d0683a305943e18c9c80870064281806f148e153437b854f0086075c047897d08ce19cc24280ad03a216fc2de864100061a6c38c84211aae11c400a82250f863314631817b1a6507463878d0703a2056c34987330d22532ca9b41d78086075c0f0c98f28dd075e00c806f0e1e140c28486f30e7e14fc0218571090a19cc37b8a470d92075c1dc873327a6456c12882870506096c19e831b067a078419080bf0bb9075e38780190a061b2403785090de61cfc29f80430ae21214055854f0dee291c2ac93c30e7a526469b8693160a0fcc0e394cf0352229446181d7079e269a0ebc28d038e32141e7898283a3456cafb4055867a25fc20d860700a9010e39f86f70032140c037870f052e010c9c986c9067219045f7873c808700640378503148e1bcc2a686f70e7e0a2414b82910e1e25dc23381d70e664f4c2df85bd0d8a522c212833900860ecc41a83d5129a25fc4da816503a1075e00c806f0a061424379854d0dee153c39f8977015a1214055829705224f0c39e9499004634dc3208b0507e62b4c0e381a906aa020c461824f03be075a1aac8a71152161c455406f8032140c387806f0b7a1a2c8a0835527861e741c2874b110f1c7cafb479d8f3a0da23e8c56f0e95131676381851b990da61b484c5131657d4751479d80320d54b4947658dd63a9a291cdad02f23aa21aac0190a0601bc8a092b90de6153cadd81df06aa30c411e82fb04350d561aa801900de1bccadd873f0d1616f43878d59053e4e249d58570883727041cf89d886ab0064281806f22821bccadd95f10e7e1a2cb5192b90a121c3c2b885bd0ce6459c2f4849f22b6097c1d988c308364ea43e8428f93820734577427fab1e37ec0bc8f0283db05ec0bf8d9a80df006428489710a7e07b4387827f0e96183c0a6871f00de5c34978828f1a7e1a4c55a873d2bee4bf49ac84c506d2262c3018a051f110a3e03781ed003209fc307874b029a5c34978831d0ade210c38f89710a121c3c6a995f7152a0da4443406f84fe00643a581ed0e3e183c28489710a7e140c387806f1a7e096455482a684ff00644b881ed0a121c3c2a686f70a9e148c3b292f118120cf419b81f7062a245c4c6828f148625f41aa873304fe57dc22d847d112e070c3ce88a4923b0734a38479d8c06247463b47658a46153c37b854d0dce0064284897103da140c136870f0eca2aa400b95b3152a25f43399435232a30c4afb879c934f0c7c30189ae8f3b0da43ce84c51316061475145238e7e153c00c850912e214fc0f685590e1e359c6ac829f1aa61cf454a897d0ce64eac8ca849f2bee148c0fe89a707b1148e64281e506d2148c262497d803225de39f8570916305ec0bf839f116235f46c882b514b5148e291839f159e2dbc5b38a5b0bea083c7ee452395e62be42918af092e31bcc9df460f81024dea1e7c97f107e1d344448849079d07b600c8509197e140c2ac826d0e1e0e4c391897705160a4c140874b182a2c1c373854d0a9e2244233835507721ccc307831d07520ce418486c5062a0c4c3008ad31a22194423e889700d6013460081c303da20fc32b8971130a2292307c70f076620d46328bef07aa0ddc001894d25fa1b8400a84710f863314631816519390d5639e94990a7a12920f6c4711f8a183c3bc879903da0d54763497780321c8c28485030e1e25dc233867312fa1d2c60a8b070a9a153c495873d135616fc2e086c50c92000c2128339093e07f40008be301ba085497794cb292e11c468989bd8f86331463189bb82f2305a4dac00318c6316409d87c293571c3c49583a90ce62b4cb0586c91a221ea4189849f2756088c1ec824f134f00040e1497d92ee25f400c488397d221dc32b88830e3526660b281671b3d25f633987230a12140c3878c15076614fc12e82a3180a25f46328bef042925f639e9499275212924bbc891003125c6479836f111e223438d893883db0454008810303da3cca4a3cc4d22de11c455a81bf0446183c2fd877927aa322a495c6370c8e1904b0582a291231c8c2b84215adce0854603488b9186226c1d9488788e217fc65f916f189a457492f804713310856b7782148f7f4a8c4fe471d95322812382c18102d636ba34dc5bf0c923352336c66d287107865438a8314f62a3c36886628113092c48b401981121c3c00c869105be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c841d585bd07b2086416982cd0ca2093c1f88d38849f16f428886c9175e542c69c40918012183cb86827f049e0024307818f00320244671874a84ff09fc004969284ff093c004860f031e150413f970d066d09fe004860f2e1a076c127818f0a8225c400482df10860ce4183874b075605740fc424f8012112c2a881450a12183c0c780190e96093ca7d8090849f00640048cad0e96112c0c781db25fa14244b882df10860eac1278409005256ac06a87e8849f1d2c22591650e1e093a0edc1db031e002416f96bf0e1e1d2c2b7866f093a128422583fd08be154403488c312f907d619e83370b9e150202ac1f500aa06040be8d9084fb262c05441db84fe00240c7860f00321d2c13e85090e3e5c3419e833725e202441b486c503b60c5467182af156a232a13ed4fb04f909fe004860f2e1a00243a587230c1e063c13f8453277e0fbc34593c30be22ad4a4b93890c0d09fe004874b0e460bcc0c783ab0e42006465688430e1e09fc39995f703f109fe004874b05be1c8c179870f0e7a35143ce427dae1a0242127cce315624642105c27f1a99080e3b286eb02ce36420f2d2bd080e4ada0ebc1791b71063e004818f00321c3c0eb856f282219bc16f83b1050e5afc22584a10aa201a444d897c83af00243a541d19fc6067c7a8418f8012215c0e88733031e0024307884300321c3c656836903ca1d2c6a881d70a06142438f9545070a080caad86c9264e2a220f2c74b0e661c3c1ea81d79aa2221c2dd8c1119950746004860f23e6063c00481d706d2528c004818f03ae00243078019195a0b7c421836924f614749e182211a6e25c46a8850903a1075e0eb814329960da20ebc2df1a69063e448818e83a3278461c85ff278632fc0e8959703ae079434e8cf9068a17ec5d88357039a2b720f2ccdb0c19075e3778cb683a3278463e83450bf60f3c4ce82e91345063e17980090c1e210c00c870f0e9632b41d88721031e4bf40e8873306f20ddc1bd8c650ca24e5427d84650962009caad932683a3002400c8cad10864f0c4b88bc9137e0f920c7c00905be210c00c8cad0bfe1d2c39083b110ae0bcc38783d5278625c469b818f06fe055c42691c901ae54dc5fc939517d60c9455b8d2a831f0f5441a81c7038a035c0a18b96815302a40c78d9b02ce3ac20c7c16502f236ca054cf831b9a05b4763408b9a52388202acde702f23bb2011c603123a324a010c6390c92126a004c6f3004249bc39f86f70032008c02a808b29e601e404880190046022ca7980dd00ce01e4a8e808f294215349da86f70e7e008402a86f324de119c373870f041602a455a818f055e0584a66802b0212341ca0f87d908e2000c2848817291630fc4a689b500122eca0c7ccf71a9d02a60ad8d072916028661f897e8117006437b873f0042008c02a86f324de02849d4808b0123075c19b408b80321bcc37b854f0e7e0084937802300aa022c05093a900023544284850302ba2ad417f870f09d633dc05480908143006401080230116057455a82ff0de60abca6695f10dee1cfc02a926f08ce153c373870f0bfe35442818509197e129439e94cb037e11c44f886c90122075c18e833d062608948b489471876063c31840918e1e1624364408b8042008c00c86f70e7e0154379926f08ce153c387883525e233dc17f808b0a06142448f809127520004246847d06aa08846a780a10e660e1c32880a998223062050d2f105fe234c05080a9123a09fa054c31f05ea1ddc15b8a3a81431ecc59d40918e1e129439e83850f361b22045cd5100ab153438783b5076e1f543ac837f0e7a18dc32286412c164e5428184a3276a126a011c6f30e7e1bdc2a68019004625bc05093b529420154978833d11ce0794a9981c30636273c3d680a9051e20fc4cf865704aa09f43d8845680ab25bc01186f3004249bc39f86f70a9a024428184850932022c02a81e11529015600c94a1276a0154a2082ff004a1a4c0f0886c80ab070c387891f06361eb402a80a99abe4022045c70f00321bcc010926f0122140c48f896f0932121428494a10a9a4ed4011873f0a9e1bdc41a93d103a20bfc1ea92fd0636022c21395bb22820e0c2f4408b85fe52849da95f10446093c04589832de225fc41f806701521e942ee8358812325bc00c94a10a9a4ed401186f300421cfc2a786f70e1e0bcc1f789a703861b4ca2096f305fe54cc048823d0d2620d424b808b0ca62eac4c2860302fa05ec7d446538f5a273c2d486528da700644b794a1134e15349da80230da600824d3c2f315291b4e379926f0dee070c18d86d3038645a410489a704c2299a4b7c02306d10746948873c80471bcc010926f08ce1cfc37b854d00321c3c1da83b7004620d41bc837707aa1ccc17f833925fa45a423895bb13c234dc4b793b529420c6c4d393d300060054a4581d1276d269e17f89a1994248f24c5d23d0d3a2f6a4b7c98b2d7e49a4033889d0a060bfc91e8a652d6e2acc17485790aea26823ecc2f307de341c1ac44eb8412247c01394b086b3225c4b78474831f13ac0c791cf0fb21dec1ac8c55188e4ab40098114931725f4281850913e24b824bec2f313d9239e19b83151485075e473833c80431bcc00c81d701660094abe94a12ab2139c2a7812700411fb60bf8de68fab0dec1da42e18c960b823cdcc11291518c60f687ec8c4f) (ReplayFast.packedGroup 6 0x2adc4cc81d71d6d0df603680690aa10dbe7778f210d3a3c621b2c1951d0d0d5e2b08355a1f6428434e9102858b0b144fa8ec6868b0a44abe419397f6064c727819b1e610c96349931a863716f42dd96c117490b161628300832706540c98e3c850f0edc1da967f25c20c442de8286860f3bbc34e8f208087010c28543019f6e3c540b2902a858b05f40b58eb0853340bc78c81651f710a3e2b08f1f206e05947e04287974a202430e427d920a034c0b28f1884d305947774261872a0c041c8908c849f579c1da41fb9dde063e0b28f9881a745247f840a192fa140c28489f10d91008e0be818302d63aaa00cc331258100260fd80d30636063c0fd85090a06034c2278c49004600243488019182a2c1c39e87d502ba1c3c41a838525e20bfc3648785123e028460c41fb831e008c0ae800905e61a44069844f00461c3c39e837b070e4ecc6a840d3831e008c004801903f61cfc0ae91a92a820b7c307970d01a61424391871f106a4bc494f821b2ab6130c993844529dd07ee348874b0a9a1cf4069850303f60254127810f0f29093e38786c922821a6a069c6910e1e0bcc683954123b2056c44c8be68047063c004869100321c3c011873f05be183c069844f1086154422d94110cde15bc034814305e6194496984a3080e0ff4a87824f07620984b53912927862e04add426185e6443404b826111862ffa127c37d04d2099c5ff40d38032008c39f8cad0c1e0b7c0c78009059a034c97e824f08a64efca6d86b30c4605141108669059a1a44a7d827d07620f640398855060d09f633482cd0d221c3c41a910d05322682127c01900120b3401182210032002416680230e7e32b40c787ae84431c8c1b440d3a9320022011c0090d22006401182ff106a0ed4069844f2ad203f460a823d181256ec39e82c911ed034e17f9499058a0b246198c152b75008e00c80d3076a008c3a5854d044231241b442218032034c1da8009059a0da2069c0230012140c2b884670a121a443a5873d0a9e1534583818f00321c3c41a812908e2093c624848d09ca09f400084b901a6443411280970d8a08841db838e84fb116c348870f2d4e014c3b7889d07061942127c2cd13e231941b441fba47e15c2011c019004652841438019031e20d44d0923d156615e4b5b40238e96002417986910a9a00643878023076a09f412784e503f60a1a127cbc106d107ee96993b280470bcc00486910e961cf42a68b07182a063c00c870f106a09f401196a700a607ec45b85110d9244dc244838322ad07ee1db8377051d008e2788bc100ce0da4348873d14ee0bcc1db824f18ca0ddc19c85ed09f613f4883803103f6008c5d3427d982a002400c82cd04f908869708003002a26f20fcc1f90442060c3f642219b82062c7f641f9a1123f8c0c08de0831f08840c781f906371cfc2b7884283f3063c11080090d2207e43878c0f037e0f542b8848d2d4e1dbcafb428586120bfc10c8ab324c60a143db88330b660c6c458836f063f47849f9431b95e62ae452295d9142d0a163ef875327e6184c50b4219850a08646c8817f1dcd0a167f18dc1030a3af20c7c221089e0064004818f03f21a4438782f3050a1cfc42185510c1e116ca08866f00d2051425186512a160ff4203838107620584461802b17a50a1600481f90032063c60787d51aa108860fc80090442116c1924221801207e400c818f0442142418d873f0e461c7c1a28445050a0d540df93c3132e4efc18f43558d221c3ca858cf712ee07221a2c00903f2088418d873f0032063c3918509098606fc9e193bf19c60c7e55b820a86370c6c3a5854d05090886004869103f233dc38782f3064a18f418f872d044212f468881c8844300240fc831f0e7e183cb868019195a063c67b84c3037e03449e18221277e01541f28ab32d6e16a42b9834515810c9634884c7037e1cf218fc00903f20bcc18dc6910e1e303c0df83d51a0e131c31e962083f307e40048019031f528416680fb031d0b36a508691098e48fc23180b2851f1c3c19c966b0dc107e6147874b00121a4400c870f03f2210ca08845b0ade19bc179895109c219440e181c50a0a0de416882cc83f30a3c0fc969306d107e6147895103f10bd622d866f094107e6147874b05e6183c004869100321c3c0e181c5019a0f540fc8453277e188ca7d866907620bd4183c511176a17620fcc1c507aa0a3c00c8cad03f10bd60e180d1009a14149ca88c7059b070c02680cd10ca1b24a888650851f00640048a630d220c0c143c3b506d1063ea799131004a063a13fc1a3033e38ea127c3b7076a0c441e993890671089e09888aa843305e40bd8de083eb18fc3b541e588be027a0edc93529d9024618884f68013024400485f900320b7c05a9131005253346c0801905be02d4898845f004a53cca50818f2d26183c8e293272be2183c993801925fa32b41b2418f94e6070a048c00901221f4404881db031e002400c82f30e1e0b7c30787eb2d7e1cf424e93c912fa112c1fe831306221d2c65681e5043e0f64337925314c2230a0b9c17303ea1c1411341739aca05cc0bb818b1b5107d60b481830a2d024610c80910d1616f4004818f0e1e07d4281874b25c2221c1b441f58d164ae41f795f10be207d49a8885c84330024b4980910d164ae40c783ef0be20024af881db27864bf4b51870f0e96)) (q (ReplayFast.packedGroup 6 0x192270d0ed09c2424a19fc341067e3d3a3f4cf111e263a8429281e88fb3426c3e8c4a9212913de2829130879f0bcc18684f70a221afc28241e3a22a249499381e3079d1ede311861900f209049ec80d68f670a5c89e807904091ec65db8bcd17ae2f82318cb8f0c611ebe9bb94732992528422d89148f5b0fd400182d505a2125a3cec5bf0b7a192432091ee8efb1c8438694c92942120c0ed828912c2455ca2c446b88d61df23b7c79d1f6d11ae23589428a2f05f40b28caa85f703fc3b7417785f60be404140238f5a145c0118ecb02d23aca011c02302ee3a8a28bc7ad0a2e05ec4a247ad8f5a3b040118f008f5b145c80381651f511e767cb869d1f7d0e46503839089ef0bcc248848b2262144435f94ae865b0bcc32f8d072ae24e444be4043808613dc1968da9030e3a8a196c17502e2362a14dc29b065a3b1a1f2c0550f1e1a741f2829b853605e40be8e068f371414abb479593160b120ffc1ff27991e1632a865b14451dde3bb8199033e3cb23bbcf8703563d0a0b1c1631f1606ac7a3476581ee4a7a0b1c19902c51a06b5e90371c22059c7e04631a8ca2e4200ec45328721862004c01d028600243878735024e1904086460f88a6460213ec1a3033e38f200ec009228e007439a864104fa1c3c31886a70c1e1a02353c48f09cd1a060049147003a2c149648d3704fa064c34089c88d4307ec7f8468192e60a62329c421175605f4301463180121cd4320801d04fa1c3c258860f811e55ba1cac9732d51069e0d3839486cf183c1b34541876a0ecc14b83388a3314643298ece8a3305f431843958eca0e5213ec0090e6a19043879147003a2c140e18d07011e1ce41ea8160803b1a0497e8009003a146434092c90a824ebc0a18cf70aa2113c69f827d24551a0600e85190d421a0400492c90a8249bc69f86eb0e6e49d40ae82c90e0a2fea350c01d0a321ddc340800925921504387926f05be1bac1c087052d7e123429f8cd10e761a44353468180124ebc00e8d3f0d02002400e92c90a3215041c0844f01ee451c27746819a9e070c004801d259214642a082df055e44a4b5396bf070109fe13f95b68a7f3d1c0da8e668a331a0497e80090d021a8429f873b2592146461982c905fe4e7c99b8cd68bf31e9c502453f8eee142400e884300124b243508681277e34fc6569275059214fc2fc477780121a92350c01d10861a82383ca3714451a9e476910c8d43002400e92c9277e0e02340c01d00124b249df868085630ac48054681801200749d782df1a7e526c1c045cf864625aa1c0c38101a5153e55b91028a471a041d944eb9b4e05e4750446f837e4a1a219c4eb0d4d0cc60bf817b1b410a1621c843321cd058e0cf8f3080e3148c0b381651b25007600487350c8a191c31b92c9228e34dc39c83b924ee1c3c29b854f0a9a01c41f7833108de173c18a8311172a1a840a3816302c2007438385590a12127ca1a84cd054a0c44928821924c6195c142470786623542350c46f0d8e191432386370e0e142424f83f32d7e000435047078c8a191c31b84a30fd61c1c1fe86a180ce079446145cf80121cd4038870f07de190439c85cf09a30e1426845cf86620da2237c0790b9d0cc638780090e6a01c41f7854d228e4b24237832f06621bf488a861d2706173e9d4842689a31c3c474446f80121ce4387873500e20fbc1bb925107650fbe320939507dd01c600487350c821ce493b879500e21e1428192e107b101c600487350c6e01c4394823f8ae2173a038c77700121ce40df83d50f2a1cd4320870f1a0e051c8a38637077249dc9648161004e08fc23785030a1215c4364960b0bb219fc184832f0dfa17cc17f84e700e23a3c83c8a65056a426a038c07109a223fc32a86a08f2b00243bb87950e6a19043878d070e721e1428186c9070a4a223cac77700121ce41ea87350c821c3c3c2850312311e1639a863708dd0a3614695a08eef0024250476f9ade020a237c7270b9d11ae237846b1b911dae1cd839f14511a8648889090d425a0c8c347659ee241e41a190b68e3b230c19d469b86aa034c0be836e8bf31a6c38e8a05132217e238ecaff18fa43f2382c71d0da71b4c70946ef956e2bfc81c46eb940a1b8670990390da705e479046a5ad7257f21c0c38102f20dba34dd039132240ba329c1831e0918c60c4900a8c4303840738d8687df1b2428183ee8c27191c31b82a31256530a2c4c1791bd101967f88e670b123d1c0328fde8c1b055c303c3170061087610e88ff1bc63f940bc86a4843b01c410e89088bff023c1bf81588bf7053468345f997be40ba2f8d02f0bbb38240bc8f188b9f1584afe45899ffe3d1c1a18fde8a83114c310824729d9145e0c4802302e23dea270c69d21d512c627084b11e3e05ac75b41dd83ba086a285c16502f63eb2282c67305121942101c203245d0c1e069827d920a09f40b2830689ef21f4021816b03023622275c0ed16d11386258816502fa3f02258c9671f151286480845722f9126e3398d310a12127a244c6730549115e480816502f236ea225cf21207205947e14427904a1faa1f8cf751eaa1a747b843ef8c6e39c21e9cbcf18d90f3e0358358872b426c83c90b71ee23a3c071813100c90e4652f8b168707590c5ad41a79d1e3ee40d38f7086030b2489c42c5858a0c021c0cde91c261a7470441d7a456) (q (ReplayFast.packedGroup 6 0x21c43c38781045a03fc24a84e106de00dc27c80d3060e01d404780ed042608e411b8d7a850b03fc24a822d0a8a156429b851501a6067c1428b5b0ade280414787be850b034c0cf812f008e27cc2d493df213643f487583d3046e10e401d91cf0f0e21c41b7423b845a0e0211cc40f0ea108b62a2969301fd084e41995c883d3409c73384af0f6d021e0698527094e1eda002c0bd000a37a484a9093010e39e205ece1321e643b40438e92800b32fc14282370426001409a8da11e22388c043c1e9010e4f6c05e4005800e1d7c00287510ee21fdc05e81e91d11084e78981791c090476605836f026a00dc2338381092a138408e909b0fb2428c84a80ef0b521044ae6411d88ce03b408e90fd21e616a425492c6823b119c11b869d27d243c2009c4d7008e375476790391fe240840968871046e03a493f40118b123bba005cc490da603b409780471892121c65f8467046e08b46d08f1108721d743ad87510f561da43f78781023a002c0088013014a523c1fc826d05d23b6c2fa916904263b8a116c12f008e21c40bc878729d2380a03ad09b214603bc21e875100ea08b411c904920c642141998297047517fea4d80f70385103ea72843921f9041e083840e8a7f483426142cd916232340d88cc083b7077c8bd40ff81fe076c2a28d7519a2587c2d18c5e84fb09f429f428fa6524b2436a40ff83b603fc16681430bfe1e5490a828e8f2b1c34b2c45ff859a204c0ed80ff0bfe12c434dc109268517fe0a18a192cb1099e25384670a2a49bc9948ab704cd0b3616680ff0a8a076c3ca869b09621a9442c93810bfe50c42cb479589f24fac2a281db059a1e5434d82efa64e0bbc30c479589f24fac2a281db01fe0b343ca815d06f61a6c99395af00f249ec3cdc7a70da91e560ed84b08ca7007449291b488ff485c74942cd83b603fc166844f09622164352847f276a1e6c25b949e859b113c16644838c324c9c9d482ef848246d2166cbc10d49076e17981da858b1c3cb2d41db81fe13e443285fb01fe15140ed82c50e1e151c02193df12690b163878547109a1d2c02196590f5e194a0edc0ff102615143ca85fb09f21c3c3a588650e42144402182c50f5e076c63e82cd09861a44177886883b71c3c0ed93eb09061a2c993807909ed1e5627c80ff102621943ca4935acb206a2409c0ff09f22194288830d00851b5636a9601102627a2495c6cb26d5247e717959e8c1b0554306491d847a468a20ac135082924260a389848d5302740b045cb8cb6172a207c12f081d08c611886a8920b04b49ea45ff821e17fa170c64105c124060768b9e91ff04d4570477383761dca30bc61703fd23de33e95bc913f0e1444f48e784024b9a020c44f0081041601b810483df03c40f748bf8e2222fa45bccd3033232c2458c199034a326228bcc6b0a2e3332455d599034a067c7b3489b833e068c71c4887833221f60d18e4a90db1b2468385fe90cb20cc0ae485d898608742638053118d215eb0088131405079e04188c31011054e0f3815307822bea27bd4af09ed21567398fe48f6f409c3fc902081ff215407f84f90a8a0bcc3db85450a8613e407f8361065e1a6c949939728624aac9f585611aed215627c8855061a144242ac0ff09f2151417986a50f6f1d2489f832f2e011df60e4956d021200c2133d0f30ff243b207fc26701fe12c2374d4a1051252722c6cb5f165216345a3426784ce0d562a2874a84cf0d5407f82670a8a1d242a184f90e421c3428882f30f6e2c14a50877d0d221ba23dbc2f30a8a1d2427c8511272a5a5c0e383570e660f54a5787b71a920a2464a8ce08f6f52bc1d895eb07fa230a3c7c0ed01de4262133c35501fe113c9da8bc10a8a099a2e7c181183d0f96321864d09950f3e95587270a2252f431b82f109810d5e261852b03850d5607f804284cf099c25c8749056f52640e0949e84cf070c29596a70e9103fe07f8267037e02541f2939329925284144829d052e0ce405c85430a8a0bcc88a82b722ae527430c869a856f149c3db869a84cf03fc1f2826724a21c9c14e955884cf099c1f285450a8603fc15b938117820d5c26182ef883e165a15bc0ff0a8a150c2a384f927d6116cae086190d3613e49f5845b2b821864253819101f655dc1e7826d096e5a5ca4f8083037a089455b90a31d260adc87042678a860f949da80ff04ce0d5215bc2b705dd0d569c995590ac20a5c78f90bd20ae43ec19c85ce84cf150c1f293b509f2023c9c985450a8e03fc3c7804f021214ac1ac8161072a099c1438297015a078c5d083548f1f4e4c0e4877f86f61502309c4f905e214421f2c0ff0d490bbe07180c10eea0bba1a0d08f1eaa0d0484240ff81fe06fc04a85450bf6526455a93c3160a149c06b859707c917ee2a287488a4f03dcb5f44278e1a0eb42fd421d898630d429340ff8f1e0bcc426920d09860bcc2a284f90a2203fc9c98bcb272903fe27c82f3109a20cc2a2878f01fe283c3a48d070d922ad49e1873d231e109c309821d053517ee2fd816084671dfc119478f85e61514426878f29321d22426c5450e921d2c38787330e4234423c7d3a909f2139c9f5950f089e4ed42a2874927862adc3c748338e224c5a412c71106fe235436441879afe061c70c47eb93f21faa40bc57514951fb65598be50aee5ada3f5ca7d166901967f88e6701c6) (ReplayFast.packedGroup 6 0x142a2874b0386071c02780a1068a08fa050c5450e96151c2a180d5000a0a3c388837707a22ff4050428f876a0a440bb88390e6a0f6a05cc0b918b60eca143d13904eb05dc12742478d262ff49d6423b8b5217720f3c65704e901662a4854b00b1078eb5a85a10b4640ba07fc6572336184206ac005089e14f49dd845b01aa19bc07f949903ab17ec92840ff8e1a078c07ec2c10596194206ac0ff000a113c29e80fd01aa0e4c123844f0a7a52643a393bb08b613341718537105a079c2a2860f24de17e40ea90390c4a4a0c41f40418a9601020f3c41f0d1a132a07fc005089e14f407e80d5048e072207ec005089e4eec29e845b01fa1d1c07f82ff106a0ed207ec005089e14f407e891d236a035425393bb0a2a08ec0f385450c1e0a16937827d140a4bbc140cf75207211fc7e1423b800a113c29e80fd123a46d406a93bb0476091e25c949e847700142a2860f24de070c32f8ab70dc107d644d959883cf0b241ef84bb294a54020c9c65729fe184206ac005089e4eec29e85290a56064c38686c9021a206c294870d0d92116c29580d50cde598c17f8281075e0eb4a4e88e9038d035606a81e385fe0eb407f83da832700140a1804f105e090c295943f117a113c9dd853d032652643a381e30a8a44549d28ab70895078e002844f0a7a064ca4c87470a564eec22d966305fe0a443528005089e4eec29e845b0a56598c17f82910526050c027882f048650fc45e84870baa1b842a28ab6834f35ec02c85d3156d064e2958005089e4eec29e845b01aa0bfc07f83e1000a113c29e93bb08b614ac06a82ff01fe14a40e083e518b60f6a07fc70f228e1ccc14140d58592448a05ec6790cee2832056c1af1cb5001607f80050a8a5a4a00ec6f30039021eb7e86fc800b03fc0028087174a113c62496ae810f03fc00285090c7216f42a2801c80cb0c8c824400ba10a3d547778353211d001607f85452d2603fc002854500ca021c28480bd09f2114c62485150016064405640bda702556403c829d052e176499340ad90661424047846727260584ae48609020204246308c891ad6334c6aa80ed2212011c09784350f061e1c3f791cf07f608942e19326810f03fc03280050a8a1424043845319024e1430c8ce50cda1d62043c0ff000a151427c80651066021c2b8870d0e4a57dc34684e703b5021e07f85090ade07d41d983b525d6120a037c63b0c9a127a032c54501fe5a4c0f184a10a8e0194a64806f01fe00142a284a100ca142427c84531892078c04380ad0e1a1c942ec80bd0d91021e1778086815b15c407f406581fe14242a384f9000a114c2508c4903c615142ac856f0932079c1428287052e02b405591150ca60354311939703260192037c23b032501960038471044a091c1208327034e019403781fb0b524532142c2c5262608e611d86d483eb14242a384f908a615bc0fa84a503ce576c143849b0ce60bec326809908ba222c05041e78c3219ac00e41e3800a114c07f8545094231240f1881d0a12151c27c84530ade126400e8287052e02b405591150ca6188c03581c50386527ca63841d03ce0eca0f1c00501fe15142508121145e013c2a384f908a631240f194c909860e4414c41e38a12114c2b78485050e0fcc14b80ad051202ac0f181e706b20c5c1d9422d8fea4d3c51a4213886a10320f4c1791be1076e0ed8391205d076e1c885dc823b40842559026817b091c14b801881632264ae5408798fa0a6203ac9090c06067c641400b811e002a009c013191a06bc61740138332068c615400b90b255ba002c0ff0a8a01d4116811d001608e42b887250e1a139c99484a7293603dc06e80790322142427c844f189214540098a2f0162546400280bd2d760a8c383401381fe01d4116811d001615c4392870d09ce129ca4d80f701ba0644284844f189214542ff81c906f6084c0028012801704740c880ff0a1208b42a28075089e31241c9851524de15bc04393a903d2076c00984eb089e312400541db945e17ac2f7864303b60fba0f4c075072603fc2a2822d0a120474937856f010e149c9d4848d08ce064427c844f189213342ac85370a2a0a3c1428a2f024206f441981e902c21ce4013821f05ae1a5ca858c2302f231c2142c44f18920a14009428f8896115c44140878322113c62484cd0ab214dc28a84a72652021c21986e1110600142958284810f119c0c8844f189212e4043845703760a16275800b8016004208ec0ff045a151403a844f18920474a4d84e701ee4ca411c86eb050a4bbc3d34285956e499211cc50909f217442eb82390c76582a11cc4e72652526c03c84f9089e17442eb866d0c764b04364411d89f2219408e423384fa1b5208ec0ff0a8a01d42278c49045a14241198515023a28bc11c423b916e596211cc46708ae07a208ec075089e03fc2a28c49045a1424119851503260472119c5270972099a109c4b72bed004e0098f46823b115c009925e80eb047403a822d024213e41c083071066573a03ac11d032203fc28480750a8a1454116836f07e2040c09688710f061de408a831d070253240c8851506de0fc443887810f0e04b401b8307270201e41e983f1008e47cc119823909c1047607f84f90a8a5a4c11d830710b221b203ac0ff0a8a01d4517822d0a2a04740694075845a0fc4023851504760a140c8836f025a)))) (q (q (ReplayFast.packedGroup 6 0x2ce45948587168d030e8bd80c2895700245ac449b87222d621f8c56507e1126647c90c089072f442b18b8a88ff0f2456241ab9ef606ac79c447187f23df40db8f2288d739640d78f7a87a7167c1e9445791fe2b8c764422b845608d483140df8c42037c733444b8722133a222cab716c6508c5b9442d80fe01dc277441d8b76341a1fdc3fb0839109e4978f8a87f723ec1fd441d91f640ca208c5a71f15079613281e482a7054c3fa89da881f123c4f993d287f7169481743f9835606c479d41ad9f16399c0d69014858b0b1490143f38c0a50121f8c6d125bd0fbe0c0900a84df09bc58689c307962aea1efc0fb2a5e4b4c9cc43d3a13a169c7f643cf8a3240dc0bd8f1e872b03ec9c0438380f64c921c0d1310916009ca94426b8ca252bc135436f8b623eea1aec30f15890bbe15d82ee86af0cb41aac57d06a715dc59b43458ad2157c58a432d97e62d12193cbbf0736284a160c57315050a2e16096b285030a04145432396ba0e94542401986ba0062182c7a514520e8454742fb8ed6285c1d38af885df0bbc2d385a921e90bbe81885a520550b1e522839f14b50b162c0857d16490b0e12d8030858316b481985ab205d0aee2cf85a30b4240a2147d337251d0a2e81b85a721fd0a1e3a290d2850b2d741d38a208507084413ac56b04e90a062cf85a3206509d62af8b50831b06345ad426798be587a0c6cac5031a2bba123cb73161e0634572406f80de1294afb423d8b923d0a11ccaf502a22d32108cb470aca2d720ffcdff01160aec08a41e996e62b2c1a78a8a83af02ac1ac408b8116398a0ead6f915da2b0c1958b4e822b377477081791fb503ae2af8569170903563a59646819f2afc1a78a7e815f013402984c2810f40542d490d8808301042bc8583174501064fb857513cd00861ea8738803f07241bd81c280330d6c0414005800a00642de85bb00065b141fa801f0a8a183c0208087015e1c8c0108345019e333c2358630819f16ec2de8ab70b9e35ca057c14d05fe5b143628737076256fc19c40878c821d2c39a404180060fd43a4961f19ce51f200fc019000a113c29e801f228e010439182f280830014227853d003e0d548a3401f800a113c9dd80192d8a0754108800307ea1d1c6bc8ce728fa08442dd85bd010e01040298d011301006606a801f015e006412380af0032001400f85450e1a1c843a48691293259cc0ff4019800a007c2b783450e46035438685430a8a13e43928509003202bc99492a10be203ac65f8547094e14540f486950472013407a82c905860b1c48b80d1019e5244460817719da089421681d702b6485408084711876473c3a8877b0fee1fa408a8705184e408423687b683af15140eb41e9815e001400f870d0a86151427c87250a12006499492a10ade0d1439182ff075a07a40ae81d683d31514002801f05fe0eb4057870d0a8613e4392850900324ca43919147254215bc1a280d503d22554066949f084e070411e41e9a28e07a2123d25109f2150c1e7423d8a8a02a491585a9130e21dc47c8fb084731a5410e84c310ba131c029841f02ee18041d88377101507a61ed853e83b7095c26f40bd83d23bea057c0bd000a076c1a280d5015d07fe426804283b7007c38681db017a001406a866f048e0cb4b39804283b7001405e801f0a8a1d2492881a7868a1a9205ec01f000a15bc1a2872301aa076a00cc24b2a621764364828b003102be1c8829a81431a3cafb405992062c02014c9b71a5a26b200fc0050a8e150c05789170486013407a88c10052007c160951a803f007c00285470a8602bc044932901ea013405085450e9600a406a80bd097a12fc02c82c304e902f62a2874b000a02f4a3483450d0102f62a2874b0a12099c2b840af8142007c2a2874b228e001401484a701aa0b8c28a87a7098614ac20f860f017a02bc14090fd2072197c41f85a92d7224ac40040af800a1514261841f0c1e1e9c502838324de15c40f140a1803e15143a59147000a00a49ad801f0a8a1d2c0028029094e035428a8239098614ac20f860f050a0a3a02cc0f5009a4cdc675939f05fe022414981a7050500a600f80d5000a00a429f8c0f01ea0344066830505fe02bc11e824b236a01640ff80a10ae2078c2b088772205028622d849a8053001400f80d50052028407a80d107ee514448e82ff049646d42a281ff0e9648acb5285a9130e21dc7e1405981ea013402c40a1800a007c06a84c306ae014c2228bef0faa0dec05091470a8e05dc1ed40a18e8e1ccc387885c80530a445fe83d10769007e2a38543000a007c014804d060244948ea82868053007c2a2874b0052028411cc37b0467453c39a83dc8053007c2a2874b0052028639c879a805300142a2874b051e007c00285450e96151c2a180d50a2a028407c8291288210c45fe8c310052092c93b964b084608e41ca8284814320e439a8547047208ca00fc0050a8e150c00f804d01ea245c460824301420fdca969679058305dc3ac40a1800a151c2a1801f0a8a1d2c06a80a1051f0d142b886808143449407a804d0142093c148849b02ee08fe22f80d6814303d416482ff17fa08fc06b401f8a8a1d2c00280a10cbe1a9400280a101aa15143a585710cbe13e400f81c9106604841da8161047f117c24d401f8cbe20e42a385430faa0dec149849b0c9a588400f828e8143) (ReplayFast.packedGroup 6 0x13e4314852e8173182410580b9017e13e439f82f3227e07a426896970e1e1cf431b8919104a1cb20f4c0bf09f214341b0863b004600140f4420b81721c8c05f84f90e7e0d84387820b07aa0c8423ac9190f8a16ec0a68209187d0c8610583d5017215bc2738723017e13e439f83610e1e1a0409083210897112c24d43218642530c364898f198d0f9e17f80f9029a562a105c0b90e4602fc27c96970e7e1c3c9e1873d0c8a190489f83e71232341c0ab943d0db6150c23a8509039232046718b05041511d6b4d850908e91b6e27c850f22ee45c2105c4450415033e0678b308da73e6c77881651fe51ae670e81651c891a060e18b0506d102e605c874a8cdb169c2d29002817302fc27c84f70a8a182c090850d00c2120ca3c868b27860c0c0de80b919360da424a844c8c4b5044a7d8cfa8c132a1453f85751505120ea3c91770c1503ae07584828a4315d457444f782be1d2a240cb2f0aea2d62209c25d0ce2354c6ac865080bb03e402e93d288031434240850e87cf071c5828220873301e447042bb87320aec1704399899a0bbc39185a520090b868158723200502fe1ae82e1017e2cdc2ba8b2486934944273430b9462028c5c142e186ba15ec1ae80bf0ae62c9a160c2e9032502fe1ae80bf05822a0205fc353017e0e641ae86910e1e0f9c1a4855906160f5c06882e127860d1422d866f101a5a9ca0884f7226e128a185c35307320d741f383490abe2d3c18593c30c490f9e5608b410dba0d3c36783e7149a0f5c9e18b3d167e104caea43e78d9e2b041a783e715d60f549e18b3d1f262cfa1f3c34f072e48841dd87ff0fc20f9c59e434986a60e641b0835d080214e433686810c120ec45df8349069e1484853468186a61a049e1835d07321892340c66d06a60e6405f840106c20d74348870f07aa0ec45df941106921b4c35c855b069e1c7c68c95f7044119b61a98399017e10041b0835d0e1e19c40a6830b0e764f0c31280d1122a09649ee868508c654f417c8349225a0d3c0f995610e46111430c90ba8c4b15cc3128a4e8a932dac1078a5686170d4c1dc839906ba0d24185852180121a021a4c57315850c2e36785390db60d84185834f0de2349c691887510e615cc43587cb0a420d22200c40106b902fe1ae80bf0cda0d4c1cc80bf151a2a3c53c94292bf229ec51c839f2442478499c4413882621ea05fc39906c215241d980bf0dc22d04560834f0e9642b2370c549017e0ecc1cc835d0e961ae61b086b921591b4e1b090a90d7315cc291454986a60e641ea854887330d4c531835d285257e41cc8a8f14f62a2c53c8a390d3b15ac1cf853d8a7a48821ccc3530d221cf41dc942914c657e41ae869d16862bac526856b07311a7613a857315da2d441cc8a4e86570cac584466d8ad6157c5524327977e0c9c53d4615ad6e2d320edc67d03b50d4e30a866d06a60d7234bc0bf14f60e7c54746818ae62d3230ac35d0afa19b2202c615080919b65a28bf306b9019603290848c6b18d484046538ca619b40c0816b1b5519b67cb81671bcd194e7bb8fed02ea370231dc63b0ca605f40b58ea88ca73e7c77b463b9ef23fec0b88ebe8c6b3f840be8ee486530ca477b8ffb02f237ba194c32902fa06046c943498a460d245614633ab0205a40bf8daa8c6337aca9c8ff28c37010c1bd8dfe87930f2452745b98e122dc45488b2314562ddc2dc83a10c350f265418b53169a287c5618b4b162a0e841e486348c4b148c5418b4d15862d3c3768b4a8b9717f42e546239f262d2a30dc0a308b21d3a307c5b90d0611e2304c3d101a2463430d84be8a472a0c561834f169d09ee32d825502a2148c2b18459014609ea301c45911de0e6c25e46018aaa295a2ffc39b143d17ee1748a4c8aab155452c432b86562b6225ec6ab097917e68058dfd02ce3eb22f7c2af0385178670890d3030a3c7a01ed4c9270200f426140c7818e553c01ec03d0385177e32c84788b9f006437f434b861e4bfc3e6834a8827212433b85fd0bc2177c106840b0825155e40496c0897b1ad435886b70b9e155a255d30d14f511a610096ac86bb48042348aef097a12ac900835d14c62d6c5a38b59158a2d5c0a8962f2bf2294227ad12d03e512ae59c920106ba12ac25e8a63278657e45ad83b90d162d645778b47158a294427a815110b6095c3f187e10fca17bc414958d162e50442b79685075e16843c288f68bdf2b1454283e786160f9a2eec6b92ba1172eb1195750b9515263a5873a86bb0d749008469a85212f21aecb5d15de0d742ee920086bb48042a48b590bf20ee4108865706ba1c6c440882109da11a42f786ad154d17e639c8c0f097917aeaba869e88d317bc2b281510bd6464c536863308d117be537922115ad17ae12b92212326054456b45ddabf212f226fc3c309bd175e1d594108bab57645ab45d3a4422b122e7c70b2cdd148e27a965082db148c395407180e205b22e4cc0f0e7512ae25592008b5b088425045ab82ca3eb22d0cab316b1088611080428b132bbc1cd8a208b0f0eb49a4417781a205da2a4cb5d073e2bba0bbc69502ee4c7217ac56f05e914f6447888d0c2114662c38bac89d7471c17f44e19296249c6e381651b2d05b675f8dc302da3de226fc895222223921e7c519079e434a26bd00b0a163c12267c30d153a144225fcd15038d089e0718226897b)) (q (ReplayFast.packedGroup 6 0x155ca2d80610076190436285bd0b7e44a43ce85f928ae25d410a94a30b260054065873500121cf437b872317de04c43ea833904da26340fe88d709a622a49db8acb0f822eccb7088fc8bf301843ce85bd0b7e44a42ab80030c82192c36286390c421bdc2fc8719002a04c42c980cb0e7e002439e877f0c6601e41128c1d270253cc23391630f862b2c67a834318fd18ce36283370b76170446b8207129d17e6030879d26ee16f42df91290bf22e1c3f9800900822eb2310c0610c821cd431080ca8aaf018436285bb0b7a155c03086f30c821cd406585450c431e742c945578aae00722fccc29185a059461242a386660a8a2dcc06d00ce13c2135cd0b04d5166e08488de830b38640c28d7e8a1701b403586b289d33344637816502f232bc32f8c20826313a465c813118e913a6097813b18f105260a5814915d90f069a3890483ab0f1c1e08aba82a7054c0ea4367828a0d9a115c6c1021e58820d6c22b1389065e0d681a1032e393a23fcca113a911363198f94869f26bc4eb834f1371061e2dd85bd0c321d242228d788117022c3368186884f109c7de441382a22732178c44303010b8626b850b0de23b3a158c6b91cb1075680a8f0d02ca3eca05ec0bd1f761bac8184181891e13a20bac59b05c205a40bd8ea682d70014004411f85e227ac0bf81691b6902fe23f85f8817b02f46da81811f0902f60b581751b9d007605f801d017a07540af811f2d5509d6a3c844d0c15047e08f8994807b055401e947883ab0d8405e411d88261b4a05ec01d017e492c158801d017a451c08e827524a255640ea40bd8562047413a801d017e492c92895590c4202f2158c11d003a02fc925876300420ac20eac6170179047613a8671003a4cbc08e801d017e451c92596f90b72075208ec275029a04742c646218a4618342ba80ce823b02fc00e92c9156a09d4925870d0a2a064427c816d24a2325448c84e7041612843a882990a861424a2c860d0b52108c08e447f88fe59247c5447f82d205fc6dd42b187620c9c26b42879ffe3e840b38df084eb02fc00e924b050e09d400e83b30042185c23f4287817e0074925801d0c4200841588617050d188634b80bf003a492c158c275003a11fc26b900b05620f3c30695170c41178607794e488ff0a1c3a880bd0cbe42b21f7c5e107de062c0c48da087df0fbc6fe40bd817a3ffa143cfff02f63bea13ac0bf04ea00749254275803a06443b48275156a4b248a38739004206f40df8bef0d2e3d8c74190ad2116089c067906f095e236486342758ed2007405f827507662fbcb7c858d231a185c7ff90b32a6a001485c85a708fd09d63b4801d04ea42b4143860c84eb1da400e832304ea1c247ff90bd02fe16a46f89517216d1c2619187592df10a1e80587090b461d3c1434769803a1d8c01083b30d2e135a3b1c617003a1d423acc5770a451d469268ffe8e9f545c39d450b8a1605bc7c5473b85620cc61988dd5030a3b3a310c92302f61882384d00b0c4316a486640df8c42037c6ea470788921fc2382c1791e351bc60b48eb68ddb16c4b0e8fbc82fb3bbc7f8817d214104767c5811d1ccd01966388cb102ca334a005c00b00ca3bba375c1671c151b86386814d0db703e402e958a88ff11fc528468189f2144219fc989067e3d6a336c18102fa35f2318c0fb0ec5187e29886c7115d185e29196f90aee18365ad91f5150916e62bb818c88db11b4581449b8c62562424d4413882605ec96c449b89363fca268c66d219113162d485a50c3d127600189b50f8626ea099c8ff026511d630688a288af13440f644158f26074a0eccbbd16e5029e24e889703b1007600e8749014e1e5c05f41719efa05c476143218b4a3faa099cae308ae04cc74b42e186423dda05cc0b905c10f2621d8435203504de20a8959026d08fe8bb823f093e01ec92b42f1a00a11d47d3423fabf608fc24f40a7803a1d2405f801d098a1a04a64854502be182c090811f081651e417884411892185c39180a72ab202d436d81c707320ee452194070be60f242dc886f0aee2d5a2dcc5b914b9185e2628570814f0fa417894630c2e5a645cc80a700611b6e05980b501260e648e3844d14851a0600e8749017e00743a3870d09f2057c2a2812128f20184110803d123104de7fc813702763b22314cbe50fda54d2312c3db045a234a268c4d10b5216946e781851d9102862de80a08b1b1fac2c64609a0023e8c0b28efc898b0074b8294110989134615d85b12191131e542839715dd131600e874685c3358480141ed85c207b4262449b91423afa23ac1671bed104e75481691d7d0f9e7bd85b11f4d0b8677f8c3d05c10c860b78ebc83d3053420940c784b613fa05cc0b902d205ec75840b99f0605bc763403d8a8a13e42978157117d007619080b9003a02fc387942909f2472c348850d05e61f9c28889190c4a010c1d88289061a125c063803c803b02fc38780b9285213e419091cb0e7e07a4a4c83e70e461c7c0de89190a62053c284801d28ba333a0f4c3210e7e02fc05c94290e1e13e423a81e905e6246223ac321017e13e405c873f06c250a4387872308ea0f9e2b7871f0e4602fc27c80b928521a4455a870f04420f9c523855b299205340e184c70d920484a61939c86431d2c05f80b928520ecca4c84f909ee15140de850f0a1a0da424a85708417) (q (ReplayFast.packedGroup 6 0x425402482250276039c025909b090e1f0c849404b81ce00d484a804b085e1f442d4957e83f7119c84a8049091e125484d90931fe204ec07782250f8501267f887cd00f201249c081fa80934214122824d0f9a05f48518049092a5252024d085049a1f3421c8245209200e403c808100fa218c83180491fe210f484d80ef044a1edc3ad87990f96521a21ec7cd010231240be4439a14610f421c909b061a424a3e6c0111fe11f2e18e801c8f83234484a47bf92f2530473c846729910b562dd95ce85a307140e1945905a20b5428547bd8322068c73c8d170aae00423dbc1351ddd1b5642b86d48f6737542d38e0c8f63094c17488f68bd719f42fe85eb2c451eae34691b5093a46c40ee442188420dec740420b8a8e082a3d2c7df0f191b6e08691fe830310b4094405d8db601740c0479d888657c23cdd2430cbd0f061e088708f2b09d43c2d2990e011b5e27c86408a5b449c9958a2287e71b5c1f9852c8f071cfc99847818e7e19fa302c5b70c0a214a3bfd39f27750f3639f873883171b1c19b41838316060cac942c384be0b0a1d1c3cd0745035e0e181c507ae035a3bec061256602b23bdcfff033e3d720cbd015033e3daa030c19700c11de636481c285f30be45ca476b883e4b3490384c30c7a01dc26f42c18cfa0b02333c6590cce28923b4c2e91489098e13183e0848701e412194268ec7052c499474f8e9e0b823acc0952a191c6627c852e8e13094424e4631a4d20b543254003800618c2115c00304550176001805c8db7000c36d46f180064f8a207c003081d1bae001963287bf000c1ef406f800601ba135c00304d51ba600186e88dbf000c41946d38006562a282c0030a091b2600193e08d8b000c4bb46c38006344235ec00319511ae600195f68d67000c465466d8006259232fc003299d19460018c0c8c97000c47646498006588224bc003092d098e00182628c83000c89f4639800659ca319c0032cb1188600195c88c07000c8d945fb8006542a2fcc003239117de00195008bbb000c9ee45cb8006548a2e0c00325c116fe00194ae8b7b000ca4e45bb8006341a2c9c00329211606001942a821b000c086455780064f7a2a9c0032755150600193d28a17000c9cc44e98006227a26fc0032219134e001915a893b000c328447180061b22209c3d10aa646347ce96d087f30e7c57b43d380061c44925892102bd0ede59885cb14950a5614a8b7286fb4f0ca4c820a86a306dc79b432b80061c3c652431b82a2180a0c2c18511a50bce1e5943285af06847ab42b186d2532415841498292049620989c081675564a6480b3016a01d4012807702490b164cf83a713b10a868df882c852b0cac5ec427ba6ae4a4a139c1510bb9099e57e9546849f39840d1819f1c6d08560d182b0818702d4abe8079018508261cf8af483c317ec50e41ab835606640cf8f2680c30184238819f1e5103f6001829301f906160d281b90309030ea6480b3016a0b5c01380c2830b061472c4197834a11c2056c0ad036206940dc8e3e815b065c0568f7c832f06640d18e46830f27641d289ae83030a54abe414fa99201d4094899b025505361dc819682630e6c13d411b8a6e0f4a058c0af01610056097801481975904a0e406183320fe202dd697115901463be81c6802b067408d400385e6000c00a850b00a6014402786c30b7616f4b4b837d1736258c4ab895b12be17dc9e7967a80770204b3e400380c2515c01d80cb00c2190400187230e6a061a001c05b002a190400187d50e7a1d1427440cb8076053400a874b09d1018601d826700c254740f04061829a082400a874b0301016e00a96ed00c100ee1339457049e099c02d803b029a0854065405b849e04c43628267066e016c61f8015029e5172098c267049e032c00a81311a9600ea098c2670d8a0cec0f0808f0261099e06587230429093e00a8e908197060406596ae830f00540c34209891e15c20c0c01504ce35a42d48cd08007000c1fa864b0d8a0edc1278ad103022b6a02dc64b0c720a8400183f50b76016a01dc6c50b76170401d8208842b00543a541818492005436186c50d7a4d549a5889c807700ec19b4131802a192c625928b1109032e3618a4680b732ccb7f8273144500ee00183f50c7217041229528802b00ec00a945706a2078200ac2f30b7a16fc030854522520e4c3208649030208540a380150e461cd406587f3003a0d741d5857d0aee23c402d8bb92cc61b7c26f8a6a802b060410a85bd0b7e01842a291290c821b1416286f70de615c4233831b003a0d7419c898d09a61cf41eb81bd2712336400a8131093a22a2269c57108ce16f42df9129000616ec06587b10afa16042bb87f917762ee42fa8d5c86374bbc39e87f2858b060410a85bd0b7e01842a291290c82192439a80cb11e21fcc2659663009a06fc46a87f5182506062de80610a8a00ec227864126ca06040469106807701842a2800307ea192431c831b28ae25d424f889100c21e7401d835d0c821cd4162431b8076007403086c50b761704269808f0b26134c01d85bd0b7e0184894801d0aae1b142e086fd06b6511c6808b6b0636213c3de833a89a701843ce803b0b7a16fc89486410d8a078426988f10dee0c0c39f85408b271bdc19b87b30671134e0f085570b7a170437e884f288e0c1c6808b6a807701842a2800307ea) (ReplayFast.packedGroup 6 0xe7400f417d818e2b2c5b586e3042215240818af514ae0eec12b830f16ea1d2c1188b3f02fa0824a82417d894e2b2c29286e30d060eec12b830f02fa178c422884b0fbe1d4c3ab87d310b6199415f9189068e038c11a82f70eea52aa118c68309ee182c08b840b02f908469d783d7181d07ee22d8210829f230c2384145a10e169c7f1413b8ce6096c24e40af809a014c05796a70b71031e0a78691028a1cf455a83b902762b3c52d8257018e2d9c00e823103f62d443158b6f0f1a58b43f185f30f764c34aec8a28846304ec5ae8b430ae62d420fdc41f2585031e32a85b7029e2ad409d8a5b04ae19f4567893916ba1a4439e83b90e161c3c00e8b510f1a1f8c424885108f252ec22a8b210ae62dbc5a187b1281628a418980c724c104ee348873d07722ad40a781fb02761b441188a4104ae198c56142318da2195c55a8103061e1a7416392bb02a2293a108c673093907ee55a814f158a29441cf82110a7904ee32b86910e7a0ee455a814f02061c3c09d845b03f60c3c34e8a53046219ac38441fb8d22195c39e83b9156a290412b839f27e62204276837102a22b0a09dc1fb148219f409d41fb8cae0c3c0fd862f0cfa08c20fdc30f0cae1a745298a49046200749f984d904aa22240fd8a1084630b1c9fd93f2844b0e7cb3093f28277195c5208ac7147a00742b593f30276222450a81fb907a505498640c78ce6127412f80c6831f1a441eb911e82ff0764031414f828a053c2e483d70772040c57c8ab9148a05fc50b818f15e207ec1128ae709b204ea112d26f259617cc3da8af283f7040c2b58af8831f0ba4129810315722be434886d10f722bcc2b5930882ff040c0a785c907ae1a44387817f15ce116c339849d04b6063ca058d02831f116c0818a450cfa2be432b8ab915e6063c5788aaf0da252ec422884710761d4c43093f12c7e1a7c1fa8559099a50ea0c7c6910ce61c3c22d849d04be203408188f3003a1014975801904020ffc461833882ff040c0a785c907ae291433e8af90cae2ae42b384d902fe2bcc0c7869f0be62abc986801c831f218442f88470ea652ec3ee874d15e217cc255417f89b2159c522867d0cae1a4495f8af125ba222441e869f0be64ca4681417d8dc6083c9f3414f82062bba0a2c74b228d04fe335943882770e9c160410387aa1722065c411126e3ef42278c49094102ce7ff81991f410206291910a80fb40541b28fb280e716fc039406385fe002a02fd1cb236a4ca418992b080b316445af4049807e273c02f815d0092524c2b783af0ce201640a780cb00c201d41ec82c9263d01662b7870d0dae0c541b4855700ea02b4091914f00ee1b4a024c05f1056057402c804900c6017c0ae89cf00fa02cc021406380be20ac0ae89cf00c6016203ec70d0dae010c8e185570db601d2031c56f168e2d642c5816b25ee2ce202cc9cf2822162402c405f807e0eacaa8941100be0bfc2d080910431017e998804b875655143388f9d254e4764274403f939e00fc025805f106a5044306836100c6047433895452352476427495f3063200c4047849a80c70bfc2d08bf51fc241f4aac817f1bbd017e025803f075a1c8c3068361106a0bfc2d08634809700fc92893310e6e18341b0804b0e72273c1bd83770dae053c038404ba592449c17f85a10c321114841403f939e00fc2b784c71056057402580599ef6068c158404b807e0126391960e807f057430683610c7500de2a28008803f535c38b401b8ac60c6a008c3d30fe5002e7f882691f32006c84f800b0f7a05f4777801102f6545c845909b0b5227fc002816b0fe5006e3de800b002b169c4e7400b8f9a005400f8e792992006c3c5881f0f0e002c84f8ff100963d54097804702fa04ec2d380630a75006e0258f55032200fa00ac04b1eaa002c28d909e80173fc400581fb1fe2012c7aa801f1cf200dc0c88001028a3bbc8428015211e0d0400d87890fb608c40bd81792092422c4a08de8802b007c73c81bf0d41002e00f8e79006e012484d8001028a3bbc842801f1cf203dc7f8817b2116005402f80e71bd2063c025801f1cf206440df926d001500560258f550206007c73c8ff1002a059484781bf1f3101267f8804b1eaa007c73c8037032203bc77781030d4206fc8478015210a051402488710f0e1ff400880f30f7e1f02025ceef1fe2007c73c81bb031d012628a835c803f10e47cc8ff102fa007c7aa81bd211e012484f85a706ba145421e85a7027a10ec29d88192771012621c8f99003e3d540de908f009e3fc40be80b71dde00440bd95172116426c2d484ad06ba14a439c853f104a016200fcff108723e6405b8d17022e1f340478eef02f6422c00f8620807f21c4777403788723e640258ff102fa01247778037213e04fc11280790322169c48d803f037639e407081d30f221e4c3af88790876424c84d848712d100fe025909f1fe2169c01f8049069a0d04562403f9dde012c84f84391f3206f40df8ff11eaa05f473c803f0879012e03e808103223bbc0258f550bc215441e0c515003a0c741e045e18a8a3fc421c8f9902fa0d742d4843da136545c008404b88723e6402581090e0510e61348ff083f716a484d413b891e125484d85e12125012e7f8813b249e05f40258571009601e405a867f003904ee02580791fe24e04008404b82fa3fc40fd8de908ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2ad40268067009e007c488801d00d20f547ce8b33165a292c5938a1b0aca1cf41d382e9032603fc32383910be617d4af38b2b02aa055c4664069809e007c5998ae914962afc32b82251651019e027801f27861a2c1dc83d507ae019c17d8b3315d2292c55f80cd1436195c3d887e280cf4f0c1eb83d5009e007c00e874b08d22ca46778b3315d2292c1128abe809f013400e870f0e7e013c9e1868b07720f541eb806900be19c41d788e70412019a034c68b003a1c3c5748a4b157e0c3c12b867d00d20dd43f1806b1436524c338856f164e1ae458984e70896327c2ef406b8cb61ec2033c06b2226019c45a406b809a116c8ab813b00cf5084161405384223fa2027c0530e7e013c00e870f00d62ba45778af700be05f4a498671075e01b452283d700ce2452036c5fd2c46211c430856f100a2b9a035c06b02fa2afa035c0530e7e007455a806b015e01b408b85f3016d045e39f930d156e02deb168151169d02be1d78601261a080413d833c80db17f4187867704ae083c1dd96232c5e4dd44258147022e1d5c15f80b7038501ae02f83b7143501a60a88b2680cf0964a9e85dd08c613d2029c73f003a014ca4983af0ab2019c1eb8259165a063c17c953c80cf29540278af30e1619f412b8b2d02fa0eec5ab8b6d28222c6c5a584d90cb211643c686050fc611cc5b0405380be2cb2027c01d07aa0eac188838b26fe45ca026c7fb009e09043fd890d009a014c03384c30af6241a033c04f114a55b4034806700d601b40ef84ef015e23d41bd82530e8e096e3a783ce84a7019c03585b900da077c03488f506f65042128c4850a09013e0c8804f009a476403a421b833e396a0efc04d009e077c10d424186ba273a10dc0751149077e027804d0385077633d9372821f043c303815881933cf40d1819f1c6500069948453236a090434695db09f259340a180830002130caa780c92669000627c964d02864ca434695db08a646d4120808309ca00049f283e508c2118c238810d029e00c418b91ca83b31afc99491b50d1a571c407845b0cd6132c24e82cf0f55047e17f8be5001501e61fc8b7880bf1a4401d880d08b601e40be870f003e298c3378b73093a094408f83930ade076457a8a2516b22d3411c92d3061e0dcc25187e307ea101c90c8b630ae61b3459f85c7156a017c22241d9823e007c1d5801c823f00eca08801e807700ec03c942915e900eeafc803b00f22c7403c817d14ae0ab451240cd861e4884b3b836c80bf160427c805e8077451c17180cd07ae034428e803b2c31033606680790b4218542b98b3e819b02bc34886d7019a0adc08f84ca82e71c7c3908d50823f231c00e40cd8e1e007c34883030ab6076438f86690c2501e600f8079156a033412986910ab60c0c8a38a630e1e047c35c87c50cd21c84a058619088a358a08fc2530d22156c00f8221228d033612986910ab6007c8a383030e1e1c7c0ec4079803e094c3488079019a54842ad82bc819b01e400480cd05de0d72066c11f2786033403c801f25920f541eb96a30012298c348870f0e460d74268832702e6552443f95ff0e3905ce238814f0626508203cc11f04a605cc07b870f003e298c129811f02e601e41c186690d22203c36481c30bf61b149e1411b823642742d18fea80f3007c5318253023e4b240b9807927860f5c348870f0bda57c49c481dd043612cc2f481df0e42552c00e417389e24f1c3ce411f84a61a4408f83d701a205cc8ee893082e703441eb96192a4e31ea08fc11f00120d740b982ef0c7a007c12986910e1e203c25a84bf0e5a1b0c3bc4173a9320f54348870f02e6094c08f835d0ab60bfc35c82b10ca505ce00f8253023e0b041ae800905de203c38787210d920d74004869104a60bbc2ad825b0886534c0df817285830024140835c857b1a443878303228e076635c8220823f094c1ae86910ab6007c17f800914c61c3c18191470e461c7c0ec86b9089a047c29c81e083b30bfc0ec86b908990ac60f082698ae6185212dc4f127ca03dc2128d4f0bdd094e00f95f914c6094c2aa856f282205acb42425384b6007c34882530cde1c3c22d849d101a4b4c1749499077219f432d869106061a4400f866f0e1e116c24e825102fa15bca0882f5094605acb4284cd07ea1a8c629885f15e21e945a4425b803e57e4348830304a619bc387845b093a20340be8a11142e15bca08839302d648843f192192d0a4b4c511957b0945094e00f8a63144e007c53195f903b252641dc86910606094c337870f08b61274128817d0cb62db457b8a5911ee1f8c1cd922084a7007c3e4801f14c61a44337870f08b612742ed817d04a6007457b8ab507560bfcb368a5903b2083c82e4253803e298c0be8ab514b2076415e417dabf22b2c0be86910e1e290455e8ac30cb22b142b98ac129320c0c2c084f907722ae4184805f04ae0544564860f0fc6461a108c5a9064105f600e801f0cde15bc348870f08b612744068a6329264b4c17a84a3099a0fd4203817c8413239c1d7940c82fb2b2c5668a4118ba2b1a081c3130b01007e063810315ea2b2c5ba830f0422295c1dd817d16c61b4432e8209003d05f60be92c9018e084452b8b751596040c57a869104a61b2c5b992bf25962d64516822484a72bd45658a5707760c3c5ba874b257e4b2c129417d82fa451a129ca2d144a) (ReplayFast.packedGroup 6 0x236021808d0aae029c6a18cab036203b63888124811b145c02180ed004602341ae86c900fe050ca5094c90ce603cc17786e909dd0236021801d011a532434084f907fa053a076c0a70389035e0ef8580814f010ca50808d01e603dc00e81c129264a9c06b83db0046010c05380f72992070428b80d105a21eb416482d305565284136894101da03c47a181651d3d03c600e831d02023fb480e902b1f9e10d4078840d025a3b2a080c01d063a1e3c0978101208a426410990908203059400e831d045244bc9a68ed681db40ec82f8f4f1fb641d483b822f01da011c09794e50b521e1c1ae8515020d03de8a18556814f010ca50808d01e632ac2ab801d0382524c05380d7803e035a053c0431956155c7c381c11e5a04bc02394a1003a4a9c0c894c907b61e8488d82d30f5a0b447cb878f1f22551c7da80a71f6e08a408085a929ca0d743c382a881df12ec32582cf0b79039e3b18aa316110306839833f1ece0d0c85840bf8e464bda007c25b219a3c140078f63017e402c0c885a90782090205fc25b219a003c7b1900b033e24f2007c0bf001e34f417082e72c06090205fd00b0b4e433c0078f0519ee16aa007c00f219e402c09e85150b4e030486184370a7620643c882b9017e039c86680ef1606119ca64960303a5039e05f8135218e110c5e080bf001e03042478512817f402c00790cf0b4e04f428a80c1218610dc29d88150eda04d486382b91bfa039c23690cd056e12e407b952d017d0ade15c8e832c065342060d00b001e433c2d385150572030423380e105ca4332070c13d01de2c0a060c135218e0fa4805800f219e04f42d3851504b6433421d853b102a0304a64873a8183402c00790cf0b4e580c4e78e8301c2145415c876d0f464d84060859d1f5a0aac39781bd056e1262172c48b090e0fba09ac00f081645c469e8580801f402c00781351e09003e805825b219a16a407782e50a56431c28a82b91a7a135c1738e832c06003c20a42e78376155c39d42e58a56431c217830885730b94173835d05720b9e172900b05ce16a4184c25b21990b9e80589cf033246fc7d642e5894e402c17282e7219e169c4e79603034a06642cc90c11f5a11bc93b8b5e85cf129c29590c7095212bc86685271d050ae6782900b0b4e433c15c8e83037616aa172c25b219a12b474181bb05c10ae625384af2d36431a12fc9cf139a15744ec41cb89c2273c0e585570159072e38881ca82d30c6c0b4817b1d5909565af83cb1589072e4138c98826300ec0e5804902625822118c4f90a6214d42a18422826300ec0e584f902620aac4e78255046217041b0860d023a126ca398257811e4704acb4231807608c212ac03b25de072c27c804902620aac38783d90b820de41b0860d00e218ec2b885410e661d42118c96d0261072e01d81cb14c6076e5a381db139d072e5ac8b47026200ec4e781cb228e076e2c78b2883971c3c2c08309006e13e456283c70b1e2ca4a0b823116ad04c65ac813114a220d4577413182620e7c32b87130076273c1418627158904c6528803b16ba028e1b9927680772d6455a8a51003a00ec577806b89f2170201dc2570cfa007401d806b0736288433f94930f02013c2ac8b5b094e15bc562844b162e2d1c1dd866108b21e345aa84730fc501ae00e870f0ba61f8c2c087bb156a2b141dd806b0e7e1e0496485d5144101ae56283bb06260c543878b5b23ee2d5c345806b119e288412f8671075e239c2df82a680772d7432b839f0076223c44682830e3500ee1cf85d2803705442b1866708b2006c1cd8a1100762f94a0483c30d6a1aac35886b72b7100ee00d839b144a28441b582fb07260ffc29685a10af232842ba804e8037119c0ed801b014619f433c81310cf619dc52e81e11496295427c803b2669028e0ed801b04aa028c22c86670ac6119c0a8892d1252295c34382e505ce1a2415c8be5165e0dc4967803b0fc625ec4ea8807039611dc2b6921283b7158c22c8151097a199c51281db14210ffe12b867d08b205443858a9b0fc6216c50a43f98e1e3e7495385fb0d890fd62e083dc87cb1a4430143b78756560a1d3c3fd057d047e3a3811e873b0004a0b439186c20d3c31d438b89fa0c642384243887e4cca103c25d2b0e55141218206870715dc2c889ce86eb00743f943738e7e01221b6caef06ca2ad44e043658af22bb21acd2fd108214320ecc68b0e1e107c0009335240e07643b543478c3606e404543418b0a2b1219cc2890a150c86055818e8313062448f41719292474c0b8431b9efa05bc761429fa61a0804ab0824b053d0c3e0668914860705ac391811a85f3191c399917285ef1cfc00540638c2a018a17acf9d2d21012e7ce867f07aa012a16dd57102b5000620f8000859f191c31f80f709bd0b1e2a281430cbd0b0e1f08586858319c498f87af05b5043e05b8552809b0134087414f809a053a15fc04d05850af602685ce856f013423a40a7809a029a158c04d0c3d05de026817683af01340eb4019809a0062156c04d2ac509ee02686ae84a701341ac4211809a300a107c04d0cd9082602688c683bf0134461418f809a22ea0bec04d117104ee02691d0822f013445940ff809a13fa066c04d113102de0268896815f013443f4031809a00c2041c04d010501b62d4909680d3169c86a40679ee63d1c2d88f70809f)) (q (ReplayFast.packedGroup 6 0x156433f83af0ce21c3415787490d220c9434582d51aa60a7c9cf93a103d201bc05cc44b03d9020e19d804a80b70cec1d7864501060edc7ce92a7054605540ab81bd019a233c02d40838c8a19fc338870d0d72020c0498220810719c4322870d0d720ebc081864f0cfe035c07f846107d6117423881f30fe207f428f8547010608841d780fb089602e219dc67f29260cfc37a833a867f0cfc100833512150cfe1d7833c86774c342b7890a866f15bc27343358ade524a18dd63b15890c2600a8a84840f0cbc37f4029802a081c01442e7802a25fa103c207002a2a42172c3cb002a29e216ec2ff2caa002a131c26307b9000e9b7800285af477427542d3a1b6169c80a414382861b22168c18308fd08a63a4800a840f0f1453d41d9ac121d120b6c73f02d9005600a831d003a00040ec81eb8af216145a941d9802a2d7c18e801d000216445a34015802a0c740ec801d0e7e583a00ac057063a2d6c5a7801d002907663e5800100ae1c340ec8b5b02622ce45a383730f061cdc0a5879b079a28842d082ff158a0e8408c8f5125de3c920ecc7cb0002015c0ec8579164e298c5a741d98f96160c0004057863a007402b41b3a4a250440b580be80af06cc373874900ae0764373831d059202020ecc1b307062d7a0d9c6e700ae01220cdc19b1e6e395c0d98ff480af00040f5857f0b0615e4373831d00ae1b3c2918b37164e2b0c41a81d9169a188c52741eb8af2015c18e822915d9015e02b8585000104761688b4715da07ac50f8671075a00744e682d316a60d84291811d0b06081c1f28b2685a700744e68585168d07ae5a481eb169e148c56186dd0f9e2d32114c36b168e2d3400e8397059205740a489cd1f163dec391816b0452167c7c242d186d60d84291801d059205740a48f78859f0ec4193800e859300040e68b468097012cb4440178d264c6400b40cb85f6032a162c1b7034a3d1a0cfcf57033e3fd215dc1c32236172a15cc4470c310ade2a285710e461bfc158c32f0b010aa60c3800a82db030c0b642a586da2912151c31303ee552a143c061000109d60278b2e84df21540dc81a51ca9066e60d819b05ad097e0d18f78849306bc0cc8e56848f5504107423f8a160e52114c08d10fa3e1a0f8d2f706b100e6323863705460a92006c04500721d743af879f0ee200340f8416f865e11c20b3c4d10172059c0bd816f0b4a3e1210bc6950da9084e399874884230f5400e95830c520074ac182ff2822556410c42058c2a15dc5f2412186d2123c05c411782421a5410882dd0a56099408b41ffa24e4cac10240738d2a01ca0d3d40314b9059e2d485a51d91053648f89ce825b1c442c0410b84920cd200cc3370676091400c94de81970ed4007407d829a01f200ac5790003275400a812d139e032c4e48537139a042c2a284f9000a00044eb941113a6271c2fe8677068a196422c84d9100a218442f8867108e20c441188030eaa1b6423b85b30d5a059cac6412d8196272400a853713b2042c2a2800113ae097c95189d2821700243f940cb939a15d44e74015802a27344e7810b110215d44e480cb034d042e12f89d90cae084c38d40cb939e273441b81ff0196275c34887350e1e005427c858109ee1c64a0b810b13721e1420589d30be619dcaef40cb802a1b9c3a589cf025a032c444883d13b2195c1fd92c9099a274c2fe965c825b27643658657139a159438a40cb8452276a00ac70d139a0054096856f139e2e9c27c85810a62042c3c2827514c6032a0ffc573139504b600a89cd025a271c928873f034f0e0c4ed412d939a00544e781a70e7e032e2bb89da802b085c09681490196271c2b789cd139e157c00a40cb825a052410b89cd0ac6032c00acfbb002a3e1a065c12d0292085c4e689cf0ae613644e580cb0e461d2436b87190a3e11041108c49017104b610b812d26624cfc11f89cf07f60d841a787d7050d04b610b89cd047e1c8c4e7857313960ac4096929903fe047211fc8eb0721085e11489db174e057438684f90dae16ec36f8385042e08ce39f932084530e0c4e64217939a50444e3856308b219644eb954102ba46a40a38835134a26e44e784d906c617ac4cf89d30ce21aca09ac1350b82106a109d2dd08360b1409a88dd13a107fe1a692f1069d07a6a088408825f04f409787470e75060e0fa8183123d0786aca81a3033e385209ecd5304ba04bc244873d077215c409e41078922041a034c0692d2a403a0e9c1d3174615cc5ce41d38af615d45dd41cb8e82003a0d3c1a70ce21c9a0d3c4670d4a5564258404980760122061c0c30e560eac0e581a706ba08ca0d3c797034d072e93e949303c654bc35241a781861cac1d5927d034e0f740e581d306b9072e0c68281000a091c2bb8294834f1c9c31b873481871cac93e81a703961cac1d5927d2926002c061822d0b42437c2b487c6818749f4a4980c30d49074e140884303c5072e97d8726832b09bc0e540e18b6203820c3c1e1167d05a61df88e282cb19c4370414182d21822080c217020104f630d8d5080e717ec0394135803a061a097c71103d100ee01d835c825b1c441c541258376483a083c0fb0701016e07f805a8203516411f40f785760fea079c7110d9103c60a08632818322ac06081ff1345030619f80c081db048c094850102161902053c08d19563114666819501d9) (q (ReplayFast.packedGroup 6 0x287a02cc0170c2a0544022c769142d003600b85ad294201640c880a301de00942af8e4b1f0e038c0e7800d01ca284452288c505d601142d48fb6808b196c00b94a11c9601147c3870d099a0f7c07d830d0cea44c47da80e7010a1f8c05d883d0ee24e3c34f400d9f0e073c00b94a11c96038c00a80c303220c7438682ab00f603d41ef952f01f60c3434a84ef1f6a254c9d4842b020e3efc7c682370b8a003207ac76f1f6e1bcc1b740ef814616b402c801729421f5c07780250e4603dc07f8ab505561c8c0c885771202005c515893b127e03d207fc02501fe15dc57d40ff802e017c29040f7804a24040c8801701ca284452288c5119203d6175839b01e90396012801705d203943f640ef802e16b43eb80591f721a6400b893714422bbc01d839b06362d7a051c5ad00b2064400b94a10c2a287c489890f168e2bb42ff82ab05d60bb405187d701ea1c8c7c58e4f01de3ee207acf7b1f4a3914077c1cf09aa136c98240a3802e17fc50f94a1002a030c03d873f007d01ee00a80c301d61d2202cc0170e1a03bc02c8615168e17fc1648f7b00f61a4c0b583df01ed016600080170af21684051805881df00041b28aee81d70f5c0e340e782a2005ca5092e9077206840e38000807f00fc5a9401b802e185400d87c681cb005c50f805f016b15d450d4093802e017c02bc57504e900fe3988ac2804b005c01d8a2115de2d645a38b5f073605440b48ac4802b005401285ac802b007400b815d007e005441a82fe802b00fc00e815d106a005c00a80b5007e007402b804901ca0c0c04940e5804a086205ac03f003a015c0ae80170e6e03940bf40578e7e0f3439a92ef2ce100fe01f8749003a0b9c04083832df100fe01f801d002300440ae403f803a057401280170e1a1b542dd815b012a00fc03982ff00ae1c8c10c847f17ca16142d04057802e0bfc012801d0e5a01541a3847e807f05cc012c025003a023c0ad870d0b75009601f8017294200741cc9131004a4a6405a403f803a1c3401f805700ee18cc00b94a1016b01d40004057802e1c3405a91310cde16fa01fc0e7007e005ca50801d05ce015c39f86930e6602b41a7847f1fc1015e00e8057042e00741f04015802a595202bc03f0c8e039c02b838d0e4603ac00e8017247a05c45f282e508fd03ae00e821681cf015c00b801d0e1a0bfcabe94410cde117c03985f90da9015e00e82e7002e0c9c1d8815d02923dea026c01724a255f201fc309007e007400b80e7079a49dc39a82ff0c6e1ca439383b106f61f5c17b89370c2a052c23f403f809a007402b80eb007e273c5508591155503ae00b80e701ca0b3a073c01d00f5039602b80170e6e0b7206bc70d2726573c088847080f707ac000406f84120872036c70d0562492a029c2ff0551012e02985a700d900a60778630802f005c01483530fe501067ce801c805b07141434017802e1cfc93b80170e7e1e043c1801d07b21ce200bc029002e0d7402487f2802f00a406b83af0cfe012c01682df008208841578017004a0d9c13d4017855e0ebc338870d002d0106020802d00520b7c073870d29924e040a181c2805b012c073804100de00b4a6481c714660722016c02d00f6012c06b94930ab219fc1d786710e1a088415784570892132400bc649031e005cb44402d80de012c06b94930ab219fc1d7802904420abc22b835700820ebc33893c327760a7c0c7802d03d21322037c0d729260ebc020806f09f613f402585590cfe19c438680e50442063c35c82cb0efe115a072c04101ae01bc27e8029075e062cb15804b01ce5324072406f8096010406b83af0e1a01bc18a850f01d60b54186816681d7524c2ac867f075e19c411082af031e257422b404b8096035a073c029000215e42bf8b36808300a40209411075e039ca0883af005201241ba40e7803a039c08e8a9f0afe26ca073c01d0af215cc4f780571361035e014801515060c242b98a80817f1a440fd405b80ba0da2026c0151519010619a801d28220eb40ae856f222a0a5c021402980b60074034802902ba1b1c36f91a9009a023c04a8385030a0002014c0690052010405f83dd2296050205fc319062e0b0c18786d4808301a40148369265619c4386873f0082097418c8317071a264c10984d30b7e0fb4018404180520da400087af0ce201a4396932b00b61c3405680750e660f64086816504b2236c16040298052128401480410ce21c9c1d68149228e04c4353893680830eb402082910daa01043d783dd0d0a054a020c3dd22961382014c3ad00b61c8c020802907ba05c2020c723075a016c03486c704420a2405f81310e1a14440d984970d22010205fc72305ce02fc00280eb01ce3e1a066c1210045024e00a8a8a81070f54971406f8e1a11c2034c70d0b01016e386858100b60c54189831102ba01a403780832bba4f0c105877d0001020e02d831506260c44034806f02ba0ebc38683d9229e206c192810f07da1194049836880df526418783d880d319c402d83110e1a1b1c1fa914b0daa082418a806f057e12740ae81952d12206c25b854500d101be02d83150832206a02dc05b00de4c6c04186710e1a0cec35c80cd04d60ebc19e935128221b4a066c2210cfd01be037805b067619fc1d787490d220c9439980cd2c26354a066c691038e516407a801680df020c02d833b2926) (ReplayFast.packedGroup 6 0x10dc08486f512a6066c9c182350b8616d2084c24f086e229c373827f046e4ccc2bf91ec80230644008809b0f4e02540ad8109058a065a008c0570322004203fc8871f0e06bc73140318ce64b44190803080f301fc03b854b057900ce08980790002296408f8acd078e048401981352866224c3a988112bc22a3209acb7b024300cc08f811304ba1c4403c82e302424a9c1d488dd0b82051c2dd8b6509e6056c3688b4f011e17342448b1e824301e454683a500022d6c0e6856b0afe2d04090816b014202c427c852f228e40dc1fd80bb05e21282090c0a1001d047e52c807900662bdc32b8001023e2d6a03cca59006601e408980410cae2bdc566822516b501e600e811300f223747ce83b9159a5be40198b4f07e22d9203ccaf700f22dec0f38032823f0c7c23d411d862a0c4c0ef83e904a5045e137811b139d00962d0847f014e18542ae8024822b01d41bd818280fb0a8403e4113814205fa020c3d50081014e050805282231b2cb1f963125bd043e18a8112820f23c400481d317a214645e14103836a086a07fc04909fa13ec33982bf093903eea178048815313440a6402b898a02a2013c0270056099a04fc265013d001e00381d881f3001c09a40f7800e072a07ac007064503be003811e818f001c06340eb800e555203cc00700f103a6003869681cf001c14140e5800e0a12071c0070609035600380d481af001c67740cb800e1582061c0072bd102ee0038bee8173001c35d40b1800e5822053c00724c5028e003883e8143001c3a5409b800e1d02049c00716cd024600383b48117001c56f407b800e2c2a039c007178901be0038b3280db001c5a14069800e2df202fc0070765015e003874680ab0b34056819100a3155c1b44049800e15c201fc00705f500d60038b5c8067001c5bc4025884222aa00fc859014d006e0038b50802f001c0654015800e007a006c711062216041a98711062216043f94007802a001c1d58311001a006c1c7400d800e00541d58025002e084400687f3000e00541888068804b005400383ab22e6006e0be85c0801b00540038017075600340488311106a1b5c17f801b070e08cc0248219002e09a40c3401b802e001c00a83ab106a0bfc188800d0dae0244386917314d20f5400d8095004a0be42fd871f05a207e2012c007002a0eac8b983d52a8a005400383ab25e2447412281fe8037001c00a83ab07aa5514057832a801b00542eb8007802e00340ae8007003605b402f8337001a001c00d801702ba017c01d873f07f6151400481d28037003438682d50066005400d80c3004a001c00682af0f8a354401f8721006a1c341778545225223c42dd80b08067005400d80c3004a001c00682af02ba005cabb8d510e4200fc01a8033068a1e5c17e88f08067005400d80c3002e0034abb8d510e420574028803300aa3374ab4869504562b42028c0d103760b64293805880670b8c00a801b0186005c00695771aa21c8415787c502ba1c3402b81bd00a2026c03993a90065015e00b800d2aee006c00a80c31aa21c8401a8007055e1f140ae80572752512410f823d011600540618191022a089c19486f700b314cc4784057802a006c0618017001a55dc6a887210e1a1a5435c401b80360d5c012403f804a005c17f822d07b6081413c4035801a1c34050401b800e005400d872300d9006e2b7801b0e1a003400382d50ab2112c273890b03da449a00dc00d002a1c3400385bb02c2025435482d50f8a057400b801b056e0b5c0af8625037a045a00dc00d02ba00d400a870d000e16ec0b082d5004a19bc00d80730c4a1c8c37d83fb08a20af201ac545000d0096006802502b9006e33780170e1a139403982ff2825001e006803f0e92006c003818c8037005c9289558800f00fc3a4801b000e494401a8b77009b00141ab4035807e1d2400d800d002a001c0ae80170e1a15dc2be8063006a17c411d844b1baa471c068806f061500d642180050529001e00d8015007e1d240618725001a0abc3e2801724a255640c6874924a2005c1fd87b309ce477401a822901d20d5c28a924709f21c1c2048969152e0e74a84859726a2001c0d68137009a40e48199285048501362d38704807f006c006815d002e012402f803f0e4601341a483fa809b005c00d800d02ba00fc39192c900be0124157816b0e7206f411881d2807f006c00687c502ba005406180d70e4200fc00b805f0e1a0a6c2dd82ad089500fe006815d0092006c06b80150186005c02f8cdd00aa2ad402b861480375044026800d02ba00fc024801b002e017c273834501710136006801b0e7500fe006801b0e921cea00dc2af002a005c04794f326a209ea006c00d0036005400b8369181210c200dc00d007e006c00b82ff002a1c3406180430e421d243498638807f005c00682ff002a1c3401f804d0186010c39080f9109e18e4ab982cb0e024abc0b881432236452a026c00d00371c8c00d403f801a1cfc00dc04d09410036006800b00361c8c91e401b82ea00362d6800d04722d345ac855f00363e1c4bd801501862d645a6857701262dda00dcaf5002e08e43eb803f0ade006a01fc017144a0e6c5ac8937055624a44968b590e463e947bd83e712f6073c0f78fab0de62ad43a4400d801a052401f815101fd00fe00b85ad001a01640a494a115da03ac00b85ff007e)))) (q (q (ReplayFast.packedGroup 6 0x1740d881a51ef21dcc41a809b1ffd0176019806100b9020e00080832b4e39ea041c1b9034a395a040c19f034a0d42038c099096a5432030c03306c20084388801d000201c405d806104ae126a038c00100e2155c124825f1c8501de56283c70796294441a96f880df06240fa406186f61c442ab8106806702841d4801500de002c46e825d22e61c4401983d1025e155c030406f875209748b992a707ee01841e8951f25e10186000827d0e2203c49784033800e0ee418880332df2035c1f98b49158e02a4049405f80021cec2ab827c80bb028401082f480b700dc050405599a6169c6b84041803a0574020405380ae003a022c103034a06e4713404180be03a400e80010082325c0cc8cbc8083007400080e9008a01042ab8214808b017c1b44041803a0004028846a804b0ef45624011804a014c02082ff00ae03bc0058ab3008a0044174806b0afa2872022c2ff008a002a020c00107a200940204053804a0dac020c057002d009600083d705fe009402080a7006a012e0038037007e02440a240418002001c01f8017007615ac3088889107a195c1eb804f0aea5adc0ee4025800e028400b40038046010c19c829d00050086010860d0142185c2c19147019d008600e834e8023069c003c835000e00440128a4e8023004401040258af2001c5284021800e29440038a4f000e205a008d4290001001e00882ab273e4cdc17f802101421c4400a8007254e0094147804b139e04c402080f502521ccc03a81ab052617da025c2ab00220bfc00392a7051e0094010939f266e028400a804b00820002025c0110556008438882ff000e005439980530096016c011404b82d60a440154041a54e4d24020816b01121c02020c0c303520c6409140258556004417f8007254e00849cf9337014200541ea9349051e05ac3808089038d001e00882ab004a50a41ea93372cf2001c079402580220aac010933705fe0054a8d80250e660dec1c292150082014c02589cf123e045407a810b2309014e9cf82ff2742180c9dd404b85de04b4004404184ba1c4402e80490ce6091ca1b954107f210749b6402580220aac010951b05fe010414880a1266e3e749e19215051e44ac012804901960302020c0110556008405082ff1f3a546c1478015000e0024380824b000246140c24011802a012c17482ab00220f5400080530082005400883d500020084399860300aa05ac1bd8049019607c43bb405580820084008873304ba01541ea82ab027a0e3ca39808f04ba1c4411f95210d890156025801107aa0004010873305560c5c1c283770632015409e820f28e6032c024807e80ab00541ea800105d20aac029c5a10af2287a020c015009600441ea80010042028439982e90556014c1c2837700aa010418c831700021c4409e820f28e601d41638795025501561ea81da80a7004438883d50b020004029857f0b062c92029c081000101062c18a1a8023526400a804b05d20aac00885a1016a287a008c041002a014c073800100aa05acab293c3055601bc11180ad0022098202ac055000e46fa029c0532932005402582e90042000401d82750aea010450f40538556014c03093c3044501860c8956480a7014c02580610206045a030c3a3033a06841598e2880a70aac0c8806129324a1a025c07700a6064401082ab051a282ca3992870eca52641bd83850142074409e80e301ca5204025407780a6064401082ab0e2201dc39980a1058e02c4098804b0106046a058c1910dd5020e38880b101060e1c24e848d009102c623e804881070124247820280ef0644137806fa932036403b80ec80a7014c000801528520f5401d801d021e15ac2e0806f072605f48b9406f8cfa064c26a8b270ae62c92029c001007650a400dc06f0aea006a010c73907aa451c000802100a6020659485951671014e155873900420f54000914701010086010873907aa0f4a010c0b100a6451c01082ab0002020600a80090e7202040b1818107f502068df846f04f9014e029802106ba273c1b0860d0ef646fc059405380420aac040805301aa002c2d0857300c502061888021002a0aac1d488dd254e3e741518083237e5a2c00080810d22180c06580db26ae4d44aa194a72b761bba06dc01506220ea4151968b11ba09dc22382b90092153a040c0db04f900860108131021e00040e685790101043e18886d6820706dc08140bf8e1e02fa064c4fd021d005600a8b4d0af22d6200ac001019200542408b4c800f4f0ca4c87390906001a08fc45107f5045e7a482b51c61044e37d86ff049a1d849cf918505fe0a3c145922725d60804283816f054d042615f848880531234014410787ee04ba058c3d5016103e62d39100819354d45bb40a98d96159496f40258e7a1a4ca4c92870c8e1c3c2dd93c3090602a49d0842d275203242438403080e18740838483265a4a1c8e181170e0205741c4839306be0ea401240c9a9324f0c241873d0e1e16ec34992870152191431b80c9094603e4008800081f3120c08340c9aa2e4ed42a68512815302a49a184a4815318dc16d85070a1200440ae86df01f24c1c0544011832246a40ae804910b20044a4c80b127861cf441a87390c6e191494385bb02b6023c24184290192127c28386df030903262418191250e119c24393a1085a32fc219826f265a04cc12788a70192) (ReplayFast.packedGroup 6 0x40e2011c01b0006014400480230e1e05ac16a873a804708b41ed80872a2e380200fc509090e0fea008c13f0cd617642e88ce5023d002e3b280c70eb10026008800300460024028835d0076008400280e501ed00260018025003e002c0048005079d009602d87488013002416f874929e6078c01084ce8047000c011801125ee0d72011c0a105010046008801f8d4a006e00180a08023002c42c80010006155c00880a10f4e18b413e4011879e002c42c85570002000c3a480070b3601ba006c19100225692005c003014212c2001c01f004a0d7401186bf0006007418e801b001a015c2588049004e0ccc37884a1092a123c42783070532002c37c84dd0dda0f2421380671fa640cc7678047045e0412013c01b0046000c02b84b10a061bfa012c4f90047008c001801b00ae019423840238006006c02b84b1003e0074006832f0006015c92586c10086050c37e831101220c4c18a801b0942012412881d70bca1e8469b40038046001c006801f012200ec063816b0036071c001802505121a9c1fd8733081e0122012c003003e1c3c00d80230386043401d80c7001a05ac01280610091009601281268007006c00f8023038e001c0068091007605ac387828105de1ccc0014023803e00ec063800d02d6006c5828023011a167c05e4023803e031c5828ab5000e0034048803b02d61c3c00e801b009219cc01181c12786040438c86c9004b10b401540238ce6031c5828ab502d61c3c01680230c8e1ccc345811300721bfa011c0c90ce60aec02e950d00e21af4138401f8026006e006839300361cbc02b802300024b9400f80250ab21844440910505e60d02012c85900021a942ab879700f9008e011835d06aa006a011c01d063a006c3978057001a001403c924b0df6081c199835b0f2e012401e84f9248e160400b942f0f8a14bc243813b18e235c46748c2304da179c6b580dd027205e47ef843b0819006e00d8023004a0034002815f037a0df2012c0250047003400d8023004e21648a5837f0b01009e011800d0036015c0348657000a0e4c00e807924961bec5a985f30aca1844444883d16be597c59a806b07720244116817701a24ef420b4023801a006c02b80690726008c00e8b530aca1844440882109da09cc0358afa804700049728b112029006e0138069004e051c00683930e1e001c04885bb003600048df910f02b2028c04e802f00e6022c03d80230dca04641a58f3b041a0f648a780fd2c9d00be00d80010afe01b200dc0c7003600ea013c027005e0034003865707264fb444084ed111220f40a38031077200cc00083d905560a942bf92ff158100ce003865707264fb444084ed028e031c55a8033157e4bfc57440338cae15d45768ac3044a293a018c70f000e16ec006809102d600c439c800700821c3c027873d2cbe07742f982e30e020b5401c4031800246fc8878032805f0cb4013cb5f06ba0096003815c80472d7c00381d5004a0a9200fc00101d602e2006c03100460da4024849528f2014c00e802f001a00fc0138045003e0b82006c007001900c6029801d0062001c02b83cf04b600f41ae85c10a060fea018c02f00be012c0248053005e00fc02f82d500fe2ad401b80c7007616ec0b08095055e0afc33980310d721a2c089933709061ccc25f407f80ae0cc2018c02f007e00c402fc70f00ae334c0bd8c7080a700a400380130e22015c39d869b00bd011602480fb015602ba017c07f008a014c0038029006e2ad401740318b760abc16a8108805f014c0038029018e00ec024804109a2133424393a1019a13241578030804f00bc013407f80a61c3c003804b80460b546a8404580a6001c0208029008a00ec55a804f05fe012c2ba96b6808b001cb0780450e7101be03781e080eb186455b80f880a3063438781310076090400980510b76443a028c03b002604c48df80a104f901160c880108087081c238402982ba004a00fc00900ad004e02280130052010c0248051003e155c37580618262491c243802a803f010c0248029003e01040228013000202b437584f9248e160407d83d903ca0472028c043003e004c014800100a202b43f98049008213e4923858101f6100408e809f07c5014602180490052007c02080130fe61b5427c92470b0214bc249811d012e164a021c04503e200a602280130db5007e009801f0aae010c02280130db6004c00f80610b820124014855700560142014c4870052147c061405180c2004c00f8557008a000402886eb09c20df412a4061808a13e4420401f803e0004056804500c221040284061803e000405684f900a3004c02286db00920004287942f0802124c243802b000e098cb02401f8002039c03f40138002004c38786d500a212e402884cd0e1e1afc3f9852f003e005400280cc80a31c3c32686430e2201144f9882b19461fcc36a8515094e13042958ca7191a0384233801f8092032c00f404580020114028405d80ba02dc0fb87a880bb127c1d3849c80a302840b1404580ba0104030870f0002011403a802d0192057c00a800900a20244339808108021942040c70f0aae13ec15f80bf0602138c0fb84a1008602dc39980fe80c30f74016405d8002001c02b8162808b01240658776806701140818e3103463cea010c033003a0184019836100420004040803300420d8403080830002)) (q (ReplayFast.packedGroup 3 0xb842d4800d05220a74002816b0092445c14480d311e2455c30c401180160024024848f0941002e014801b0006014400881bf002e00641fd82d3001608b200cc023002f004404a801b00824ebc06880c5002e0abc0ef88f10a86001400c4017824a006c001805107f60b6402c40118036000c028804100120abc01293af0022140c00b9517011e27cc0a74017809a1cea008c01b004a0aac004800300a2012400f846703220fec02a84c92a2e12340b0864901be1ecc042868f0022005c13680a50ece1db43a180751ccd0096004800300a2006c024801f0082005c9758023004a08b41ed82d2804b4b2403a8619156e) (q (ReplayFast.packedGroup 2 0x1c3a487110f4e155c03b8e008013000c0058b5b000a001c0048559003a0d742d78ac5006a2d7c0888b568017002c0018005000e00042c296f88017001400e80090006001c024800b0b1a104c34a880c8017001c3a4802100c615dc077400580060284005801300060144020800900220fec14c89f30942) (ReplayFast.packedGroup 1 0xa8003000a0084003874900160024009800106f603940074001801200040058003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33460 : (runProg 6 (evenMask 217) (s33460,get4 s33460 0) p33460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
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
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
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
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h47 h64 h74 h78 h80 h91 h96 h106 h109 h111 h112 h120 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33460 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R Z7444 u80 80),(R u1 Z4 1)⟩,⟨Z908,(R Z5040 u112 112),Z908,Z908⟩,⟨(R u106 Z1746 106),(R Z5958 u74 74),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2673,(R Z6855 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u68 Z173 68),Z3873,Z7639,(R u68 Z173 68)⟩,⟨Z1104,(R (R Z5343 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1955,Z6210,Z1955,Z1955⟩,⟨(R u53 Z2818 53),Z6997,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z387,(R (R Z4422 u32 32) u96 96),(R Z7848 u64 64),Z387⟩,⟨(R Z1231 u120 120),(R Z5535 u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 Z2125 121),(R Z6446 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3102 u122 122) u123 123),(R Z7133 u74 74),(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R u14 Z667 14),Z4676,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1481,Z5660,Z1481,Z1481⟩,⟨(R u47 Z2409 47),Z6719,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3422,(R Z7300 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,(R (R Z7467 u64 64) u80 80),(R u65 Z26 65)⟩,⟨(R Z968 u91 91),(R (R (R Z5120 u32 32) u96 96) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1813,(R Z6026 u64 64),Z1813,Z1813⟩,⟨(R Z2717 u120 120),(R Z6897 u74 74),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z228,(R (R Z4069 u32 32) u96 96),(R Z7684 u64 64),Z228⟩,⟨Z1124,(R (R Z5390 u109 109) u112 112),Z1124,Z1124⟩,⟨Z1974,Z6270,Z1974,Z1974⟩,⟨(R Z2881 u64 64),(R (R Z7052 u64 64) u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z532,(R (R Z4446 u32 32) u96 96),Z532,Z532⟩,⟨Z1300,(R (R Z5596 u32 32) u96 96),Z1300,Z1300⟩,⟨(R u47 Z2202 47),Z6510,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3199,(R (R Z7172 u64 64) u74 74),Z3199,Z3199⟩⟩,⟨⟨Z713,Z4910,Z713,Z713⟩,⟨(R u14 Z1517 14),(R (R Z5725 u109 109) u112 112),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u47 Z2456 47),(R (R Z6747 u64 64) u74 74),(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3496,(R Z7352 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3782,Z7503,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),Z6082,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),Z6920,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z306,Z4182,(R Z7740 u64 64),Z306⟩,⟨Z1157,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1157,Z1157⟩,⟨(R Z2024 u111 111),(R Z6316 u80 80),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2941 121),(R (R Z7072 u74 74) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4468 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1347,(R (R Z5622 u32 32) u96 96),Z1347,Z1347⟩,⟨(R Z2268 u42 42),Z6578,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7197 u80 80),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z748,(R (R Z4966 u32 32) u96 96),Z748,Z748⟩,⟨Z1567,(R Z5797 u112 112),Z1567,Z1567⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6781 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3547,(R Z7394 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3828,Z7576,(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),(R Z5251 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1909 117),(R Z6140 u74 74),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2760 53),(R Z6941 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7796 u64 64),(R u4 Z339 4)⟩,⟨Z1181,(R (R Z5493 u91 91) u112 112),Z1181,Z1181⟩,⟨Z2055,Z6378,Z2055,Z2055⟩,⟨(R u57 Z3012 57),(R Z7103 u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4606 u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5638 u32 32) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2356,Z6654,Z2356,Z2356⟩,⟨Z3355,Z7253,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z854 65),Z5003,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5842 u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2635,Z6819,Z2635,Z2635⟩,⟨Z3593,(R Z7423 u80 80),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3677,(R Z7451 u80 80),(R u1 Z11 1)⟩,⟨Z915,Z5045,Z915,Z915⟩,⟨Z1761,Z5974,Z1761,Z1761⟩,⟨Z2679,(R Z6873 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z180 1),Z3877,Z7648,(R u1 Z180 1)⟩,⟨Z1110,(R (R Z5347 u32 32) u96 96),Z1110,Z1110⟩,⟨Z1962,(R Z6232 u64 64),Z1962,Z1962⟩,⟨(R u53 Z2822 53),(R Z7015 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4433 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,(R (R Z5562 u109 109) u120 120),Z1235,Z1235⟩,⟨(R u106 Z2173 106),Z6458,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7141 u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u14 Z671 14),Z4686,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1495,(R Z5687 u112 112),Z1495,Z1495⟩,⟨(R u47 Z2413 47),(R Z6732 u74 74),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3428,(R Z7305 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R Z7474 u80 80),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R (R Z5125 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1817,Z6038,Z1817,Z1817⟩,⟨(R u53 Z2725 53),Z6904,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z258,Z4088,Z7693,Z258⟩,⟨Z1128,(R (R Z5399 u112 112) u120 120),Z1128,Z1128⟩,⟨(R u47 Z1982 47),Z6278,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2914 57),(R Z7057 u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4453 u32 32) u96 96) u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1310,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1310,Z1310⟩,⟨Z2219,Z6518,Z2219,Z2219⟩,⟨(R Z3206 u122 122),Z7179,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z717,Z4928,Z717,Z717⟩,⟨Z1531,(R Z5732 u112 112),Z1531,Z1531⟩,⟨(R u47 Z2463 47),(R Z6764 u80 80),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3503,Z7358,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3789,(R Z7511 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5235 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1857 68),(R Z6098 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),Z6926,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z317,(R (R Z4203 u32 32) u96 96),Z7754,Z317⟩,⟨Z1163,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1163,Z1163⟩,⟨(R Z2028 u111 111),(R Z6330 u80 80),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z7077 u74 74) u80 80),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u14 Z602 14),Z4506,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1364,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1364,Z1364⟩,⟨Z2276,Z6602,Z2276,Z2276⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7218,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R Z4980 u32 32) u96 96),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1571,Z5802,Z1571,Z1571⟩,⟨Z2582,(R Z6785 u80 80),Z2582,Z2582⟩,⟨Z3568,(R Z7400 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3833,Z7586,(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),Z5263,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1931,(R Z6154 u74 74),Z1931,Z1931⟩,⟨(R u117 Z2784 117),(R Z6958 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4354 u91 91) u120 120),Z7806,(R u4 Z346 4)⟩,⟨Z1186,(R (R Z5510 u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z2078 u112 112),(R Z6400 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3066,(R Z7109 u74 74),Z3066,Z3066⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4634 u109 109) u120 120),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1446 u96 96),(R (R Z5642 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u14 Z2363 14),(R Z6670 u64 64),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3373,Z7263,Z3373,Z3373⟩⟩,⟨⟨Z879,Z5011,Z879,Z879⟩,⟨(R u65 Z1689 65),Z5855,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R Z6828 u64 64),Z2658,Z2658⟩,⟨Z3611,(R Z7428 u80 80),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3694,(R Z7457 u80 80),(R u1 Z15 1)⟩,⟨Z938,(R (R Z5060 u32 32) u96 96),Z938,Z938⟩,⟨Z1788,Z5990,Z1788,Z1788⟩,⟨Z2690,(R Z6880 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z207 65),Z3881,Z7663,(R u65 Z207 65)⟩,⟨Z1116,(R (R Z5351 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1966,Z6242,Z1966,Z1966⟩,⟨(R u117 Z2846 117),(R Z7030 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),Z5585,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),Z6478,(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7151 u64 64) u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z705,(R Z4694 u120 120),Z705,Z705⟩,⟨Z1499,Z5695,Z1499,Z1499⟩,⟨(R u47 Z2417 47),(R Z6736 u74 74),(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3471,Z7328,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R Z7479 u80 80),(R u65 Z34 65)⟩,⟨(R u4 Z984 4),(R Z5157 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),Z6046,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),Z6908,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4137 u32 32) u96 96),Z7701,(R Z276 u78 78)⟩,⟨Z1132,Z5405,Z1132,Z1132⟩,⟨Z2000,(R Z6292 u64 64),Z2000,Z2000⟩,⟨(R u57 Z2920 57),(R Z7062 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4458 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1319,(R (R Z5605 u32 32) u96 96),Z1319,Z1319⟩,⟨(R (R Z2238 u111 111) u123 123),Z6538,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R Z3233 u64 64),(R Z7187 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u47 Z721 47),Z4943,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5737 u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2472,Z6770,Z2472,Z2472⟩,⟨Z3531,Z7368,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3799,Z7529,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1023,Z1023⟩,⟨(R u68 Z1863 68),(R (R Z6110 u74 74) u80 80),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),(R Z6932 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z327,Z4230,Z7764,Z327⟩,⟨Z1169,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1169,Z1169⟩,⟨Z2033,(R (R Z6346 u64 64) u80 80),Z2033,Z2033⟩,⟨(R u57 Z2951 57),(R Z7084 u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4543,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1404,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1404,Z1404⟩,⟨(R Z2293 u112 112),Z6622,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3327,Z7228,Z3327,Z3327⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z4985 u32 32) u96 96),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1593,(R (R (R Z5819 u109 109) u112 112) u120 120),Z1593,Z1593⟩,⟨(R Z2607 u122 122),(R Z6789 u80 80),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3577,(R Z7409 u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3854,Z7599,(R u68 Z165 68)⟩,⟨Z1082,(R (R Z5288 u109 109) u120 120),Z1082,Z1082⟩,⟨Z1942,(R (R Z6168 u64 64) u74 74),Z1942,Z1942⟩,⟨(R u117 Z2788 117),(R Z6970 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4370 u32 32) u96 96),(R Z7822 u64 64),(R u4 Z353 4)⟩,⟨Z1205,(R (R Z5515 u32 32) u96 96),Z1205,Z1205⟩,⟨(R (R Z2082 u112 112) u120 120),Z6414,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R Z3075 u64 64),(R Z7118 u74 74),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4649 u112 112),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1471,(R (R Z5646 u32 32) u96 96),Z1471,Z1471⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6688 u64 64),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3385,(R Z7282 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z888,Z5028,Z888,Z888⟩,⟨(R u65 Z1703 65),Z5860,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2665 u123 123),(R Z6838 u64 64),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3635,(R (R Z7433 u64 64) u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,(R Z7462 u80 80),(R u65 Z21 65)⟩,⟨Z956,(R (R Z5115 u32 32) u96 96),Z956,Z956⟩,⟨Z1802,Z6006,Z1802,Z1802⟩,⟨(R Z2713 u120 120),(R (R Z6886 u74 74) u80 80),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z214 65),Z3886,Z7674,(R u65 Z214 65)⟩,⟨Z1120,Z5358,Z1120,Z1120⟩,⟨Z1970,Z6260,Z1970,Z1970⟩,⟨Z2869,(R Z7042 u74 74),Z2869,Z2869⟩⟩,⟨⟨Z512,(R (R (R Z4442 u32 32) u96 96) u112 112),Z512,Z512⟩,⟨(R u121 Z1280 121),(R (R Z5592 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2194 47),Z6494,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R Z3181 u64 64),(R (R Z7162 u64 64) u74 74),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u47 Z709 47),(R Z4714 u120 120),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1507,(R Z5717 u109 109),Z1507,Z1507⟩,⟨(R u47 Z2421 47),(R Z6740 u74 74),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3489,(R Z7342 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3775,(R (R Z7488 u64 64) u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5195 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1834 4),Z6070,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),Z6913,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z291,Z4166,(R Z7726 u64 64),Z291⟩,⟨Z1138,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1138,Z1138⟩,⟨Z2010,(R Z6306 u80 80),Z2010,Z2010⟩,⟨(R u57 Z2928 57),(R (R Z7068 u74 74) u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4464 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R (R Z5618 u32 32) u96 96) u112 112),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2248,Z6562,Z2248,Z2248⟩,⟨(R (R Z3260 u111 111) u123 123),(R Z7192 u80 80),(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨(R u47 Z725 47),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1553,(R Z5791 u109 109),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6777,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3539,(R Z7387 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3809,(R Z7566 u64 64),(R u4 Z146 4)⟩,⟨(R u117 Z1053 117),(R (R Z5244 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1879 53),(R Z6126 u74 74),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2756 53),(R Z6936 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z332,Z4302,(R Z7786 u64 64),Z332⟩,⟨Z1177,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1177,Z1177⟩,⟨Z2044,Z6358,Z2044,Z2044⟩,⟨(R u57 Z3001 57),(R Z7093 u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4598,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1420 u32 32),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2348,Z6634,Z2348,Z2348⟩,⟨Z3341,Z7242,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4989 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5834 u109 109) u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R Z2611 u122 122),Z6800,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3585,(R Z7417 u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3861,(R Z7622 u64 64),(R u68 Z169 68)⟩,⟨Z1098,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1098,Z1098⟩,⟨Z1949,Z6190,Z1949,Z1949⟩,⟨(R u53 Z2808 53),(R Z6981 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4406 u120 120),Z7838,(R u68 Z372 68)⟩,⟨Z1209,(R (R Z5519 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6426,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3098,(R Z7126 u74 74),Z3098,Z3098⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4658 u112 112) u120 120),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1475,(R (R Z5650 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u47 Z2405 47),(R Z6710 u64 64),(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3413,(R Z7296 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z897,(R Z5035 u109 109),Z897,Z897⟩,⟨Z1735,Z5866,Z1735,Z1735⟩,⟨Z2669,Z6844,Z2669,Z2669⟩,⟨Z3644,(R Z7439 u80 80),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3672,(R Z7447 u80 80),(R u1 Z7 1)⟩,⟨Z911,(R Z5041 u112 112),Z911,Z911⟩,⟨(R u106 Z1749 106),Z5962,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2675,(R Z6862 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z174 68),Z3874,Z7641,(R u68 Z174 68)⟩,⟨Z1105,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1105,Z1105⟩,⟨Z1957,Z6214,Z1957,Z1957⟩,⟨(R u53 Z2819 53),(R Z7000 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4425 u32 32) u96 96),(R Z7851 u64 64),(R u1 Z389 1)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5551 u109 109),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u106 Z2163 106),Z6450,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z3104 u122 122),(R Z7135 u74 74),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u14 Z668 14),(R Z4678 u120 120),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1484,(R Z5672 u109 109),Z1484,Z1484⟩,⟨(R u47 Z2410 47),Z6725,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3424,(R Z7301 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,(R Z7468 u80 80),(R u65 Z27 65)⟩,⟨(R Z969 u91 91),(R (R Z5121 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1814,(R Z6028 u64 64),Z1814,Z1814⟩,⟨(R Z2718 u120 120),(R (R Z6900 u64 64) u74 74),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u14 Z248 14),(R (R Z4070 u32 32) u96 96),(R Z7687 u64 64),(R u14 Z248 14)⟩,⟨Z1125,(R (R Z5393 u109 109) u120 120),Z1125,Z1125⟩,⟨Z1975,Z6272,Z1975,Z1975⟩,⟨(R Z2883 u64 64),(R (R Z7053 u74 74) u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4447 u32 32) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1302,(R (R Z5597 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2204,Z6513,Z2204,Z2204⟩,⟨Z3200,(R Z7173 u80 80),Z3200,Z3200⟩⟩,⟨⟨(R u47 Z714 47),(R Z4922 u91 91),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1518,(R (R Z5728 u109 109) u120 120),Z1518,Z1518⟩,⟨(R u47 Z2458 47),(R Z6749 u80 80),(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3498,Z7353,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3784,Z7504,Z88⟩,⟨(R u68 Z1008 68),(R (R Z5215 u91 91) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),Z6086,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),Z6921,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z310,Z4198,(R Z7747 u64 64),Z310⟩,⟨Z1158,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z1158,Z1158⟩,⟨(R Z2025 u111 111),(R Z6318 u80 80),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2942 121),(R (R Z7073 u74 74) u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4486 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1349,(R (R Z5623 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u106 Z2270 106),Z6588,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7198 u80 80),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z4972 u112 112),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨Z1568,(R (R Z5798 u112 112) u120 120),Z1568,Z1568⟩,⟨Z2560,(R Z6782 u80 80),Z2560,Z2560⟩,⟨Z3550,(R Z7397 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3829,(R Z7577 u64 64),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),Z5259,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1913 117),(R Z6142 u74 74),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2761 53),(R Z6942 u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4334 u91 91),Z7797,(R u4 Z340 4)⟩,⟨Z1182,(R Z5494 u91 91),Z1182,Z1182⟩,⟨Z2056,Z6386,Z2056,Z2056⟩,⟨(R u57 Z3014 57),(R (R Z7106 u64 64) u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4612,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R (R Z5639 u32 32) u96 96) u120 120),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u14 Z2357 14),Z6658,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3357,(R Z7256 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z859,(R Z5004 u109 109),Z859,Z859⟩,⟨(R Z1605 u91 91),(R (R Z5843 u112 112) u120 120),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2639,Z6820,Z2639,Z2639⟩,⟨Z3594,(R Z7424 u80 80),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R (R Z7452 u64 64) u80 80),(R u1 Z12 1)⟩,⟨Z916,Z5048,Z916,Z916⟩,⟨Z1765,Z5978,Z1765,Z1765⟩,⟨Z2681,Z6874,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z186 1),Z3878,(R Z7651 u64 64),(R u1 Z186 1)⟩,⟨Z1113,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1113,Z1113⟩,⟨Z1963,(R Z6234 u80 80),Z1963,Z1963⟩,⟨(R u117 Z2843 117),(R Z7021 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4434 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5570 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6462,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7143 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z672 14),Z4690,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1496,(R (R Z5689 u112 112) u120 120),Z1496,Z1496⟩,⟨(R u47 Z2414 47),(R (R Z6733 u74 74) u80 80),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3430,(R (R Z7306 u64 64) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,(R Z7475 u80 80),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),(R (R Z5126 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,Z6040,Z1818,Z1818⟩,⟨(R u53 Z2726 53),Z6905,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z264,(R Z4092 u109 109),Z7695,Z264⟩,⟨Z1129,(R Z5402 u112 112),Z1129,Z1129⟩,⟨Z1984,Z6280,Z1984,Z1984⟩,⟨(R u57 Z2916 57),(R Z7058 u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4454 u32 32) u96 96) u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1311,(R (R Z5602 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2224,Z6526,Z2224,Z2224⟩,⟨(R Z3207 u122 122),Z7182,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4937 u91 91),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1533,(R Z5733 u112 112),Z1533,Z1533⟩,⟨Z2465,Z6767,Z2465,Z2465⟩,⟨Z3505,Z7360,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3792,Z7516,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5236 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),(R Z6100 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),Z6928,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z321,Z4218,Z7757,Z321⟩,⟨Z1164,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1164,Z1164⟩,⟨(R Z2029 u111 111),(R Z6334 u80 80),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2947 57),(R (R Z7078 u74 74) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4526 u112 112),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1367,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1367,Z1367⟩,⟨Z2278,Z6606,Z2278,Z2278⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7220,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u14 Z759 14),(R (R Z4982 u32 32) u96 96),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1572,Z5806,Z1572,Z1572⟩,⟨Z2583,(R Z6786 u80 80),Z2583,Z2583⟩,⟨Z3572,(R Z7401 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3835,(R Z7587 u64 64),(R u68 Z162 68)⟩,⟨Z1070,(R Z5277 u109 109),Z1070,Z1070⟩,⟨Z1935,(R Z6156 u74 74),Z1935,Z1935⟩,⟨(R u117 Z2785 117),Z6964,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4358 u91 91),(R Z7807 u64 64),(R u4 Z347 4)⟩,⟨Z1195,(R (R Z5512 u32 32) u96 96),Z1195,Z1195⟩,⟨(R Z2079 u120 120),Z6402,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3072,(R Z7112 u74 74),Z3072,Z3072⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4636 u109 109) u120 120),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1447,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1447,Z1447⟩,⟨(R u14 Z2364 14),(R Z6672 u64 64),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3375,(R Z7264 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z882,(R Z5021 u109 109),Z882,Z882⟩,⟨(R u65 Z1692 65),Z5856,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u123 123),Z6829,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3613,(R Z7429 u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R Z7459 u80 80),(R u1 Z16 1)⟩,⟨Z940,(R (R Z5075 u32 32) u96 96),Z940,Z940⟩,⟨Z1789,Z5994,Z1789,Z1789⟩,⟨Z2694,(R Z6883 u64 64),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z208 65),Z3882,(R Z7666 u64 64),(R u65 Z208 65)⟩,⟨Z1117,Z5352,Z1117,Z1117⟩,⟨Z1967,Z6250,Z1967,Z1967⟩,⟨(R u117 Z2847 117),(R Z7036 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z436 u74 74),(R (R (R Z4439 u32 32) u96 96) u109 109),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u121 Z1270 121),(R (R Z5587 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),Z6486,(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨Z3158,(R (R Z7157 u64 64) u74 74),Z3158,Z3158⟩⟩,⟨⟨Z706,Z4697,Z706,Z706⟩,⟨Z1500,Z5696,Z1500,Z1500⟩,⟨(R u47 Z2418 47),(R Z6737 u74 74),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3472,Z7332,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R (R Z7482 u64 64) u80 80),Z35⟩,⟨(R u4 Z986 4),(R Z5179 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),Z6050,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z6909,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4138 u32 32) u96 96),(R Z7704 u64 64),(R Z279 u78 78)⟩,⟨Z1134,(R Z5408 u120 120),Z1134,Z1134⟩,⟨Z2004,(R Z6294 u80 80),Z2004,Z2004⟩,⟨(R u57 Z2922 57),(R Z7064 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4459 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1325,(R (R Z5606 u32 32) u96 96),Z1325,Z1325⟩,⟨(R (R Z2240 u111 111) u123 123),Z6542,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3246,(R Z7188 u80 80),Z3246,Z3246⟩⟩,⟨⟨Z722,(R Z4944 u109 109),Z722,Z722⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5743 u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2480 u64 64),Z6773,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3534,(R Z7369 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3801,Z7540,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5241 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),(R Z6114 u74 74),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,(R Z6933 u80 80),Z2753,Z2753⟩⟩,⟨⟨Z328,(R (R Z4261 u32 32) u96 96),(R Z7765 u64 64),Z328⟩,⟨Z1172,(R (R Z5457 u91 91) u112 112),Z1172,Z1172⟩,⟨Z2036,(R (R Z6348 u64 64) u80 80),Z2036,Z2036⟩,⟨(R u57 Z2953 57),(R Z7087 u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z615,(R Z4590 u109 109),Z615,Z615⟩,⟨(R Z1415 u32 32),(R (R (R Z5631 u32 32) u96 96) u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u47 Z2299 47),(R Z6626 u64 64),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3331,Z7229,Z3331,Z3331⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4986 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1594,(R (R Z5821 u109 109) u112 112),Z1594,Z1594⟩,⟨(R Z2608 u122 122),(R Z6791 u80 80),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3579,(R (R Z7410 u64 64) u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3858,Z7601,(R u68 Z166 68)⟩,⟨Z1087,(R (R Z5294 u112 112) u120 120),Z1087,Z1087⟩,⟨Z1945,Z6170,Z1945,Z1945⟩,⟨(R u117 Z2789 117),Z6973,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4372 u32 32) u96 96),(R Z7832 u64 64),(R u68 Z361 68)⟩,⟨(R Z1206 u32 32),(R (R Z5516 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2083,Z6418,Z2083,Z2083⟩,⟨Z3095,(R Z7122 u74 74),Z3095,Z3095⟩⟩,⟨⟨(R u14 Z660 14),(R Z4650 u112 112),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1472,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1472,Z1472⟩,⟨(R u47 Z2402 47),Z6694,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3386,(R Z7286 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z890,(R (R Z5029 u109 109) u112 112),Z890,Z890⟩,⟨Z1706,Z5861,Z1706,Z1706⟩,⟨Z2666,Z6839,Z2666,Z2666⟩,⟨Z3639,(R Z7434 u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R Z7463 u80 80),(R u65 Z22 65)⟩,⟨(R Z964 u91 91),(R (R Z5116 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1803,Z6010,Z1803,Z1803⟩,⟨(R Z2714 u120 120),(R Z6889 u74 74),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3947 u112 112),(R Z7677 u64 64),(R u65 Z218 65)⟩,⟨Z1121,(R Z5366 u112 112),Z1121,Z1121⟩,⟨Z1971,Z6262,Z1971,Z1971⟩,⟨Z2872,(R Z7047 u74 74),Z2872,Z2872⟩⟩,⟨⟨Z514,(R (R (R Z4443 u32 32) u96 96) u112 112),Z514,Z514⟩,⟨(R Z1282 u91 91),(R (R Z5593 u32 32) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u47 Z2196 47),Z6498,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R Z3182 u64 64),(R (R Z7166 u64 64) u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z710,Z4727,Z710,Z710⟩,⟨(R u14 Z1508 14),(R Z5718 u112 112),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u47 Z2425 47),(R Z6742 u74 74),(R u47 Z2425 47),(R u47 Z2425 47)⟩,⟨Z3491,Z7343,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3776,Z7497,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z5197,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),Z6074,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),Z6915,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z302,(R Z4174 u120 120),Z7728,Z302⟩,⟨Z1146,(R (R Z5424 u91 91) u112 112),Z1146,Z1146⟩,⟨Z2013,(R Z6310 u80 80),Z2013,Z2013⟩,⟨(R u57 Z2929 57),(R (R Z7069 u74 74) u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4465 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R Z5619 u32 32) u96 96),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R Z2264 u42 42),(R Z6566 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3261 u111 111),(R Z7193 u80 80),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z742,(R (R Z4959 u91 91) u112 112),Z742,Z742⟩,⟨Z1564,(R (R Z5792 u109 109) u120 120),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6778 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3540,Z7388,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3823,Z7567,(R u4 Z147 4)⟩,⟨(R u117 Z1056 117),(R (R Z5245 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1900 117),(R Z6130 u74 74),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2757 53),(R Z6937 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z333,Z4303,(R Z7790 u64 64),Z333⟩,⟨Z1178,(R (R Z5488 u91 91) u112 112),Z1178,Z1178⟩,⟨Z2047,Z6362,Z2047,Z2047⟩,⟨(R u57 Z3002 57),(R (R Z7094 u64 64) u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4600,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1435,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1435,Z1435⟩,⟨Z2350,Z6638,Z2350,Z2350⟩,⟨Z3351,Z7244,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4990 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5836 u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2613,Z6806,Z2613,Z2613⟩,⟨Z3586,(R Z7419 u80 80),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3862,(R Z7632 u64 64),(R u68 Z170 68)⟩,⟨Z1100,(R (R Z5327 u32 32) u96 96),Z1100,Z1100⟩,⟨Z1950,Z6194,Z1950,Z1950⟩,⟨(R u53 Z2809 53),Z6983,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4410,(R Z7839 u64 64),(R u68 Z373 68)⟩,⟨Z1211,(R (R Z5520 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6430,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R Z3099 u122 122) u123 123),(R (R Z7127 u64 64) u74 74),(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4659 u112 112) u120 120),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1476,(R (R Z5651 u32 32) u96 96),Z1476,Z1476⟩,⟨(R u47 Z2406 47),(R Z6712 u64 64),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3417,(R Z7297 u80 80),Z3417,Z3417⟩⟩,⟨⟨Z899,(R Z5036 u112 112),Z899,Z899⟩,⟨(R Z1738 u42 42),Z5867,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2670,Z6846,Z2670,Z2670⟩,⟨Z3645,(R Z7440 u80 80),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3674,(R Z7448 u80 80),(R u1 Z8 1)⟩,⟨Z913,Z5042,Z913,Z913⟩,⟨Z1750,Z5966,Z1750,Z1750⟩,⟨Z2677,(R Z6868 u64 64),Z2677,Z2677⟩⟩,⟨⟨Z175,Z3875,(R Z7642 u64 64),Z175⟩,⟨Z1107,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1107,Z1107⟩,⟨Z1959,Z6218,Z1959,Z1959⟩,⟨(R u53 Z2820 53),Z7005,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4426 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5552 u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u106 Z2164 106),Z6454,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7136 u64 64) u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4681,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1485,(R (R Z5683 u109 109) u120 120),Z1485,Z1485⟩,⟨(R u47 Z2411 47),Z6727,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3425,(R Z7302 u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,(R Z7472 u80 80),(R u65 Z28 65)⟩,⟨Z970,(R (R (R Z5123 u32 32) u96 96) u120 120),Z970,Z970⟩,⟨Z1815,(R Z6030 u74 74),Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z6901,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z251,(R (R Z4072 u32 32) u96 96),Z7691,Z251⟩,⟨Z1126,(R Z5395 u109 109),Z1126,Z1126⟩,⟨Z1976,Z6274,Z1976,Z1976⟩,⟨(R Z2884 u64 64),(R Z7055 u74 74),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z541,(R (R Z4449 u32 32) u96 96),Z541,Z541⟩,⟨Z1305,(R (R Z5599 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u47 Z2207 47),Z6514,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3204,Z7176,Z3204,Z3204⟩⟩,⟨⟨(R u47 Z715 47),(R (R Z4924 u32 32) u96 96),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u14 Z1519 14),(R Z5730 u109 109),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u47 Z2459 47),Z6760,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3500,Z7356,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3786,Z7508,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5222 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),Z6088,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),Z6922,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z315,(R (R Z4201 u32 32) u96 96),Z7748,Z315⟩,⟨Z1160,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1160,Z1160⟩,⟨Z2026,(R Z6322 u80 80),Z2026,Z2026⟩,⟨(R u121 Z2943 121),(R (R Z7074 u74 74) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4498 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1358,(R (R Z5624 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u106 Z2271 106),Z6594,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7200 u80 80),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z4975 u120 120),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1569,(R Z5800 u112 112),Z1569,Z1569⟩,⟨Z2576,(R Z6783 u80 80),Z2576,Z2576⟩,⟨Z3564,(R Z7398 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3830,Z7582,(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),(R Z5260 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1919 u109 109),(R Z6146 u74 74),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2762 53),(R Z6944 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4338 u91 91) u109 109),Z7801,(R u4 Z341 4)⟩,⟨Z1183,(R (R Z5505 u91 91) u120 120),Z1183,Z1183⟩,⟨Z2060,Z6394,Z2060,Z2060⟩,⟨(R u57 Z3015 57),(R Z7107 u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4622 u109 109) u112 112),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1444 u91 91),(R (R Z5640 u32 32) u96 96),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u14 Z2358 14),Z6666,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3359,Z7259,Z3359,Z3359⟩⟩,⟨⟨Z864,(R Z5005 u112 112),Z864,Z864⟩,⟨(R u1 Z1663 1),(R Z5846 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,Z6823,Z2645,Z2645⟩,⟨Z3595,(R Z7425 u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R Z7455 u80 80),(R u1 Z13 1)⟩,⟨Z917,Z5050,Z917,Z917⟩,⟨Z1782,Z5982,Z1782,Z1782⟩,⟨Z2683,(R Z6877 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z202 65),Z3879,Z7656,(R u65 Z202 65)⟩,⟨Z1114,(R (R Z5349 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1964,(R Z6236 u80 80),Z1964,Z1964⟩,⟨(R u117 Z2844 117),Z7023,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4436 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z5571 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),Z6470,(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7144 u64 64) u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u14 Z676 14),Z4692,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1497,(R Z5691 u112 112),Z1497,Z1497⟩,⟨(R u47 Z2415 47),(R Z6734 u74 74),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3456,Z7316,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,(R Z7477 u80 80),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),(R Z5134 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),(R Z6042 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),Z6906,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z270,(R Z4094 u112 112),(R Z7696 u64 64),Z270⟩,⟨Z1130,Z5403,Z1130,Z1130⟩,⟨(R u47 Z1986 47),Z6286,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2917 57),(R Z7059 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1313,(R (R Z5603 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2230,(R Z6530 u64 64),Z2230,Z2230⟩,⟨(R Z3209 u122 122),Z7184,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z719,Z4938,Z719,Z719⟩,⟨Z1535,(R (R Z5734 u112 112) u120 120),Z1535,Z1535⟩,⟨Z2467,Z6768,Z2467,Z2467⟩,⟨Z3527,(R Z7361 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3794,Z7520,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5238 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),(R Z6102 u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),Z6930,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z322,(R Z4222 u109 109),(R Z7758 u64 64),Z322⟩,⟨Z1166,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1166,Z1166⟩,⟨Z2030,(R Z6336 u80 80),Z2030,Z2030⟩,⟨(R u57 Z2948 57),(R (R Z7080 u74 74) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4528 u112 112),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1394,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u120 120),Z1394,Z1394⟩,⟨(R u106 Z2282 106),Z6610,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3319,Z7221,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z762 14),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1573,(R (R Z5817 u109 109) u112 112),Z1573,Z1573⟩,⟨Z2585,(R Z6787 u80 80),Z2585,Z2585⟩,⟨Z3574,(R Z7405 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3837,Z7591,(R u68 Z163 68)⟩,⟨Z1076,(R Z5278 u112 112),Z1076,Z1076⟩,⟨Z1937,(R Z6162 u74 74),Z1937,Z1937⟩,⟨(R u117 Z2786 117),Z6965,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4359 u91 91),(R Z7817 u64 64),(R u4 Z351 4)⟩,⟨Z1198,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1198,Z1198⟩,⟨(R (R Z2080 u112 112) u120 120),Z6406,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R Z3073 u64 64),(R Z7114 u74 74),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4638 u109 109),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1469,(R (R Z5644 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u14 Z2368 14),Z6682,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3382,Z7272,Z3382,Z3382⟩⟩,⟨⟨Z885,(R Z5022 u112 112),Z885,Z885⟩,⟨(R u65 Z1698 65),(R Z5858 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u123 123),Z6833,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3620,(R Z7430 u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R (R Z7460 u64 64) u80 80),(R u1 Z18 1)⟩,⟨Z941,(R (R (R Z5089 u32 32) u91 91) u96 96),Z941,Z941⟩,⟨Z1790,Z5998,Z1790,Z1790⟩,⟨Z2706,(R Z6884 u74 74),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z212 65),Z3883,(R Z7672 u64 64),(R u65 Z212 65)⟩,⟨Z1118,(R Z5356 u112 112),Z1118,Z1118⟩,⟨Z1968,Z6254,Z1968,Z1968⟩,⟨(R u117 Z2848 117),(R Z7037 u74 74),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4440 u32 32) u96 96) u109 109),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1271 121),(R (R (R Z5590 u32 32) u96 96) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,(R Z6490 u64 64),Z2189,Z2189⟩,⟨(R Z3179 u64 64),(R Z7159 u74 74),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z707,Z4699,Z707,Z707⟩,⟨Z1505,(R Z5698 u120 120),Z1505,Z1505⟩,⟨(R u47 Z2419 47),(R Z6738 u74 74),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3475,Z7333,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3762,(R Z7484 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R Z5183 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),Z6054,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),Z6910,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4142,Z7710,(R Z280 u78 78)⟩,⟨Z1135,Z5409,Z1135,Z1135⟩,⟨Z2007,(R Z6298 u80 80),Z2007,Z2007⟩,⟨(R u57 Z2926 57),(R Z7066 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4461 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1336 u122 122),(R (R Z5607 u32 32) u96 96),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6546,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R (R Z3258 u111 111) u123 123),(R Z7190 u80 80),(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨(R u47 Z723 47),(R Z4945 u112 112),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5789 u109 109) u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2507,Z6774,Z2507,Z2507⟩,⟨Z3536,Z7373,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3803,(R Z7556 u64 64),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),(R (R Z5242 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,(R Z6118 u74 74),Z1871,Z1871⟩,⟨(R u53 Z2754 53),(R Z6934 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z329,(R (R Z4262 u32 32) u96 96),Z7782,Z329⟩,⟨Z1175,(R Z5476 u91 91),Z1175,Z1175⟩,⟨Z2038,Z6350,Z2038,Z2038⟩,⟨(R u57 Z2955 57),(R Z7089 u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z637,(R Z4594 u112 112),Z637,Z637⟩,⟨Z1418,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1418,Z1418⟩,⟨(R u47 Z2308 47),(R Z6628 u64 64),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3337,(R Z7237 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4987 u32 32) u96 96) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1595,(R (R Z5822 u109 109) u112 112),Z1595,Z1595⟩,⟨Z2609,(R (R Z6792 u64 64) u80 80),Z2609,Z2609⟩,⟨Z3582,(R Z7411 u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3859,Z7608,(R u68 Z167 68)⟩,⟨Z1088,(R Z5297 u112 112),Z1088,Z1088⟩,⟨Z1946,(R Z6174 u80 80),Z1946,Z1946⟩,⟨Z2806,Z6976,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z366 68),Z4374,Z7833,(R u68 Z366 68)⟩,⟨(R Z1207 u32 32),(R (R (R Z5517 u32 32) u96 96) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2095 57),Z6422,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3096,(R Z7123 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u14 Z661 14),(R Z4651 u112 112),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1473,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1473,Z1473⟩,⟨(R u47 Z2403 47),(R Z6698 u64 64),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3388,(R Z7292 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z891,(R Z5030 u109 109),Z891,Z891⟩,⟨Z1712,(R Z5864 u120 120),Z1712,Z1712⟩,⟨Z2667,Z6842,Z2667,Z2667⟩,⟨Z3641,(R Z7435 u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3730,(R Z7464 u80 80),(R u65 Z24 65)⟩,⟨Z966,(R (R Z5118 u32 32) u96 96),Z966,Z966⟩,⟨Z1805,Z6014,Z1805,Z1805⟩,⟨(R Z2715 u120 120),(R Z6891 u74 74),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z219 65),Z3950,Z7678,(R u65 Z219 65)⟩,⟨Z1122,Z5370,Z1122,Z1122⟩,⟨Z1972,Z6266,Z1972,Z1972⟩,⟨Z2878,(R Z7048 u74 74),Z2878,Z2878⟩⟩,⟨⟨Z515,(R (R (R Z4444 u32 32) u96 96) u112 112),Z515,Z515⟩,⟨Z1288,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1288,Z1288⟩,⟨Z2197,Z6502,Z2197,Z2197⟩,⟨Z3183,(R Z7168 u74 74),Z3183,Z3183⟩⟩,⟨⟨Z711,(R Z4906 u91 91),Z711,Z711⟩,⟨Z1509,(R Z5721 u120 120),Z1509,Z1509⟩,⟨(R u47 Z2426 47),(R Z6744 u74 74),(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3493,Z7347,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3778,Z7501,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z5199,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),Z6077,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),(R Z6916 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z303,(R Z4175 u120 120),(R Z7729 u64 64),Z303⟩,⟨Z1151,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1151,Z1151⟩,⟨Z2016,(R Z6312 u80 80),Z2016,Z2016⟩,⟨(R u121 Z2939 121),(R (R Z7070 u74 74) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4466 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R Z5620 u32 32) u96 96),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R Z2266 u42 42),(R Z6568 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z7194 u80 80),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨Z743,(R Z4960 u91 91),Z743,Z743⟩,⟨Z1565,(R Z5795 u109 109),Z1565,Z1565⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6779 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3543,(R Z7391 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3826,Z7568,(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R (R Z5246 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),(R Z6134 u74 74),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),(R Z6938 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z334,Z4310,Z7792,Z334⟩,⟨Z1179,(R (R Z5489 u91 91) u112 112),Z1179,Z1179⟩,⟨Z2050,Z6366,Z2050,Z2050⟩,⟨(R u57 Z3003 57),(R Z7095 u74 74),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4602,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1436,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1436,Z1436⟩,⟨Z2351,Z6646,Z2351,Z2351⟩,⟨Z3352,(R Z7247 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z849 65),Z4991,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5838 u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2623,Z6814,Z2623,Z2623⟩,⟨Z3589,(R Z7421 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3866,Z7633,(R u68 Z171 68)⟩,⟨Z1101,(R (R Z5340 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1952,Z6202,Z1952,Z1952⟩,⟨(R u53 Z2810 53),(R Z6991 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4411,(R Z7842 u64 64),(R u68 Z379 68)⟩,⟨(R Z1229 u96 96),Z5521,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6434,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3100 u122 122) u123 123),(R Z7128 u74 74),(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4666 u112 112),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1478,(R (R Z5652 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u47 Z2407 47),(R Z6713 u74 74),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3418,(R Z7298 u80 80),Z3418,Z3418⟩⟩,⟨⟨Z901,(R Z5037 u112 112),Z901,Z901⟩,⟨(R u106 Z1743 106),Z5903,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2671,(R Z6847 u64 64),Z2671,Z2671⟩,⟨Z3647,(R Z7442 u80 80),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3675,(R Z7449 u80 80),(R u1 Z9 1)⟩,⟨Z914,Z5044,Z914,Z914⟩,⟨(R u106 Z1755 106),(R Z5970 u80 80),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2678,Z6870,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z176 1),Z3876,Z7647,(R u1 Z176 1)⟩,⟨Z1108,(R (R Z5346 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1961,Z6226,Z1961,Z1961⟩,⟨(R u53 Z2821 53),(R Z7008 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4428 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5559 u109 109) u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u106 Z2167 106),Z6456,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7139 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z670 14),Z4682,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1487,(R Z5685 u109 109),Z1487,Z1487⟩,⟨(R u47 Z2412 47),(R Z6730 u64 64),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3427,(R Z7303 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,(R (R Z7473 u64 64) u80 80),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R (R Z5124 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1816,Z6034,Z1816,Z1816⟩,⟨(R u53 Z2724 53),(R Z6902 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z257,Z4080,Z7692,Z257⟩,⟨Z1127,(R Z5398 u112 112),Z1127,Z1127⟩,⟨Z1977,Z6276,Z1977,Z1977⟩,⟨(R Z2885 u64 64),(R Z7056 u74 74),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4450 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1309,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1309,Z1309⟩,⟨Z2217,Z6515,Z2217,Z2217⟩,⟨(R Z3205 u122 122),Z7178,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z716,Z4926,Z716,Z716⟩,⟨(R u14 Z1520 14),(R Z5731 u109 109),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u47 Z2461 47),(R Z6763 u64 64),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3501,Z7357,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3787,Z7510,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5228 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),Z6094,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),Z6923,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z316,(R (R Z4202 u32 32) u96 96),(R Z7753 u64 64),Z316⟩,⟨Z1161,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1161,Z1161⟩,⟨(R Z2027 u111 111),(R Z6326 u80 80),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2944 121),(R (R Z7076 u74 74) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z599,Z4502,Z599,Z599⟩,⟨Z1363,(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),Z1363,Z1363⟩,⟨(R u106 Z2272 106),(R Z6598 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z7201 u64 64) u80 80),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z4979 u32 32) u96 96),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨Z1570,(R Z5801 u112 112),Z1570,Z1570⟩,⟨Z2581,(R Z6784 u80 80),Z2581,Z2581⟩,⟨Z3566,(R Z7399 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3831,Z7584,(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R Z5261 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,(R Z6150 u74 74),Z1924,Z1924⟩,⟨(R u53 Z2763 53),(R (R Z6945 u64 64) u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4342 u91 91) u112 112),(R Z7802 u64 64),(R u4 Z345 4)⟩,⟨Z1185,(R (R Z5509 u32 32) u96 96),Z1185,Z1185⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6398 u64 64),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3052,(R Z7108 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u14 Z654 14),(R Z4626 u109 109),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5641 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2362,(R Z6669 u64 64),Z2362,Z2362⟩,⟨Z3372,Z7261,Z3372,Z3372⟩⟩,⟨⟨Z873,(R Z5008 u120 120),Z873,Z873⟩,⟨(R u1 Z1668 1),Z5854,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2649,Z6825,Z2649,Z2649⟩,⟨Z3596,(R Z7427 u80 80),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3692,(R Z7456 u80 80),(R u1 Z14 1)⟩,⟨Z935,Z5055,Z935,Z935⟩,⟨Z1787,Z5986,Z1787,Z1787⟩,⟨Z2684,Z6879,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z206 65),Z3880,(R Z7659 u64 64),(R u65 Z206 65)⟩,⟨Z1115,(R (R Z5350 u32 32) u96 96),Z1115,Z1115⟩,⟨Z1965,Z6238,Z1965,Z1965⟩,⟨(R u117 Z2845 117),(R Z7026 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R Z5583 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6474,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7146 u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u14 Z678 14),(R Z4693 u120 120),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1498,Z5693,Z1498,Z1498⟩,⟨(R u47 Z2416 47),(R Z6735 u74 74),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3469,Z7326,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R (R Z7478 u64 64) u80 80),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),(R Z5141 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),(R Z6044 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),Z6907,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4134,Z7699,(R Z275 u78 78)⟩,⟨Z1131,(R Z5404 u120 120),Z1131,Z1131⟩,⟨(R u47 Z1995 47),(R Z6290 u64 64),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2918 57),(R Z7061 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4457 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1315,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1315,Z1315⟩,⟨(R (R Z2236 u111 111) u123 123),Z6534,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3211,Z7186,Z3211,Z3211⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4939 u32 32) u96 96),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1544,(R Z5736 u112 112),Z1544,Z1544⟩,⟨Z2469,Z6769,Z2469,Z2469⟩,⟨Z3528,Z7366,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3797,Z7525,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1018,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1018,Z1018⟩,⟨(R u68 Z1862 68),(R Z6106 u74 74),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),(R Z6931 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z323,(R Z4226 u112 112),(R Z7762 u64 64),Z323⟩,⟨Z1167,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1167,Z1167⟩,⟨Z2032,(R Z6342 u80 80),Z2032,Z2032⟩,⟨(R u57 Z2950 57),(R (R (R Z7081 u64 64) u74 74) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z607 14),Z4529,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1398,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1398,Z1398⟩,⟨(R u106 Z2284 106),Z6614,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3325,Z7223,Z3325,Z3325⟩⟩,⟨⟨(R u14 Z771 14),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R Z1576 u32 32),(R (R Z5818 u109 109) u112 112),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2602,(R Z6788 u80 80),Z2602,Z2602⟩,⟨Z3575,(R Z7407 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3841,(R Z7596 u64 64),(R u68 Z164 68)⟩,⟨Z1077,(R (R Z5285 u109 109) u112 112),Z1077,Z1077⟩,⟨Z1939,(R (R Z6166 u64 64) u74 74),Z1939,Z1939⟩,⟨(R u117 Z2787 117),Z6967,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4369 u32 32) u96 96),Z7821,(R u4 Z352 4)⟩,⟨(R Z1203 u32 32),(R (R (R Z5514 u32 32) u96 96) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6410,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R Z3074 u64 64),(R (R Z7117 u64 64) u74 74),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4642 u109 109),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1470,(R (R Z5645 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u106 Z2391 106),(R Z6686 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3384,Z7279,Z3384,Z3384⟩⟩,⟨⟨Z887,Z5026,Z887,Z887⟩,⟨(R u65 Z1700 65),(R Z5859 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2663 u123 123),Z6835,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3633,(R Z7432 u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,(R Z7461 u80 80),(R u65 Z20 65)⟩,⟨Z942,(R (R Z5102 u32 32) u96 96),Z942,Z942⟩,⟨Z1796,Z6002,Z1796,Z1796⟩,⟨Z2707,(R Z6885 u74 74),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z213 65),Z3884,Z7673,(R u65 Z213 65)⟩,⟨Z1119,Z5357,Z1119,Z1119⟩,⟨Z1969,Z6256,Z1969,Z1969⟩,⟨(R Z2857 u120 120),(R (R Z7038 u74 74) u80 80),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z493,(R (R (R Z4441 u32 32) u96 96) u112 112),Z493,Z493⟩,⟨(R u121 Z1279 121),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2193,(R Z6492 u64 64),Z2193,Z2193⟩,⟨(R Z3180 u64 64),(R Z7161 u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z708,Z4702,Z708,Z708⟩,⟨(R u14 Z1506 14),Z5699,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u47 Z2420 47),(R Z6739 u74 74),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3488,Z7339,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3763,(R (R Z7485 u64 64) u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),Z5184,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1833 4),Z6058,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),Z6912,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z281,(R Z4162 u112 112),(R Z7722 u64 64),Z281⟩,⟨Z1137,(R Z5412 u120 120),Z1137,Z1137⟩,⟨Z2009,(R Z6302 u80 80),Z2009,Z2009⟩,⟨(R u57 Z2927 57),(R (R Z7067 u64 64) u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4462 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R (R Z5617 u32 32) u96 96) u109 109),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2242,Z6554,Z2242,Z2242⟩,⟨(R Z3259 u123 123),(R Z7191 u80 80),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u47 Z724 47),Z4951,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5790 u109 109),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6775,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3538,Z7384,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3806,(R Z7563 u64 64),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1874 53),(R Z6122 u74 74),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2755 53),(R Z6935 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z330,(R (R Z4264 u32 32) u96 96),Z7783,Z330⟩,⟨Z1176,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1176,Z1176⟩,⟨Z2042,Z6354,Z2042,Z2042⟩,⟨(R u57 Z3000 57),(R Z7091 u74 74),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z639,(R Z4596 u112 112),Z639,Z639⟩,⟨(R Z1419 u32 32),(R (R (R Z5633 u32 32) u96 96) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2320,Z6630,Z2320,Z2320⟩,⟨Z3339,Z7239,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4988 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1599,(R Z5827 u109 109),Z1599,Z1599⟩,⟨(R Z2610 u122 122),Z6794,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3583,(R Z7412 u80 80),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3860,Z7619,(R u68 Z168 68)⟩,⟨Z1093,(R Z5313 u91 91),Z1093,Z1093⟩,⟨Z1948,Z6186,Z1948,Z1948⟩,⟨(R u53 Z2807 53),Z6978,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4398,(R Z7836 u64 64),(R u68 Z367 68)⟩,⟨(R Z1208 u32 32),(R (R Z5518 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2100 57),Z6425,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3097,(R Z7124 u74 74),Z3097,Z3097⟩⟩,⟨⟨(R u14 Z662 14),(R Z4655 u112 112),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1474,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1474,Z1474⟩,⟨(R u47 Z2404 47),(R Z6700 u64 64),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3390,(R Z7295 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z895,(R (R Z5032 u109 109) u120 120),Z895,Z895⟩,⟨(R Z1734 u42 42),(R Z5865 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2668,Z6843,Z2668,Z2668⟩,⟨Z3642,(R Z7438 u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3732,(R Z7466 u80 80),(R u65 Z25 65)⟩,⟨(R Z967 u91 91),(R (R (R Z5119 u32 32) u96 96) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1808,Z6022,Z1808,Z1808⟩,⟨Z2716,(R Z6895 u74 74),Z2716,Z2716⟩⟩,⟨⟨Z225,Z3954,(R Z7681 u64 64),Z225⟩,⟨Z1123,(R Z5382 u109 109),Z1123,Z1123⟩,⟨Z1973,Z6269,Z1973,Z1973⟩,⟨(R Z2880 u64 64),(R Z7049 u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z526,(R (R Z4445 u32 32) u96 96),Z526,Z526⟩,⟨Z1299,(R (R Z5595 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2198,Z6506,Z2198,Z2198⟩,⟨Z3198,(R (R Z7169 u64 64) u74 74),Z3198,Z3198⟩⟩,⟨⟨(R u47 Z712 47),(R (R Z4908 u32 32) u96 96),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u14 Z1510 14),Z5724,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u47 Z2455 47),(R Z6746 u74 74),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3495,Z7349,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3780,Z7502,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5200 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),Z6078,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),(R Z6917 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z304,Z4178,Z7735,Z304⟩,⟨Z1155,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1155,Z1155⟩,⟨Z2022,(R Z6314 u80 80),Z2022,Z2022⟩,⟨(R u121 Z2940 121),(R (R Z7071 u74 74) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4467 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1346,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1346,Z1346⟩,⟨Z2267,Z6570,Z2267,Z2267⟩,⟨Z3291,(R Z7196 u80 80),Z3291,Z3291⟩⟩,⟨⟨Z745,(R Z4961 u91 91),Z745,Z745⟩,⟨Z1566,(R Z5796 u112 112),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6780 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3546,Z7393,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3827,Z7574,(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),Z5247,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1907 117),(R Z6138 u74 74),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),(R Z6940 u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4314 u91 91),(R Z7793 u64 64),(R u4 Z335 4)⟩,⟨Z1180,(R (R Z5492 u91 91) u112 112),Z1180,Z1180⟩,⟨Z2052,Z6370,Z2052,Z2052⟩,⟨(R u57 Z3010 57),(R Z7101 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4604,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5637 u32 32) u96 96) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u14 Z2352 14),(R Z6650 u64 64),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3353,Z7251,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z851 65),(R Z4995 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1603 u96 96),(R (R Z5839 u112 112) u120 120),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2634,Z6818,Z2634,Z2634⟩,⟨Z3591,(R (R Z7422 u64 64) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3868,Z7635,(R u68 Z172 68)⟩,⟨Z1103,(R (R Z5341 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1954,Z6206,Z1954,Z1954⟩,⟨(R u53 Z2817 53),Z6995,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4421 u32 32) u96 96),(R Z7845 u64 64),(R Z384 u80 80)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5525 u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u121 Z2123 121),Z6442,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3101 u122 122) u123 123),(R Z7131 u74 74),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨(R u14 Z666 14),Z4674,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1479,Z5657,Z1479,Z1479⟩,⟨(R u47 Z2408 47),(R Z6716 u80 80),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3420,(R Z7299 u80 80),Z3420,Z3420⟩⟩,⟨⟨Z903,(R (R Z5038 u112 112) u120 120),Z903,Z903⟩,⟨Z1744,Z5954,Z1744,Z1744⟩,⟨Z2672,Z6852,Z2672,Z2672⟩,⟨Z3651,(R (R Z7443 u64 64) u80 80),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33460 ok33460)
