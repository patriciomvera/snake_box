import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s30170 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506533) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 15033171996) (lf 7046766631) (lf 7046766631)) (node (lf 62127843434573) (lf 9372026955618059157562) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 7674485122781442850828) (lf 1957999) (lf 1957999))) (node (node (lf 1646737) (lf 131950321729564) (lf 1646737) (lf 1646737)) (node (lf 11216124826914795094032) (lf 13690830892) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804116066455) (lf 1080990361923141716) (lf 135804116066455) (lf 135804116066455)) (node (lf 1859763) (lf 9529966606) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 16912449541) (lf 1543675923) (lf 1543675923)) (node (lf 1548475) (lf 7896125293534955274286) (lf 1548475) (lf 1548475)) (node (lf 123710025212121) (lf 1022405085873045518) (lf 123710025212121) (lf 123710025212121)) (node (lf 1139548160517701820) (lf 87971265249306) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 33537319477269) (lf 136347495596039) (lf 33537319477269) (lf 33537319477269)) (node (lf 5973352521) (lf 123159664394326) (lf 5973352521) (lf 5973352521)) (node (lf 108807751488355205353373736) (lf 15235055652) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162419) (lf 118759067680816) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 1135019264605519900) (lf 15637881001) (lf 15637881001)) (node (lf 114912858316945) (lf 8855446073854818779212) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911055) (lf 6936696424625011425292) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 112159112134700) (lf 11476885643) (lf 11476885643)) (node (lf 12550824099) (lf 1080966172666970156) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769369) (lf 9150621006130030886998) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023543) (lf 82473304375316) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1080966172666970117) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 9371909855430677545006) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 1022425976996937748) (lf 1859683) (lf 1859683)) (node (lf 3195139) (lf 999895885037305888) (lf 3195139) (lf 3195139))) (node (node (lf 122056529363094) (lf 1135030260460388448) (lf 122056529363094) (lf 122056529363094)) (node (lf 647243) (lf 138553766936676) (lf 647243) (lf 647243)) (node (lf 9150666052579048063176) (lf 11811971120) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195205) (lf 8560172059089269456956) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (node (lf 33538393350157) (lf 136347495596060) (lf 33538393350157) (lf 33538393350157)) (node (lf 8855446076609772716176) (lf 9298122896727891165262) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057660081) (lf 122055186432012) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9961448974183116652550) (lf 95666437783598) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1098979476094877844) (lf 1135024762163740716) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 9150593986187843141784) (lf 9298240002412830916708) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 66527500640313) (lf 122055723302932) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972893719) (lf 1080976068271767557) (lf 5972893719) (lf 5972893719)) (node (lf 112713432342723) (lf 123157785346106) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074085041039229092) (lf 1044959918186889238) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260687) (lf 103365099356196) (lf 3260687) (lf 3260687))) (node (node (lf 1843361) (lf 1144040757645852677) (lf 1843361) (lf 1843361)) (node (lf 121510062301381) (lf 8412634134196832010298) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958125) (lf 1044959920737026108) (lf 1958125) (lf 1958125)) (node (lf 3260753) (lf 14496235582) (lf 3260753) (lf 3260753)))) (node (node (node (lf 204817) (lf 136348368306183) (lf 204817) (lf 204817)) (node (lf 131403519221927) (lf 1117019159478976540) (lf 131403519221927) (lf 131403519221927)) (node (lf 12618104419557713788950) (lf 9372081009808703979598) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 811059) (lf 6493974567954688507918) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 14362386518) (lf 5435957261) (lf 5435957261)) (node (lf 34638576050203) (lf 11677630510) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321431) (lf 1022401787203895308) (lf 15101321431) (lf 15101321431)) (node (lf 1121531562716496056) (lf 87970996813846) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14564139161) (lf 1144027564110495822) (lf 14564139161) (lf 14564139161)) (node (lf 127007486173379) (lf 117661569302606) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076843046387410583718) (lf 1022420480244023328) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522845) (lf 14765309990) (lf 3522845) (lf 3522845))) (node (node (lf 1368103) (lf 113254932512796) (lf 1368103) (lf 1368103)) (node (lf 12322920480632667160590) (lf 1080966172667183162) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194661) (lf 124809469624400) (lf 7584194661) (lf 7584194661)) (node (lf 3391835) (lf 127556637229126) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3457383) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 16643981340) (lf 3825606697) (lf 3825606697)) (node (lf 53331750412305) (lf 927853679062138956) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584210991) (lf 5903624713299868942348) (lf 7584210991) (lf 7584210991))) (node (node (lf 7379454317793767374980) (lf 138547525812252) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686383) (lf 15033172012) (lf 16174686383) (lf 16174686383)) (node (lf 9076770979996205891734) (lf 1117024657037197396) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389599349) (lf 990900779202691086) (lf 8389599349) (lf 8389599349))) (node (node (lf 3422740499) (lf 17046741118) (lf 3422740499) (lf 3422740499)) (node (lf 69823216705583) (lf 8486430111093989425198) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025179297) (lf 1022420479036063758) (lf 123710025179297) (lf 123710025179297)) (node (lf 210015244697710) (lf 990893083426488346) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10478020867438799962124) (lf 1008923970718318599) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14027399367) (lf 136353804124246) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803303) (lf 1022424878693253158) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277113) (lf 14899609648) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597579) (lf 3359091) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 1008919572671741980) (lf 3959808043) (lf 3959808043)) (node (lf 123709085556937) (lf 9372062994310682837068) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040714415) (lf 87970325725196) (lf 16040714415) (lf 16040714415))) (node (node (lf 42333143932939) (lf 125353251864620) (lf 42333143932939) (lf 42333143932939)) (node (lf 12685041813) (lf 113255335444524) (lf 12685041813) (lf 12685041813)) (node (lf 103972048137830297449857048) (lf 9372026971011221946454) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523800679) (lf 84672327663636) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981044251920580612) (lf 1144016568389681157) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14161584323) (lf 9371972905825460846638) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 124809469132820) (lf 1892579) (lf 1892579)) (node (lf 3383707) (lf 120957016981536) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 1080989263820882020) (lf 1318945) (lf 1318945)) (node (lf 13758980291) (lf 138553901154406) (lf 13758980291) (lf 13758980291)) (node (lf 9150666052579047833768) (lf 1022431476971077688) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162439) (lf 990910677894496316) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 90673421238057828838834188) (lf 1080981565829988380) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 712787) (lf 9371954909019137376334) (lf 712787) (lf 712787)) (node (lf 8892402629997261095088) (lf 114358605185036) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11745239183) (lf 1116988374160179246) (lf 11745239183) (lf 11745239183)) (node (lf 171527639466008) (lf 1144037459110920236) (lf 171527639466008) (lf 171527639466008)) (node (lf 23220273178) (lf 9372081021903331885156) (lf 23220273178) (lf 23220273178)) (node (lf 113643491687329514818043960) (lf 108861583835156) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3825475609) (lf 1135019264605519879) (lf 3825475609) (lf 3825475609)) (node (lf 8412634141899923931268) (lf 136351925076026) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 1022420479841370138) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277077) (lf 127554355527716) (lf 3277077) (lf 3277077))) (node (node (lf 2617548835) (lf 1135039055815114759) (lf 2617548835) (lf 2617548835)) (node (lf 121509793800333) (lf 9371864826031473524794) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941675) (lf 16846127166) (lf 1941675) (lf 1941675)) (node (lf 3424597) (lf 999907982081310788) (lf 3424597) (lf 3424597)))) (node (node (node (lf 598057) (lf 1089564) (lf 598057) (lf 598057)) (node (lf 792729753094504590) (lf 1135039055815114780) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 119311441748119) (lf 1117010363385823316) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056437) (lf 90169483231246) (lf 2056437) (lf 2056437))) (node (node (lf 9731956877) (lf 15301640197) (lf 9731956877) (lf 9731956877)) (node (lf 11584825526706189451290) (lf 131953073193006) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 140202699579599) (lf 1022418279878557708) (lf 140202699579599) (lf 140202699579599)) (node (lf 2056379) (lf 990893083158052886) (lf 2056379) (lf 2056379))) (node (node (lf 3959644171) (lf 123154228576340) (lf 3959644171) (lf 3959644171)) (node (lf 8486430125394151096454) (lf 131955220676686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 124809335013408) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277089) (lf 999902483180912688) (lf 3277089) (lf 3277089))) (node (node (lf 10847144907794660253702) (lf 136347495268380) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 122609573945487) (lf 8412679170193105797178) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389501029) (lf 124809469689944) (lf 8389501029) (lf 8389501029)) (node (lf 3539291) (lf 14899871824) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548899) (lf 3359083) (lf 548899) (lf 548899)) (node (lf 11879653543) (lf 102260219002908) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192777) (lf 1080976068271833164) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735119) (lf 81373255860236) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812062219) (lf 139647037456412) (lf 1812062219) (lf 1812062219)) (node (lf 1080961229026295952) (lf 16643981356) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53332287348821) (lf 1144050653250650196) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566549) (lf 999917874062229518) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013707411) (lf 927843786880041018) (lf 12013707411) (lf 12013707411)) (node (lf 12685025441) (lf 9371873826633658515502) (lf 12685025441) (lf 12685025441)) (node (lf 123709890896033) (lf 124809334865934) (lf 123709890896033) (lf 123709890896033)) (node (lf 1720444884563640382) (lf 103364428267546) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805764239) (lf 1035945571099918422) (lf 10805764239) (lf 10805764239)) (node (lf 14564270277) (lf 126458870415456) (lf 14564270277) (lf 14564270277)) (node (lf 136904835915945) (lf 1044959919260631078) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440955) (lf 12348538936) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 1117005965339246620) (lf 11745452171) (lf 11745452171)) (node (lf 132505178579089) (lf 1080977167783460942) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129722499121) (lf 999895883695128588) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 81000833945388945089052676) (lf 138547525812268) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16443220153) (lf 117653516222508) (lf 16443220153) (lf 16443220153)) (node (lf 136903762043081) (lf 8855473106447699329120) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130791) (lf 87970862596116) (lf 16712130791) (lf 16712130791))) (node (node (lf 1252047977019793414) (lf 927853682350473292) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1613893) (lf 9298239972726016966702) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1022405086409916438) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260681) (lf 114359947362336) (lf 3260681) (lf 3260681))) (node (node (lf 1297089471455658008) (lf 1117018060839911524) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1679437) (lf 139654083887216) (lf 1679437) (lf 1679437)) (node (lf 893003) (lf 124809469427768) (lf 893003) (lf 893003)) (node (lf 3375437) (lf 14765490236) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 34637904994343) (lf 1135030259721961500) (lf 34637904994343) (lf 34637904994343)) (node (lf 48933972254741) (lf 8855473096552094679118) (lf 48933972254741) (lf 48933972254741)) (node (lf 974965) (lf 14899314700) (lf 974965) (lf 974965))) (node (node (lf 7600842263877932630150) (lf 12483354682) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515689) (lf 1144040757645852716) (lf 1515689) (lf 1515689)) (node (lf 138553499295948) (lf 9372063008604333998182) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905641238745) (lf 118757188632596) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805780631) (lf 963883579015348302) (lf 10805780631) (lf 10805780631)) (node (lf 1630279) (lf 13690896460) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 124809334964250) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211543) (lf 101166210285606) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 1144046255204073479) (lf 12013838499) (lf 12013838499)) (node (lf 8707800064226900869260) (lf 8412643141396086767674) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958059) (lf 1022431477910601798) (lf 1958059) (lf 1958059)) (node (lf 3408215) (lf 14765555780) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1384583) (lf 112159246352412) (lf 1384583) (lf 1384583)) (node (lf 1071953480082833550) (lf 1144052852273938460) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 119311441649815) (lf 1080987063388209236) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056439) (lf 7674638246268285353998) (lf 2056439) (lf 2056439))) (node (node (lf 10805715085) (lf 15436128358) (lf 10805715085) (lf 10805715085)) (node (lf 1126003273486385306) (lf 7527109347266800336942) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1144037465621446862) (lf 1022435872064864268) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 208915598835772) (lf 10066837526) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 102264984453258) (lf 125353251864660) (lf 102264984453258) (lf 102264984453258)) (node (lf 1646665) (lf 14362001492) (lf 1646665) (lf 1646665)) (node (lf 62129454243881) (lf 1022408385884373028) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260711) (lf 11811668016) (lf 3260711) (lf 3260711))) (node (node (lf 8486285992611741450374) (lf 1008901980485435420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125297862) (lf 9371909862027747311674) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389500973) (lf 1859804) (lf 8389500973) (lf 8389500973)) (node (lf 3440993) (lf 14899937368) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3539307) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 1144016568389681180) (lf 12416524453) (lf 12416524453)) (node (lf 101553901350691461298454544) (lf 8486466156383682871372) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114734831) (lf 6936669403027247153164) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624254603) (lf 1089580) (lf 13624254603) (lf 13624254603)) (node (lf 1378133375235407890) (lf 927843783054671916) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 66526963769429) (lf 9371954913417183887446) (lf 66526963769429) (lf 66526963769429)) (node (lf 2040053) (lf 127552879132686) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 1026922976333217797) (lf 14161207443) (lf 14161207443)) (node (lf 12617973920) (lf 1144009971320127534) (lf 12617973920) (lf 12617973920)) (node (lf 1013431976714764448) (lf 1022401787740766228) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 140204511772894) (lf 122060555894810) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 14966546575) (lf 1117010363385823239) (lf 14966546575) (lf 14966546575)) (node (lf 15638143177) (lf 139653010145376) (lf 15638143177) (lf 15638143177)) (node (lf 136904835899593) (lf 124809335144496) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162431) (lf 14765457464) (lf 3162431) (lf 3162431)))) (node (node (node (lf 565253) (lf 3449251) (lf 565253) (lf 565253)) (node (lf 26941055131661) (lf 123151745450012) (lf 26941055131661) (lf 26941055131661)) (node (lf 8265082710607389065360) (lf 8412679181188222074958) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 111225344864161882050265136) (lf 101164465455116) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 918813498284261508) (lf 837765192095219717) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12684927125) (lf 139646433132588) (lf 12684927125) (lf 12684927125)) (node (lf 1117015867454570696) (lf 9372081019704308629600) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16577781975) (lf 101165002326036) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 963882479369502796) (lf 1253401) (lf 1253401)) (node (lf 55531042086981) (lf 112162668904506) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 1022435872735952918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244301) (lf 990888686051000356) (lf 3244301) (lf 3244301))) (node (node (lf 1319065) (lf 1144039658738401380) (lf 1319065) (lf 1319065)) (node (lf 12249124496039062568972) (lf 7600977394952135344186) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811083) (lf 1022425979681292348) (lf 811083) (lf 811083)) (node (lf 3408207) (lf 120959567183934) (lf 3408207) (lf 3408207)))) (node (node (node (lf 335879) (lf 3506559) (lf 335879) (lf 335879)) (node (lf 34637770711055) (lf 1117018059967332380) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308436063486509076) (lf 9298239990318203011150) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974947) (lf 7305586271203111387150) (lf 974947) (lf 974947))) (node (node (lf 3288473615) (lf 13825515598) (lf 3288473615) (lf 3288473615)) (node (lf 16711622809) (lf 1144052852273938476) (lf 16711622809) (lf 16711622809)) (node (lf 16913244364) (lf 9372081032898448162936) (lf 16913244364) (lf 16913244364)) (node (lf 1121531563521933528) (lf 990876590483390486) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12416393365) (lf 1117005965339246599) (lf 12416393365) (lf 12416393365)) (node (lf 98531217821732469624815622) (lf 136353133035596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805189808295) (lf 1022407286104293408) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326231) (lf 8560172046994641551398) (lf 3326231) (lf 3326231))) (node (node (lf 10773096719422698307588) (lf 1144050653854679160) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1695823) (lf 9371873833230728282170) (lf 1695823) (lf 1695823)) (node (lf 2056363) (lf 15235334214) (lf 2056363) (lf 2056363)) (node (lf 3211609) (lf 999917877820325958) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1384581) (lf 117656804573212) (lf 1384581) (lf 1384581)) (node (lf 62125695688749) (lf 1080959575597105196) (lf 62125695688749) (lf 62125695688749)) (node (lf 118211661586583) (lf 1035953265466703956) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056419) (lf 101164599672846) (lf 2056419) (lf 2056419))) (node (node (lf 14027071633) (lf 16107044871) (lf 14027071633) (lf 14027071633)) (node (lf 33539064438813) (lf 8855274920576303972398) (lf 33539064438813) (lf 33539064438813)) (node (lf 193520556769312) (lf 1044959917515800588) (lf 193520556769312) (lf 193520556769312)) (node (lf 139104127525053) (lf 14765178902) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15944730714125) (lf 131950321729620) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047028807) (lf 16107044948) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738601) (lf 1022424878559035428) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506477) (lf 107763951239216) (lf 3506477) (lf 3506477))) (node (node (lf 1384489) (lf 13690830876) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125265038) (lf 9371954898024021098554) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177933) (lf 2056414) (lf 16175177933) (lf 16175177933)) (node (lf 3375461) (lf 15571075176) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 90119) (lf 3359079) (lf 90119) (lf 90119)) (node (lf 3288670245) (lf 15301640220) (lf 3288670245) (lf 3288670245)) (node (lf 53331750412361) (lf 9298276008120105762874) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211047) (lf 990869992742436876) (lf 7584211047) (lf 7584211047))) (node (node (lf 1384601) (lf 136348368306204) (lf 1384601) (lf 1384601)) (node (lf 11879702697) (lf 13825065004) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061571270) (lf 1117019159478976596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1728691) (lf 999906878945787918) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 16912523388) (lf 1812111379) (lf 1812111379)) (node (lf 16980091067) (lf 9371864819434403758126) (lf 16980091067) (lf 16980091067)) (node (lf 123710025212113) (lf 1022407284896333838) (lf 123710025212113) (lf 123710025212113)) (node (lf 9335178535360133824700) (lf 990883187821690906) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537319477261) (lf 138546787287047) (lf 33537319477261) (lf 33537319477261)) (node (lf 7047094345) (lf 125358687682646) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404901) (lf 1022413883576811558) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178809) (lf 122060556075056) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 1144026463994478620) (lf 1400875) (lf 1400875)) (node (lf 123709085573321) (lf 9150611993433217990732) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911023) (lf 7674566187574735667212) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 117656670355500) (lf 13624369291) (lf 13624369291)) (node (lf 12550824083) (lf 1116994970222805036) (lf 12550824083) (lf 12550824083)) (node (lf 103971162662587912732344344) (lf 9298194958719975735382) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523817079) (lf 5903651739295679725588) (lf 8523817079) (lf 8523817079))) (node (node (lf 46731190542357) (lf 1080966174210916410) (lf 46731190542357) (lf 46731190542357)) (node (lf 4765294659) (lf 8855446057362144362542) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 1022431474555158548) (lf 827491) (lf 827491)) (node (lf 3260675) (lf 96767761055776) (lf 3260675) (lf 3260675))) (node (node (lf 122056529363086) (lf 1035953267547095140) (lf 122056529363086) (lf 122056529363086)) (node (lf 614467) (lf 139653278580836) (lf 614467) (lf 614467)) (node (lf 9150666052579048063144) (lf 15235153968) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227973) (lf 107764756545596) (lf 3227973) (lf 3227973)))) (node (node (node (lf 122887) (lf 3391869) (lf 122887) (lf 122887)) (node (lf 33538124849165) (lf 138546787287068) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 9371909873022863589454) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 9395748876) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9961593089371192508422) (lf 1035923580867362862) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1098981675118133396) (lf 1144031961552699436) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1117015867454455960) (lf 9372026978707803340900) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 13872496543863466164312) (lf 990899680093700116) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214797333) (lf 1080976069681348684) (lf 2214797333) (lf 2214797333)) (node (lf 125907840311491) (lf 125356808634426) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003056068993060733092) (lf 15234940950) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326223) (lf 120957285416996) (lf 3326223) (lf 3326223))) (node (node (lf 15100813465) (lf 1144040757645852679) (lf 15100813465) (lf 15100813465)) (node (lf 114912724033677) (lf 8855355991966666555450) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941731) (lf 15235252284) (lf 1941731) (lf 1941731)) (node (lf 3293521) (lf 127558113624126) (lf 3293521) (lf 3293521)))) (node (node (node (lf 335889) (lf 95666437472284) (lf 335889) (lf 335889)) (node (lf 131403519221903) (lf 1135033558256893980) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511405016791359471638) (lf 1008923970718318676) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 679987) (lf 7674566188674247294990) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 14362402902) (lf 3288604689) (lf 3288604689)) (node (lf 32439015923739) (lf 117659421818926) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202833862863) (lf 1022405085738827788) (lf 140202833862863) (lf 140202833862863)) (node (lf 1121530463204868280) (lf 7305658333195195957270) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1269787) (lf 117653516222469) (lf 1269787) (lf 1269787)) (node (lf 127008023044291) (lf 123159127523406) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 1022425977802244128) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178785) (lf 14899527718) (lf 3178785) (lf 3178785))) (node (node (lf 56628003282983) (lf 5637505052) (lf 56628003282983) (lf 56628003282983)) (node (lf 122609573945543) (lf 1116994970223018042) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389533805) (lf 1044959922079203408) (lf 8389533805) (lf 8389533805)) (node (lf 3440987) (lf 999917878491414608) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286731) (lf 3228009) (lf 286731) (lf 286731)) (node (lf 7046832169) (lf 16912449564) (lf 7046832169) (lf 7046832169)) (node (lf 62127843434513) (lf 7896134317226884448332) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735143) (lf 6936642381429482881036) (lf 8523735143) (lf 8523735143))) (node (node (lf 1006739467) (lf 139646432673797) (lf 1006739467) (lf 1006739467)) (node (lf 132503030849681) (lf 15301640236) (lf 132503030849681) (lf 132503030849681)) (node (lf 9076798002144061472918) (lf 1135039055815114836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131109) (lf 108861181181966) (lf 8121131109) (lf 8121131109))) (node (node (lf 3422773267) (lf 17046683655) (lf 3422773267) (lf 3422773267)) (node (lf 174826577149998) (lf 8855364992568851546158) (lf 174826577149998) (lf 174826577149998)) (node (lf 123710025113761) (lf 1022425976594284558) (lf 123710025113761) (lf 123710025113761)) (node (lf 1720444884563640382) (lf 101165404979226) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805797015) (lf 1008923973335646294) (lf 10805797015) (lf 10805797015)) (node (lf 14564270279) (lf 138552827412566) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404873) (lf 1022425978204897318) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309881) (lf 127555160834096) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 3959775243) (lf 1026933971449659420) (lf 3959775243) (lf 3959775243)) (node (lf 132505178579145) (lf 9372081008709192351820) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 7231862344203410636812) (lf 1974385) (lf 1974385))) (node (node (lf 24740957921293) (lf 131950455947308) (lf 24740957921293) (lf 24740957921293)) (node (lf 12013838485) (lf 963883575726948396) (lf 12013838485) (lf 12013838485)) (node (lf 123709622509769) (lf 9372062999808240975958) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800663) (lf 6789122476433113088020) (lf 8523800663) (lf 8523800663))) (node (node (lf 83572884127876) (lf 1144016568860000314) (lf 83572884127876) (lf 83572884127876)) (node (lf 13624729795) (lf 8855473078959908634670) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 1044959918052671508) (lf 1859779) (lf 1859779)) (node (lf 3178761) (lf 122056528609312) (lf 3178761) (lf 3178761))) (node (node (lf 53328528777233) (lf 1080989262411497479) (lf 53328528777233) (lf 53328528777233)) (node (lf 13758980235) (lf 139653412798566) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052578913616040) (lf 1022435875017654328) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260743) (lf 118759872987196) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1171591) (lf 3506557) (lf 1171591) (lf 1171591)) (node (lf 1433647) (lf 1117010363385823260) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 8486529207877977800782) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919390896) (lf 118756651761676) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 13892722831) (lf 1144009971790233646) (lf 13892722831) (lf 13892722831)) (node (lf 1405189058262794264) (lf 1080989262411497516) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 190221015138330) (lf 9298240003512342544486) (lf 190221015138330) (lf 190221015138330)) (node (lf 13872496542763149099064) (lf 990906277163565076) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 5972959257) (lf 1144026464464650316) (lf 5972959257) (lf 5972959257)) (node (lf 1026930679425286276) (lf 138550948364346) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798918) (lf 1022425977399590938) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293461) (lf 990888686185218086) (lf 3293461) (lf 3293461))) (node (node (lf 3422855203) (lf 1135039056553410672) (lf 3422855203) (lf 3422855203)) (node (lf 130306960629901) (lf 927843783457488954) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958115) (lf 1859646) (lf 1958115) (lf 1958115)) (node (lf 3473749) (lf 990906280384790596) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79791760605869320014184452) (lf 1105948) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1071953480082866342) (lf 1144046255204073500) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 122610110881991) (lf 1135024762163740756) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007267) (lf 990883187016384526) (lf 2007267) (lf 2007267))) (node (node (lf 10805715087) (lf 15301910628) (lf 10805715087) (lf 10805715087)) (node (lf 11584834533905444192282) (lf 136351119769646) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14967038159) (lf 1022420478901846028) (lf 14967038159) (lf 14967038159)) (node (lf 2072701) (lf 990895282181341206) (lf 2072701) (lf 2072701))) (node (node (lf 10404224881745549475850) (lf 123151745449991) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8486466154191170060422) (lf 136353267253326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498665) (lf 124809469231136) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195173) (lf 8560136023695180660784) (lf 3195173) (lf 3195173))) (node (node (lf 127005338443943) (lf 139646432804892) (lf 127005338443943) (lf 127005338443943)) (node (lf 122609439695047) (lf 8855401027962940342330) (lf 122609439695047) (lf 122609439695047)) (node (lf 7315693645) (lf 1044959922616074328) (lf 7315693645) (lf 7315693645)) (node (lf 3318163) (lf 127557308317776) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 1008908577555300380) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192721) (lf 1117004865827668044) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523735087) (lf 990874390789013516) (lf 8523735087) (lf 8523735087))) (node (node (lf 9597722763) (lf 95666437472300) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 16912449580) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 8486511197877514797142) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852564565) (lf 118756785979406) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161191059) (lf 102263641767994) (lf 14161191059) (lf 14161191059)) (node (lf 12416589985) (lf 963865983540953134) (lf 12416589985) (lf 12416589985)) (node (lf 123709622460577) (lf 1044959917650018318) (lf 123709622460577) (lf 123709622460577)) (node (lf 140204310388959) (lf 120956614328346) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966595735) (lf 1080981567239487574) (lf 14966595735) (lf 14966595735)) (node (lf 15638012101) (lf 131956428636256) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803301) (lf 15235072038) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473723) (lf 990906279579484216) (lf 3473723) (lf 3473723)))) (node (node (node (lf 106501) (lf 3375481) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 1135020364117164060) (lf 12550758563) (lf 12550758563)) (node (lf 132506252353737) (lf 1117005965339295822) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129454063665) (lf 8560081960708442816524) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000834017446539126980612) (lf 139646903238700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416491669) (lf 123151745450028) (lf 12416491669) (lf 12416491669)) (node (lf 136903762043033) (lf 9298240000213807661152) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130775) (lf 8560081965106489327636) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429659287) (lf 927853682484691020) (lf 14429659287) (lf 14429659287)) (node (lf 55531042021443) (lf 9372026949020989390894) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280644) (lf 1022418280549646358) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293449) (lf 122060555943968) (lf 3293449) (lf 3293449))) (node (node (lf 1297089471455658000) (lf 1117018059967332359) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 44535388872717) (lf 138555109113976) (lf 44535388872717) (lf 44535388872717)) (node (lf 892971) (lf 1044959920468590648) (lf 892971) (lf 892971)) (node (lf 3440973) (lf 14899707964) (lf 3440973) (lf 3440973)))) (node (node (node (lf 57349) (lf 3408255) (lf 57349) (lf 57349)) (node (lf 26941189316623) (lf 1144037459110920220) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308436063486623812) (lf 9150621001731984375886) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958563) (lf 990873291411587086) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 13691297868) (lf 1187857) (lf 1187857)) (node (lf 1515673) (lf 1144046255204073516) (lf 1515673) (lf 1515673)) (node (lf 15034196172) (lf 9372081023002843512934) (lf 15034196172) (lf 15034196172)) (node (lf 136905641238713) (lf 122060555845652) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416393367) (lf 1080977169192976462) (lf 12416393367) (lf 12416393367)) (node (lf 56630687948871) (lf 117661435084876) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288167) (lf 124809469181978) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227927) (lf 103365233573926) (lf 3227927) (lf 3227927))) (node (node (lf 11476983971) (lf 1144046255808168048) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132620) (lf 8855364999165921312826) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859787) (lf 1022435875957178438) (lf 1859787) (lf 1859787)) (node (lf 3424599) (lf 8560226107782356140102) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646727) (lf 113258757996572) (lf 1646727) (lf 1646727)) (node (lf 1071952929991475342) (lf 11677319212) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804250415255) (lf 1117015860944044116) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023651) (lf 990888684574605326) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 15436144742) (lf 11879456909) (lf 11879456909)) (node (lf 9224218816401005428890) (lf 7600896323561772761134) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 124809334849548) (lf 1843297) (lf 1843297)) (node (lf 208915598770236) (lf 990900779739562006) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 18143888236565) (lf 125351037140999) (lf 18143888236565) (lf 18143888236565)) (node (lf 4899528773) (lf 15033172052) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642341) (lf 1022413883442593828) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309863) (lf 7969876242132420296752) (lf 3309863) (lf 3309863))) (node (node (lf 1035920284480454790) (lf 1116988373152940060) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8191291231262545068174) (lf 8412724206189379584058) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315497005) (lf 2056412) (lf 7315497005) (lf 7315497005)) (node (lf 3473761) (lf 127558248792168) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 927853678659469340) (lf 15637749925) (lf 15637749925)) (node (lf 101553901350691461164236816) (lf 8855401037858544992332) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194319) (lf 990876589812301836) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403045515) (lf 1105964) (lf 10403045515) (lf 10403045515)) (node (lf 1532083) (lf 102260219002924) (lf 1532083) (lf 1532083)) (node (lf 66526426865737) (lf 8486529212276024311894) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980549861) (lf 5903633724897170210836) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 1026922976333217799) (lf 12013756563) (lf 12013756563)) (node (lf 12617908384) (lf 8265105211006091182126) (lf 12617908384) (lf 12617908384)) (node (lf 1013431976714698912) (lf 1022405086275698708) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 140204511707358) (lf 14765211674) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 14966513807) (lf 1117010364392734806) (lf 14966513807) (lf 14966513807)) (node (lf 1663051) (lf 126459138850916) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 138003474677808) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309887) (lf 14899675192) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1155205) (lf 3473785) (lf 1155205) (lf 1155205)) (node (lf 24741897609229) (lf 125351037141020) (lf 24741897609229) (lf 24741897609229)) (node (lf 8855378520966094717072) (lf 8486466157483194499150) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488510795824) (lf 990895281510252556) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112159649513604) (lf 837765197262700590) (lf 112159649513604) (lf 112159649513604)) (node (lf 846777896962130068) (lf 1008923970718318636) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1008925627905540248) (lf 9150621013826612281444) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1144050661371723990) (lf 990895282047123476) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1677910037) (lf 1026932871938015237) (lf 1677910037) (lf 1677910037)) (node (lf 97926090784102505085681668) (lf 113262180548666) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132901) (lf 124809334931478) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162383) (lf 96768029491236) (lf 3162383) (lf 3162383))) (node (node (lf 15100813465) (lf 1080990363332509798) (lf 15100813465) (lf 15100813465)) (node (lf 12249124497688531337228) (lf 918836584202731578) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 811051) (lf 1022431477239513148) (lf 811051) (lf 811051)) (node (lf 3440975) (lf 13288128574) (lf 3440975) (lf 3440975)))) (node (node (node (lf 598023) (lf 3539327) (lf 598023) (lf 598023)) (node (lf 97318524510375) (lf 1135032458745249820) (lf 97318524510375) (lf 97318524510375)) (node (lf 1761367) (lf 9372026966613175435342) (lf 1761367) (lf 1761367)) (node (lf 974931) (lf 82472901722126) (lf 974931) (lf 974931))) (node (node (lf 5435957263) (lf 13825531982) (lf 5435957263) (lf 5435957263)) (node (lf 34638710399003) (lf 102266258800686) (lf 34638710399003) (lf 34638710399003)) (node (lf 138553499295948) (lf 1022395190134030348) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531563521933496) (lf 84672461881366) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14563877013) (lf 1117005966346223694) (lf 14563877013) (lf 14563877013)) (node (lf 118210990497987) (lf 138552156323916) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870068535266394310) (lf 1022408385615937568) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162395) (lf 108862791794726) (lf 3162395) (lf 3162395))) (node (node (lf 15369281699) (lf 1144052852273938437) (lf 15369281699) (lf 15369281699)) (node (lf 44535523106831) (lf 963872580610719802) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 1022435876628267088) (lf 1663147) (lf 1663147)) (node (lf 3227993) (lf 118760544075846) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1646725) (lf 125351036682245) (lf 1646725) (lf 1646725)) (node (lf 62125695688745) (lf 1116988373152940076) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804653068487) (lf 1080989262411497556) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056403) (lf 990895281644470286) (lf 2056403) (lf 2056403))) (node (node (lf 14027202705) (lf 16107233392) (lf 14027202705) (lf 14027202705)) (node (lf 68723570860077) (lf 9150422825756193669166) (lf 68723570860077) (lf 68723570860077)) (node (lf 193520556703776) (lf 9396051980) (lf 193520556703776) (lf 193520556703776)) (node (lf 1139548161054703836) (lf 14899396630) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 33537051025429) (lf 131950455947348) (lf 33537051025429) (lf 33537051025429)) (node (lf 5436416069) (lf 16643981396) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642313) (lf 1022425978070679588) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522861) (lf 108863462883376) (lf 3522861) (lf 3522861))) (node (node (lf 2751782949) (lf 13825064988) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092016033906830) (lf 9150611983537613340730) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484325) (lf 15571116136) (lf 16980484325) (lf 16980484325)) (lf 3391845))))) (node (node (node (node (node (lf 155655) (lf 3408231) (lf 155655) (lf 155655)) (node (lf 3825541157) (lf 15435874332) (lf 3825541157) (lf 3825541157)) (node (lf 62127843434569) (lf 9372062984415078187066) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523751535) (lf 78074720927756) (lf 8523751535) (lf 8523751535))) (node (node (lf 1646745) (lf 136347495137287) (lf 1646745) (lf 1646745)) (node (lf 132503030849705) (lf 688172) (lf 132503030849705) (lf 132503030849705)) (node (lf 8191327264458147414166) (lf 1135033558256894036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056518695862450) (lf 8560172033800502018062) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3422724115) (lf 16912539772) (lf 3422724115) (lf 3422724115)) (node (lf 16980091067) (lf 927837186387722286) (lf 16980091067) (lf 16980091067)) (node (lf 123710025212065) (lf 1022408384407977998) (lf 123710025212065) (lf 123710025212065)) (node (lf 2089087) (lf 990888685379911706) (lf 2089087) (lf 2089087))) (node (node (lf 33537050976269) (lf 138547525812308) (lf 33537050976269) (lf 33537050976269)) (node (lf 7047159881) (lf 126458199326806) (lf 7047159881) (lf 7047159881)) (node (lf 136904835916005) (lf 1022418281623388198) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211577) (lf 1044956071641022512) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 113255335444508) (lf 3154485291) (lf 3154485291)) (node (lf 132506252353743) (lf 9371981929517390020684) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718415) (lf 990879888347234316) (lf 17114718415) (lf 17114718415))) (node (node (lf 7453250302387237781643) (lf 123154362794028) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685090995) (lf 1144016568389681196) (lf 12685090995) (lf 12685090995)) (node (lf 103972048106303450790821912) (lf 9371981935014948159574) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121147495) (lf 6936669407425293664276) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182728842672787832836) (lf 1116994971229945914) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 13356277955) (lf 8855464071760653877294) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 1022435872601735188) (lf 843875) (lf 843875)) (node (lf 3416479) (lf 990895282852429856) (lf 3416479) (lf 3416479))) (node (node (lf 122056529330318) (lf 1035953267681312868) (lf 122056529330318) (lf 122056529330318)) (node (lf 614411) (lf 131956831289446) (lf 614411) (lf 614411)) (node (lf 8855486620552901755048) (lf 16845766704) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260741) (lf 108864268189756) (lf 3260741) (lf 3260741)))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651620) (lf 139646433132572) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839167571) (lf 8855446074954330406990) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587536) (lf 8560172032700990390284) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9961593105863934074886) (lf 1080959577006932014) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1098981675520786580) (lf 1080987063388209196) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 23220338762) (lf 9298276031209849946212) (lf 23220338762) (lf 23220338762)) (node (lf 13872496543863466164280) (lf 8560172037099036901396) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825410069) (lf 1117004865827602437) (lf 3825410069) (lf 3825410069)) (node (lf 125907840344261) (lf 126456320278586) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 1022405086678351898) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178773) (lf 14765293604) (lf 3178773) (lf 3178773))) (node (node (lf 15100813457) (lf 1144040758250029158) (lf 15100813457) (lf 15100813457)) (node (lf 121510062301325) (lf 9150503897146556252218) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056429) (lf 16845865020) (lf 2056429) (lf 2056429)) (node (lf 3342673) (lf 1802302) (lf 3342673) (lf 3342673)))) (node (node (node (lf 598033) (lf 95666571690012) (lf 598033) (lf 598033)) (node (lf 96218744414351) (lf 1144040757645852700) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104419007622332438) (lf 1026938369496236116) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13651122103079349665842) (lf 990879888481452046) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5436088337) (lf 15033475168) (lf 5436088337) (lf 5436088337)) (node (lf 11584834534455804051498) (lf 123156980039726) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101321423) (lf 1022407284762116108) (lf 15101321423) (lf 15101321423)) (node (lf 2072827) (lf 91269531746326) (lf 2072827) (lf 2072827))) (node (node (lf 1946378259) (lf 117656670355540) (lf 1946378259) (lf 1946378259)) (node (lf 127008023109831) (lf 125358150811726) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 1022431475360464928) (lf 1908841) (lf 1908841)) (node (lf 3211553) (lf 990893084902883376) (lf 3211553) (lf 3211553))) (node (node (lf 10846892702916925472774) (lf 123151745122332) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912858267791) (lf 1144016568389894202) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194637) (lf 15235416144) (lf 7584194637) (lf 7584194637)) (node (lf 3473755) (lf 122060556337232) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548875) (lf 3309929) (lf 548875) (lf 548875)) (node (lf 7046897705) (lf 17046683676) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192781) (lf 9150512914241415659596) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927759) (lf 7231790286609372577804) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812045835) (lf 139646903238684) (lf 1812045835) (lf 1812045835)) (node (lf 16174686377) (lf 15435874348) (lf 16174686377) (lf 16174686377)) (node (lf 9076798001593970114710) (lf 1144046255204073556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131093) (lf 990906276760911886) (lf 8121131093) (lf 8121131093))) (node (node (lf 10134659219) (lf 17046757502) (lf 10134659219) (lf 10134659219)) (node (lf 12685090993) (lf 9150512897748741242926) (lf 12685090993) (lf 12685090993)) (node (lf 123709890961617) (lf 1022431474152505358) (lf 123709890961617) (lf 123709890961617)) (node (lf 210015244697662) (lf 990895282449776666) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 10805797007) (lf 1026938369496236039) (lf 10805797007) (lf 10805797007)) (node (lf 15638012103) (lf 139652339056726) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404841) (lf 1022431475763118118) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359035) (lf 990895284463042616) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 1035941170838618140) (lf 11745452195) (lf 11745452195)) (node (lf 132506252353741) (lf 963883575726997582) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856716849) (lf 90169349013516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 42334217805837) (lf 136347495268357) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685090981) (lf 1135020364117164076) (lf 12685090981) (lf 12685090981)) (node (lf 136904298930391) (lf 9372081014206750490710) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986798679) (lf 6936696429023057936404) (lf 7986798679) (lf 7986798679))) (node (node (lf 1252013892092182534) (lf 1144016568389681159) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 14161600707) (lf 9150620984139798331438) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 15234924564) (lf 1859747) (lf 1859747)) (node (lf 3211529) (lf 7674737335355692335136) (lf 3211529) (lf 3211529))) (node (node (lf 1297054836503805968) (lf 1080989263955099748) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13893198019) (lf 136355548954736) (lf 13893198019) (lf 13893198019)) (node (lf 909421) (lf 124809335210040) (lf 909421) (lf 909421)) (node (lf 3293511) (lf 122060556173372) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 26941189349415) (lf 1135024762163740700) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430134419) (lf 9150611994532729618510) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367650955440) (lf 122060555780108) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 13892706443) (lf 1144009971924451374) (lf 13892706443) (lf 13892706443)) (node (lf 1405189058262794264) (lf 1144039658134208556) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 190221015138330) (lf 9372026979807314968678) (lf 190221015138330) (lf 190221015138330)) (node (lf 136905775456473) (lf 999913476418306068) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5973155865) (lf 1144026464598868044) (lf 5973155865) (lf 5973155865)) (node (lf 1026932878448541828) (lf 139650460008506) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798886) (lf 1022431474957811738) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326229) (lf 999895885439959078) (lf 3326229) (lf 3326229))) (node (node (lf 11208532131) (lf 1144046255204073477) (lf 11208532131) (lf 11208532131)) (node (lf 8707854109071898132676) (lf 7896134307331279798330) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056431) (lf 1022425980218163268) (lf 2056431) (lf 2056431)) (node (lf 3490133) (lf 999913479639531588) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1187975) (lf 102263641554972) (lf 1187975) (lf 1187975)) (node (lf 8781442908838841073806) (lf 1135043453861691420) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653084887) (lf 1144031961552699476) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007251) (lf 999890386271125518) (lf 2007251) (lf 2007251))) (node (node (lf 11879456911) (lf 15301640199) (lf 11879456911) (lf 11879456911)) (node (lf 1126003273486450858) (lf 138550143057966) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 17114587351) (lf 1022425976460066828) (lf 17114587351) (lf 17114587351)) (node (lf 208915598835820) (lf 103364159832086) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12550627475) (lf 123154362794068) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489772093574) (lf 138552290541646) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66528037642343) (lf 1044959918857977888) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162407) (lf 103365904662576) (lf 3162407) (lf 3162407))) (node (node (lf 127005338427555) (lf 11677319196) (lf 127005338427555) (lf 127005338427555)) (node (lf 131406606491847) (lf 9150548933142830039098) (lf 131406606491847) (lf 131406606491847)) (node (lf 7315693613) (lf 15235481688) (lf 7315693613) (lf 7315693613)) (node (lf 3375457) (lf 122060556402776) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 1080966172666970140) (lf 15637749927) (lf 15637749927)) (node (lf 101553310987325458780586000) (lf 1135019264605585484) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449731119) (lf 82472767504396) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 95666571690028) (lf 10403029131) (lf 10403029131)) (node (lf 3959840803) (lf 17046683692) (lf 3959840803) (lf 3959840803)) (node (lf 53332287348809) (lf 8855446079352376918102) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980582645) (lf 14765113358) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403111059) (lf 963872583899070522) (lf 10403111059) (lf 10403111059)) (node (lf 103366442483872) (lf 1008901980485746734) (lf 103366442483872) (lf 103366442483872)) (node (lf 1013431976714764496) (lf 15234875406) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148555360443678942) (lf 114359544709146) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14966595727) (lf 1080981567373705302) (lf 14966595727) (lf 14966595727)) (node (lf 14564335817) (lf 136354475212896) (lf 14564335817) (lf 14564335817)) (node (lf 132506789388489) (lf 1022418282294476848) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506491) (lf 118759604551736) (lf 3506491) (lf 3506491)))) (node (node (node (lf 172037) (lf 3408249) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 1144027563506122780) (lf 12550758539) (lf 12550758539)) (node (lf 132506252353681) (lf 1144027563506171982) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992464) (lf 96766418878476) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81000834017453136398098436) (lf 11678031918) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16443187365) (lf 131948912214060) (lf 16443187365) (lf 16443187365)) (node (lf 136904298930377) (lf 9372026976508780085344) (lf 136904298930377) (lf 136904298930377)) (node (lf 17114783975) (lf 96766955749396) (lf 17114783975) (lf 17114783975))) (node (node (lf 14429642899) (lf 112155823800325) (lf 14429642899) (lf 14429642899)) (node (lf 46734412161093) (lf 9372062977818008420398) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280612) (lf 1022425977131155478) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326217) (lf 14765260832) (lf 3326217) (lf 3326217))) (node (node (lf 1297089471455625232) (lf 1135032459483644004) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12249124497688531386436) (lf 139654620758136) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909387) (lf 15235219512) (lf 909387) (lf 909387)) (node (lf 3457357) (lf 127555966140476) (lf 3457357) (lf 3457357)))) (node (node (node (lf 139271) (lf 3441023) (lf 139271) (lf 139271)) (node (lf 34637904994319) (lf 1035953265466703900) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544308436063486623764) (lf 9371981930616901648462) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958547) (lf 999880490666328078) (lf 958547) (lf 958547))) (node (node (lf 1140973581) (lf 13691314252) (lf 1140973581) (lf 1140973581)) (node (lf 2039993) (lf 1135043453861691436) (lf 2039993) (lf 2039993)) (node (lf 16913268957) (lf 9298276037806919712880) (lf 16913268957) (lf 16913268957)) (node (lf 136905641107641) (lf 14765162516) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14563877015) (lf 1080977169327194190) (lf 14563877015) (lf 14563877015)) (node (lf 98530627489893313900199942) (lf 125358016593996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 1044959918455324698) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277079) (lf 120957419634726) (lf 3277079) (lf 3277079))) (node (node (lf 12013854883) (lf 1135043453861691397) (lf 12013854883) (lf 12013854883)) (node (lf 8707854107422429315212) (lf 9150512904345811009594) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859755) (lf 124809469542470) (lf 1859755) (lf 1859755)) (node (lf 3473751) (lf 114362497499206) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1187973) (lf 9060384796) (lf 1187973) (lf 1187973)) (node (lf 1450033) (lf 837765192095219756) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 1135030259721961556) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 999895883829346318) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 16107044869) (lf 14026940557) (lf 14026940557)) (node (lf 1126002723126591642) (lf 7896044228741662457902) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332287299617) (lf 122055186735116) (lf 53332287299617) (lf 53332287299617)) (node (lf 1711436585663037500) (lf 990906277297782806) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 18143888236557) (lf 126452763508820) (lf 18143888236557) (lf 18143888236557)) (node (lf 5436416071) (lf 15301640276) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227529) (lf 1022418281489170468) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375405) (lf 990899681972748336) (lf 3375405) (lf 3375405))) (node (node (lf 1035923583082487942) (lf 1135002771930857500) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8781587041621250719886) (lf 8855446063959214129210) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177957) (lf 127558584352872) (lf 16175177957) (lf 16175177957)) (node (lf 3490145) (lf 1818844) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 1008918473160097820) (lf 12416589993) (lf 12416589993)) (node (lf 123709085573325) (lf 9150548943038434689100) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194287) (lf 84671790792716) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 102263641554988) (lf 11476787339) (lf 11476787339)) (node (lf 1466531) (lf 963872580610506796) (lf 1466531) (lf 1466531)) (node (lf 66526426865689) (lf 9371972927815693402198) (lf 66526426865689) (lf 66526426865689)) (node (lf 2072821) (lf 6789077440436839301140) (lf 2072821) (lf 2072821))) (node (node (lf 14161240211) (lf 1026922978682372154) (lf 14161240211) (lf 14161240211)) (node (lf 12349472928) (lf 8486466139891008454702) (lf 12349472928) (lf 12349472928)) (node (lf 1013431976446263456) (lf 1022418280415428628) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148555360443678942) (lf 14899429402) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 87971266216078) (lf 1135024762163740679) (lf 87971266216078) (lf 87971266216078)) (node (lf 5302231115) (lf 131956697071716) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 124809469362224) (lf 136905372803273) (lf 136905372803273)) (node (lf 3350935) (lf 936852081955291196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 33538393350181) (lf 126450682986524) (lf 33538393350181) (lf 33538393350181)) (node (lf 8855446076609906966672) (lf 8855401038958056620110) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507191877809) (lf 999902480764993548) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 112159850864772) (lf 918829990421299246) (lf 112159850864772) (lf 112159850864772)) (node (lf 1098981675520901284) (lf 1026938369496236076) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1117015867454570648) (lf 9298194966416557129828) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2039929) (lf 999902481301864468) (lf 2039929) (lf 2039929))) (node (node (lf 2214797335) (lf 1026932874152804428) (lf 2214797335) (lf 2214797335)) (node (lf 97926681079912863791333380) (lf 12482936890) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 138003474464790) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211535) (lf 990893084097576996) (lf 3211535) (lf 3211535))) (node (node (lf 1319057) (lf 1080990363466727526) (lf 1319057) (lf 1319057)) (node (lf 114912724082829) (lf 7896125300132025040954) (lf 114912724082829) (lf 114912724082829)) (node (lf 614443) (lf 1022435875286089788) (lf 614443) (lf 614443)) (node (lf 3457359) (lf 120960238354494) (lf 3457359) (lf 3457359)))) (node (node (node (lf 139269) (lf 8925708295) (lf 139269) (lf 139269)) (node (lf 97318524510351) (lf 1144039658134208540) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106488855) (lf 9298276019115222040654) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 990876589946519566) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 688133) (lf 2214731789) (lf 2214731789)) (node (lf 33539064422427) (lf 112161863598126) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025162959) (lf 1022398488668962828) (lf 123710025162959) (lf 123710025162959)) (node (lf 1121531563521802424) (lf 6789122477532624715798) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12416458905) (lf 1135020364117164039) (lf 12416458905) (lf 12416458905)) (node (lf 127008023060679) (lf 139651667968076) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394278) (lf 1022413883174158368) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277083) (lf 990906278371524646) (lf 3277083) (lf 3277083))) (node (node (lf 15369314469) (lf 1144052852877934716) (lf 15369314469) (lf 15369314469)) (node (lf 12322920481182758551622) (lf 1008908577555513402) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9224444023323630321834) (lf 120960238510160) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3277145) (lf 14765572166) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1253521) (lf 125353386082332) (lf 1253521) (lf 1253521)) (node (lf 62125695688721) (lf 1144009971319816236) (lf 62125695688721) (lf 62125695688721)) (node (lf 122609976533143) (lf 1117018059967332436) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056371) (lf 103363622961166) (lf 2056371) (lf 2056371))) (node (node (lf 7674638256168252850316) (lf 16644087928) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 68723570860061) (lf 9371783754641110941742) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585320401054597152) (lf 15234859020) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1139548161054703804) (lf 6936696432321592819738) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537051025421) (lf 136347495596037) (lf 33537051025421) (lf 33537051025421)) (node (lf 5973286981) (lf 16912449620) (lf 5973286981) (lf 5973286981)) (node (lf 108807751456828358694338600) (lf 1022431475628900388) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178801) (lf 990906279042613296) (lf 3178801) (lf 3178801))) (node (node (lf 3288670247) (lf 688156) (lf 3288670247) (lf 3288670247)) (node (lf 1712209) (lf 9371972912422530613306) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 5903597691702104670220) (lf 15906676941) (lf 15906676941)) (lf 3424613))))) (node (node (node (node (node (lf 548871) (lf 3424615) (lf 548871) (lf 548871)) (node (lf 7046766629) (lf 16107044892) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192783) (lf 9372080998813587701818) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 5682263784414951669772) (lf 7584211023) (lf 7584211023))) (node (node (lf 1646761) (lf 136348502523932) (lf 1646761) (lf 1646761)) (node (lf 11879702673) (lf 14362001452) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061571222) (lf 1144040757645852756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 107761669537806) (lf 2007157) (lf 2007157))) (node (node (lf 1812127763) (lf 17046683653) (lf 1812127763) (lf 1812127763)) (node (lf 2072765) (lf 7896134300734210031662) (lf 2072765) (lf 2072765)) (node (lf 123710025179345) (lf 1022413881966198798) (lf 123710025179345) (lf 123710025179345)) (node (lf 69826975227967) (lf 96767358402586) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10478020867438799962132) (lf 139646903238740) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13490512069) (lf 131955757547606) (lf 13490512069) (lf 13490512069)) (node (lf 128108608659657) (lf 1022420480646676518) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227961) (lf 14765391920) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (node (lf 3959791659) (lf 963883575726948380) (lf 3959791659) (lf 3959791659)) (node (lf 123709085573265) (lf 9298239989218691383372) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718383) (lf 999887087601975308) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 125351036813317) (lf 1155085) (lf 1155085)) (node (lf 12416606357) (lf 1117004865827602476) (lf 12416606357) (lf 12416606357)) (node (lf 103972048137830297584074776) (lf 9298239994716249522262) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147479) (lf 990876590349172756) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980732527781374738436) (lf 1135009369739460666) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 13624713411) (lf 9150611976940543574062) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 124809334915092) (lf 1876195) (lf 1876195)) (node (lf 3514795) (lf 103364830920736) (lf 3514795) (lf 3514795))) (node (node (lf 122056126677134) (lf 1080989262411497477) (lf 122056126677134) (lf 122056126677134)) (node (lf 13893214411) (lf 136354877866086) (lf 13893214411) (lf 13893214411)) (node (lf 9150634525732254580904) (lf 1022425979412856888) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342661) (lf 114361826410556) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651596) (lf 1008923970718318620) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 696403) (lf 9150593980134220103758) (lf 696403) (lf 696403)) (node (lf 1085498367919587504) (lf 108861046964236) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9961593105863866925062) (lf 1116988374025961518) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1515577) (lf 1135030259721961516) (lf 1515577) (lf 1515577)) (node (lf 23220338714) (lf 9372063007504822370404) (lf 23220338714) (lf 23220338714)) (node (lf 13872496543863466033208) (lf 999907978860085268) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5972893717) (lf 1117004866700378188) (lf 5972893717) (lf 5972893717)) (node (lf 918844288368394372) (lf 131953878499386) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 1022418280818081818) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 14899511332) (lf 3195157) (lf 3195157))) (node (node (lf 1335331) (lf 1135039055815114757) (lf 1335331) (lf 1335331)) (node (lf 130306155323533) (lf 9298077849736501100602) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941707) (lf 15235514430) (lf 1941707) (lf 1941707)) (node (lf 3375445) (lf 1818686) (lf 3375445) (lf 3375445)))) (node (node (node (lf 598041) (lf 229381) (lf 598041) (lf 598041)) (node (lf 131403384938639) (lf 1117024657037197340) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110882003) (lf 1080981565829988436) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023669) (lf 87970459942926) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 15033491552) (lf 5436219409) (lf 5436219409)) (node (lf 11584834534455803985946) (lf 125356003328046) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 17114603743) (lf 1022408384273760268) (lf 17114603743) (lf 17114603743)) (node (lf 2089211) (lf 96767089967126) (lf 2089211) (lf 2089211))) (node (node (lf 3959660571) (lf 117653516222471) (lf 3959660571) (lf 3959660571)) (node (lf 7896134315035445444742) (lf 126457662455886) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243941) (lf 1022435873407041568) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244321) (lf 101166881374256) (lf 3244321) (lf 3244321))) (node (node (lf 10847144904496058220550) (lf 131948911886364) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 131406606508239) (lf 8265105217603160948794) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584194605) (lf 124809335472216) (lf 7584194605) (lf 7584194605)) (node (lf 3490139) (lf 14765654096) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3342697) (lf 286739) (lf 286739)) (node (lf 11342766245) (lf 927843783054671900) (lf 11342766245) (lf 11342766245)) (node (lf 53331750395921) (lf 963882476215369804) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449927727) (lf 990873291277369356) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033271307) (lf 139646432673799) (lf 5033271307) (lf 5033271307)) (node (lf 16174686353) (lf 16107044908) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 1135043453861691476) (lf 1777753) (lf 1777753)) (node (lf 8389566565) (lf 114358739402766) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403094675) (lf 918836587625283642) (lf 10403094675) (lf 10403094675)) (node (lf 12685090977) (lf 9298086850338686091310) (lf 12685090977) (lf 12685090977)) (node (lf 123709890961569) (lf 1022435872199081998) (lf 123709890961569) (lf 123709890961569)) (node (lf 210015244632126) (lf 999902481704517658) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 14966595739) (lf 1026938371845161046) (lf 14966595739) (lf 14966595739)) (node (lf 14027399365) (lf 125359358771296) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915977) (lf 1022435873809694758) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391803) (lf 103366441533496) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597603) (lf 3473779) (lf 1597603) (lf 1597603)) (node (lf 12550791339) (lf 1080977167783411740) (lf 12550791339) (lf 12550791339)) (node (lf 123709085556881) (lf 1008919572671791182) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722695761) (lf 7231916387398939181068) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 80999653353768227677749252) (lf 136348368306220) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12685090965) (lf 1144027563506122796) (lf 12685090965) (lf 12685090965)) (node (lf 123709622509721) (lf 8486529217773582450784) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114800375) (lf 990879888884105236) (lf 17114800375) (lf 17114800375))) (node (node (lf 10256777027746147745798) (lf 1144016568994218042) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8338874188302428700867) (lf 9371981913024715604014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1022401787874983958) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 108862389141536) (lf 3227913) (lf 3227913))) (node (node (lf 10625756950164750401552) (lf 1117018059967332357) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13893197963) (lf 138554572243056) (lf 13893197963) (lf 13893197963)) (node (lf 893027) (lf 138003474743352) (lf 893027) (lf 893027)) (node (lf 3342663) (lf 1044956072446328892) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 26941189349391) (lf 1080987063388209180) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933972369477) (lf 9371972923417646891086) (lf 48933972369477) (lf 48933972369477)) (node (lf 1085497268139327664) (lf 14765096972) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 13892968591) (lf 12483338298) (lf 13892968591) (lf 13892968591)) (node (lf 1405189058262794264) (lf 1080990361923141676) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 139103322218701) (lf 9298276032309361573990) (lf 139103322218701) (lf 139103322218701)) (node (lf 136905775325369) (lf 114359142055956) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10268893333) (lf 113258623828046) (lf 10268893333) (lf 10268893333)) (node (lf 1026932878649892996) (lf 113263388508236) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563297027211302) (lf 1022435873004388378) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162391) (lf 96768163708966) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 1144046255673950320) (lf 11476967587) (lf 11476967587)) (node (lf 8117504253868195217548) (lf 8265069188806141919290) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958091) (lf 15235317828) (lf 1958091) (lf 1958091)) (node (lf 3359063) (lf 8560262135479863541828) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1253511) (lf 112159112134684) (lf 1253511) (lf 1253511)) (node (lf 1071953480082866318) (lf 1144050653250650140) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 122610110881943) (lf 1035951066443415636) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007219) (lf 91268994875406) (lf 2007219) (lf 2007219))) (node (node (lf 14026940559) (lf 15435874309) (lf 14026940559) (lf 14026940559)) (node (lf 1126003273486450842) (lf 139649654702126) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 17114587343) (lf 1022431474018287628) (lf 17114587343) (lf 17114587343)) (node (lf 1711436585663037500) (lf 120956345892886) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12550627467) (lf 125351037140997) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 139651802185806) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243913) (lf 15235022880) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227943) (lf 120958090723376) (lf 3227943) (lf 3227943))) (node (node (lf 783718705347707014) (lf 95663149137948) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 122609439662223) (lf 9298122885732774887482) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389501005) (lf 14899970147) (lf 8389501005) (lf 8389501005)) (node (lf 3408225) (lf 14765719640) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3506539) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 1116994970222805020) (lf 11879653541) (lf 11879653541)) (node (lf 101553901283135817486237712) (lf 1144026463994544204) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194343) (lf 5903651734897633214476) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 360453) (lf 11476770955) (lf 11476770955)) (node (lf 3959840787) (lf 918836583665713196) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769431) (lf 9298167937122211463254) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114405) (lf 14899331086) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013723795) (lf 1008908580172857402) (lf 12013723795) (lf 12013723795)) (node (lf 12617973936) (lf 1080959575597416494) (lf 12617973936) (lf 12617973936)) (node (lf 8302034753247350751392) (lf 16845488142) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 140204511772910) (lf 118757591285786) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 14966546583) (lf 1117010363385823237) (lf 14966546583) (lf 14966546583)) (node (lf 15638077641) (lf 138553498501216) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388457) (lf 1022431476434206768) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522875) (lf 122060556140600) (lf 3522875) (lf 3522875)))) (node (node (node (lf 303109) (lf 3424633) (lf 303109) (lf 303109)) (node (lf 26941055131685) (lf 117653516222492) (lf 26941055131685) (lf 26941055131685)) (node (lf 8855446076609906966728) (lf 8265105228598277226574) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488510992432) (lf 990893082486964236) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 79174300680324) (lf 11678048302) (lf 79174300680324) (lf 79174300680324)) (node (lf 16443187349) (lf 136347495596076) (lf 16443187349) (lf 16443187349)) (node (lf 136904298930329) (lf 9372063005305799114848) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114783959) (lf 990893083023835156) (lf 17114783959) (lf 17114783959))) (node (node (lf 963853893275631750) (lf 112159112200268) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 55531042054213) (lf 9372080992216517935150) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598382910851810972958756) (lf 1022431474689376278) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195149) (lf 14899478560) (lf 3195149) (lf 3195149))) (node (node (lf 10625756950164750401552) (lf 1144039658604183652) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12249124497688531386380) (lf 139654889193596) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909355) (lf 1022424880169648188) (lf 909355) (lf 909355)) (node (lf 3490125) (lf 120959432949822) (lf 3490125) (lf 3490125)))) (node (node (node (lf 204807) (lf 3473791) (lf 204807) (lf 204807)) (node (lf 34637770743823) (lf 1080989262411497500) (lf 34637770743823) (lf 34637770743823)) (node (lf 12544308434414017740820) (lf 9150666037728258162766) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958515) (lf 81373390077966) (lf 958515) (lf 958515))) (node (node (lf 2214731791) (lf 13825064965) (lf 2214731791) (lf 2214731791)) (node (lf 16711622825) (lf 1144050653250650156) (lf 16711622825) (lf 16711622825)) (node (lf 138553499295948) (lf 9372081028500401651824) (lf 138553499295948) (lf 138553499295948)) (node (lf 136904835801273) (lf 14899380244) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805780629) (lf 1117005965339246597) (lf 10805780629) (lf 10805780629)) (node (lf 98531217785703672605851654) (lf 131955086458956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 15234973722) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293463) (lf 11140579366) (lf 3293463) (lf 3293463))) (node (node (lf 1351717) (lf 1144050653720461432) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898083468) (lf 9298086856935755857978) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056395) (lf 1044959921408114758) (lf 2056395) (lf 2056395)) (node (lf 3178841) (lf 990910678565584966) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1253509) (lf 117656670355484) (lf 1253509) (lf 1253509)) (node (lf 26941189365801) (lf 1008901980485435436) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631447) (lf 1144037459110920276) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023603) (lf 96766553096206) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 16107217008) (lf 11879587985) (lf 11879587985)) (node (lf 1548349) (lf 8412553062806469427246) (lf 1548349) (lf 1548349)) (node (lf 193520556769360) (lf 124809469067276) (lf 193520556769360) (lf 193520556769360)) (node (lf 1711436585663037500) (lf 118757322850326) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 33537319477275) (lf 131948912214021) (lf 33537319477275) (lf 33537319477275)) (node (lf 5973286983) (lf 15435874388) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738633) (lf 1022420480512458788) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457325) (lf 8560172052492199690288) (lf 3457325) (lf 3457325))) (node (node (lf 1035923583015338118) (lf 12482723868) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781650092566125297806) (lf 9298167921729048674362) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980517101) (lf 1859806) (lf 16980517101) (lf 16980517101)) (node (lf 3514795) (lf 15571058792) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 1080976068271767580) (lf 15637815465) (lf 15637815465)) (node (lf 132505178595533) (lf 9371909871923351961676) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718439) (lf 6493974566855176880140) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 112155286667269) (lf 13624270987) (lf 13624270987)) (node (lf 1466515) (lf 1008908577555300396) (lf 1466515) (lf 1466515)) (node (lf 66526963769417) (lf 8855473100950141190230) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007269) (lf 990874391325884436) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 1035930177802911802) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103366442483872) (lf 9298122879135705120814) (lf 103366442483872) (lf 103366442483872)) (node (lf 1013430876934635680) (lf 1022420479438716948) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162371) (lf 7674638256163890004000) (lf 3162371) (lf 3162371))) (node (node (lf 999887088542466190) (lf 1117015860944044039) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 630859) (lf 136354743648356) (lf 630859) (lf 630859)) (node (lf 136905372803241) (lf 1044959919931719728) (lf 136905372803241) (lf 136905372803241)) (node (lf 3547567) (lf 12616974396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 131948912214044) (lf 26941055082509) (lf 26941055082509)) (node (lf 8855446076609906933904) (lf 9150548944137946316878) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057856721) (lf 103363488743436) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1171471) (lf 927837189810274350) (lf 1171471) (lf 1171471)) (node (lf 1098981675520901268) (lf 1117010363385823276) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1117012018962432152) (lf 9371981942711529554020) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 66528440295513) (lf 103364025614356) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3825410071) (lf 1035940073407561804) (lf 3825410071) (lf 3825410071)) (node (lf 97926681115941660810297348) (lf 117660227125306) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041039229124) (lf 124809469149206) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244303) (lf 999902482375606308) (lf 3244303) (lf 3244303))) (node (node (lf 15100813457) (lf 1135033558256893959) (lf 15100813457) (lf 15100813457)) (node (lf 121509793849485) (lf 8265060181606887161914) (lf 121509793849485) (lf 121509793849485)) (node (lf 13355938164704931299370) (lf 124809335242812) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3244369) (lf 120960775290942) (lf 3244369) (lf 3244369)))) (node (node (node (lf 204805) (lf 1105925) (lf 204805) (lf 204805)) (node (lf 97318524477583) (lf 1080990361923141660) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419557713788998) (lf 9372062995410194464846) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 811091) (lf 84671925010446) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 1089620) (lf 3288473613) (lf 3288473613)) (node (lf 34638576115739) (lf 113261375242286) (lf 34638576115739) (lf 34638576115739)) (node (lf 140202833862871) (lf 1022399588180606988) (lf 140202833862871) (lf 140202833862871)) (node (lf 9187586568371679461560) (lf 990879889018322966) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14563942553) (lf 1135020364855738446) (lf 14563942553) (lf 14563942553)) (node (lf 118211393151171) (lf 13825114190) (lf 118211393151171) (lf 118211393151171)) (node (lf 8781695141208057757862) (lf 1022418281220735008) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490077) (lf 118758396592166) (lf 3490077) (lf 3490077))) (node (node (lf 1026913085091496068) (lf 360476) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12322920481182758551566) (lf 1026922976333430842) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1941613) (lf 124809335406672) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 14899789894) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1384593) (lf 126452897726492) (lf 1384593) (lf 1384593)) (node (lf 11215841098488869093392) (lf 12482723884) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653068439) (lf 1144039658134208596) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859795) (lf 120955809021966) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 16644104312) (lf 1204243) (lf 1204243)) (node (lf 68723570745373) (lf 7600977388355065577518) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585320401054597152) (lf 1022398488803180558) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1139548161054572732) (lf 990879889286758426) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 18143888187405) (lf 136348368306260) (lf 18143888187405) (lf 18143888187405)) (node (lf 7047028805) (lf 17046683732) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205487591464) (lf 1044959919126413348) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260721) (lf 114361021104176) (lf 3260721) (lf 3260721))) (node (node (lf 3825541159) (lf 14362001436) (lf 3825541159) (lf 3825541159)) (node (lf 53331750412365) (lf 9298239979323086733370) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484301) (lf 6493893502061884063756) (lf 16980484301) (lf 16980484301)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p30170 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bf270cc17302fe38628aac2e52097412c3c65143807a00fc8a151538ba2192a8a8c1fb1b21453e30d84250c89453630c8716a297185c2ae47df8fbe21443f684f6a2931acc25686d8a28f18741448646a28b149c34b85930a7d450e16a82c08fff20943ff514189ca1472397c8310e5e01aa89fc419222f445c035513d8dde44ee3fe8839108d44e60a98088a26f11ac23881a4a26b1f5c3a7c83d0e9d44ce25b8088a26320243f2511f82ba447a415c84510561992897c1af224b44943a947d98fb21d1e41f8746a25b1d9c0db5069820204ba39bd0690e6d44ae21a8088a2372d2c88d8bb6905b20e441686648fb720c43ed51298ec61cee41e873aa24f06bc3ed912590621d9a3eac6ad08be1f542a55123907e1cda890c15f223f03dc044511b86122bb26fcc2d50db519c6334867105aa1b6c2ce86dd223637e425691189bf312ec6f985011bf1447628684d4a23719a433882d50dba12dc88cc4d51be512a6254873180d61cc43ee51178e5e20c43df49b9861a191a4dbc9b71372022288ac0ef01111f9e0b080888e231aac22484c70fce1fdc3ca885905ce16dc3885113851e0a3404451118c3a09ba887c13f029a1182886d0010d2216c437644cd85ce1e5c266510b85460a8485150478dce411a3cbc7970f3e1fa2884c6e70d6a187c38b502da05a1f7a86cd0d90e2d1f4e41c87d2a00b18143559004a20f058410e910581f60222822c1672089440e3cf879690132094404510189ce400a87fc3650ab5213e427878d0e16197417250fd8fde13e287dd033108143e642287eea107149484150f78d52182c38450f586a6152a84fc7f5213d43ce2b386368dfb17dc37e50f1815a0ce41dc50ef883e0fd2876c393011143ae1d090e9889213123adc83d0eb5439e3b490e58e6201aa871c7670f0f20c43c3478b8fd61e2a870c44908c1437e2fc8644a1bb181485850db8e521c2286cc67705d9435e3028708a1ab18743254815902a16fa38ac6190e29434e35b8714a1a30d4c7ef47258e4a210a3f0c4010c751ca642788530e521c9442087e120ff41fc867c5b10de543361cf9000a11b0e7c2f7908ca19708bc2ee50c98fea212c859909ea18f033c1fb50b18fea427c3ef87090e52194485850c590a21f7a84fc4c9098e16d484f50c38c221c3a38dc6190e351fd642788530e521c9442087e121851c9e39387f4a187132426385b10caa1bb2845c4d71fe912f62f8908a897312e404284bc85eb1ba417a448b8dd21adc38c4485891619d424250c1875e0eb401850bf8d52182c385454f8a4a153a85ec5290c420d9435c85628def1a4437b50bb842a083c2a050b98a5214b40f85005a00a1c22408c729102216fa85bc4e10a391bd637a85bf1082214440847798f6e1fdc3bc50b585120c6a859c7270fcd42c642086eca15f17bc856d0a90dda42ae42087290fbe213c80e50a98742184432886550e12429e21e84c4a14b21143f050a387560ea401850a18e1210f621e87e0900f201c42a509f8cb61c2284ec52b0a5a00c284dc6ab0e111ed641287b4a133179c200839d015a0eda84bc68f0ddd425631b90939086211440f50919ffa2072847c68f0dd9423642987250fc2213c39488410dda1954262508b8de642264208729109e1c22843c22f04dd421683a884e900f20e44034813902616fa841c3530a9d1f5640488250fa942062df87e5104a2052815d02b0e2141fe26286550de141f62d985bd0c76093c1ef507b888a117a83cc4c5076e1f7c42887b0a0ef1f7c83ac851108141ce0f7862303e541c602781ef0c46413a837c2cd00d61e24398c81b0e610b16192836885770aec33782c4a0db050c0818125036241ae3a39069907e1d92833c0dd0359044608981110d09419614d82eca0c719dc341848288cf119c23686849e5b0ddc1c08f2ca0c300f40ac8088a0ab15541c69054a0bf07340ef432b80a20cac1d3836687d70fac1958366a0bb3fec82e836d06d60f8c19283cca0bb0e1c1c483cc9ff70fac7fd505b8c420e9c2ee5055809e415282cc04f0426022282bc209059141560f9802f06d511d623d84750d09414e1c483e3087d4146028838d011102de01d80b68ed720fc3b54003809e000a827c20f009e07340f9400383e600640444001801a000c000806b06aa1cac3d4c83d0f51413637386af208d412e39488410de941263c687950e521c9c42087e7098e132432a85b10de9411e3138716a08b0ba4821c6630995410637285fb0d361bf281fc2d705b2022281ec39701111e463c886f510821ca43c6882905ca16ec33247918b5e16cc33282e5105a20e43c8503ba01e40e62de83b8a06f01f425d50358c520fea819c8510f1940c6175902fa0221c2a816c8510fd910f63928852886f10dc040843ca01f17cc807502ba0220b9a814c6e906061bf42e482eca04f17fc269502585360b0a811c49109ed4086293853ea03f1d4c418873ea03b18441d087090cb6131280dc2f9044e0b9a80cc2d5057d405e1c886d8a02b3ff43f646ff8dca1bfa809c34300614046429878f908a1e3a807c0ad0491403637286fca0170ffc27b50098fbe1f8439487251082214c803c6ed0b5a1c22802c5bf10a6204e4228812a0071b9c38d5001888e13127ffc325070e1a5c1a54ffd90a2213a7fdc32b06dd168e1ce835307b916862d080870b45) (ReplayFast.packedGroup 6 0x40828f7c22f04e5471e2fd91c6a3db0ce487a51918d2a46441cc86dca3d71c9441a51e9873a1bd28f3c4270a39479611085a4a3c71a2c2b486c4a3c3124487ed1cd21f9477e1378271045a07ca8eec449092640048edc45f0fa61f8a8ecc22f05d9475e2b490698bd641a287ad0f52199475620e84cf0a35474e42990a5219920f641e8ff89f833bc422e8fc0a3a341dc37751cf8be21bba8e6d0a50e4a44328e5c7210e794726097874f0e45471e34d9020a38b17fc37d51c3883a0e9c1f851c1a0ee41d2141c287050602228dfc565091e1b828dec62721a546ee3139002a0bb417454751b988a646de3e68800a36b134c37d51b38bde1bb28d8c6b7208d46be83b86f08b470ffc2d151ad8d1246ae2f7919d235341dc37650fba1f60b9a8cbc3a1232e40028d3c7bd0fc946962ff900ca347189486951a1893213da8cfc72709ed4676224919b873e13128ccc62509c61c728cbc7e50f7a0f7a37ac22905fa1bd28cac4f9232706a418e51918d2a1b6a8b6c21f0b49447e1d084c4a1eb114c86cc7c90fc541f634684990d8541b62f88a8ea0d30ce4299505d85f62d1a822c4970d85386611482ea90a31abc422c6250e391eee3dd87d308bd20fe112880e87e7173c1f9483d9f361b047f84839864a0daa41bc39f101d20c624986c2905f185483e46e380de1b8a3eac5250fa920a61cf9044904b05cc836453f8a4e14fa411c6ad21e9206e37390d89033014482e45a38c1a168a40bc67522d920560c08e18901701148344803843a447a299c5230a65049601a81248a9714942a541d9806e076219ec03906790cee01c833a867f00e419f40b3806602ca057c033015d02c601980b0816b00cc05a412f808a04ba098c045026104b6022812c825300d409440c180860302061c0430185031e02180c6818b010c06241e7808e079a0f2c04703c907a602381e8824f00d4093435780920d5a1acc04906b10d5602483548a9b14942a647fb908a1fea39ac8510e691fde42888028f9f21443e740139036004a3d2c81b0f491dc640d87708eff206c3bf474190361d023e0c81b0f811eae40d87aa8f4720c4405479f90621e8a3b7c8310edd1d4e41887528ef71e7c3bd47618f3e1d823e6c7f70f991ede3fb87b68ebf1fdc3af480f904a2052406c82510451ff641c88368f9320e43e447a790721ff23cec79d0f4d1fae3ce880e8f8b1e743e247af8f3a1eba3d0c7eb10191e6e3f5879a8ee71fac3b94721907e1c823ccc83f0f410a6641e82988e3f20f438f4781907a1e623b6c83d0ed9199641786648e6b20a433245bf903216fa399c8170b7d0a663c0829880d71cd4035472d8e6601aa395c72d00d51c8e395806a80271c8c00947218e42004a815c3090c26059c114902a8a6b148c29a45378a4614da29cc5230a7145d62959174a2cf1b9c8b3514d8dce45328a1c6992285425e20f9096925717e449551658bf24592338c6e50ce11c6e373871a8dfb1b9437e47158dce1c52869c6e721a541c61079070a0e7013c839518f81e602da85dc52721750b1602882c4a31b184484d50658dd241927fdc0511ff50fae02883eaa0bf083c82f5055842a41528a2c095016d07be02781ee83e3013c0f841f3809e07ca0fbc04f03ed0dae028836a86df01441b7436980a20da21b3c05106cd0db6028836c8e331b9c38c47178dce1c5a38ec6e70e3907d602781f483bf00fc0ef40bb807602ea197c52b065d04ae01e812a81a3012c06845638a52158a09bc04d026d02e601d80b8817b00ec05e45418a4e15022a1c5270a85158629485608abf14a42af455d8a5215722adc5290ab50d260208348868f01041a3434d80820d321a5c04106950d3e020834e85db1ba417642ef8dd20bba178c6e905e10bce37482f28a8b149c2a247038dca1c0a380c6e50e011bee37286faa17317d48a24fff809e42e2716c0411ffd08f6120823d1c591c7e38f8012813f027c2ee518b80d604943a3872ca3131b0c421c835108a210c37651879f163e043608f66823f1a1408f80a4a30b175411a82330d0a460e225844d006146067938fa709ea3eaa052c5d50ba6029484e517f8cd619cc36c517d8d2e164c36c50ff8d66186c294858921fd45ee0288484a2f33a041298f568a7f1a5c80b853ea2ef3c1c0ba8e348dc704cc25986b3090a121c1c4832d06d11b8637086670dc545d61c58391065d44ce25a9132a2e705cc0bf8e1aa12f186c1d383f69d9b12cc2424ec79da605fc7264e559d9a39541ed8ec69257186c20f864a8f1b00fc01e878d05ee247e16a82ba8f1b1e348a38589120601048a2869922860a4c44c88eb0be2247c113892b05d2059c434492b8d1e412a48fc07b00f201d403b9097209a247c49586a922d7182c25e509785121874117800304d51e364818041228a00f401f867122d61a6416a914305760a4c17b878d22ce233c8b888b48f1b22642f888cf044e0b943c688511082425c47550f9a1f2210a8b8c309121145be0e0831ca2db19b423486dca2d71a6414d9142a2d31a3c2f486eea29714a48a551678d5e45323bbc8250eed459601d8041085a0f5a8b1c3a1200145860bc8d44a2bf186c21283f8a2971624358914aa2bb3ac471481791e01456e30d84250c9545662c491578c2e191a83ac449098d3bf6377884fa0ea213a3dec8250f79388670c8e2102f2)) (q (ReplayFast.packedGroup 6 0x40fc044859f0dc14ea61d3841f245d4e9e35c9184a74b185c2c48644a1fb126487e52958bee0c1494a53a38d564e862249088a4c349848ce5213a4261c229cfc449272d4e769ce86e1096a12dc327d1130c9b193c2e0864ca73b10d42838433207e1b829cdc5f9085a1912411c52510454e6634a86fca72f1bb483b911e8fbf1f7c88f502da05a46829cac6a7092e46229c9c54b0d860d442478482a3e7181c292856d23e54e468f586c68fef1fdc420538f9092203431a538d86ca1ae4241512d8e5e44b29c5c275063d4e262b28634a70f15cc3615385812a0bc282dc52920b54e0e7fe90f6a6974d2c36153818d8a4dfe3fe8820a6fb0ed41fe8644a6f7160c30b8644a6f306ec9bbc4af0a39434e30c90d28eeb20443ba537589be4892332c80f0cc94dce2719224a3cf06fc8f353718ffe1f929b7c533076a20063db8800a02f0d3c1c99016a6db1ef41ee536ba23e4da6859884b0de54d9e3f884f6a6cb0d4c3ea53638f6e209a9b0c3070dfd4d7e1cf83b4a6bb18142f2840d0c694d6e2ff9292a6b309d431b535789ca146a9aac67705794d4e2f186f2a68f4d1c42b535185ee1bca9a7c29b204a0af40ac812a8ff71fec40f52dfa5be21529a6c5730a654d2e3fd8834a6930bf43795347901a18da9a2c5e30dd942468488708a68715247fb51858dd246129a0c6910dd94cfe21b844101de0fea99ec43f0b120db299dc0d70359046609b81178232045c3425339812603a405b47438f5e1d0a99bc62304d54cd622883d7820204a21e7c5c10b9e0f421e5c3d70b8e0f3a1dfc3cb077e17723a5c12505921e2c3a5533386e60c8c093931506754cc60ab812aa65f00cc0708722a65b17242ed83d2a65700ac0138170a653040c0b98126a64f17d42d353258a1a192a991c69f0a891d663d7875887f31144191833a87e70fcc1fc532181f6110298fc07d09814c7607a843ea63704b400781e4a6330e341b653178b82173c1e953158f3a1d32989c15f09814c463198ff8a61f021c03f843ea61b159c19e530b8256130c984c69902214b8e2f192e2a60f0de4397530585a20c52981c3bd078e1772980c205006e011409f90e4a5ff09cc14852fd9012199297dc11b0d094be60808126a5ef143425d52f5841e07ba979c45b09754bc6087812aa5df0f8c23e8366a5db025405c52eb8392079a974c08b018602c4973d1230e794b9680882e4a5c7425437652e18432077a876c04121d94b7e3fe86c4a5bb1a9c24b845ea5b716b438552d9820e04b278fc0d901ae3c7a96bc09101854b5607280db1cc13dce1c0837b1ee54b4e1c08de28f871e843e14d8f9ba6363c2a48dea8b031cb43d0858090730e1c41c52d18ffa2152967d021068a20e255ec5e90be22af2966c2ff259717c437952c9a10a1bca963c44508a94b1607880bca5870494960c7470ea14afe07480bca57b184c38552a189224a8492552bb840e439295cc22f208e19dc17a52b78d121bc295ac2ff25671a448e752b185de0bc433b92af8ba21c5a956c49109f14a2e2f5928aa5570e7c1dc52a98d461c32953c6950db14a96355870ca54717bc37952a189f21f3c3f6529f8cb616d4262529d8ca21bb290bc48f242d4a6e03e812aa533188435c83650ab54a5e34886f0a52b1a74806524786064914923900ca5271a74183900ca5230d0c1e8528f8bd217c4565528d888e131a945c3390a71461614d918520c94a261d0861507c14a1e62c836519954a1621e84c8a507111c90f5281895a499a93fc41d24fb0e9c917c621245d49ee2fe92798d3e40822b0c6970ac116e62dc84c4a4ef1abc38c5275812600c2939c6270e3949c62f886eca4df125c363526d860249ae80185d120c91c460b38710a4d31ac492f52678d66497a932c6af24bd498e2498452a4c317bc8e8525f8d32497616a86dca4b717449145259a012427a92bc29b05dd20fe30a883ea4ab08d41785253845e48a22d7c5af0dd9494634486911911493e86284c8a1cf439c0d6524d8d1246ca80cc6992031319e224844718cd492e24890e0a493084c0fa52478b82172440d52458cce19bc38b85d105d9490e83b84c8a48301f4220523f85360afa8fbc44523ed48f634891b320ee433291dc44508a548e614d8684a46f1a4424886f1246b43e427c5117a22e105a90fc6a3243d423e2f4908ea467025c05b523196f2486622392188ac31ac42b0522f86ca0fc2916c6910d561244915d21d09f148a61809064a44f161436c52258d6a488e30f871ca4431124355921f8d12422680484c50b6216d484486eca4331a448e69009098a214c90c521d8fde1fb43928ffd200d486e7fe84c5243316d438452178aca1b6290ac56506a2156a2b0c5850ac1483e85984c68ac3156c2b085c10c4642ec90781eea427421437752118c46156a3e6c7cd1095483e0e68540a41b0c941b3519fa33e212a905c33908a60ed43e5c7b50f95482634785e90fca42cc3ff884b0a6a1bbc0eb82f7057547c634486a723ba124c80083510fc647c42ad52078d16112424991eca38b133c8e2520587160e642ad51fd8d1e47f2901c4b50b1e1b62900c5e921593cbe7988f2f07b6399a8ffc21503dd47f62f491a8a3f71a448d951f986761e7403551f78926117a8fac5fb0d361bea8f9c8230d861fdc41951f18ffa1594361453f8b3214fa1a2c5fd068a) (ReplayFast.packedGroup 6 0x2229e2d3c5016151ae27a81b4a8d30e2c044541181225042a33c17500660394a0ec13d2839044636786d502215196024912c8fb30e241f28366894b049c3ec84a4a7b703d49ed5463a60e1cfc96b46c9a3d61b22a30c50f28bf057c261545d825e516e3ac8358a8b3407c096545782be5032a2ac54703e5514e01280b680b7016c0d7545182f25102a27c393069551361e480b8a7874f0c0d6544b81e202e2835c12520d606b2a24c0f1016d511e1928387068d51161c884baa88703841d980b0a8830234058543f86ea0d52897c13d225e04baa1ec221011150ee09f820d287304b4a1bc2cd286b1e2c3ab54338b8e0feaa18c08b01aa030aa17c5930bea191aa16c115026d50ae10d9050a85318948015427821e4ff2983c049260d509600b801f0111508e00a801d01114c26984812aa8430444095541f80fa0204261541d808a439aa0dc009016150661e48346a3f3012419191f8a82f0a9c15b8684a653050c9944099812e02642ee5415872a055423784baa8270964060541187b6030aa07c25301814fa601a93e88167022c1d980b2a81b00ec0788088a34713a48d142638bea453a12ec25d04c61772a05c45d025d50260818124a80f020c04285550b5150160ff82c8a8071cb43c582c883cf1dcc0f352bb806e050402283852575500610282c8a7ff0db41b78081005203429fec15b025540de040903692cf038c4b353fb8bf20f5204ec09d04ba03429fcc38707de483281ec0fb20794fde01c837d21c94fd61c783c1068d381e04880c0902b205470381771c1535266a4818302ee33826a0c45d1a81427604d909ca7e7353c27a8d4c8fbf111c3ef53f189ea36aa9f7c0d71a1926062288980a7b3346c0a38d6698f315b463c5151827604040964d7fa7b245446bf53ed801e07629f5c14b028634929f4d0e50e92049a6a4cd4902ea33aa9f3d0e50d821e2416753e581ba023405753e382b6130a9f0c0e701b234329efc14f021a04aa9eec0ef01264f6e1e280b8a7b3081c1008d709af300e401b8d78a7af4f5c0c081771a314f5e68f81731a914f5606e80e519dd4f4e1e4834c9b3f06046cf53d19bc613d46f553cf812603426cfc18319b9360e6c18d9f03fa36426c1c20b0402360a533c38b14cd4f366f084f51bd14f2e69284f51a45320e6fd89898a4e14a44c44c7d98fa159c6414a57825e44d425149899312295c2b6857314a94f2606a90e4a78f1cec06053c58e6e06ba9e1c7630e9e04b29e0c02501714efe09e812e9a6b01240228d34a0b319cc33f85290a56122424383e306d13a666fd8ded0d8236d252bc5270a52297c2b48a569d0f14a429681f29cbf373c2288dec9bab059c83a4d3f8a4e14ac1a54d17873226623d0c7a10e59299e294852b08d60daa4cfd123015d218e4318865011126666f68de509ea35ba4c6c3c1071e0d22412c03d10492626293852914b2299c2b38a609303149c2948a3f147a159c51d4973871e03d41e1844092d733cc0bf8d2692cf1cbc02c48618b3a191242ecdd51bd2117469f4825821e025484e47a38a4e14a404280830b491cc61d084c889030e5c321847981f610fa1f5c6050d461c2a029c04500a6396a15ac731094505462e085c904dd045e1c584be80ab0c941a5405380923a2c1f5805500923a2c02981171d2605440428387026e3a1c08a810d1cbe395c34c84511302259c24b896b038220947334151822e3a4c0248e8b008e39bc82a8e99056a04dc0a8814f02a6395c73c86e10d8226044cc845109223a1c74a899f064a48341a384e50782147215ac055005a043472b86990d3e0d2c7438451130225cc36085311cf20ad4734411780923a2c02a815507161a6425f4055808e39bc0248e8b1a2e345402a815508e20e2c09b802d022e15641b5405580923a2c1f580471cde11e410982150dc239e47498e990d82260402a8e6713320704248898888f3345468b80491d16011c73780551cce05442408e7908f204dc01581170ab207ca23cc0471cde05440248e8b1a2e345423c81d503e6062c1ae8e5f037a0c3c15390591cfa395c0bd885c8903015473381bd00aa399c0a880471cde01247458d171a2a12040f9802b03aa11e409b44819d26011c73780491d16013468b8d150aaa15642ab8e99022e1b0409b886106ba022223cc47909021a1202ac05500923a2c1f5c47d1d2d016e3b287470249015674980471cde0124745898d0a8e15542ac855700aa3a6202cc7670369015668a8d17022e0fac0248e8b00aa015c02d8059136639e43608981026e02140a78e57036a11443b38e870f460c942be852f069526ce0a98118931b3a4c0238e6f00923a2c41c8e87277e413c82a8e690a863a642988973131a124c4d953bfa0aa4efc0a986e0a77f04dc82a802b0dc24ef610981f293133a4c0238e6f00923a2c4c4896b0926267c2ab88391d0e114472b92ef821a053c09b45578aaa156436c43eb808e39bc0248e8b1a2e345427984f51d1e3a5c1c483e325de11f41f5836d005a00bc2aa8557026e020c03e81ef20a610e42fc864704b64eca96ec44925b94eee150823305d947fe2b191ff0ab54ee62a2821b20414d36345934ca76f1abc38b4f6981f203ec18d4f3f9c7a3cfc11f8f68a76b17e4215834107a14ece320863d0bb94ec6026804b034d4ebe22484caa75b193418986e0a757))) (q (q (ReplayFast.packedGroup 6 0x20343f955778bf61512abac4990d1a551c2b991b90ffe196c41d86c2aae7010401f8544a3731a3419c91b92a8d47b622391ecaa671114a99555782e6555aab8c5250c1a0e844075569892620c4ab484528d7f1f24348852320d20ce441686bf08a555be99c83f4aa6b21048629519088e211c3e488490f6a54d4955552faa5e0ba2a8ac4e52a2955b6298833caad70ce4a4555698aca0cc48105515883a5452ab3c6b10ab547a62f7861523d1559630a880ea90b43142f1952107420b84a42556382ce5482ab0c6c3089e4d32aafc17308a9557602780510ac51dc60f287710ea9556e1cf83b68a9b180c2b686a50a994f1604680dd02ea4f12aacc5fd20414b0e961812caaaf040c0a1805aaaab00d401c8456aaa715b435286c4aaa3181c31b554f8802522aaa6c0c901f9200640092aaaa97059caa187978f2e0b9aaa4c60d102120c63468830aa131a34a845263888a498aa9bc6072a6d551e19c934caa8b02540b8554382ce5462765c3b31d95550631483f090631a9c418553f823a05c2a9ec0852a77020c2d555398bc215cc31a479b8f361d5aa9bc4010c695306a609518aa6b05e422b42eb888e182411485e52a3254a432c866105d5157630f86b50ab954ce249845485d71f8c3f4882d220616ec1755529873e54a2a98c3a707a51fee19c87faaa5f1984407552da672068aa95c0ad0be6091aa94d0812a313aee75d8e3b02fe3c92a93c5f3101d54960c28f24aa4705649785521888e547e1d084ca8fc3181c3f041db8d3e076aa8eccd5198333042b48ccaaa3715cc6675519888e0e7c2655517813202e23fdc5e10ae64d343fd8636aa2b0e9c863551381e602f2a88c5c10b9e0f32a87c6930bc215cc2238339073e14cc9b884ca8a83182431b41db8bfa40840ed8540aa1b02648c7550b80d61f1420a55098d4e124c363436380a20d8c0185507842607c2a82d0810995540e07a9144aa03159c66954ff8ada32faa7ec0a3012a0f4aa7dc447099553e6026804b034953dea239021071a4ee69dc85a9204153d62f382469fc71a347f1501389ca033c0d141db83b6404aa79c6a30d5631a2a78c5f90c360e9c84b83f1267201541e850c78c52431aa77c22f05e953b61d385f9212e4ce41e945bf873e16fc40791030fca20a2853d09b0892429a814c69d053640a2a75c09501751c0e2678702a5c30a6ca75810f204a4b8415f54eb85364d3c0ef8083043204ac15f53558cce4d52a74c5650c6d539e1179064a9cb032c1f951bd89be46f2a71c6a316f5538613a864ca9bf17a43478534a9bb0e7c921908ea9b715cc96f83eaa9b31a2c3478c8ea9af17dc8a6866720194d1e30285e107d615cc9a354d597c2059c51f47018e021bfc2e086670e2d534e1cf94c2a087184c1148309101e1e4c3f2904305d51dd613c82250eea091a9c0d3810c6d4e1605d8097270953463bd884ca25710cc89554cf83820c6a63cc57318f14cf6283933c894b051c25251f986e647e23a5c1450e95477635391dca0f30e7c83c54b3829a52caa54c385295148ee348923aa25f041c8975401827a50027ecc6a31fb1503e048940ea833052499d52cf8bfa4b3a87ac44721e947b634991ec86930e3c1a45409828a5022a08c0db2821502e0a0940a8167036c05952e981aa4ba21fcc37707f14cd60a09334a6f313849bc51e789ca479a901c6b12405478e35291e2a4471ad491154158a0e50529f2c39128314ed61d493b4a69b17849a653c782ea4f92411c60d10454dee2fa937aa5ab085c0ef4f1f81b63c7a947c0e725a9202e2f1928e8efb04ec405428181b20a049e3877ca99b055c97840538086014a02ac38700a94f3e07493cea9970e4469f520d870e4832838c1cd20e10b161c382c4a0bf00fc82f54c98c52033c13953f5853e4fd2a63c6af0e2953162ca8344a987059c26454c18f2e0ba2a5fc43d0e15488e2769222a97b0e6426147e7843a1f9aa5dc3970c86087c2d542b782b20ada1a3c34728e60d2aa5cc38101ce1c8aa5bc0f501791c0e2ff8702a96b0e241f1836c856f0adca1054b38d820b32a58c087010a07bc0158136a95f01140a0872ea4f349e40ef54ad8d2e150204ec0ed01a2027404f42678462099c04f54ab8c520fd2a54c20d294f053439754a5a8a604aaa51c0f3228952862e885db07f5527e39b9066a93b03d41e292eca67b0f8c235933d0981005e0ad801702550d2602080f50786022401183488eff1dfc3b4549b81de034281ec21f2079526605180a10bb9525e07d821f0c860a42a4ac0f908814fd614e8030a5eb073497a4325864a4fd2a49c3e9292303bc21c535f8bde4d7aa47c6b7229948e63749238a91b0a7414f90c0a9170e741da5093a12618eaa44c6952389205e24286b3102e120aa43c38906d1516696b810728b14c7e39d874f01860024096427181024c7a134c2710ba209a2a42c5250c06204261bc4e709da30daa41c29b06024062a40c2fb142514e642487ff0a7113f680a84fca2230a2488851f381e245127f1c6ad092647ca7ecc68924253a467488fe307b63f62a3fc0b7079551f61a985670fa951ee1a985690fa94be609d92f8a8f343943ee84a6a8ef0d1ca23832707e14bee2fa8540823b047497d54758116035405854738bfa1502a38c323287d51be0e481e4a8db00e41bd90e4802f007c00b815b072a) (ReplayFast.packedGroup 6 0x441e2f7865b0ca246a48cd453f8bea164ca17917d0a7e191488386daa87b0e5ca1e5695873e429ab49c605214d5a4631291008f971f2c229568f8be602b483c485189de2142b46c4070bc613dc87c86ecad17186488056898742184485356878d461c22b42c8411ffa435ab41c4d507995a061ca83f2acff1c94379567d819e0fd2b3dc21103a6096c0f748438d1a178c4218830a6371d4c3b7931aacf3022c06056778d2a1beab3acf811d6a11447bc56738e9204a2b38d06906722002b37c0f307955526aa48840a9a742cca6956618bf259821a0c3a90681573629395ccab5b1a44ad6556d86fe55b2a92c17f2a4952ce10694b2a81f0364a07541982ee5062ac3c5f52b0d4a2e349928a8a9f1aa42a755838bf2560a834c69320d1536634994d8acdb4144044804b07e5556e2b285690ab633329b1d3632ab559ae2b48cc29d8f3b1c7995669826e009408a80d10345599e1ca8438a0071c6480186672ccb17048065663885a0f4c1e593170752513c9cd46658a46089c3325661885a192a2ddc7e30fd220b488185bb05d1597e20f83f0ac970214b25565d8c4e4402b2dc217063d596634e91c4acaf14a430b950d0c91595685290e8a6c31a749b056538092011423156518f921ff4ab4564f8bf655ca81ac0cf206959362f0937f8ae64e1c9bf9646ac9701f421d56498fde13dab23c607080e18d2b22c5fb2525590e1988565238d562e35b958aac17582c32656418f3a1d34092563f89be434a172c22905c91f862f287e0aa73181c2039538ac3f1ae4b0f563d8cbe466ab1dc4070c7558e620685e50c7558de60a935d191558d63028634aa4f1844a9355878c2e561a96dc83510661c947fe92daac670ff427b4a578282295a205c40b07b958c63098229101d1bfe34e86feac5f13ac9c6562d844e179c40753878d164e1a9abc42526ad474e8e9870aab2f565cb0d562b8742530ab14c49709ed589e0e09012ac4b0a248b756238b6a132ab0bc42d2c2d58862b68822ac3f0d9424655e78c36579ab0ec40709ed586e308870aac27184cb0956199d7e3ac40bb81831d524bb470856178bf25722b0ac17d1c51584e3088b0eac2318dc31a94b90d85583e216864cac1b1384b05960d085a12bc26c8518ac1b0a34895960b89c24de428e84ab22255826216851aac0f0a24a67527f89ba49fab02c5d904dd580e2fe90a300620d0c1e655698d1a55a2b00c22504f254aaab0c7fd0d1a148cab054e1874e5382affc3070d3a4a4c81386feaac3558441655fda56a2b22afdc6170d72160c2ad55f7a10a423aae1c6172b854d2e346833926950d8e1b18562836706ccafb9029172d57de0d9868d06020a6c54482ef2bee49c2a99c68d2a6557e62e0931707aa0e3c21f55f790824314ac25061843a4182afac07d05214d3e14d82c3021e4d3a1a0c42b06820f32af9c2d305a2444c04484310c9557c61af832eabd70134025819c8e03130c24441b3836657ac5cc83072526409c38055ef892646e2af5cb412bd62e4c5008167251a42cc42c95d4abdb4f7c24255eb8366576e2fb9292ab335664aea55938f5250fa990c4eb019e4c82a42c39d0c6a48541ee4b9180fe03248ef41b38d1a564c5a081b3172e57ac5c985e30dda211c42087fd218a576c5c8856d290a20c45b191a3170157ae38d9109291e2e445c084ef16c647761d091dc83672e5c9418b98836306c403081b2abd356b452955e7883e437a990c62925320d9481a94a107e60e9c137839705124c82af2c1332979578e8a395e184d208548ef55df82a604daae1c5f52b8557761cb8438aac31a342b99560a69715cc9a5934cabb7111c912861f0d6a56ac88f8c36abb3089ca93c39d2a4d575e30895990e15475e34691d6abab1a8c86b55d3a0ea574621e909aab9f181484d552f8bda1ccaa4cd49902e116e638488550b72214aa78c41f29e1404617c82270bce54ba1f5d01107d5573629485a11bf555a62229568ab970254a2554e18c36107cab7805507990eee05683390bda1ffc3da877720d20eeca95856507fa5382ae4c28921a9436622a90d90989571e2b985230d461a3442b88550ffe1ff4ab0882cab8b176c13755c38b06191aab2c3a12ac9570606781a4ab7f449409855bd841a439aaddc5f10c263f62adcc5f520414b6e96d86ecab6f0d0c19755b58c221c222a7c60b0a9d56ce18492bcab6356ac3f155afa18a458a87dd0fb0de132be2b98caeab5b0bf437855ab8d4e124c22287d30ffa117c90a8830a3bb0d4c8ee55a98bc2203aad3c5f70df556963a080c0ab4700fc01e82c2ab430d9435c862123fd567e85090ccab3b033c134537d8bd60ce41cf86190bee43343f287ff0f6a41a42b2937caa6b0ce4a9a559b9daa3fbc2288fd0ab3310f48b145b9905a42942dc556f883e55bca985597887a447aacac1a50342026c068559389aa3f12ac8cfab1f46114475f558f8722130aaa4c52507425522865c6e70c4e432aac6cf351daa05fc727558b89da1c62ac4d1a922c513360b384cca9db107ca7655878b061922a98c5f9083e54c261bc4ef186d56160b1928cab07107c1d383d0869f0e3c1a74bf3a11e2fca961c10102764b0aabed57d150d56062778844aaff5264a9f4e17830a385a565cacb0ad22b3aabed1b114e540b6203902d22c554eea5e83992a7555ee1c8834eaaf3)) (q (ReplayFast.packedGroup 6 0xcf434395d50bc215cc6488c8110ae214c0a687ff0e4a14d4102844f101a15cc84796370569113e24c81b2866708ec19e869d0d0e13cc0e08c112baa178430285731922320442b8853029a1ffc40690a5269a14d431a86370072081461882b52b8e41a4199844f0396252426284c729720e94085871e856b18142f08573101a18d431b80e70ffe4d341be8039182a260cb4a82b4986308ec8f0833c982308ec351833d250e4e6c608908d215e53743848c3102c6404c66c539ba50608ea943c23b0d460cf434e866d0cce322c61391ed240e567c2478ca70c161844270928709054b462f6883ea58f10645b652b58c2e4e6a945c847211d2bce308861315e5480617c8a92a3c357dcaea51dd8e4a423a81cc2ff05f6284266cc6050c262c5a65bd25313d9324635195d525a24e1a644c579222d30a634e8b7c877315e4b54423b99120cf411d83b91852423c42090c518bb059c84f4c2998523364644833d211e2104862866f2b0930a634c8b4896f713acac94b598c2647822bfc6ab14950ee634c8a08873717a49a0423b99121a64b4b8c91067a17a49a0839b2d2e1a641dc8c290bf2324411d84f30d3a2104862857f0662458c62f841f074e5a0a3e1c491258d15fe34c96970d0e324464488490ffe0cf42f485330aca2104862839b077230a4af3916318bd0ee634c9697192248f4644423bad2e1a6411d83b915ad0eee95a83bb10910ee634c9697047629bc64486992d2e08ec1dc8c2905fe40e21dcc6992d2e08ec56b869904765a5c65b839b0832317c648833d191217a41dc82ff14dd0ee634394e284771a6411d8b9507360ee48ee84198d3e1394a7843b9867a4804644423b8d322dec19e8c8918ba2d64a938c890ffe0cf49459069040e0ce43da85e9073618ac291823b2d420ee42da96a287731ed440783b50772182c1c180e10afe1f0c20c56a3867a32242f48523106d549e34c8a9084771ed41ce823b2a4d5a862de823a87770bfc1dd48438382210a5acc69916b140e619e8c890bd21a64b4b8c910d0e1bbc42487b507360ce456b83bb015a40e2b4ec2292ac95a5e1cd96418cce4532a71d1d122c5311e2228c46a45f111c19c8456988f124422947a1873e111c2f583390a465a5c86691ed0fca1f8c3ff87b5101e1f2483483b9076a182c22b8207070603840a387a090030ce4400928a85630ac418d439b8d322eb4644833d188e423c1cd8848988f311c34c8c89067a423c4208ffd29c6435a1cdcc89067a17a43439589101a59048ee83fd1912311c34c833d211e2104862900107364864354962f174e2e24275922eac83311c34c8c890c0a4864354833d0bd21a1cac4962f0c6a15948ee8b8925322e9ab17c6ab24314b7e3549218a3c30c2438751dd8d322daa89ed0ad16d542d684091629fcb18143874cd98d322dea66ac5e92b11323e203934121f2408a644c69d0d322eca63cc0fb087531ce89e906898d312447c04c5d9092423a62bc5e9272d311e19e85230d321a743338c4719b2323c66a95810bc2317430383a122c61f9440782232452300c1138ad4988f0cf434f86990d0e199c2f490b52b025a646238c89186631cc8479397109211244068c692c8e488c63c4c478d320cf433395811fca17a43438447188e4e5c62b4c47888e199cb4c9581067a17a434c8687211e2124423884110961ffc40687c9218a1c9c8ee8c4725be13b49468c3f0922478481184552abe0394081906b828641aa96fc33d0d321a7434386670e3a48942e085cf0c02314c2b385330c6a0cc41fe9682a3bb0cf422385e90d0e4e5a7f2c6672d321a7426886672b025a6421b86990d0e47746448c13186610047f291ab09da31a28eec33d0d3247f48669163181942d634c8bb4957b0a4418e4843ad4642d219ec6990d3e2e7c19e869f16e9138e3339046867b5a848ee8843244a0cf40d9884309c6137c8ee861f25be1a7c34384472bca30e455e9396abcb1a1c33391f12b5616c442386ecab5b178c9a05593a53258bcaf2961e867b111c24c92df0d0e43f4ac9884710821f248628455067a05cc94655938d3e4b7c24c90fd088e1a1c94b910d0fc61f2422a818114050cf622391cd221a4a3486684c50fde211c1d184f70f92114c22a837b0206050cb20833c909f546483b91fa90871a7c5d1454f8c2608a418482fd109e56b2126c049008e153a0f1c60f0d4a149422385e30ada5a74b4f86ed25c6210c02381e3093a2124423824d10122034ab2880f0f921ff42a5863507465554ac99610ad4f00d401c8458a3bb477496f869f2d4e4a0c65f56a78d4a48645d151dd8d3e199cb5381b323325ab438e84df23b95ab6b5696a70366137c33391990d3e4772b56c69f0d3218642d08b9d17365aae2b68ff8ad5313e427b814901ca500ab53d6a70d3e199c8a68b9cad4f126496f869f0d0e5a7c5cd56a586020bba922c301248947765cd8b6523ba2e0ab51c2b12c495a8694192deac1b0c04b06831aad3f1a942f1856d23115a762f1854d0fee1bb2ad8d5b122c55616180958505dd5a6e3c482c8a97f52fc83a569989ce1c6296fc69d0d3e2e82640c6a325be575263ec6070c122c4263dcc7b191215a46404c7998f231f2662c56d0ace331229fc6970a7d08ee11d83b88a7f1864357853e8f431e842bf5697a19a4dc494551a987160daa8bec6b30dbd) (ReplayFast.packedGroup 6 0x210486292732b0213b461790eb18c5078e33184c6802330a411d849d067a1a1c0088b15056a2aca008cc29067a423c343833d04760044614849d03c615cc0038667108e1ff415882e3160a0ccc42242e3856a2aa48d18ab083c715cc2f481e305c6591a0f1c5e90a462f7458a81e31471127600386672d311066271800686672c4c2748b0480234914003c011000e2dfa171d1dd103d0ac6353904485330e341b442378a464b420e5c535046e18da0d5c4d51fe9042e3529392812f025c8c74011867a0ccc38f85e90476042c0d9934110921ffca6f8687089e211c3fe86cb0f921b0c32d8455028a14cc19b820510625a9c834884b0e4e0044003869f05921e240d58b6f16ba2e3427594f08357242c50690e5081206ac27f410b800e1a745db80110216106419e85e9000e148c343884303962d345778b6f141a078e1d086150de9072e0038909121a0ac2085c33d0bd20ccc003868716ba283463982ff1529015e18083188023001c5d8871f067a1efc19e871f25160cf438f908f0d0e0cf4199871f0bd21e9c29a823b269a00e42ad869900ae001c29188491082431435f95610d8a072c00886990ab60cf411d871f00ae17a419980070a461a1c4858b5d02162dbc93f95151756078c577410b8d861274406860707425484b08880f02160b8c14c46bf909220343528bab16ba49fc5b78607074218dc407823715291a662ad833d0e3e17a4199800704761a64343866d0366113c9a088492d3e2034b238bab16f62dba2adc55b000e2e322adc0070d3a2edc19e823b06661efc4184333800e1a1c19e823b0e3e156c35f833329ba1a1c19e823b000e1c7c2ad86bf066648f429185e9073e423c424874b0cde058c4a48be502ce29123a5c33d0ab61a1c11d80070e3e1afc199923d0aca30d494c91ab18d91afe2bc85690aee30944e189c1190e0ce422385e923f6213c42488472a6a1ffc3da87c90d7e4d7c955922f08a6042c070814723150eee11283ba8cd3191432380fb0871156e19e871f0bd208ec2b485730aca001c29186670f9a156c5d28c8d196a0e6c424884710821f4c862916312ba316caad929906a24b74654455b867a08ec2b4800717561a7c33385650c2e156c02a833d0e3e17a4003866916fe4d0442090c522c61d2c5b747cd8aca1f3495a800704760cf42b98bb092bb18843118c5b16660e8441f8ad2929353bc55c883f16311f3638f833d047615a40038c8723fa1f348b18c548f9b0cf411d8569000e15cc20c8ccc8f031a9c8fb474b8bf2107cb2b95828e3f001c34e8bb68667001c5ae833d0d0e199c19985e90e3e488cac08c0f273e302238fc333067a17a430f823b0d0e489427684ef2b125794605400589320e6c42387c92d4e212c39387fd10921ffc2f4907d0a66537c365865b066e081422a96a9000a1d2a15ac5730c1209e4971424d85ee0bba0ecc33923f61f3491d4067815a59c202fcb612a2a2d4a02bd547227647ea003c2b5000e257411d824d0d460cf4343908f201221047fe95d50e121844309805719b2494ca6a909e80af1064b0b8b04800f08ec12686a3067a001c308871e800f08ec126833d23c2093419e908f04761a8c12688411ffa1c2430985b70e1a212c39388470ffa21243bb87ff12ba0ad41d8833d0d0e015c22d8983000e49ba02bd0f712ba1a64336894916ee2dec5b840078022001c033805700be1284b5440118af20814a6f40078bd20b243c187850f121e2c3c0876b0f321f04185899d0d86537c299849f006e0cec00380110e5a076417d89bf09f6038c06e8246937f039c0708246933b15dc36084f709f2039420b495d84764a0c12647f98ae632023dfd1dd106909361268c28856307042fc866f06025a94914823504660ac418c816d2946174401893b52be5093661386870d3a0cf411d82b5076230444e384f3088e1a8c34f8667182a1fe43e3881d106655544e488310d86126c24e8c312baa178430286350c6e215c29a820301ce202420a87bf0e5e09344ae89bf24fe2672618c69d175d27262b98cc118b2188493f9515194e2cc4ad5861310aa426a4e3c4470d4606cc2278c91182a27244e387c70fda20cc22a8453234213e483e833701ca050c6444c279822111c15a83b104761a8c19e869d0d0e19a431585f9184e06cc22784d5182a1f1c3f688332aaa115422991a109f258cc83e8331066e03940a183cb0aca15a42bc9657137e445a613c2b50d3a4b1a60ad0c524353046308823b0d4642848b142b183820ac48b74705a2c610f621e95b4856b304411d9283056a1c14421869d15da304460a823b067a1a749038b5a982b304415a8705038208ec19e869d182a2d2c48189052c1a2e2a60ac6130d46148c1848b5b17161c2c2f588570ffe58c48eb9069073a2ea42b2929916d9304615a8705108608ec351833d0d3a2df457086130e3f57dc3844705867a1a6434e866d0e3e1c145be908f10823ff487b894916f62dda382c71f056a304411d869d18ea31ac24b8c150d3212e435187050d0e199c2688fed233a0e7c27887e3214e186c3e987fd0c164b7436192151909304638f868727462dc24c1d3a118c5252611d86a30e1218445af471f84761a8c90c823b089e0cf48f683338d3a2d6a15ac23b067a1a7419982b50e3e113c4a491ed184d25269cd871f96f20ad634e83330476)))) (q (q (q (ReplayFast.packedGroup 6 0xbe453851d781e64686a1180b69a2f345c566518b87322b3288ad11502fe05d468c51858442404a566c21f0e3d2766293852913b22b328afd15f0ddd45862e585c3061a192a4dcc5cb0b8626e26dbc5270a5208848b04ceb99d636dc1d98dbaa2c30e4c2d34c738bd231ca72fce5f1a59457e8f591e2a27708540f85115a2c2346a6b9c205041235ca877c5290a5a0a3414481f09b1319cc33586dc9ae335c42988d8893b32b5c2b48ad0938b27142b489d8a1c7540466450e18c06181c62a50df9b02368c11f8cfca1a708547ff4cd18a4e14a4040807f0b490a66294852b0531331e2948cc70ae6159c6684cc78a4e14a4a7f8cc6a1a318cc6d150a18a4e14b496a509f8ad2573284ec6dd073245b2841c115213941f633985270a5219ac2d0821520971b74822c3990b4940be1ca843ea0270e5c38f500f895a4a9a804c5c90ba2191a7f6c0051dfb568c8c24e1989be1c6266cc3970a3933063518704994f0e5488a4c898bc642b2643c1b3172932160c78ff498eb131c83b9296984b3cd47f784f51fcd24960d98968922f1594a394915889e1b1a489c1bd2a9924462f786890ada4e3c8d9490f8b3a167c04444598cce19b44e44443922a110c48b845900da01440258073121e522434a8913122230a448ec43b0a1a569a489c69507e61434489490f80de01cc48784be92271bec2e09432921f2494221891708b2244c4878c751221243e61289150886245c22c80510096123c1f9915f18d61434491890f23ea4d2c48e4c75924a309463a8705125d31d6492807100e62decb1f8b450b525aac491491598ea012c02884590886245c48a8c6b1852244263ac443122e143422c8ff498d710741f94915922a249a618c6892d3d245648a8923121e110c48b845900da01440258073186224441f9850d1fe930c61ec840108763fa248ac443122e11646188915125d30c6487804b00a21164221891722be42bc4884c299fd23f7c1ed8e96922b012c028915f12222dec8698b4521a22452221c4f300e601bc25d84590886249c37284f3003a012c0268c29139219b433f953f034d30a60378073184f1acc26144439852243c22c80510096123c221891107e60e9c1fe83fb09ee189431087ed184e24ba221c4f308b2014424783a1088613dc2038923186224bc30890a7215a24542f4891d2bf62d143549219122530c60378073298e130a221c3a100a201343f787ed214a3ff488f90e9203a110c48a892f0d6e1232614c45900a2012c2478c3107e624441ff8c289863123c1fe8c29ac924294392919b0caa46ca613d38316893046039806f09752dde30d805100960e9c877445988b224445bb806f00e613ac25d47df8b0a2d1222cc7df124e11643488912981313dc3f7886da14a43aa3efc6e51812304434b852716ee245c0378073091e12ec489846d08ce1f7c34b84071246164c36d82a5208111666088c0916ee245c247886d2d1a248c85c8331122656bc3e387ed1082116427c81810de130465bb8c10984b1a8c352892f16f62d1260ac6112d0d302648e8c09124e1a3c66a8912982301bc03984c298132ddcaff4b7b8c3e1ad4aae4b7796ee13944884b7789ce1384497968912292c661d090a6962b1624ab34ab3807e50aa554c21303dd272602680510919271e4aa89530061270e22e8efa93830144a34499d81e603ec996498385365a924aec65f2ac9252617d82270612213e30986be908b0e2421d4843843a0a42416c1632ba5206e2f882ff0ddd1f36112900e8f270e8487591a707c10b963c9865705c91f06224951e8f7f0e241b544ff8d5a13fa066c3af019a0fea3c8c5232b511d2e82582e88e67197c32986590cc21e4238fc5290a4e169a365d0e3036d1afe77e86bf0cae4b9235fc70b0ca23bf234fc5e30ddd1a7617d85f1044e1e5442581670dde195c17446998a46089ca9746878a4617ac1ce87328aef001497a81ef04260af22adc21b03bd0a86150823305e914ce7fe90c50892588c84d44ff8c1a420a274c4491059127630c881a8833025401844178cc6196c184902f1c310ee60d0809b03490e6e002803f007a0b0219ec0050536568c9d342e3800a0af415b82c28477117c870801186ae1d6409640078c1a51ea002c0070cce453411d80112d3206cc00295810d4e124c19e869f0d3a1a1c171839b106a42941dc85e126fe2db21dcd16318b10e6e353849310624e1c6608c59066f187cad842e3888a1a9c24985e907362124423884b0ffe1f243e987fd0e4e0cdcb53965310620ee4a844005867a08ec008849d03660b8c1cd8841218a211c343916300090b8e11d8011093a113c0d982e3000e0cf434e866708322db48a69223175e105cb2644e3874e597a20cc2e32346001a20bc6a517510b8e1718b870832105c11d833d0d0e0ad454344198d3a2e2a20bc41915c6001c008833d2346138c1cd8841218a105a271c0070d3a199c8238aec882f458c56f4337866e15dc29943338c32437a002c499088e1f24229833708aa47b484790fd239a21040a187ef218a468494680e52abe040c09287490f82105c2b9800480230b8c0088b7885c75904003401185c60044614823b067a15cc2f480070d0e199c9ca84e306662dc2271cc2904760b8c19e85730bd2423c424880d2c8e2d7a199c4e924e50b8e0088c29067a12740038667211e) (ReplayFast.packedGroup 6 0x5fc6e78df1131a03749f98d7d187237426bec08d0066149c29593070e7237a40584d0f814a0374019916d1b9e37c44c685270a5634fc1a68055010a0ec497893f3011a05d405887391a1e4c1c6e984f51ba1343e6be820d27e102d639b80b4998f02c4a3a808d1a1e331c6a74dbf99ca0acc6744d7d841a081c6d482b31af9349e6a881731a4d1dfe6a881771b7d09fe0db877f04fd362e02480471b1545b60a581491b553ffe0fc8fff1afd445e07293ee9a8337ac6a08dd6a22b041c52b4de987620d32052c0a51ade37a468a50d18a0a37da6f4c1951bed30ee02591128ad7191464140a58ad602946e78d3f071e14a41ec82c50a56149ca278c3b299619cc335928b0db2262261dcde307b6375a515cd87132102962b580a51b9e49cc6e785270a56513c05f85cb0ba637a41fa8dd70b96149c2e18529145a30ec5154de98b96174c2e18529058a0fdc533864522fe320a052cdcf014a49cc6f246798a4e14ac1a68ddf07620f24a3a8cee823f149c294811e8c930ddca53411f8c8645b2052c3510ad602fc2e585d307fa0fd40528dcf06a2149c295944f0a5228b42938a2b0b96170c6b68db90ace28bc6758648814b373c93a8dcf0ad6174c1a885cb017e0ff41fa80a52996063c339867f0906062c42e8a26814b373c1a885d30b9602fc1fe83f510e6010405290d10ce602fc33f866b10e61a040208679023e149c295944f299628940c98483144e37a424986d9146143461a886730cfe149c29594cb021a1224513885d21a214141a68a2514520ec424892e919e143466f3845d1a753cb617d86ee88af111422b4c3b8ace1914517456b9b9e445c2b58c3b1ad2314e293852b27a530ee6a28043017e19cc2e585d30a4e14ac3358ce30066445406a817d299635a46b08d67131a30e41578f2d1aca0fd46b1834d289e357c36f83db076235b40a686c118a515ae88b8dcf0a4e14ac9438df12996263461c856b1876513c94590d11b8605f467e50d18ce619ac15783110dba354e74c8bad1a5f37ec8688de49877373c05f8df1187215ac61d85d3131a172c1fa86731a5e141493f4d2f9a5205e467b4c3b9872532c339867f0906064c2444c398a4e01522b5cce101aa00cc6e78df1131a353402180bf0b96174c1fa8d4b07b615ac69f8dcf008219cc33f86810cf219ac039811f0326354a2b5cd4b131a3534a658d4f070219cc33f85270a5214ac1a6944f27be0ec46aa84891a5e050422e8c390ad630ea945c5cb0b861912943cdcf24eb03c493a8df0a4ff1c5c2785275879202f2566c5cb0a4e170c29485a1159a192a88bd1171bed49ce1c78d3ea22f063c6b74c538a4e14a46298c4d0ad7159c2b59116a4df043c69f8085025502be97380aea48b19cc33f923b809a0144244521b809649d26c4c30f1b11485612a8280a3fb0e549f151fb82b647de1ca84c0a3c7170c8f151eb816e0f428f1c66b0df5478607a83c50179331e0258cc68f7f14a429587bea3bb128c22784a6883314b4295803b0831097e108825f1ffd44fe293852d0ab543be2f5936ea13b040c84e50d38126463a84ec143024941f60ff81e4a02709cc675826e9667172c2e190ef1666434c3234b339666170c8a395c9042a404a599c6730cd636dc5994dcd8ce619ac83e86da9b9715a42b38bac96672ccc36d4d938aca1b6a597c04b009e09ca1a4c3490a43170c9494349965e242448683490d0219ac6e58d9321420a3c1608dcd060214845a64dcd8ce619ac36d86dd02b6243a290cdcd15de2cbc6e590a106921a0433582c1176e364c146828f06220bdc2938ba30d1e17a42908bb5213a190c566839913322e6428e84e50dde2dbc84fd69d109142762e585c30c8a005c74c4dcd965e0a246c9cb2f069235dc6c94b2f8a5214b46e681f7165e2bba6e6c3490ce6172c2ea85c30cd609ac59986db0c8e364a6e5c3490ce61a04293852d0cd6373436d821f1b953736335852706921a042968d93051a372e0ef82bc9b2714a45d585271746427c5da4d778ce6149c294866b213a1b6a675c5290a5a08440f94cc7807a14b4295809b021e00c2599c5290a5a08540f94b298ec606b24ecc5270a5a19ac96a82bc938b172c2ea826a869333ac6fd8ceb0b96170c59483490c8e2ec21a4c21d13b20d240b08ceb0b961a0429385c30a5219ac16a95a31b9a19141478395222627144db4b2985aa331a4eccceb1bf636dc4ec830d19d626e45948b2f9b2635dc6e54b298a4e14a45978b330ace2ca21a4cceb0ce619ac36c8349227d27662e585d5061a09aa1a4c52d0a4e33ac2e185cb0c8e0a340ef89b90cd6191433986d91b0237ec4ec8dc3048633f45d182d3069235e289fcdcd1bf536366c68dd09b7336e46b14dcd998e149c2948bad2cd633326ddcdbb070a0e0c6ed4dbba5a637aa4c6c5270a5626326c6cde30a9236326dccd5b0a9235b26c3cd871bf514e62f4868f0a72423a6dbc5290a5a4ef26bdcdcd0a6235ea6c3cd930a9237626bccdfb1b9e14c46c04c738d2631ca6bbc2511b4533ae16a85290a4e168411090130b4e4584aed8399071a0dc43158db70a5a07cc2e585d50d02170c325855b062626641768ceb1a13342456c89eb05fa2a92684d1dd180e0bfc50c4ceb9af235846de8dbb1aee361c6dc814b01ca011c0fd806b227e1f141ed841b1a124ce467551dd85f6)) (q (ReplayFast.packedGroup 6 0x14b4295921a80c333f403080df01aa341c1a68d5d032a3672030c7eb19fa03541a6806104be0c4c68040618fd6128c08f84870ece1efc1a6806100ca018c00089c50626359c6ad8db91ac60c8c22e835928ba1eb400781e6938b1fac1a683131a611fae251848719d619cc08f866b0dbe1d9c3df90a11d32149c2948b9f174e2e243f58d408ecf19cc33f876709112636340866b0581128e2518cfc890f33f40708de5090e33f406f80d501a60e543eb815f131a341c0258885183210fc61d8c3900f2005474389c501a130ee339867f262606542464c398b96170c48786469833263467e80df01aa341c1f48d9c931b1f5c2438cfd01aa26344428d14931b0c4c4c6811f19d630e460c8d131a1615246824c398d020e6a4c6c11f072a14a4189898d11e23066025811f02be0e54339867f0cd6448436d9313091a30ec1f4930e931b000429385291a2623cc5cd88f10a62448410b8d028faf0d346b7448799fa0d3424384a30a2614346b444a381c23792243ccfd01c219cc33f84a30912121c26e87711bc9128e67e834d131a30e43eb8c19094634c42888d3a9833359c2888de68faf000419885d30b860f542888d6e894713cc06f80d5069a018403280010a4e14a46298d011aba358c08f825f064611746dc83591832326c3d483390fae128a629c5111be130e667e80e1069a35946ef85051bc1263667e80d501c214a429587bf06de34341f78de08ecf0e2482c434d80ca000406e80d7069a1d9c9ea8cdb023e097c67c8ce7110a33b41918549131a337c6508ce1020e30e462983590eb24efa629c88519da116c22e8cf719e2141c1ca815b097530e63b380dd131a337c03293d501ae336c1a6825f19ce047c67c888519da152461c80010646012c06986810cd63374629845d19e20e543f390a1058132860cc8cf698a7516c3be4c398002149c294803f134614c4672498d8ece037406b8cdb033633da3b3c0d70ece3452442c3e50ee11fae00083311af615246b847718a5214aca434767a1a60d3208fc397023d15f6191835489531dc4096434d81c6368a000cdcf299600020dbc37521c904961bc90e48003373c293852b289e0002052c5270a5a360c96a8d7e800300040fc81250a4e14b40ef8db71afd00060928dcf1be226346dd80a50a4e14ac0008ddb036e4f4c0ac8cf125e2353ca3393df1a7106de000917f1ba612a40528dcf1be226346ed80e51bd6149c29593eb1a4a00d49838767069a0f240db8cf08953373c6f8898d014a06a44cc40019b9e37c44c680a50afa029400081251b9e37c44c68dbb22fe1fac254814b0a4e14ac44280350e56448c1a68dcf1be2263405284f5279a052c1d883c919de05fc6be947503323432442c0a5000213d40928dcf1be226346dd917f0fd6052c16385270a564f2c9e98159069a32844428cef076210563959123132d00066e785270a5637a46e78df1131a02942be8df11b9e26346dd812522fe00043f580a502960b1c20a8c39110a33f43959123132e314c69095231a95314e4c68c5302b24bc46ab4c539a4634641ed8cff033234a261ccc531b9d10566f88dcf131a36ec092917f0fd602940a585270a5600d43978767036e4f4c67e41b7814a05fc0db40018fd602940a582c71b9e263402085270a5634fc1a68073010a0f249ea88850e5601ac89187c5082a37446778997194235340bf80b128ea0004686845d210634da4cbc1752881221601a8037006636fc66e47eb9b6e362a33cc1730fd515f6069911727aa024ca2644a99b9e149c02a80a51b9e37c44c68de301ca4f440a58dbb1bae01242548cf9006615f489644a99b9e314c6f841259b9e37c4293852b0cf2049425493d319f11fae08193e88953373c6f88679024a19cc33586df014a45b44c68dbb0a4e14ac1a6805507620f246768cf119de33a402486c109ea03945ca84cf0fd64f7c66e8035110a367c25447eb99da012467886730cfe122466f845d132e51e233cc5270a5a07e433c820d040e077c6ba467983f214a42968db303fe07cc6c841258cf202948b68dcf1be226346dd81250afa029406e80331b9e149c02a94651bad15f60528dcf02fe05d4695926f1aa904960528dcf024a15f40bf81751a3a49bc6a3457d9b9e37c44c681250cf2029406e803322da36ec61c94651b4d049633c80a501ba00cc339866b0dbe45b46e78df1131a36ec293852b024a15f46928d3f069a015404283b11ba64bc49838d4f0e7205d4663457d814a03740198dcf0a4e1b044428175030601545ca898d0a4e14ac69f834d010a0ec42678ca10952012469a93df1a4112a6293852900d612a43e287eb083610543178d8d0afa333ca6c95889b1b3314687c69129c5328669192f11a99221636088850149049633c80a501ba00cc339866b0dbe45b46e78df1131a36ec0bf8c39024a1b04442c885225904960928dd28cf302948b68dcf1be226346dd852727a2343c9e586791b56049402a8dd2824b0834052817f01ba00cc6e78049260e1ce4019872b0e8e149c295834d076202c400481248cf302946e78df1131a4f4468793cb02fe4f3406e80330ce619ac36f916d1b76010433f852909ea36a4360820d1afa45fc6e88049260e1cac39c874724e6124433c8d3f1a1a01cc04390831d0e12246c68ca0a4e74be40cb8d36a2ff30e46e74d7d814a) (ReplayFast.packedGroup 6 0x459c2d58015291230e41dd8075003601e403d803b130e24dc4bc86af233221bc4a7843b12ea0da42d284010ace403c7e9835312c900ee2d5801529120eec001807500f2218c465894b139e2234459829104f200ea431c5ab002a522434a8c39000601e403d86af233221bc2d286d9091e21dc43191ed117921de8f6893090c70054357886f0c2a218a437d1990006006400d807b0c3e3352431c447002a1abc2d594890d2a30e403c807b0b4a1b64807848f23da250c49c947d127d16ae00a8c39077601dc03a807900f626dc033c6af2d3100566748c39000601dc03a807900f60054463886300ce16ac4379659117921be0018067118a23042b985e1007a0104a879671067205e4762406780060eec465868b123e22f49be88c0802b0eec00a89d700ce247c4a3897f0d264df2033c01511062eb44bf807900f630e42d5800300ea00fc0208291115e09e401d8947099e3e147ba85311e7100ee01d80411249005646f80152bb60eec4468c39007a00ec020807900f616ac4e7857326b632847628e45030a0c1c7d040159872000c03a803d007601e403d96592bb616ac1488015162a0ce42b988a110de09e41838eb31c6606147b5401580ea000c03c95db052201ec61c85ab2cb2019c0018075002a006402080792346137c068922503e226ec7ac8f7704a63a12033c44700ce220443795ef10ed019e03d8077097e339c24989931272228c2f0857300cd339e03c807b187216ac0208fcf19ce26ee2b985691375339e0018019003601ec9b9861f0d6a335691284df06ce47fa650c3bb12960ce44c34b1592f20ce44a149a9874242d2266c3090452133248fc4cf22c90eee4d48b1511a6184c1dd803d007e0c1c15d82c7123e1a8c47b8ca111321a2c2f0857304f24e0248fc9a9123e23f22a1c03f008255cc2a185df29d12c56aed89a98776240a472c6890d2225fa1ddc2410775234e00188b48777000c45a88cf0776178c35f886985fa21a235fc3090d7d213e35592128f1b185c58a46bf8452213a2a2c2fb0d7d0eee46f88f70a8a1bac3c685f9008242e43488003116a23ac4698899077621a22a2d28311f9090601e803f000a0c0481240038482151468288df00062394b17928111c1254e86b893da10a4d122a2c93d007601042a289532b0623da4a9c545127a000c68288df048258bc90c923d1a221aa44a190ff127d151668284f30dd601d403d895309a226a421c85451fcd26a64a98d0511be48f44984545927a341446f869107fe33542a24953927a341446f8691076215142f489a92b12254a4d4cd050dd6341c120493d9a0a13cc37580750076010403d862b127a10fc686807500f618ac279893d087e341446f95ad10961c9c2f186eb008213444d48ce7081a3f2c22884f69353237c68286912b1224c249ec0031a0a237cad68849101a178c30284f3127a344c2b289a90c69344e49e80031a0a237cad688411ffa573c87b8d11253248f449f4d119a0a237c91e8938927b000c68288df2b5a212440685e30c0a13cc375803b00820e9c067893d07fa18ec13a815109aa0f5249ec3a70006341446f95ad10823ff486384eb1279343626a83ca9353239420688d2927b573c4704545848224f44d489430d2e151249ecd050dd6090402090b90f1a17e449e4d078bf21e32682c903123e0902681c0051bf1151601f80410bfa1512680c5f72ced33fe2f990f08f431a4c3d04cf98d1e498267bd0b30d31247e01e803f123d33c6b3f881e99df05d40b98e108483090447e80032506237a676c5e32425090612089028ff33ff460a4241848232840018ced060e1a2c01e803f05761fe4aed88f68ff30b1c3fc4ceda6b6251a120c903194223f444c88df00060ce461c803b008201e403d95db060e16ac47b86050ae61fec72282411f4133a661c88ea99cf00f401d80411c1e3b2c7614ce58c22567a670c0452391337e60a9085249933768058cdba02a3052663c65b21ad323e7fe95d4934715b44d1491f860e247a62bc44918ad25c6224936a8007000c826890892d3178c6474925867202b471740038006242246cce0b1d5a05d475240038006336a003c0cf29425322001c8fd000601dc03d8cc708b612fc663845b003601ec8dd965d221213bc492836b11e2337446c400392fe189c03b807500f201ec8d8904723760664b2e89652212199c2778969092e000c4ba894f089209cc00385c92ae625c266dc8df11fa336c03b807b036646f425f803d007623842498f171da2392c0bc886899b701dc00d807b09e6130c47e8cdb198e116c1b388d919ba44244784cdd89320d4c7ed4cdb89de46ea663d1b111c132864758c39120522a62f485f11151314e3449394815f022c06a80af2cf130ee227969e98731a6cb274c19809e012c2ed85cf04e52e9e191806b0f5e4bcc1aa49c581de0e241f2843a931b00cc02193c88fd7036ca3647d7800a50823dfc13d27851eb689281ac8947321c51c40659f9a0f6c7e4406180ca018499c94b7078a128c03080d3016e00943d687d70a4e14b496a933113191eb60308065296e0f1499c87d70626128e6cc80d91a2101963eb806101a6128ca2986810a4e14b433580650f5a4b5418882bc89471f5c03084a300ca0c4c3d6d3e11a0e036c6cb44a380c2034ca2944878d461a4496d86c483cf0f8c3b840658076))) (q (q (ReplayFast.packedGroup 6 0xc1c17b89010492225a2dbc5e32592573a124c2490b6e089c11288b9209a24a435484bc849317c40198037049106fe35786dc837706ec0df80888bdb208c403918c8a6f182c9b242df81e60a42126c8ef0a6e24042f6824d05bd14e6411845790da201216fc067120d093622b824d11ad098e34b85932c1e53145b984b710dd09362f6853911d22374348826311de182c35485251002111c69087c70f9243147fe8735108e4004946870b052616c40b182df0dde0934490480191de1aa486b88550f921a4469042638b26098a22bc8ef0bda20048c688dd10aa1f2422b4801a5024b7c4b147b38bea1374212914f22b61654440937716e5115e34884568bdb23bc4be853713aa1a4469087c9108e49c44564457807200d422b453991de14dc4808037007214e229bc5370bda59644a245ed8a6e59144d78033006e20044be45378a6e17b429295db2c8a40a445389a710f625bc48c8603111917b6a449645127514dea4485370bd617b444f4537860e24d49cc8033006e00e495588010f6625dc3d38536926b52241839399128224d429b8693236e348229bc0370072159c29b4d238cc60ba2690c4472aa921be16c86e0849321bc1244d1d827e265ca1a90569a33041c0b54ca783ea07dc043802f06d11eee35683530c1a0e8422487bb07b9000e0018ca6921f000c48749c180062702689c0032c1514fe001853e8c9f000c3274d11800659b21b1c00306c53436001960283b7000c0ed4d07800644aa682c003291933c600193f48fcf000c3f34ce9800640f2673c00327553356001939c9943000c8c1428380060a0a63ec0032265200e00188029873000c8854b738006444a58ac00321812ab600190a29533000c8284031800600c2044c003011125fe309897e93c30dcc5d349d795322ab417e89e0847f38fc11f8f40939f2bac1848b48937707d492482150dc126c68d784c69347000c1ca9104932f04fc09647758c121dd20dbc049036d051e0a481468f7f041c3df4649809219224c9c29b1fd90ad634482b4930f17acab5498183662dca4bfc6ab297d25e634895889207186c4814975930200021a3d4cb068d033627580cc8abb10042ae47eb80861faa489c5f11e590a1e1438912882f184c20b49678d1a498a4b2c693245d20062f5880091e31a2c478457d86e615f24a7c1732139252e0fd946e928f035c70349438d6e3862225c44b2be124fe3028c7c92730354b3c43418bf20d0249bc005247d24c60029238857b001415e42c3800a0b0a15fc005057d249600292e08eeb179c3ba491f8bf2598a484c5cf2bf1240e1d3956e91fb17e4a70440b8c0e102a47bc005269d23c635194da91d70e5c99e48e5807247e2470c5e52a9d237e0018399043e4482469c20912cd06de07281b6919f0ecc43b48cb85fa43ea463c06d003a02da380c69500de014402680730cce19b438048c58b82171c1fa48c18cce19b424448bd8d66122245ac14b02921b1a459d0cd26e241a22d1d19d234e168a457c8392b0522a68c795869147056c9f188a30d6612ea451c15b26150b0600282c08657449c8ee40198bf21e348a585290ce245649d280192cf60cac9d948a18b1a455a44cc0932895224e001903e882b000ca1e435580661052006c7410f56030c0068354867f0c8c1b9833e8f370dec01c80e502921caa1a3c15b0722130c25d86d50d9e1b5ca0b82b308960d1a185c12d0f360c2a446c5f302ce089ca944883810201fc2d448818006070c8894135819e18a48f740cd800618a435c83650ac640d406681ed2182460c09a848c90ef03744cb47d782b61f5a434c497270d1e56303880d0f7a1004a42455d873a181c1ee4543a86a04c2297c25504a63d52274ce731cd6094473f43bb8bce089413c824487373afc0bf8e3e848300a40168170828f05d483340c586fa0cea00ac1750029016e0a380e509ea060402d407b800a0a7c1614079828204ba03bc40d08022f3a03ac795220642cc42690cf0995019600180890fce087c36d40418bea164ca56403f8006013489c403d81b60f6c062403b8d224744a7d40198bf2185c215858b0c89005601980dd2839000e1dd89090082006447e800305260e6c00295a3221223c416382f7002a1a3c2f4915e80070054020868f0bd2148c1dd80030076242445a803d0dde211c44c82b511ee4534a4786a109d2238201ec06510d2005201dc8fd0033019400a80410d1e17a41dd8003007a00fc16a914305760a4c17b803b003201d4465401985aa450c33b80190c560104297800500f201ec36d91090b4900661dd80030032232c8b388c4803301e4001801903de001416a91430cee1b6c03b914b11ed01de020852f00f201ec2d2803f007a0b5415d82f722860a4c0328229002a010434785e922ce01d68b8915480cb090446740418482233c01f804100ca4c8c4754065913221dc469801505f6019403a860904f233c48a1867705aa00146c9863680cb005417d88d30006006403c81ef1102207c032807591d617d447b4065800a0eec03b807500f201ec315860904f218dc2a18565136e26c42ae80649103005439288e50ddd21de00a803f0082177c99188a890df1ddc42486f2802b240c00a95fe90c711ac25d45ab9eda38d41218f3a80cb26ec4d1403b800608a41138892802b00541dd8908803701947414015802a) (ReplayFast.packedGroup 6 0x1dae10294010f061e143a7876b27da04b2723c13b22a20b26a1a82c89c8b4954018481584a6060c40a4e21a50a5a1a704c0ad255523660bd817d1c11094e71088d88013094c0044d059fce393c1d98fd099b739dc1ed8f7a981338141ed8e468b57395c1ed8ec8847f08141048f3a847b16ac11e823e957b125c604493583a22822407c5f1044a0e8430a8935101e1f94424911f0caa49c249ac65f0ca64e5a085c29b021627da381c6770cde0c1cb328716866f25f418e410b82160cdc49a86772d324534ac0958b221228244ff8a01092e1c0a49ac6770cde37e219bc10b0cee0cdc8b3871d2d32413416a926507322af238ec4ed24ed0cde33b95810d0619bc19b84ed24461c742e0861910d2418c246839902aa5a6426148698b420e3416293b8866f4534ac089fb141227fc4fe8a07066e3f8c5024337ab020cdc4fd470393f6280450389ff1c8a28122fdc4d71f610a7e16a83188217283418489ed0216281c14f8a012c4a0a94b03429f8bf6282c506830913da0a7c4fc85ef09e642b484690f713f6281499089df13fe0bec49a429f941a0c244f685fb1416042c503861d10d60a7414f86810cfa2ab42fc85dd13be08c417d85f100621bcc4208ffd215a43dc4fd8a05083e033c1b094aa821717ec506810b1416178c302830913da42b485889fb05b6277c25e86a90d56281499089fe8ccb1aac4ff410b941a0c244f6886b0cee19bc0858a0905aa1b7425a8e7e821717ec5058a0d061227b450685e3021627e4a8a90ad13f5042e344860510d61a0c33b90af23665a544fd8849108e27fc27280cd10121ff40858a048bf72834149866f03a2576c1838a09140e1a8c30285fb14021c0c4fe89f92c8a277c34684470bca0e7c3328a028bf72834aed8a0703a2282418489ed0cde17ec2798a0d10d2113c4fe4869abaa2164393886b19b613dc4fd83fd1a0a431a2fdca07141a074450486a32baa21543e487fd1eb227fc4348a030bf655a44fe4f59941a074450486a309d627ec38289fc9eab11248ed90ea9e7f12b485b484381e6210a085c6030ada042a1dac5e5101a1ed41da96430c6910560ae80f908293cb69469077256515161138544929317c44a44ecb881a0e7c31d881f214a58f440940038096000a762c1070702445422784a69d87174c2e583f486af0f6ca08874306ad3ace1e194b69d5b14f482f4ea582be12ea66dccdb2c393a1e04195f4957b40dc25d808302be2af2742c4012d1d3a0e314967c9cff12dc739c28322dd39ae3028d469c8b101c3dd4dbf8c5236fa4c9c99314fd38ce0ea81f29c5f05cc76b4e2b8d521aac5c24e19833a068406784f09c170c245ae4d11a9ca34426f4c0ed011137860568de09bcf393478c81791da537862f2840d26c64d726efc3a70c420fd2316d3b1034e0684075808883a30c1c0e843b7815a179c113839f2a86059c3f287e90f6a1ddc88183b72a5618b48084dd3809e08540444dcf9dae05cc79b4dbf819e477a6ddcfa3069e3e9a469c14911a536ae0b38f109b531aac8e94da78c12181c3018b089b3f063418d4427884e108c0444d9d8b8e1704025805107f5365e20683ff145d364e78e8fb3145305f47284a1d949e28742008a288d9708340a486cb059d363628784ba9afb0b549aa82bb0fae497a0e8c695201a170c37281d105aa4d5415d87d70db9259619c87e50fc61ed43e492ab030a25926bdc5051f6514c612185311515359e04080870521358e79f823d1f1101de03b8bbf080e2ee26aac0cf02a1353e0b893b083a3410416a83170632085c0ef802b03a24cc415f49af85f226ba597c5c90b822cba4c9c9931529353601c8037006638aa6a5cb9916820c245724d4782ce574a69cc1a909f134de3c788529a4b143c2694d2382ce1c3a690d423284a05c2673c087010612ea648d425284605c4af549b18b6213224d7c2270be616fa4d3c53106fe16024c9c30914e51e3e3c790a502ce530c26385bd1a4525f60dc81bd121d25de14e81de92df123c61841c3838a070c4b7890f096a144c327496f838a070c673890f08664eb2173c22906120b9a4b1c4fb21f21bca48ad36d0fc90b8e171800501060864a1082be8f4f077c168965a85df060471442a3854605b417746c58d1a245229ac68b0f4e1ff429a86c503ae0b1c15e49458b7e1984a6049418d5e4534884904b0db524ee04292408443086c11082c0926b17bc9b4919c924324f4ae745838b0656e248cc3e309e10e4e1c98329069524060da9125132d129e0a084a7226a01e2459c493192121ee303840710f51c3e90788ac8ca3194432d89b08e1b0c044c944a9915a1c3438790b3253d002e459921723d900260fe931b0e7e0304004800b095123be0ad944491bb0c5c46bc2170579232e35885850d2e1b6a1f2c38907ca524245cd027201922b627995ff10b24aa4456884b0e1a1c3c32885ad0dda2eca456c8591fca212c45c88cb21861c3438786510b5a1bb44568bae9197216495248b990b21c3c42c884b0b5a22e494e870c9173216485f8ba8915b2e2c87f8b6c8f2f1e5ca9048a7829a500a44fc1671195225e09082c7057d22362fb864a9103407ca1845538aa6413a43dc4f72af218d2437c1bd03720222436c5f30eee1ed4056903a8a8309e42a04807805a04aa05dc0bb017a009494d4801a4b64eda124c30111de)) (q (ReplayFast.packedGroup 6 0x22043be499f9bfe267a716c6b30cda38b4246499fab1a3cd44cf8f86994f1554653502f81de40ba1fbc5d30b960fda8b2c38b06d1457e27583f2a2b711b423981a4a2b3042c3424eb79fca06b40a48eb6a2af1df43a787631fc9455673392e91c51453e1cc86cd097d451e7f493111f11002677d8ed71d2e3e247b1813b001141468288e94a28718a4ae294aa939f273c5da51398b8217241354ee9829204f47744f199e323b4c0b98f32a2670e9c46283cca257528c74e5091a12218ea894c5e10bce2a2a6cdcd9b1b321f5a893c027016d449679a8e4f02ea3c6a890d3c12661445e34a900c9fc70e54289931c9efb036c0738e769cb3070425c40e181be03847bf40779cb201dc8dd84b911b25a440e0959502aa59a21cdc39b1e4d33be8ae8cef1efa3aa26ffcfe31bfd44561cf803aa227060c0c08e10a217143421b499f933e3be2882c14302923ae2834c62b086e428a7f0cf1b1daa05e47274e5980ee49da6e8c62b086e3962268c395079501de268942700ed134683484e709a12146000912d1fc20dcc6e844d189a218ac81b8851205d43e606b80dd1c09433e0c7831c89a3433c26886d700ee063c87050cf8d5e1c5c0e890cf09ae43e287dc17f1c6943e63578077031e13bc38b93171cb14386a51831c89a301dc357871709a2433c0e894a321e1433e0e890c089a301dc268903725d9134627790cf03a2134472c4ecf9c9205fc7674e599e6a393c7f38e591da9433e0c78076a03f442480f407789ce01da0e9c1d303dd01de03b862b206e40bc42884b8a18705cc0c08f10a06b0e9ca55407789721abc81b8c1100ee411c861903503a21c5c87088930722433a870c4b903a212e4357871709aa43847ba95109deb3bd47c550f189aa18ca870c4b90d5e1c5c0ce815509760e448c890cf89aa5442861c4b90d5e01dc0e887172183135498b50bf9d0e0c7a7f1c0e31fc542de0bc817b1c7d400699c819c9efb05fc70e4ef59e9e15247bd4e719ce24002746cf7d1dea0364746400981b2002285ac0d92079428e2688632a0a34ba4727407789ce12e403b9051053d01de828862b0a1212e481b81d120b2214426892b11f8a3ec478d8fe705b601da84ec6d70c65420e79a8fb102ee3c6a77acef51ef901960798064a0fb01cc03784c0a0a34144834c4e70971414682886af20d2056c28082af0976464426d499f827a393c4cf8e94a0df08248735069a0a21abc37390668c673f9c7c386331fed419e6f887d6a0b30e542205051a0a2139c42884d30c5610dc2c88a1d1fcd41462738ea507321abc18780050db5412e07680649edf232c8274f4b9f263c8a40ac8151e69164676a8f3502e63c6a297c591011113a629784e91e963dba7c9ceb502e63c1a7aed233077d3bd677a8f931eba3a3481ec13f00113a7ea658e449c77180c3038a2c9c373a7c70d8e3b02ea3c3270dc1771c3538ce8278e3305813bce0228ef29ca740f47294e458b86174c1e643d58b86174c1ea42bb85760afa4bbd3bb0546391215dc9770575404e2ea90129e9709647a54eff8d124e7a753ccf1057d3a8e35386a5170939660bf8a1c9c2f011472c429d853a0b0246cc08100fa12fa40ad1731d4e05d47074253902a094c46c8e171d45386e0c18e1a9d3f3c94712817d1dfd384e709817f1d3d02d605a90669d8735246b4452f8a5e13a2533ca671d853aee106814920dd3a7675d8e9d1d5d3aee75d81830302383a74ed5251c4915ee74e857a943b18ac50e8d97080e286a81fc38b06d940f60bf8e02a07750b40d250258c0a4382755cadd081a2b9274dc40716d5093e473840711b508e60a190e6815f08e412780ae998b0554a164cbd998a546c65e4679828619e2730d1c707324092706c035007200cc7064e59809239622bdce611d3604fc7554575874e0fd22b7c5750af615bc65d503589de4f3a813c091165140962d485a1043655da7f0c03901ca3f82771c0451dc539c60718e70a03f189c8ef5001a00239c213fc0e304fd3a760a18e9ca01704f4adf81aca003039c800499f8116419c7b5876504f2267a7f5c10728753f861bd912c9dc701240238ee29fab013c10880889267103420389329f9f172411692789e3f08347e74edd81c203947144e63a0160a0a657ccaf172939860a2814302763b726f4c04b1bd1233e7838e35119e3de2711c04f0111387e0e4907c9c0338047f583791fa938061c183751fc137fe6ff8e6101aa387a6fece011c46038406d8dfc9c47388c06a8e629c03037407280d71c013a760a4813d1d3903a602580e9011139c678f928f1ce132be2b68caea02b085c10e82c09bff037406b8dfea01f0e6426045c58b8a175c1e9500b8c46557204fc231013e09b2800c0d91cc53fb601281369fcb050c0d64e59808639627f1c0d901be37f27edc15328592ca6061873b16513f4e0c794a0824b01240924fcf870a4f9a7e6c0f508813f2e3a3879a9a3b041c68e400f801e41f27e4c69720413e868a3828902a13e163be92c125f13dde22e89909eeb057ca2248dd85a223727b2cd6313253cf62e185d307a11d0e1ed94110e8615f239cc0e10e461cbc39d873928620ffc05842ab800a0aac3424f399e723d941018f3c9e7308141048f389ea33d440fe8f669ed706b489480c0867f4c5419f4f59821e5262764c9c1073248423c2c21103dd) (q (ReplayFast.packedGroup 6 0x4a34859884b252e335c246870e8e57111c63a4727879e192a2d5d1690bd2427a2b7d0a921561bc2221cffd20390cde8368d0f16d10926ac58248859f17c4167424986020922167c2252a91092635985ab0ce21f5c0e8833709b60b5435e845b1f0e3b547cc8209028a0b3c3c1874f049221ea19bc5ab09661acc25885f9000a0b5436d859f0ade0cdc3958443167a2b844a48a848adf572421880031ba609a2221c3370b560b5449582f708862a242b78b628887123c94b884b0e4e465219bc5ab0d66074400282d50db624ac39584430d660cdc36d44438966110a395c3010d6616ac25984b105ee1cac00282d50db6164c5068911110a2f9460b8c7f22d2534c42548858d66001416a86db05ee221419bc06d066d24465bf85ab09661acc33887d70e5612c449586b3000a0b5436d85930b3e1594488890f136e25849049162922306f418e48b18bd22a2a442c5930b3e159448789b718e62532395c1d1176d16ae00a82f7091e16ac39581a916f22e4c91a92968e570b5418e45ab802a07445d744438b26243c4af89b51162261422191630c220e8467b456f8be2343a246cbff06122cc20a3cd871349005600a81472142149c294862b061a0c446bb95cd0ade123400080390a4e14a4315845b1b0236d46b795cd1bca081c0a4834d195e1034395891d1bed12363158d77072a19cc33f84c302aa16ac36a888512221232717d4a3200130266048f36828f0c1c0a34e2d8096412a3dfc4d722490d7e1af80308b57359c74384c2828f005418881470f7e00542d595130622051c22d9137230638bc23784d7284e38b2717c5ab211538b674a8fdd1fce0f6c44045ab802a051c18885ab0f7f06ac237846d0332135477c8f351fce3c6c6f980e50fae16443df4daf9b5e4572604ced702fe3942533c4d50b2116ae0d5846f002a0c440ce9427002a0c440a394a31bfa11ac23783b1061a116c2bd85ab14ce1354ac64a6794ce45522d5cdfd1e5e299c76785ab02fe3022708c5e3212a4d4a6ffc5e321b937462f1909326a5051e3158015072a11e418881471ba20744261808309d603ec0d280cf0521374600a862b072a11e426a917e828f0e540aa814708de06aa37cc6f9293127868bc825104aa39ba00ac0151ba2057c4f094bc86af0dd41ab4dd1802a2784a5e8161063936be7178f1c9b370c8c1b983589a7f0dd48734a6794ce06b269ed0fb1d69299e3b187650e9e448c69e947514ce396a69ece110efa385258acb152a8100564f08d3d002a0e54261816128c20c7269ec30721e133ce99c9145034d30ee3be800d0ea91cae024872b00d61e643d78323261a0d62533c7630eca1d3c891941b025d278600a899f83a213524b9c107277d24762358dd892230fa4817487b9daa1df477c4787827a04c22a0c5e70a8107ee0fd92ea87af04ec1eb473781e244821fbca6707ed1b562e5901287530ea4adb44e38c36138a225c3ad089508ee331823a8c63471448e435581ba0d522ebc68d18750e4e301891086c71ae41b1424988de3fd202ac17519e5005600a82af002a05841c9801500aa012c258889303a203bc36b90f080ab00541878249002a058402a8249213a0052124c2492a06460a238c1a529f204540184249802a05841ca84c30daa1b3c8c18249034a11a4ac68fc51be637c48ac4249832e267a00ac01502b609241c9d4bd09860e5431942498bae00561249339002909261248631002a433c315839322da18ac8678015049227841c9c395263a130c0af83928493005499c8d3d002a18c486780f1096612c435e824921e2374c2748fe71daa3e647c38f1b1d2a3df40a282091c0e1cfc3c382cc849334f400a90cf096612c431589731f9a3f8c1e383d909d64ec40d3940d08e207e4a5083d520b6092443d8ed51f323e1c74a8fdd0e6e3f424f0c5911ce23cd475b87630e76014c7f38ed51f323e1c88289e1006a082420290e69a7b005499c90cf2305278678d92d71d2921ee02480431d111cde0a280d913c118c68f186e5002a0744a0f831d02be130c1ca8391246602dc9629511075617fc2ee439389d645cc0cf414783a2130a00ac393028e00540ad8307214652f42ebc6b30b3737cc833441180923bca1c9c147002a056c22d83cb072234fc26186b30725051e00a90cf0c560e540a3949520b210dc07784eb27be067a1eac5cd0bae0fea0a3c015072a056c22d84c30d66051c1c9c6bd02b64f7c09580ff1b361f5c69e8daf027e04bc1049436828f532c1ea4055a97a18ca00ad17f0726433c2cd8055002a41a4a5e815f1ba100561e583910986057c0aa881509463cd47f38f991f0e393c78d8ef90822082400a40558726433c39b84b30962051c1c990cf07960c740ca819100aa18b20a3c393219e18c439b83b10796051c1c8945e8c630e4c8678737072618cc98b90cf0762051c258932d0966123c0de826f1ba613a431985651fce3e1c7f090510c6221ec4f8459b872618ac8fa81d10b351cde7f38fe11439166ea9d86328727433c8bf873680ab1acc71686db0b360e4c02a47378c56464481784370762051e6ff8f1b1e6a3b547cc8e4f28a21cdc0a35191872a03e421f5183833a11bc0d1469f8d121a7a867d0cf1fe945fe2758ff4a2e713ac09984712d02130a02ac055091945c64c08b94a2db057ca5e90f09103393c76a8e951df2) (ReplayFast.packedGroup 6 0x107c74f8098802f0fdc0da8ce7206e304431586bd017a205470d93df11de056c00b82b9055e386448789c11a9a10446a58f291f863ef47db8f4301ca3ba44d34a679a4e35a202acd6900aa3542527d3d71ac1261675f8f2702e63c424b6c6ab0d52324a2bdc57b120306d44c1457b83a213546739037036a0fdc2bd890111de056c00b94a5079524061fb81b514cd15ee52584d5159a02f42bd881527be38623b4d1771e45046633b811883d707ac99b457b82ce293a0daca01077206641fb8c11206e13c41ec8901284e065c0e88e5309aa44ac18694a30af625b44c287692862035439f873b0ea61d8c0da91511d5d24060b18ab518ee4a34859884b2bfa074465c46f785fa178c37b47699c1e389471b81010ed2240255ac16303a22ad45c94a4f949e2ad655a8e309ca70c7439388929c63181464b85e321611b3e367831c9b9f373c78e4c7598ea3ec2701d03b03450ee616a83f703a20ee40d081a325de4ce450084d510290ee670183f703a233141dc81a501da451402b81711402043c26a8ec69c070fdc7018e2d8dae0c72701c3f71c06058416b8e31000638b2718c1a31fb60692716c64d228e2e4a701c31d07ef12e41fb81bd0626380c39388e71125341668292769c070fdc18981d10dae3a941ca90f11725278e7218f7101be278a65ac25504b23d322e7c5c70b9e1912610c3991d492c8e5fb8c2117f1293e65a8a4f192a2fd45918dc98d5640aa622c6770db50fde25c83f703a206aa1fbcdc907ed278e7b88ef11d023e4481e8f5691bf054486a43f7897231141fb818f032a064c4c1831713c6239c46f49e383a21af471684d713c6380a716c1d11d4a3dd426a838b2265380e7d78f0d1f1a3fac7754c4587ee063c0af848f1c06403c278807722124ac462294d70666278c2fd4e039a0a13c21fbc3f71b930e547524d05891e01dc277916722123112658c16717f1308671590da87ef0fdc4f8c99f09710fde65883f709e20c440ca914307163a921fbccb109e2380c4f888ef079632c4188819502be0fdc6e48e2d2626403c39386331a0a30826e4c7d70dd2352c6e44e139df23e647c38d1d1e3527c665884f1031e380c18881951c2627c425c8e2d8d9a19343198b9293e327c49028ea49c270c4431089f193e2339c0fa49f189d23f844f84e03996213c40ca8e0301e2057c96283a707ea339c4e04e03996213c40ca83ed258a3dd48994cb189de01dc188848f221231148b387272625311664a8c451962375e3568d9786a63d52686c0d528b12aa6554831899ef07fc1048f4e99bb43e406a8e6699030e34a038dd294a700041988f3c948f165c2ca8088839f073c96a408d811a02447024a3981224852440c63d110128de9d98436801b00347fa490394a2294c523962f147100360068903142707448b849e58d1615cc30295d51902215c163880d26b20c52481c00d1206260c66e93391c36294c50984f10336033c4f28a3699bb278c7928fa902963c3473d80d7036a1d8c39d92d707b213c2481c199001a065c27883d912062804657cb97153f0bfc54449e393c6292e52582ff05fa2a7a525cac705f22fda481cfa91e4a052c7928eeb1cf6035c48181b4946f0fa41f78fbd1e263efc7778fb908ba3b124f2c30913e1278e528948113c924662488a4a8dff2464520400d8dfe00324dac0330299246624b8a3681eb03d448c400d984a0c6c4da800d01f60c640a9821d25de00fc841838f026e0a8c5058fb12b36278a4dacff5001a067427883e918492466a5b92332605220632089b4801b00340cb8ff4801b3fd46128881195e13c40cc891907b20c647b4831b20c20dc4645800c995f043c04a81712776540ca758d0d124922067fa84f103320f6444083b119223a748284c91aa063092440cc25192213c41ec819912323fbc77c8fdd08ba2202648c8a91849287622e8c3a816b037405a476981ba035c701400d9e6a3fbc74a8ef91fba052c06b81ad08ba00343b44a15942a29a417d89e6923b287448e4c8b9f623cd40c18e4e98eb3cd40c08ed4965338ac3844903a63e1d8a47ec0d7165105360a68f1e915303d49764819845e444204cc5f90c3623f44818099115220624f1d03913c52efe1c78389065d22c62f888b084db07b41364b098e1243dc308861316112cf610981d2962f0bec4ef4ae18d562e02566cbe7177e2fd45ee86050d56567a55ac6052ba5126624c8cdc886310c42158088934f081c4d349b781ae409a4dac0f52a2d269629185e12009268676391451e3103f621880fc930b384c76f497b9e3a39440bc8ed692db394c732494da606192a48ecd97143d24462e585c3159a1912452c61d2bc5221607180dd1c6121ee0ad958e8e4f0e641ca864c89a30e4426844b180020dfc1b98dd6866f17e4393424983a2092426a8df08493074443d8337049212cc25882f706222dccaf588a5134225b40b18f2c90f70cdc00a8b928e1f012c02883f28aeb111c86c448d9fba4d0c7b043378602562c19b428b8c3615d2142c2850516022219bc337049212cc2588311051e2dcc1468c90866f074412484b30962005419b8c8d19162f844bd8283162e252455a4337849212cc258801505ee1c3c275833713960a0c66b848d18b222b485991628e1f092425884b3062253e414186b3002a0bdc387816323060014716470f888e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64060422b8456102e17f8aa4845724bc8b48bfd217201041318aa50662075c4368bc88033006459f801903822cec87587e521661ed43bb884b0456102c57b868f103629fa205c8bb2172098c53a833115e217c4704422b84560bdc14f422b91a245a45a1804104c629fc0eb87cd1671006600c8b8d16de1f04859869d1529006622f8ae304560064715840a88bf0bf422f87c10e2242cc34e899288bf0bf46e48ade88170bf481544058d5640ac57f43e1978a2ee4172cc15210a4ada115c2fd06122d845a985ef073a08ac399963105c909360448b73114108ae17e84d0818306cc115824d16962ebc2738067244a2e2c5b680c1175258842d58804818327540608cce849b06cc115824d167e019c5c384e72cba48946d384e7244a178c03b82fd038214741fe8b89256e212440686350ada2e12126c1b3045609340338b472cba139c9128da7244a2d1459d83530bc614941f086892c421fdc9a243e195f614cc3c982571f8d09360d9822b00ce0932177c2fd12921f02126c4e703824404300861f0c4e09345d6868915d22e945b483a10a4a41b437a424d85fa01dc2f1851d07fa093434486ef1092210440690c50c6a15b48758b66849b178c17e824d05de210437b86ef0ca630cc0608b2d045214ca177d0c521d62daa115c2ef04560f846548cad17e2310c652902505fa0e842929353109258b456143e184560bbc1f08c4119462fbc87b8853214a58aa1f0c81904570bbc394858119a631844ed8c0719ae03061a9860d0d5a149422483a10f821f943f187bd10121f4c1f083dd0816208c22f84650c5e10142b894af2d3a55c439f822b0181160639482ef1196316c60082fd0b02202c5d64949a166212c95b458198020bf462d8ccd06a6183435689cd13a21af422483a121d61e4c7aa87e50fc642cc3de88090fa6212c1ee882309fe11948b4838301b608040a085809197232c5ec85e312f22f92465c2fd0bc625c45b747298e52232c62c861117fe57443e048cb85de1ca481288cb16322f5a465d0251195240e17c89d691971aac3848853214a1f045b6472985de232c5a2860b2136214c85290eb21361ca417f89d691970bbc4658b6921d642cc34e8a8e919740946a342ef85de232c5f88cad05fa32a44818c430742059c92748cb9716206640c8beb187a0bf42b748198bc620648568bcc90330bf42b78b6085df0bbc0d9474b82ee3cda177c2ef176e2d2c5b6918d10a616ae85287c085df0bbc3a58b4d0e9616aa405c689235e43aa3a5c74b2d122cea3a5ce6b24422eb22d5c2fd0e962ec2265c5230b5502665b78ba3013243aa177c2ef175e2db45db83a10c0e429a177c1c109960bba3a5c5e326a625c44208b6f1ffa573a265c6b1000a0a7c16a926924061b6c17b88cb063a12dc4058e630aca09d4265955117622d1c35f8ae88997207c40e87251ffa45a48c68ba285df2dbc59d88db16be153c56f800505aa49a49018e7e8367280400bc2ef002e491c00b95db05de06cc167c4ef285106ce00b8949002e0b3c0e88b9503662f72167c017059e07445ca81b318e206cc63781b302ce112461783a1099644c4b1042cfa2120bba00bcb97153e0bbc00b8a4b059d15eeac1883909c50b3e177874b14261abc5ca86891362005c3788841218a1c6c2bd82cf1032066495c474b85de005c3a58a4b89de1c6a3a5c2ef14261abc5ca86890de221048628a4b0e962f9a525d0c50e9643ac5e74a13802e453417749b185de005c35a914c8e97059c4d8874a802f45c400b880105dd15ee8758b62802f2e5c00b8a4b0af62d042f18b950d121d2e3778841218a059c26484c70b7a198c3a5401785de005c932498b83a2128a177c2ef140125b633b86dc8b7716ec26542ef85de2e62299c3a1210243aa177c96d2bb62b8417792531306058c657898b142614cc64b4a13a1924b2a4c5cac714ee184c86d45338a6621049658b9692932524631496d94260bbc00b896d1316318c64384d5157525b6562896c959b058c4c14ac585de18144164abb85360c0480c82a3266200324b6ccb32c5e31c2416c82d130525260e88c868f2b17943ca42ef94260bba3e0c1670f8124062b295e68c5b033c6aa88a485df0bbc5fc8be717ee58bc5ee42ef972e0bbc5cc43b98c3a0a24a1742ef929224041dc801705de0a2430e82d50dc20c742ce859f2bc206e40c88195031a18b24a4c01724d20bbe1778b9492032b944a48a888773240465c8bf905fa25b41dc8b9487d70c241f582e692032e4c4b68b9512022fdc49ec689127a5752480cb9712da2e5434482fd120125b65cc8ac512da2fd43028a4b164525b6562896d157632cc5d282fd0c16436a55dcac5172e25b455d4ac985fa4d4a562c01715922fd45f38bf72b9e214c3928ac517e52b265c98b9715c22aee3028abb0e112b1600286b1244d2aee17e8728956b111497e490390824d4a480c60515c233b22bdcbf502ce15ea167cc37192e2c6c55d8c930d120b3c40d457b992a32cc5fa8449098e42cc34e8ac489a31ccc8f444118b9e0f32177c2ef172d005e00b84b887ef13440ad84c0877332c464c8cb923824ada177d221170106d60c282ee802f34140e8890303a2005c64c81b507ee13548418301159232e42248bf91962483c34e4099a166212c8b44017920207441dc84f10af6135433880172a62) (ReplayFast.packedGroup 6 0x304302909b10a642940b283a122c62f8c0e591f517bd072e302909b10ae20343ff81cb15350596302909b10a6429442a87fd0fa61f242248bcb17aa1a3424995090f0220c483a89670b72443c1bc83230ada059411d41d9818218140ec8bdb2b3e2ef20ecd69307420e7c5dc400ba912002c5ec8bc917e22f9420091630fca1ed43de88e1130e157419881d917f9002e005829483b30d4c3ef91c680171814a4486950742429c5ed8bbd22c6567c3f286a103b2002c5f442958c0a52245e696951771072e2f3868b0ae6072c4d2403b803206cc01d91010b824a4a01dc019036600ec14a82e7abb62ec214acb6f26b60a545ae844708025a3c54a429598da2ae460b84491d0900ee01d82e703a20bac5b88b610c22576c9ad82952b3e306a175c2e703a20bac177d5db26b659145d6849316ae47b45ce42ebabb62de2173c1d10c0a0704949830726b659142ef94cf04ea0bac17783a305f2089c1738b53074a27945aa43a588ca308a1d1ca8b0d262a041ce84010672261c87787b10ae643143e08abe85df2a0c17c83b7169d0bae7358b7085cf0baca9542958d460a54b0b8bac852f0be41db42958cb21a8c60e89af157d076620083b482471a8c5c4403b8076048caed8ae8824700ec091965903b208a414a86152ac642cc14b82f720822d7434395db19850a5e0b38b5d298219842df85df25250a56aed8c5a83b3576c6464123acb200ec18481d103b20bdc82082ef02460a5414b86a32bad0a5e0e895db17590a560e88613061208a414a86a323a50a564ac89570f423132091c30929e6048c0b384172b2d07660ec86a3052a0a5c309830904520b9c6d4840485cf552c60542958246059c18482e72206216cb0d41238612048c61641d983a20c2411481d9052a0a5e0b3830904521e5a14ad4f320550766619954b181900eeb2c81d1007607645888b2116061004224968f14f9076649f829503b20e7caa187e521661ed442c82970802261caea83b5164d0a5eae78b0683b32c14589839d214d00ee49f8229007607645ae85e505f20bdc82082972a8625945454297986a31b42328c7e83b308a45ae85e5052e0762175c7792131076661a839d02ce076201dc93f00760bbc2f282f7061208a482083a302ce0bac329952887470c240b3839f208625fc2918c6485df0c240b3897f16a500ee17785e502ce0e7c01d904285df0bbc0b383eb061208a44bf8797187d0bbe609816707d50a5e0b38944852b351c58041d98b7e00ee32984d0803300ec5a5801903665a440ec426d9e4e38fc0ba8f1083b300ec00c81b303b22edc14a8425175e1814a8a8b5b16fa059caa1839f0fca1fa48819011152508b6116826c836b58640da839a852b033c27290c7075a0ebc0e09627265611c2115ce4f1f62061476a41e1997a54720ecc03b17162edc57683090247059c4bf403b83660064b48803a80bf1a24361403b803200ec0d9842509ca07049ab84d909c653c484b937b267222ba01dc05f00762ec203ec1d9237e31ca01dc05f0366006427281c100762fc45f2807d2a2a2bf4205841d07b20ec434885e30dde211c3e48849101a1ddc3048445125a24a428e848f08a611540918aa5044a09e42a083bb0c76081c1bf89bf2a1501f62058bc917ca1a442f186ef1082431403e962702c6546203ecbe50d22178c37788490eee2f2457e9601154900ee5c681c109ca00eca8a96272b8250b40a982fd16fe2d7454a86f722de089c056884904ea1ddca7a403b85fa07042f184e515de241c4858b7f04521a4422286f7108e21043e487d3218a40cc0b3951900760ba45ae83a50746197414a8297083a1c8428e8751091e115422991510662118c1a891c318d64ce41e7405f803206cc02f8b47038213940f080cf2a2a589c0d292ef285a01f426c89a083c32ba42a78b7880bf06cc00c805f167e070430284e503c216da02fc05f036507863a595d280bf18146a385e305fa1afc1ec8ac9108243148198ae300be20a41138a8681831a8c3558bec81331a443448be2800f1a94301856d0a9a152c0f08351000d00660d980c12d1603040d9801901322edc1158bef17ae112449382892c4a585c16982d1178e341c8cd95c90c9a237c3f291390aca03244048dd31046162c5a2422bac0e0a24b12961705a60ab45ad800516da0bbc1cf86112c5642cc54986991741026604c83e117e22f6487590b310961f94b03822b05ee202c60243e1ac0e0a24b12961705ee0b5416982ad000a0bbc1f0856f17990f8691083e119f22fea04cc4cb2c0e0a24b1282d3055a00141778b8d05fa0262265c4cb05fa589416a8b6105ca2e22265c167244241d4859869d2c4a0b5454842ef8c3a17d4ae192fb172222940258a46803300641778b4a88cb148c29942ef80322edc0b382ef18822c7c1d08417099a0be456042ef8d560bbc3e090b310b256cc57642ef961e240c81540198366030400c82ef08ca2fc45ec8c0521d61a24859884b10362a92232c465179a2bd44078a9c88cb2bcc9108b1917a9117e27f825925110bbe17e845f02ce0bbc5908c43195618541d086890996327426891e908ca307a268c65f0cb219842dd44658d1210b49bd8ca50a4a1bd42f88ac285df2dbc87590b30d3a0bbc56b445f85fa15bc22f8c3f160e1a241148309113d117e17e86ab244240ac58640198366)) (q (ReplayFast.packedGroup 6 0x3fbc4da8ff684e313b4373800529d64514a8185b70e260efc13843eb8d161b9499c80050b2237cc0cb91452a06438406982a504e2116c23a84671fce3f7474a8ed51df2110c1f5427184e2005a372c68b2b191a5618384d50d29046600281188d2b17442ec869501ea48cca0f86d5984a45c2360c47f25dd1aee14785d10b922dcc5238645071e56e234ac68b0d2a449234cc46723f51a56ac685d10bb217241808f588d170c1c26a45438a86415a138c27118491a1e07d83e7121228da330cf991e8a3be479a813d0ed51976000833129d6540c722462f99ee3d42313ccfd1ade05d46ab41799c2a3b6c0bc8ea08c2f25ac6b4460f81ee0a422ffc2ff151515c607c90528ac726142b885631d6117d61c784388be70f1421b45a78c9a4c9c325458f8c9a185c2d3426d8b1e09b22dfc4d514cd00c64bb816f006116ee760817f1e5516e610081248b6f0474aa242858c3a0a1499245b181de21122d5c205041a3d222cac6b30d2a445c12486dc8b1f163cb0a8f008b1f05dc0c18e1c8b070394a364581a93a0e6a2b8d0c302f63c021cdc39b222638a40c28eb08adf3e9c724817d1e29158e0bb8ea88abf13542a6455d9e2e392c0bc8ed08a9b3b5478d817b1f6108968a382248a9704fc67044cd899a3dfa297d1e10b2113fe02881bd03722a6443783890c99138e4f08f711e9e096473b44d18f0e3be2266cf7b1cee3de43a18f0683ef07dc0f744cb8b92454a22fc45f13c507de45081f6898f3be47b08f991f0e42d474a44938aaa44ea238ced3030a393222bc4571e111196360943a88bf352c22f84fa88c71a945d5445f88be273c344911a88bf1fbc39286f122350d7e387835f07e5115e76c8e5d1e0a42d478144538bfe53aa221c38106ea3f5a21ed1d90521105e6408555110501663ed80588817163c29744059a9235821f5c3db18750f861099072879f13d476243b7a7764caa1d6c389087d0e967878ebd02f238f21d1c0f31eb90de675c8f0b02f238e21b5c38929290d8620384fb0fde1fb48528442865f187c35a8794865b101c55e43158562314c41a85b12ca90c0e106940285df0e8471042eb84f23742173c61309790b8e7b18f9b1d2e42d477d41238606002a065c1b30016048c27281c129f20c041519229046a08cc018829f0bb617542e885c90536260c92986e90aee032c35d893105c60ca419688f707e249e421284230b51032ea7c83610ac6157c1fd83f10cea032ca4b832f260a0c5416990ec852b14943078836846f075c48b4225907a2eb2111c02f06d5048e0d9800b02460766273926c8247002c9298123001606cc0ec8cad18c2088c8758c61166e0e843f289dd05360704914830100ae0c6c2e485d111ba2b64169823716e6341c66485950c89088e0ec8c61195a0e8487587e50f6a335c59b861513ba0a6c0e092290602015c18d82230b92176c11a823311ba0a8c56c884305221e44018909901f633249488c2a83b32e2cb09882c8247002c929812282cb1a249a24123801606cc09181c10602260c02b829f02c60b1c0ec8c4316422b0c1d0924302c9076622484c70fc642cc3fe884b044a0a5453e81d916690a560b28ad72a122ae2112caaf18be0766344881a82cb0e842f8881b03b219543f2911e82470704914830113060a7c1118163044a048c0b2843d0e6105965838aab02ca56ec61f42258892488483a87e52166212c5b583a10c22089453d85f11036194ca824225844a2a4211dc35308bd08962f881d99036194c41f41cb885a17e41e941b5a5964adc9518aa682cb310417f8aaa8077188c137400b80160b3c00cc165001600640d98225007607645f8403b836600640058165036a576c5f58605153a08945de80ad03a2072c5f68af504f22f6c01d87fb017a0e7c5f48cfb20820bdc3ba422589ca07048ea41d997922f9422482e703a2301424991b92c8a2ff20dac1b30032002c0da81cb8c52033c27286e50382589cae08e030daa331408a81530a321be418c41b58366006400581652bb613940e091d503a200ec05e81b515f22f845e18aa1073e43343098225015a17cc67a9080836b02f40e881c103960c1cb2281d9015a38a40da8e3f018205dc70e41d997762f144598bc08397181454b86ab2b3e2a6a0b2c00b059e002c00c81b32bb605940e58b8703a20bba0e5c4e5038247540e58b5d052e2a520e5c4e5038247543028d47150e0a5c5a9416596f2059427281c123aa074401d8c17157202f405682f9060e38fa0b2c60509ca07048ea81d1007602f46a38c0f156202b467d89ae8183548c18c403b91b2479a005c1b30076002c27380c10e362d1a060c4e7244a2d1403380c116762cfc35683531eaa124c5a440c197b62f2c5f184572c41002e01d80190366002c0608bd918022fc45f283a122c61f943f187c90fa6059460289670f020cc41a98b45000a59642c18bc9240e2ff20b2c7b529124e645e482f702ca2ff485c80410662075c4368aa482cb33fc55240c1807600640e880c102ca2f346608bec82cb06cc00c803b00160744060968917a62f54b2c85f7088e2ee4903919b17a21f8c34d965081832f6cb448bca801700ec00c81b3001603045ec8c0517e22f94222911f0fc61f243fe89670662124c3538831270e15948e38bfc818306cc00c803b001603045e68bdb2b322fb2060c1d9099e) (ReplayFast.packedGroup 6 0x80633585c307f101560e0805483f719cc335820103f61b6a100c201073237c40a2805502be3632100cd8900a907ee1878054812b12c404a829903f6356204ac095041a08046c240959b6607fc6c8405580aa025416a83d18d0227620a3c0010662149c2948d79028d0c7e96a82c2849300042938dc31bf633f42988d80812b015416a831e80ab37c422b81450ce619ac02a815b055e16dc04a4145895a092204ac4bb07321b6a02ac45700aa074488e40558b7e19cc33586db08ae16fc1cc852b028a025400083310ba6170ca5183d100aa074400083310ba6170ca5183d109ad01566bb845700aa000429384b70b562dca04ac4570b7e0254295c5cb0a4e170c29490a10436192c822414580aa16fc22b81450a5214ac2db82492352097c0008d6f1bca36046968d571b6a08147e59408828b16fc22b80958732172c2e1864b012a0d343d185950b7e373422b80550a5214ac27984ad0a0246a46c58001007235ac6d88d29028a21422dfc5b70a5214ac22b824923521b5c156805500020cc42938db71b0e35e452a45b788ae119e2808df684bf119c12f8d8a869b0d346b280e71ab916ae43e8875067221c2277cdbd1b8225d468f4095812a35cc1018d7488cf01240218d0a88bf00041bd837d1bb50bd69f593d880ab0bd402a82d50ce619ac36d811f062d0bd602a82f50ce61a04293852d0cd6117c18986db0ab60af222fc5c30b96192c16a805508ae19cc34085270a5219ac2d586da80ab0bd422b8055049219cc335830f18421b6a17ac45705ea16dc27785b705ea119c22b91e1284e117a2dbc2f508ae056c233839500aa165612484ba89df509c202446788ce19cc3358df888cf13bc22b86d700aa000419885d30b8616dc1e885bf0b2a092426d84671d8516fe22b84ef02b60e6402a84ba8b6f115c0ad83990dae015433985cb0d02149c2e185290cd60fdc25d80650492192c2d5c2bd04364112277c4570dae172c34085270b8614a411082c1208a4284325448988ba1d0a22fc77f1ad10bd617a86170cba299a17ac1d100aa135204acd731b2901566fb845f012a115c280848900a9025604a85011be1025604a85d509a21a0417a409588be13bc04a93db0cd619cc36c85cb0b86528c3258cd1228905ee52793d71a8a05ec68d44ef8ce6172c29385290cd61b6428f86dd072e047c454966123c910166a4840519c605f46a244d189e6138400544898c2e119e339866b284e548c36e445f8a12115e335867324b9110e039806d0881107e7558ae887f3403426a43f7803e01bc09543a381e60e8c05e41e18146001437e84d50146078484142e5abb613520f0c1e129460b921a4c72709810b96051831a84d712e400641e18146001437e84d51916028e0f0819303c20b940ab80a301e25292051c0a303c20b9415c826b0a4e14a42d0800106620c446bc90df15150b9605185270a5209ac2d081e10d020c3c16090a120be360c6a18db51c8e34b2135c1e10146172c2e1818f04d60c3c0ca83111666192c8f08dad08ae34ec68e8d9884d70c1c05185d50b8607840c782e5062219cc157868105ea06a42e582f7229a2ccc325826b07fa065422f42e58622172c34085c3061e0b0489f8646855301cc038871e82e735bc696817302fe355ca518cfc83f7356c0308001007234d439687731b7207ea14cc2991abe04fc6984299827a052469941e181461a0415481e1061a42849ef82c083c3028c33985cb0e2e0aa414c830701460bdc0f08df123c2065c31342a98146149c29482990b42000401c806105520c348508ceb1afe350c6b795cd1b6a011409e837f28050aa614c8307014619cc2e582f705521c5c0f0c5270a5216841a48d2f2b9a2eb45d281e115961a8c8b542a98146149c2948299060e14b417b82a9261e1dc40ef81f30ce6172c38b85270a5216840008331069257346bc8d8703c2312c1728cba85530a6405183e307d20f6403080010072350c6b795cd1b46376468a8df1027a082c98391e10e7e50c467e4299860e028c14c8197083d0a661fc84eb01460fdc33985cb0cfe1a042e182a921420b0414c91fd0ecd0a66322918b0532122220fd3df0b7d0fe60518673229a13c400b80a307ee19cc8a68301060e172c34085c30552428414482c107f2345c32243f9823e107c8fd8e9909ae273c6e343f7a2c246144dc42a98146172c2e18647063a4614325429da5ea0a740f740a385520c1c26a80a303260c3c1f5c3111c250efe78b8ef71f2a34747c042a9831e028a138c02b0255090699a931507f1028e34580a307d602ae892933927be0672051c3eb055e1a541808307033202ac120810f02e2028c2768017265609c4277831d09aa4424373810f08ce0fdc61280fb0d0e4c3c0f992fe84830fac0878301015605c405184ed0482065c34a827109de066415c82af060e135c00b86e7063a442451b836f1bfa309470b887b02b613046a6900f06e2110a055c3eb0602066415482af0d2a0c1c0559119077d11d61468430877f135418e90e1077e0f2c43d86d4877f043c23381710146001434c8687293217f4a5d80531e6a43e41df44678bf205c4a4c863d29f902ae0cb83eb03320ae4157830729d6135c7278f991df23cd474a8f450cc202ac09e94010f061d3c98f84d107b2116c27844439f3216aca01813f02923b821dfce4f1f32))) (q (q (ReplayFast.packedGroup 6 0xe8e5db8b6d0c220e840b187310fca1ef41ee8351090a4f7c604400180020e8a08cc0010231170e00089b28557000415545bf8002220207ac00101e916ee000894c8b6f0004abf409f8002027a2d5c0011af9168600088a28b2b00043eb457f800254322b5c0012195099e0008266813b000404e42b780020ada2a2c00112610976000825c823b000408e452980025082272c001282d0446000811088af000498443d180024c0a0b7c0010bb905b60008684813308ec1fe84d90782107421683d102da13cc0658005250205bc35192310bc602648568849101a58d42b285732ab22d920b6c23b09b210b420e84f301964a040b643d1847613641e0850307a210b420e83fd09e6032c002928116de2ec430385e3176a02644248841101a431481986350aca15cc29495592ac62ff21e8c3c51e6e39440c183011f6505be0b78bac876f0b441698d0687530b44169842684770ea41db823b1415098e309860513ea585c534423b88ae0edc26c823b13fa1474223869104c6487c2a2961709c20f4418f84e52b2e28c21a6c34d14d5098e50c869109ca28d48b190b31096244c4f5423b88ae0edc26c851d04c628342b584e10bf24e94b0b844709ca19944fd91632b2e1f943de880913fe281411d89ec8ad7138450385e32c5e42b42728a2684c72914508857f147e17e41319617274a28ec4f78a3d0a4617a418486130d521c2c42b969d0ad515fe2f190ad0ad713945124457876e282c1db89fd08ae111c506921f141115162a2908909c20c7a2a2ca6b09ca178c9cb8a31243e28d2298c9791469149e2b28332876f149c1d4c4e70a3905be2f1913c82db260c0028301067a41940b683b702de0ea2296c6051c2114ae2fc93a486b30c8c1ac452997ca30d40b383a10c0e404455c43a98062328449285c9075221a40ed452788c61472290c6050c16332a277c6ed069a4942261c5e30bde287a258cbad14d2488452444a38d462822233c7f50e11118e27984e10195117e180893688af0c0414f4031a77600c220dcc0305f22b5220cc81b1515101617f82fd15450fe62798067019502669a9934505fa026205dc0bb04d90f4650b830913e50d369a2832b8d221a24520431f8d4615fa17ac5bb1c810bce3028611145d0ab6337896c83ef1e140fb42a98e1e2c5214cc17525d1029e0538cdc812b021404a4055827e015212fc6a308c508b6311822c8493423488390d6840300e45d341fb80861ce20f3c5e51d9505ee0a5832a82e7035c7b54147806e269a08fc3950c6103fe0e08d12814b1a6c7304095810e3b22030c5f10a8901560ff82ca808f17ac4b240019be20154339867f0d02149c296800100e601c400f804701fe143c99893131392077c43580a30585011e000806f00e6015402384c30002011c052806d003a02dc04a806081ff0004922805505520144027804d0a5237b46a18d871eee3762052c0550552014402686730cfe149c29489c920fa21744cd898f132215a46fa4095808e0004037806d00e201cc02a85d50d02028c20282ed1a41018692280550552014402685270a5221e4443887d10fe15a46a0404780aa00041548051009e0134339867f0a52011c4e480610a1a217451540618002011c33f8673139201bc0398055097e1472023c50300aa0004154850100e624440238d2f00a2013c8508146808f491402a82a900a201342938529132a26b44de8dcb1a8100066fb80a5008e0c4c00083d0808f0294000868113b2011c15980610002047c8f0824880c3047c0bd80010b8619ac806804700020804156405b81f60182023c0a500021a04293852d063d00060528311014a011c02a80a3023e016c18680ff23fa428402a80010662149c74c8d7914b101861ca87e680b7047c07f81e70962029412f90a1008e015405180010072016c186828d05122ccc7ff8173134604e40aa806121ce02520b9c055000214a474c8a61148234b42288d8e81ff011c02a80a301fe047e2e1866b023e40340fd411f814a015408f918b008e028c1888999094502960fd80470b8619ac0b980a5201905ce0fd804700aa149c294866b0b421bf429685270ab6015429485a10b96170c051864b23c205ca100c047104a0a620fdc04709a905ce86f89de814b015405180550b96170c3238c82808f011c2818df680b701540b98c82808f119c29090d1014a016c41280470d02149c29681fb25aa080415e42ad9ade370c0bb8d568403011c02d882503f603cc0ac94a483f714742ea868105e601542e585270b8614a432585a11a5e13444c48a151b8105ee02a80ff8b96170c2b5405b808e05ec20c80ff2946015400083310b96149c2e185290c961684697805b1cbe0154293852918f5016e02a85290a4e172c2e1864b0b4237046f58d6d1bc6016c695417b808e1754340817b05e61a04293852d063e01542e585270b8614a432585a109de34bc50a4047808e029652984d8808f01542e585d5008e0abc05290d301e6529467580850106244413982de814b01542e585270b8614a432585a11aa5011e26c8681008e428418682c0808f0ec417a845f09e6015400083310b96149c2e185290c9616846978bad1d320ab46db80a503f6011c4d58d711b2107ee02a85290a4e172c2e1864b0b4234bc1a68001007201ac3e2841b1bc901566f8805503f6080214cca5309ad) (ReplayFast.packedGroup 6 0x52407281c904021c8c79d83d919b61db410d820f279e3d3c77a824b03d116167bd857b096a3b9c09f857f040207947be457f99b607960ca8f8883933dec191803906f601242bd81f9010601fc043814901ca1e6c39187990eda55b47c58dd31e9e072410083d919b64f3c12581e4840301241bd803903f21c8c3d488e50106021c1e694712a16080463441e583f207922bdc2d11ecd14de71a8f231a7a060c295c2af1ed914a60cd8f888a3b3c1c281c1991f1112de041808701f2374c7a784b51dce12dc0838f07031a39dc0078f70896f12d4773813f03f20b2409644b583263e22219c3971ba50f367c3851d079a3b9c026848f086600621e6cf87079a3dfc2818f88879b12dc25a83cd1f0e0fdc00c44b7896e3e1a25ac3cd1e46039409e84f31d6a12d469e81af835e1d8c3a79150896b3e1c25a851d9f0212de2808f88896b3ad41e68f2301ca3e1c24783812672006473b80511ef6336c50e4435823a5512219c5051f110f367c485051f0d0d2e002852885b30dfc7c5423b87020dd41bd8f811ef63de41f7846b241907b699c8e7683a7040498096728397188485e816f2176074a0ddc1671a4622b432d86632166530c2de85b5206103ce321851e80cb12b43598065229219b491d86e101e619342198435112503ce07984ad00ca1b8410e86b3229219b491d82d90032341c31c40f3895a01943708313095a0194326850b03d9019627080650b3a167c2c484ad037602d428e86e31a0d019625684e10bc1006e21680f30b3e167400d84ad1e7e13842f081ba8037459c00d80f30b3a167c2b2842d0a56522433883f9039612dc36686d10dae08ec1a5806522dd072e216823b069606ec0e5434b90fe21cc44885ed10f108ee2fc861b0afe24aa0f6c5e10385006ea4481ed0476070c0798593123e522421681ed22ce08ec28284f300462ddc2f0944f01960fdc028804b10ea006c439423b885a072c28e844d10d507b60798593123e10b42959489091e12b4366850f0a021c542bd83f9291203cc2c98565085a14ac0f6823b10f221fc43988910cc614da11dc88910f221fc43e887510e61a3c2c241cb8476147a00dc01b1caa114474840f381e6070cb07842d0b9e191c0e5806f00e201cc8eb40f3ac1e10b42e786470396147c25b84b501e601c48eb40f3ac1e10b4323851f096a173c0e585f9079a03cc63e8217295a0d2c014918e8c8f191c21684ad096e12d4280850f0c9e012c701464785aa1b8231cc6e10626147a318c14522f9016602c91dc8c4f413c0e690732acd0b6e16d8d1883f7022c02180dd006607ec896461784aa05ca2fdc4ad00ed177634885dc8bd3006428c42458be2473ca6882448bc301348bd45dd874215d22ead58b0ba701dc93245cbab1606ca020c1dd008116c627084ed09d631242d88b9503a232e463b869122c642cc42595e88b6313844c045178032145a0f1c2fd2092089c34e82e92166078a2c0c0a3083513be8848a052bb6281cac584ef13be179c30189350b02089c29289ff2c4220141d088128b0b14943568ab51045160692389f689df0b3c4fd445386a6125c7aa400f827e501412c87830e9e1db400789968837114c962818f24ae576c277844d08360bf417f8a7e8837106c70e8e4305b62d2a20dc17d09ae3c6a202c405083513beaed844d0bf5114e217844d89ce134494a8462885f0a7c0f044298c0e2042211c0050d660b5492f86db0966243a1d4c4ab095e2dca1a6c68923110c16280801885d71a242b29188855307b400c84ad0dd60fe45034263941a094e4fb830913d907b600c84b7096a14345b98e2d0c9d06c622681ed055102c630482ea810b1acc65085448033021400c84e70e36133cac584e70a3a5974167964b1c06098ca4d8fed0341006604284cf003202c450681d113fa02d425189f919ca27ea05ac425228102c600c808501620d342678a0713fa27e430284a32b3d02c65068019810a13cc00c84e70162250c00540b1860a49aa00cc0852bb60ea404284cf09a213cc00c851d296e0c1c058825327be067c4e284848163591418384f300324a4c268851d26561e9c0d894cf016202d463c93df0712418c16141b18362548c85f92f0875340a4042434d83a202120d8c56308a60e6a047c5810ac5021611d8503011e1c6c11d808f03625974281922509e649dcac5969100160d34077949b2b2a00940428136869b13cc00585031c060694042c0850106054c2d4883d1411098e04d949a8363140c93640b5890a16c40d240b188460ea4ae081331ce5026618682ec811f026411d850307fa023c53884d9148610742178429085a098c5198a690742458c3f290b30f7a203442c83dd2baa0d445368893102e1b84526856506a6298c18e858504ea296c2f08638811f026411d850307fa13641d883c1083a10bc214842d078a023c93380b5016227ea05ac42d083a0ff451a834d14d629bc42485e30c0e203431a85650ae649ec52e40b19912281a047c4f30b963cdc7f88e510296037405a81b1278a17c43b284ef2246210405890c5011e13222e5c8930dc215942e982f30b96322451f9197017e0c640d182f702c63cb44f345d3948a28d453591630c0e178c3f28d0f101a0bdc9c586388b972894b178a2687470c0418d40998476140c1fe809909b210741e284f301960e8c6d793df0341)) (q (ReplayFast.packedGroup 6 0x24404183cd1c0e24e406380d31efa38d41ec89c11efe3dec1ca843f23ee0d4ca2b914b1185018e73b825908b6050422e92d91ef61d5c3aa87730e82381c0318f7d03d23dfc2a394b48187004c22d84b51dce3e240c78f07020e065473b80450106013c0618125005e071c11681cd1b7e3cec1b780371ef611747c080e110dd0496027808310de030c1258013096a3b9c7c4818f1e0e065473b804501060dc40928f8108ba3dec1c4838d070e3dfc7c58f791efa00e4703873f295252bc7b3820707c23cec7e7826e824b3e240ca8083031e3c1c73b839507220e2c7bf8f791ef60c8ca2a835681c302441ca83911efe3de4a0883232395030e0618f8102be013c7c481951cee063c783808303ea151c0de886f13820e541c88f7b1efe3de4191835681873e240c78f07032a39dc04884b51dce041c7b8808301861d543ae89971ece07bc01381bd061e3db405b80e105b5030e009845b096a3b9c22e8f7b01863e2c7c48195010604941c48f7f1efa0792092c04f10dd030e1c684930aaa088a009cf89031e3c1c0ca8e77012212d477381071ee204947c080790eaa1d040098f7f1efa5044a098e0701863dec7a7824b07b2329c7c4818f1e0e12d47738107024a3e0403c87550e82065473b80131efe3df47b8809128263d3c703824b1f16079695d92f51e75004e25a8ee71f12063c7838107024a3e0403c87550f56065473b8091008a020c0f28371072e0e3c1c48f791ef600e419183590026151c77a81c703e507967c480f9096a3b9c0c78f07020e04947c081411ee2065473b8083037221bc7118f4f04d209644328167061504967c4818f1ee2065473b808302be08040f280f9024907967c4818f032a080404181e500a221ba0f2cf89032a3dfc7be84b51dce063c78381071cee0f346d28f7b099a15fc1ba81e518761d5475a8997068e3d9a100c39507220e2c26641e58e821eaca1894110afa38d47bf8eb31ef1049671180891e9e09a412c88b681c305f471a40838af60b1c18e80830b3a3c1a041c0e11e4612d47738107079a08040d9808303ca058c092420181c23c8c25a8ee7020e08ec0418f88824b4ce40d34083896a3b9c2bd813f08b604bc3ab8773024a0b1c0fc808300fe021c0ca846b1cee3dc410091870436374c79d8f4f04b2387a11dc0e11e4612d47738107079a15ec16381f904763e047c4831704021af424b80a313fd08ee0708f23096a3b9c08383cd0af607e404393130d7a0806773813f287103860f280e104020f147c34201840239dc029857b029207940708163024a07e403f83cd1efe0b140d9845b047602dc7c38f93004a0f240fd93fd05310b167bf83cd09ea3e247c0846b19cd0a663ee8f811ee6477211dc45b01ae44bc1664201a67207920fdc3c507923dfc2c18f7883cb03841d881630af638d40f28f230ed20524a4f887683cb079471a80e1024a15ec0fc8e7703f63c8c25a8ee7027e041c100898d0eaa265a100c4b51dce04fc06a82011efe0dec1c08f791f0251641ec920d08d63e22100c2011ef20f047c34201896e0b620fdce7700a638d407083b1024a15ec0fc808300fe0f340a48299278a0d541ec84031efe0eb42fc88a1058a3de41bf837d1f163e044758f8881c304942bd807f010e0f340708e77047607ec21c83e31f1107ee791814902c607e403f8f7f040202f47918e350ed207ea166cee708fa3e2211dc0e11cee014c25a8ee7020e08ec9628e34847715ec25a8ee7027e01fc1e6812503f2021c01980d504763dfc21c83d9288e50c47bc873f096e0b64397423b81aa00cc2bd84b51dce04fc09281f904021c8c3a7899684030dec0e4d4471ef10386092857b03f2020c1e692bf07ca38d47bf803301c2072479184b51dce011409f8107132e1d5c3aa878b28da43941668f7907021af4ac78f80839304941e683e51efe4afc71a81f91f12066c773823b28cd04967bd81c904023c1c2cf8f230af612d477381070bda1d543a081251c6a3e1c44c91e11cee50447bf412584023c1c019857b1ef6167c79184b51dce041c2f68755027e072403f8087079a049407080d5087239dc1f48f88824b01240fc807f010e0f3409290e51f160ddc1b983751f023de47bf957b0b2e11022f6c4b5132e3b9a2cfc2011ef601242bd81f90292167c71a9177006603742f68d3f1efd17b6043807100fe020c0fc857b1ef607241008f070b3e38d48bb85ed1cee0f34a498f888bdb03740198149079a186c7bf84390bda0f64a318f8a8c370dd40fd45ed80920f3421c844107b2243c96b873f0e5e19241b98f812b1e3de22cfc1c900fe02f2100c2011ef6167c2ce8f228b3f3b9c1e6859f08b611746738f808b3f15ec773813f03f20b243c34201896a15ec16391931e4507267c38f7b009215ec0fc81c91c6a00cc1008f23096a3b9c09f859f1efe03841ba90e50b3a1d547838107132d167e2bd82011e4612d4773813f039238d40198f7b07823de42ce8f07020e167c06a81e51ced167e1b9804903f20f348728755281604bc7c0845b19cd16760c78f888403072471a803307623dec024857b03f2020c0a480dd04023dfc1e08f7906e60d5478392f11d6a34f411c42019ef601241ba8355265e3c1c39d8201286216162818e768403140c66d41c987623dec024857b03f20f141e48f7f1ef20dec01c85851e46) (ReplayFast.packedGroup 6 0x1b411d80b90f7d08ee5bb886b009a012c0cf844d03c208ec11186eb09e213543599083028a497a11dd1672d161c6c27681ca8447576c482421b8c0a424210acee51eb611747af420180a201340f2cff113863f7a08fc51900da08040f286fb1b3a047a0e5cb7b059e072a0f2c06f00e6141c0f2420180da01cc68096772912367421d41258bd604920fdc701201907ce028804b183252aa0f6c1d1120907a660c8b2f0ad5079622c84be839723fc75188e311b623cc22988e68393184417741b78be21afc4f641ada33e1bca0c2c6072c75060e35a95aa82ff17f47e4417783060614b0f8155253252f435c86212aba4a641cc90bd042a0614b0f815501121624368817729ca10840019017267e0f5422583af02fd061694c90bd030a52f40bb86d7028a1a0c82f82bc830b11a43368621030a0fc493e85c703590616766866d253206149d4863f035b46d484541858cf619b494c90bd0c4254f449d83a70bfa0fec0b782650395060e94c8399217a085435c86212aba12bc2138d1082ff0014678816c82ef0d942b0416b8bfa4ee2058c2ff0161051e22789188263181c1ce840107bd0496223839f24150436282830481c31f243e140c78fca215c66384c4817f0f2439b40a79e2a3e9c2b78177258a3cc2049c0a32375022e2f7911481070e2c280886280d70cfc0934055918e381403580a71cce015473c804d1cb6020c1578e57020205fc835408380d6399c7028e7d030621aa035ce0500aa39e4027806b1cae0acc1578e691cfa090c189801304d2278444a406b80aa39e4027830f062639f40098269030a2784432405587ee395c0268e5b00aa013c3be813f1cde07fc1644055809a396c0288e8b1d2e1174749845b009e39bc037807300d6020c3c480550d7a13042808e94810701447458e8f06ea013c026885f1cb63a5c22e8e931cde07fc09f8053036e4394733850911ce1024209840f11b623ec14588d480d7013472d80511d163a5c22e8e9308b601bc03985070975018ea0f8145206d010e279832300720124103806b0f5e1e74ab6840d07fe051ca1f86bd08b612e201ec55107da4c62009c03d1cee147401e8e7701263dfc0098f2300c638d406e808b2246020c7c080431dce04f41e6810702ea21dc1d883e51ef61eb4a05409380c6022c89180831f02010c773803d1cee004c79183cd01263c1c46783cf08b611747c493f91ef5024e01e8584811700f473b808b01261d940418f8100263c8c0218ee7027a3e1c9ed8f7f01ca51aa045c76500263c8c01e8e771c6a037404585030ed1022e0098f2300863b9c09e81ac810700f473b80131e463e240218ee703323c1c083813d01061d44096408380263e241e68da50106165423686cf0971020e3a3803d1cee004c7918f8903323c1c4a78eb480c700f40f64043807a14a473b403d80c63c1c02180131e46509c75a803d01ae020c22d8f89032e455c773408380863e1c1e689f080b31eb43be40438086116c0318f071f12065c77380131e4600f406b900a8087018c78380131e463e1c0218f7f293a38d40458f81029600f447e8f891ee200f405f8083079a0f64278901f13da442412c81f51e9d010e0098f231f0200f406b83cd09ea0e040bd845b036500f60318f07007a3b9c0cb8f88807b004c79180631e0e0f3401e8f6700863e04a138eb503023db47c482d50145010e0318f0700263c8c7c3803d1ece14dca4e8f7f027a035c1e684f50702005c22d8058807b004c791813d1f0e018c78380d700860f3401e94271f02031c7bf949d1c6a060c7b682b91e7608fcb4d930127ee0ddc7bc83251ef5031e09e84f50702005c22d8131226a477201ec0631e0e0b1c0098f23027a3e1c75a8d3d006a4544a4e87551efe1d04063803d0c5d031e02181b703f61fac0e48f7a807b018c78380131e463e1c69e949d1efe001405f80831b4a0a74719824b0c4600f47bd855902a2421c2db406380c6058c05f80131b4a068c0ce80c70d82043409240c780260c72031c16300263c8c06b8eb51e96018c061c7470eca3f92031ceb500263c8c0a181631e9626dc0098f231d6a058c7a580d71fca030c30a83d91d6a004c791932902c63d2c0318ee70206024405f8da10ec61d943ad912302d6111c0d180c719b63dfca0a96751d66447c71a87e510ee57649e340c7879a11f4278920d221240fcb3a406380263c8c06387630e9e018a063ceb500263c8c0b18f4b01ae3f92061c16300263c8c06b89470e761d8c06380131e46251c39f875301c23b9c4b9845b020e04f40b180bf033e030c39d876301ae010c1e68da503ca3d9ca0c8f6d05723cec11f80370e5e0dc40f980170146168400281e883e7004c79189470e761d8c0708ee7027a4cea0f2c0131e46251c0708ee7027a1cec3b180d703ca06b20f4c0131e463e04a058f7b09ea3dfc2ab94b483cb004c79181770a5503869ef80e0824b0a9caef8477000a05b2070c0131e46251c39d876302c6035c06340c3817e09a406140c79d6a3d2c7f240c39e9e004c79189470e7e1dbc4a58f3b13da058c0098f231f2605dc15c8f6c80c704f496c4013896a3b9c7c4818f032a3c1c73b8f71020e030c7a7825900261cfc3a9876f132e45444a58f671d6a0acc79d4013896a3b9c7c48195031e3c1c7b8801301863d3c0318f8102be39dc12c826908b6)))) (q (q (q (ReplayFast.packedGroup 6 0x41f385f2835b27fc50486890de2280442387fd0d12125c158856513be17c40eb864d07fa06b20ebc5650d1209d4113914d2212075c3338a0525f615a4501422989ce0704114851880630a8c018430b8a220062182c42d0036163cb3042ef874210a216dc4dd024a4e3214ac4eb29d9086e206821a84ff24944c1427d8382006213dc4711f59097e1da80c6848b13841624239941e458c5084147a2e2051c37f41e78c1210340f384f709f609f413d84a1093e439a057c5e520f21f840578836844f0bec113824484530704ac580770031072e265824f201105de35886da814b27f4256848f014a05dc0e58229047229bc5358a710bc630c453281250a6108e626f848a8453072cb1f8a0c8397072c0bb8a0a839727f4941817713fa12b453684a3243105de81480a5814a4dd42568a0d024a27ec4fe84a30e09049626e8176814b27f425784ab095a123c27980a52c7e008c114868d0396092cb0b861d052a07e44338a0d04be27e4223839f05b60ff4212850d0a26141c09289fb0c22458c87a8def1f0615d490f8f330fca0cd40718a0b028608e413f95d923ea246a16dc61d0c9a572444685650bbe0d3450542958172169a0e5c229014a12bc255963f13fa0a540e58425088e283412f82532b2e27ea14ac295014a12bc255802322dd0a562b28229014a58fc4fe82c7141a094c24395db141502960528229895a2822052ca07140a0b6c052935b141502962b686030d4a27f416d89f70d1a123c361883b101a0bbc18285e5269654dc31a83fd141602944f682290529029625584ad09de297451a80a509ba18a4a3b4305944213bc51142ef8d4a15b44fe868d091e1b0c647883285b725bc502417786ca05da16cc8851e42037c71342cd851e07a2086c6890629003e007810c8593003c18242c5801e17a215cc00f0e190aa60078516854f003c2114085801e0212142c00f05090a6600783b68517003c1d44283801e0aa200cc00f003100c6007803080b7003c02d426b801e1aea132c00f08e9093e0078414849b003c1354243801e102a11fc00f10dd08be007824c801b003c0064223801e10c2100c00f1d4d070e00781c283f7003c4be41f3801e1eca0f6c00f1345033600780cc83d3003c48741db801e0cf207fc00f01fd072e007864e826b003c29f411f801e076a05cc00f1a0d029e0078ce88113003c66a4071801e43b2036c00f1df901560078ca080a3003c141404f801e31f2026c00f1005012e0078c388047003c5b94021801e2ab200fc00f0111007629a8820801f012c028811f001e0fcc00f801d1852254200ec00f003e00746088200803b012c007804d03820692007c1e9031e21ac03681fb003e005c08f822300a20074010804b00e2003c9ad83072c8a4a4c05c80a703be23145978933052208f4455400f83f6007c011800f05aa072a007c1fb09aa003a011c22311f607a4027804b03da2414011831304d2004c4f088cd127a2322011c1ed03d206a4435801f03f6005c2f18055026a008c17e840712c507b643581fb03d206a400f801705aa07b42f18055026a0bf41278962826b04d44684055801e04d40fd811f00a2012c0f984d7074e377c1fa860111a207a4435801f009e012c17e9349048621041888ffd00262ca44f088cc801f012c02a804f009a3f147b08ef9001e3e620f4c2a7026b088c0368071026a0a4411783a2826b07ec00f804f03d204d4278422f831e260a0fdc86b00df0a2c81484d0803f007c0e0801f09c253e200fc01f07ee520c0fd82a6803f047c111886b00a2007c00e8021009601bc051835f0bc20054614895480e70f6c7d2406f80de007c09581fb10d601bc036807100e646841cd41fb844601b400e802100e20014117830703f64694b228b2f0172226c0ef8291047908be435822f09da063c08f804b00a2457c0d4823f24ce05141fb855e847f088c01188e711f60d8448640238446007c00e80210046257c4e38961127a256a117c06f00da047c025805122be088c0388073276234841809065045e0a4408f8051009e012c0098c2913c222fa08fc22300de01b403880730532047c21f823f09d64ec41328d20847f088c08f829900da01cc21f84eb29f1047e14c823f05720b1408f850d0bc10b1614c823f044601b4028804d00e6141c26e88c1238a10ea15cc2990a16144c2f04299847e088c435829926b6110a153c06f00da012c026807100e634840ce429989e640a4005423f847e21ac14581c129f10a2e2738462847f088c435806f00da01c4039843f047e0b3c14c89d31246272c17e8d210516059c32885ad21b50a66482886b047e0a9c14c82ff11390a9e43582fd053308fc2f1801f003a05c4145c06d00e6088c21f83fd10d64ec4af584eb0352258c00b423f8602088c0368073047e10fa132c051009648a47e98982847f088c0368051009601c4914925313060a44a50818f0635023e0478c7483c7059c0f1423b8a12143c7fa42238446070411d4223803e007411f82230602353a121c04f009622dc02a8f9f04b23d4a111c23f10d6088c44d82ff1f6508fe11d818f047e21ac4c1822311a20bf46d5423f847e088c37584d4847f08ec188830f009e012c02684c6847708fc435823b00da01bc03880731a420c0421794f8847f21ac22694f8847721ac11186eb009a012c0cf844d003a) (ReplayFast.packedGroup 6 0x2362a4822880e7010c0198fa701f2055c01f8eed008a37147ea821107123e9419182290e42151c0e381f104c2096c1e894b68073024401f8eed02821d543a08751020e010c0198fa701f2055c0228e07049601cc7b680a71f6a4aec7a08217003e0e3c1c48fa31f4a00e419182290b721c842a38f53038e07c2039c03f1dda05043a0804300663e9c07c8157008a503c7a984331f6a0e1410593f7131a3e8c7598e3e80670444021803f1dda0524788807301a603dc07580f1002639f471f803301c63eac0a0838102d20f641ed8fa5241a3e8c04687510eaa448c3a0898d016609dc703408d82220524788807301a6010c07b801301d639f40788e3f0066038c7d5838102d20f6404083db1f4a0d9c017803f1dda01fc0838079011a381ca07824b03de3d4a046c04300e603c471f811102923c4406980f7002603ac73e803301c63eac1c0816907b20f6c7d2920d1f460ecc040836706423ecc046873f0e7a1e7c89180c5028e510c248801682d300fc776810725ae1cfc3a994af2816082c0fe8fa502a73ed482a8f5281c7010c03980811b8a038a039c073017f04440218fb10a1e27c2041c1951f6501ce7d58381007e3bb402280730282020c71f932f0e9e052496c8f10810701cc0218fb11f5600fc776814102923c4408380bf1f464ce473e87eb0eaa04b2039cfb11f560524788804302ae00fc77681f900e638fc05f8fa301063ed454c8fa5091203067d981951cf9020e10680c11f1d01ce0fc8043007e3bb47d5814102923c4408381571f66065473e80831f1e11947da8d0d153201ca041c0430626004c10180828293010c0c78fb282233ecc021814702223e9423d804302ae37141a54111807e05241a888c10221038e7d881570a1e038a0a7d4cd1e21051e2828fb08183081c041c2b31e81010e7d98043001e3ec2021c0c11e22020c0218fab1f663c9c01f8eed1b8a3ec4500918123c238fc0a7845b08ba051c7d294b50d620adc00286dc829f25cc3a8912310ee0ec4269408380863eac7d98f27007e3bb402280832a463e3c0a584f30592147c64588a907863e8c01c837d2946234c009414b800a04467d888b909a9020e0218f1104da3ec48f08f271f62006401f8eed1f563e9c8c08227079d010e7d98f27007e3bb40228dc502b6010c09594270b2a3ec4016802504da11b48a7850101064f949ed84b91f6a38047d186bd0222037401c8ebb1f1d010e7d980430a023ec2021ca011f623c9c06e815b1f6600fc776813d008a020c7d28149097623bc0b4837107323e8c7d38fb50072010c7a082b32b7a3e3a0a4cfb31b8a11b42ca40e384be165206bc0e501ae3e9a06ec0dd066238fa06bc0dd01ae038c71f8e7d083a4afa071cdc501c6037406b8f6d1c7e39f495f93cf077a0f1c12e403f807e3eca098d1e1216d01262878fb0807f064c793833d0092053c0988fab23020c640cb8f111f3e066c0a58e7d0122185c7b6821d01f600fc0b9824b04b252c47a941318336065c7888f27067a39f404881531f4a052475f814302623e7c30b8f6d00b63e9c1ed89b68263054c7d281971e2239f40aa833d02623e7a0a9c155029e13cc024838b0975053e0cb8f1102923afc79383472aad052602492ee826302447938f8f029226dc0b9861707b609647b68fa702623d4a081cf8f040a0cbc7a040498092053c75f80351e4e0d1c099833e809301242378fab08fa3e941bb8f270296116c1a3833d1b8a065c0cd84eb09c23c447cf8e7d02f63ec40489181078a17cc30b85bf1ed901260a9814f1d7e11bc7d5847d1f4a0ddc0248f270296116c1a3833d032e066c2708f111f3e39f4046817b0206185c8c08f6d03ce029c7d195911f6a01ac33c857909490aae7d880191401053e23b847f1b8a3c9c1a382ab09ca053a155cdc5006e0aac7a0434781ae066c73e414f829e0cfe7c7846f1f5611f47d2837700923c9c0a5845b067a13840bd906f23023db405390e7041a3ed219ed3df032e158a19ad04109b504e609c813f003e0b447c7433181ca035c7d88fa727ba39f2197cf8f03fe08347a98ead1f690c9629d855a862b0e542898ea485c30f0c9624229a8161d64114425f984e12ea114c45d1b35089e22d801683cf08741c780fb007d05a61ca92f6826308440f640c7891e497a057d58b00ee08a2033c067015e29140638a710d2227ec2f29588815f27ec18a813122c61f941ce86070f7a0f7c40684470e0a19640574131818e27ec8578a4280cf031c1d884d9062a0ec4315833d0262031c0338a6d0d5e290c37389fb062a17ec30385e5076218ac7f3964b08ae566c198834f29161a5c3db86d9104e4e22033d23d066a04c40338a4082630c544fd80c7026248f4505413194861a241c991b3147a0cbc42440c789de07444fd8315026229bc1ce8607018e097c52c40c793d2148c1ce86072052031caec8a1682630c541d8862b02624d84192800f1fd104c618386eb13f60e743038315076218ac21b8227067e0ed43f287f310ae3054445888f2052286488f84c909ee13ec32f8169094204c416e82e11f3904c61ce86070bca079c409817302610cfe375822713f60cfc51d849914b90cfeaba9539148a1fe440e433d886e3f9a098c7b902610cd61d8862b086e0c547f34325886e442c1854315880227ea158c0cd1409089e4c58a5083af)) (q (ReplayFast.packedGroup 6 0x19603284f307f2048c9cc401b83a2006c26c40bf81ce037c72440b39442019c53440418082022616a803280830b5400e81d10d7a00f4059864d008213cc0e183f90036022402794b705b23ccc7f986cb1f2d010600e82d5063a0b54180801d01660014370803d03661b6c3508727091e0bdc8b381d1035208fc02080bf0c9a0ff417b861301822d2c59f8b4311621a3c42740c18612184c27e870a817f28345a68b8d017e21048628dd4817f2edc8b48ba281670b5400e81fb063900768b3801c809b19bc622401d80020a3c14682d5009a267c00e408f811e02ca053c00109fd025610786268103003c26a407d801e135a035c67d023101a60408094809f14341854033862e000418c401d803a000414f401d809e00cc17b8001003a0a240e88069229656344f68a0d1416277c71582e680d300cc14682d505120a72027c04f00020b548709513267201a40aa819c80d317e4146802300d60e44a8888608067013c000828f051a0b54026801d02b623bc166806b2172173ca5293fb284e4bbc0e882f7033a00cc4ff89fd1416280c03e89f8809f000416a86e10c863094147828d009a00740d9404d809e006407986e0801b088c26d800c803b0a3c1534001862600740538005062201a4000808f0e06400c80682bd032a17042e4804c814f0c4400e8069000213bc059401d8372007405f83110002070413a80a720820744aed929326b6177c06080c305f22a045448a91151e1a8c10d40c3968229fc5a18b49168e2ce42b98de081832d3417c8a94817f001418883132776494c914829b11ba0af4307826b25a9029e053801d86220004506801d0166277c50585f11306494c0b189ed0c2642c200ed029141a02fc00e8252817f074450483112082280c13a93472bb6281a00eca0d03a2128c50483112082280c13a8289140e44a430293470ae618dc085801c816701244fb404d8622410410b905f04e60132053c3110002023e04782fd2401023e53f82ff169502365148f1c81072b6c17e8aec80f33dbc82f407391ba007a035c0a703da1b82034d26b031e4ac202ec1931f8d013618886fd0c1d012658b8a0a808b019c4fc4043a67200ce78d8fe1224a393c0be8033055e06441f5403f8d66051436e403d828a499a01cc3991ba500d601a800101ba3c9a000c0351b8a020c73e80db01aa03647d38e3f1eda3ecc2858fb1000218f40eb4035806a3e3c03480491f5600f424880431f6646040398e7d007e3bb401c8ebf02020c4c009818f00f23c447cf875501220954ad240358072012401e959100d23eac24880431f4e0e0401f8eed1d7e040401a82c70206152a01ec03f1dda00e475f8101027604a40248fab007e3bb4026845d1f4a116c0218fa71f660e0401c8ebf027600d40228dc50e92439402e8f8f03a607fc104820d1e823d4c7b68fb5039a1554249803d064a3fec12d816e80bb00fc776804500723afc01a813b00923eac0218fa707021d24872804d08ba3e9422d806923020c4c009820b03fa054a026c03f1dda00e475f808d007e3bb401c83d71d7d010e7d9806909e600fc77680391d7e040409d80c1009a3c9c0478042809b01a427980bf018201747d2838900923eac01f8eed00723afc080813b01f210e41d8804d08b6125490683671f460c8419d879d0e9a04a2026c06909e6030401f8eed00723afc7c2818f0099017605f806909e601247d5803f1dda00e475f8101027601141bb845d1f66030402e80c301f202cc7d1806b018a0ec412040c5883610da035c0491f5600fc776845d06ee00e475f810102761294999806b076215e4aee8fb4818700e475f803f1dda023c7c240c187fa01247d580391d7e56442288fb107820cd46dd40bf80e639f40248fab007e3bb401c8ebf07b2030405f8a1d1f4903060248fab06ee3e9405fc3e31f6501ce0398fb281670e3c060407380d201240398fa5017e02ca060c1f90206057400f40bf80923eac01f8eed08ba03bc1f4819509e6012401c8ebf007e3bb40478fb11f0a56441e085f480e701a4279804900723afc01f8eed07de01cc05f8195230203bc1c484391f620f04ac88f84817f01cc1f784f300923eac01f8eed00723afc080813b08b612449fc8fa3024e1d243d280b301de0e243ec843906420ec40624073809201cc059c195230101ce0cc804c80d300e403480b308b63ecc0398017001e15348f9822a80e700e463a82c9002d01a605980491f5600fc77680391d7e04040348a57016601a40248fab007e3bb401c8ebf02023ec42538073089d01a60248fab007e3bb401c8ebf020204ec0348381070a3e9c7da808f049e3e3c09787570ea21e2c3a383d709360b2a059cfb1016635ec50040b380920aaa046c7450e9e1df2024c03f1dda00e475f813b029613cc0248f2701ae06bc0a58049007231d4039c00f1f650126024814a80bb00d48729672809b3c4401c8ebf02621532021c0c3024d00e6021814f006700fc7768107008600cc7d380f9007201341ca81390259013602180331f4e03e40888157007e3bb47d5940b1f663e942858389296a0f8c2b884390bf208ba01cc039017e3eaa01cc043018200fc7768107008600cc7d380910072017406a80d91c7e3db402682e11f4501360198fa70086055c0538fb50eae1e2c3a8803f1dda01cc7a9808d1f4a0e2402694b31f1d) (ReplayFast.packedGroup 6 0x2a4c480810c822f4b2c94b8a8482172a0c0228a93022e042c34485d51521045e2038a732afa46c455e807724ca2a42088c04514e62a4c9a2892112a6210454386a91ffa2a345ac95a1054229fa085d345109220343de85e3080e4e5c417895c820f0c040228a8f1526260c0b18033058e0b545488689268a211c42087fd218a3ff4aa990752baa2a3454392231529040e0228ba880cf286c0338a2e81f32edc022c0452bfd03de35286c481df1a9c1968c67223e365c51f87e314be187c0c140d9817200ca06ad167152102ee51f806716a101a63259325061501169b080bb00320114279902900d102ee9b0850f008a596418380d50176158a06ad4eb284e0e6a04fc6c90ddd01d637886f30caa195c2d9807505d102660ef8271057502461cb80f9003d02361d08353122a4eba041c39919b101ce9298045011d01ae27984d509e657fa023d5ff09a901160238307008a00ca034c02b0015011e9ad81d1008e01a48148a1680d340a4034804703a22f8c5e29361088e0e7c0e0964500322a8c5fd848f0d260ce43e58cfe80d3134c9b04047ac8a011c1838034808f0744034804714820be455b406994b20be4545404783a2011c17c8a08808f07444f48aa7008e550a02ec91d1401014e35090d68057014c0198069058e01740298035000206e40de80ef05a202e4039802b02a24a4c047402b806a01ac27181ef25ea00ac0ea812b058501ce029801513060ae40189065031e19d41ad85db22ea1212035d58b01062b6c82095db05f22b9c53c8a7b14fa264c478406980a6000400a81bd1b3e06546798d9301dd0176029808880ab3f1412a8e9480a7014c0c781c1061e0054183800109aa384a029c001061e0054009845b1df63e6c01dc13f0a8500de13480731f41005601b819100020054134805d0316064c0de80f713da00144c18adb007600ccac58053234a264c05e82f91ac60acc1d24053810600d201dc18b0322000400a82690326017407b8983006e0c3c183803d2b162bb44e780130c5e3a5c78e8a39127a2bba01bc19100020054134805d0316064c0dc81bd01ee27b409b802525de02dc4bd40158322064c0e08001037201a41878005002a4bbc09b806b00560b0410792f520e2413c0ef8079047e054401d95c30b0e0d1481085db01aa0e44112401580d2062c0c9830f00ba06440e08001007a004c02980551d2e3c747cd8f4704aa03640488e07041200dc140873f0c5600547f8814d0c923fe420b8fde80ab06440c98001041e4bd48278055047d01ce21988de80db1734b024069832601a4036806900ba062c0c98001037a01cc0f78213006501ce97a912705423d92036d225249200ca034c06d0065015601d85d902a2188c11686b906ba027c0348055090501b60c880010326062c0de806d00e600ec01a9233011901ce9de91271b2501b60778032800f01b45d0807301322e8c35588e911da001c5cf8689092e037c90e84f724561ff445a80e50d861b1c1c18302800f01b45d080991746280c3558007173a040c5a182fd000a0b5454584bd0182182c0fd81771735040e0368ba1140617fc1808034813301b45d08007173a459c5cf8689020e159404c83fd02061fbc39284191405041e0368ba11162314c039410380e6001c5ce91672c522e7a04cc007173a459c5cf806d17420ccc8d68b5480e7001c5ce8b8f00e611345014073800e2e7438d845b00da032c501406d800e576c5ce400780da2e3c0038ba3059e562c5b291091706101c5cd87bb09222dd2036c007015e2e8a003c007171e040c4208a0300e64a045cf806d02ca2e82036c007171e4d8403684cf16a9001e0818841140601cc302809903a240a45cf8b432d0e059c0dd830910ae0724573880916ca13ac0034103940601cc8628ffd2baa2e7c0e886b317420ae462e8b42800f03340038b9a80e72e0c0398b9f2b9e214c0e8872501332e849668a8a80e72e0c302893d174240a46a38b4280db280c5ba8a8b052e40a45a1405789ba0d9409283f3090a0644154400d801a000c2659064801b015c006815925e2495a006c29b000a0afc161809905a609ac0e74003800a1bf4039806d00060a6c01988dd05a60a6400680010396419205cc2d305a2007a039c29b229a127401988dd1ed219d42ed82d3003e2efc018406da0ca08d411980550bb600c45df829b00da02e407c807281ef32d473682511ce902e611a823300aa176c0188bbf00da008c18d406d85a600ca001c0310006056c4034003a0ca17449dd83950536001415f82c302c2016c10c801f0172000c0ef80f9285e13048ad806c81e7087446b404581de1af40029361201a46942e085c70bee57fc00c80a502c24d84027800f022e0fc40228a0681df03bc000830f2082004c94995db26b6277c9628a07047a09e482f913913d903be18780350002023c4c19253245206344f68b3d09c503ae13484e313d9039e0f4864c81c71a4491686ab231a037442987c30e4a060494b40df908e215480340dd8f8e1f247fe8847200d036e0008012813f08c404f826704dd035e187803481ab0dac1fd843681a717e41c883990821031600e8001018a11340f040c59fea034c0628001003a030c60440d38002007406194a31b9e0316062800113060b9427980190516002a062c001284e006417240c3801e0782060c01d0639))) (q (q (ReplayFast.packedGroup 6 0x6f411d8cf3008e379a05ac017037a005401c80b480cb005c0de80150072019405ac18f031a00040044065802e000404a892b00ca010c11d804680cb06f401c80012b3a0b3c0d5845f00ca2b6c5748aef0272059c6ff4095837a08ec000815f012a0c5407340959a4a005c0de8e59012a000400a80392b3a08ec0d59059016a010c0c140b5837a08ec82c80170002005401c959d035606340c14095847612e405a823b037a599c00a8017000206ac0af80e70072041c04a8182816b06f400b823b0002396401c8269032a4afc0c681ac812b041c05a40398356057c01c81af012a083c4e041af809a0b020d6c1071bcd06ae0e0802b05aa12e2056c0ad00ad066627081a082931fa4426907e80eb059c62e907700e90506acd814b16a228945228cdf148101ae0358c2481df028c06ac04113fd031e0478034808305344fe962f0081026634880dd08a901060208a0c811b194c2d7407f84f2015a020c2cf008201fc3579109011a28bc52f80c71bad023622d85d280ff0104167845b015e280403f8bad145e125c077407f80fe02bc5009109059e27dc2f18e3b013228c453084070a4a02344b882dd0a65026603f85e3015e280488482cf0d121a9c24b81990dde211c3fe86c30ada28b44b48a3c80831864020807f08b627dc88081ad05f6015a03fc2cf028e02bc5009109029201fc09f84070f7612440a5407f859e051c884814906a618340578a010082053c24b84490f76168c3ea83fd0a4e0502020c6af000f0534003804113d9001e00389ff0ce20ee416a925f007a0a9c259807f013216aa003c00722ce2832003c9f701aa214c392908f000e164c68140d5a31a2d644fd80d513d9066e35882430db50296052824483331a242f193451082431411c89fb218a0e8488f84c90cbe0b741774197aa66225ca84413183820112058c057141204c40588301139e3f1c0cb8131806a0bfc098419780de028a058c2cf14122bac0578b9502623a6c058413591ee260a08bc0932299042e852872520fd040e028831c815f250c273871901261c6c05784f30016281a066d5032b19024e0ec86af22e2045c35a86af012605345028a091862042a049c117019a0c0404986b5059e00d417f81031bae04d208bc0cd01261abc24b8a0902620bfc08b8841218a125c87582cf16d5042e16780cd01261abc2f88003175a3bfc5b440ad815a042a0c8c31b031a138a049c0930d6e06cc35b80af2d162e1a049c0570322000c35a86b70cce065c96682ff10921ddc40681990336327c0498b1d2c020ad41dd854116a608dc64d419b833206440cb92cd1092203427986b70126066c2b685d70a822c4a0cdc0030d6e2e1a049c1970cee13cc357809283331abc35b8b888127024c8ec41978d6e27fa0c8c6b702a5000e91483010006132c0068313006503ae0208cb681ab0074067862d0b123e8200bc017038a40da00bc1c10972022400b830f008a011c18a8195031e000407580d500263a547e28ff71e363e64319820d1471039e073834883073a34274841e802f060c00b84f3011212e200bc0170196002c284926a83070704023818282d33ff40c8816101f205a438541919ffa2c245d8923526a5060e64282af002a05f60008e1282f7028c7fa4127824e1a3c62b4045808a06aa0bbc0451a1101260228048811f011404740b3808a02ca0b9c045080905be02284b082d3011429040cb808a032a0b2c04521c50586022911a82bb0114860407d808a01f20adc04513ad05660228b4a82a701145c54151808a2f5a0a7c04514d905360228a0a829701145214149808a298a0a3c045146505060228a20827f0114534413b808a29c209cc04515d904d60228b6c826301145d9412f808a301a096c04519a504a60228bae824f01145984125808a3182091c045185504660228cd68223011456c410d808a332a085c04516b5041e02284d68103011404040ff808a136206ac15f0071025e04b84ca801b0c0400640b5831a010a032c00109c5015e02280cd1512015c05a8a83083a2a040328a8f01aa2a541248a92816b011454980d5152a01946448a8e80af01145498065151e015c42987250219015e06a8a9500ae03fc543405780ae214c392811080af011406a8a95016a03345448a9300ca2a3c2f190ad1506015c54686a914e64af40838992816b011454980d5152a019454785e3019a2a240858a87215a2a0c05a8a8d0d525a14088c04515260194547810da68a1a44542410b808a2a4c08588530e4a045c929808e8217035454a80ff80ca573c54740b585b642f41b284dd0361019602280cd151218ac06a8a95152607040328a83084a02d49ab848f05062a443519221150e07cc07f88b105d501960668a8902162a4403289de8217035454a8cc1150903560668a8901aa02bc54740d5819a5a2c54440cd82162a3c066948f01a9042e08580cd950a01140668a8f152a2a4c0868a87239a486491e87b910a61a8c3548a8109522a4454685f90e0e43fc3c68a8306a20e841ee83fd274903360228a95152604345438dff1912058c5418a850d22486408886a9019a2a32086c045152a1aac54992191509035606a8a8f02170b3c08540d5808a18645438a9302322a040868a8301aa0e8424b8a851bae2a3435a91f08233011454991ad23562a4434781351515043654380d5008a) (ReplayFast.packedGroup 6 0xbc5c3805b002201345d6812921fa13cc22791cd0fde13dc0728835059e488c5b488f911ea2e942ee84030d4a03dc0a1830300bd016608f834300b100be03080110d4e1ab40178bac80c3016c248844502521a4403280670f8601cc3e887ef08c213e403092c280e71c94046882a80cf1f1c3e48735108e0232032c05b0922111409486910526019403380730f861f1c3e487cf0fe21184811813d021203949e1407389224b0c082924b20d61f4c072936680cf124427c92a10fe24b0c07040658252016c34880650f86018409092ad246e1fc417b87fd032e40645d6406582521f1c3e490c5108e4432030c05b0922111409486910f86557c0c0872a802304a402d8691176201842228491245a1aac04c80dd243a037c0a18c4720461f4c1bd80e520f61184191810120d6038c0c0929710823ff487b801080c32e1c03081291762417409482b90d424862030ca07176204a494b8841218a01d49468acd168d016e02d8a0680bb070405280d48043008418d405b972602bc065805b060202d4094405ba5022eb40578129176233045b48b4705fa153c0b38ae9011654545ab40598bfa05ac441839723d5012e00694e7053603cc1484021804602bc023804b054600c49dd800d00460b3c05780590042016c07d930f00ca1a0c21e405b8096016401880290046024c02d83290a89016eb37947e80b3012c01182cf29ce003403380af086e01746ee8fbd0166130c4f68615017626a412b91968097008cac580d48047008c03980348047000400e80a5008e27b400e8fc504c63f1400093bb00622aa40148f6104b23a54076917f01a100764fe89ff029a58bc506400d801a008c0838ff500960314077801d000200340208023020e0934a89917108b630947f38f351be611bc2368edd1df2165409e80591da9012e06280ef003a000400680410046041c12686430c8218f402d83191fea13ac04a814105660202011c00d00820004011831905a60992011c0c501de0034020828913da044408b804b0266008c1a0803113ee0184506404b822e17e40068041021a0f4c996809d00960bb204ec00d022200041448117052a17e400e91710082171498b83cb07a602741d58327033a05c408780d2822f00340234111801a010406280ef003a0004023824c821b0004717400d818a0004052800d01a903be08b948f01a9034e1478001040202e421580d31849016e000805b0631039e2568018816b00d417f8056810304d44fb8049006901368b3871d009a499403b8b8680d7011c612404da4ca02bc38e804d00661abc884904705ae07d436b87170c4a40fc073802e806700cc020831c805f1c7401786af0e2e1894884916700ee314408680b5101e2b3a017c02f016a1c74357904724ee4424373808100d6004c4dd84e3032a0c7436981110b86094407741118da6170c4dd821480d71abc08887170c4a02bc240800100d5020635780050db100be08880b50e3a1abc38b8625208e49dc88494b527fe0dbc98c802f0dc2541c271800101023092088c0af0b9502d638e85d3016903be7e08fba816b1abc38b8625208e459c8848b2b1616049c5928dd70a721a5c90b4065977e11e2029c0471fc100fe337831d055a00fc026404180ca014c0208289018a27b4030c3090c26277c030814c80cb019402080c513ed019602080010019014e02080c500c90106022804100a6028c032c0651419014e02280410146014c09f8045175a02d427586a301460bdc4f382f3097902d602280a302dd014e022804101460bdc500805306020352029c60509d6014c2f18fd9215a28c2029c14f028e40b40a54041808202d407785e304ea0bdc379852d108215947fe80531a0503be17b8301007a03540ac81531a6e573a073c047091902d60208301140e04a417b8075168d0106032804500820c045fc85b10365010603280e7016a0104358827505ee0c0401e8d03141a159407c86f31c2221042da90c501de43a45f840ef9a06159413a8e110b6a530a073c06517610106032804102320c045358c0103c62b4a020c065008202d62f185e702210106032804504ea0bdc073818501de02d43f78123025a13ac02085b50c0632fc652812522d1010613a8065061a0bdc31b85650dc2123c0978ad1197e32940a4916909f21dec42090c521d241d42de824702ea0c04020412f8ace2e8a096cc4f204a43cc62a4123861a1a5c01f80ef00ca0bdc09185b50c062b4465292cb024b41dc8744123861a1a5c01f80e704ea18ec31b963907fa1594370804500ca13c467390370522033c5ae92cf206903be13a80e7030a0194022830d025a049430184eb0c7618dcb1c83fd0aca059409186e102fe0e9c673903710723a0c14840e780ca207c05a82f7060204ec3c7812e816b1c942f1935080cb562c03280c5022e035204ac645071e19a2032d58b061a02548268d671d0e019410f91090b4a1a5c0df82df059e11e49db86af0dce00042ca815d020e2004ac680d4812b0c04ac580ef0089019625d86e080ab00ac026c0391cb208ec0d58065009a011c64280d5000204c4a77819513da015400940658476308201cc23b097206ac00b81bd012a019405a803305ee057c002819b007200040ca826908be08ec0d9848f0352339c18a8ea501ce0e641a286db12821a840b487ed1a7102d605a8015002e)) (q (ReplayFast.packedGroup 6 0x34405c40058022002c01080ff00ea013c9bc8019095603940028001284e123c00d809b003a05c408d808501d237a4034805901da03142e685650a7a047403d82c10d420bdc16380151326273c0b086890be2027a00ac00100220064a13809b0016013c0109379095600740b8811b010a03a400782f4802301bc0088001284e0b12008c001001601bc28d80b311525632000c0110002002c16a80c100160c3c02a8024800300a40088001061e015400b81c1014645c406d83790aba06e400a801f092e00ec0bc40178052004400b81c1014500a60178029005a01bc28d402d801600b499c80c3034500be01680010a5d004600882f1018d00462e885d90016004407a809680230044016c00119dd0046008800b016a016a008c001005a004402981c1005b002c00685d10bb21724000802900d200c406f4029801603840008dce802303c491940018002004413e80110002143c01093df0331007e4c1800b004a00ac0de801501a600345c481a71f8e07944e780a7019e021c1b6801f014a07aa00bc1bd002a33ca008c047000300440558029000200ac7fa802d002e13c2016c0f10059005e00080f100161b9c03e8017017a1724017402d8016024c05e4029838202aa013c09d01c1004689281c100223fd400580a1004e00ac2784027801601d400bc00b013a028c03e80010052019a008d1250056004402192ef034d00460ab800b0022038c09582af03260014005802d0226005c27586b3028a18c445e80810095005e157800b002e009605a86e080170094037800a804313cc010400b804a13cc0058021815e032a005c021004a009c9bc800b25e207040d04021a7be002e01281c1004a008401384f300164de4019801901ce123c25580af007a00fc0208c0921c254b2020c30d01760e6a01fc31b00260c7417b80b100fe0b1c032869f0d121a8c9c8403d800a014408180b901920a1c0d1915b00da10d2019c027004a146c11d8514806303d440a4027804a13cc0378027058a00c403b80ca806300940378027058a013c01980310b361642019c02500de009c162804f08e600cc012806f0086067a019c02500de009c162804f0063509c0664027838200960138025008a028c0c7803524ae023a013c0471fea00c4013803d192200ca01ec027004a028ca138c74806700948b84031804a05ec6454027a24a420c01280a32a590096012867505aa00cc02a925e804b011c01f8005004a1acc6f9816c804b00f40448025055e4bbc013804702f9009e0128089055e00ca012c025004e00f4677402780aa0b540128001037a00fc3708221047e0dc40dc8091002a0b0400286dd0aa600f455980711dc6383406d83bf0c5e0de405f88a6804b00fc044802500aa03c418782c1016e009c370822100610096020803d01124ce40ce8155026e009403180b6808301048f0803d0b21010603581b2807f02241528041007d00f616a8089008200f401f831d0582062c0c7818d00f2002201ec0890602022401e80890082509c026926501120bdc09081630352061c3b0884d26a601240ac404d855e0c72025d16506d20e3436f404981f239ac0a9403183be166411f4029837a004403980d88047001c0ad82ff05f20542010c0070007000c00ec01d0095000e00092530536260c9148301046615dc0c88002803b070418080ef0382008400e84f300c24eec01882a30052001c0658005130648a404485c9124a23dc02f81dd0106047a010c4f300c20c0400381db019500760378007829a001c06a801d00460c7c0108b890d12260c0b1925880430074011832b2745007600e800701d60352003c02100460074003804d09460124ada90f7056227ea024c9f710a60124085404d804627dc02689de8043008c01084a324a6260c4f681630c26119a011c01d141a008c04c80d480470184506401d80460354030801c8047008c010c02b007a0082011c05d00c2008a02ec08d00ba13ac022408dab1628340a685e3215a03ca045c00d0639021680a822100b1020e041808c803f022c042801e81e724f451840ef801a0c6a003c0d50d66001a03fc07f0271019602b827915dd017e31580648023017c00840eb81d60042003c0070021025e04b801080d301a400840c181820042061c0c3002100de01b80108037006c00840ed860a0042072c2850021038e20d8010801b003400840e183c2004206fc4cb002103760fb8010814f029c00840d38e360042068c0fd0021031619b8010805f00bc00840bb8c56210a05ac1fb0021016e02d80108167582400840a5a0120042050d531002102768b380108133523c0084095a12e0042049c92b0021023631585a88117163400840858b160042040c589002101f630c801080eb17e4008407388560042033c64b0021016632680108007000c4f6829b000a0c049148983277600c415185c90ba2176c050857700ce0d8c0158085009601bc13f805900cb4e1407f94f71d3a509caf6404b930648a405083010746012c8c78c8b00ca041a033c06113da032c2798983245202841808067031e512402394cd04f5019e03080cb09e6260c91480a106020e8c743804b231e03b4701806500fa322a032c0471339018604992af2451012e180804a80bf01bc2c0405b801a4022026c2fb036d00be2fc85ba802300445bc402380560c0401183a28023) (q (ReplayFast.packedGroup 3 0x34a002c001001200140224009800a002c00740018002062c005800d031e06f40dc818d001201d4008830f01b600dc000800b26560374171401180020634005818f001202540158039002a034c0b1803502ee05cc0e480228013023c000800b038200ac01c80152b9600240da80ad020e393a004c1a90002058c0c7800b01a60704425875f030e04840c488412066035c0c681b9037a062c0068013006e002400892f5020e02a479c8fc5242a3a5200ac2d50049004659c80111c162b72008c00102c6406c02b400f81c20b5406040058022008407f800b001e001400c84ab0002456c0d2811508d21514aa2800d0116) (ReplayFast.packedGroup 0 0x380030016000400280af004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30170 : (runProg 6 (evenMask 217) (s30170,get4 s30170 0) p30170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h45 h46 h47 h64 h78 h79 h86 h90 h91 h95 h96 h106 h109 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s30170 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),(R (R (R Z4806 u27 27) u78 78) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2033,Z5583,Z2033,Z2033⟩,⟨Z2806,Z6725,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z170 68),(R Z4034 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1207 u32 32),(R (R (R Z5090 u27 27) u86 86) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2235,(R Z5779 u106 106),Z2235,Z2235⟩,⟨(R u121 Z2943 121),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4361 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5249,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2481,Z6042,Z2481,Z2481⟩,⟨(R Z3208 u128 128),(R (R Z7306 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z664,(R Z4579 u106 106),Z664,Z664⟩,⟨(R u4 Z1836 4),(R (R Z5474 u27 27) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2692,(R (R Z6398 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3553,(R (R Z7681 u64 64) u128 128),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),(R Z4847 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2060,Z5689,Z2060,Z2060⟩,⟨(R u117 Z2844 117),Z6783,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4142 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),(R Z5111 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2261,Z5808,Z2261,Z2261⟩,⟨Z2999,(R (R Z7052 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z440,Z4405,Z440,Z440⟩,⟨Z1659,Z5284,Z1659,Z1659⟩,⟨Z2507,Z6142,Z2507,Z2507⟩,⟨Z3319,(R Z7431 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4668,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R Z5497 u27 27) u91 91),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2713,(R (R Z6489 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3633,Z7746,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3873,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,(R (R Z4865 u78 78) u106 106),Z1090,Z1090⟩,⟨Z2082,Z5723,Z2082,Z2082⟩,⟨Z2901,(R (R Z6853 u47 47) u95 95),Z2901,Z2901⟩⟩,⟨⟨(R Z302 u15 15),(R Z4214 u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u90 Z1338 90),(R Z5163 u86 86),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2293,Z5858,Z2293,Z2293⟩,⟨Z3072,(R (R Z7142 u47 47) u95 95),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z555 4),Z4497,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1739,(R (R Z5424 u27 27) u91 91),Z1739,Z1739⟩,⟨Z2608,Z6226,Z2608,Z2608⟩,⟨Z3386,(R (R Z7530 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4705,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1961,Z5526,Z1961,Z1961⟩,⟨(R u117 Z2737 117),Z6562,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3692,(R (R (R Z7790 u64 64) u95 95) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3963,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1162,(R Z4895 u78 78),Z1162,Z1162⟩,⟨(R Z2212 u47 47),Z5752,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2927 57),Z6934,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4334 u27 27) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1461,(R (R (R Z5212 u27 27) u91 91) u106 106),Z1461,Z1461⟩,⟨(R u79 Z2434 79),Z5966,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R Z3103 u128 128),(R (R Z7201 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4552,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1803,(R (R Z5455 u27 27) u91 91),Z1803,Z1803⟩,⟨Z2663,Z6310,Z2663,Z2663⟩,⟨Z3458,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z917,(R (R Z4757 u78 78) u86 86),Z917,Z917⟩,⟨(R Z2003 u47 47),(R Z5547 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2754 53),(R Z6662 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3735,(R (R Z7832 u64 64) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R (R (R Z4810 u27 27) u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2039,(R Z5653 u106 106),Z2039,Z2039⟩,⟨(R u53 Z2810 53),Z6733,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4044 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1217 96),(R (R (R Z5095 u27 27) u86 86) u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2239,(R Z5783 u106 106),Z2239,Z2239⟩,⟨(R u57 Z2947 57),(R Z7018 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4366 u27 27) u91 91),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1568,Z5263,Z1568,Z1568⟩,⟨Z2487,Z6062,Z2487,Z2487⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7349 u46 46),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z676 u46 46),Z4595,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u68 Z1851 68),(R (R Z5478 u27 27) u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2697,Z6418,Z2697,Z2697⟩,⟨Z3585,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R Z4852 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2067,Z5706,Z2067,Z2067⟩,⟨(R u117 Z2848 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z237,(R Z4166 u86 86),Z237,Z237⟩,⟨(R u90 Z1320 90),(R (R Z5138 u86 86) u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2268,Z5813,Z2268,Z2268⟩,⟨(R u57 Z3010 57),(R (R Z7067 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z464 u26 26),Z4417,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u65 Z1694 65),Z5302,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6158 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3341,(R (R Z7457 u46 46) u95 95),Z3341,Z3341⟩⟩,⟨⟨Z758,Z4678,Z758,Z758⟩,⟨(R u117 Z1903 117),(R (R Z5501 u27 27) u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2717,Z6510,Z2717,Z2717⟩,⟨Z3642,(R Z7759 u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3877,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,(R Z4872 u78 78),Z1101,Z1101⟩,⟨(R u57 (R u45 Z2095 45) 57),Z5737,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨Z2908,(R (R Z6873 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u79 Z315 79),Z4244,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),(R Z5177 u86 86),(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z5862,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3076,(R (R Z7157 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u4 Z563 4),Z4507,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1761,(R (R Z5428 u27 27) u91 91),Z1761,Z1761⟩,⟨Z2623,Z6254,Z2623,Z2623⟩,⟨Z3417,(R (R Z7566 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z814 1),Z4715,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1968,Z5531,Z1968,Z1968⟩,⟨(R u117 Z2741 117),(R (R Z6588 u46 46) u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3710,(R Z7800 u47 47),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z3990 u27 27) u78 78) u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1176 u95 95),(R Z4899 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2219,(R Z5758 u106 106),Z2219,Z2219⟩,⟨(R u121 Z2931 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4345 u27 27) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1472 u61 61),(R (R Z5218 u27 27) u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2444,Z5986,Z2444,Z2444⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7244 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u45 Z619 45),(R Z4562 u106 106),(R u45 Z619 45),(R u45 Z619 45)⟩,⟨Z1814,(R (R Z5460 u27 27) u91 91),Z1814,Z1814⟩,⟨Z2668,(R Z6334 u46 46),Z2668,Z2668⟩,⟨Z3472,(R Z7649 u47 47),Z3472,Z3472⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4765 u78 78) u86 86),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2012,Z5553,Z2012,Z2012⟩,⟨(R u53 Z2758 53),(R Z6678 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3741,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1002 68),(R (R Z4816 u78 78) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2047,(R Z5668 u106 106),Z2047,Z2047⟩,⟨(R u53 Z2820 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4048 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1231 u86 86),(R (R (R Z5099 u27 27) u86 86) u91 91),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2243,(R Z5787 u106 106),Z2243,Z2243⟩,⟨(R u57 Z2952 57),(R Z7028 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4380,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1646 96),Z5267,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2495,(R Z6086 u46 46),Z2495,Z2495⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7361 u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u79 Z736 79),Z4604,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u68 Z1859 68),(R (R Z5489 u27 27) u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2701,Z6442,Z2701,Z2701⟩,⟨Z3593,(R (R (R Z7704 u64 64) u95 95) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),(R Z4856 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2072,(R Z5713 u106 106),Z2072,Z2072⟩,⟨Z2875,(R Z6826 u47 47),Z2875,Z2875⟩⟩,⟨⟨Z250,(R Z4184 u86 86),Z250,Z250⟩,⟨(R u90 Z1327 90),(R (R Z5148 u86 86) u106 106),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2276,Z5843,Z2276,Z2276⟩,⟨(R u121 Z3027 121),(R (R Z7081 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4470,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1712,Z5308,Z1712,Z1712⟩,⟨Z2576,Z6174,Z2576,Z2576⟩,⟨Z3355,(R (R Z7478 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4682,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1924,(R (R Z5505 u27 27) u91 91),Z1924,Z1924⟩,⟨(R u53 Z2724 53),(R Z6522 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3671,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3881,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,(R Z4887 u78 78),Z1134,Z1134⟩,⟨Z2151,Z5743,Z2151,Z2151⟩,⟨(R u57 Z2914 57),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z330,(R (R Z4316 u27 27) u91 91),Z330,Z330⟩,⟨(R u96 (R u90 Z1431 90) 96),(R Z5186 u86 86),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨(R (R Z2395 u106 106) u109 109),Z5867,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3092,(R (R Z7166 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z577 68),Z4520,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1765,(R (R (R Z5444 u27 27) u91 91) u106 106),Z1765,Z1765⟩,⟨Z2645,(R Z6278 u46 46),Z2645,Z2645⟩,⟨Z3424,(R (R Z7587 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),Z4719,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1973,Z5536,Z1973,Z1973⟩,⟨(R u117 Z2745 117),Z6630,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3718,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4004 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1180 u95 95),(R Z4903 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2224,(R Z5770 u106 106),Z2224,Z2224⟩,⟨(R u121 Z2935 121),Z6976,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4350 u27 27) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1497 u95 95),Z5223,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2448 u109 109),Z6010,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z7264 u64 64) u95 95) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4566 u106 106),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1818,(R (R (R Z5464 u27 27) u91 91) u106 106),Z1818,Z1818⟩,⟨Z2673,Z6350,Z2673,Z2673⟩,⟨Z3503,(R (R (R Z7659 u64 64) u95 95) u128 128),Z3503,Z3503⟩⟩,⟨⟨Z966,(R Z4777 u78 78),Z966,Z966⟩,⟨Z2024,Z5558,Z2024,Z2024⟩,⟨(R u53 Z2762 53),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3760,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3809,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R Z4825 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2055,Z5675,Z2055,Z2055⟩,⟨(R u117 Z2834 117),Z6769,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4130 u27 27) u86 86) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1256 u26 26) u27 27),(R Z5104 u86 86),(R (R Z1256 u26 26) u27 27),(R (R Z1256 u26 26) u27 27)⟩,⟨Z2254,Z5801,Z2254,Z2254⟩,⟨(R u121 (R u90 Z2976 90) 121),(R (R Z7036 u64 64) u128 128),(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4397,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5276 u106 106),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R Z2503 u128 128),Z6106,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z7392 u46 46) u47 47),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z746 79),Z4611,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u68 Z1864 68),(R (R Z5493 u27 27) u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2706,(R Z6478 u46 46),Z2706,Z2706⟩,⟨Z3606,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3861,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1079,(R (R Z4861 u78 78) u106 106),Z1079,Z1079⟩,⟨Z2078,Z5719,Z2078,Z2078⟩,⟨Z2882,(R (R Z6838 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R Z277 u86 86),Z4197,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u90 Z1331 90),(R (R Z5156 u86 86) u106 106),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2289 u106 106),Z5852,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3039 121),(R (R Z7127 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z546,Z4478,Z546,Z546⟩,⟨Z1729,(R (R Z5419 u27 27) u91 91),Z1729,Z1729⟩,⟨Z2585,Z6214,Z2585,Z2585⟩,⟨Z3375,(R Z7508 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4692,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1949 u46 46),Z5521,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2731 53),Z6542,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3682,(R (R Z7778 u46 46) u95 95),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3885,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1146,(R Z4891 u78 78),Z1146,Z1146⟩,⟨(R Z2162 u46 46),Z5748,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2920 57),Z6910,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4326 u27 27) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1439 96),(R Z5192 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5872,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3099 u128 128),(R Z7184 u46 46),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4543,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1789,(R (R Z5451 u27 27) u91 91),Z1789,Z1789⟩,⟨Z2659,Z6294,Z2659,Z2659⟩,⟨Z3430,Z7610,Z3430,Z3430⟩⟩,⟨⟨(R Z885 u26 26),Z4728,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1977,Z5541,Z1977,Z1977⟩,⟨(R u117 Z2750 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3726,(R Z7824 u47 47),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4016 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1186,(R Z5069 u86 86),Z1186,Z1186⟩,⟨Z2230,(R Z5774 u106 106),Z2230,Z2230⟩,⟨(R u121 Z2939 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4355 u27 27) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1508,Z5231,Z1508,Z1508⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6022,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3204,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z657,(R Z4574 u106 106),Z657,Z657⟩,⟨(R u4 Z1828 4),(R (R (R Z5469 u27 27) u91 91) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2681,Z6370,Z2681,Z2681⟩,⟨Z3533,(R (R Z7666 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨Z970,(R (R (R Z4801 u27 27) u78 78) u91 91),Z970,Z970⟩,⟨Z2028,Z5571,Z2028,Z2028⟩,⟨(R u117 Z2782 117),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3775,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3784,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2035,Z5584,Z2035,Z2035⟩,⟨(R u53 Z2807 53),(R Z6727 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4038 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1213 96),(R (R (R Z5091 u27 27) u86 86) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2236,(R Z5780 u106 106),Z2236,Z2236⟩,⟨(R u121 Z2944 121),(R Z7013 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4362 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1530 96),Z5257,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2482,Z6046,Z2482,Z2482⟩,⟨Z3209,(R Z7328 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z666,(R Z4583 u106 106),Z666,Z666⟩,⟨(R u4 Z1837 4),(R (R Z5475 u27 27) u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2693,Z6402,Z2693,Z2693⟩,⟨Z3581,(R (R Z7682 u46 46) u47 47),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z4848 u78 78),Z1023,Z1023⟩,⟨Z2061,Z5695,Z2061,Z2061⟩,⟨(R u117 Z2845 117),Z6787,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4154 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),(R Z5112 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2264,Z5809,Z2264,Z2264⟩,⟨(R u57 Z3000 57),Z7053,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z453,Z4408,Z453,Z453⟩,⟨(R u1 Z1663 1),Z5294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6146,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3323,(R (R Z7433 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4674,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R (R Z5498 u27 27) u91 91),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨Z2714,(R (R Z6490 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3635,(R (R Z7747 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3874,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,(R (R Z4866 u78 78) u106 106),Z1093,Z1093⟩,⟨Z2083,Z5724,Z2083,Z2083⟩,⟨Z2904,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R Z303 u15 15),Z4236,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u90 Z1339 90),(R Z5164 u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2294 u106 106),Z5859,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3073 u64 64),(R Z7148 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4498,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1744,(R (R Z5425 u27 27) u91 91),Z1744,Z1744⟩,⟨Z2610,(R (R Z6230 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3390,(R (R Z7535 u46 46) u95 95),Z3390,Z3390⟩⟩,⟨⟨(R u96 Z803 96),Z4707,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1963,Z5528,Z1963,Z1963⟩,⟨(R u117 Z2738 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3694,(R (R Z7792 u46 46) u95 95),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3982 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1165,(R Z4896 u78 78),Z1165,Z1165⟩,⟨Z2213,(R Z5754 u106 106),Z2213,Z2213⟩,⟨(R u57 Z2928 57),Z6940,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4336 u27 27) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1464,(R (R Z5213 u27 27) u91 91),Z1464,Z1464⟩,⟨Z2435,Z5970,Z2435,Z2435⟩,⟨(R Z3104 u128 128),Z7220,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z599,(R Z4553 u106 106),Z599,Z599⟩,⟨Z1805,(R (R Z5457 u27 27) u91 91),Z1805,Z1805⟩,⟨Z2665,Z6322,Z2665,Z2665⟩,⟨Z3469,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨Z924,(R (R (R Z4758 u78 78) u86 86) u106 106),Z924,Z924⟩,⟨Z2008,(R Z5548 u106 106),Z2008,Z2008⟩,⟨(R u53 Z2755 53),Z6666,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3737,(R Z7834 u47 47),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3795,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z989 4),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2040,Z5654,Z2040,Z2040⟩,⟨(R u53 Z2817 53),Z6738,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4045 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1218,(R (R (R Z5096 u27 27) u86 86) u91 91),Z1218,Z1218⟩,⟨Z2240,(R Z5784 u106 106),Z2240,Z2240⟩,⟨(R u57 Z2948 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4367 u27 27) u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5264,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2489,Z6074,Z2489,Z2489⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7352 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z732 79),Z4596,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u68 Z1853 68),(R (R Z5479 u27 27) u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2698,Z6422,Z2698,Z2698⟩,⟨Z3586,(R (R Z7687 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1043 53),(R Z4853 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2068,Z5707,Z2068,Z2068⟩,⟨Z2859,Z6798,Z2859,Z2859⟩⟩,⟨⟨Z242,(R Z4176 u86 86),Z242,Z242⟩,⟨(R u90 Z1322 90),(R Z5139 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2273,Z5815,Z2273,Z2273⟩,⟨(R u57 Z3011 57),Z7071,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4418,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u65 Z1698 65),Z5303,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6162,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3351,(R (R Z7458 u47 47) u95 95),Z3351,Z3351⟩⟩,⟨⟨Z773,Z4679,Z773,Z773⟩,⟨(R u117 Z1907 117),(R (R Z5502 u27 27) u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2718,Z6514,Z2718,Z2718⟩,⟨Z3647,(R (R Z7762 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3878,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,(R Z4873 u78 78),Z1129,Z1129⟩,⟨(R u121 Z2123 121),Z5738,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2909 u128 128),(R (R Z6877 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u79 Z316 79),Z4250,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z5179 u86 86),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z5864,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨(R Z3078 u64 64),(R Z7159 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4510,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1762 u106 106),(R (R Z5429 u27 27) u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2634,Z6266,Z2634,Z2634⟩,⟨Z3418,(R Z7574 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z819 1),Z4716,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1970,(R Z5532 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2742 117),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3712,(R Z7804 u46 46),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z3992 u27 27) u78 78) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1177 u95 95),(R Z4900 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2220,(R Z5759 u106 106),Z2220,Z2220⟩,⟨(R u121 Z2932 121),(R Z6967 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4346 u27 27) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1473 u61 61),(R (R Z5219 u27 27) u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u79 Z2445 79),Z5990,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3158,(R Z7253 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R Z620 u15 15),(R Z4563 u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1815,(R (R Z5461 u27 27) u91 91),Z1815,Z1815⟩,⟨Z2670,(R Z6338 u47 47),Z2670,Z2670⟩,⟨Z3489,Z7650,Z3489,Z3489⟩⟩,⟨⟨Z950,(R (R Z4767 u78 78) u86 86),Z950,Z950⟩,⟨Z2014,Z5555,Z2014,Z2014⟩,⟨(R u53 Z2759 53),Z6682,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3756,(R (R Z7842 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R Z4819 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2050,(R Z5669 u106 106),Z2050,Z2050⟩,⟨(R u53 Z2821 53),(R Z6760 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4122 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1235,(R (R (R Z5100 u27 27) u86 86) u91 91),Z1235,Z1235⟩,⟨Z2245,Z5797,Z2245,Z2245⟩,⟨(R u57 Z2954 57),(R (R Z7030 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4384 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1649 96),(R Z5268 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2498,Z6094,Z2498,Z2498⟩,⟨Z3254,(R (R Z7366 u46 46) u95 95),Z3254,Z3254⟩⟩,⟨⟨(R u79 Z738 79),Z4606,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u68 Z1860 68),(R (R Z5490 u27 27) u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2703,(R (R Z6446 u64 64) u128 128),Z2703,Z2703⟩,⟨Z3594,(R Z7719 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3858,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4857 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2073,(R Z5714 u106 106),Z2073,Z2073⟩,⟨Z2878,Z6827,Z2878,Z2878⟩⟩,⟨⟨Z251,(R Z4186 u86 86),Z251,Z251⟩,⟨(R u90 Z1328 90),(R (R Z5150 u86 86) u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2278,Z5848,Z2278,Z2278⟩,⟨(R u121 Z3028 121),Z7116,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4472,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1720,Z5309,Z1720,Z1720⟩,⟨Z2581,Z6190,Z2581,Z2581⟩,⟨Z3357,(R (R Z7483 u46 46) u47 47),Z3357,Z3357⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4683,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1937,(R (R Z5506 u27 27) u91 91),Z1937,Z1937⟩,⟨(R u53 Z2725 53),Z6526,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3674,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3882,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1135,(R Z4888 u78 78),Z1135,Z1135⟩,⟨(R Z2157 u46 46),Z5744,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2916 57),(R Z6897 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z334,(R (R Z4322 u27 27) u91 91),Z334,Z334⟩,⟨(R u96 (R u90 Z1432 90) 96),(R Z5189 u86 86),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5868,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3093,(R (R Z7167 u46 46) u47 47),Z3093,Z3093⟩⟩,⟨⟨(R u68 Z580 68),Z4538,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1782,(R (R Z5445 u27 27) u91 91),Z1782,Z1782⟩,⟨Z2648,(R Z6282 u47 47),Z2648,Z2648⟩,⟨Z3425,(R (R Z7596 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z849 65),Z4720,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1974,Z5538,Z1974,Z1974⟩,⟨(R u117 Z2747 117),Z6634,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3719,Z7821,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4008 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1181 u95 95),(R (R (R Z5058 u27 27) u86 86) u91 91),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2225,(R Z5771 u106 106),Z2225,Z2225⟩,⟨(R u121 Z2936 121),(R Z6978 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4352 u27 27) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1498,Z5224,Z1498,Z1498⟩,⟨Z2454,(R Z6014 u46 46),Z2454,Z2454⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7274 u46 46),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z653,(R Z4567 u106 106),Z653,Z653⟩,⟨(R u4 Z1822 4),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2677,Z6354,Z2677,Z2677⟩,⟨Z3505,Z7662,Z3505,Z3505⟩⟩,⟨⟨(R Z967 u91 91),(R Z4781 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2025,Z5566,Z2025,Z2025⟩,⟨(R u53 Z2763 53),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3761,(R (R Z7849 u46 46) u47 47),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),(R Z4838 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2056,Z5676,Z2056,Z2056⟩,⟨(R u117 Z2835 117),(R Z6775 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4132 u27 27) u86 86) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5105 u86 86) u106 106),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2256,Z5802,Z2256,Z2256⟩,⟨(R u121 Z2977 121),Z7038,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4399,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5278,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R Z2504 u128 128),Z6110,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R (R Z7394 u46 46) u64 64) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z749 79),Z4612,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,(R (R Z5494 u27 27) u91 91),Z1871,Z1871⟩,⟨Z2707,(R Z6480 u46 46),Z2707,Z2707⟩,⟨Z3611,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3862,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1082,(R (R Z4862 u78 78) u106 106),Z1082,Z1082⟩,⟨Z2079,Z5720,Z2079,Z2079⟩,⟨(R Z2883 u64 64),(R Z6844 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4200,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u90 Z1335 90),(R Z5158 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2290 u106 106),Z5854,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3050 u91 91),(R Z7133 u46 46),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u4 Z548 4),Z4489,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1734,(R (R Z5420 u27 27) u91 91),Z1734,Z1734⟩,⟨Z2599,(R Z6218 u46 46),Z2599,Z2599⟩,⟨Z3382,(R (R Z7511 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z791 79),Z4694,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1950 u46 46),(R Z5522 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2732 53),Z6546,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3683,(R (R (R Z7781 u64 64) u95 95) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3886,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1156,(R Z4892 u78 78),Z1156,Z1156⟩,⟨Z2189,Z5749,Z2189,Z2189⟩,⟨(R u57 Z2921 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4328 u27 27) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1450,(R (R Z5208 u27 27) u91 91),Z1450,Z1450⟩,⟨(R (R Z2400 u78 78) u106 106),Z5954,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3100 u128 128),(R (R Z7187 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4544,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1793,(R (R Z5452 u27 27) u91 91),Z1793,Z1793⟩,⟨Z2660,Z6298,Z2660,Z2660⟩,⟨Z3441,(R (R Z7617 u64 64) u128 128),Z3441,Z3441⟩⟩,⟨⟨(R u90 Z899 90),Z4729,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1984,(R Z5542 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2751 117),Z6654,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3727,(R (R Z7826 u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4025 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1189,(R Z5070 u86 86),Z1189,Z1189⟩,⟨Z2232,(R Z5775 u106 106),Z2232,Z2232⟩,⟨(R u121 Z2940 121),(R Z6997 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4356 u27 27) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1509,Z5232,Z1509,Z1509⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6025 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R Z3205 u128 128),(R (R (R Z7291 u47 47) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z658,(R Z4576 u106 106),Z658,Z658⟩,⟨(R u4 Z1831 4),(R (R (R Z5470 u27 27) u91 91) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2683,Z6374,Z2683,Z2683⟩,⟨Z3534,(R (R Z7672 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2029,Z5574,Z2029,Z2029⟩,⟨(R u117 Z2784 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3786,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2036,Z5585,Z2036,Z2036⟩,⟨(R u53 Z2808 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4039 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1215,(R (R (R (R Z5092 u27 27) u86 86) u91 91) u106 106),Z1215,Z1215⟩,⟨Z2237,(R Z5781 u106 106),Z2237,Z2237⟩,⟨(R u121 Z2945 121),Z7014,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4364 u27 27) u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u90 Z1533 90),(R Z5258 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2484,Z6050,Z2484,Z2484⟩,⟨Z3211,(R Z7339 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z669,(R Z4584 u106 106),Z669,Z669⟩,⟨(R u4 Z1838 4),(R (R Z5476 u27 27) u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2694,Z6406,Z2694,Z2694⟩,⟨Z3582,(R Z7683 u46 46),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),(R (R Z4849 u78 78) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2064,Z5701,Z2064,Z2064⟩,⟨(R u117 Z2846 117),(R Z6789 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z225,(R Z4164 u86 86),Z225,Z225⟩,⟨(R u90 Z1315 90),(R Z5114 u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2266,Z5810,Z2266,Z2266⟩,⟨(R u57 Z3001 57),Z7058,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4412,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u65 Z1689 65),Z5299,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6150,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3331,(R Z7449 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4676,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u53 (R u45 Z1891 45) 53),(R (R Z5499 u27 27) u91 91),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨Z2715,(R (R Z6492 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3637,(R (R Z7753 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3875,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,(R (R Z4867 u78 78) u106 106),Z1098,Z1098⟩,⟨(R u57 Z2086 57),Z5734,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2906 u128 128),Z6861,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z306 u15 15),Z4238,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u90 Z1340 90),(R Z5174 u86 86),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z5860,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3074 u64 64),Z7150,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4501,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1750,(R (R Z5426 u27 27) u91 91),Z1750,Z1750⟩,⟨Z2611,Z6234,Z2611,Z2611⟩,⟨Z3412,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u96 Z804 96),Z4708,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1965,Z5529,Z1965,Z1965⟩,⟨(R u117 Z2739 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3696,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3984 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1167,(R Z4897 u78 78),Z1167,Z1167⟩,⟨(R Z2215 u47 47),(R Z5755 u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6942 u46 46),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4342 u27 27) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1469 u61 61),(R (R Z5215 u27 27) u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u79 Z2436 79),Z5974,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7226 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u45 Z606 45),(R Z4554 u106 106),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1808,(R (R Z5458 u27 27) u91 91),Z1808,Z1808⟩,⟨Z2666,Z6326,Z2666,Z2666⟩,⟨Z3470,(R Z7639 u46 46),Z3470,Z3470⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4761 u78 78) u86 86),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2010,(R Z5550 u106 106),Z2010,Z2010⟩,⟨(R u53 Z2756 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3738,(R (R Z7837 u46 46) u47 47),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z990 4),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2044,Z5660,Z2044,Z2044⟩,⟨(R u53 Z2818 53),Z6740,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4046 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1226 96),(R (R (R Z5097 u27 27) u86 86) u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2241,(R Z5785 u106 106),Z2241,Z2241⟩,⟨(R u57 Z2949 57),(R Z7023 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4368 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1643 96),Z5265,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2491,Z6078,Z2491,Z2491⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7358 u46 46),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z733 79),Z4599,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u68 Z1854 68),(R (R Z5480 u27 27) u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2699,Z6426,Z2699,Z2699⟩,⟨Z3589,(R Z7693 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),(R Z4854 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2070,(R Z5708 u106 106),Z2070,Z2070⟩,⟨Z2869,(R (R Z6805 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z248,(R Z4177 u86 86),Z248,Z248⟩,⟨(R u90 Z1325 90),(R Z5146 u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2274,Z5816,Z2274,Z2274⟩,⟨(R u57 Z3013 57),Z7072,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4419,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u65 Z1700 65),Z5304,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6166 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3352,Z7468,Z3352,Z3352⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4680,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u117 Z1909 117),(R (R Z5503 u27 27) u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2721 53),(R Z6518 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3649,(R (R Z7763 u46 46) u47 47),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3879,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1130,(R Z4874 u78 78),Z1130,Z1130⟩,⟨(R u121 Z2125 121),Z5740,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2910 u128 128),(R (R Z6878 u46 46) u47 47),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u79 Z322 79),Z4252,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5182 u86 86),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),Z5865,(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3086,(R Z7160 u47 47),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z566 4),Z4512,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1763 u106 106),(R (R Z5430 u27 27) u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2635,Z6270,Z2635,Z2635⟩,⟨Z3420,(R Z7575 u47 47),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z840 65),Z4717,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1971,Z5533,Z1971,Z1971⟩,⟨(R u117 Z2743 117),Z6602,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3713,(R Z7805 u47 47),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3996 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1178,(R Z4901 u78 78),Z1178,Z1178⟩,⟨Z2221,(R Z5760 u106 106),Z2221,Z2221⟩,⟨(R u121 Z2933 121),(R Z6968 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4347 u27 27) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1495 u95 95),(R (R Z5220 u27 27) u91 91),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u79 Z2446 79),Z6002,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7256 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4564 u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1816,(R (R Z5462 u27 27) u91 91),Z1816,Z1816⟩,⟨Z2671,Z6342,Z2671,Z2671⟩,⟨Z3498,(R (R Z7651 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z956,(R (R (R Z4769 u27 27) u78 78) u91 91),Z956,Z956⟩,⟨Z2020,Z5556,Z2020,Z2020⟩,⟨(R u53 Z2760 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3758,(R (R Z7843 u46 46) u47 47),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R Z4822 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2052,(R Z5670 u106 106),Z2052,Z2052⟩,⟨(R u53 Z2822 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4124 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1253 57),(R (R (R Z5101 u27 27) u86 86) u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2247,Z5798,Z2247,Z2247⟩,⟨(R u121 Z2973 121),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4388,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5270 u106 106),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R Z2501 u128 128),(R (R Z6098 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨(R Z3258 u128 128),(R (R Z7387 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u79 Z740 79),Z4608,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u68 Z1862 68),(R (R Z5491 u27 27) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2704,Z6450,Z2704,Z2704⟩,⟨Z3595,(R (R Z7726 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3859,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4858 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2076,(R Z5716 u106 106),Z2076,Z2076⟩,⟨(R Z2880 u64 64),(R (R Z6828 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z254,(R (R Z4194 u27 27) u91 91),Z254,Z254⟩,⟨(R u90 Z1329 90),(R (R Z5153 u86 86) u106 106),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2285,Z5849,Z2285,Z2285⟩,⟨(R u121 Z3036 121),(R (R Z7117 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4473 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1723,Z5311,Z1723,Z1723⟩,⟨Z2582,Z6206,Z2582,Z2582⟩,⟨Z3359,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4688,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1945 u46 46),(R (R Z5507 u27 27) u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2728 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3675,(R (R Z7768 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3883,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1137,(R Z4889 u78 78),Z1137,Z1137⟩,⟨(R Z2159 u46 46),Z5746,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2917 57),(R Z6898 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4324 u27 27) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5190 u86 86),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5869,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3094,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z581 68),Z4540,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1787,(R (R Z5448 u27 27) u91 91),Z1787,Z1787⟩,⟨Z2649,Z6286,Z2649,Z2649⟩,⟨Z3427,(R (R Z7601 u46 46) u95 95),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z851 65),Z4721,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1975,Z5539,Z1975,Z1975⟩,⟨(R u117 Z2748 117),(R Z6642 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3721,(R (R Z7822 u64 64) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4012 u78 78) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1182,(R Z5059 u86 86),Z1182,Z1182⟩,⟨Z2226,(R Z5772 u106 106),Z2226,Z2226⟩,⟨(R u121 Z2937 121),(R Z6979 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4353 u27 27) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1499 u95 95),Z5226,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2472,(R Z6017 u47 47),Z2472,Z2472⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z7279 u46 46),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨Z654,(R Z4570 u106 106),Z654,Z654⟩,⟨(R u4 Z1825 4),(R (R (R Z5467 u27 27) u91 91) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2678,Z6358,Z2678,Z2678⟩,⟨Z3527,(R Z7663 u46 46),Z3527,Z3527⟩⟩,⟨⟨(R Z968 u91 91),(R Z4782 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2026,Z5568,Z2026,Z2026⟩,⟨(R u117 Z2780 117),(R Z6702 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3762,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R Z4842 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2058,Z5677,Z2058,Z2058⟩,⟨(R u117 Z2836 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4136 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5106 u86 86),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2258,Z5806,Z2258,Z2258⟩,⟨(R u121 (R u90 Z2979 90) 121),Z7042,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4400,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5280,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R Z2505 u128 128),Z6126,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R Z3263 u95 95),(R (R (R Z7396 u47 47) u64 64) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4615,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u53 Z1874 53),(R (R Z5495 u27 27) u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2709,(R Z6482 u47 47),Z2709,Z2709⟩,⟨Z3613,(R Z7735 u95 95),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3866,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,(R (R Z4863 u78 78) u106 106),Z1087,Z1087⟩,⟨Z2080,Z5721,Z2080,Z2080⟩,⟨Z2895,(R Z6845 u47 47),Z2895,Z2895⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4206,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u90 Z1336 90),(R Z5159 u86 86),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2291 u106 106),Z5855,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3052,(R Z7134 u47 47),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z551 4),Z4490,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1735,(R (R (R Z5421 u27 27) u91 91) u106 106),Z1735,Z1735⟩,⟨Z2602,(R Z6220 u46 46),Z2602,Z2602⟩,⟨Z3384,(R Z7518 u46 46),Z3384,Z3384⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4696,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1954,Z5523,Z1954,Z1954⟩,⟨(R u53 Z2735 53),Z6550,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3684,(R (R Z7783 u46 46) u95 95),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z3895 u78 78),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1158,(R Z4893 u78 78),Z1158,Z1158⟩,⟨Z2198,Z5750,Z2198,Z2198⟩,⟨(R u57 Z2922 57),(R Z6928 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4329 u27 27) u91 91) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1455,(R (R Z5210 u27 27) u91 91),Z1455,Z1455⟩,⟨Z2432,Z5958,Z2432,Z2432⟩,⟨(R Z3101 u128 128),Z7191,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4547,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1799,(R (R Z5453 u27 27) u91 91),Z1799,Z1799⟩,⟨Z2661,Z6302,Z2661,Z2661⟩,⟨Z3446,(R Z7619 u46 46),Z3446,Z3446⟩⟩,⟨⟨(R u90 Z905 90),Z4732,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1998 u47 47),(R Z5544 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2752 117),(R Z6657 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3729,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4028 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1192,(R Z5072 u86 86),Z1192,Z1192⟩,⟨Z2233,(R Z5776 u106 106),Z2233,Z2233⟩,⟨(R u121 Z2941 121),(R (R Z7000 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z384,(R (R Z4358 u27 27) u91 91),Z384,Z384⟩,⟨Z1510,Z5234,Z1510,Z1510⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6026 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R Z3206 u128 128),Z7297,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z660,(R Z4577 u106 106),Z660,Z660⟩,⟨(R u4 Z1833 4),(R (R (R Z5471 u27 27) u91 91) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2690,Z6378,Z2690,Z2690⟩,⟨Z3545,(R Z7674 u46 46),Z3545,Z3545⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2030,Z5576,Z2030,Z2030⟩,⟨(R u117 Z2785 117),Z6716,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3787,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z986 4),(R (R (R Z4809 u27 27) u78 78) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2038,Z5586,Z2038,Z2038⟩,⟨(R u53 Z2809 53),Z6732,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4040 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1216 96),(R (R (R Z5093 u27 27) u86 86) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2238,(R Z5782 u106 106),Z2238,Z2238⟩,⟨Z2946,(R (R Z7015 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4365 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z5259,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2485,Z6054,Z2485,Z2485⟩,⟨Z3229,(R (R Z7342 u64 64) u128 128),Z3229,Z3229⟩⟩,⟨⟨(R Z675 u46 46),(R Z4586 u106 106),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u68 Z1848 68),(R (R Z5477 u27 27) u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2695,Z6410,Z2695,Z2695⟩,⟨Z3583,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),(R Z4850 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2065,Z5703,Z2065,Z2065⟩,⟨(R u117 Z2847 117),(R Z6790 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z228,(R Z4165 u86 86),Z228,Z228⟩,⟨(R u90 Z1317 90),(R Z5135 u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2267,Z5812,Z2267,Z2267⟩,⟨(R u57 Z3002 57),(R Z7064 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z462,Z4416,Z462,Z462⟩,⟨(R u65 Z1692 65),Z5300,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6154 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3337,(R (R Z7452 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4677,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u117 Z1900 117),(R (R Z5500 u27 27) u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2716,Z6506,Z2716,Z2716⟩,⟨Z3641,(R (R Z7758 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3876,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1100,(R Z4869 u78 78),Z1100,Z1100⟩,⟨(R u57 (R u45 Z2089 45) 57),Z5735,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R Z2907 u128 128),(R (R Z6868 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z307 u15 15),Z4242,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1394,(R Z5176 u86 86),Z1394,Z1394⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z5861,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3075 u64 64),(R Z7155 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4502,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1760 u106 106),(R (R Z5427 u27 27) u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,Z6250,Z2613,Z2613⟩,⟨Z3413,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z811,Z4713,Z811,Z811⟩,⟨Z1966,Z5530,Z1966,Z1966⟩,⟨(R u117 Z2740 117),(R (R Z6586 u46 46) u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3707,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z3989 u27 27) u78 78) u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1174,(R Z4898 u78 78),Z1174,Z1174⟩,⟨Z2216,(R Z5757 u106 106),Z2216,Z2216⟩,⟨(R u121 Z2930 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4344 u27 27) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1471 u61 61),(R (R Z5216 u27 27) u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u79 Z2437 79),Z5978,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7237 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u45 Z609 45),(R Z4555 u106 106),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1813,(R (R Z5459 u27 27) u91 91),Z1813,Z1813⟩,⟨Z2667,Z6330,Z2667,Z2667⟩,⟨Z3471,(R (R Z7642 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4764 u78 78) u86 86),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2011,Z5552,Z2011,Z2011⟩,⟨(R u53 Z2757 53),(R Z6674 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3739,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3800,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z999 68),(R Z4815 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2045,(R Z5663 u106 106),Z2045,Z2045⟩,⟨(R u53 Z2819 53),(R Z6744 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4047 u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u96 Z1228 96),(R (R (R Z5098 u27 27) u86 86) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2242,(R Z5786 u106 106),Z2242,Z2242⟩,⟨(R u57 Z2951 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4376,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1644 96),Z5266,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2493,Z6082,Z2493,Z2493⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7359 u47 47),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z735 79),Z4600,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u68 Z1857 68),(R (R Z5488 u27 27) u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2700,Z6430,Z2700,Z2700⟩,⟨Z3591,(R (R Z7696 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3839,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),(R Z4855 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2071,(R Z5710 u106 106),Z2071,Z2071⟩,⟨Z2871,Z6821,Z2871,Z2871⟩⟩,⟨⟨Z249,(R Z4178 u86 86),Z249,Z249⟩,⟨(R u90 Z1326 90),(R Z5147 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2275,Z5838,Z2275,Z2275⟩,⟨(R u121 Z3026 121),(R Z7078 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4420,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1706,Z5306,Z1706,Z1706⟩,⟨Z2560,Z6170,Z2560,Z2560⟩,⟨Z3353,(R (R Z7473 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R Z780 u15 15),Z4681,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u117 Z1913 117),(R (R Z5504 u27 27) u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2722 53),(R Z6520 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3651,(R Z7764 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3880,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1132,(R Z4885 u78 78),Z1132,Z1132⟩,⟨Z2138,Z5742,Z2138,Z2138⟩,⟨(R Z2911 u128 128),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4314 u27 27) u91 91),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5183 u86 86),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2388,Z5866,Z2388,Z2388⟩,⟨Z3088,(R (R Z7162 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z574 68),(R Z4514 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1764 u106 106),(R (R Z5443 u27 27) u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2639,Z6274,Z2639,Z2639⟩,⟨Z3422,(R (R Z7577 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),Z4718,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1972,Z5535,Z1972,Z1972⟩,⟨(R u117 Z2744 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3716,Z7810,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4002 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1179 u95 95),(R Z4902 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2222,(R Z5769 u106 106),Z2222,Z2222⟩,⟨(R u121 Z2934 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4349 u27 27) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1496 u95 95),(R (R Z5221 u27 27) u91 91),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u79 Z2447 79),Z6006,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7261 u46 46) u95 95),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4565 u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1817,(R (R Z5463 u27 27) u91 91),Z1817,Z1817⟩,⟨Z2672,(R (R Z6346 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3501,(R (R Z7656 u46 46) u95 95),Z3501,Z3501⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4774 u78 78) u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2021,Z5557,Z2021,Z2021⟩,⟨(R u53 Z2761 53),(R (R Z6689 u46 46) u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3759,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3808,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R Z4823 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2053,(R Z5671 u106 106),Z2053,Z2053⟩,⟨(R u117 Z2833 117),Z6764,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4129 u27 27) u86 86) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1254 57),(R Z5103 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2248,Z5800,Z2248,Z2248⟩,⟨(R u121 Z2974 121),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4396,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5273 u106 106),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2502,(R (R Z6100 u64 64) u128 128),Z2502,Z2502⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R Z7391 u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z744 79),Z4609,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u68 Z1863 68),(R (R Z5492 u27 27) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2705,Z6470,Z2705,Z2705⟩,⟨Z3596,(R (R Z7727 u46 46) u47 47),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3860,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1077,(R (R Z4859 u78 78) u106 106),Z1077,Z1077⟩,⟨Z2077,Z5718,Z2077,Z2077⟩,⟨(R Z2881 u64 64),(R Z6835 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4196 u27 27) u91 91),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u90 Z1330 90),(R (R Z5154 u86 86) u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2287,Z5851,Z2287,Z2287⟩,⟨(R u121 Z3037 121),(R Z7124 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4474 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1726,Z5312,Z1726,Z1726⟩,⟨Z2583,Z6210,Z2583,Z2583⟩,⟨Z3373,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R Z784 u32 32),Z4690,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1948 u46 46),(R (R Z5508 u27 27) u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2729 53),Z6538,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3677,(R (R Z7772 u46 46) u95 95),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3884,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1143,(R Z4890 u78 78),Z1143,Z1143⟩,⟨(R Z2161 u46 46),Z5747,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2918 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4325 u27 27) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1438 96),(R Z5191 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2398 u78 78) u109 109),Z5871,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3098,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z583 68),Z4541,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1788,(R (R Z5450 u27 27) u91 91),Z1788,Z1788⟩,⟨Z2658,(R (R Z6290 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3428,(R (R (R Z7604 u64 64) u95 95) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z864,Z4726,Z864,Z864⟩,⟨Z1976,Z5540,Z1976,Z1976⟩,⟨(R u117 Z2749 117),Z6646,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3725,(R Z7823 u46 46),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4014 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1183,(R Z5066 u86 86),Z1183,Z1183⟩,⟨Z2228,(R Z5773 u106 106),Z2228,Z2228⟩,⟨(R u121 Z2938 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4354 u27 27) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1500,Z5229,Z1500,Z1500⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6018 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7286 u64 64) u128 128),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z655,(R Z4573 u106 106),Z655,Z655⟩,⟨(R u4 Z1827 4),(R (R (R Z5468 u27 27) u91 91) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2680,Z6362,Z2680,Z2680⟩,⟨Z3531,Z7665,Z3531,Z3531⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R Z4799 u27 27) u78 78) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2027,Z5570,Z2027,Z2027⟩,⟨(R u117 Z2781 117),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3763,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R Z4845 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2059,Z5679,Z2059,Z2059⟩,⟨(R u117 Z2843 117),Z6781,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4141 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5108 u86 86),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2259,Z5807,Z2259,Z2259⟩,⟨(R u121 (R u90 Z2981 90) 121),(R Z7049 u46 46),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨Z436,Z4402,Z436,Z436⟩,⟨(R (R u96 Z1658 96) u128 128),Z5283,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2506 u128 128),Z6130,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3317,Z7428,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),Z4663,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z5496 u27 27) u91 91),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2710,Z6486,Z2710,Z2710⟩,⟨Z3620,(R (R (R Z7740 u64 64) u95 95) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3868,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R (R Z4864 u78 78) u106 106),Z1088,Z1088⟩,⟨Z2081,Z5722,Z2081,Z2081⟩,⟨Z2897,(R (R Z6847 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z281,Z4212,Z281,Z281⟩,⟨(R u90 Z1337 90),(R Z5162 u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2292 u106 106),Z5856,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3060,(R (R Z7136 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R u4 Z554 4),Z4494,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1736,(R (R Z5422 u27 27) u91 91),Z1736,Z1736⟩,⟨Z2607,(R Z6222 u47 47),Z2607,Z2607⟩,⟨Z3385,(R Z7528 u47 47),Z3385,Z3385⟩⟩,⟨⟨(R u79 Z793 79),Z4703,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1959,Z5525,Z1959,Z1959⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6554 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3691,(R (R Z7787 u46 46) u95 95),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z3914 u27 27) u91 91),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1161,(R Z4894 u78 78),Z1161,Z1161⟩,⟨(R Z2210 u47 47),Z5751,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2926 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4330 u27 27) u91 91) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1459,(R (R Z5211 u27 27) u91 91),Z1459,Z1459⟩,⟨Z2433,Z5962,Z2433,Z2433⟩,⟨Z3102,(R Z7198 u46 46),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z590 68),Z4548,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1802,(R (R (R Z5454 u27 27) u91 91) u106 106),Z1802,Z1802⟩,⟨Z2662,Z6306,Z2662,Z2662⟩,⟨Z3456,(R (R Z7626 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R (R Z4753 u27 27) u78 78) u86 86) u91 91),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2001 u47 47),(R Z5545 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2753,(R Z6658 u46 46),Z2753,Z2753⟩,⟨Z3733,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4032 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z5088 u27 27) u86 86) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2234,(R Z5778 u106 106),Z2234,Z2234⟩,⟨(R u121 Z2942 121),(R (R Z7005 u46 46) u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z387,(R (R Z4360 u27 27) u91 91),Z387,Z387⟩,⟨Z1520,Z5247,Z1520,Z1520⟩,⟨(R (R Z2480 u46 46) u64 64),Z6030,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3207 u128 128),(R Z7303 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z663,(R Z4578 u106 106),Z663,Z663⟩,⟨(R u4 Z1834 4),(R (R (R Z5472 u27 27) u91 91) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2691,Z6394,Z2691,Z2691⟩,⟨Z3548,(R (R Z7677 u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2032,Z5582,Z2032,Z2032⟩,⟨(R u117 Z2787 117),Z6719,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30170 ok30170)
