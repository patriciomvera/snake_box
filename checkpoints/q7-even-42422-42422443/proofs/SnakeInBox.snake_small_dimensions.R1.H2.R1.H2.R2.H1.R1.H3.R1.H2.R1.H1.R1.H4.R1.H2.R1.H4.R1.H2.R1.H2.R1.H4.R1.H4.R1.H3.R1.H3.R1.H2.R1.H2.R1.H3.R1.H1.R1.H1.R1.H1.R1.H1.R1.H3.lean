import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33465 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178821) (lf 7674728328156437577760) (lf 90117)) (node (lf 3959808043) (lf 7896017207143898185774) (lf 3959808043) (lf 3959808043)) (node (lf 5167996995) (lf 103360737280020) (lf 5167996995) (lf 5167996995)) (node (lf 893027) (lf 8560117990604973473806) (lf 893027) (lf 893027))) (node (node (lf 2885787659) (lf 3506545) (lf 990893084903178296) (lf 2885787659)) (node (lf 7010555477762724118670) (lf 119858847760436) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131406606491791) (lf 140752723410980) (lf 131406606491791) (lf 131406606491791)) (node (lf 1657386792527921232) (lf 120958090969108) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1243022085866012676) (lf 1026919680147488820) (lf 1153043563014766652) (lf 1243022085866012676)) (node (lf 136901614280873) (lf 1026922977138868282) (lf 136901614280873) (lf 136901614280873)) (node (lf 118211661586583) (lf 1022439175163199568) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315055288) (lf 855780696290476054) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1335331) (lf 16912449543) (lf 1335331) (lf 1335331)) (node (lf 8523341879) (lf 139653278580836) (lf 8523341879) (lf 8523341879)) (node (lf 1144036915530088654) (lf 8560262104693537964044) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3244301) (lf 855785088431357978) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3490127) (lf 1153043561135718432) (lf 1335431)) (node (lf 11068532865973856059428) (lf 112161863598126) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 42336231399437) (lf 1022418280549646358) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056431) (lf 1153035863346249742) (lf 2056431) (lf 2056431))) (node (node (lf 11610988683) (lf 3391869) (lf 1044939578966605886) (lf 11610988683)) (node (lf 3959857203) (lf 927843783054671926) (lf 3959857203) (lf 3959857203)) (node (lf 14027440332) (lf 124808529838160) (lf 14027440332) (lf 14027440332)) (node (lf 2056419) (lf 140750776483860) (lf 2056419) (lf 2056419))) (node (node (lf 2214797333) (lf 138547391594550) (lf 1153042464039993412) (lf 2214797333)) (node (lf 105016045559979) (lf 139651667968076) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691900403601495359512) (lf 891789696731086860) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 114852565098911132447113276) (lf 7674692293861860409366) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 99517145063587) (lf 139647037456496) (lf 99517145063587) (lf 99517145063587)) (node (lf 1597507) (lf 9372063007504822370404) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 6936651389728249266190) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162395) (lf 1044953867785797658) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3440987) (lf 1153024869706203172) (lf 1105927)) (node (lf 130304007577741) (lf 9298194936729743179822) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 124807857881114) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 87963077918740) (lf 7315693613) (lf 7315693613))) (node (node (lf 927820697673220230) (lf 918828891043889196) (lf 999920075367235676) (lf 927820697673220230)) (node (lf 93091568007182266614972436) (lf 1117010363385823286) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134467) (lf 882808887701962812) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 999881586956779542) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684894349) (lf 1026932874287022156) (lf 12684894349) (lf 12684894349)) (node (lf 8389107765) (lf 138552290541646) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967399051474) (lf 7010483400919983849484) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 141304358953151) (lf 8560262110191096102934) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88859811120682653817520134) (lf 11543167020) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758931139) (lf 1022420478901846028) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777063) (lf 792721504877150222) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359023) (lf 7231871362397781671968) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598041) (lf 3457383) (lf 8560136018197622521894) (lf 598041)) (node (lf 91277957943849737030778894) (lf 9371783757939645825076) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465414) (lf 1022435873407041568) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735143) (lf 828752495148040212) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456909) (lf 1035923580867362862) (lf 1153030368606601272) (lf 11879456909)) (node (lf 93696104730989123407855638) (lf 113262180548666) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 1022431477373730878) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164312) (lf 1153009475603660822) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375612439) (lf 1135024762902249558) (lf 6375612439) (lf 6375612439)) (node (lf 4228341807) (lf 9150621006130030886998) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 999895883695505420) (lf 16980353229) (lf 16980353229)) (node (lf 17249042680) (lf 891802890870751258) (lf 17249042680) (lf 17249042680))) (node (node (lf 11342766245) (lf 117659287601196) (lf 11342766245) (lf 11342766245)) (node (lf 1035941177349128326) (lf 1022418280012775438) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454243881) (lf 1153012773601722382) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277113) (lf 6936804522011184791584) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 286727) (lf 3293509) (lf 7969885240535582031904) (lf 286727)) (node (lf 11611234443) (lf 9297969756748374245422) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 124808529051668) (lf 13893214411) (lf 13893214411)) (node (lf 909411) (lf 1153024868229808142) (lf 909411) (lf 909411))) (node (node (lf 9597722763) (lf 3539315) (lf 855787295105073212) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 12080513076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297806) (lf 1022421580158320678) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 958515) (lf 846777889042399252) (lf 958515) (lf 958515))) (node (node (lf 3691175955) (lf 1116991671687872519) (lf 8117504245614475083838) (lf 3691175955)) (node (lf 136351858458776) (lf 9372080998813587701818) (lf 136351858458776) (lf 136351858458776)) (node (lf 135804116066455) (lf 1130525566756962392) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 972874286602321942) (lf 1040507) (lf 1040507))) (node (node (lf 12013838499) (lf 17046757502) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044462) (lf 139653412798566) (lf 139650796044462) (lf 139650796044462)) (node (lf 139652943757518) (lf 675618010907705358) (lf 139652943757518) (lf 139652943757518)) (node (lf 3211535) (lf 999902477677985818) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3359063) (lf 846773497975242788) (lf 1597579)) (node (lf 11068532865973856010252) (lf 9298086850338686091310) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 51132727140365) (lf 1022425977131155478) (lf 51132727140365) (lf 51132727140365)) (node (lf 1859755) (lf 1153049057485979662) (lf 1859755) (lf 1859755))) (node (node (lf 13758505101) (lf 3506557) (lf 999906881227702340) (lf 13758505101)) (node (lf 12148170899) (lf 102262098051126) (lf 12148170899) (lf 12148170899)) (node (lf 14027423888) (lf 17181925552) (lf 14027423888) (lf 14027423888)) (node (lf 1859763) (lf 140752387293204) (lf 1859763) (lf 1859763))) (node (node (lf 5972959257) (lf 12483338298) (lf 1153035867104346182) (lf 5972959257)) (node (lf 1126004373065261234) (lf 9371972922318135263308) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711884953) (lf 5903633720499123699724) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606910140) (lf 7674701301061115166742) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 99517413531813) (lf 783720896786710572) (lf 99517413531813) (lf 99517413531813)) (node (lf 13356277955) (lf 9372081023002843512934) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132901) (lf 8191029986742780477454) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195173) (lf 140753058463770) (lf 3195173) (lf 3195173)))) (node (node (node (lf 581639) (lf 3195229) (lf 7969885242734605287460) (lf 581639)) (node (lf 130304812884109) (lf 927840484519755828) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707800064226900869260) (lf 17181728794) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 17180082196) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187857) (lf 1026915281966759980) (lf 140753059053672) (lf 1187857)) (node (lf 103915996995749) (lf 15301640246) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832836819) (lf 936852083230507068) (lf 14832836819) (lf 14832836819)) (node (lf 8523800631) (lf 6125039690877872898070) (lf 8523800631) (lf 8523800631))) (node (node (lf 12617777292) (lf 1144026464464650316) (lf 12617777292) (lf 12617777292)) (node (lf 12685107381) (lf 9298194954321929224270) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 1153009474932572172) (lf 1810525) (lf 1810525)) (node (lf 140204310257855) (lf 8560289131788860375062) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 783718705347707014) (lf 837764096207568940) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1026932878448541828) (lf 1022431474018287628) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 7674566188674247294990) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522863) (lf 1153012774809681952) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253511) (lf 3260777) (lf 7674728331454972461094) (lf 1253511)) (node (lf 105015240155303) (lf 8486421107193269551156) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858300615) (lf 140752723378208) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735087) (lf 140748494503956) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027202705) (lf 98964972421172) (lf 1153040264211398712) (lf 14027202705)) (node (lf 1515577) (lf 963872582355566650) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 1022425980218163268) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872496542763149099064) (lf 7231862349700968775702) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1812127759) (lf 15301910628) (lf 1812127759) (lf 1812127759)) (node (lf 516151) (lf 125358956118106) (lf 516151) (lf 516151)) (node (lf 6376087639) (lf 1153022669072302092) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 140748628738074) (lf 3416479) (lf 3416479))) (node (node (lf 11879653541) (lf 126455380754476) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 1022431474152505358) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738633) (lf 882802293517877262) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440955) (lf 7674674284960909033504) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548899) (lf 3227975) (lf 7969930276531855818784) (lf 548899)) (node (lf 12550758563) (lf 963865983540707374) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 127558583386132) (lf 13893198019) (lf 13893198019)) (node (lf 614443) (lf 1153029266276384782) (lf 614443) (lf 614443))) (node (node (lf 13624270987) (lf 3424633) (lf 972880885416919100) (lf 13624270987)) (node (lf 797232803100295312) (lf 8486529193584326639668) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62127843434573) (lf 1044959919260631078) (lf 62127843434573) (lf 62127843434573)) (node (lf 811091) (lf 140749836845076) (lf 811091) (lf 811091))) (node (node (lf 963853893275631750) (lf 102263641554998) (lf 1153042463637340222) (lf 963853893275631750)) (node (lf 1531963) (lf 8412697194487219961932) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 5903597691702104670220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 140749300744214) (lf 2089211) (lf 2089211))) (node (node (lf 8338730055520019054755) (lf 1117018060839911524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228358201) (lf 138555109113976) (lf 4228358201) (lf 4228358201)) (node (lf 811043) (lf 855761998686879758) (lf 811043) (lf 811043)) (node (lf 3227925) (lf 999903577189629978) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3539287) (lf 936845490522816548) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 9298122879135705120814) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 124805575901210) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023323630321834) (lf 96767089754132) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5301739535) (lf 3408255) (lf 1044943977013116998) (lf 5301739535)) (node (lf 1482805) (lf 13690830902) (lf 1482805) (lf 1482805)) (node (lf 5839151123) (lf 1022424879901212728) (lf 5839151123) (lf 5839151123)) (node (lf 8121131109) (lf 96767089786902) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563877015) (lf 1035930177802911802) (lf 1153049061244076102) (lf 14563877015)) (node (lf 1548349) (lf 963883577471844430) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961290) (lf 7674521151578461880332) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2089087) (lf 7674728322658879438870) (lf 2089087) (lf 2089087))) (node (node (lf 8412490009117514285188) (lf 810742494550982700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8338874188302428700867) (lf 1022395190134030348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1044961022799544484) (lf 855761998686928910) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3211559) (lf 6936714450018637217824) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1630343) (lf 3514795) (lf 846773498109460518) (lf 1630343)) (node (lf 8707709976289488486540) (lf 1035926877187260468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 124806382223392) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 828750296124751892) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214731789) (lf 1135001673158066220) (lf 8560136028093227171896) (lf 2214731789)) (node (lf 101167217918116) (lf 16912449590) (lf 101167217918116) (lf 101167217918116)) (node (lf 120960776290500) (lf 999902478013808700) (lf 120960776290500) (lf 120960776290500)) (node (lf 17114800375) (lf 7010483406417541988374) (lf 17114800375) (lf 17114800375))) (node (node (lf 14765490316) (lf 13825531982) (lf 14765490316) (lf 14765490316)) (node (lf 16980091067) (lf 9298140915524447191126) (lf 16980091067) (lf 16980091067)) (node (lf 14832853197) (lf 7969732107153134878732) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099197104318) (lf 828750296124751898) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1035923583015338118) (lf 112161729380396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 140754333827084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 792723703900438542) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473717) (lf 882802294725836832) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1384581) (lf 3391851) (lf 1153040263003439142) (lf 1384581)) (node (lf 131404458762415) (lf 927840486801653812) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912858267791) (lf 1022418281489170468) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911023) (lf 140748628738068) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 918833285130780679) (lf 1153025970828460092) (lf 1812111379)) (node (lf 3825655833) (lf 981886980865081402) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748119) (lf 140752723673156) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775456441) (lf 792724803948953622) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375563279) (lf 15435874311) (lf 6375563279) (lf 6375563279)) (node (lf 1040447) (lf 138553095848026) (lf 1040447) (lf 1040447)) (node (lf 69825364418639) (lf 1153025967607234572) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178761) (lf 107763951239194) (lf 3178761) (lf 3178761))) (node (node (lf 15637815465) (lf 139649520484396) (lf 15637815465) (lf 15637815465)) (node (lf 5436416069) (lf 140752723230734) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915945) (lf 999895883829723150) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 8191201133424225517600) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3440973) (lf 8560262115688654241824) (lf 1335429)) (node (lf 24741897609229) (lf 1135002771930923054) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504331) (lf 1022405086409916438) (lf 14698504331) (lf 14698504331)) (node (lf 2056429) (lf 1153030365788028942) (lf 2056429) (lf 2056429))) (node (node (lf 9887797105876965343236) (lf 3539321) (lf 140750106263612) (lf 9887797105876965343236)) (node (lf 97318457376912) (lf 9371981916323250487348) (lf 97318457376912) (lf 97318457376912)) (node (lf 62127843418129) (lf 124807187660860) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056439) (lf 140750105313300) (lf 2056439) (lf 2056439))) (node (node (lf 1677910037) (lf 1105974) (lf 8560181070686570725444) (lf 1677910037)) (node (lf 94905178124558541550600218) (lf 126457528238156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1549304248486510664) (lf 675616911396077580) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 14020088513050675347548) (lf 7674674279463350894614) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88253503491431971867082756) (lf 126452897808486) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926021685304) (lf 9298194966416557129828) (lf 175926021685304) (lf 175926021685304)) (node (lf 1859747) (lf 5903633721598635327502) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 140750642249754) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3293529) (lf 6936804524210208047140) (lf 565253)) (node (lf 97318390243469) (lf 136351119769646) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 103360737280026) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194637) (lf 882787994900283412) (lf 7584194637) (lf 7584194637))) (node (node (lf 96216999387275) (lf 3539327) (lf 1044949474571255888) (lf 96216999387275)) (node (lf 31339638464533) (lf 1035941170838618166) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794259) (lf 140752723574840) (lf 1794259) (lf 1794259)) (node (lf 7852564533) (lf 882787994900316182) (lf 7852564533) (lf 7852564533))) (node (node (lf 972878685320454294) (lf 963882479369502796) (lf 1153049061915164752) (lf 972878685320454294)) (node (lf 33539064504365) (lf 125358150811726) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825607806998102042) (lf 96766418698252) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544365527102) (lf 8117504223624242528278) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1368103) (lf 98967589650476) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1022407284762116108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 1044913185855062030) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391789) (lf 8560027928508030550048) (lf 3391789) (lf 3391789)))) (node (node (node (lf 204817) (lf 3457381) (lf 1044931881714122790) (lf 204817)) (node (lf 34637770711055) (lf 7600896326860307644468) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 1022421579755667488) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211047) (lf 936836688792256532) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715087) (lf 11678031918) (lf 7674728341350577111096) (lf 10805715087)) (node (lf 34638441930775) (lf 126451354222646) (lf 34638441930775) (lf 34638441930775)) (node (lf 14765719748) (lf 140752723607612) (lf 14765719748) (lf 14765719748)) (node (lf 17114783959) (lf 7969714098252183502870) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228128795) (lf 14362386518) (lf 4228128795) (lf 4228128795)) (node (lf 16980091053) (lf 138552827412566) (lf 16980091053) (lf 16980091053)) (node (lf 16980353243) (lf 891809492638416908) (lf 16980353243) (lf 16980353243)) (node (lf 141304291885304) (lf 990879885126008858) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 7046766631) (lf 113261241024556) (lf 7046766631) (lf 7046766631)) (node (lf 118211393151171) (lf 1022405085873045518) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755045) (lf 8560027918612425900046) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424567) (lf 990888685782925344) (lf 3424567) (lf 3424567)))) (node (node (node (lf 756688309946728580) (lf 3408241) (lf 882806693846089784) (lf 756688309946728580)) (node (lf 105015105904783) (lf 963869283820683316) (lf 105015105904783) (lf 105015105904783)) (node (lf 113813078204559) (lf 1022425978070679588) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992464) (lf 107763951239188) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 115460667523219) (lf 12080021511) (lf 1153030368875036732) (lf 115460667523219)) (node (lf 3825639449) (lf 12483166266) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 1022439174492110918) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956054201) (lf 7674593214670058078230) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10551960982613844508694) (lf 1106032) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 69823216705583) (lf 126459138850916) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245099727) (lf 7969885229540465754124) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293449) (lf 122057602613274) (lf 3293449) (lf 3293449))) (node (node (lf 3154485291) (lf 1144008871808729132) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 124805575901204) (lf 7047094345) (lf 7047094345)) (node (lf 1117020816129425576) (lf 7010591488410552565774) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3473729) (lf 8117423164328507850784) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 8560172043696106668064) (lf 548869)) (node (lf 11745468587) (lf 8043591159733843034158) (lf 11745468587) (lf 11745468587)) (node (lf 6107537483) (lf 124807186710548) (lf 6107537483) (lf 6107537483)) (node (lf 1007725) (lf 1153022669206519822) (lf 1007725) (lf 1007725))) (node (node (lf 5033271307) (lf 3359091) (lf 999900284157935672) (lf 5033271307)) (node (lf 8781505959783715651750) (lf 9298140896832749518900) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297862) (lf 124806382272550) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974965) (lf 122057602613268) (lf 974965) (lf 974965))) (node (node (lf 1243022086067363844) (lf 1035926879402246196) (lf 1153049060572987452) (lf 1243022086067363844)) (node (lf 136901614280857) (lf 1135009369001164858) (lf 136901614280857) (lf 136901614280857)) (node (lf 135804653068487) (lf 1044959922079203408) (lf 135804653068487) (lf 135804653068487)) (node (lf 1121531562716496056) (lf 882802294054748182) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2617548835) (lf 16912539772) (lf 2617548835) (lf 2617548835)) (node (lf 8523341871) (lf 15435956326) (lf 8523341871) (lf 8523341871)) (node (lf 122610177982670) (lf 1153040261258608652) (lf 122610177982670) (lf 122610177982670)) (node (lf 3260685) (lf 999900278654697498) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3211601) (lf 1153049058693939232) (lf 1597575)) (node (lf 11068532857727317475340) (lf 113261375242286) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51132458688525) (lf 846759199962005526) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958091) (lf 1153040261392826382) (lf 1958091) (lf 1958091))) (node (node (lf 13758472331) (lf 3416479) (lf 140750240481342) (lf 13758472331)) (node (lf 3959873587) (lf 963872580610506806) (lf 3959873587) (lf 3959873587)) (node (lf 114912791199888) (lf 127558583976040) (lf 114912791199888) (lf 114912791199888)) (node (lf 2056403) (lf 1044949469739221012) (lf 2056403) (lf 2056403))) (node (node (lf 3825410069) (lf 138547525812278) (lf 1153043563551637572) (lf 3825410069)) (node (lf 103916399648939) (lf 8486529206778466173004) (lf 103916399648939) (lf 103916399648939)) (node (lf 1549304248486395928) (lf 936825693675880460) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 141304224653501) (lf 8191201127926667378710) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 99517413499043) (lf 1135043454599921784) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 9372081021903331885156) (lf 4765294659) (lf 4765294659)) (node (lf 107598382910851810972958756) (lf 7010438366023221690382) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3408159) (lf 999920069864292378) (lf 3408159) (lf 3408159)))) (node (node (node (lf 122887) (lf 3473755) (lf 1153025969217847332) (lf 122887)) (node (lf 103915460010125) (lf 9372080992216517935150) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 124808529051674) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 11811373076) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600842263877932630150) (lf 11543085061) (lf 1044956071641022556) (lf 7600842263877932630150)) (node (lf 93091568025196665124454420) (lf 1135024762163740726) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 1022424880169648188) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 1044917583901573142) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832377997) (lf 112159112429644) (lf 14832377997) (lf 14832377997)) (node (lf 8389107757) (lf 139651802185806) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051466) (lf 7231844329804901122060) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 141304358887647) (lf 1153040261929697302) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88859811120685952419553286) (lf 1135001672419295276) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125907840311491) (lf 1022421578413490188) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288199) (lf 6789122473134578204686) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408175) (lf 7305658338692754096160) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598057) (lf 3539303) (lf 1153024869840420902) (lf 598057)) (node (lf 97318524510375) (lf 8043699249423435006004) (lf 97318524510375) (lf 97318524510375)) (node (lf 100948774286038799349235726) (lf 1022438072430329888) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449927759) (lf 882795691481792532) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940557) (lf 95666438012974) (lf 8191291218610912624696) (lf 14026940557)) (node (lf 93696104703966975552176150) (lf 8412643141396086767674) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232641372183) (lf 1022439173955239998) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164280) (lf 792723704437309462) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228128783) (lf 14630821978) (lf 4228128783) (lf 4228128783)) (node (lf 516155) (lf 9298194958719975735382) (lf 516155) (lf 516155)) (node (lf 1826911) (lf 1044931879969292300) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 1044925280483049498) (lf 3195139) (lf 3195139))) (node (node (lf 11879653543) (lf 9371909854331165917228) (lf 11879653543) (lf 11879653543)) (node (lf 1035945575395639430) (lf 846754801915494414) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642341) (lf 828759097989333006) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309881) (lf 7010591498306157215776) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548871) (lf 3342661) (lf 8191246169420499304480) (lf 548871)) (node (lf 11745452195) (lf 9371756733043346669614) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 124809334456340) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 7674701296663068655630) (lf 909387) (lf 909387))) (node (node (lf 11476770955) (lf 3252619) (lf 882808892869345340) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 136351522422836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125265038) (lf 1022424878693253158) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974947) (lf 882806686598234132) (lf 974947) (lf 974947))) (node (node (lf 5838921751) (lf 1135006071070359604) (lf 8560226103384309628990) (lf 5838921751)) (node (lf 1116994424494424216) (lf 113263388508236) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076798002144061571270) (lf 1044959923018727518) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007707) (lf 990888685111836694) (lf 1007707) (lf 1007707))) (node (node (lf 11476983971) (lf 1035953267681312868) (lf 11476983971) (lf 11476983971)) (node (lf 17047216314) (lf 16643981424) (lf 17047216314) (lf 17047216314)) (node (lf 827491) (lf 78067070566414) (lf 827491) (lf 827491)) (node (lf 3244303) (lf 140750105313306) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3424599) (lf 855780697230000164) (lf 1335443)) (node (lf 97318390292645) (lf 9371873826633658515502) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458639373) (lf 1022431474689376278) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056395) (lf 82465117093908) (lf 2056395) (lf 2056395))) (node (node (lf 13758734477) (lf 3539325) (lf 1044942877501489220) (lf 13758734477)) (node (lf 12550824099) (lf 1116994970222805046) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 846777891659677752) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 140753058463764) (lf 1728691) (lf 1728691))) (node (node (lf 5973155865) (lf 12482723847) (lf 1153040265150922822) (lf 5973155865)) (node (lf 1126004373065261226) (lf 9150621000632472748108) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 136354006220952) (lf 6051207673089068548108) (lf 136354006220952) (lf 136354006220952)) (node (lf 1153060609606779068) (lf 8117423158830949711894) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 125906229469349) (lf 95669054717996) (lf 125906229469349) (lf 125906229469349)) (node (lf 13624713411) (lf 1144052852273938544) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 1153003977508569102) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260709) (lf 6125057710773940551712) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1171591) (lf 3244381) (lf 7969930278730879074340) (lf 1171591)) (node (lf 6936768500368374268044) (lf 963869282075590708) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 17181925402) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 738678302235164692) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140973581) (lf 94566926385196) (lf 7010609525898806263864) (lf 1140973581)) (node (lf 103916265447589) (lf 15435874358) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564352197) (lf 1022431477239513148) (lf 14564352197) (lf 14564352197)) (node (lf 7986798679) (lf 792721505414021142) (lf 7986798679) (lf 7986798679))) (node (node (lf 14765260940) (lf 1144026464598868044) (lf 14765260940) (lf 14765260940)) (node (lf 139100906021045) (lf 1135020364117442638) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718605901) (lf 792723703766220812) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445881521099734106334) (lf 1153043560464629782) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486285992611741450374) (lf 9297996777246626889772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 1022439170599796748) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 8191075022739054264334) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375413) (lf 828759099197292576) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384583) (lf 3309929) (lf 7969885243834116915238) (lf 1384583)) (node (lf 97318524477583) (lf 918833287546896436) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300559) (lf 140754333990944) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 828753594659684372) (lf 7449731119) (lf 7449731119))) (node (node (lf 7674638256168252850316) (lf 98965106638900) (lf 1153042463234687032) (lf 7674638256168252850316)) (node (lf 3825655861) (lf 9150548933142830039098) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038389123694614) (lf 1022431477776384068) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303956299993) (lf 7674584207470803320854) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 4228079639) (lf 15301640199) (lf 4228079639) (lf 4228079639)) (node (lf 8523341879) (lf 126458467762266) (lf 8523341879) (lf 8523341879)) (node (lf 69825364451407) (lf 7674692288364302270476) (lf 69825364451407) (lf 69825364451407)) (node (lf 3514795) (lf 101166881374234) (lf 3514795) (lf 3514795))) (node (node (lf 12416524453) (lf 11543642156) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 1022435872199081998) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642281) (lf 936845489046421518) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473723) (lf 8191183119025716002848) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 8191291205416773091360) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 11677384750) (lf 12550758539) (lf 12550758539)) (node (lf 14698537163) (lf 17181728788) (lf 14698537163) (lf 14698537163)) (node (lf 109412288176133264657432618) (lf 7674737325460087685134) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 909820592747806859) (lf 3449251) (lf 990895283926433852) (lf 909820592747806859)) (node (lf 97318457409704) (lf 9298185932829023305780) (lf 97318457409704) (lf 97318457409704)) (node (lf 44535523155985) (lf 140752723427366) (lf 44535523155985) (lf 44535523155985)) (node (lf 811059) (lf 882808885621522452) (lf 811059) (lf 811059))) (node (node (lf 117657945956486) (lf 112159112134710) (lf 1153043563148984382) (lf 117657945956486)) (node (lf 34638710399003) (lf 981896876469731404) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061472918) (lf 792711609138135052) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056411) (lf 6936804516513626652694) (lf 2056411) (lf 2056411))) (node (node (lf 1351717) (lf 1135032459349426276) (lf 1351717) (lf 1351717)) (node (lf 4228358177) (lf 139654620758136) (lf 4228358177) (lf 4228358177)) (node (lf 1876195) (lf 936826793187508238) (lf 1876195) (lf 1876195)) (node (lf 3277077) (lf 1044939574134423578) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106501) (lf 3178841) (lf 999895885306118180) (lf 106501)) (node (lf 95119232770189) (lf 119858445107246) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 124805710135322) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 828744798566531092) (lf 1941613) (lf 1941613))) (node (node (lf 5301723147) (lf 3441023) (lf 140750777352262) (lf 5301723147)) (node (lf 31339638579237) (lf 112157702848566) (lf 31339638579237) (lf 31339638579237)) (node (lf 6107586627) (lf 1022425979412856888) (lf 6107586627) (lf 6107586627)) (node (lf 8121131061) (lf 828744798566563862) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416458905) (lf 102263507779642) (lf 8191345275000580702288) (lf 12416458905)) (node (lf 4094124085) (lf 9298122896727891165262) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961242) (lf 8191029985643268849676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902529118) (lf 7674737329858134196246) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412526037914533249156) (lf 6862999537914772619308) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 124803965157388) (lf 1613893) (lf 1613893)) (node (lf 1062975421309026468) (lf 936826793187557390) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3309863) (lf 7231862355198526914592) (lf 3309863) (lf 3309863)))) (node (node (node (lf 204807) (lf 3375461) (lf 891809494383247398) (lf 204807)) (node (lf 8707709974640019669132) (lf 1116991671687888948) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784587) (lf 1022418281220735008) (lf 52232238784587) (lf 52232238784587)) (node (lf 15906480301) (lf 846764694902669332) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 95666437537838) (lf 1153024871048380472) (lf 5435957261)) (node (lf 103366241173668) (lf 17046683702) (lf 103366241173668) (lf 103366241173668)) (node (lf 14765719762) (lf 1044938474623098940) (lf 14765719762) (lf 14765719762)) (node (lf 16712130791) (lf 7231844335302459260950) (lf 16712130791) (lf 16712130791))) (node (node (lf 120958896832652) (lf 1035941173053407310) (lf 120958896832652) (lf 120958896832652)) (node (lf 12685058221) (lf 125358687682646) (lf 12685058221) (lf 12685058221)) (node (lf 16980353243) (lf 828759097855115276) (lf 16980353243) (lf 16980353243)) (node (lf 9408965512754617893054) (lf 846764694902669338) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1384489) (lf 918828889500385324) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 124804099375118) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 6789140487533087719438) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522869) (lf 891809493980594208) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1253521) (lf 3457387) (lf 1153049059096592422) (lf 1253521)) (node (lf 131403519221903) (lf 9298086853637220974644) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609573945487) (lf 846766896543399972) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718415) (lf 101166881374228) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812127763) (lf 918833289090400308) (lf 7674728343549600366652) (lf 1812127763)) (node (lf 8120639543) (lf 9298140900131284402234) (lf 8120639543) (lf 8120639543)) (node (lf 122610110881991) (lf 140754334285892) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905775325369) (lf 6789149499130388987926) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 4228046863) (lf 15436144742) (lf 4228046863) (lf 4228046863)) (node (lf 4228341815) (lf 139652607492186) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 7674728317161321299980) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 114361021104154) (lf 3211529) (lf 3211529))) (node (node (lf 15637881001) (lf 9298185928430976794668) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 140754333843470) (lf 5973286981) (lf 5973286981)) (node (lf 136904835899561) (lf 1044931880103510030) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375425) (lf 8560136014899087638560) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1153040262600785952) (lf 1597573)) (node (lf 33538124849165) (lf 102266258800686) (lf 33538124849165) (lf 33538124849165)) (node (lf 8043708269824413548682) (lf 1022407285433204758) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941707) (lf 7969930266636251168782) (lf 1941707) (lf 1941707))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 882809992380973118) (lf 81000834017446539126980612)) (node (lf 97318323159184) (lf 1144013269855240244) (lf 97318323159184) (lf 97318323159184)) (node (lf 12396576851988690042896) (lf 138001327194172) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023651) (lf 140750239547412) (lf 2023651) (lf 2023651))) (node (node (lf 2214797335) (lf 125353251864630) (lf 8560226106682844512324) (lf 2214797335)) (node (lf 94905178115550791936065562) (lf 13691125836) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1549287205854838808) (lf 720652908340871180) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 14020088513050675347516) (lf 8191183113528157863958) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274378863047984037892) (lf 1135033558995271782) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441185969646010400) (lf 9371981942711529554020) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1876069) (lf 6124994650483552600078) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 999913472794427418) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3342681) (lf 7674674287159932289060) (lf 1155205)) (node (lf 130304007577765) (lf 138550143057966) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301325) (lf 124807186710554) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194605) (lf 936831191234035732) (lf 7584194605) (lf 7584194605))) (node (node (lf 113811198713999) (lf 783720902088310828) (lf 140751448440912) (lf 113811198713999)) (node (lf 33538661720085) (lf 1135020364117164086) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728707) (lf 140754334187576) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 936831191234068502) (lf 2023543) (lf 2023543))) (node (node (lf 6107127827) (lf 13691297868) (lf 1153042465382170712) (lf 6107127827)) (node (lf 68723570860085) (lf 126457662455886) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610379350227) (lf 140746883809292) (lf 122610379350227) (lf 122610379350227)) (node (lf 115457101795695841518534718) (lf 8191291199919214952470) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 56628540203047) (lf 9297969755648862617644) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940559313576148996) (lf 124806382059532) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798886) (lf 140747018027022) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440941) (lf 1153011675298037792) (lf 3440941) (lf 3440941)))) (node (node (node (lf 335889) (lf 3539301) (lf 140749300875302) (lf 335889)) (node (lf 11142328850567594852390) (lf 7896044232040197341236) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 52232238784527) (lf 1022424878290599968) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523751535) (lf 1044923081459761172) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456911) (lf 11678048302) (lf 8560172056890246201400) (lf 11879456911)) (node (lf 31339772698647) (lf 1144052852273938486) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 140754334220348) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 8117288050842128351254) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375612443) (lf 14362402902) (lf 6375612443) (lf 6375612443)) (node (lf 1135011022429913260) (lf 139652339056726) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16980353229) (lf 936845488912203788) (lf 16980353229) (lf 16980353229)) (node (lf 141304291885304) (lf 999887084514967578) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 3825541157) (lf 8412643133699505373228) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 1022407284896333838) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498665) (lf 1153011674090078222) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473719) (lf 999895885037682720) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1138699) (lf 3441009) (lf 891813893100847160) (lf 1138699)) (node (lf 105015105872015) (lf 9150548929844295155764) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439694991) (lf 1022431475628900388) (lf 122609439694991) (lf 122609439694991)) (node (lf 1657386792662171752) (lf 108863462883348) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10182836929063844724740) (lf 12080701492) (lf 8560226102284798001212) (lf 10182836929063844724740)) (node (lf 8120639541) (lf 136351925076026) (lf 8120639541) (lf 8120639541)) (node (lf 119311441649815) (lf 1044959921408114758) (lf 119311441649815) (lf 119311441649815)) (node (lf 136904835801273) (lf 1153012774138593302) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10551960982613844475918) (lf 16644087928) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 8523341883) (lf 15301738596) (lf 8523341883) (lf 8523341883)) (node (lf 140202699612375) (lf 7969930265536739541004) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326217) (lf 127555160834074) (lf 3326217) (lf 3326217))) (node (node (lf 3020251171) (lf 9372080991117006307372) (lf 3020251171) (lf 3020251171)) (node (lf 7047159881) (lf 124805710135316) (lf 7047159881) (lf 7047159881)) (node (lf 136355080093864) (lf 7305739393590442262542) (lf 136355080093864) (lf 136355080093864)) (node (lf 3522881) (lf 8560145022098342395936) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 1153029267484344352) (lf 90119)) (node (lf 11611234467) (lf 98967723868206) (lf 11611234467) (lf 11611234467)) (node (lf 6107553867) (lf 124807723646996) (lf 6107553867) (lf 6107553867)) (node (lf 893003) (lf 7674692289463813898254) (lf 893003) (lf 893003))) (node (node (lf 1812062219) (lf 3391859) (lf 1044936280431722552) (lf 1812062219)) (node (lf 8781442908838841073806) (lf 125356405981236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8191291231262545068174) (lf 1022418281623388198) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 958563) (lf 127555160834068) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 98964972896308) (lf 7674737351848366751806) (lf 1237015)) (node (lf 101716906541208) (lf 1144016568390123578) (lf 101716906541208) (lf 101716906541208)) (node (lf 122609976533143) (lf 140752723771472) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153058409375531192) (lf 891809493309505558) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 11208532131) (lf 17046683653) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866543) (lf 136354877866086) (lf 140200551866543) (lf 140200551866543)) (node (lf 139652943790294) (lf 1153042460281896972) (lf 139652943790294) (lf 139652943790294)) (node (lf 3326221) (lf 140749836845082) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3244369) (lf 1153012775078117412) (lf 1204363)) (node (lf 11068532865973856059404) (lf 8486430111093989425198) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51132727140421) (lf 1022421579084578838) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958059) (lf 8560289127390813863950) (lf 1958059) (lf 1958059))) (node (node (lf 112711552835723) (lf 3441021) (lf 936856486444400708) (lf 112711552835723)) (node (lf 12550840499) (lf 12482723894) (lf 12550840499) (lf 12550840499)) (node (lf 114912791199888) (lf 17181311075) (lf 114912791199888) (lf 114912791199888)) (node (lf 2056371) (lf 140751447654420) (lf 2056371) (lf 2056371))) (node (node (lf 5972893717) (lf 918836587491065914) (lf 8191291226307494019142) (lf 5972893717)) (node (lf 105015911276715) (lf 9150611993433217990732) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885015) (lf 1044912086343385100) (lf 16711885015) (lf 16711885015)) (node (lf 141304224522429) (lf 8560136009401529499670) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 125905692565667) (lf 1144052852743716988) (lf 125905692565667) (lf 125905692565667)) (node (lf 5570601027) (lf 9298276032309361573990) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076771388835266596) (lf 7231799294908138962958) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522847) (lf 1044957166320730138) (lf 3522847) (lf 3522847)))) (node (node (node (lf 188423) (lf 3490139) (lf 7674728330355460833316) (lf 188423)) (node (lf 130304812884133) (lf 837768490630168628) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 124809468690458) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389500973) (lf 107756703137812) (lf 8389500973) (lf 8389500973))) (node (node (lf 927837190414786694) (lf 11543814188) (lf 140752253747292) (lf 927837190414786694)) (node (lf 103916265447603) (lf 14630469686) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698569923) (lf 891816086956720188) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 140747554897942) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832607393) (lf 1117004866700378188) (lf 14832607393) (lf 14832607393)) (node (lf 68723570810925) (lf 9298185947122674466894) (lf 68723570810925) (lf 68723570810925)) (node (lf 1126020867820241098) (lf 7674566187574735667212) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141304358887615) (lf 8191345243114743496726) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 127005338443943) (lf 7527109346167288709164) (lf 127005338443943) (lf 127005338443943)) (node (lf 15369543875) (lf 1022424876948422668) (lf 15369543875) (lf 15369543875)) (node (lf 135805324288167) (lf 6936696425724523053070) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440943) (lf 7674593220167616217120) (lf 3440943) (lf 3440943)))) (node (node (node (lf 79791760605869320014184452) (lf 3178857) (lf 7674701309857208188966) (lf 79791760605869320014184452)) (node (lf 105015240155307) (lf 112162266251316) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644900102929465358) (lf 1022439171941974048) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927727) (lf 936838887815544852) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879587985) (lf 1116988374025961518) (lf 8560226100085774745656) (lf 11879587985)) (node (lf 93696104730989123407757334) (lf 9298086856935755857978) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 1044959920871243838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466033208) (lf 6789140491931134230550) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6375612431) (lf 14630838362) (lf 6375612431) (lf 6375612431)) (node (lf 8523341883) (lf 1144031961552912470) (lf 8523341883) (lf 8523341883)) (node (lf 52232909938767) (lf 140749300662284) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260675) (lf 96768163627034) (lf 3260675) (lf 3260675))) (node (node (lf 12416524455) (lf 119858310889516) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575865442438) (lf 1022424877082640398) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 62129454227529) (lf 846773496498847758) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359035) (lf 7231952427191074488352) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 8560181050895361425440) (lf 155659)) (node (lf 12550791339) (lf 837765192095285294) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 124809468690452) (lf 14698520779) (lf 14698520779)) (node (lf 909355) (lf 1153025967741452302) (lf 909355) (lf 909355))) (node (node (lf 13624254603) (lf 3375481) (lf 891816092124102716) (lf 13624254603)) (node (lf 97318524526761) (lf 138550545711156) (lf 97318524526761) (lf 97318524526761)) (node (lf 8781650092016033906830) (lf 1022425978204897318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974931) (lf 936849882931986452) (lf 974931) (lf 974931))) (node (node (lf 84023517546404981246148614) (lf 1144013269854748679) (lf 1153035866567475262) (lf 84023517546404981246148614)) (node (lf 136351858360472) (lf 117661435084876) (lf 136351858360472) (lf 136351858360472)) (node (lf 8191327264458147414166) (lf 140754334498910) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007675) (lf 999895884366594070) (lf 1007675) (lf 1007675))) (node (node (lf 12013854883) (lf 125353251962980) (lf 12013854883) (lf 12013854883)) (node (lf 139650796044462) (lf 16912449648) (lf 139650796044462) (lf 139650796044462)) (node (lf 843875) (lf 720654007852498958) (lf 843875) (lf 843875)) (node (lf 3178773) (lf 936853181466918938) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3473751) (lf 882802294994272292) (lf 1597587)) (node (lf 103915728511147) (lf 117659421818926) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114947140) (lf 1044959918186889238) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056363) (lf 720658405899026452) (lf 2056363) (lf 2056363))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 140750643134532) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 1135009369000722486) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 1022420481854636088) (lf 6107619411) (lf 6107619411)) (node (lf 1126035161941164210) (lf 720658405899059222) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10805780631) (lf 12483354682) (lf 1153042464174211142) (lf 10805780631)) (node (lf 1126003273486450858) (lf 1144026463994773580) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1794139) (lf 792716007184711692) (lf 1794139) (lf 1794139)) (node (lf 9445872513899808129212) (lf 8560145016600784257046) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125906229502117) (lf 9297942734051098345516) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 9372081032898448162936) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040516) (lf 720654007852548110) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3309861) (lf 792723705108398112) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1237127) (lf 3342685) (lf 8560226089090658467876) (lf 1237127)) (node (lf 8707709976289488486564) (lf 12080037940) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 1022407286104293408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 747685501624123412) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731791) (lf 94567060602924) (lf 7674692312553558081592) (lf 2214731791)) (node (lf 846777897163571364) (lf 917558) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14832787653) (lf 972880880249536572) (lf 14832787653) (lf 14832787653)) (node (lf 7986798647) (lf 6789122477532624715798) (lf 7986798647) (lf 7986798647))) (node (node (lf 14765490336) (lf 981897977524863054) (lf 14765490336) (lf 14765490336)) (node (lf 12685107373) (lf 9372081009808703979598) (lf 12685107373) (lf 12685107373)) (node (lf 191321265094732) (lf 7231862344203410636812) (lf 191321265094732) (lf 191321265094732)) (node (lf 9445881521099734106302) (lf 1153049058022850582) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1035920284480454790) (lf 9371783753541599313964) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687948871) (lf 1044959917515800588) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394310) (lf 8560009904213916385294) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391797) (lf 846773497706807328) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1187973) (lf 3342697) (lf 8560226090190170095654) (lf 1187973)) (node (lf 131403519221927) (lf 113261777895476) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609573945543) (lf 1022408385884373028) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114718439) (lf 846767993437601812) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 837768495663366196) (lf 1153043562746331192) (lf 1204243)) (node (lf 66524279136309) (lf 9298122885732774887482) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610110882003) (lf 1022435875822960708) (lf 122610110882003) (lf 122610110882003)) (node (lf 141303956299961) (lf 8560027923010472411158) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 6375563287) (lf 15301927012) (lf 6375563287) (lf 6375563287)) (node (lf 516143) (lf 14630649946) (lf 516143) (lf 516143)) (node (lf 6376087631) (lf 1153024868095590412) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 103365904662554) (lf 3547567) (lf 3547567))) (node (node (lf 15637749925) (lf 136350985551916) (lf 15637749925) (lf 15637749925)) (node (lf 5973286983) (lf 1022439170734014478) (lf 5973286983) (lf 5973286983)) (node (lf 108807751456828358694338600) (lf 972874286065451022) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506491) (lf 8560118000500578123808) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 8560226086891635212320) (lf 1138821)) (node (lf 6862972516324592599178) (lf 1026916379263418414) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893197963) (lf 17181925396) (lf 13893197963) (lf 13893197963)) (node (lf 1958125) (lf 7969885230639977381902) (lf 1958125) (lf 1958125))) (node (node (lf 1155085) (lf 3473785) (lf 999902483181191228) (lf 1155085)) (node (lf 797232803100295312) (lf 9371972909123995729972) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62127843434569) (lf 124806919225400) (lf 62127843434569) (lf 62127843434569)) (node (lf 679987) (lf 936852081955274772) (lf 679987) (lf 679987))) (node (node (lf 117657878806662) (lf 1089590) (lf 1153049060707205182) (lf 117657878806662)) (node (lf 94905178124558541550665770) (lf 9298140910026889052236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798001593970114710) (lf 7674485122781442850828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056379) (lf 7010591492808599076886) (lf 2056379) (lf 2056379))) (node (node (lf 55528894275619) (lf 1135032459483644004) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228325409) (lf 139654889193596) (lf 4228325409) (lf 4228325409)) (node (lf 1892579) (lf 140747017977870) (lf 1892579) (lf 1892579)) (node (lf 3293461) (lf 140750239547418) (lf 3293461) (lf 3293461)))) (node (node (node (lf 172037) (lf 3211609) (lf 1044931881579905060) (lf 172037)) (node (lf 103915460059277) (lf 9298140893534214635566) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301381) (lf 15235153946) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194661) (lf 846759197344448532) (lf 7584194661) (lf 7584194661))) (node (node (lf 5301985295) (lf 3473791) (lf 990906279042711632) (lf 5301985295)) (node (lf 33538930286629) (lf 1135019264605519926) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107586579) (lf 1022431476971077688) (lf 6107586579) (lf 6107586579)) (node (lf 8389566565) (lf 846759197344481302) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563942553) (lf 1135009369605242938) (lf 1153042464845299792) (lf 14563942553)) (node (lf 4094124077) (lf 119860592590926) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357895706) (lf 8559964867118130970636) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902529086) (lf 8191246163922941165590) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8412526040113556504708) (lf 7527082324569524437036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530505183301) (lf 124803965206540) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 972855590743392270) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 7305649331493499338784) (lf 3326247) (lf 3326247)))) (node (node (node (lf 335879) (lf 3391845) (lf 936845490657034278) (lf 335879)) (node (lf 8707709976289488437388) (lf 1135006070465806388) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523139599) (lf 846764697520144416) (lf 44535523139599) (lf 44535523139599)) (node (lf 1135037413527748780) (lf 882793492458504212) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5436088337) (lf 837765197128482862) (lf 7674701319752812838968) (lf 5436088337)) (node (lf 103366442524836) (lf 1035953265466703926) (lf 103366442524836) (lf 103366442524836)) (node (lf 14497235140) (lf 1044959920737026108) (lf 14497235140) (lf 14497235140)) (node (lf 16712130775) (lf 7305631311597431685142) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214813719) (lf 113258624057422) (lf 2214813719) (lf 2214813719)) (node (lf 139100905971885) (lf 14362214486) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810651) (lf 846773496364630028) (lf 1810651) (lf 1810651)) (node (lf 141304359002361) (lf 855771894291628058) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 2751782949) (lf 9298077842039919706156) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768226848774) (lf 1022399588314824718) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908841) (lf 7674584203072756809742) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 936845490254381088) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1384593) (lf 3285391) (lf 846777896827060280) (lf 1384593)) (node (lf 105015105904807) (lf 117659824472116) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967695) (lf 1022420480512458788) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718383) (lf 103365904662548) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013723795) (lf 12080021509) (lf 8560172059089269456956) (lf 12013723795)) (node (lf 66524279136281) (lf 125356808634426) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804653084887) (lf 1022431477910601798) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303956185305) (lf 7231871356900223533078) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 6375530511) (lf 1089648) (lf 6375530511) (lf 6375530511)) (node (lf 69823216705591) (lf 9298194960918998990938) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523604055) (lf 1153029266142167052) (lf 8523604055) (lf 8523604055)) (node (lf 3227913) (lf 118759067680794) (lf 3227913) (lf 3227913))) (node (node (lf 8560118009301034123428) (lf 9371972904725949218860) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028805) (lf 15233925140) (lf 7047028805) (lf 7047028805)) (node (lf 136355080093924) (lf 140749300678670) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408193) (lf 1153024869437767712) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 8191345248612301635616) (lf 1138823)) (node (lf 59926403915789) (lf 837765195719196718) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 1022408384944848918) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 8191291195521168441358) (lf 1941675) (lf 1941675))) (node (node (lf 9887797121270329483268) (lf 3219847) (lf 936853187909517374) (lf 9887797121270329483268)) (node (lf 1466419) (lf 9372080995515052818484) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 124807724531780) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023635) (lf 936856480001851412) (lf 2023635) (lf 2023635))) (node (node (lf 3825410071) (lf 8926396470) (lf 1153035866970128452) (lf 3825410071)) (node (lf 94905178124557991190806554) (lf 136353133035596) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1549304248486510616) (lf 738667307118788620) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 14020088513050675216444) (lf 8560117995003019984918) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88255274414891845003001860) (lf 138547391594608) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926021685280) (lf 1144039658134306916) (lf 175926021685280) (lf 175926021685280)) (node (lf 57731139018789) (lf 792716007318929422) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277079) (lf 1044949469739221018) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1351813) (lf 3359067) (lf 8560118002699601379364) (lf 1351813)) (node (lf 103915728511117) (lf 139649654702126) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 124807320944666) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501029) (lf 999881586956746772) (lf 8389501029) (lf 8389501029))) (node (node (lf 113811198697611) (lf 94566925910060) (lf 999917876343980120) (lf 113811198697611)) (node (lf 93091568025198314593337380) (lf 14362001462) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728659) (lf 855787289937690684) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 972859988789903382) (lf 8523817079) (lf 8523817079))) (node (node (lf 6107389979) (lf 13691314252) (lf 1153043564893814872) (lf 6107389979)) (node (lf 68723570860077) (lf 13825343566) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610379350219) (lf 6051252709085342334988) (lf 122610379350219) (lf 122610379350219)) (node (lf 141304358953199) (lf 8560226081394077073430) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88858040197222780681601030) (lf 9371756731943835041836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940561512599404548) (lf 1022418279878557708) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108203214782563297027211302) (lf 6051252710184853962766) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457325) (lf 792724804620042272) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598033) (lf 3359079) (lf 7674674288259443916838) (lf 598033)) (node (lf 11142328850567594852366) (lf 102266661453876) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 52232104534031) (lf 1022425977802244128) (lf 52232104534031) (lf 52232104534031)) (node (lf 7584211023) (lf 140748226035732) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940559) (lf 1026916381478387758) (lf 7674737348549831868472) (lf 14026940559)) (node (lf 34638307581975) (lf 112162668904506) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587159) (lf 1022424880303865918) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 8191075027137100775446) (lf 2039929) (lf 2039929))) (node (node (lf 2214780943) (lf 117656670568534) (lf 2214780943) (lf 2214780943)) (node (lf 1564735) (lf 8486529212276024311894) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 972874285931233292) (lf 1810637) (lf 1810637)) (node (lf 17249059068) (lf 140748226035738) (lf 17249059068) (lf 17249059068))) (node (node (lf 7046766629) (lf 8486430109994477797420) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 1022408384407977998) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 7674593210272011567118) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522871) (lf 1044931881311469600) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1006739467) (lf 3457393) (lf 936849889374634040) (lf 1006739467)) (node (lf 131403384938639) (lf 9298122882434240004148) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439662223) (lf 1022438072698765348) (lf 122609439662223) (lf 122609439662223)) (node (lf 1657386792662171728) (lf 114361021104148) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1243006692703223812) (lf 1026919680013271092) (lf 1153035866433257532) (lf 1243006692703223812)) (node (lf 8120639529) (lf 138550948364346) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415255) (lf 140752723689542) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153058410315186392) (lf 828759098526203926) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1318945) (lf 16644104312) (lf 1318945) (lf 1318945)) (node (lf 4228309039) (lf 136354743648356) (lf 4228309039) (lf 4228309039)) (node (lf 140202699612367) (lf 8560226075896518934540) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178765) (lf 17181311002) (lf 3178765) (lf 3178765))) (node (node (lf 3959791659) (lf 7527082325669036064814) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 15235153940) (lf 1663051) (lf 1663051)) (node (lf 136355080077480) (lf 7674674275065304383502) (lf 136355080077480) (lf 136355080077480)) (node (lf 3547567) (lf 1153025968949411872) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 7674737335355692335136) (lf 155655)) (node (lf 12550774955) (lf 8486313017503677579310) (lf 12550774955) (lf 12550774955)) (node (lf 6107521091) (lf 124807857881108) (lf 6107521091) (lf 6107521091)) (node (lf 892971) (lf 8191201123528620867598) (lf 892971) (lf 892971))) (node (node (lf 2885902347) (lf 3424627) (lf 140749837828152) (lf 2885902347)) (node (lf 8781505959783715651726) (lf 126455917625396) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781587041621250719886) (lf 846767996055027750) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958547) (lf 17181310996) (lf 958547) (lf 958547))) (node (node (lf 3691192343) (lf 98965107114036) (lf 7969930293024530235454) (lf 3691192343)) (node (lf 136351858458792) (lf 9372062984415078187066) (lf 136351858458792) (lf 136351858458792)) (node (lf 135804653068439) (lf 140754334384208) (lf 135804653068439) (lf 135804653068439)) (node (lf 1024123) (lf 936845489583292438) (lf 1024123) (lf 1024123))) (node (node (lf 11476967587) (lf 17046741118) (lf 11476967587) (lf 11476967587)) (node (lf 12819316910) (lf 138553901154406) (lf 12819316910) (lf 12819316910)) (node (lf 139652943790286) (lf 1153049057351761932) (lf 139652943790286) (lf 139652943790286)) (node (lf 3162383) (lf 936852081955274778) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3342673) (lf 828759099465728036) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 927837188266770478) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 1022424877619511318) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859787) (lf 1153043559927758862) (lf 1859787) (lf 1859787))) (node (node (lf 11611021453) (lf 3473789) (lf 990899681972944964) (lf 11611021453)) (node (lf 12148170915) (lf 1026922976333217846) (lf 12148170915) (lf 12148170915)) (node (lf 14027440272) (lf 17181728944) (lf 14027440272) (lf 14027440272)) (node (lf 1859795) (lf 140751984590868) (lf 1859795) (lf 1859795))) (node (node (lf 3825475609) (lf 12482723845) (lf 8560226107782356140102) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 9298185946023162839116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564384921) (lf 140746883760140) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606910172) (lf 1153024868766679062) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 125906229436579) (lf 1144052852877934716) (lf 125906229436579) (lf 125906229436579)) (node (lf 97322144410151951708749891) (lf 9372063008604333998182) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 130307766132933) (lf 7674521152677973508110) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178789) (lf 140752387293210) (lf 3178789) (lf 3178789)))) (node (node (node (lf 319495) (lf 3539291) (lf 7674737337554715590692) (lf 319495)) (node (lf 130303739076749) (lf 918833285130797108) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 127558583386138) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 114354578210836) (lf 7315497005) (lf 7315497005))) (node (node (lf 927837190347636870) (lf 11543830572) (lf 140752387965022) (lf 927837190347636870)) (node (lf 101716973740197) (lf 1135026961187029046) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569875) (lf 1022425979681292348) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 6051252714582900473878) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832607373) (lf 1135019265209892940) (lf 14832607373) (lf 14832607373)) (node (lf 103916399665325) (lf 1035941171509903438) (lf 103916399665325) (lf 103916399665325)) (node (lf 1126021967331868874) (lf 8560009903114404757516) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304358756543) (lf 1153042460952985622) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 127005338427555) (lf 102266124582956) (lf 127005338427555) (lf 127005338427555)) (node (lf 15369609413) (lf 1022425976460066828) (lf 15369609413) (lf 15369609413)) (node (lf 128108608413863) (lf 7010483402019495477262) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457327) (lf 8560036935707285307424) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187975) (lf 3211625) (lf 1153025969352065062) (lf 1187975)) (node (lf 97318524510351) (lf 8412634130898297126964) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644899552838074382) (lf 1044959918857977888) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735119) (lf 1044925280483049492) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027071633) (lf 1135002772669693998) (lf 1153035866164822072) (lf 14027071633)) (node (lf 93696104730988573316399126) (lf 117660227125306) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151126) (lf 140754334236734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543862660726840) (lf 6936714444521079078934) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6375858209) (lf 119855693824090) (lf 6375858209) (lf 6375858209)) (node (lf 4228309039) (lf 9372081014206750490710) (lf 4228309039) (lf 4228309039)) (node (lf 69825364451415) (lf 7674674273965792755724) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293443) (lf 891803990382395418) (lf 3293443) (lf 3293443))) (node (node (lf 15637749927) (lf 125355869110316) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489704943750) (lf 1022425976594284558) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454227497) (lf 855780695753605134) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391803) (lf 7305739403486046912544) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 1153030366995988512) (lf 548875)) (node (lf 11745452171) (lf 918829986595913774) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 138003608223764) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 7674728318260832927758) (lf 811051) (lf 811051))) (node (node (lf 11476787339) (lf 3408249) (lf 936852088397889596) (lf 11476787339)) (node (lf 97318524526737) (lf 139650057355316) (lf 97318524526737) (lf 97318524526737)) (node (lf 1712209) (lf 1022431475763118118) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 1044936275599491092) (lf 974899) (lf 974899))) (node (node (lf 83573018345606) (lf 102263507337270) (lf 8560262132181328658494) (lf 83573018345606)) (node (lf 1116994424494424216) (lf 119860458373196) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076798002144061571222) (lf 140753059471464) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072827) (lf 1044931880640380950) (lf 2072827) (lf 2072827))) (node (node (lf 12013887651) (lf 125353386180708) (lf 12013887651) (lf 12013887651)) (node (lf 17047216302) (lf 17046683760) (lf 17047216302) (lf 17047216302)) (node (lf 811075) (lf 96766552866830) (lf 811075) (lf 811075)) (node (lf 3195157) (lf 972881979022753818) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3490135) (lf 891809494249029668) (lf 1597603)) (node (lf 97318390292621) (lf 9150548926545760272430) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947084) (lf 124805307432986) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1663147) (lf 738672804676943892) (lf 1663147) (lf 1663147))) (node (node (lf 1171471) (lf 3383707) (lf 972886382975057990) (lf 1171471)) (node (lf 837768498751226002) (lf 981896874993221686) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5839151171) (lf 1022421581366280248) (lf 5839151171) (lf 5839151171)) (node (lf 8389599349) (lf 738672804676976662) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393367) (lf 1026922978548154426) (lf 1153043563685855302) (lf 12416393367)) (node (lf 1126004372998078634) (lf 117661569302606) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52233044189211) (lf 6789077436038792790028) (lf 52233044189211) (lf 52233044189211)) (node (lf 1139548160517701820) (lf 1153025968278323222) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 6641602578041397330052) (lf 9371729710346070769708) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 138001326563388) (lf 14161600707) (lf 14161600707)) (node (lf 1062977070778040484) (lf 96766552915982) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3162407) (lf 6789140497428692369440) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3318163) (lf 828759099599945766) (lf 1368199)) (node (lf 8707655931444491223180) (lf 1026919677798301748) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 1022408385615937568) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 96767760924692) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957263) (lf 1135001673023848492) (lf 8191201146618365050936) (lf 5435957263)) (node (lf 103366442524850) (lf 16643981366) (lf 103366442524850) (lf 103366442524850)) (node (lf 14832836805) (lf 1022438074309378108) (lf 14832836805) (lf 14832836805)) (node (lf 7986667575) (lf 6936696430122569564182) (lf 7986667575) (lf 7986667575))) (node (node (lf 120958896832652) (lf 13825515598) (lf 120958896832652) (lf 120958896832652)) (node (lf 139100906021037) (lf 119861129461846) (lf 139100906021037) (lf 139100906021037)) (node (lf 191323345494106) (lf 7674584201973245181964) (lf 191323345494106) (lf 191323345494106)) (node (lf 9445881521099733975230) (lf 96767760924698) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1035923583082487942) (lf 8043699245025388494892) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98530627489893313900199942) (lf 140752723214348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 1153009475066789902) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424565) (lf 855780696961564704) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253509) (lf 3359083) (lf 1153035864956862502) (lf 1253509)) (node (lf 105015240155279) (lf 8486430114392524308532) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405666967751) (lf 124806382256164) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911055) (lf 936839987327189012) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 918833288956182580) (lf 1153049060304551992) (lf 1543675923)) (node (lf 3825655849) (lf 119859250413626) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748167) (lf 1044959921273897028) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456473) (lf 1153011674626949142) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4228079631) (lf 15436128358) (lf 4228079631) (lf 4228079631)) (node (lf 8523341871) (lf 136354072559706) (lf 8523341871) (lf 8523341871)) (node (lf 8523604059) (lf 7674701295563557027852) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 104465416306714) (lf 3383707) (lf 3383707))) (node (node (lf 12416589993) (lf 138550008840236) (lf 12416589993) (lf 12416589993)) (node (lf 7047028807) (lf 1044959917650018318) (lf 7047028807) (lf 7047028807)) (node (lf 136904835916005) (lf 990888684574965774) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522875) (lf 1153022670414479392) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1153035864554209312) (lf 1204357)) (node (lf 1417261) (lf 1116988373153005614) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 124804636295190) (lf 14698504387) (lf 14698504387)) (node (lf 1941731) (lf 8191246159524894654478) (lf 1941731) (lf 1941731))) (node (node (lf 9887652990688889487364) (lf 3506553) (lf 1044938479454978108) (lf 9887652990688889487364)) (node (lf 97318457409680) (lf 9298194940028278063156) (lf 97318457409680) (lf 97318457409680)) (node (lf 62127843418185) (lf 103365904982076) (lf 62127843418185) (lf 62127843418185)) (node (lf 111830139851395718072385586) (lf 1044938474622779412) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 442375) (lf 7674737355146901635140) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 125358016593996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 1152999579327774732) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 7231952421693516349462) (lf 2072701) (lf 2072701))) (node (node (lf 55528894341157) (lf 126452763590758) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094107681) (lf 9150621013826612281444) (lf 4094107681) (lf 4094107681)) (node (lf 1859779) (lf 675618011176157198) (lf 1859779) (lf 1859779)) (node (lf 3326229) (lf 936856480001851418) (lf 3326229) (lf 3326229)))) (node (node (node (lf 303109) (lf 3277145) (lf 140749300858916) (lf 303109)) (node (lf 103915728511141) (lf 11677859886) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323589) (lf 124806918242330) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389533805) (lf 855766396733407252) (lf 8389533805) (lf 8389533805))) (node (node (lf 81605370723237347941498886) (lf 3506559) (lf 999913478297469008) (lf 81605370723237347941498886)) (node (lf 33538930286613) (lf 13825065014) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761491) (lf 1044959920468590648) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 855766396733440022) (lf 8389566517) (lf 8389566517))) (node (node (lf 14564139161) (lf 1135009369739460666) (lf 1153043564356943952) (lf 14564139161)) (node (lf 8389107771) (lf 9298140911126400680014) (lf 8389107771) (lf 8389107771)) (node (lf 104576584816600607743361050) (lf 720652908340920332) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902398014) (lf 1153030366324899862) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412526040113757855876) (lf 7600869300864496861228) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953832472922519257092) (lf 1022405085738827788) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273252903) (lf 999877188910268430) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375405) (lf 7674584212968361459744) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598023) (lf 3424613) (lf 999895885440335910) (lf 598023)) (node (lf 1433647) (lf 1144013269854765108) (lf 1433647) (lf 1433647)) (node (lf 52232238784583) (lf 1022420480244023328) (lf 52232238784583) (lf 52232238784583)) (node (lf 1957999) (lf 891800691847462932) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 918829990421299246) (lf 1153025970560024632) (lf 9731956877)) (node (lf 34638441930791) (lf 1135032458745249846) (lf 34638441930791) (lf 34638441930791)) (node (lf 14765670596) (lf 140750105632828) (lf 14765670596) (lf 14765670596)) (node (lf 17114783975) (lf 7674566193072293806102) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214813711) (lf 113258758275150) (lf 2214813711) (lf 2214813711)) (node (lf 16980091061) (lf 136353804124246) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 882802293383659532) (lf 14832853197) (lf 14832853197)) (node (lf 141304291885304) (lf 936836688792256538) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 3825541159) (lf 9371864818334892130348) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768159698950) (lf 124804099424270) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243941) (lf 7969732108252646506510) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408183) (lf 972874287273410592) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384601) (lf 3375473) (lf 855785096081817656) (lf 1384601)) (node (lf 96218744414351) (lf 8486466143189543338036) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439695047) (lf 1022424878559035428) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040714415) (lf 104465416306708) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 12080685108) (lf 1153029269363392572) (lf 14161207443)) (node (lf 3825639465) (lf 126456320278586) (lf 3825639465) (lf 3825639465)) (node (lf 122610110881943) (lf 1022435875957178438) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303956185273) (lf 7305658333195195957270) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6375858191) (lf 917511) (lf 6375858191) (lf 6375858191)) (node (lf 4228341807) (lf 9372081016405773746266) (lf 4228341807) (lf 4228341807)) (node (lf 8523604047) (lf 7674737324360576057356) (lf 8523604047) (lf 8523604047)) (node (lf 3260681) (lf 120958090969114) (lf 3260681) (lf 3260681))) (node (node (lf 1400875) (lf 9371981911925203976236) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 124805307432980) (lf 5973352521) (lf 5973352521)) (node (lf 128108541542568) (lf 6936804512115580141582) (lf 128108541542568) (lf 128108541542568)) (node (lf 3440961) (lf 7674701306558673305632) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1153042461624074272) (lf 1204359)) (node (lf 11068316684945203691532) (lf 9371783754641110941742) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535388921869) (lf 124806382141462) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958115) (lf 8560226076996030562318) (lf 1958115) (lf 1958115))) (node (node (lf 9731940491) (lf 3375485) (lf 972881984928546878) (lf 9731940491)) (node (lf 3691421747) (lf 918836583665713206) (lf 3691421747) (lf 3691421747)) (node (lf 114912858316945) (lf 124807858749510) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023603) (lf 140750642249748) (lf 2023603) (lf 2023603))) (node (node (lf 5972893719) (lf 136347495350279) (lf 8560262135479863541828) (lf 5972893719)) (node (lf 105016045559987) (lf 138552156323916) (lf 105016045559987) (lf 105016045559987)) (node (lf 12691900403601495359512) (lf 96766418649100) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14020088513050138345532) (lf 1153022669743390742) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274414894044227608580) (lf 138547525812336) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 175925887434784) (lf 9298276031209849946212) (lf 175925887434784) (lf 175925887434784)) (node (lf 107598678076773038304280644) (lf 6789077437138304417806) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326231) (lf 140751447654426) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1613957) (lf 3391835) (lf 7231970443788607258660) (lf 1613957)) (node (lf 130304812916909) (lf 9371972905825460846638) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306960629957) (lf 124807723647002) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315693645) (lf 140747554865172) (lf 7315693645) (lf 7315693645))) (node (node (lf 783705509597364358) (lf 837764097616855084) (lf 140751985311832) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 1035945568885194806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698602707) (lf 1022421581634715708) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 990874387567820822) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404369013426299748362) (lf 1026932874152804428) (lf 1153049062452035672) (lf 10404369013426299748362)) (node (lf 4094074925) (lf 136353267253326) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675210) (lf 792721504742932492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304358953183) (lf 1153035863883120662) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 88859811084653856798556166) (lf 918828887084285996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940561512800755716) (lf 846753702403866636) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407277777095) (lf 6125039686479826386958) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522861) (lf 6789149504627947126816) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335897) (lf 3424615) (lf 1153022670817132582) (lf 335897)) (node (lf 11142328850567594819598) (lf 9297996781644673400884) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 52232104501263) (lf 1022431475360464928) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584210991) (lf 96768029392916) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715085) (lf 1035923580733145134) (lf 8191246182614638837816) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 9298077849736501100602) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775720983) (lf 936853182742134846) (lf 52232775720983) (lf 52232775720983)) (node (lf 66527500640313) (lf 8560009908611962896406) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228128791) (lf 1135024762768031830) (lf 4228128791) (lf 4228128791)) (node (lf 4228341815) (lf 9371972927815693402198) (lf 4228341815) (lf 4228341815)) (node (lf 2072797) (lf 990888684440748044) (lf 2072797) (lf 2072797)) (node (lf 17249059064) (lf 96768029392922) (lf 17249059064) (lf 17249059064))) (node (node (lf 7046897705) (lf 927836088755142700) (lf 7046897705) (lf 7046897705)) (node (lf 963883583311200390) (lf 124806382075918) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129454243913) (lf 8191102044336818536462) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178809) (lf 140749300826144) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1812045835) (lf 3482023) (lf 972878686393663544) (lf 1812045835)) (node (lf 131404458745999) (lf 9371909858729212428340) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532684431) (lf 1044959919126413348) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657386792662138960) (lf 118759067680788) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10182836929063844724740) (lf 1026919677798285319) (lf 1153040264479834172) (lf 10182836929063844724740)) (node (lf 94300641405253634983526424) (lf 139650460008506) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122609976631495) (lf 1022438075651555408) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410315186360) (lf 846773497035718678) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10805772432) (lf 16912523388) (lf 10805772432) (lf 10805772432)) (node (lf 69823216672815) (lf 138553766936676) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699579599) (lf 1153035863212032012) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195149) (lf 846777889042399258) (lf 3195149) (lf 3195149))) (node (node (lf 3020251147) (lf 7600869301964008489006) (lf 3020251147) (lf 3020251147)) (node (lf 5302231115) (lf 124806918242324) (lf 5302231115) (lf 5302231115)) (node (lf 909421) (lf 8191183109130111352846) (lf 909421) (lf 909421)) (node (lf 3424579) (lf 7305793446681575456800) (lf 3424579) (lf 3424579)))))))
set_option maxRecDepth 524288 in
private def p33465 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a645a1856516b54a662b3856b165d15c65b98b350ae22d3a94bc131021d4a5615082a314a94a4e17088b30fb3224c3ec52918d72221e44988870d2d1f3645187cc8f0f226c3c3528f86ca0dac55652058d8a1984288850f0ac60f2c39d92050b711dfe44e877ea51b04d4945c0e500f14a260738078a50f14a4380528592d225b403c528380ca066c940c7a90ee51dde3bb80fd10ea1e4a8e8c06523a220da93fc7751116209293ec0650eee21d441b8522a4f7037403c514da29a0e6293cc13700f149de0fe833d0631457e387915e8fdf0c643f78538a4eb039c2535157869a455a939c2ad0556483a90cc7110cea48623f7c7ef0ffa211a938c7110dae19b43a6525b8d9e496a937c7130aa61c9a8b0c70f22c149b6072817e9057224c41551438972450a410c851104149ae0748078a4d31ff43f752678fb6218643f8860a3bb1c341ba91dc915b22b43f287358e121cd43478314a4cb45f444f52618e1a0d7c8ee51878e1a0d8c09e9261062e18448c3526381d212a2930c363229d482e38a83850cea18c420c841724160cba8f1c58d23c5497e36286610e65497606d80c0a4170aac905525b82160b9a92cc3cd0b71495e1e08030a4ab175c33d5253a28249460f7830ea49f0d0c1ce524d88121112925c40d097215442a252138e2a451c196914905560ab4909524986a21c542af875f0e551e8644d87a0a48f474403251478e2a18bc1088213228d49160f685fa8fc7213c3f15243895a139a920c5c70bf11dbe3b787b690e7196c399461390e6184a91fc6d90e9548f638386c70e6d484638a86ab05560ab4908854691431c542a086ab065d1da63b488a0a477124433e51f58e16100c32191f4a473083431852378e2a08341c286750ea61a7c1975235878e1112919c6ab09a548c638a820d070a19d4193869f0ea548b6329922ca45f145c269522d8156094241ec8af107945e638a841922f248aa39cc7090e7148ae38a8213065948a62af872aa44f199c39c51718e2a45c2912c7070c8a0d0c38f839d2447228445187f48a271b2439b4297897612f40184293852e01d4149450d8a261a74286437f8cd21c24364837f0e69488620a84110061487e3e4921d8e121b1433087348b7b16342de521b8b2a19bc1ee86db0ba547ee20491faa4330e143a6521783ce07842d7486f8b2a16640e548458ede21bc309476b8ed621128fbc71523ed4856451883ea4271064908c4170061483e207840b006145ee8bd883ea41b0d3c328824ca4170ab401852098c76481e456876f10ee19ea902c85f1165480e2cb85990061206e43f881aa40319ec8ffc8a1114621e28fed14b10ed47ee32991b0a3f3100c38491f4a3ef0d4439751f591621da441f88ad0ede227c2a587190d0e14c28f9c65b23e31c2439a51ef8b2619242d751ed8e2a0cba8f5c18d03a147a61068286a3cf164c32691b08f934754456476d8eda1f223e2c7c510bf224c42f51e583f2096a184c3090c25478e1e685bca3c3038414c51df8156094a8eec2a306291cce3848732a3b704dc18751d99f9e3c040aa8f6ea3af20f48eac8af113d1f1e43f87c6a3a71f1c43f88b4a3a321d43bb51cf87520f82136c04f0b8209b40e551cd807e023421980aca39700f40f081850365472602781e304d207228e3c4bf0a8147061528326a0231a7c355850a89db13b427a86aca013470480483eb202147167e581df1fb9470e8e1901907f240428e1c3fb07ee40528e0c3ed07ee401a8dfc5c70a0546f60c281b0a37701441d6840907bd46e62c98597079146ce8d9900307e240528dbd1b7201a0fa480151b787de0fd47ff51b588ee0eb41ef51b387f20fd480043e787ce0f941f1846d075211121f3c47707cd46c638a82070c6146be09b91a6a35b19bc2048630a343080c8d04001801e00041db4fab9f563f1c0ea8fb89f5707640ee8faaa35700ec123843d0159140e0278502a35309a41c351a7809e079403c51a5870e19d41c54503839a00bc1f144ff8a0613fc35651a388da129a8d0c6710509467e0288078a33b08f414d519b9fb61d1c7ef51998b2a1c4436b86aca32f050416951958dee17ea3d4c89d0f5146460f09190a32704cc0bf5191809e06140e6518f81c2038c7ea518d81be03946a9518b809e078c0e7480d913620328c4c7070fca1fb43b7876b113e211429985350d0e181439051878d2a14da8c2d1810e42460e44f876f0fca220c18a860f0d2d460630086070d2e0c5444388930fd145fe33b848ca2fb22bc3f2517b8ed222c28bcc6ab0a8d45168a28546a2bb162c35c864122b945de175839aa2eb0a9416951738e1e0d648af45ad8b2616b28b8c32b0c3a1cba3fdc76d0ff545be09e831c82f3042c0bc516d8e3e181c18a516b8e2612fc2bc84130a7d45a638984bf0af2104c2a351678b260f1c2d943458d6e19141a2871aa2b70c5c344915aa2cb22c43f3c8a30fcd458e1508314a2c3157c393515f8abe1cba8aec1970b49456e18c86070e354566384883d107e1dbc3b4889f11621c642ff8732a2af081c19548718e1219a40fc87350c2622c4184c8a310e10c1e1848077060d455635786430e35454e15581cca2a31acc17d86e4a29f1c2c09e8318a29b1fcc8a5c8af115945262a286ab0659451e2a29145898a131c01843e7875a0f9a8a1c5530a7d450603980770535) (ReplayFast.packedGroup 6 0x49661e385aca41707c42fd52058da247e6339874a903b207441584e4a3bf036c062519d83f2184a242c623090944ae83885b7225546561d483e2a30b176437051818d724b6a8b7c709240945b6106920a8fdf1c343f751638e0e46128adc70722d945260259304a28b1c4c8a246038c064602457c70722b5228e3659258913b18dc8fc43e780a20f9a44dc1ef2329224e38a914891231c348b7488b8e124c22444c70925d5220e38992dc865f1c54197487f8e1a458a43ec04f254d21d60f7928a90db1c3493b486b8cbe4792434c65323bd144e384851290bb03848ce43198e1a0c622cfc58b0b3d16e62c685b8833700dc0cd419d806e06720ccc03703310ef601c83bc877300e41dc43b780720eda1ddc0390775026e019809a812f00cc04b40998066026204ec03301390436022810c81ff00d407f40b7808602da0dfc047037d070602381c0837b011c0de4103806a040a1dfc039077d067e01b819e8387011c0e14101806a040207ec03501f90f4602483d087a701241e943cf80920f3a1ebc04907ad0f5602483d48e6f1c2439b45bb8b1a16ea3dcc8a30f71215645188548ef322bc3bc4851915e2172414c8af10511f5645787d4802721d4009480790ea201a3d5c8750f551e0e43a8782902721d4434481190ea204a402c88b10091e4644587908ffb222c40847dd8ffa1f723e9c7fd0fa51efe3fe87be8f4b1ff43d2482f90a220ba309c87f0c25215e43f887c874f224c1d3484f912622423e7c8930f9d213644988568fe31fc4426480b8fe2202a424c7f110d920ee3f8883a904f1fc441348178fe2205a401c84f10d51ece42787b28f5b213c3d64763913a1d8a3ffc89d10911ebe44e88028ef7226c3d7469791121a5a3bcc8830d2d0e9e3ff83a680cb1dec03247738ef201923b8c77300c91d963b8806480271d9400947678ece004a3b1c76300254c3645c873aa61715bc1bd813d062e1a5438483190c221a3c306873b107f22c4451883f0a71489e3849226862b1c3418a431d8e1a0c7218bc70d062d0c6e386831a8e331c1c38c47218e0e1c8238fc7070e3d455638391548e771c2439d45358e1614d229cc70b0a7114c638585308a671c2c29945378e1614da2d0c58b0b41168e2c585a28b4b162c2d2446980a211a2979c04b25e54a5e0269296a4bb012c92e51578e2a455a91fc711247d47ae02791ea84db078c13652298e1e48a290bc593242d473e02891cea41b081c90651c78e26471a8e0c715238146d602891b4a37b07848de51bf83ce46fa8d5c0e32355463e06f918e8393013c0e441cb809e072a0e6c04f0399074602781d087c701441f143e180a20f821efc05107bd0f9602883e48e9f1c443a7474d8e221d323a8c7110ea11d2e388874a8ea71c443a941cf809e073a0d8c03d0361454e02791528a871c4c2a145418e2615022a3c7130a8d14fe389853e8a8b1c4c2a251438e26450a395c70f0e5506462cc81908763165c1d840c38096030a063c04b018d174e2ca85d2822301340884115809a0452089c04d0225031602580c4817f012c05f40c180960302056c03b0159043e026810e8b5f164c2d745b18b2616c22e8c5950ba1173e2ca85ce8b9b16542e641af807a06ba0dbc03d036d06ce01e81b2836b00f40da43c9807e0f22193c715064d0ca638a832886571c54195432d8e2a0cb21a2c707068916ce2c985b28e5f1c3c397472d8e1e1cb2394c70f0e511c9e3878726a5ef012c97b52ed8e0e4bb2925c713249521be027886ea37300fc8dc5309870615d49755307871e428a982c0bf011e4c0e048863081f7019407d878f0ee53da67b48fc902ae37827d4ce2902ae3ea2980d0c9217e1b7c84352ff87c6165c1d786aca5f71ab407c92faa5fb18a410982110d5a130626084c300614bee31492faa54b049401c92a4a5f7189c0499202a5f3414483a82db1dfd4bde06e846b25e511a623483ad07c14bd634d86fca5e7024406052f18096013c14252ef8c82065c11052ed8e161c245bb52eb8cca1b1439d52e98daa149438052e78a4a1432972c4b709a94b8e5a0856b16e14b8637e86ff026e0c1296fc40909114b7625c86ac915b163433286cd037616ea3f2c70711591dbe3b787e48f8b1f1412d52db8b16214c3e585a1057a175417486fea5b31ad431e871b8e0e1c6a96bc6d124311f463e887bd90fe1ef296ac7d911494b4e037806d02fd4b4601e9174a59f15240a552cd8402498238ec7070e39458e1009162a3ab08b431848ad8e364754456481f90fe207a965c5670e654b2601d8148a58f22ac3fd8398a43f1c1c90f871a89df13bc35647bb832e1eea962c2a105794b0e15786aca58312e426b52bf807a0a941a482d290b30af442c887f0fa14af60fe833524c11eee35c858b0c8207e419f85a10442215c44987baa5770a7c17582dea5731aac26a47c1915e1f0295bc1d519214a7694e8064865f099c137832ea56b45f43f952b38972155426b52b18aba1132957c5250a154ab643f885899e7341c679842717a14aae388871504de0e323bac88b0eea019293fd27f00c94a06032928103314aa642b88931149339e1ca8ce6a54f09a40e5479991361e62945c1332515221645188850d2d1dde3bb8064a54b4a7c07e92a3906a1e3e44e878ea543152c590529f87e6148a94ec77f0ee54a6e2a5893ca533)) (q (ReplayFast.packedGroup 6 0x19342d754b781aa209424d8451289152d606880330242040c3c98783248e001404c54b3825e079418547b58b6e06fc1ea88170f6952c63bd81bd04ae02faa57c46b0c6210de2d38437079152b62df847f07c152ae2e184f907c552a60688033008a03bc3bb54a78c3a18bc22554a582660364a18479f902e1e7a245c3a3076d1216242848aa94719b43a945df808e00dc0c185df037e1dec3d387650bca066a3c2c3b710161e12a50c5fb293f01dc295513f80e614aa895d12b227d527621d84a8a93751fc254540180ee5002a4cd48d01f9525e0f78298a92b12e42aa8540a9271e0404c53958aae4e5296fc67325bd524634e84d2a91f1854311844aa7b7194c9ed548d90161e5a941c12528ad177e01b85df0bae4a0aa45c075094d480631b9200a91303a42535487a2ee488ca42c6370d6e0d0438d548390ae1fe2a40c6510e5d51fe218843d0c6151f60ed8037008a0474923547b83e61bec2fe5479824a03bc270810ca8ef060c02c805b0f661f8c3d681c105fe17640ce54758a561b4c356547389961ab2a38c471018551be21c946d81c612a2a35c2a90615225e06b8896a8d3038c253546781de03f2a32c1890365518e2d585fc801b03fc0068096a8c313ec088545f80ea17daa2ec5c30bf1516e37d830aa8b30374252545781e203f2a2ac46d0a0a0f7aa29c78f01f951463d68794a89f0b6c0c181c0a89b0aa4018544b80fa02daa24c08901ae030239ad14b22fa1cd2a23c7f50fe61f9c8a58734a88b1c34a2186130fd622d439a54438d161a4ca20d1f1287f459418a543d83d206ca900d2010e3150ee910940ca8730b3c16981eb036150de14f82eb057950d60729192a867060c0ce81c10b3616d42fc5431807e01e24ddca5f066a26ea4e5c33f0666272a44bc089015920be4178896a85f0a5c26a542d8ace2da2a15c5ff23e150a6954859ea84f03347ea542581aa033c6e04e63806a00e401b8e62a8471eb43b95421972617645c0541f825e0c32a0ec84f1165506e0c18198a83308e40d849b386860cdc1a089b2a82f1574269527f865a49fc19454158e2a0a9419686290d59504e103832aa82304b4089540f81b20312a06c66f0c61371e0b48dc6a8170d2c15287290c3a0cb29fec36927f94eee14f93baa81307749235407870a083490c869f23d950163c18792a8070a841998316a80301cc14c53fba48e4fea9ffca8916f6065c4f553fd82161b3c9f953fb906e147a9fcc29d06594fde3638736a31304f48c453f58c861c7a912c36d24494fce17593f1853e0b829f7c20d23d90c9e103834d064d4fb608582e0a3130cdc1b19188915f0cdc45753eb83260ecc2d953cb8d7a4f2a9f4c66f0db60f742e653e7832e1ae42d053e58702144a9f1c61106394f86347873aa7bf0cec43f489186ee080444847218c0e1c829eec203050d4f6e1018630a7b319d41c28752a7af06b4169538386920a949c193d586924ee28e0c2a525fa47028bbc34122ed0ee62cd83b8a7a719b42e953d185e61b929e7c59326694f360dd925aa7971c643e48736a7934bf419653c78db61ab29e2c64316354f0e368874ea7831b4c2e953bf835a0b52992c64326494ef60d685aea4cf1b340dd88ad24ce0b7a9ddc58d0d9a221a9dcc2a506514676335919ca76f084c19553b5816a19ac12e47798ef2227a9d9c3a909a94ec616d86e4a75f042c3679242a75b0a8c18b5189a3120c5a9d5c131022528761be837314391f4e3e98696a75310242c153a78c2214e29d2c4b709a54e8e099830ca7430f04268539f80e612a29cec2a5059d4cc61a69330848b0914318539b825a043a9ccc1ad272f19342d95395881a4dba9c9c65127230d64397538f866a07f418c538d8cee18c29c5c84f0fd14e2609a852aa70f10342ab8544a70b0a943565383865a49fe106838e893b49fc24e53818d7a1abc302537f8c7a1ad438c537d8ac21cba9bdc35122e14de610391c0a6ef08449bac213052d485e3699216a637103498d5373a286186c93753718dae19b43a5536f8ca602ac22551598c8a0d0c38d4605a2b214c4302860b0e321f24399536da2ca1cda9b5d14b0a62182c3995369a55a167a9aec5d50df94d16369859507ba12dc97485252689485e2f79216a1c343842708f1ea42f17342e886150ce2485c9ae81c8a6cf12e426853658f921c6a9b1c6710b994d860c481aea6bf1954318535d830a16ba9adc2a106764d4a9acc3a907bd15462a884b926af0f1c26b535582aa139a92bc2a724ae135a9a9c71b26a3499418b534f8cda1b5c2e985cd269b079c2fe534b896e13429a4c4b70d594d1e0f381c8a68b1ab428880f5266d4d0e90a8530a6830edc4058064a67f1924393533d8d62167a428c85111194cee32485aca6731da44475337825e043a99ac1f30bed4cce35885d90dc54cc6103832ca65f0d24196532da2824cae0f78304a6530a1c144820b0399443e2a48530a03308341934f41a0323d040af910ea64f065c8c05325a3ae1c8291ac64b24694c8e33a93218da21d2a98fc40d0aa214fa98ec64922c14c6e2a88542a63319d491f53178cea1d4298ac6430e3149663259258a6271abc988c6430a964b748eb8718a61f037406253098ce648fa982c4f30a554bae32785610e4d4b76256854b25b7100c29852a79b9e057c6d5528b83e217da93bc4050a61) (ReplayFast.packedGroup 6 0x784aa84777806a1ddaaedc035024a0fdc3bb55d9874616dc1e855d7847e0a4a04dc07d084e026aaeac4b70a29574e01d80df00f111ae23584750c6157463398752ab9f12142048483291e19dcac955cd86660d8443f55cb8d5e1c6aae4c57f27b1571e1b281fd0e694c262bf9308ab8b1b241b582eb229a47c223fc355290111e623c847f0c61570e13382730c61570607894be845303c415c80fe843f087c3038228ab7f04c427b8110ab7b011c1f785b70ee61ecc0e055bb806e047c02283fb281156e607895b7824a56d607e95b3a546146aad8c47b25e556be23e83deab5b07540c1819cab5712dc29284d4800720449238003079d56a623e9358877312942fb841d0771569e01c83f3248d5696ad08395197d568e64c8397192956861cb8393195d566e314959aab3f012c033828b0531561eac38c71195a0aec5ff559d819a2fa2acdc2532b1609428b9c65122e5027621380d30139560e2db8a6ea56f0adc09180fe9657175c5954ceb99d633bc1f88d0298ff560c95b8c7eab330aeca0d55978f2603f2acac0d72b27022405f5591807a00ec129558f81a2563603f8096ab17164c2cc943cab13156c1e45587ab0e300c15a8bf8ab0f0adc15c8c74ab0b0b4c183558383ba07646364ceb87f20fd4675528183064a02ac0d41d243955f6abe8770aaff034406a8bc8801b1e3c006557d8f1e040aabdc03500723012abcc26f053155de04480c2aaeb328c0ec8c82968f115c2db8b46aae701d4039830eaae3124c029556f8196491aab6c2f3149947462c9859923a155aeab48b790bc62e0aab4c5d90bba2deaab3d17d0f9530de61b8c3105722fd2ab2c59d18b5558e2ca8599039955862399448aabf4bac8dc55598b2616549458ca6aaaf16542cb84f307c5532621a83c892ef019440583be92e331c42ce8cb092d7164c2ca896b12e2175c4bb54b3839a0a0aa4ec0e32939518607184a2965f15dc59751d183d606ca6f0cc53189a0ae45fb4bf183e60c12484c5930b2a20de03b85f69027196c35e91f08a13159c5734007808a001c6d54053a3a2146a003cbf317e201240238e191bc2014c2e385cb000e1bf437f84fb2991001e5f88bf3008e37840248e1900a6172ca6280070a12388a003c9090b36001c0238de12966380c5f88bf30092386402985cb298a171c71485b500ae015436f85ed102620dcaaf95610221242600380471bc252cc70180491c32014c2e38e292396376ca3089091c45554e0c682aea8c3011c6f08bf117e6012470c80530b965314284491fa3965544281c64d0b59014e0238de1009238645f98bf100a60734015818d0a02140c08849098dbe242415c8d948a1304c4a3040538092386403b80531c4613ec1f1802d0221014e0238de103ca380c0f38e29000e145c36f870512120bac48f4007809238640038bf117e6140427d95530a12373a003c0471bc2012470c80072ab204bc09885031c06388c2e386df1c51001e158800700a65564ab08d952aae20d2aacc0471bc2012470c8bf317e25562ab0c05300ae04c42918e22aabf012470c805300ae136c27d851f1c45557625b84bd022149060f39240aab7201c41b5559822200b4a6285cb07c514260968113021e03d4280c5010a121ab2aa9c0471bc255640248e19031a0734aa9955b283e380aaadc3951bea4724706555983c637d2aabc78f01fd140e03b8502aaab07940e655538b8e172c37e5551830a06baaa7c1b3239607b42e753478ba64d1c2e6554d8b6607b42d6554b8c960f0c2d955498ca6094aa71c6b129c5551e37686acaa8b155c9095543a42255048f652118d564842aa0c62f0422084c8a2553f895a14e2a9ec6c923e154ee2ca86db269154e626a844109a54c9696e854b26491f4e0cb87d2914716344515537825a0442a9ac6ab0a76451c8f651d78e32475c93b51ffa2b247fca875533805607222efc1dd0bbd54c62bd8752aa5f042c79f552d825e044a99cd3390dc954ae45388570cf148462a3841924214b2e36392caaa531da438d55278c9a0942a92c5e30dc146b62ca91acaa4722cc42786e0a89b0814104944caa4349a445c91f0aa3f0dac8f8551d8bae1964a87551ba9c21b82a8cc6e110a216e2a8bc2a905a554568f8860d0629544e371884f10f54b1617d92c4aa231b6c2e6550f8c7619ea211c42304491f4ea1b829f0fa554360f681b6aa1712ec1e455098cb60d94a2255078bde1c0aa82c10505c1540e09e9402aa031a2434186870fb220ac17084e705d2145c38054ff891e1a02a7ec2f306be4af4a7dd2b507314fae40d87bd085a4fac11054f983fa0c52a7bc5d50cf553d60c281c8a9e707cc18653758d5653049ba832ca9e316ac26a485590aa21e2a77c5e30b4253b6a7086e2a9d715741e394e989b2539e26b94e5896e14aaa71c5e30b3d538642a888ea6d34da444a54df826a5376073817ea9b7452c8f854d985520b3aa6bc4b90aaa134aa6ac5d70b3d534e35b833b0e3553468fe8732a77b19349de51c18e2a4702431c8630fba0b9aa67c4a10952037424654cd81ea03dca65c6ef0d59503615c8198a3770f8c1ef91bb2819532609786f3298f0444a62c0f701ea1ab29edc4090cee4f6aa61c0ef01fd113e2fb93c10bf9111e227861b088d53061558211065952fe1f483a301fa52341db54bd8b6e06faa5dc1a52973))) (q (q (ReplayFast.packedGroup 6 0x53640d7430b804a007c00b802b1932326c37d963d098257c4185545d802e467c09a8fcd285f00b40b0909509e656bc408d62f1bc9129664d8c99016242341dc8e750232011408285c501da009400b802b102216a4a1781af094a51748cf81390eee51840a184d8a8c3355412880d30196080c84794711bc9517608c80450b8a03b40648776894b00ac0d78119008a17140768777002e00b464c8c9b0192467c0998fcd01a203540668d55211e37941198471295a51fc252542f9022166c73a8c9b193202c484683b92116046402280350b8a009400b82b1055206b4a6182cf0f26201c92383bf019210748cf80ad026635540688fcc902302c48468e750232011401a85c5005606cc15882a929861e4c92382cf002e03248cf802b036600b464c8c9b02660c0c7e685f901aa03342e1908f1bca57c423884c307bd2006012801f002e00aca1743b9804a007c00b802b0b560a5c0d982a9059e1ab4378945c816339d408c8045006a17140768025003e005c015802d0f360ee484880b1211616acaee829703660ac407f84d32a721e4c21a8d55248e034c84740b189c2046402280350b8a009401583a30f3e530c15881b30b360eec40087af101a02c43b8479f89c201142e280250f1a1e4c406924701630f3c0648451016258d21dcc79b077239d4015946b211620443cf953b03652046082801f002e00ac0648079026e04d483a92f91f9a0b640e480cd2c111e7e2cd83a30232011401a85c50f3b019440583ba8f370fb41f4909128d6422a1dcce750232011401a85c529e24244a35908b07460ee427190950f360194405879d0b360eea3cec02b2b6606ca3cdc01f002e032403c81351f9a034406a80cd1aaa423c6f2847328c21074ae08f6c87730e8c02285c501da007c00b810d0f3e1e6c3ce85b50f5e204492383cf0192114403c81351f9a03541dc908eab6739d4a78953b21211e7e086879f07a554ee1548025003e005c0158c9919360a5ca6582cf2c7a54ec2fc546b805616ac0d982a928d60b3aa78c11901da00aca3c879b0f1e53c484585ab2c6206caa78d4790f361e3c08c94f12986166c15881b2a9e30e8cb1c9478a8b704d4ae945c58b8a536400f80170056009414b8e750b8a41d40ef909703b640a40eb905103a606cc2d584d5039a171483a81db2052077c84b85ab2116166c0eb905100c616d42e385ef211a0e8c1dd8f6d1002202c406879707a6577c26d93891f99172e0158203039117062e085fa8b8b39d40e985cb28b60c140998fcd2122171477f960502c24252a2dc1d30b9604dcb19830a8b97074c015945b212e076482881cd03ba40a400f8017004a0a5c02f80ed1932326c15882a92be254ec73a85cb01fe42343cb883b29e2581c84854f18b8a3bfc031805f2c85516e00f80170056009414b81d3005a326464d8e752b664234b20905103aa40a4a2d95f10b861bc4a5594f10bf1516ea2d94f1036556ce2e28eff03a656cc158945b212213840e9945b2122018c02f80ed060e1b74b22c51f28a620d2ad9c5c51dfe018c02f81d301da03fc3cb883b2b66422ca3590912c87138428d546b993604dc37d963d28b651ac169953b0b5617e2ad9c0ed00be03fc3c988070b8a3bfc03181d319360e8cad983bb2122166c09b86fb2c7a17e4a35953aab671384031805f2b66530aa2dc13728b559062e381ccac7f04dc186563d826e14aab1dc47d018158e63cd87af077558de0d78503036558ce37c9098ac630ac407f45c583a6171483a812f2c620c122e2c1d30056326464d81d703be414484b85c5039958c6097963101ee074c64c8c9b2c6e41440ea9633205158deb1b90972c62326464d85c58b8a5312b04d6091bc958deb1880f703a6326464d81dd03be40a483a812f2c6757c4369830cac63074c0159633212e0764b1856339932326cb1994c4ac6b03046f2563381ea074c167812f0de20c32b18c1cd20a15816092802d01da03f43cb883b00c6146c29184db2c5e0bf46f290752b5e42342708eff025e58147b6562f82ae3db2b16c0ef02321e4407e562181a6109c04c561bac36136cb03909109c2504477f561b9932326cb1090912c36581c77f962b89fa58a6a629296ac430facb108e751eda56cca2b5621823e588477f562781a65896214962380fe0262b10d6212122049473a5621ac0e13f40968c991936587ea62810eac3739d408c961b1aaa5844b0f561b81be586c7b6561f9cea03bc07e87930f063554069809900fa58546f2561d8db215fcae8561bac0e149cb0d817f1f99586eb0381551dfe13dc0ad9094ac1707cc03c5607ac0e04d47b6960b1dfe05a4b098de4ac331554b0bc4b90a89585609a961381b205fab08c429084e424c267908aac1f04d40bf560d81be05fab05d607026a044ab04c27b2111581e0a68fcd2bfa42542aa85851eda57f484a8c99193605540ac8eff21121d2409894c6ac0b05540898efeac074e7c29556018dea4262affc1ed233d57f60ad8f6cabf712e42a047518ce61d42afcc791020557de00b801f00f157d60c482aeabe7005400e8078abe30b1c356400d8efe0032a72c07329c957be0398075058a0c12af6d4c52b7d57ae1d583c8abd311b427983deabcf1b5436983e2abcb0b1c0d955e3875246541ef95e18cde173aaefc12128ad0236045808d0c6157762d583c8aaa3) (ReplayFast.packedGroup 6 0x39d43da9075057212bc6f28075004a030405f867704ae11441e585c5005a326464d878d0f2620343bd87ab079e06f4ad683a305ae166c8459089079209e420494af09054fae2578de5005601d401280c108a2425c2db93eb07a9490607680fc8f6b12bc6f28025005601d405f8257018211442e281eb03e640a484b81830f6912be92084aea7d7086473a80ed28a6203a952c3df2bc20f8a94fc429102301f440851678c96459a260c4c1253b3f34920c02b235701dc40cc07502fd204606580988f3f1144253478582d23db2260c1551ed9129601c83f1248d10061fc83eb212e423464c8c9b07ee4244a5586ac843b55a45c1402b894a087409687850056425c200909107f6086473a85c501da007c00b87770086379406c8078843b1e142528f6d0056425c200909107f6086473a80ed1f9a0874847879f2116130495280730dba1b7c18690748f3f3db41fd85c501da1ddc024804302b642346f290950a0a56a210ec1491cea1e140159097080242441fd82190b8a03b401280e30eee0124021908d043a37923cdc0d5019a03448478de52ac235523c2c2191cea03b407e80c9094a00ac84b840121220fec10c801f002e1e5c41d8079025e41d42fcc6df0a45170e23883de894b00ac84b840121220fec10c8e750b8a03b40168eff008a1ddc2e184db09be138484a84a52119172e23e94488b8703f43cb883b07f6146a2e0c81700c913fe13a8630894b0f7c23695af211e033c6f244018056425c252908f07f210047e682191cea170477f81312bee13fc40845c181aa171407680450eed13fe06b8148894b1294846802509fe140606e821c89ff10046f284af9eda055c7e640b181ee03d405844a5843200ac84b8e750b8a03b402483ef094a3bfc098946a894b10047e684a5211e00940b0962f212a379423980dd01811296015909707de01242008fcd043239d42e280ed01aa1dda245c6eb298910062008eff008a00ac84b830b211e0fe409a821928e239d2200c135005a326464d80f701ea1004058908c880300ac84b830b211e0fe409a82191cea1714076801f002e0124a3043a780fe034c94e9620843339d408b8119024a048c77f909120ea326464d94c50de613f4295409b884e1e14b10402b9cea007c10c802b024204947e6945b212100ae10c809b205239d400f8017074e1004848945b1f9a00ac03c80d7102100ae00f945b1f9a1714076802b026204dc83a82b901fe1e343c9877b0f560e54844848b039209ec408448ba0a24be4a194401874e08643cd8e750b8a03b400b80fd0f1a1e4c3bd8807095e129420e840121160fccad3848b077e0edc846859b0022467c92085f920a216d40df81c104ae13fc7e680cd01aa379484784712aed13fe096813325f1129673a879b043212bc07680fd0f261eac28b85c509fe423caed80d51f9a08640128143015a026c25284d889ff086473a879b095e12a2252c02d0792166c2d384a4895f171407680c901c6576c84744a5a052171410b824d0336172c0c19050880303b407e879710761e6c2e2801f0872423caed83f7019e032406a8de50a3650c47e684db025a3bfc26f84e1212a56a484643a7874e580484843a781da39d407e879710761b7410c802d074e422c291851d07da0fdc26d908d211e0f8c21c85ef07910e9e73a80ed01fa1e5c41d86dd253d095627d852a843339d464c8c9b04320464092812323563bfa10ccd551cea03b400f801701fa0864064805d01a2034c0658fcd211e37941858079212204b40998255074e423212aceff0f2e20ec3c68799006a00940168c9919361384a3c82550a3e4be41d186dd018202fc2e08277295e422a1d3c025043b11c406042199aaa03b473a80fd0f261e0c3c687a10f321e6c04d9029006a1714012801f002e00ac0168c971932326c3bb84a5083a1e7c28b95db07e60fb4847908b211a0f2414b84d30b4e152427f94c51dfe3db4b20807f20a2025c0c1821d0432004c200842d27d620643f583a7095e12cc0869261027d13fe64c8c9b0d3e170c1f183e10a0213fc2388eff212a05d46f2479f9cea3554252879b01da17143bb90910f3e422cb0884cf211e0c2c0a9479f805a326464d83e907e2423484794ab061653147e6942f1dfd0ed620e859b076a0f2484544a581da03f43c98783013201fc7b643b98b3617f212ac3ed0f3d092e125861d04a9026e73a809b1dfe51743cd84a51f9a04b41dc94718b8a03b4a35c01f002e51863bb80c900f1517664c8c9b024a048c8d5d09120ea5334a6284fd2c791e6e015945c894b39d4090817d0772171407680250056326464d84a50f36423ca2e877701a203346aa8de5235602fc06092f7029a19dc318843b046602b2a2ec049008e4234b2090508f3712941dc8f6d1cea130606a81210b8a03b401287770092010c0ad908d1bca58ec84a44a59cea026c77f8f6d02420ee42e280ed005a03243bb80490086056c8468de5212a1414ad743b981363bfc07a80f7005a326464d879b211a0ee484583f3212204c4058c4fb28ea0f8a04dcc99193602c484683b92116026c1f99091005a0fc484795e9212a0c2c0b08fcc861704d407395f68137326c64c80b1211a0ee48458e750232011401a85c5003e00ac01684a52956517403980c90eea1e04185942f1f9a574c07380d91aaa423c6f2809b042e)) (q (ReplayFast.packedGroup 6 0x5b47665379868e4de2b45c1551e2948ee32e923aad1305840b28d9c8b770bcc0dd85baacf759ec7e5568780ea01cc18656858bba19ea840cf6b210614bc8405683a10637c499b815d1e195a061c2820d065559feaa09211065959f62a085430d5618bc19655fdabfa4252b3dcf6b02b6420a5d2c5e3174959e634e8546acef10cc2218630aceb0e149f754ef8c6a53bab39c7d5111959c631a85e329c6215433d566fa66e0b3ab36c6150c461112b35c1ef06191486290832cacd3197c33d56678da6173a413c065104e126ab32c5d5032616ba1edc05107b600c2b31d1bd05060a2c0f4964eacc3175c5d4565f83e20a6a83fd07f072a3f5ab2ec5dd1735596e074829a914322843178542acb30a0c92e828aacaf404494b8514acab00a40604851aa9a17ec2d645bb8d7e19642ee85bb10a21b8ab29c63b044959462fd85aeac9f036c14d564d8b6655340d7564b90c216f291ec3710aea48f2b24c36b2a79591e1b8856f0e6d4d0e96584ad0ace4d0c458538b8d6258cc9c593acac8b543cb20c84510ed58ee0dd82df04b658e63e387da8f8b19943e256358d92452c8be91f10c1a4982b19c5e329e1131eb1885410a86131c20c8030ac63131420b853eac5f194c22654f18d8653c20d1c1a3032157861c49567854a4cc23e2c1bb0f8a5782903c65b0c6a204c2f19206a58b0ccc0cb94f92ace4b12b0dc3330c6a58143b794f8ac23196c19f95c4ac130cfc0fc92eeac0f0cdc10092d924ca4982b02c19703fa0882b00c3370e36227c8be83650d92498430695e4abe315bc09e87390e6e1834305868d0fdd579e38d87c927c9552635c85e32bb150f63299549287a0942a89d5130cf557969b291f0a7bf534c93293deabc3175c45654f985420ce4a7c55d985da1b0c371549b81c6526aa3ac59528e950ee2ca943aa7931c549e4516f8b1a45baa7ec63729f9574e0929644ab7b0764ade559f80d6567a97ec71525f94bfe02892fea3bb1b248ee54cd86a6533228cc3ed0a31571e19a95c68a13142457754a9823652a2a21c609288555a61519568aab719b4aad553d8cb654f2a55c11f29550ede1fd83b6a8c3048ca30508d809a4232114c123045157261fa95d8ab330754acc55a585d25692a52c1f3294952f60ec94bca81b076ca0653338d7e4cca28fc0e10a3d4c3e239930e8bf307b42fc537d86ae4df2adac1eb2bc9518e0f69462ab67079cb20559b8db25722a0dc1d52835538e31a94e2a72319249c855778c2e566a451c663114553d607a9296a897032ca25541983d25062a13c0cf284d21f60f1887c90bb07bc42e41e183c253d2003c043000d528e36b94a2aa43193c9be51bd807a46f28eec3752a424772ab4c1fd06ea0c52aadc6d7268d535619994d4aa9705740b08dfeaa770d049639484a53b0aa494e5273a4e60cb2a7ed3652a7953c617986e2a58b1acc96254d586c253ecae6472d86b21cb2a66c1ad10d2552c10482052a2e00c2a57c5ff0c0e510293cc1ef24f152b61e480290159147e0f48239053514760f885fc8a33047c1d184e10776556c28f40618a32018428e54ab89c203cc08654798db61742a38c5ad036151ae0ec859d0306066a1e7c459019e1e043be87fd0f0e0f3ca33c00f016d09f6107827d2605201633b84868bf316ac0d943b7825617e2005c039100a1dd400583b6a8c30ae4081545da69e17d2a2dc2790c61516601183c8a8a704d40739430a8671bd42fe542f8f22515a12ac0e304a94fae0f8926aa70b039c254446f8b7e11bc1f0529d854e00c2944c02f036142462399458a11b04b494450518e2a4e1264dc33529f920ce15382a924411ed6ae1842d81b64522144c3ff08590a06144862505011e6e32f825c8b8b192439745218c3a1cba260c8b10fce4eb2257c5430a8a12fc2c44401a4060ea435682ab00610ed631a94d4843312fc2bd853e838718dca6940f78232519a015c5050221000e015800309b6130477f8077022502c63bf9622800702c48488003211a03dc10c8e7501da56d2058c003211a130477f802b00ee00b464c8c9b016103de2608eff01ea00ac03b802d1932326c07b909707f60fd4848908b09f614acaf3947281ef00b42608eff01ee03d4200908f00ba086473a8f6d005601d42e280ed004a079c0f681f320a240a483a82b90386424407f87930f061eaca0d95ad042e0ed4b1183f31aaa422c12ac4390159070e2608eff01ea03dc01580771932326ca6582548007130477f80f501ee00ac03b8c991936000c1f683ef2122425ca65852b09fa5312001c4c11dfe39d4015800320a2079483a81e120520ae40f3909704323db407a80770b8a326464d82290f1a1e4c3cb880d0f5620ec0e19095095e0f541e780110746067484585d90a3e044c84884fd28e512be0158075004a114422f9634838739d410c802b000641440f0902903ca41d47b682291cea00d42e2804904321e4c923879b2539000e10c84c11dfe39d4015807700ea17140768025095e379406080bf08a2095c3da907527d6000c81481ed212e16dc1ea880f102a20343c787b3106603fc0e182ed022613dc2909090800712bc6f28049005601d401280c127d611cc84787b520ea114410c8e750b8a03b415c80ff0f26000c3cd961b1f994fae3da9075043239d47b6802b27d607b4814822900564fac0f690290306) (q (ReplayFast.packedGroup 6 0x5d9c39886e78dba183e2af970a8a9f0ccc15e419b83360b0619b976c8337153c459819b058222c43f392bd16b2159c2569215109e5d9c4c1897f13de1b9c28b860f0d622dfca6693d7163e1aac201910f09a5183e42783750d860a8c386831129e2221c30785d50b164ef4b97483987520f2231fc7e7242a4f8a160d7670e621b7418382f30eb65c1a0cdc4db0a9e22c43f392151166213c3ec88b5255a5d9c1ba86c3054612dc16082f3257a0b8416f8105151a27bc3738517023e134c26a94170a920ecc58f8403109653c42ea83fb03b24ef428d8b7f10725de431f819b0b49212e34386b10a622dfc2b193d70d3e143a373c2f30d864f4437386b10baa4ef45bf42c191621f9c459884f0fb21f3c1ba86c305460bb435994f92bb20b8416f86e507f6076408f851b107220d43c780f7058222440cd454f96e222cc3ec83750e621b7415183110aaa0e2c3ad86c32222153c4258e9b0f220bcc07b82e0aefb196c33c5765909e5d92173c047008a0b9abbdd4f727794f8e9f185388bf306142fc57798b1618fcbb957778792135abbac62308995dce38686690402184abacc6b105460bb40cb94f906725d643f455f18d665762a92c6b12a492d460858b50a6171ac431f85a0935b26b41a98a088337060c0cd5165a6164594af8577185e60b82bb7d26911721fb43b584ad0ace1cec3058538adaf5b5c07b576d8d861abcb82576b8bba228abb4c5532bf55d9e198837505e658d43f9839883371ecc3d681bf2666066abb2d22f0dc95d8e7f587eaaec30f7428a575f8cce15ac39d570585460dd4b82575d8db619c42e7422b845608ec3185527840e549abadc3b32a354fc617693f0acf3081c1485511a732271a3eec7dd05c14f1e2ca93c6a88719c4a88542b853e2a028fcc57d082659e48fc460981ea0452300d42b0c021824a218718a9fb196ca7e57598f9e0af2babc6370e31088e31c841f04451de62c5877926fd5d561ec83b0a68f1b6c9a353c7897e4f1aba9c1fd23b95d462a4933eae9f079c140574da98a0452b25d64b10591c863f387690e420c52ba5c12f0221546e2f1951b29c559f61a8967cae930d441954feb8e1a07f41ff8feaa8571c1c442888711622294a1557478d7a21ca8bdd17b25955d1632d92caae8716542fa8d0ea6ab15d49aa544186f219a410094408567168415986e2ae830d5c397573f815e0a2ab61c4052d855cf63a6874f2e7719cc2c1542ba8561c62b9cc6670aee1cca5bcc5e316f159460d79650a7bf0ddc9ef573781b20302b9acb1f168212445c65729ae522992b99c1890d595caeb9596f2ae630e5c80242198432188cb79572f95ea0cdc5bf572d8ab211fab95c6232e3d5ca6544849114d95c9e36c86acadeb5bd48d296f2ae4b571c3db57198c8e5c62b91c2c90d595b463f396d1061159f62ac91712cfa5c863a3872aae3f12fc2bd8546ae3b18bc2a2571b807a0b4ab8cc66707fe5112b8bc35f15a55c5633a9530a307488c8c157138afa5742a98c6d92a615c461b794daae1f47b434f8752ae1b22a498a570b8ebe1caab84c575169d5bfeb7f8a5d06822bf2b83d6ff21a5183e384860eae0b52bcb0055158c7619f2a6dc66923e15086a108b88965f15d45975443a9b6227a307c60f0d2e221c93488b32a29183e3079442947b28f457f970386de286ab80d7010aee15bc59a570196e615b45a156ff866e0ccc54656fdadfa2a3419f89eeadfb0d041a189b8adf719141a195e4947b0d941b08a3cadf3078c14852398e2219d491c56f7881a155c10c56f58db215ec3a751f98afa47e2b79c57b247d5bc63a391ecaa070d8ca8156ef86c60c5218cc36306315bb6b5c8a32a3070d0c8c156ebad0e381ab74c2f306be4f4444cc8990ff60e6a9a3c3db268d5b9e1af92c4adcb5a5c226468f85f61a3a80cc38520315b8e33685ccadc30bec54456df8cbe19f2b6ec03f007a16ca347c33f0d1d5b6e06c9148aadb0becab653d18d864f42b6ccd9f06d21d1c7f18df902ba3c52b6bc0130f25460e1b383988c070cdc383835f05461b3c30191830e355b5636a82a525fa4cbab69d29d0d595b46307869306295b3e01d814aa65f0a9499756cd87f21dd29f6c6cf27d95b2e1fc849aad930bacb59425f808e010c12f56c78d3e1c0ab62d26522b15b0e3358612ad830bac15f56bf8326088255cc65d15715af602780510ba55aee317824ead0b1964b4253b586da4ed2b5cc2a52ce95ace8ac92232d655ade07880fead6b0db4a9d56b386860e62b58c65d0cf55a8e2c696a2ad5f05f40a652c3805a00bc961428989220a22b56c3b3012a111ab55c35f27595aa625f86ac878700bc1e1964ca6fb193c9be485981c2597a347c63b032e178ca7785a10d1e2162b53c33529f653e2b52c897029559ae8a0966aad471b2c44356a1840253ec18a41a3854e068ab4fc66d0dae173ab4ec74702ca4252b4dc70d1082211c44392690c1e0c723f7c13d0fdd5a663ba94b6834708140d156978c3618bc12956958416071c0c85693807a00ec125441f883e19f2593c6390c6a2c9ab48c40908955a3e03b80730521552e7ed8f4f02da3b2a7f5c6470c25381e0f782909b8b371476781751fe1106e1d5841a9b870e5c6d0cdc31e4605946d04dc382c205747034d9f9b3e3fac76681751b85367eaa58f1b02ca367ab46cf511fd6) (ReplayFast.packedGroup 6 0x1b1c302579b869a5e6a8bbc36922ed57462b1856d2ba22cfabcdd79b2f3b45cc3b0579baf3648a45c8579b959e0da4ab38a8b05d654ec5c5579986ce54eabcbd63f09a55aa638996a8af2b00f4168570da37a5c342e75483a9060e72bc5c2f32f155e4e7018f1f02ba3fbabc5c6350bc65e2abc8c047250122463868890af0704f4bc149d7866e275ab55d6ab2f1b0d8c36182a305e65e32bc7c76126115b9632996e4af1b0e6cbb85789866e10141b1813d0ada5e249a956c3895a04f429c486d867a21b4932d26525b122462b6813d080a5b0c3f588432f122242bc5c65f2a255e2634a8538aa331b041e686632a31493e8ac9223249d3fe67fc901f0e8e40728cec58b23395e1e222814708915d1e856859d206d5be606d826b2df15c761bd833d2bc956062ec9580aa331764a8c558186d65604a7854efa9de227aa92c36b0e6d4dae41e936aa33b19048ce541dae3a4cba3e4c6bd2e8e5074a9247398f921ce2bc2c1f906115b0e10096c2af0714cc34a9188af0315a45ab569bad3614e2bbfc7e305fd4f86384866707fe184c3f588b527c20c52bbcc7ab0fc1592eb2584eaaedb196c39c57678bae228abb2d40124d94b762b492dcaeb315f4bac57058d925c128c1d18322b15d662098546ae1b07b42fe45b990c216e2b83d68f24d928ae32e865f14552e7e2ee85d7173d5ba63398482adcf0f8c241453f882615f429f56d78daa1c0ab62c5250b055abe072829aaccb501407b558f8aee489aaa4ce2702ba3d2aa8fc2fb0d661b8aa85c6c710e553be8a59710a9db1b24a8f54e1896e149428754978b0a120aa26c1e30316098c0e453e3884e087a9c6c6d10ea54e2e40f8466a503075494053698226043c36a94c4a66700fc02580db24f14c7699985d926d149de35987cf109e50dcb3295f0869f0d3ca405273855a47b207dc12501e203ea917c0e105351f4e19f87d297575d6c2ac914696cf194c103834d01560f1c939844c965315a498849fb86924e724fac20d2719278e3b5970c934b12b42b292769343215c3f5494b8aca4c924a4d50b09b106b61a99399035a4f5c1e2944c8f9b1abc1af82f3066e12c438cc7f507311a5e0778776810f0bcc1af8311010e0e2436e87190d2e45cc149907721120d5c183471986620bcc1af8311010e0e2436e86e70d2f1d6486b9687292e428a258c33713410e96b6292bc85c7100c3094087810e0bcc19b86af06be0b8c31b92c70e350b8e0cd8b8e832b47bcaa885ce810f065438c8697010e26942af819b0dba326c9f189f4810f0bcc151870d0d86162c35896e729da178c01c86e3111e22141d282a303361ac436185e30dc622343ea82e30e1a162c44788850b360d7c64d89e3010e26f20cac19b22e62e52043c4b12a9222343ea888f0f9a1f9c36186b129de0654151835f06664e2c18a82bf05c2021cb6b46978e32252434b894a934f157c2e2494b934a0d5c2af894a934b066c64d89fa9297066c64d89fb0b8a27d234bc19b0d2e252c2af855516ce12b45bb494b8d2e12ac358819b0d865c1c4a5835717551a5e358858b03360a8c38686c3110a1a5c44792692c664af44fc494b8d62066c361970729c20cd44fc49498e32066c151870d0d86080c8b98b67175626944d381ad1746162c3589633111e221425584ad2eb25c1a38cc3110dba4c7438b87590e320c1c179833721a60d6c10b86dd0e2e1d6418382f3066e434c25b86af05460d7c4eb922f0a92051c0a292a91d2235a47f795df280a563a38cd31d0d5e066c4a4894b06622ca42a4855d0e3222ac3fd835f05e60e62594c4b709a6145c4ebc6af27a2223c4d0c7e70ed24984303871a929712dc357819b13421074b57894a9343066c4a5855d1936275a4a4d31d096e1abc0cd82031342252420e8b292d5f152438c88a5113e22ac3ec917d0ff60a8c361835f05e60cdcb5582e1073705541cd4b2986a6252e357833729c125261a986af03360cdca70855d165225244a581aca9c3134c28b96af2dd1268698e84b70d5e066c36189a129c2152438c88a7114a4ab442797650766135428b93d0aecb066ca718b8ea9c31abcb838b8e93430d4c10184b70aba505c916865310d25c1c29381e9051e56444d08078a63b066ca7086b30d622d7c98e8a9d174626944d38c9b13f6080c0d6531d8d621acc0cd9761263a2a52bb0c357245145961bd9164ae87164cba143c38c960f0a1e7c3eb079d4f1e38993c6964f18dc59354a580965292adac1892b695d6e2ac83511026224a200c05108015d662aa8b76a9c35384bac41ad8c9a0d4c9cc81ad04a64f5c1e280a125395d660cd8b94a9c35d642af84b705e61b0ca70575983365cbe8b989f0a9db0bcc36196e70bc653b4a7156e783362a6cb7389f8858317641609332ae0f134c26b85172eb5538695e97650fd14f9e32085d927ce53849994b5f8dba1d7a53fc615247d106e048841a93c7066c5af89e32eb229fa396c6510e595b8e36b96e2ac53123c225474f8e9646943a755d982163cba596c6492db9243638886d90d5a1454b14901085c71b0c0238045121a0bb417147198e324c5431b8b2ca7c71d7c99f53518fce4c2e1008314a47718e491d52a9866e4d4438e484b8db65d820cdc84b033544468a188138c361cba160d4e12615066e16083750336204c5c6510fa5521c620cdc19b1097))))) (q (q (q (ReplayFast.packedGroup 6 0x25565c88acd070a158c513895712aa5504b3e967f265e2d2c1a68a7113be1adc9274b8b97162be25c8c57316a92e2e2b1897512f2550a5c2d5c32291101e203853884c3496cb1c826096fb5c7c311953096df06e4b9f4b5786ca53e259fd5cd0ede5822431c29f2d45205e0328775102e1e2ca3383d08b7b218c2de4b1d85c249a41cb831695f70c1c86b4acf8a964c524f6c6b7262125ee9db80be8e5b12e4bac45a58ce6123218ec567095a5dbc31f831d1162183439d453f8d121c6a18cc6cb23c5070e18c87610385144e389862708325b4a18cc31916de144c545972d0a7e27b2289d79f26ca16942898b1d1b862beca7c83390fd61ef442b8b8b0e5a58145be472d9b862bec0fe831916de10343278559044208940c9809523de112c2ea94fe8b4b16944f6863b1715169618c8b6f0ab24e445be86351715144ebcf936506322dbc2ac8dc315f653e43f5926910ae22e42898b93171648ec59f84130afa450a289c3190a262dba0e1c31916de370c57d979f03862e442ac872d267e27b45be864112f61ae4a7c81970fd64ab42d2897d87664b024bdc31916de070c5c885590a6e2a2a0e1c31916de155418c8b6f12fa188c0e18a8b12f60d4ca0596f31473535c9c4814c83870c645b7897d0c46502cb798b57159e370c57d82a12f3e042c36782eb05c21f5c3b481c3171525f618c961716dd25ee4f686451b862bec19e81fd06322dbc4bd84b9147125ee18c8b6f1b862bec4be897b097e45ac8e393870a8a2cfc2b1857b163a105c20c8b93253a0dec9e393e10b1a2e1251cc31916de370c57d81fd12fa25ec9c385410a8a2c74209841708322cfc2c4929d23322b3c5c292610b1a198cbb1490da712052a436c5590a6f0d5c395431986322e449b28b8b1b862bec0fe853717260c645c8863b0ebe0cd451c95088a6f0c645c885370c9e2c74201886d24ca2cfcb0e835d1b862bec18c8b910a6e19245be8b8b0ca227b419a857f03fa185c8a787eb096e215ca8e890d07ba2e12932c319172214dc3278b1d080619245be858b1b862bec32889ed03fa2e2c319870d0cba0c2443c923a9eff15b429a4a3988064bac58e486d96ae12b47bf876b1b862bec09e97810a7114de18c8b911b862bec8af917306ae27b4545979f2f4e5a9a18ccdc315f60d8c09e940b0a6e2c7419b886d13da0c6454582a10d6e500c9a987e90c7a1f3c5be9167032650da436cdc315f60d8c09e940b0a6e2c7419b81fd0c8a4e3c43687eb16fa1ef4b5f91668a6f370c57d83370a96190c2018f7f0ed6370c57d813d0a6a14dcae886870d2a0d749a9431986a63dfc3b58dc315f625f44bd9521299a2e445be863d0d6a499419b8b6f063228e45c5876127063364388978927b62cfa932d3950aae0d4c05594d702a64e2429394dc86330d4ca908b9112f625f4a668b7d1b862bec100813d066e499418c52238b4a213445292d88a7f370c57d81fd24461fac934917d0f7a215c45c87f30ab2144c5c98b8b06c60cd431d82210732064c174937d06ae2c74166923b0d5614fc59f45139b862bec1bd85130aee15d459f916b16ad50fe1ab970aa8174e0c5c553c98d6a58023f2c1fd067a0d943f293c90d1250fa9e4d1f10d061f929c1cb93159e370c57d83371b862bec32d86c906ea47c4458876903862a2c3f3938313da18dc45a885725b25dec5be5383867a55a2912c3752a793dfe3f68dc315f648947bf89eca44b48945c888a91716370c57d833725b22df40e18a8b12fa25ec0d65365a2e627b293fc6370e3548968b987ed13da488e6e18afb1eff4af45674f138ba6381e1d683de9bef07b40d84211855608448f64dc3a4fe370c1748acf05d64e745454dc3a4fe3c4c196821306525e6c9119681244a370cb438e07017e37dc001969d1f9937de196861d2f365eb44f64dc38e2a5e6c4f6922524fe488cb408f13065a187431286291bee2a2c1948dc306862e44149940b0e8e59ea6e1c7152f3627b4912927f24465a04789832d0c3a18943148df715160ca483a8fe129b210b4b378dc29bef0ac419f83071efe41d47f0842d02ae37da789d79b13da488c93f9681244a2b3c15682a515160c1c19f82eb1efe41d47f0968f02aa043c789527f959e5e7cbcd89ed06620d2454582eb06a22e449638344a49f0bac8c15223a49e488c1a48a8aa447493c5c98acf2f3627b415882eb060e49fc3ad92231f0a056c9b2527f86a2493e5c98acf2f3627b493f82a5249d4896567979b13da48945c99383249f2a2cb088b8aa447488c5c85225959e5e7cbcd89ed244a2e441a8924f15160c1c19f82eb21960e141499074a49f25ec4be8bab16de0d44567979b054a5ae4a0593d50e8e1d0414993c916ae5044bc0810b1e1948960be8acf2f3e5e6c4f6834324462a2c15296b906924cbc51c8213244a493c2a497a329b25bac0015223a2ee488c1a257b18c3a457abd7c6b7249d5746ae886d92f015eb61a1915f17215ea616982cf03d64e8ab4ecdc3021e5a3c84c969d1bc9370e6e197a92d0e381c77f815d1bc9370e6e187472f573c9c0ae8e08af5337dc0ae8f12af4f0bac56757a5a4320a4abd1c97d12f61ad45be82d3034e00c414b97a0a6cb5e6c4f68b910c8a5e7c198834915161adc9b28512af430f1426b5437a86e2b3a289c513159d478e33191e2af3f0da456746058ace) (ReplayFast.packedGroup 6 0x581464e889b14a6309a44dcc9d19e207bc0978c8b008e00d42ca889b174633bcb2b81d919da04943b880c92bee043a529ca5317ca036c61f81552326316a529c15d286a316a3d3c04703b21dc20dec0e5037a0b6c2f48c26837b06f456c8cef0dbe33b43b2c13524d906f63b281bd24da31dc174869b0d5204d43818c0505a20ae452941bd81ca06f412b81f105311d960de825703d2039414c41bd85d22e840de82db184e301463b82b90306048cabd81d7008e1e9c1798ba30eca4a043bd8217037e2a6467785b719d216542cb83e328be136c9fd8cec9747164c2ca8ba3251633ba5d1d66f07de517c67445e9825a05fa0decc05024655ec0eb81b9008e31dc0c182b9037a1ec43bd87a90fbe598417f87a715b21d942f48cee95b31b742c985950be91e9e5d18c770306327461287a718b61dec5c48c27025a49b23d3c7a7174631dc56c8be501962f146388c2518b603248a0817e98e3085c11e941b056a330a56cc7a7174631dc0c18ad9042e50346024ad9984a316c3d38ad90fbe2e8c63b805903ae31c466e82d705fe0ae46024c7184de5c1a612c395072e03340688cdd19862f945e2826f047a0a4a56ccad9174732741748ba18d524c44167958a95b306e417982fb2cc2327436e85930b2a147467785d90bc62b625cdc12101fd2e260eb82db0379290e0668bde947f5684ad28cac943f05745eb4a0b947e26be0aa815717a91f46569836915a61f444d78b890b2616544e685f51745273634d85930b2a4a2c37f49bd8b2a16640f181cc935f26bc4e68a0b137a0e2a4e6ca1f137b26f44e68349151d287e4d789bd143e4f1c54d4a1f97121aa450f82d0947f30640b48bd8943f18a430f859523220e2c1414a0b8c3e18a414192c119c927de2c9859500e217da4decb8905d632e43e8c7d10eb926be4fb89cd137a287c1a489af0b2628fc5c48599036a50845054a1f937a0d344e649bd93ee1f445218593147e1ad44e68b890712287c65782eb14160e941a989ae8fa327341ab972f0b2645cc5c48599036a26f454794210b2645cc5c48599036a31c43e88c9515322e2465785950b32325443e859317361a6c2cb8cb719662e84a7f870295334e0cb2f49bd939a16544de82eb153126f68b9859305d60d444de4b0983ce07324e6c9cd161232fa4deca61137a2a5495e87eb1536215ca8e4b09ac020e2a4e6cc25161245cc4e689bd066a580453049cd867e0cccb0089cc9613320c54e83332c022c22641c3412a79307660e8c2d0b6e30a2612cb890d520b3a5d4ccaf19120b6c61249f78b2a166412b81d119060e2464481bb25ea4f3c65f8337066a2ea48b989f6a79f16542cc825703a2320c1c48c8903762e2465782eb15324f3c1ab8ba8a79f16542cc825703a2320c1c48c890b2606ec5cd960725e9320e31486a919060cb498893cf037616542c98b9b0d5218a41968b8906924cc454c89f728430bac0cb8c70a79f1aa4314832d066216542cc825703a22e242c98c8505d60d441a49331137a2a6454a8a9d03f2199412d95650f85320e641859503762e243148c9505d64cbc54c4c838b2a166412b81d119054bd657b81bb143d2e8ea108d0e97132e245d186a70b26165caaf958925ea0c1c37c84d2a5eb2e8c5c485930b2e4df41e44cfd99fa33d2649cc9318b92e2697a9605279e1a6c35486a10b2a1d7468794210a4a4bfc5c452f5a79e1d7468792f5284153262c98597299133f668185b7191d324e62785b718cd2e266878c9319fa16dc5c4567da82e0f22b3dc6a70a92134ab37c3f507f633b2b30cc772b5a322ab2bc1370df20c32b02c5950b325552a9ec343066e54f25d1c5990b2658140f581b122e64f3c5d1875d1a1d4a8e9518522974716642c9960503d606c48b991d1059616548c8869b0d4e1aa4350875d09aa04dc18695ab25fe2e3c2ca8ba319b2324c67e83370b6e580457b4ba38b2616545d15605acae5812b2ec1ef2cb5595e3ae855f28cd58e637c8306ac0b4f3c2c98d0f19e232042ce8b80a86f50dc63347d1973a1f4454d56018c521aa419653cf8b2a4f3aaffc12f2bee4cdaa10c5930b2a5082ae8c5610899573663d8bb9084e31daab2c76925b1550e1998b08aa830d0419b8a60aa7b1aa45309331137954c635384d4a5434a845ca4f7f880a3dfa659cc850b6e32caa7fc52507c5533621c83c8a8cf1a9c26b545f8b2a165c27d83e298db31b42ce8c8aa86f55946264ba3acc22e8a9e3c5930b2a4f1a950d2a116e54f1e54a85d71531443e887859ea76f035c03c472f8c2e05040a1872ea707164c2ca945e974f0bfcbbc941a974316545d085e30bae2e9a5d0c5930b2a59745d05365ab463142988c5930b3208dc0f481b08fa3065c4fc42bd85421ae40fe819725de1f4415e52c18b2616540f385f6a3835c6c8e052bb8c8a572a932c36f214549860648098a49f149437e51e3866e1c7a8e3ce2108be44a28c2d137225e116471351438db212fc53845a588261692246c673081212326e1c6d9096e29c235fc6bf23092e4e33686d72d792e46a4196de97171914bc24b4b807a57fa513c02d07bd09760fc825c93bf1b241b592ba92ab255451389de94e301340288514944f2e3c2bb91691679277e4aa8b8f0aea2d52300c29f0c01255e34f965692ab2be43968b8b0ac6255436c971f0c4e25d44bc92111105)) (q (ReplayFast.packedGroup 6 0xfc35386a90096022444d933324062fec5ff80f9008e0754093945f180e0facb4c49af81c206f45e28291007e187c31386a70d5226bc0258089240603e4098945f0182120c4dbc4f7022526be07085990b2650640de8bc50522003401f89b724f226bc4ed8157182e16642c99419037a0a44070803f24f230dc5e28c430d520b4430f86270b2a04c4a2f8079090e07c40f18c331882311c22c958293b70034090829117c22f5c5f48bdb17aa076ca2f8be700920fac3cf49af801a04144d749b7801a01344db89af935e287a4dbc00d17aa055c60b495387d6491a484c3ef248d21d665a8397199521be2c985992aea506463f40b181621dc2411d60508811e7e07887768e5f07cca1845db883a52da24ec0d117751106024804719190f56358931c84b30354ace4199806a00dc5fc413b8e4a1d82006c3d5027606f45ec849d04b2319c62f83f917ee06645db80d318a20034091812518a64ccc630400d801a313444d8c4f008e319c0ee80370ee21e3ca2b8c2e83332fdc0cc8123024a314c630933318a1066602585970b3200fc044803101da2fdc633800d189a07743538c511136313c0c1959504ae11042ed80ff0f1a1e4c3bd87ab297a066462e821728be54e444b45db97ee313415d8de110ba315a220c6a70d5203e2006c5db18ce1cbc62f85930b32165c0f591d103620ac41658bf70f3e31840928823001a11041e4400d806a085c1fc86290c2e2edc12880d3001a1e9c4378c4e9047189c9b791b88f3f012c01f86270b26185c2cb84cf026e0f249db844a8e5f012c01f86a7299203742ed81eb00f204dc26945db9742314224eca0b18a10f560de829129be1272148c1bd0d4e164c2cb967c827706f409d8291037a0f5435385930b2e59f424ec5930b2e133c1e486270c2e112c24dc0df2c1d0f56073879e8523165422891cf18ba116462f8259978a53240a5413b837a1a9c2c985950b2e04ec12c8c5d239e0f24148846d18ca05d460c945f282d0a462c98597079216548ca91cf015e187c31386a70912555c2828c192a7210745db88110f0258b45fb4259837a164c2cb8259178a0f2420e8291178e039c1ea85e918510f5640887810f2203dc6034291978a5324057803f00a21a6c35386a90d42134ca2f92fa84b302bc0de861f0c4e1a9c2c985950b2e0f2412c91cf0522122212cc1bd04b202bc313861f090e164c2cb83c90c521aa42cc8c0526de208c6038df702821cbc63c9197198e0cb44db425984b202bc30f86270d4e18a435485930b2a0f542438cfb180e21d40a191b9083a02ac0a0872f0a8a3104663832d093a126c5a48af7067a277224ecb4513b60cf4571449b806a0fe406780430bae176c24e8119024a30a467b8171093633e243ac5930b2e29621eac61f0c4e1a9c2c985950b2e473c24483c90523555ca0b4259815e187c31386a70b2616542cb8cf5239e465424483c92aae141420e8c2b181254e407b8bc90f261e0c408413b837a04ec1ea82911212189c1e5861f015e121c314859510ea338465089bd19fa323c1458259144921d660486270c3e02bc24386a90b2a1664650887d19fa21d465a8ba118f60b4415c8a6e90eb16544a9803f10e9242635394c901ce2eca34bc1190d2d0a461e5829101962422148c5930b2e0f2420e83cb05221e04408890992122f145058bba976705fc09a84d29213164c2cb83c9015e2422148c3cb015e0a4403e808518162f145da4291815e0f2c14885930b2e0f2420e80b70f121dfc04c8c0b178a1e442c985950bee4cd40f68bbd177251845d94c0b8b26165c1e489098c3e189c2438bc90882189c31486a90b2616649b7872f028237dc19682d3199630244db8c7a8523164c2cb83c904ae242465081f1180a189c30b844b01be4dbc1484a0b8b261654945490981ce24240bf43d58b2616542cb8c5f178a0f245db841d006601f406580990f020f549458c5087ab1e443fe804318ce0fbc5fb80f718320f54629812303be1dd21ead60518ce0fbc1e58c9307aa136ca96413b941606f409d8c63180b164c2cb855d0791282e09d81bd0c4e0f2c30f80af091e121c2c98597141629661e4855d1045282e31386290d52164c2cc81430e5e05041968ccf181646e49b794390b2616640da89b718f904ee31383cb0c3e02bc2478487037a18a435485930b32152409d8c2f10461cbc0a0832d18762fd48dc936f287206d461889b785762964539833d136d208e31385930c2e165c22583c88fff1d1c2c3449b89ee160a09dc5930b2e04ec20e83c882770f2c1f580cf093605c441187ff104a1e44313861f015e123c243967b0a92189c2c986170b2e0f24225854d027604f46128141141631945fb84f701fa54b46024c258c521aa41968ae0980b048c6294be58c7a1ad490f4bc58b26165ca664b158d6a18f48874adf962a04f456f41bd837a30125d1c1c30b261654ab5489b83c621be135886e837b32740de8c5b187e03c444d8cb102462e8c07f87930f562e8463b8c25178a2f92612c5950b320e5466e887d04de0a4c645821728352f160de8c5b02ae30fa0dec89b196232740de89bd19152e8e44d8cb1057231dc5d08c9c91372e8c44d8c3f01e21e3c0804ba3993a2e8c62d82b102664caa5d1cc3f11361e3caef4b9b8286135a56cc0f11735294e3138617047a051c22288969137) (q (ReplayFast.packedGroup 6 0xd44476452d8806152c9a1406f977224ec0378963178a070c521894f177a00545cd897f0d7a5ce4358803f116622c442787690dc24dfc28b854909b101be5e281c3002a14b45e4851700de15ac3e4897480df01bc5e281c3179214ac28b86b1002a1af42cd80710bb21b84446914b17a625bc2fe93e897a700542b7925e8bb317542ec93e912dd2f2600a803f09b2152420186bd09aa12ac25b89590ace14c43b588b7178f1cdc1b58914978b070c5e2801512d22cb44bf8bb512ea1abc2a4865b24012f1601e803f178717542d88968977b178c4ba4bb98aba2ed6037803f29d12e6e25c803f1735290e2aa806f007e13648b5852a8ab701b401d803f0ab6193c2238a430899005600a89869767162c9484bb18aaa13625cdc55309ad2776319863d0c6e5b744c647218c6e1c7a00bc15902ae382a00aca59002e27742a48015038624a44bf872112292d260b881691db92d166e5816d1b312b8e213881094b3157c4ee472185460da419b86af0e424aa43eb87f52f19287e7d782bb1fc127de01f979513db1aac26b49dda5a65b3a474c03f00371a7426b401580de00fc00a93d90d3a1b6429584d4802b0e1401f93ef25721a7c90c8385041a19d4037801500e214ac2bf84f32cb2454cb718761165a17f200bc03f2b561b4400b921927b223a425c84d50dea006a474c06f00da05fc01d814b002e5ae447486d127b2158c90c87550aba258c4bf88f713da24ea474c03f2b56256200bc929002e1d54037806d02fe00fcad5853512c624544ac897f054615a4b678549231114d601f92b28a673d546e38ed0803719d403680150032006c0388747143e15f41ef85cd039a4ca44ee9658802f00fc36886750e224c8c3a6835d2566258c494803f2b56160c2b18533002e04f42b1806f00da05fc4628a590a6a211c934940325920d4c19893ad11d1005e09e806f00da05fc00b803f2b5604444fb93db118927de01d803d001a27dc5fa8c47182e30bc6188bb512bf077449cc3f5295114ce09e806f00da05fc01f95ab271e1fb43b5893925d62b8cbc18533095a257a571c06f00da05fc52cc03b259d24e601f95ab00764b3c29ac5330a6a12b4201893894a7194c1274a438812129a49ac34b25a124864978b2d1269246e48d8b2d1241287e03680150afa0302505c58b108a1edc977456b92c615ac4a749dd84060a6a2dcc5b9114d276e1ac82030ca256424dec04f009618bc311828a929b15bc2bb894c9317079c2e385f692e300cc021956e92d75034a2882289013033c25243938c8a5c72126c2b91d2d03fe02e800d07661a9c12680ff1736306207fc24d00ba016400683b30b2616641c98bf701de3144a0c8a0b137a3134a1b8c4f037a051c62b82bb01fe5144ad643938d4e093400683b3173509361268258833304d40cc424d849a034c1c9805d18be04d49368ca0872703241c947d1801a0ecc2ce8c6d12e20b6c60d4393801a0ecc3138617256212a21bcc473094d096600683b32a61093602e8bb7049a00341d986a7026a1352126c05d176e0666064817e80bb034402e8bb500ba03440cc80cd176255fc126815917850936137930f02b62f2a02ec19901aa032400683b300ba0964529808919960a441c98ce080bb06644de80cd049a1f441bc8be7001a06645058bef0b32164ca0c8bdb0b3a017402d8bdd0b6e20244b585ed10ce1ea4b2e821728d525ae2cc859328321aa436e885d2b0920265f58bef0d36164c2ca870317c21b7c5cb47d1819a09341bc8be7001a06645058bef0b32164ca0c8bdb0b3a00ec06485950fa22f544de8bdd0b6e262c93c8be105b62b523e8c00d019a09341bc8be7074606645058bef0b32164ca0c8bdb0b3a00ec02e80c9009a04c493c807917c2078c5ee85b7093a20241dd449d8306017402d87b30f5a200c0e095ad05da17b21bcc0cd049a0de4236949d001a0ecc353849d28be134224ecbed02c22f5218ec6c905460c72126c0890332093492e43798b2a165c1f0424d811206645058473049a0de40ad8c4686f316640cc859328320224228847308e20934064815b1136003434d861f0c521aa42ca8c3318623104ae48183052216dc40a875323da30f457b87b30fa20de4a5e429184de02fa126c199019231140ac80bf04de338a0ccc0d50d4e1aa4521849d1942012c044803b2406066408280f8837b00341d99466833300341d986a7183e135c025803b0c52185c21d8897028e568c126812f03d649ea006c00d13ba06f41488bc5033246e420e896b136e30d24b5c19917750a460cc8ae319460a440cc89db12d6077c64a49db87f229624b5c96b13ba287c006812103322d12148cb4913b60fac0248291026e185c0cc8ae3143e06f426791b90c4e112c00689dd024200fc05491a710de2d163cf8c3493b72d145718ba30522003467d955728be276a5a4cb4515c62e8c6814b4585221be40cc8ca695c70a442c985950bea1bd4aac4a598332328250fc199001a035465049dd97fa06660de8291001a133c0cc817d0295276e6858161185926de06895df135f5014b114199837a2f1414884cf23721074006803f0d4e1aa40cc80d504b233fc6048c4300960224aef92030f2e03e43f881310a9a14bc4db8d00833300344d78bf50332055c5e941998b32164ca0c81bd052226bc5fc8bc5181206648dc841d001a) (ReplayFast.packedGroup 6 0xfe488c48d38daa493a465c1fd066a5bba462c6530412029412748bf802a1a7c3558a712eaa00c245dc12f26d122b69b4941e8bb300dca0445cd841e02f4049456b89222b82211c5d50bae1bf43698af686ab0d2c8ba4071841a0a0a036c83d22fa461a01fc01500f249e40f886fe807b005407493eb24f21bfa01dc3df254a0f8c2df8488803300e421383f12681005646585cd002a00f401f801911aa234c03688dd0b624e6401d88bb11ca238c95e85ef0fd6237c42b8659127d01b646580150032235446985d90b9a01b403886b505320e9446c88ba807717642b588cb002a006446a83370b9a00f401f85b3273218cc1aa88ef2b95006600c83610bb20cdc10085cd13ba23bc38f871b0a921a24985917d0fe60e6417489f68033005403680710532006446585cd11b222fa00cc8cb00320d841b3890e8033108c00a85d90076232c00c8071115a24bc35a81c91266197c8ff85d52d3e2312477c5cd113e22ac8be87fb062a0e6414e82e92f2922b60fc85d9068619142e688ad2d661c6c174889f2f2a45f414e8314915b17641a186450b9a1a2498596a124d20ba445589f70a921c7a211c42306c222b2211c03d007e16c42ea895d03f217641a1864511961c1c49989250cbe24fc8ff88790d0a1da43dc8b8b08461c7a456c5d9068623bc45683a5123922b601e803f0b6217542ec86890d5e4c2c0e187eb0bde218448e88ad132d23be01e803f0b6217542ec83430cbe24fc8ff88790d124d4246cc3532d25232e95f85cc919318543a648c59262175c49745cd8b9a176652c897e8b9b23dc1a08975290a22ac3fd856b07320bac48a456b802a0db446c4535a9f2065c8be9180884342646b2821b206d0d5600a820103fa22ea126c24d21a20aec747403b8076261a037c59d204d00ee00a806d00e20a6403785d900760c444ed88cb06de00540368071053201bc59686690a6a1cc401e803f071240ac84d835510ee1084464890b1235108631a859d2cd10d5601d89db0cd2452cae385cc8077276c465836f002a01b4038829900de19a429a8731007a00fc01d893506aa248445f8389121e40ac84d837f0b3a482201dc01500da01c414c806f0bb2231401d833f11ed00ee465863b13b607e400a806d00e20a6403786690e1200ec01e803f0ad640a46aa908b192e23f40cb859d2c8a0ff421088ef0c9e574247ec06f11962cb429a88fd2c22246a2b5c06f0a6a15ac4828351124115ae2b5806e920b232c31d89db03f200540368071053201bc3348709007600f401f87bb032e282cba38d4b205a0ff439287230842113449d48cb802a01b4038829900de2cb44ed86690e1200ec01e803f131a25144998935241a2414465833f03f219043dd81972e8e352c816902914161c94391842107fa11344a1494580de2cb44c6801500da01c414c89db128a241459f85d91195251603789db0cd20d54465891d12170cd4ba948cf8c6a0dbc334925523fa487214ac2b71ccd01be037801500da00f4038829911d240da037c8e90a6a26744ed801500da00f401f807105320dbc743894512160a5415d82b9119e0e6403787f91326215c31a97471251251600a806d00e20a644ed92650e624afc1c4429591d214d44ce89db0cd21c2400a806d007600fc038821703f218ec0cb8295132642b46b28ca5127e257443c894708420c2249fc03d007e5b742d8863329ed244e21490a491d31cc43ae48d78542510245ed5f90f010d5600a806d00e20d5414c96928bb30d64b49424d856a09322e6c015117a22ea29ac0150a6a176444f914b0b9a235c1bf89128b9b15742e645d98a6a17342a489750c6e196c9bf85d9116a215c2ae803d007e24fca7b85b08bb300fc29a89750b9a15249bf97570d5e1764ad588e88bb300f44a29167132114d64ba865b0e6200fc2ec940b2b562564296853512c523a64ac86c712ea15d443945d9802a23642e6854912ea1af435794ef2ead17365da85cd007e25d4ad584d70972176447491f512c5173649d803f0b9a158c98d85d92b562ed22e6c03f0076111c24789750c6e2ed4ad589692efa17542e6496992ea21dc8a588e9aa1625622e6c03f00da25d400a80710076111c2538409089a194c14a8615007a459c4748a4312d2175c4b785cd234640ca521c9750e2e1cc403689690bae16744b785cd234600fc3ae9122917b0dfc45e49db802a23624b3c36b229a59224aec03d007e192c2d9494f891e5df2494c65b0cf523b6392875c8ab7196ca87406f807a00fc9cb40158ab6245400a8b2d12d100562ad892911da26744b480150d9201bc01f95ab007a164c2d891670b6617bc4ae89430c32265c1b583430cc25becba9852d0d6e24cc4b38905054a12e4a6584d49253253c4948968929f005401e803f17861cca494c03f007a16cc32688c491db00f401f898d0b6619344654697808a1a5a399c65b2a1e47f4b24455b8e66245401f806f2b5600544ac88ed0a924dfc4bf855b173624ec2ec8963080612b4298876b116e4f92476c03f00de56ac00a86c909ae12e42ec88ed11622f1a476c03f09ae1aac25580150d92162c38488ed12fe1ad496c888506620a7cb8d88f691db1f9c00a803b02a2276c198835111da2312399c015122a1b24037803f2b56227c8a589750cb61ccc95985d98bb22562476d569125117662b389628ad7)))) (q (q (ReplayFast.packedGroup 6 0x2dc458f86c71836100c60b876b116e4d0c39b866906ba28ec9f7928e969f15542af8b4f0aba12ac35584b716b2306c2a48c0b1162485460b4c1b8ace2dc260bcb7125b62c7a605c6bd16e2159c96587370cd20d7451d93ef15fa066c5684b4f8aaa12dc6058b4f0d7a1aac2ae85550a92306cb888a33182e4fbc1ae85750e6d306e35788b10ed24c545874c178aaa2bbc0cd8ac4981712ac2a4856f2701302629281c2980f03bc95b4bff819656325fdc11f07da590a3cec63910ae107c30941a581a6588a008c33b0349002600480110f392fe62c986ac97df1b2436a852525d212dc46982e90baa0b84082916e97db1b4c2f786fe862f1a5418b4beb83fa196cb92965297d30234056487f873a4ad443f4347868e0a949eb4be18ac202a4a5342e38e160b8a5eec0ab2d2e4dba205c40b07612f6e368870097b300cc01b821e97af07ac1824bd5866e0d948f888b10fce1da438e868922b52d5e1b096a085874cc48d882ad13b9089e0fe82a1006600dc01a8b5706ca1fac3f487bd0f9e089c1618683295d2f4e01781872cee0f22456c1eb103b04bc4564513ab320aec3d587931139118636583cd0cc6159420284ad103a118200ac0150a252eae00a8baa96cf00545b341ad802a06b25e4c0152cfd2f1e00a96d487b700541ed44c7802a131a5e2c015211920ce00a88329787005494e4bbd802a49e2200c01508012ee600a9544976b00549f54b9b802a54d25c5c01526ed2cfe00a9210965b0054a1d4a71802a495a52cc01525f9290e00a92fa945700549464a0b802a451a4fbc01522d927d600a921293bb005491049db802a483a14bc015052d26f600a9202933b00548a24997802a469a4c9c015235d264600a919e806300540184079802a01e2489c991122642d421390a6922710ac48949919abe356c2128d56931b1c44b934987802a4dd24bfc7471e2925f6353869d0d465d3239cc73924fd25d633a866d039525be00a926a92d74a9c0b981631dc10e4e0248392923b04cc48e4969854a47024abc6ab12ad258e01b979092bb1ac4a8c49598d865dc23bcc6b50ef1254e38a89f49013010c404493f8c7a4f2215ec339057923663118f1291af15a49d7489d8232530a2e6c0f1256d105620a85cc89670d0c95d429181b60a42203c4b3080d16962be85a49127196c515488b8af6450a111c61104451de638387788f8b1b1c9aa454f8542153a39dc6b12a351a3e359868e8c0f18ec110450d86ce1f12222c6b12c650ed61b596348513013cacf40198c720a22007c01503e24a32002c42700161e0404c8005001e00621c9c0d512a505de21388d882cf059c7fe902102ee373a0b3c1672226058c713416782ce059470643839fea0e5486941a58ed21f9c15094d30c0e0c52052c64d078e459c0d284d7002a0f1c25e8297241e0294226434f92f214344c4834f00a2012c24285850826121c33786570c4a2014034806700d60e0c4ad88db12e61b1c44588b51162215c3b483b5130618dc38d833107264a142eb8928872718dc449892d07264f7c463977b11f50ed64ad888b116a4ab436383b512da250c2e288fb0662235c22243b592fa0ed21c1c50d069e014402584850b0a104c243866f12e61a242868989069e014402584850b0a104c402895b11b6222c1c188b30fb24f3448c4445aeb624b21a7c4450a1a262449e897922d625940258051126612142b1865b069e19dc40289bd06ba22244b986c50e76227425b8983127e25363af872691131b6cb5e434f802a45ac4b2801f003a008446d834f12e619bc9a3434f870618e432d84030e12163444488b5113a5dcc3098983125a07e41a788c6928f0d442e244458a1a01440258409090e19bc4998445076620144c484850ac625e446d89730706222445a92ad00d2019c03584b7246a24fc94294e3038525163af8935896e149426949338c2a186c243450d8a1a2622498c16302e63b5a3e4c0ef023252fa286c50d12a224c42c484bf126624f43e4896d127e070c35e97391166213ca6b8517126a260c4a1915111f5250e3249740926b145c35e97391166213c45a84bf0cce014402786af126a1b942ea947912e6163417d88fb283a4ef44968feb118d24fe028804d0a4a1b5428847c98aee008c2cd83c90f924d9a49ac6bd2a465ce2499c4bf12a201a40338051009a01ac2069235250a24cc28886d50db624640e189730d625602499c06900d6019c2069235250a15dc3e4c5170a4a070c3e48978926315dc49a8933126124d62bb804b009a24fc6d481551b6d14362c38989129a25944a88405126624c449a9227116622c442792150a1a24fe028804d02ba24ee79a84591e7514364b28051009e012c0268ddf1b52055429c86870d1a12b44ad850d25ce145c0e193b1123124d6025804d02c6057c6d4493380d2019c0bf493180a2012c8098dcb08b2402a497c18312d52496240847b0c6100ee00a805107be488401d492189ee4eaa48ed57302fd246e06c91928a0f04bc08781130a0e5312440c8811af60fb46bb488187d60fdc6bc48219042220248ac0dd094d243e00a960a816300cc058490b9ad2361c36f8d82920b18d431b8ad691fb0e8c1f483ba91ef00cc069877291df0fc401c80d5024e1dc2472c2fb0205238e06880d51afd237e25b86d5255d237603a85fa91b30344b1148d587e2) (ReplayFast.packedGroup 6 0x135a7d2cb491f493e5e37c87609c533d340ae8e289eb701f46784f4982ca05747a44d3380fa05940ae8d329db3049408c8ed89c6f05740b18e369eab38fc0ae8d948347068c05082969e73166430b86a928e20b42713c7111c4d242602489089e6b25b42eb89729e63134ca4887030d561d841ab82ce9e4b34a46a18f1387ea1a5a76ec0dd095138f607184a9094e496405186731abe061c14b806b03612fd63b0875d0da21c0c29485250e223b743a38bf51c4e38ac0ad8e3c97eb30340ad8bf49dbb044c76e4eef837a1d843ae86d10e0614a449a8711298d3b7671581591c6d36460af8d909da35364167869f1bbe3ade6ed814c9d2f51bc26b4e278916044270cc78f11dd382e79283971dbd38163559297022a043c26a8957273e473c41984889bbf1c0c29485250221376e2af87609b9704b4b094dc7821e044c9b482a9097a26343af4dbf9cb61a5c76f4c4f989e2a3a6dbc4fb1b6304c42954da3812600c26c3c7110e1e1d726c2c4252b810e9e1f883a681370fc41d1809a9aff185c31384489af7011c0218dbe9aef35dc82781d9210935de0eb81df20b135d60ec81df1f7d35867e381d71fd9357ea3f80ac9aab040c6a6d48d11f9205e021845907d6205a685c1df2d99340e15689568db71b6c28842f585ea0b8408f86e48fdf100c3f74cff9d6e3d540ae8db099f333e40b7815902d6366267cc53302ae05546d14b49968a2d240aa815b1b512d1667c8b49168933e66d68ead02ea3d6a67bd19302fe04d43804cf5ac2e5b12678d665012d33be7b9816f213933b6091877699d305a46f54ce59e663c6471d8f311a623aec79c812308565702671cdd50a263812670cf9702d2383a667cccf19c236142128d7499c3109c21491208e971d543a581330abe05fc29b8cdd80ea0c12667d11d1afe10ac89a4cc79bea11648594cc3a30a116c22b8e188e971d5436887011986133c3aa86d10e0204d4393933f0c2a186c32788390e96585c974817f0b06039c06c893299871d543688701026a49b40bf80e721761d542af933f0e4e19443688701026a05fc03a872b06ae06dc064814124da35943aa9087197e3a1c8568123196932fe0ed9036996b0fc40024cb38e1a080432f96412dbd1dbe0fe8335257a1dbc303484584022112487c3c1006109860dd8573079a0982428c5f5239e21423edc3c50b6114fe34f86ff0be601e219ec33d03fa191429f83148cd704f441e917d274e453a18ec13d0639184609980e7121d098605a866b24b609843ed8611271532c61198caf830e06ba268c6ab09a13296313861f090d32762d592892bb909b606c95af08fa5952115c18504da013c2d591bd0456276caf54c9387be4d6425d84d4991f5314a9b487f89c203bcae9436186c20ccc43f4b4982ae2d22646cdaf1e9e05747584c8b8cee525a631c02718c532260c681cc96772cec2b68b6a957f154c937861b2c2d1b1636486c50d8e2afa641c3f70a4531f606d807898f739f40698d1e98f33bbc6ed815d1f7530fe61f8b5b0ad22dca63bcc771a46035468d4c7781a6034472c4c71809249f2636c18f042a318e01282ae98c3013c0f3807898bb06240da453585420ce429a4a258cbe197432c8a2498b756ac41c88de989f2a042b38a74987f15bcb844c3da12a40cc10d8d60946f28dc2488a22984f2da46138af4985b12444ec437b86f630b261bc21b0b3a279a61ac6d529c130c657c8c2f8ad62b72616cad306e62bfa615c039006e00cc6a64c298c824c9a2b8d2990ae1309e09e8f5b184b3b040ae8db68a4309e497b863086970a941a58520983f1adc19d97049837105c20c8030982f0a9c0d84c0b85420ccc18a4b4f882e00524e2c3b3001913062609224927f01cc182488586d20a7c38584ad021622143eb93f2916f1ac4426884f0b421b8c0c982e905990bb617686c30dc9218e43181c8908b197c422486383ca079c37f441f8cb607f41b283352b8e2faca228877083d1de644f91e28c0b051c0a28d49200a109c80b460183da07cc168452d8abe14b45ca85490abe157425584cd0aaa4bb429686010c0a218c5908aff1702190c19b858b0d6a1de4452888705462b4a431cb2115fe190c19b8779113e45f44318a8f273227c495e8ad290c70cdc35b82a12e2e458a302c52d0aaa2dcc2ae8b210abe2e5432186050a92218c3bc889f107a4b72431c34106862a3cab389f08ef31c7c5ca46058a5a181238ec3f30775181625b8b5a8c0314b425b8b5b0d9e2b4c296c93f116e2d3c2aa855f099212dc34e84ab0aba070c2a4852d14ea2af435b86c906d61802296d2ed0d8e14b438e8c170d6a1de4302942b15891c762f78c0a8a5b14b435b83410e3a18144528ac510c62daa296ca81150e14b4532493f927e157c25b84c9169e070c60d88b7099a15742aa8549138a305c9bf889f229648f260bcb69162e2b24a1691f52a49271625b8c1b0d3a4e643ae86fd0baa17bc4e28acb158a2ac4296c6610a5927161b589c516da1ccc4f249c58ace1cdc8fa89c5163524fe5a781c3116e132426684b70d3a157c55e893f16a64e644f0875d16aa4d74399493f896e256c49f8c1715cd306e3648bd58d8e2af24e2c63709564dac44f871f066221dc32d8bd50ab627144608986916f157c2ae8555096e12ac35588b6982f0d244c34c0b8eba1bf245bc54916b2)) (q (ReplayFast.packedGroup 6 0x32fc01a812328c21e543f182ff05b20b6c851839d20b61fe464491bf04f6318442b85b5216637d406488170cfd061e1d5809f028209fc11086ef0a521bd40de82b10c025abc65490871d0e43146b28f7d28e6048c03f90ad020610acae0879321661e0c9308990813f09fc11085290dea24d436e82b1013e074c0f3860103e20aa48438fdf1d0e416c088812702063c440c0c79505b65dfa04fc09f04fe088429486f5126a0ac42fb85b509fe135c35584bd05a237dc8de8181030e0a4c8438fdf1d0e416c093810303ae1e343bd81c105b60444788418784fe0884294809f09fe135c35582d11bee008403c8187237a17dc37789350ce2174c1d780bb050a147c0a544ff8442027c2fb85b504fe14a437a83ab126a06f415884cb0b520aa415382c9022213fc0e4829320b6421c7ef8e87206e3c440eb944f024e040c3c787b089ff09fc49a81bd044214a426585a907561a9404f85f70dde1bd41ab89fb0ce2451403c85f324e2448432a95eb107213fa2f9c38b230216fe070814a8b531bd4a6582d11952147cb2d916e813f09fc11086ef0dea24d42f785f3013e0a4c2cd81bd056232a48438e870246040c3c987ab100e16a426b90ad0d5623f497f90b28b5332a42cd82b10b5651cc81b8c89062b56b482d409f84fe17bc2cd82210dde1bd449a81bd0562027c26b86a30d5612e497f82d1062a4c8caf6814b0a3e14fe7be833d9fbe05547884315987e16148768ea9225e448c0918d54813f09fc11085290dea24d41e285ab05a20aa408885f3013e012c033829b079d027e5e1853f013e052a110c3ab06ae0cc44fd827f126a17540de82b109a61364a4887010d461aac25d83b30c020b440c985ab2bba37dc8de85f7030e16a40be875d0cda174c8dd8633062a0cf457e85bf0b46216c42687bf10f619ec306865f044226b219ed19713ce2bd40fe82210f6e1ef48be88a724fe1a2446543158326598c1ae833d15fa520c33d860d0b7e168c429885b22fa1efc18a82210546270a2dfc9f30ede2b5a19ed19713ce2bd40fe82210f6e1ef48be88a7067916a626986ab05a213642d58df7030e18042fb84bb2bba1a8ca48827f0e020eac1ab81bd0eba19b4b3b814a87733f3c0ab8de687570b5416786ab054e135c2d58df684ff09fc1a990a7234e450a13fc3ab03e64e8c2d484b7097a09fc14983ab056216fc16587592c7a1a040f983b91fbe3a1c81b90bf0242040c3c987970f5620ecad6905b0b8e5d2c8598bfb1e211d6684685be8d0307cc2fd467f8d0217fc33f45bf8b5212dc1d5963d214d16a61d581f32f2d0eae13f81bd0562450c1ab829323461a8c35584bb097a12dc30082d128c613642fe85fb0b3616a40d39389235e1d648438e87215a048c0818793100e23f485980510b7e0eaa8d7cb930cda0eae1d58030a34709fc14991af00ea01dc0bf807709a614ac8a183570ec201d426b946305a20aa44fd91a326124a5c06283cea3471d848d151af84fe450c149835713f617ec3b091af070e49c28d7c761071228f485151a3871246068438fdf072a428a1e7cdf51fbe0574788427fa35e09fc35586010bfa17ec1e7963f05a10f3e25b85a9034e4e248d1427fa35e469c26b9463235e06f416a916d05a20d5c352827f026a1d840a08819079d458e7be8f1102da431a1e7c01d001e04d401382570bfa17eca2995f30b4e19c406c90d1227e56cc26d8df52166431485d8d65079e4a7a13fc4d728c60b4416a835722da458c0f381f12302470433a827f0eb247466fa8fdf02ae3df28e0c69f0d4a0d5c26b81bd21a244848895163a8c60b440de85fd0b4e458c0a55143859e0b543559142a35f134c26c86ab28c618042fe85fb05a2169c9d191aea373352472e8cf11dc144f62c0857122792f4e0a982d30b564cd4a1c867117a546c61d488390bde0f8289ed12f1d523d2c89e913707d621fa8d7c6ab2d2a468a8d3c13729e5468e353869d0d4619c48a28297075702340a5401599ea160c1d58014a2df0b448b78c9d233f1864315844aa32f4b6435a9428a24344840a55187817603aa8c0c4d70d520d4c8c091130296458c044974ea303028c0a5516f8dde1804a3a8bf90bed45b6a31911905a113fe27f844ea2434d5c538806b228a17da88cd1210ce244628b1c69f0d4a17f42fd83c50ce245140468bc2a2b729c444b514f870e1d34b9d874ea29b3a346b38dfd1eb63c628a3ce911e3e35a47ad8e02a28b19c4b5e5143a8c6135a890c5fb0bea01ac1e28bc2a2331a7cb5e8bc307520f149a685d2a227169c32a510f8096023c0c382969c57048476c4d8b9b1639040ae8e2aa1a3083c9818284946f28dc51050a789a61364355946305a529c615486ab014629c27f5c5fb172601e2119c2cf05aa1aac7f5855f0466091e37a876084670b5416786ab1fd615742af86a503da1aa426a85ab193a57ac2fb8233048e18c4336875c9fd7134c26b86f528c5271626a89c50d5904ce2af875d0e221d843688f9702663fac087509b896e0442846c3570ec1413e67c8db39b66057475d502d99124644169502b83d60b4a805c12f0eba1c440a482c50ec21b447f5811126922714ad54feb90022714a624f438e8e0e2a44ec103113a04947a147ef895a1fba7d2cfa5169205847614fe18aba052a7dfc14728de1362086c0ef02190ebe9ac83df075e) (q (ReplayFast.packedGroup 6 0xa4c3ae86752d3e195404f92a5075a18c413289c399f233fc1b183691549027e149809f0b062774402409f834212144d68b49168a270c7d285e50bae1a5c59d8ec0802b027c00a93bd17f635141a9815097f700541a9815109362fea40cc1351031351605589499292134a5fdc01506a6053256ccfdf007742641cb9086802b00ec00a809f17f63514a488ad90dfa03640e191932601356668f8d5d1a5a21fc6ac4dd19ebe3dec75895bb1ee92b666a2803b002a036404f8ad886030c0403c4d91a34a516c1c34d5585b60bfa6a2c03b026a584c00a4bfb807645049364bd397a644e41f7912897a70fe41f591308ff337ac6f988531b3900563fc803b17a65abc00a8bc529be2fec073809f056212a420e8ad91bea3a1c40894051a952fee073809f1aca2b668c98f30802b1fe400a8150823f032c0698dea802b00ec3fc8bd32d5e005426984b70d46524404f81bd0562323c56c803317f6423479886dd0596464c0648d451cfe38c473e8e851cbe0fdc08f4d459a961e4c6a287831b5e37acb128dee9a9703dc08181251e1135166a28ce99ee633a47834d458f261e0c94f8f0b02d23dda56cc09f1ac6359461f8f3103ba0b2c6a54015826a0d5c04f82b102fe019c0648d33002a2fec7cb8eee802b0d5c04f82b117f642341588f970eba361c00a84cb122607346f58d8f1be636746f18de907f20464397c1df00090736019804310221e043c88d111c6239f47428e73023a342a00ac6eb037a0ac45219723002a37ac6c78df31b3a378c6e88d1107f251f43c94015802a390c0b48e30802b0a9c26b86eb126a0ac4688878d0f0e07346bb95e315b21d0c00a8833090d07360e481cd04ae5b8c397944a95b32b640b881691e1934ce09a817f1ac635947cb8eef231a077c61f4d1583d207bc16a4d1181ee040c0918efc997f12444084bfb9efa3a1c07881010f261e0c5fd4c3f96f2347a5fdcdf521764a7c8624bd380ee01d40bf803a96f3344c6b18d5b1a5a033c4294ad99b5e3dec7588f731a72032c42948178b6e205a3fcc03b01be0504b0784d30d56464c167403b8076052a19ec471075d09fe13f80d101aa356a13fcd3f01a63f5212ac9dd22fd06860d0827f04a90c563fc8dc884ff034c0678d1084ab35140658dc88343034406a80cd1a2900ee19e8077007602240d0827f04aa557426b427f83420cf401d831509fe225c20e827f013e0ac456c8f7d1d0e03c408087911fbe432485d83f9296d2b665bc814c921f41f42a6c395213907967ec8f4f1fb614bc2a641a1867a00ec18a8897011201d403581bd121e068416881e503221874316862504164522487c29709ae03e4487403b84fe0cf40a6803b15b247445bcc35700ee06f4846875d126a389a56cc03b079e00ec0a683570d021d7256bce431c9e055471846818d0217ca01dc33d04fe13fc1549297007627ce4f98a7102ba05546dd4a719d8a055c6d549f39eba373c0b48ee080770cf40f1807500d613fc53880ad01160a4c04f81e90d56135ca5685af0c2a0a2c2cd8029054e0aa434f81ef029a0d5c0e982b11d2e24c4846875d126a1d1c01d89ad168a04840818795138603540668ddd1c3e37546fe8da705b651da4e1c12102061e4c3d580351f4a24245a48f612b5a3d9a4d6cb491b1524c66ef908c867b0cf40a5485d9faa216e7ee8ecb10a70fe434b47f992623fda3dbd085072a42823accefd072a3c02397c451075d125600384951dc2408c80b8fef023203bc0ef83f90eed125600380350242040cbc98e290f26077c92383f91c42057479f40b780863d24699816502ba077c05b8f3b092a491a300c127023638ca19ec72f04fe18049178f7d0b5204c419e472f84fe180491791d08c0348bc0de814d06ae42343ae89350a5216a430085f30a5216a40de89350c021a063a381868c0314a471345f3969232322edce431b1e05c474145bfa84e50946f5442b8bba2de218ac04b22b509fe04f84d3292212f425b83150e061bf41808303022205341ab875d04fe052a08fc045023e10aa13fc2e910ba16a40c3874704fe3b2c7a7816d233516a602580d700f110ae0ee927c875738dc6c88d88862b134c355809f05620eac215835709fe1d847ef8e872192048408181c30f264c042f187ab0596079418a903689ff07a40f782d0885740ac16743ab813e0eac21584ff03860c3498044ff8b7e0a6a215c3ab0296027c158814d22823efc7be8fdf217e3a1c86490bb23a22b641fd88970f22176a1d5d08d029909feb449682830f33e4646409f84fe027c1a9818702a10b267438f111aca33c403e8df4830f0d4c05580a7030e1bec29493bf05aa0b3c0f686ab00f2516426b418789a6136435584bb2bba0b4a04fc27f013e1bdc0f983030df613640c394a52d5e24d426984bd022208866fa8f1102d23df20c3c27f126a027c18186fb09a612f408884d90dee1b741588221052609fc04f82b10dba1bdc18186fb09b224d426984bd0222061c110d0bf1fbe3a1c094889d079e1e5c025883b0e5e320c06e90ba830f09fc04f86fb09a61aac35184d9037a2f4c42e814a83030d94b8b409f84fe24d415883ab0662088437a85290dde027c0c382a9054e0b2408886dd09fe5abc21590871d0e40dc7888863197e048ca30818120b513fe03a8cf68857095c0be85d52d5e421c74390371e22) (ReplayFast.packedGroup 6 0x425c1c890a085ff358c0ef8b7883531d9401dc015099e157c158803b273206a47cb947b05fe1d6400a84cf00764e640d4947b0abe3e5c17f8e8705623f7c09081030f1e00d405385a91326432485d85df9262416a2d4cfdf01aa42ea189c5eb0bce17845cb42ff80760d4c0a4803b06a6345400a84cf273206a4a3d855f1f2e04dc10b82b1014e08e48f0899105a6398ca8b82570d3e4d8c1868c890a4a00fc088860500820bfc1898eab1d4a38fc7348e7101aa046c2ef431397a6048408187930f1e29c47d4831301aa0334671906e862717643d3902485ff39747dd8fc91fea144c77041a9802a133c01d939906a6085c2af82b113f60b3ca6c82d50d3e06a417f82470bee17f42929287022220241898e871a221e4c3c190bb1aca0274845973120f10c4e1238353014e16a46308079234224b45c995e121323df418990a29013085c11c860500be451c2528c7d1a36202479f8f5b1c4131f61cb8e989013049c08187930f06346c04e809700fa3842252cdcf1a9201f48dc42ff80760d4c63e8ad918fa00ec1a982d503520b3c34f94d9002a133c2af82b10ec21b742948ddf0292029c2d480790b7e2024020804f1aee129473e82ff20f912966bb84a51ce6327e1cb8e74894b344409082ff0f26129483c4c7d80760d4c16a823902912f7e09381030f261e0c5ef809700fa387c7078da703be24e25efcd7d1ae61cbc69848bd872e3a4a302c04b18f9017e06481a1009601e201dc03b026e017c0f986fb0619017e00a855f00763e5c02f84cf0aba0ac43028759a1763a1c7ef812102061e4c40387831aca000686490ad07f2109c00096208c0b225c8e8403b80be00542af803b048e3a1c02f8015099e00ec2af82470c0a0ac43ac812102061e4c3c188bc9713354c83c83f1084e0efa45ec24721763df46b2817721591d661238fde8c0b00540a38ad885ff048408187950fc60bfc1cb92f8817357cc056403b8076052400a84cf00be00ec13f81ab0b9227ec264855d0aaa157c05c45c99cfa3a1468f8e730c0a39e205cc1ab0562048408187930f0622f405c8d651efa01fc85d9621215902e602582b10356048408187950fc61e343bd827f0ec21d746c386dd0a4a1bac29485c91e7201e471397230d5a16c432a80b91aee1d6483e8f071aaa415205cc2a7191207249b183cb01711d6615382b10242040c3ca87e30f1a1dec3c78793006a09fc1c980b903920eb478790591aaa42121d6c03507f21a5c3d38ef08173012c12b91870cea02e45e185830ea6364413d83ad20a63c1483d8b89205d1726294852503a6172465090b9214a389c1fa86971e0d17260e980750a521bac29282b10242040c3c9803507262f7cb9186ad0eb207d42d882a70caa0744aad85c922912f7e2cb859507c6327a3acc1d30dd6389cb9181f504f61d6442987b6917b06ac13f80eb23a21d843ae85250a5222f40e98d7712e3013c03c48bd8562048408187930f061e3c45e88ef102225c424b90b907ea42924e1c26302ae3dca477cbdf1c4e1fe245ecd531ab6344c6ab804311dd06ae13f8fd51fa246cc7e58e4f238a22f469f403b80be0054267855d028e225c404803b002a133c02f81470aba225c16782a70d521a9416a89fb0abe1d843ae8ed10a5206ac03a94710c2a18744e18387030d270e14387470be506ae44b80ad2be606ac32a8be9234a270a404cfd51fa23f2c7278fcd238a3d3c6e081230b9a20243c9493187f21e9a02fc931245e017c0a44d1b9ada0e5c6b44d179fde352480b8dcf024632fe1318102917b048c002472f83be3c4a2d6d44b02ba059422885831e75098e3c687930f0e1e0c65f944a80bf24c4b27922f002a15742aa855f0692017c00a855f1f2e2fec00a855f1f2e133c15885ad01e204043c9878315c6098a2d6cf5d0e5e048445e405fac9e48bc267805f048e16b45fd4bf597ea055c0aa8d8897eb38b40b48d8c8b5b091c15885ad0242040c3c9878315c52e260c18b8895c71cbc0ab8e211c2205dc68b472f9f3e34ec6dd8ae31f3116b612382b11a923fbc80290171eba01fc09188bd2c41017e14d80c92c9e48bc8a084cf09923ce402f85ad1cba3a447558e9f1d4a349c302c12703be0fd400245ad899e1d843ae85251c4e12546c5815517e9125672c91b31ca238b468d8e5b1caa02de08e872e80bf3ce414d80c92c9e48bc14991410562017c05b82d1092a3da413491bd02ce16b430c972309da14ac3688584892b001c01a849502423ea408181d90f26491c1fc83f5223912568d98d491fde401480b812303ae0012131cd490c0a069480b40b781920ac415492970929017e79c829b0192019cb27922f22820a4c15887610eba149437587111c4e19d4356972305520a9c2d8865500be098c1348c890c621d4c04fd1b52dc5017e149875d0e221d84375803504ae027c02f8fab02061e343c98787016e1d1c59dccf919fe058c0af8d96816f017c5a48d9f016e077c6dc493185260054267855d0abe0ac4035807503e234540f781e909fe051c2d886a50d520aa432a89311676570c048883301812cee59d8bfb9cba36540ab8e4896774a5c0d08494926300542af855d099e07c40f485b10caa13fc15382a90d521a7c3528d15069201d40a381e303de074c03582930aaa0ac43b0875d1262149433a809f04de570cad8938c813f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c149819186a6052202bc3ab047604bc02b80b703de000400a85550562095c27f81ad09aa1a7425b852d24321d3cb9e858304d2099418982d303220d4c14d841500ce0a5a0d6c4cd180a1ab437881ac89ff31ac5e88c1502422fcc65f8d06875704bc05b83130476015c05b8001002a15742aa82d306a60eac26a869d0dfa59aa1d5d141075659ac469811287570a4cb3586dd11a61bf436886d3232a44f440289330b5e57aa11dc12f016e0b140a441ad83de59ac18685fd00d206b2097c057016e07bc00080150aba155415881470a3e038491791e111c6085c05086ab09aa527409791192bfe1b74181899118c208ec63c8f55113a1e4c3d5941b1ed108ee80790091dc2406c43f8e5c825f0ecc35586a90d3e1a940f7922f048208bc28f917523c21bf49de823b061a20e409785112bd618c440286570b0244f42b89671184d015e05b80151066238c02b83138596052202bc0151066238c2af875d0e2202dc3b086ed0002271425e8303096e044426684bb0dee1b740f7855d0aaa0ac41698e630b620d4c1a482930536593cb2d865504ae019c064872f00ae05de5fa8d8a80af0eac090810300ae05dc18981dd0bce3bac82590450a32411a189cf9d02ae387a0bbc79710761e4c3c18c831032077488f8fa102ee360202bc12102061e343c3879307260c4c27f91a900ae220440b95a70b5a33846d2472fa5fe4a9464981c7289a2cb21d5d1c31db2040c1d5872f0d2e0c540218d9891c7051c28f82d2906702dc00a855f0ec21bdc3ae81ef0002157435582c509aa08ec0a443138242040c3c68787006a0c4c1c984ff0bca22042d68e1e87271e5c41d879319060e4c70a82631af120666a882631bad205e88381631c351cbe39781dd1a8e098c6e6472f9a7a098c6de43138242040c3cb883b0f1a1e1c3c98035062613fc44085ad1c3e242470944ff8d2e0c540218da686271eac641839320d656b4824423b8d521c4491791e1277a08bc12086752bd618c205bc0b7002a15740a282cf0d564e1400084d50d521a7c35282d529b2345407281430aaa157c15896af05324efc11d8257107213fc380946326c62f4c816831308361cbc40c8d271d4e3a946ca8e911d423aac73880330256205a20dc6a90d4a012cae188330835206640c80070e5e0c5240cc123024a43a2397c72f1216070a397c0d30196388227fc7610eba1c0c33a822b089d0c5601a957c816f00542ae9263002a206405b8148862740b4189907303ae43ba05bc015000202dc40c89fb0aba155415883530526450418a964f2df209bc0e981f109fe0aa43978e5d1d220e5474d472f8e5e238c47790e7072a4432477c12102061e3c3c98035021e23bc1fb92470d2e011c77d48ef9e8224c4838472f806a405c80d8fc91eba470c397804701f50c5618a8f9f202e055c710431597f6001c0d0829304ae450415880351a2e048408187930f062b8c1d984cd001a0c5492381d311de26b41c581670b0e10548b68fa90bd6070a4d6c7010e0a1a7c64e82d091df0ac409081030f26001c01a92470f1e19d45ed88ef24e21d34905869f1f520b440ef87a72322417a477c26911de043c08982a9131923be7b481d72f250c561fb84971c4620446c140b7800200542ae855f0ec21d7438886d10e0602dc16794d905aa1aa435584d50b5608ac945883927a502de00080150abe1d843ae86d10e0602dc0f8835315324504b278993062a0eac3a38b491b650eae7ab8dc902d23b5a05bc001002a157c3b0875d0da21c0c0f8835315324504b2780b7132623bc1d58747135923be6c68e4102d238b205bc001002a157c3b0875d0da21c0c0f883530526095c54c91412c9e206447780b713271c446e340b78dba0ac42d481030f2e20ec05b8c8319f23af40af8f8e816f02dc1318d291a6e05ac6a048ef800200542af87610eba1b4438181f106a62a648a0964f0e221b7415887471b8e16a4081879710762d146418b491d7a05746da4819828e147c16a48099c9e3ef47ee81d910b91d6606a842b1fb91cbe06980d51a9110ae21581c2862b413c18a45a98246048408c8ecc83e735d46b040b799f236b2000c0150aba00049cf84a900ea02dc1868015016e00042ae9385293a1bcc0a480150abe02dc7cb80010aba498c26482c5195206a665386ac816f00542ae8001270a02dc25480dd24c6474205bc55d0952037403a9263270a4e7ca4e84cf0abe1d843ae82470a4a02dc0a44101a896095c1c340b786a63ce471386808077354c68f8d631aae1cbc6964001807602dc00081f30df64e8a000c1a9002a157c05b8f970076050c26782b11d0e35947be80f102021e4c3c18807000242ea05bc0150076050c0a284cf035202dc0cc42ff9c62390c0b48d8e83630fc41dd4199a13242ec84390ad1d0e35947be85cd01a6109c4d740b78352005401d8145059e0a9c34f94d913f6050c267855f05621d8412385251bbe20640cc85e10362085c05b809d8bc23444b0787930f060bfcac6809d1ee10bfe06c82ff231906c612381990bc20b540d894710b3616a22f0ce7d2172429483e872f1e0d16a612381990b5202de7428d1f1ce639e471883f9016d16a615882470ec206643ae82d5026a34443c988071712583c06c82ff0b52078412b826311de077c6f945a9824634443c7861d0c2a35dc14283ad070e) (ReplayFast.packedGroup 6 0x1f7a081c5a902050c0e3d6859d0605002e1f880d5084a002c1f88425296d13361fc839721e9106e03c86ad2d020abe01082ae87b70e5c81f43b9800a3b4a1d5cd3d1f66034c002439381a612646a38d430b3a2c5a189c49914c90c0ead6833f28d50c0618085d706822e1a180c34116fd0bfe0ed81df1f710bf6ac581e92e6658da135c04f03c601e208fc755002a047c0a682630295040e1358102858f123c8d983f907d6578c806426b943e0adc15c8fb0820700d4081878f04d61a5c6df87a71d9109ae00a8499150e299492c80ab150a5bf42eb8ff284c706f4388823d0526225c1ad867504ce59d4b3b89ec84670ad471a41f3a8fa1f846aa83971cd906460c88e2d1ca2396c7258e4d1af604741fc85d90fc235520c8c0cf01aa363208fc015023e052a099cf1d03ba3b92097c1db03be3bb40ae8dd8823f1d5402b814c81f70adc15c8ee6812f074c4b881f280af08f4149922f06b619d40f1820d070a0a2a00ac0150002015c08f809701f606446e582b1025e0ac436e90bf1d0e098c85d412fa17e3a1c85d8fdf07ee049406a810303861e5c41d851b09b604bca969086825f0bf41798917062903ee04b811f002a157c6e5875d002a157c3b0811f002a157476e86d1012e015c00080150aaa157c2a480fb1cfa3f54097900b1ab627ec38185d502923dcc33f8331136e21e443b86390ed21c7c5b8806d15f904be65086d1028e04bc181899281f71b7404b8057000200542af82b101f6402c0998e4f1c8605640ad8232826704cc131c3f7024a4a8c08141339fae3dd483f815b213e1d1c85e40fb823e012c06b813300021b4400a8147025d025e08f8057000200542ae80970322098c0a2814301f614b426a826b217e3a1c78890bb1aca3df41fb80d300fe1a5c67881d3042e0b1c210426b8dba42fc7438f1121760fdc077887f2ba642cc26d84df2b52431a07dc2b100ae000400a811f012e0644131855d028a050c13590bf1d0e3c4485d8d651efa0fdc01a8d4b008a034c03f80fb0f2633c40e98783042e1084b1090ad058f070c64e85eb219109ae06c86d119ed098e04b80570a7d025e00a811f04d6025c0c8c0dd027315742544097823e015c00080150aba157c3b086d104c605140a181391cfe39f468f8c7b1c860fdc03f891b01b2012c16782d50e061aac0f684d528623274aee85ab106e085c01483a1075216d404b80c11cf61e0422887fd07a104e600a855f0ec2098c08f80d9009604cc15880570002352c08f80d9002a050c0a286d10dba012c2ae82cf05aa1c0c35581ed09aa50c464e95dd0b56045c41b821700520ea405f866d0ba6064413d81391ee63c1c0b5909c82731e5c41d87930f06034cac6813884c700542af87610dba015c00082b105022b5c6a58797107638ac13142819faa3dcc0aa8f0684c704e46418fd702aa3c2209ccc831ee904ce1818300823f00542ae8139270a047c00a81390286015c00082b1026642fc85d8e871bea3df46b281250206098c0b78257260d04ce099811f002a04e40a1805700020ac438890bf21763a1c65380071bea3df46b283f7024a034c0818263062a095c0e9816f214620744fd8386847708ec7b781731d6104ce08f80570441047e00a8139028a09ac08f812d02665364087426b8abe1d7211dc16f02d23c0208fc015027215749c2805705fe015c00a8139028608ec2af87610aba00040a2811f0dee016c36e82b11a961e4c3cb8783107606b41358ded1bd60fdc092852284d71e0c2af87610da21c440a18145102209ac26682a902d205cc14087471edd0aa678184271e0d0a060ba81691ef109ae37b9415138a0b1c6e8816f02e205a47808f43187908ee6898d2d02d234e208fc6d10dba0ac438182cf05aa1aac15381ed09aa577464e85ab0752085c2fb955b0cda4f743a38191023e06b43c087911a22363c71881751d0506b6ac6809700fa36ba0c8c8811ab1016e02d811f187d04e609c805723a104e600a855d02724e7c00081ad09aa200425b8111032108ce74187471ced06b609c8191002a157ca64855d273e264c3ae4191802a157c0c8875c8273015c09c91d08323015c3404139802a000409c84d50a5a015c26a84b712fa1a0209cc05723a206440a483b3001a0054266855f0eba1c443b086d10d5a0a9c15486dd00ae064407580010aba0ac416296c70d0204e40f38b0918c2171c0e485b50bde045c12b83c90742045426d8233020606b47ea8d5b138637aa119ce4f1c86055c6c741ad806a040c3c68797101a20ec0d683931906018c1e990ae835b34fc1318dc08273015c09c83b3001a0054266855f0eba1c443b086d10d5a0a042ae90510d020aa408a961d035a3f547b981571bd506b651b8c3106ee068e1dc8f6e82730ecc0068015099a157c3ae87110ec21b443568001058a5b1c15382a900ae0644075874703462c2463085c70272255c08a41a3802a157c3ae87450e8e15741a983b3001a133438887610da21ab400082c52d8e444c82880570d02013415382a9070e045470290d107b6237a0c8c3b3001a00542af875d0e221d84368800100ae051c09783031b8e1a02097c2330e0502de4b58e0d1ffa05747974057816e50d405b81ef0002005402b80db2c9e0a641a9814904d6012c2ae855511c609040d1841b09a9015e05b812f00ae0644b2e4057825e)) (q (ReplayFast.packedGroup 6 0x135c25484a7083a496405580a30ce638f46af8e5f0b3a098c54280cd056a363c73a804b17160d6a037c15d0e223bf483c907d210a325407b83f5293a038c3c984d70952201c20e80ab077e38f4037415d802a05740a3949d03c9057638884d7037a0a0407184a9094e02ac05186731abe05341ad8b8b00961a0204bc00b030e002437a8e4f0e223f547658fdd231e31447e884a9293a03dc1fa841d0156135c3c98e3d100e3eb42ce83be8017061c00486eb0df2149437a8191033e025c7428e790016051c64f400b83be049c740800b02ed025e04b814702b9025e093848f002a135c0ae84bb012e090caa88d77254a072c7bd90c32162361485541cb81aa0fe41d686970f1e577c758419f891e00548e28e4f033e15740a381f2833f135c25d848f238a16a40cf81cb030a4a9442d84991d963f447e980ef297d067e2478096830f00243aa86eb0df21bd438883b3099e0034a39818703233f2c77e81612106057c3a39076830f51bc00a819f030e3f540f2824306b60c7c2a64187831251bc0e58187193e05760c880d507f2077c0ae41878312005412181b506b6496418f8897030d072e00a91c50396090c0558e4f03e73f3442e82b70625072eaa881b524b2225c02f419fa8de00540cf8fd5039640c20f2c397211d072e73e82b9072a427485a8f730e8e57ec85b852f1501067ea37809683230e5c84b415d8d2e0e5c77f4097802a025c06a815d03223bb40aa8f6283230fe40ef8e5f0d2e3b8a0aec15d1e1e05547bd415d83b6049c06a83f902ba38c475882b911f21e7a0aec1db0d2e2b5a099d4b90b5e0d6c30a861b0c3a24cc18f8cf52e1d025e8e28fad1c9e3d3c765946110ba1e5c24c87f102d607943a38fce80bf509440440098dd61bd400a8009012e04cc02f815d0dea1bac09986f9023e06447f0926283233c6474690e521b240ec4af8d6682bb1bd437585290eaa04cc37c852501c209ac0cf85b103220534a4e8e8d219a439486c903b057605720c8c1470321067eb4f84cf28de578c0c88f191d1a433487290dd20ba40ec15d85b70a260d0c54b41338e22147c09982fd0992052a099c51f023f133c0a5405f812e00243aa85290dd6149437a86dd0e22005408f855d0992133c93185b11cc60e4c119813303c609acab1860500be1ab40cf82ff1d4643ec6be821b03e5067e0f1818d12ea013c388819f045a08fc14786312a66072c4ee8e072dc5067e1ad82ad060504ce2ae8127002a067c09982ff83b60e5c74a8f211ad624e48794233824e08ca0cfc12705fe085c0cf8ea31f3a24bc836419f83b6067c71d8c771d3a39bc02283f5284651aa1c9c147072e3c840aa8f8686070a4c1ad8655246e48e44fb89dd0b0504ce79e90fb1afa086c09942ff824e0a4c1ad8655246e59d41c286a9247246d417f8f3d1a623be47948f3301a2060c16b95bc85ff0e54885812720ca35bc88282db03060344ade413383b643ec83682b502650abe070828d2d020abc03c4263806e16741fa897684673bac7328d4f208a413402280ef01a20fd40ef877683e70ae45ef419f83b60ae4a3087930f56067ca0d859d20d106461318056812f002437586f90dea1c4400a80970aba1324267926305fa16c472c8fe9202a3edc80082b902bb1674542413385b62e9a04bc0150012025c0a5412fa3661a5c76b40fb90720ea48dd40978a521bd438880e10a3e09acb4f852901c209ac37a86f9012e1bac29286dd00b2135c2d886ab25fe03ec7f48ecd1ca23f947f392630b5203bc09940fb81f63b7c7168ec71da63b2476a859d057216dc54840fb823a03ec0978e4b1f6e3ed4077926302671074a5f412f825e396c7268e570b3a0b6c2db8ad4825f047415c80f70f261e5440387e31aaa3f1c7e1859d11f903ee72a90031f663f047ff82b905b616dc5284059abc651bc8038ed71cb23fa480a8fb71f8a0fbc07b869705720b6ca3b879480131d5429486eb0df2149437a86dd0e22005408f84c9099e0bf402c800901f6074c302812f026606440ee815d1ba506460ae8e0081f70354731819101f60fc40f98e331a5e16a400241f387e2035408d800503e5064606a8e630b620054093819107e200140f98d191a5634d415c859d11fe0c520f9c0450d2e1dcc0328d251a3a200c405859d0bda0eec47e85b507420f8c69041918b6215742a48191092e0fe458f8b15162d064609380d5002a064471c8ee9057223e418a419181aa1a5c0aa8e448013005438884c9099e0bf42ae814701c209ac00481d310de4784afb841a8013038413580d51cc6002407d83f1032238cc7798eb30b52011c3cf4191808a046c34b87731d1e398473583031d1103ee74590db10a63c5a004c0e104d6398c07d80090c0a022444b828d017d040e02480471ded00261f8812701aa040c0f98e0b001238bc3cf8eae80131674004819083e7011c0218d9a8323491c3b987930f5a5184119819c8207035434b817681f7038413580d5099a03ec44b8217020638e477a8ee9125e3ae2081c1270d2e0f6c74982b503e503ee09380d5117a1a5c07d8da500860c5202cc5b10aba123c8d9810300b20bfc7f681dd1f5d016624791b3032201641c983aa8323123c8d98dbf092a16a479286970771040e0a380e1012e09acb4f81031c5a392c7298e4d0306394408e82db056a06446aa80892962) (q (ReplayFast.packedGroup 6 0x118450043a1877e2e441b0863707410efe1df86b7144628cc516894b144110ce004814502fa0cc40a0813524da05fc03a80e701b20d348b987610a4a14ccb7181870e8e1d141ae86eb037a1c4400a838704060a146449473088e30bcb94843305d612ea219cad100221fd41ce4187892e45cc3b08015030e1d0c2c193dd09724e1c2194187830e4e34a4784328a9b0d041a189b08a6705141d7452d9bca1e1477f4523839a363a28dca1306c22a9228cc61b2d75016e02d85e08a2b5ca451b851505d60d9c83b4515860607e430387bd114e0eac55d849115690ade26582b68a27175c8cb44ffa7120022126c24d1cce1a5c77644cd801213342af87610a4a5042266c009099a1bd43a58eee899b002409a817f0e2244fca7284fd29ea06f4a3984d68977420c7b581711bc5125e6778dea88675ca42198c30876300c414b83b0892b0fd41f7911688db1bd429540a782960534053835a88670d8451b43b9921e3f52004c0090772376a004c433003606f400481310e22135ca62909a88bf052c11e814c88670ee400481310a5613f41d9800d0e22587a14ac433049a0a5481e4433868210ca221ce7d20fa0ae481844398c6e54ac1d54433973e2e945cc441ba13a3f540ac8f7287cf187ca6343db94e62a5c541846114f90efe5148a311482118451a43b98a4a4eac00443ad82421e7a1d5c6b724fd0e8657b8aed15ca11845794393ab1607a411b93610d590de611b8292867b1924b264177ac6e51940bb431ba24e0fa488d400b8b52002c7164313862605640aa8f0086273dbc0af8eb0860730b44df42ffae5230bc51b82a10cbe080433d89a106350bf602480451e650b1e2c195b12c2d01de2fe945d00ee4c1215bc0c307910ad61d9800d2bd64d7a140c0db0c0a0a3405f80c5005202441f196e880b35a7caa99198801300242af8059029509de006824b177632646518c3718dd00260048760846755b40e1418f87d62352097c12f21aa3ca416d9064825f04bc78c82d71df104be16c82dd20b9045e59d823281f303e44de40c38b2e4b0a02cc0090ec2157c02c80c3026e539a061c0091d6e030c08b80090ec2157c8b9874300b21c4400a87230076135c0de84b7097253945f482750b06107420497870c6211b42958077196216cca19934f0501030e00481170ec2157c8b987430e8e01640c7808901ae225ca90864f09ae12dc13a83790096135c14b84b7083a0054bc3862f0812030c1419551038e16cc1f394a1025e393c3ac90011dae1f24803418f822e1d1c119411784ee012c0c780a30156157420e805900121c443b095210c9e006c26b81bd289212dc14b8673081209d43189787221e062c19e852b22ce174c03b811728660a0621590ab21623a14ae08f7a84ef063c02c80090156157426b84b70be609d68a0852a831f00240c7979d112d098eaa88503239504be0978e4e835705946cb412fa38a216c097418f968a063c004876100b21c443a2855f22e606f40d581e5896e135a0d5d13f17d21c8c0a6411f8ce61224242841107c5040e022810280bf117c86e405980120054183811f01560ecc006871100be00241e3874700b2110c21981ab0436512423e945d269e10ac3db41ab80be1d1c59d8058830f528c33a932880bf016408f80a3087202a405584cb099e002400a87612a420d440c385272282017ca5191952b9e51240c7c1e50355017e1d9800d0e221d143a096770d5a063c02f8214830f0ecc00687110a5626340c387452cee31b4132805f84f217ca02cc71107660034265805f0e7e1ab408f87432cee063c2218433014610e405583c7001200543b0952106a20854183871107660034265873f0d5a31743a187470466512410d82772c3a11f42e9945d238a0162119c53319f236b40b98eac80b301643ac88088437570c149405f823e02ac1d9800d09961c4400a805f131a061c3a29677064a31b413c8b4480bf047c1e384cb099e00242958077026e17f405583c7002a01dc0db83c1022e01a403b80a3087202a40558761228254848e283510436528c8ca95cf289208cc39e8675039e017c02c4233a9464ca40e785bf1011086e8e283b3001a1c443a287412cee1ab40c7821504ea00c413c80591af603b472782c7284a1dda0f9ceb102b63c320f2c15502be05847c841cb9e36056c759411f80125e7408f4187ac3a1b64a518186835733e467f81631b2d061e8e78514823f225c2658009023e061c0708680830f0ecc0068711295a169c0c38be8823f002400a811f01c2225c340411f8996133c08f8760833f1c443a0831f0d59061e39e866d0ce61d0ca5088510a29047e8b9811e82bb4d848f7411f8766003438880ad029a4734a56802501160d4439191ef0c621cf4afa86ac80770484300400b823a3942004c00b1fc2047c00580090df21bd400a8187007639cc83c8efd210a16a407b83f5008a1e4c34b85d902ba409a01dc0090016047c00a803a8323123c04b85c90d2e0014696403b8dea1be403781870076178425480dd0d01061e06484a904fd00ee247809704fe06ac01d85c9024e0012037c15d00dd001634b80051e05047e005811e82ef1664356415d83a6247c6bb409787e20fe4855406f83b6077c81a400b80121d5437c86f5030e002c04b806f0c0239cc00a87111cfa3a147188e7917fa527407181df008a) (ReplayFast.packedGroup 6 0x8d4492838725e20a1403c81e70887265c37f44338da2000c8fc973d069a000429481412c1e01d407380d9070e19cc3688203050a4b8418291bf100a14648e58bed2321103e00085290da21c442c184b90aaa135c67a81bd28e6106420b840f24da117a207c6d100060d641a6840f014e03048e8440f8282583c28c95ef2bba1bfa134c22d046e18c49cb8477070e4cac1468269089e1bfa0c7c18f075a3a1a1edcfa302aa3d1202dc05b0992133c6bf86ac80b706f402d425384a63e4c0aa8f2c877f3fdc76b816b1ead0e867e7816b1e9d0d86204864f08950c6e2078092862b318413d80ea835b06b406042d5859e305c16a40f98d521a9c07c430384d20a620f9c1f302c205547bc4301847e475217ed1b718a633b45fb42a983e21812129c15902be3b0a126d5571949091e204962e848b078c64441cf8c2e18a412941cd897258c498d977682bb2ce42488b16800b0a5c002403b8bc61774591400b8076002a080c6b71515025e118824480b751cc22340598ca6112a004c1f12c9d000e00a9639000614946ed8100800b5e840184003800a002409a8711002a11b40ae84ff0e9605fc936807500b65a7c08084c928ea063404b96fd0006016204bd6810391016e004813509fe05fc06f80d901ce0324033807524da1d2c375815d08da0014266817d0e22005408085550aba13242678a4326c216c40e6811f0e8e016c9b081cd0ce60a740e7968123d60cac6bb81f70a5a091c17e8097187e0aa421386971cf1091e2a68ad0839f5bf499481cf25f2146c09941cd87ca016cb948247031e5a048f58d77039a093217ec2fd14ce27f42868a6885fb0d0419f89d484c704d404e41cd86020732123d729185e0ccc0e6d02920ea0ae473a41ad804e023ca59412f951a04bc532415d801204d423680050e22005408084c9099e050c28195772f3a1bac0bf926d0d5a01d4a32824a825f070c540931314e904060048135000a02760bf80df02a100162668009026a00540a2817f037a01d407380d9025e19cc00284b70a4a15fc425876109124b7c46e91730822263426b815d079100160978673001204d40bf80d901ce019c03a8145037a49b40a084cd0e220054236913f0dd61d2c002809d06b6016ca398101055a0aac19184090782368a002c009026a05fc89f874b0dd604bc33980d901ce05140de8141099a1c4400a809d06b6001420494a7088e121c04984cb28e60ab42004005826a05fc89f86eb0e960d6c236867301b2039c064806700ea06f49368711020227b426b8b8b23da1d1c0028913012e12ec2ed8a4711e201bc1788314800b04d40bf80d901ce03249368d33012e12ec2ed82f705f20012080d473055a0aac191936113ba024c15a87db00610276004813502fe44fc3a586eb08da04bc39680e700ea05140de926d028213343888015069a0f6c04e850328e60a74080813394ca2a0453a8a5d02662a32080c67308a204020c3cab1154a2b445628abd026715a42a591888203085c09a817f227e1d2c375846d01b2039c064926d02fa34cc0d687810efa1e443c381010e8e4f740c3851a82031d4c25d85db02020bdc3fc409d826a05fc89f874b042e1bac236867301b249b438882b7026618bc28c8263050a0272099c13502fe44fc38886eb056e085c3a5846d0ce60364073926d09121d1c9ee809d826604d40bf80d901ce03249368d33122602742914133826a05fc06c80e7019249b40be8d33122606b43c087910266061e1758e7301ee3bf2099ca9f06c2283a097c009026a05fc06c80e700ea49b419884cd02fa005409786f5048e17f41a894eb19d21bd42ea85172e52070c3598c2f05f60d8c44c86e8825f002409a817f01b2039c0648075028a06f49368141099a1c4400a818705fa04bc25b85250db21d841a8898d09ae4d848f782b7083a110c6f581cd1ab504be17e8187001204d40bf80d901ce01d40a281bd24da05042668015227e1bac3a5853306060c6cb71835b26c204cc097431b8e220e82097c331063e27b48a9812f0766241452a8a510a26293a181c1bd0e220c0c18d9361074351cc02d431b8e2216c40999472860706dc22142fd830e002409a817f01b2039c03a8145037a49b40a084cd02fa1c4428b801505fa12dc29286d90ec20d444c684d726c20ecc8f782b717c2523c18196e309e60c6c52e8a4d03861b0c64d873b13cd0c6e0e182fb09750c0e3b084b7037a26349b091ef09ae0ecc36c91cf191257541428747144a0c0c2158a5d06c64282181c30320ee0bac18d8a17135228549628a0c86370d845559671154d0c0e1b4836d142e26a43478a1485fb061c004813502fe036403a926d0282051400a913f0e9614cc1ad96e305fa19d41c2932885fb04d40bf913f0e960d6c06c80e700ce06f4936833102fa0bf41ae8747033e12ec26584472e520bac18197af15a10bf610882fd0b0633d450591ed082e1064156803085fb4e3425d948f2e52145415c85da830f002409a817f01b2039c0648075028a06f49368141066213340be87110a2e005410b9173069a1d8429286eb0a665b8c0c3835d0e8e1d14afd843305fa45341ed83a104060a14644919128e630ac672806f023a0efc24a831a877f1dd434b87811a46391c5ff8d9287430e841df43dba4b24dbc223851928ca51ca1dfc3db0c6e2e445038a0313fe)))) (q (q (ReplayFast.packedGroup 6 0x15745b343759b423712181c1e306050c761ba831c883f18f48cb440f8c72107a113c33f044d07560ea944e849b0934207410d8232043224bc1ed1939088e30582228163034405844018e2a100224acb4309222c82243cc6b1896056c68644839bce36740b58dae88ef161c236d7011a191186975845f86b2225a227c6190c561132225c52507b64baa221d33f0e4e135caf586151072120a219c4fd0185103e313861f09110f9e29283db80061d7a1c9c6530a32113201fce871efa359401f945708520df606989ae864316142c484132c2d047e1d9800d029659dc44b403b8076047a16bd1f323fa24a2164c5970b2a189c30f96e6855f0a3c1468078836f07a40db427f9836585a13acaef0a962bf2129d4d10cf906de16a81b6849309241ed815b02c23afa124cf591db605b480e423d847a3d74770816d204108f6129815502b63d2a08fcb2b1649002e0058db1023d002e08f81310006002c38886d107ce4c8208fc23d0aba09fc001800b26e2047c13f82750006002c16b8260847b09d413f824904790a060b281611b5509fe00182750a7d09260058003240a0924a2489f304eb126c12442699986471c8c242498492157413f4249a7560abc001800b26e2092408fc75124c6047c137829328020a02124c00300160abc16b826904924dc413f84cf29420b2413a42d7814e4c5c8ef42c98a060642163c52122910abe9d58269000614fa14ac0d3217509fe0a5826984924e22131c15b02ae3892130cb451692094e76281611f4d092600087110016000c990861f0da2092426486ad0c46151c129814927860c7c99186d1229d094e124800b00064c8430f86250c2a4dc43688711028a132435684cf0a52583c936807504a24b849b085b30bed07ce0f9954a849314a400580030492135c25e81110296583c072916284931b4400580032642187c38894732bf64c8c9e18151063e453a11ac42b219108bebd58ff4834332bc3184191825e10ac7144187856e135a097c42b204502ee51d8a330a96288205cc37d04c1016e20693a8807f04640918f1e8017000c005805b0152583c9d580ab007e09d429f403f8016492c00186d12e7a016c05480ab000215742c1867325d61c4467b803f029a0d6c0de8321293500fe368800b00b602a40018cf724965cf401f959504de02e201fc00b2496160c368805b0152000c67b8529081219cc2438051007e474202dc00b0aba2434000800b2496160c00192eb0e221b44b9e855d0812052c0a8960f093e4dbc05d805a82071aa43538a4280b3194c02c84cf089103860a6814b01560d6a06bc653040a093a04fc6152ee901de16e82db21ad01be7978efb05ae3c7a00fc1d720c1002e0c3801f00de44fc2aa84cf0002002c00192290ac61c44b1e960f0b06052433980d704ea147c11780a104824e5c9d5807701f218c404f842b22060a5409740d7803e44fcb07963d0016000c56c401f8da2000c0058191029214a400f804b01ae00fc05cd3ab0a7d007e0c385550b06002c0c88149293a14a436884c90002000c388824d0d5a4744070803f020601ac00f82af0171066617594d48323061c2678143270a14a436880010016000cb07926d00ea4b8437d8198831f0e5c8754187801605340058262820703848f0806b007d03ae7108f9f02d23cfa053c26f23bd024e1298ffb1dbe05ac7ae400b81d6002c0538003012615540818673293e44fc38882752af208fcb9e869b0469024e075800b028a029c26784c92c061c4400081472756024c03b94a10dae0e4c9cb827481270684037949f227e000c13a8093042e140c04f84a508563ea2037c0690a55002e075855f0006029c075949f194e133c264913f0e2200042aa814500164eac2c195b10ce611f403794a11efa3f7c0c781550e921ab40c385b108563d32037d2710dae46642e9831f04f654ccaa9400b81d605140539603028e000426784c92756000c13f949f23b6002ca50927123320c7c124400b801609fc7ef85e1210e01bc0c8424986b6085c16440eb814e03ac9c4823da93e052c22f922e846b11ec5c241a9ad4a24ca0c7c3131fbd03ae053913f0006583c075857d02064742075c0a7227e000cb07814b037a1c442c180eb23a1061e04b936081d7225caca824904062492049c71105360a6411f822d0cea024c9d580f90c61029e36880030a52029c00080eb24da0a4c90c835b2656157c37f8859029504ce646813302ae05546ce41339b8205a476540eb80021b4400180eb23f25cf405387110266225cb0a814b0992157c1ad831f035104ce9d580030441040ea2485830aaa052c06c82c681d7000c2c18abf014e1b44000855519ea06f431188830e9a02ee18f835a814f14a436880030e2200041a6840f23f219ccb9e80a7047e08f493692630296133c134824d139a012c06d8bbc814f1b44001840f23f25cf41ac834d000214a43888433014e1324267814701d6012c239847d04fe329c9d586ad046a0a7405d827b00f2040c0e9813317e23f7c7be818f1e7e3a945e986968267061c09982eb062b3c7c7f781551f0903ae0538147081e10cc368800323f25cf433982170a524eac11a8203050a03ac25480c9059103ae0758315088508d61a686d10006103c8fc914e814f103c21986d1000647e4b9e867306b20d3400085290e2206f4053814b0492) (ReplayFast.packedGroup 6 0x50045da4513838a17c4b3344b186be12c2286c6af0dc112c635782a30962275a243c5ef090e485a26ec671038e174a166c19305990ace42786b30c6a178c1598bb28963180c25884dd0fae256227fc2a305e62d5a27ac2eb2f3113c63379666899f1a7c38044cd8ed622a49fa44cba1fe3c9c26f910089932ac425dc491156d125616d84ea8913064c8b34487a6b2140a241c6b70d6a2a12240c6d32a0d11ee106967887070e0c878418d831a218a236c6ab08d911de2a9911088571a7c37f42858aa60a1210ec1c30856087223acf5302da3b3a238c1d720b511b65c591ec88d72e6c2a24461a73e3374254443d80e6129a1dfc43d077d04fe3c687a1027d112e107831a8107554404140298a0200a42e144438c6e4f1221ec43d02b20554794443d9f1a057c75d4433852e4e840184431965e2d6c2b98b42885b274461689ea87cf1abcaf3437b86f60dc457f43d58c7a1ad4911423987aa2bda0dbc239036d0f8689d8f4709c244b2142c8132c2d020e65782848103020c040861287b71abc9e543d98cb645ec29c43cf892a2e3a1d8c6b726a50e3633086450fc90de634e86fc840b0814018430389720c842a043018972134a17fd401265509fe00a89ea84eb101441f975e84e71dac29c4267802a2be2043caff010e2b4a132cb8f15f2066c56642638ec25e92130c27515b908d64f984730b0d089e79b8f4d0b6e3bea0c8c00d07ea0fa467d4167801a2f2c6328c0d188a340421389b682770d8c00887f522ed04ce1798aa4825f012c0288484823f277424440b78bde140a049d16516d9015e32085348077199c32381fd29f24f84934868b2619000601d86170002015c1ab8093016e0f6c8b040b7a2e645043aa932b1399024e01d80570c2e14943af916080af00ec2c985950a4a1d842159742807f29fc393403b80ae1c3c099800106a20d5c1ac82930a4a157c1ed933f25d6147401f826f2df21184bae8765016e13dc27a82b7199e00ec04940b780ae02dc29283db0abe4bac25b8133088502de02b800106b20a4c29283db0abe4cfc28e803f2df25d74975835724a604cc00085250a3a1494604842b22720f3c877403f80ae14941ed855f267e4bac1ab84b706a21c3c26b803f0002015c1ac852507b64bac2af933f096e135c1e4851d052620e4a21835722820d44387926d025e10cc11a4059930a249c461822711e9015e000876500ae0164b0e875d027613cc2938015016e012c240847b02ce02f4157835b0e2a099c025832f04220ab41d884cf023d02de02b813b09ee0164b0e875d00021d9405b416781b6012c149838d060104ee02b80590002149c3b2961d0eba059c30281e905524fa40258525002a04ec05e82af06b60cbc1088d03055a0f64018413b85260d34a5c8190814f3a6c83390d7208624bc7ca405980021d9402b805909ee15fc3ae813b04de27ca02cc0010eca015c09985250ec24c2409d826f090a13ec13040578a4a1d84000805709ea016402580a724ba09cc3a68027004a161c116c55504fd0166000805709ee14943b2876113e5015e00a85250ec2149c099800106621d941168265263248fc9b8805706f20a4c311920b069a0164a5c8b27025e10ac13182ff227108b602580db24ba477c154826b00520abcbae83e1045909962928761060600043b285250a4e0054928813304ca57ec6049701226e0f3c87642658a4e15541328260860700043b285250ec212dc98f847702ce0c0c09d427384e6477a181c26f2c560982138c6591571091633a820d048a0a2a132c4fd0b0e11b4b0f421b8cb657120c8ca3d08564452099c0012912498c20481330c9e0644b0e92eb0a4a1d7a0c8c70f07ce099413886308267537c0009489032258743ae81330436079c05b421b8002522493194df032204cc204821b08e211d400a95d50d321a7c3da83010c3a47b41ad421bac3a1d7405b41918322000c3ae41918002522493180e90606486c09994df0a4a482c92c819104de4aac23a95d7085904ce00092632912102427b84fb02661c3c32783590526086c8bf43e786b20a4a099c001291213ec27b9263081204cc149917f002a08b61ad8d03065d04cea6f8001291213dc099961d0eba0134074823f045a0e342358166871b2ef46358ce7197504ce27d84f70002498ca44840902660a4c1c6871126121d14180438d826604ee149834d071904ce137917e800300040998525027504ce6538132847708ec24143a387460fa41e941ab96922d14612816103550a068de8353239504ce000814507ce10f414084a901ba149c2188132887b1574000443189ee13f4243961e87cf00040a383e71aca10c40008e8709fa133c29381451efa3f7c4db8cf32c3d10c61408001028a14fa140c5250276000600083e70a4a09a65d19742846b0a04aa441e788e62452000c3e703ce000427b90c7218a14946db84f10a823df429784bb2c2a12141348b3483cf079ca36843083cf14941f38001026210c4a3494eb03ce4fa411a4431a9be052a1e7c2fb2e5100fe27a82b68003000429283e7079e0504b0a960f002a55cc862803f01d50f3e1f3853e80030f9ca6f8001095203741e7400188960f9c0a5843128d210f4264895300020382264d595079d079e2fa85fd2916079c90d44bb9fbe3df429f815b09ee431a252c0d31969127e32d87388937)) (q (ReplayFast.packedGroup 6 0x47cc45c87fb11621f9c45a88570f7a23c42ca80b18cb618ec19a81fd02064e3c30383990cfa0e740ed83f9024e02c22cbc55b0b2b45cc4da459386e245cc58d8b0d0d8e47cc45887e729f2274227fc38105d60d0435b95c5073217fca9487f4857f045407a82be86730cdc27f42cfae920d44bd842098daa0e42102c20904090afea9682ce8087162c35c804282130da41798341053e0afc16281092b6d00ee19c803a858b1b0c9f842798daa1c041628448801b003413c4523801a5b6a0d0c00d034113be00684ee858f003416340fb801a03ea04bc00d012d067e006819e8a430034868451d801a323a115c00d0455144e006881c8a0f003445642c3801a0b0a27cc00d1175122e006850688f300344924475801a254a235c00d1319112600696a8888300349b4443b801a47ea209c00d24710f8e00693da84fb003413e43d9801a4142046c00d01190eb60068478874f00342454391801a4d2217ec00d29890bd600691ba85970034a3f42c9801a4522144c00d110509de00689f684d300343184259801a1ab2128c0d5104d077619b81dc80a70fe40ec8052823f19cc08f424d822a044c01280730181010634a804084531adc35a8a6683d70da44ac41dd80da1de20e8c2932ace0bfa0bcc36902f1073e17981c2837b00341529547273906d623a815b02c23ad20c8c41322f20aac45f41778d8a47c20b3c5210a4504862b383d8823b19a428e411b88d6228201cc11d0071040e19a8bea81ff19c428940f98a9647d4439868308061a344f1853080bb1b0c17a40438d9e2212020c6cb2c9500f609088e48073075c6aa400d837a00e40068dda807309a4006c1bd007258040068259026a49b400681430c521aa42c986170b32094401e82cf036a010437a8276808300340a1803d0c52185c12886a9059e32643948580807b18a430b82510df21bec2d48176807306f40a2800d807a0174081825903a21bd4021804f01f201440c8800d0072010402680ff02361dc43c78051009e013435485930b2a2e84168958711d6240448187d1183a32dc66a8c07182103e607c81df03b2321207cccb703ae3242021c03d029a017402192630ac2040c02e8ba104b2074437a803d0086498c21d81eb083a58045d081cf2b0e1aa4168800d0b02300c66a81dd17820fd4a5a4043837a059c2b081670206017401e825903a21bd400683b30c4e185c2248ba10d520b44314960110d203e42c0945f1876315c6018cad18ea335466581dd008608a20b3c10300ba2e8401e95870d520b4412c82c922e60a4c144826f049a5ca443a8166859309640e8800d0766040c02e803d2b562e84ac386a905a21d740058a88851328fc62c8c530722315a07cc0a301f1074602e89cd02071664081803d00ba164c35482d3283205220bbc00d0b2633646878bcf186e3202081c05d04b204dc995405d84b2329c01e86f926c900f60de85950b2e096401e852507c6187c313805d0aba533a02ec14704b200f4292869b0d42079c294855d08e2044c081403d807a096400683b30d36187c31386170b2a16642cb83a70a4a0f8c02e8ba10b56002c0a3978702ee1d4c43e859c82ef0e9c12c869b007a1bfc392805d17421aa416885ab0a4a002c30f86290e8e13e48f682890a520abc0e841678d520b44165405d8b2a165c12c869b007a0e9c37f852507c600341d98ceb0b2601740a385ab001605dc1409575088216b41648bfd02ce0bf46218c3318822d1c62342fd801a0ecc07883ad05f916b612c800b0c3e18a4354874723da0a0c0e8d3ab03a105de01e85ab04b21494005800d0766189c30b9787028e18a435482d1049e05da2d5c3a70d3600f447686fe874f0e9c2c985950ae10e9e01e82590dea0e9c2ca85970a4a0f8c021800d18d234146408c13189232e40ed82299c3208a21d3c2590dea329a0bbc00d0766164c58d93ff2b9900f612c86fb02ee04dc37c869b0b2a165c1d396050a4a31fc1f18823032216b401e804d01fe16ac63445ad98fe017462885ab98260eb462443a784b21bec0bb86f90b2a165c29283e31046051cb028c7f074d167600683b30b26165458d8b8316f6573467e859d084e2f321d3c00d007231a46828c1318922f3c09083a68087010c44d844089f318a4354835b2de21d72165cc5f1bc25ca20f5c1cf001a164c27c4177801a0ecc34d86a70d42164c0f582cb02ed128e03384a28b5300341d986170b3207aca38405d80ba31422c0c9b3139626ea021c04900862f9a2b8c1ed0bed13e66268c57176e30dc633447180ce12a208dc11b18a6047460c411b8236049c61041d1959a16542cc81d108e22ea216cd389060101be03782d909f111c650e8acc874311c4843415f874205ac0af8f5087433b340ac8eb286270c4c1d08eca80ef419c03b8f2e8a9b54cc08744ed89da4e92000c001001509e613c89248a8f56ac8d888de89f30b7482f401f83be007a0eec1df03ba40e2276c1bd09d913be27c84ee8a832b2c56688cf159114d61b586c9252653b2299c3652e0514b661a87608a47292c1798a7a80eb01d449f41a1aa1a07b432581a08a430bac17d8ac085db1acc1764243878e459c12182468a3f17c438143d9895a0f621b3c5dd05e60d9c2dd868924cd14761b794db23a64792233c663079a207c430846716de0c6228dd5090cfa02541fe96288a2b) (q (ReplayFast.packedGroup 6 0x24cc8af8725069d05ce4c4856312a216f4392872306a20d6449688c7020605ca2ded52122e605ce49e806700d60a6c025804d247621dc7838deb229605ccbb645af8eaa070a2b2d741004201ac9c89650890b571c43b855a80bf012c028848512a2017c2b28051009601344b2888b12b615cc2df810b1231159602f8051009a16bc2b285bd12b516be02f8b9300a225cc6e1895b079a16bc892893d092225e22dec6d92ba916be5c989730096014402685bf080a0f3470b81692a7e210c43088a30baa16bc92c896c8b5f2e4c4b9976712f1017e02f875c8a9b1b4c8a245458c92008403591730842594202fc4210a8a017c47d4421a2e6157c010802306ae250c21089ed2871017e48c82b100d20144025806b05d60c1402f4545809601442428950852b54b499b8295071514fe2bd931b0db21c4c2928289186a237c17e85ad23622ec2293d3730ab212e400184d28a37079c36887550e01072e2bb856d16ed0586b4681cb02c205547c144a3816a128a289c2930191141e1af96a689e7199427944fd8812005422b84fc891b1acc35880151525091e0558246825f012c028812f091a11c227ed2590342459a279c6cd037616f2276c85f10f65a12266d67327f9128e91d882108cb19741ff849108c9125e0308c3488bf5504aa14459aa822a7222bc0ab0aba0f1c123444ba5ba152c2664273880a09ca081c65b0c7607f4ae38335020621dc28d4273866e04f418b8363113e22bc93f87ed0d0e09ca214cfef1f0a056c8764421aa42269c1e4403f8abe00fc00193a487c7077c33d42359fee1d1c80b40058abe0012046c08d082906a617d93e6800b4e941f18525129a0f8c002858708421494279842909ee193c3288723046a06a2214d6150ebe4bac3939385126510860a583e3a74a0f8c04ec527013a05321f1c6d907c612dc2108747274a0d5c99f92eb0e1e061a210c6d907d61d5439183e3000a5d041838421159a073c1b48f8115f204f45b6442180024e921f5c8c90e4d0f8e1f1855f06a25c848b843e38abe0d440a5c9352e15001625b870f22d2154c92597690a8a15ec20c83e309da0794af5814b055a0aac002414b957e12dc2a98545082e1c3c20c916924965da42bd83e309a60a142768bc32c72149c27b8623126a18bc1c5814b2c2a49b41438a3d04663e0478a81691bf1052e1c5814b08be045a1f1c4a3069d0e8621492da84f3149413c42bb9e4605547f84299a736504414ac6d905f908862d784fd2755079e292800a83c315ec00540b18cb60d94058950e834b0bac1cc40bd817a028c2254121880604820b5c59b1a9a03f2091c3e3053103261d08fdf019208847888f7d02d6428c48d908702da431c74381231aca05042e59595213242cc13d8c0720b61e3416d87992956585485f41239d0e0e847ef80c91e223df40b690c70442036409181452c1e431485f92830f26079c3c196272175048e74383a11fbe03241108f111236421c84c8c070f1a1e4c3cc8123021a136c1d08fdf01923c447be816d218e0884b0a90bf295609b4859412387423f7c06482211e223df40b590a31236421c0b690c705b6416c13d930f03c242ec14a903707d651f2064cf7d025a372c2f494dd2176115c7438ca92356144c84381231bea037c6b2807d019200d407882bb2896095c22c8781253e0694b108bff218a10748568217028a426421092b7092e1e3c864854d0bbd11667438ca92356144c8438123285d0aee7438ca92356144c84381230bd2037c6b2812d29ba42ec6e58df50f161e243c8877f05764a7c84c81452189115e6fa845108b6331c863802b0a0a289a15dcca92d6e173415d90870a0e40da1d0c17d074214fa1f5c3f707d60fc485f90b3215a11f427993588743115c7be85c30742141485984db1d0e42fc1f695b8807b491c3c9803d24f90e8608a85c3004a03b47be815702b237d485184590b9211cc23e90bb216601242e2952d02263a1c85f8073017e09ec1d095da8b8b42fc1fb8e8701da17122e4cf7d02ae37d474380ed004a170c85f80c100e6037485d83f70226171626d95b68b87248422b44598192035406084732175115e863815b1ef9017e02f8dff21c6116486f405f80be37ec22b8dfc80bf116c02f45bf927636a224dc34d2982126a2ddc2ad2661126e103834d0156126ca1e41ad835a4ca22dbca55149e295c5f28a508b671494b6b45b19612555438145af85fa4a5a030c6dd18121b54030820905fa151c2d6d3372d8d018636e8c090e261c4436a84db2e02342403088350f1e151c6078703024a490499b45ab85fa04522d4c5731445167625b846a871f0e3c8ab40b1881e02c2224c6d508910c5e8be813d06c60c5c33545998daa17bc90b84f30df9164e00a89b88a6b1ad493f44c18abe24d21dac5c52902279a1cdc2a106660d9432d82eb076a130429a87f3073511fe5589173161a2c6c23f85970b2612b400a8a652c2223045d589ce8b2f0d444d34593961a1b1c58d837123e622cc2c98595802a29922c9c29f0e122eccb0889e688ff2b742c98371161a1b1c2ca847f2e5a1564ba0861b0b32165c39b459993a622c43f3859888ff164c1b88b0d0d8e2c4c2b3873711621f9c2af847f13a6166695e8ab28b2f158c2a1459595ba00542c9c371161a1b1c2c98a6b23e622d442b85970b262c341b88a6b0d8e) (ReplayFast.packedGroup 6 0x10742b1857f0af62b845778261096e014c6048af90032017635b80b680334c54453881b00320ecc26a40538c861abc98a91d7114a1a34427805302661b92029c6af262a227c41e8f7f114a213c3ec88a7103e190c8eb86950d1a2b9c25b892712562a941ff82f306d253c409b82df00ba124c02941ad95f206b40848aee835b1c5c22580152dfd00360e6930915ce19d40d69321039a15f4577800d15f22a9457a8043016f005452e400d8cea06b499081cd0afa4c24368874d06ba158c38885ab016e076437e8bdb0b4e00344f98cf704ce01d205bc1cf0baa02dc57b8ae715de1b4438584ad15f20a9c552810b03ed0a9e256840325ba14c4ba88afc83ef1964421884110ae54049dd950f2a2229720ecc00b15f1073e36886fd2676140c0e740b78da217bc05b86fd2676073e0058ae916062bc44e483430895073608481ad039a2bdc33a93210e2210742c18599096e4ba4292848b0db620e4ad541cd8cea06b499086d10e2216d40e68583096e4ba4292848b0a22473cad541cd839a19d4b798ae6839b06b426d85b50da21c442d583e515c20f3479b810b154906b60d68afd038645cc2af933f0a6e271c57a8a5d0d1e2be20d6c7170212070c57e8aef035a1abc59441ad95ce4c640d6800515f906b60e186430e2e19d420e86af15ce5bd436c930926321d342b1835d04c224ac4938aa515de04cc57093150d86100c8eb84b7114e229444f8695103e1f64427883d05be0174a7893d11efe07641fd9571026d061e9d5897d09a504de9e881eb0a2e04140b485110796118a084c41d021204dc0c38afd0af615540d68357147106b62bd81ad0e7e1c4425c82590aaa1cb42d58c63060e12e426982d9001644fc56681cf01825b620d6c55522e615ec39684b90cea1c4499f84d309ae0ebc295949f227e0adca2e96e322821d240d6418789721554388841d0da207343aa9761267e061c18041cd82122bf209bc675026e4c843aa8afc826f15542a1861b0e5a12e457e926f2e82134c2939639094230c45668955039e438a084c71108e20424a6b822103862a940e6857b15ce14ac0858137154a04cc1b4897f1e3d07362aa84b929ae150c0fb81cd04b60a9c0d386d92c7a0b42084c47108f61c5c0e18a5d0d5e2a94b7f9155114a1f3c3ec884f05da57c41fd810888f711c40e18a5d06422a92238c6430e2e1cb429f8ae704ce5bfc52e86b70e3622943ec93fd154911b62a9943e88671abc99c9158884311fc59043e1825a53720bfd3d9070a05fa163c0dd058d0e361a4825486ff196c242435980221f5a1a7c7550e550c861a093fd25aa4552187d37915f50c3631b84ed2ed509de0988276803b007424d422d803a08b2102c01d0409047e00e811e8587007430842af803a145214dc01d08d9046e00e811a852f0074219428b803a0aba13dc01d058509de00e896e814b0074052400f803a003a12dc01d169d095600e89f484a700745d54227803a2f2210ac01d178d07de00e84c6838f00745dc41a9803a2ed20bfc01d173505ce00e8968827300744c3412f803a2cfa091c01d1659040e00e8a58815b00745154079803a282a035c01d04ed01a600e89dc80cf00744ed405f803a0a5a028c01d133900c600e8030809f007403c404d803a486c9f483dd04f6071c37a850b09860952025c65b04a50076097801d084245cc48c88fb118e58444bc40238c9e040a010c005064100764c1801d025e23ec48c86b706820daca7e8978803b0074033806b0042008c14d81388047008c2388353245a1884033806b0952048c2534021803a05cc0978731009e012c010838b051500860b9812f125a246436482a311b60804a208337004100760b9812f0e6207dc312801d06a6080c29983890042013448883370eba43c2026c12f0d9205cc0fb8625003a080c0108731071214cc0268051125a0cdc15191dd28821984470405180a2013c9e0404d80d2013c026806b0eb60c3403b40218a660144027893711ce248c0cd837f134622d43e380212782017a010c66904b500760b9812f003a008410a80ad126e2344491819b066a5d4c4d1866102fd02b60b9812f015a24b4463838d12e502b600e802102e6085431288890a9a02b20b9d32f00d6019c23d8139825e1cc43ae80c8825f262409c802300d2019c025804d094e04bc3a381728273262409c8b930e22008c033806b044e0c3c339930909524bac4cd899f12c2002c27e81a913290c3e03384a70045089e0118067044e4c2425342278046019c253895b172625cc3888051009601ac33985a512ca089c94d897909fa002c4b681a98bee175c0d4422792b6089c0058978844f014402683e08273008c033813882ff15344cd4023804601a4033804b009a05fc4f941a980a2013c026913122561384113405f9336239c0dd89228047008c38b805f0eb905ce0bf8116815b070c4ad892d0962246202fc05f0e8e01a4033817f0096013408b402382e6260c36e8067003a008c03581a9061e2d7c5c9855f22e610842a2829b015a0f2448988c111e61a3c4a0430f8dba1d7c9be864f0ac206a436e806900ce01ac5c98feb0aca0c3c8b9829b1e6a2464179908483532d7c5c989990dba45cc2108545119a241c0d4898e82e7260c4bc805f0b5e26241a7895102e6124449e85610c9e47dc9c9892d0206231a1a7c0510096))))) (q (q (q (ReplayFast.packedGroup 6 0xa47fa8007010a4402014cf8b000e44040b88dcb1c11001e490802900aa434c0038f8b1d3243fc84c92830f2e20ec09683e121fa033c1db8e090552440a003d0ff005635b47c58e9901e20154869812b000e43e402483ed0eee076c03d9099208243dc0b581b6800f3e2c078802901be0154869812b025a172c04480070eee074c4c8402b80aa434c87f812b1f1600a4096803321f21414044802b005a03b474c945521fa018c21390f700fa01ec3bb403380aa434c87f812b07da00cc024803d248e1e4c7c594571d3100f67c5807f00aa434c014812d03be01ec84c9103007a06a487e405599b6122a01ec09b21ed00a6056952d019a43e40568ff5012a434c09380b921fe022406d847d2b5200a4a2490f721fa35b401e80550949036e06690f9017243fc0448ff5012a001c01e40b9819a43e47c580ad1fea055cadf80b91c1103367fa80cd1f16055c0ac95bf1c1243c401282910191033687f83ed1fea012405680952a5a00f674c803d21fd030610b851280f7434c0ed807a807b3fd401a90d3213204a401e90d303ae076c8319041030a47241c1407b80f64102056cf8b1d3213dc87f850521f20fb426d95b8812b035406880cd21fa35b4ab08e0881130fdc032945521f902160ad8f8a80f7434c66d81d703be418c84c807b220501f602480072b5243e203dc5f929b208aa032c3ed07e643e41d490f680c70df4a2b40458c960f1caa6925908121574226924d01c617ec027852909b1007e6008063199a02540568c55003e2efc0888c38803f018c6668c01010a02b462a80e7012a007c61180ef00ca011409285910b1e163407b80130f1a01ec03e880d17c6140407480c080c702240318be3122a0212044c08500c62f8c0448cc501b62efc00f8c23180203bc03280450b22163c2c6845108e6334427183d7101e1d8c03f8c3880c7022466280db177e007c6118c0101de019404280450b22163c2c6807d0ece1d8c3d9880f026211441eb80f307a202b40858cd300c631540e0813501ce31846434131810a02b40984089811233041d480852bd2334400f8c2302da30e2098d27518a903ce2c7858d07de0f4206dc085011251bc6604085810a02b462a40859802036c666801f184630e40798045024a16442c7803500260214b0a8be28223007c6118045024a164407980350b1e004c0428be301fa1e34406807b0b1a05b466897370b9603a622883d71989036e6648095187230041fb95b8812b007c611809517c605a461c4095803e308c26f8cd10112330400f8c2309b61384ad48cc481130254666858b0b1e022438e40958112163c2c583bb01b633240568c55026a039c02781d318020fd41f4809519a633143d882c316961ea4655826718e5036e044858f0b1606c2056c01f1846055461c4095803e308c2c683f307e20fd41f48ccd1992334c662813501ce31841618b4b190e32ac0ea8c728113202c3cb801f184603dc600401f9802022461c80f1003e3304092858d2822136c04a880f0746331427d8ccd2932098204ac089003e33043d781d8811331540448ccd124230e40ad8cd08113300400f8cc107e6088440587970111007e00f8c968113577c61c4065806a300201bc3a908de10dcad985c7031611a4134401f803e0194655808918aa04b45e281a903a607a46698c73006e333411288670f52099c6004037825a2ebc01b811127120e9c66b4089803e05f4044946f02a5022621a9262806f03a40988277035209ac0e981e919a6321c01b8c7280cb07bc153401f803e31540328be302ae30e2032c065177e007c62a80db1956022414881ce80cb007c04a8148803f036c6558065199a003c05681e319a6007c0f48c8718e64eac01bc0370b1a162c0f581f7093a2052032c0e5025a036c6558cc9024a16442c683f704d6013c64381d303e207a40238cd318e6089401b88651092200c032877b11ee033c0df8bbf17c6095cac940db83de57fc06d8be301ca31540b28cd1175e122a153c0e92bfd099e2c8858b05720672130c58f0b161c72112c58d0b161b7c0ef83fb0bd908862c7858b0775078e0f180ac83ef13ec6628049024a07ac1f785c083d7163c2c684db09f633141f783d283b3163c2c583bd036210749c28cc8839f0e5465e4125980204646118125199a2ebc11040b9805a56ba020c0b9021615cc1e68040839b1c9c99f865113cd06b61b281fd066a5c620cac377080a15b409e88910d221a1434586932d3504de339843a8267117c22c40138026565a084c5692d85040e2d593ab292102de25e82ad04b1017684487472129014e1a89520803320e42fe9362801b0c9408140058032003433a8afd0eaa070c57c80530ac61cfc8b980150212271c52e8aef067e1acc17d868f15ea001457386c1095a01742ea85dd032a2bda02ec6390dc6544c44a888f0c1a1ef442b9215044a0e8433f405395f200fc5738755038604cc5528af90216149c2af801515de061c18385691e35006638881ad15ce1b6400c8aa500a61abc25b810915de2b3c45287d9109e4f4428b850f020a0e4414e81ea80a700640d68ae70e2e003420e81c300a601842964053801a06b4573801900a61b6457c81c30cea1d4c5528711009a2bdc32c86cd0e2e12dc2968c0911be0a541e584d30e0615242ea85b92629014e02e8af8803306b457386d90e2e) (ReplayFast.packedGroup 6 0x45cc0b9818a833744cc3a391088317070c01f89b882ef1564129917302e605843aa821902ee0616005830082ff297456e8af5138e1eec08c417795f21d5499f89eb15120576368875500ae2dea01dc55904a645cc0b9816100425ca4618842d02ee00fc15094f9038645f401d87550da24cfc614815d16f500ee8b98021085a05840b9972904a630c401f81c3079e1304a7c9269117210c423f976d00764fdc598417382e60d5c23b417382e611b401081730b12156449a417798620cd4216417382e61d54436417382e615644a1835722e646ac9d182d482e715640a6c35702990586129837b06ba05843aa86d10ab20faa0b0c28506ae094c1b18369148a00fc555415386d22b320a1c6c726d9047601f81c280431cb4010410dac222a92058c9350385026612a93310a7a04ba023c1030132095c06081f9119e162c31d865b0e6204343af81430ab654542ea80470162103c08e93e90a822bdcb089649150e22d415282e308922daa08ec40f0c76196c55b856b2c22592453688b5054a0b8c2248b348163040c0a180470ab6175404c80b127d2548458540b18206233ca908b18808f011c1b7811d11721fec058411d8cb653b45ea91f28163156c2ea825701821cc43af809906de196c3df876d24d25824435825f037202c4278966715c229b4312932e808f233c1b7858b0c76196c0bb86c5116a22c445c811d10e21ef43f387fb008e054cb0480b103262bdc1aa8a8682a7088ca90847e82870dbc43b87c110d606e48a591f30d8e1a0c32d94ed020621e43dc96092b8e21ec426825701821cc43af80990c76054c0a18ab682a70dbc43b914b23e61aec32d94ed020621e43dc96092b8e233c0bb8af714a205cc006932e828713c490d85d50dee292c55185a1054a0b32086c25711d2030204cc1f906de162c31d865b0e120264b6f887910ee0c248a587c12eda11743cd409983f20dbc2c5863b0cb61c2404c88b52eda114c22d83090f86097204cc1f90f8e467422a879a810318ec364836b05ae196cb2488b510ae54541fc88b90ff622cc3ec87bd2c220d0ca7e808117b2259c1ce868903fe07ec17882ef01aa0b9c3b8877f0f5202640a941039592584400a8a8481a70dfc0c580230baa0ba42d940818c76196c384873312ce5924364836b05e222d445995e50f7a215c3ec86850d122f64b29951505ce034c3ce80811a16524a06dc2eb0a0d02b68b383c3015900fe06d803f0041036e06d86dd007e1d7a06dc0db066200fc36e82b122e6157c924933f030a040c5c089f10d1e05fa081d16515ea050c57c40db8dce00fe36e82b122e6157c01f96e113d60cfc06d8351128e457ca9093ff16f6185458d82c117060c1c36b970d2071036e01f917313d60cfc57c82a106c64b144658b7b0fd2192493b8acc807f1b741588161007e067406d855f274a04343a380e681b7157c8d591732d5e1c3c18093a509a6160c0c384bd0ce6252407386490e8e08ec29184790416036a01fc2b10dba040c2af803f030e46ac8b996af123a08cc07b41038dba00fc2af870f0205058636e82b1035200fc2af870f0336040e1838233020605820cdc6dd056206a40ce855f22e646ac48e96af09b20f1c0ce819b056206142af8233210106a6a90855f033a4bac0cd91730e1e06a439f87470b0604348d5851d2d5e05041b08473047504362af870f060e08cc081810c835315840d0c4b709a60676000855f00061caa0cdc5590601036e3878649067a0f1406d803083170d94b53418596d2070c8b989e50d1e2db20bfc1c3160a0d8c54d89f9173a4b145824179ada221e20b5c3b3091e538c0b1c8550cfd057e1b2865b288e1cd4a84839d073221dc20283e3024e19ec33e85e504a1008e207802308fd05560cb915d2d5a087a090c4990d8e048425681550f8a31c42754019907200640e285d282a7067410f414386e2481a098c1cb166e15bc5a6412d828a134a095c3632c3504a61518369095a15a409e863f0f4605e2092d0cf0e8e432a08cc0051435023e91b80d9018a02fc339808f2e1d044633a91e8821b057c7c0968b1fc503f60b181591b5d03de7b5908302da3bf207ac6b10d865e2a079d3d1105e235a077c6d30ba103b60e189c10336271a046c677011903a69b780ab0a310146152922b0e2a0ca419694c1044e18bc028874904b100862a980212bf5039e99f92eb1291037e3a384af0ffd036e107852104fa0a1a067c207065a03340a180cf026a48ca067d60d019902e61a080b8819b081c1259527065a0a94a3291ab029102e63ab8006816f0f1c325923528d21132056d5510111026e204925922ce090c0d0866f008902561ad8581000d02261ef85d280a314ec02840858e1a211203ec56d04e501ee38a81bc80ef1ac435f406f8e2e5bfa032c7110531018e34e817e80ab1c5405b4049aace007201ec84d056500de1c28244806714a4027402d80de01da007c4cf0d3e003c37f402b821e044c26180f508d5001e015802d21fe001c7938e9901de046466d95b701fa0fdc1f983fb07da01943c690fd21ee440c87c84370f3211bc086803720c60b7416d90f121a60b1c161822e8057001c793802d21fe138487c84cb09b600ac7fa80071e4e09b470481691f1500b60038f271f1600b40aa8ff4805b04d493680c88057001c79381551f1500a6a1a80c8800f)) (q (ReplayFast.packedGroup 6 0x6042199331137104c62669150823b496456440f58db204c44f0869f01ea1d0419340f58da2070c36c8abd05e604c44f086d706d20c3c1c28a2d16aa0bcc1b380f5023a2d74a9d834714ed04c611186d10db204c417489fb02cd04c636c815d0dae1b4436c822515822d84517836903f204c2112c6d90d5e0894508836d2d65089635786d9230628b2111c69f2ce908862aa8254808306ec3328040843f1c0c02986fc843b0a7cb60413182621a248c141d983b2001a0dac1b505763e22098c6650d9a58ea00cc019026102e600c80b8843700642464133803204ca10cc0190b6d083e00c973484170064b7f41ff8032098a05dc019017507f600c92a081c3006407041fb80320ad20fbc0191f2d07c600c8ade83df0064bc741eb80322d420f4c0192df9077e00c92e283b7006494a41d980321d6a0eac0190ec1074e00c8b7e839f006455641cd80322b1a0e5c0191585070600c8a08837f006459941bd803229ca0dbc019171906c600c8b70835b00644c041a980322bb20d0c01914bd067600c8af2832f00645ba418b80322b420c0c019151905fe00c8b8682f300645ca4177803228620b9c0191575058600c8ada82bf006457e415d80322d620a6c0191759052e00c8b1e828700645a04121803228ea08ec01916c5043600c8b36820700641ad40e78032295206dc0191539035600c8a7c81a7006454140c380322a5a04ec01913dd025600c865481270a2402a82ab045901e603c8211023647b420b841900b30ab401840578e26131406140538df2535a023c0190eb900fe2a4833104a900ee240898a8043005400fc0950033006400f917313d50066010803f0386130400c4021a2e6007c2c940198032007c8b989e0803f006400f8021007600540238b648077006400f80210076036c547403b96b6011c260803a808f157c4a29760804300642af8021008e12dc36c805726fa0054029974112860f64580893503ca2aa431983b310724d3c179823880af0064010804701ce157c0e1803f03422a22023c04701ce011c0b08059033a0d442af813909a5011e2af801506ae2ba41a782a52f52011a010c55f0032008402b809326fa250c02393891291024e08e8a7480b3070c01f8a7880af157c25b805706ae02742694057803200840e1803f035100862af86dd00a61304368875507d60d7499f80210a360ba453a82bd16a500860ae8a78803f007c39880190042157c1ab814b16a90086398802100ae13045aa4057a492062a010c3350041008e36493f280430084049401f8032157c00a8059003e008c01f80570385016600a87312492130453a96111579008e00a87310045015e2af80d2803f1cc400f863b00421c3c52e8a8111f207f419a840f2a1210140af8a6514da2a1404d95208077492401d40538abe0d5c1a781c2808f157c0a64023a2e62bfc4e38a5d021a2be200fd17300b10066010855f0032007c1ab8015069e2db45c78567159a4f9445887e702f1007e2af801922e6008402380570046007c4f889c713ca27ac38486c706a247dc2569745076a187445993f91765007e011801900ae011c010833f00a62db457c8b8f0e1612b41a885970d8e007c5bd81731599014e00c8047067e008c02b86dd09b6008431d814302ee1b1c32d91f305ae22d445988b9255a1ef442b882b0ff62f64a8a8399073a0fe417c82f701aa014c577892b0a1212b4685927d0f8a048441282752d95014e19f859700a6040c210819727c645720bbc33f00422dcc57f870b095a0d442cb801f17022b4c36781728287015c023835d02860b3c57f414386ba58441678aa48047006402b81810032015c02391730042008c4f58b6d171e53e42b38142804700642af804700ae136c0bb802301b505de199917313e2086c4e04057808e157c3aa92eb22c21854990856301ce1b443aa83eb06ba0d3c198933f22e6008402b81cd13ca010c4e040e78abe0d3c1a88755267e4bac8b98af902fe2bd40ce842280af00840fe805716d21fbc58b40478abe2a24023819d0eaa039a023c021150212b42af8a8922e626e431d84db189e2a3c36397450046012c45a88b114ba123c42b921506a2165c8fb80530ab62a1402386150c362994b9485d50bae281496d8c8b150e109441c96670b0a4deca6091c9215100660e1803f22e605dc00a89b900320d440c581a99936293200cc1c3007e05dc00a855f2a42457c4d3860f0c2a2a140ce8019109e11145264019838600fc54285e300422a04532840322e626e431d884110f65474b348a87140a1b5c00c84d1021240640c5417783861b0401f855f00422a245b683572e82250c38584ad0c1e18cc5bd81770fd205e68b989eb06962be495e8acc82ef070c358858b22e6221c14e82d3116e46f42ea969f043905ce35c87d282c3296c01f8aea81b7036c569403b94c200fc5834021a496094c8b9817302ee00845448a5d14ca26e42078a8e804305dc1299173004200ec4f58b1b171e2be40d68b3c807700840b0917304a600ec0bb817915fe2c844f88b4329f2268491d417984a60584010865b02f2545443b914b2b8e563c570417984a645cc4e3839b138105de0b9817702f2070c01f8a8882f305dc129817302f2062e0e1803f14b905e60bb817302c20084386818b066a07f431d81c3007e29b4532865d24760ffc0bc418b82ee) (q (ReplayFast.packedGroup 6 0x492c01f8af901162d545668093038612c40db403f96da12e404981c301162b340db8b55163600fc5c7804107b20c84544403f96da0c444aa80830126070c56681b707020f9c01f83da81272db405680a90da2024a056caf901162d5405486d116da02b425c825b2c3102b65448acd0d9e042c17581b7159a0a8c0a9835905c102a65b6808b01d90296023800681172db4566808b014a0754b9540a581161cb429f408b808e06dc0308007171e020c045831112aa4f9445887690e3e572c2a480b081172e3c0db826515f2070c60f82791511020e0db863d0886006c5bd4067855a1b5425f857912ae45e42008190809f01840db401b803601162ae80a480374964022804f22ce07b41e3801b00ce188c2ae84d9248a1bd401980a9088e522406e80830a25019e02280b68037011409d804f0036188c05b401b878e006c0564045809e459c92c81ed078e192c204855d008a05ec91a844d26ae19bc65786a30595013e2ae9167034e49640f683c70c964d5c26c86a3097a017c0339235089a038c0458033009e49148d6843c8037157400d40b78aba02da0bdc55d08ae02da09dc3c7027505be0a2893482cf1824b3a40cf869a033a0adc025017d056696c83ab152903ce15580f2805307dc014413b8aba079209bc1d50191049603080068207000c25b941681fb018c9c340f980c24b62076c555060501be1a4800680a300ec07c89f100c2014403781d9069203b2037c4b70daa14941ec94d7138e45944f2405193e226e427f89c0807703e4388810304120a7401d805100c227ac4e38637002a0d8c09e83b1137100ee081871104120aac36c8055096e0f64292806f0cea566c1c2820d2d0204b403a8111050616c40e2803b00e610f497995ab282e09a40fd842d0b4e16b41df403b8db200ac1828511007616ca03ad141265a00ac2d98009022d01be030810300ea27041b486d9096e0f64149806f21121d1cafe89eb290e26e2037c293138212dc38882090a4a067c191961d025a049422080fd282e01ba092c29306d2476203ac6d900aa12dc1ec871104124c2497492d7000e4cdc03a831f018a33dc08b41038db2075408181ff0191040e0ea827f003d01464f28103024a26ac02889b9138213d44f54051871a0d240284125820601844e083871356271c10092cd06721fac0e187c70da25c4c9da89d882071c4403080f9097e15ec36c93192e2a48dc98f89c106ba271c4e882a30c865c7c12d89b902060bac35b813b26a605f40ad81b5052a049207cc9e1138203e413f89b881f34ff43eb8769290a27aa037d39f085a0ee2030c34101f201840b78a6480c30d0c037827f00c101be037956700c3018409b80f902b20d0454580cb0d5e4c5444f914b151e2a0435e9646826f04dc0b781e8826f01bc19882070656018409b823300de04dc998829d00de0e141ae834101f22994030834115161abc0ac80f901964c54452884f0fb2293450286c305be53c40dc81bb0baa5a7c5434137aace01ba07cc06f0092059c07c806e80c305bc037806101f300740f440cb94ca152c5404061819605bc03040cb82de05641a08a8102de0d042b78a6501f22a22030c341151e1b740ac806f06820cc409b854902de2a040f488f911ea2a24526801d0c6e0da4532840300c229d425686cf25ba2ca4085856910862104423868910361f6441587a524b60b84275924303ae0e5c17883ed24fa05ec24c80cb085d018600e8a4d15120184b408a0480c3167414e8a6506d201842b1857f094629b2030cc3511be041403083cb07ba13cc543413782de07a403785bb026e24d408a413786620d04037816f0b7600740ac8a81149a0da40cd8a650a9601041248563031e3fe42309091072e5b6409b419b949a01049c2939b031e48c4067d765019d063e532854b0ac6063cb94857f14ea4b74594810b10823cac3a39500831f066c89a416f80de559c0b3c34304fd05660378331044104de0c7901e80df01bc19b8af880df00540374131870e587204bc015003902460138091012e06ba08ec345151503f6939933681e71aac156840b006101de0d180fd1e9e068c07e816f1b81010636881d50d3e01dc19380410a2e1b4434e80f3023a4f54183411d93f608cc7f790d701eb05647c240f3a35604b49d1800713f607a203bc0410a2e1b4407a86d70db21a743a080772356504426a93a3232a27ec11990e080ef1a7436880410a2e1d243a080770db21a7c0039331047a0afc0f44077869204b418382330851010602086d1038603d435d80770316042c179836911ae03cc41886890fb901de07a85690da2070c36b86bb0d5e4c4c0798acb156204c428680770baa0472098c0f50da2070c2b493130d5e03cc55886d7159612b435d888f111a1da441484b309ca27041e68137156d010636881c30dae1aec34f804102fe2b2c1798433266227a2020c04102621cb40d841318da2070c07a86bb0d5e059c08582f306d204c49e8888d0faa0b940dd872d2dda2a020b3c72d1589010636881c301ea01040c58ab7061a2b32020c04103f2059a020c0f502161b440e186bb0362050c2b98041079a257409084e903a619d41c2820d105a154423383ff029507e61b486d103860bcc07a810b0d761abc372888d0faa20a4172895903761a5427396b90b51059e35d80f50da2070c09882f30d3e) (ReplayFast.packedGroup 6 0xae38d94f101cd003e31a8a8b0bc6011404c855d0156194c006819323961684426887b001e123c223969128c65a7cb4296b114dd003e54585e30c6a064c0b185a0801b178c05596e502d62f72004c21701920304004800f066208cc10b80c922824cac00f800106e20da40b0800d11561fec07a839e801f085c06491412656007c00080c10662003c11990d7073209bc3fb87f50fe6380c7c287d90ed2452c0b88169001a5db406d8161058a0532007c21701820324004c01f22824cac38a8009065e003c3828525022649b44f9400fa282597c07289f325d2044a004d1410856003c220800913e500860238020804f0f3424a8318804b1abc080400d89660472000c00d000250041498025004e5d941a685bb021e00ac8ef8036805719cc00680012eca00aa01bc121024a01843a3837480570a4c1a694c104f609040a44027801a0004032829280030e14013834d001a45041c2926d007e00043559674800300ac91b8583001a4504a0381d50076006c1c280270002010438a83d9265600e401b809508ea023420882590556016201bc0410e2a2fe4240803680730024381402b801a00ec0208715003600ac1c29407246e01ac031802703aa014c0f0823f012a2fe424080370012087a015c00d016a0a4a006c00d292a00e400680c90e8e00ac03c4039801a00ec020801b070a19d4a03923700e201ac8ab821103aa014c0f08095090216c2006c00d246e0e1403a800d280e07541c28027069a006c00092370076020c33a8071041a010438a847908fa025490b82110b6100c65588ac50a96062a006c0390062006c0648137002a00ec0158747001a01540a2805c80ab1d1c0f9400d8082015438a8115021e4cdc6ef88df18b6082400695ab273e151c2d382ab075a047a015c027028a00aa018c34d0062009c3a380c880630d342dd8207019a033c050959502720cb4a6081ab0c12255c0189297276500e6012803b017600e41a6802701921d1c86080cd019e56547ec81651bdd00e6012803b0176048450989ab00c20da484980390692281201dc03b070a01cc01d923700b6104c07e858302ce0e14013967500ee05140a3843f022e105423e80f280ef00ecb3a82ad070a48dc07e85830036009c0008090808706c40c5815d0086060201dc03b081a071c98d8557069a15f408d80df0a2500ee0128121003601fc04781d50092009403b804f113e20f401d8a1301460da410a80391409028e5198a23134a28b2047c0490a2501de00d807703aa501c04b8293026d01de03b840d01fa023c0e3931b069a1d1c289408f8a92046a03bc077011e566c00d800b070a01042a480550123084405e8296811f01dc03fc6730876009400d80150242284c4d58a0506d200e203bc07f00ee009402080550036079c2a480970526023ca6082970426028c0a7940f0635023e38a831f0412160c08a81f3281e02dc511856d146501fe03b801b03ce009c0328293053604b40154077870a48dc03ac58300e7019403b8073007f0a4c01f96b900e901ce032807300fe01dca0381d50cea01c410692370036009c00080410e2a0844ad585b10626122c24081fa80ff01dcb0e80730942009451b841a80ef01948d596af026e05bc01340738aba0104039874d126a0752015c313005601da039c55d00ca19d4149866d0c4a587400d80270002010438a91ed0d560ab403990110a221d0c245939b230101ce8e7809f28d259b2032c34d004d010e02181d280731adcb644027804a5a049dc94130526284c0f4836921110096013825728020a4c2dd810f004a5d940ea801b2662455c0e8874703560aa400196c6804f023c0328257004a01cc3a3808f2356075436e8745018e1c54188801b000603140a081450072037403f817502da009c6d78e431236036405f80f701220ae47af407f9c623ac47848d2d01e24a0c297807f027d009e0ba816d1b5e246c06c80bf01ee009c0e480ca81bb3c2c0b68f76819705b47b282db149900e67868f791d0642f405b891b01b202fc94180f7004e02443ca81c920661f8c82b82b90071031601280c700e6023c12b80cf00bb07a41ae8eff00ba05b47b640b79e1a3de40b48df0811f0094039874703e6009403981d504ae1c540479595016e052418f8208811f009403981d50e8e010438a801b000616ac220805525ca167427c8d030206377c15591b1273e047a039c08f00ee023c12b8313005702dcb0e80c500e600aa05bc113022a01cc0ad408f84ae1c5400d80b7281e0364047857f0ce625ec164800b028a187491991ec816f019411d4025804a095c05b80c903a24ba40e8801b0016133c99840c7802a006a05ac0932c31009605a802504ae0c1c064940124da044c1198314816b559c05b40258036005412b930900360c1c11980cb01ba02d470180c5018e01cc012810f062903760a196b514d9032e12b9765019102de12b8512815b032c0c040a98d3e063204cc6af0435024e1a6809881070e14088407b80c214d2027c0610e4100d6a0396f4802700d4009404d8daa013201fc04103fd006e00d8af9007e013c1a4800703aa04e403d403f82a62a2402781b70d6e00fc45587fb034a2b3201fc04f036e020c38d401b807e04f402781b7159a054c9d69269010622ac0ee80930a96006c58d4093836e03e45bd408b869a011c092403f96da)))) (q (q (ReplayFast.packedGroup 6 0x4e04b923b001d00160bc815f031600140ae80130072042c01484a1028615cc016801700761d1ca97815c802f062c0ae810b0942050c2b9802d06e6504411a824d0316057408581430ae600b41b980171f1a1d1c7cf40178e22005c3a485aa805b3ceca08824d1f36404c0ab8e1c80531cb4009401d80763cec3a38f3e802706c400280130ad20572009c00502ba062c007801302320a8c36784ad001e100c1af810b027a0424094863f108e1f5c58e40138316057c0cc8036800b004c250820f000a003c31c8029005a0e1c00e836902be337c6598120805b0ffc201810c80530e1c5be401d839a00fc0b940138262001600a8031002607bc2bf91692c3a0d74984804d001e00140ed818102fe002c0d895030d9a00a43f44013802615ec01a849703a9004e00780050316050c0d68031036200f400e801505460d7c1ff802d0416540c18b87eb0fd21fb43e5881f0fb21dac2328539080e02cc343868d096a153c10e82e105be060c0838012807f073c0ca8176807b15b40d8403183160bac01b400f829600c40078b208063006c018800115ba002c1518363002a5254532857b05d6004458687d727d900c60008add006201f4587403180022b7400582a306c618dc0308b0b006204f401f9352806300c435b872d007900c60008add161e45a4bac8b0d095600c201fc6b70b2900ee1b9810b1e51003e00d803f0296003c01d83710296018424f85750aee2c348b48b0a807f003c0a5806106e2010458886b5007d01061b8814b00c2003c2b7849f00770054114400f86e200542cd803b008252542b196190126052c00786b7136a0204523400f801e052a020c0412eda22c43b480150296521453240418ade2c3a01fd4fd155d00f600a8a6280772ac456e814b018e307c532403980725bdc01c8557030a006a01cc72d003600e400a97288073006c1078637000230bc158833b0072070c01288a5113e22ac3ec917d0ff65aac0054039803615540f383008063180c00540298fb2541461a4025804a1c6a005c00b03aa062c00580c7004a00c498480610e0e1c440e18a4d157a1cb43608007158a15a425680290aba026c56492d9114a00f400d4037802a0602018c01b006e00c40c58ab700fa2b12016c02d030100de925800b03aa031c0e184a1006e0c1cab690e6806f132400d403180022a92005c01b0002062c063800b005f2a9452683630c6e1adc9ad813d158900b6540807d14d900ae24793952e51002e00d80c70316018401586d1005a002c01780311592087c2ea85ef04e200dc4e08a4d0872123c9ca8ab0806f47fc019c6b7149900c6000806100f6229c95687bd0062123c5588557272a27040198155148900ce0958a4c8063000444f917d0062229c42b86370da219e42ea821e8063183432e8aa114920d8c605402f8016000403086d1083a00bc2aa805707924d9a017c4bb043e17542f7827108722932016c53f00571cb400d818b0c6e00043398711154a2b141b181dd027a00c400a84fd149a120c9ad402995622af49928ac4803b04f400281f0801f018424f400d818e006c1a68001001a02e40008179003a052c00e800d016a070c35e865b0c72455c1ae91f11166213ca8f86bd0b76081c38a85d50bc617740e9817f0c9a52ec09181df041e012a006c181069a075409240038156157401480030766091ca448446800700b40158331003a003c31a80030baa107c0d080db06ca24a416b887b0d0621342cf4003801a00a4001828d051e00cc0168037008e1bf2001c029006e0034017803900060bfc37f402f805a00a40158331003a003c2ae80ab0ca61754157936f07fa5a44449802e80730034014803705fe1c0a017c6350b16107c33d81a10382021443b402d801a079c00e80450aba24d4a0b84ab030229742418a4d0c0629d2014c02d006e00ac198800f0c6a0034022855d0156194c014820301fe19c412781b328ca064c140802f09ba173c2ea803907660f542d1884d10f600ec388919f129e036a01dc20905e900e62ae80ab048e113c1048088805300b401b802b0662003400780450aba02ac3298029050208c401c809f048e1134227954f0ba623640c484ef269500e60c983b307aa07040648003007200ec2ea966701de188410480fa807718d42d188552cd100e6a3295b50a3d00a600e855d01560e4c52980d701d223141e0862d040a017c12c941701c2000c1858029015217c40fa402d806e00ac198801d001a01142ae80ab00720e4c52980d7118a0f043168203040a017c17e8259126a505c07091eb0016000c51e8389005200b410c40038006011a01cc55d0056064c198800d001e00e40f384d907660f540c04039801a00dc2ae80450ae200ec01c804706f100ee2b884d3007314a40238bd70dfd00de00686d10d3a00ac00e8217006e04b409a80290dd6032411b828b03c628f41c480a6806f003436986d10056007400780ab042e011c0648237006e14a437986ef051628f41c4918b20ce35c486b8ffd222a410c09380d10bca258a01bc55d292100ae2ae80ab02a1003e0228a84801b01145428045151602642ae85e30c6a00ac006800f03261684426887b003a07540038929026500ae31a8a8b0bc6011404c855d01560cc401b933d0766111c247867f10f621e44278769005500de19886350bc6213495688a5112a) (ReplayFast.packedGroup 4 0x1f6445a88610d8e12b4998829d0086121c0c593fd27da06f401380c28017000400388b10fce22cc3ec8015000a1cc4384800b0022005c07381cb2a061b1c25681cf069a16ec99894c1071e0a7403486771766479c5644017802a002c0c08001000e22cc3ec93fd02b900461b881cd03d6008c069400b8002001c45987d9002a002c0e680d313be06e490d819700021cc4002801501a607341cd819d001a0a7c00388b30fb20dc40238bee8017002401b8001000e22cc3ec800506e21cc438a800d008e062c14f8bef268a05fa004c0150002082c8b2815e800f59240c54005800a002404e4005800a00540f4400580021cc4002804700de001a004c00100a201843988015008e001a002c0010e620082000c0150012002c1b4801700020184002801105d61c62002c0050c6e002c3e68a8b003a02b40ee8a80803b1cb401c85550a7e1284536818714ea15cc085801c800b002c0018051074a1dbc24484828003002400b8001000a002c1b4818105d60ccc92581b129f6540a00bc0090002057c0058a5d00c20da4a4282eb258d00260bc8001001215540768087016100260008047003e04cc5b98009008a000c0ac889f15fe45f4a81400983fa18dc38f889f00da2bfa000c0010012018402380a5000e0d340284009800205e2003c009000d)) (q (ReplayFast.packedGroup 3 0x1841b88731071613fc002916b008e02941a981872bb229d2003c001000e00540af81810736062a003c0090002001c45987d9116a207c00a800506e21cc41a6800d00924cc4007812f008e158c0c0818b0d924ff49f9815d020a019c10784a1028603ac05784648013000400388b510ae0054002800b00120734069810d0736004c0ce400980220004398800b000a0024024800d0b0e125a008c001000e22c43f388b30fb20054008801700320074073831d034100769fe9503039d006606a95030351005e00087310016005400388b30fb2004400c88b510ae0014024800f002e48ec0df401786e2003400388b31056) (q (ReplayFast.packedGroup 2 0xcc24f4009802a000c01780068007001c002800109fe59244588769009e002400a80030159002600a8001000e13fc0028003000e000431b964911621da40308025009e152449a8001000e592445887690012013c2a48731071613fc0028187094200ac52e803b14e9002600380012c9222c43b4804f0a92) (ReplayFast.packedGroup 1 0x6c000800700060014398808a800700240018001001615dc2ba8ab722d22af2005c0150006001c030800106e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33465 : (runProg 6 (evenMask 217) (s33465,get4 s33465 0) p33465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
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
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h24 h32 h48 h64 h74 h77 h78 h91 h96 h100 h106 h112 h120 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33465 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,Z7462,(R u1 Z4 1)⟩,⟨(R u53 Z1038 53),Z5199,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1877 53),(R Z6129 u74 74),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2722 53),Z6990,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3831,(R Z7639 u24 24),(R u1 Z181 1)⟩,⟨Z1176,(R (R Z5390 u48 48) u112 112),Z1176,Z1176⟩,⟨Z2023,(R Z6398 u64 64),Z2023,Z2023⟩,⟨(R (R Z2885 u24 24) u64 64),(R (R Z7114 u24 24) u74 74),(R (R Z2885 u24 24) u64 64),(R (R Z2885 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4292,(R Z7767 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨Z1435,(R Z5573 u120 120),Z1435,Z1435⟩,⟨Z2230,Z6662,Z2230,Z2230⟩,⟨(R Z3101 u122 122),(R Z7229 u24 24),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z811,(R (R Z4667 u48 48) u112 112),Z811,Z811⟩,⟨(R u15 Z1572 15),(R (R Z5842 u48 48) u112 112),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2448 u112 112),Z6876,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3375,(R Z7344 u77 77),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3686,(R Z7487 u64 64),(R u65 Z26 65)⟩,⟨(R Z1098 u24 24),(R (R Z5251 u48 48) u112 112),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z1931,Z6190,Z1931,Z1931⟩,⟨(R u117 Z2743 117),(R Z7026 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3874,(R Z7658 u24 24),(R u78 Z262 78)⟩,⟨(R u57 Z1242 57),(R Z5420 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z6470 u24 24),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z2939 121),(R (R Z7157 u64 64) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4362 u91 91),(R Z7814 u64 64),(R u4 Z557 4)⟩,⟨Z1475,(R (R Z5692 u48 48) u112 112),Z1475,Z1475⟩,⟨(R Z2267 u48 48),(R Z6741 u74 74),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3183,Z7251,Z3183,Z3183⟩⟩,⟨⟨Z892,(R Z4720 u120 120),Z892,Z892⟩,⟨Z1659,Z5861,Z1659,Z1659⟩,⟨Z2582,Z6907,Z2582,Z2582⟩,⟨Z3441,(R Z7390 u77 77),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3737,(R Z7530 u64 64),Z88⟩,⟨Z1118,Z5305,Z1118,Z1118⟩,⟨Z1968,(R Z6266 u77 77),Z1968,Z1968⟩,⟨(R u53 Z2760 53),(R (R Z7053 u74 74) u77 77),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4144,(R Z7682 u24 24),(R Z329 u79 79)⟩,⟨Z1312,(R Z5478 u91 91),Z1312,Z1312⟩,⟨(R u121 Z2123 121),Z6537,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3002 57),(R Z7185 u77 77),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4492,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1513 32),(R (R Z5736 u48 48) u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2344 u77 77),Z6784,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3244,Z7285,Z3244,Z3244⟩⟩,⟨⟨Z941,(R (R (R Z5095 u48 48) u91 91) u112 112),Z941,Z941⟩,⟨(R u106 Z1743 106),Z5990,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2646,(R Z6934 u24 24),Z2646,Z2646⟩,⟨Z3536,Z7415,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3789,Z7595,(R u4 Z156 4)⟩,⟨Z1155,Z5339,Z1155,Z1155⟩,⟨Z1998,Z6330,Z1998,Z1998⟩,⟨(R u53 Z2817 53),(R Z7084 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4236,(R Z7717 u64 64),(R u68 Z372 68)⟩,⟨Z1364,(R (R Z5535 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2198,Z6578,Z2198,Z2198⟩,⟨(R Z3073 u64 64),(R Z7201 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z712 15),Z4616,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u32 Z1555 32),Z5808,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u78 Z2394 78),(R Z6826 u24 24),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7313 u77 77),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5158 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1814 u100 100),Z6058,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2673,(R Z6970 u64 64),Z2673,Z2673⟩,⟨Z3585,Z7434,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3639,Z7469,(R u1 Z10 1)⟩,⟨(R u117 Z1059 117),Z5206,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1900 117),(R Z6146 u74 74),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2726 53),(R Z7000 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3841,(R Z7643 u24 24),(R u65 Z202 65)⟩,⟨Z1180,(R (R (R Z5399 u48 48) u112 112) u120 120),Z1180,Z1180⟩,⟨Z2027,Z6414,Z2027,Z2027⟩,⟨(R u57 Z2918 57),(R Z7118 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z505 15),Z4303,Z7783,(R u15 Z505 15)⟩,⟨(R (R Z1443 u91 91) u96 96),Z5586,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2235,Z6680,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7233 u24 24),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4672 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5846 u48 48) u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z6884 u74 74),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3384,(R Z7359 u77 77),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R Z7502 u24 24),(R u65 Z30 65)⟩,⟨(R Z1102 u24 24),Z5266,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z1939,Z6206,Z1939,Z1939⟩,⟨(R u117 Z2748 117),(R Z7036 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3878,(R Z7664 u24 24),(R u78 Z269 78)⟩,⟨(R u121 Z1271 121),(R (R Z5427 u91 91) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R Z6492 u24 24) u64 64),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z2943 121),(R (R Z7171 u64 64) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4394 u48 48) u112 112),(R Z7822 u64 64),(R u4 Z564 4)⟩,⟨(R Z1496 u77 77),Z5697,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u106 Z2284 106),Z6749,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3206 u122 122),Z7259,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z901,(R Z5058 u91 91),Z901,Z901⟩,⟨(R u65 Z1689 65),Z5868,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2599,Z6914,Z2599,Z2599⟩,⟨Z3489,(R (R Z7397 u64 64) u77 77),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3743,Z7547,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1122,(R Z5316 u91 91),Z1122,Z1122⟩,⟨Z1973,(R (R Z6290 u64 64) u77 77),Z1973,Z1973⟩,⟨(R u117 Z2784 117),(R (R (R Z7067 u64 64) u74 74) u77 77),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z334,Z4166,(R (R Z7687 u24 24) u64 64),Z334⟩,⟨Z1319,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1319,Z1319⟩,⟨(R u106 Z2163 106),Z6545,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3012 57),Z7189,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 (R (R Z699 u74 74) u77 77) 78),Z4510,(R u78 (R (R Z699 u74 74) u77 77) 78),(R u78 (R (R Z699 u74 74) u77 77) 78)⟩,⟨(R u78 Z1532 78),Z5745,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2348,(R Z6792 u64 64),Z2348,Z2348⟩,⟨Z3256,Z7290,Z3256,Z3256⟩⟩,⟨⟨(R Z964 u91 91),(R Z5111 u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1761 u100 100),Z6006,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2658,Z6940,Z2658,Z2658⟩,⟨Z3543,(R Z7422 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3797,Z7606,(R u68 Z161 68)⟩,⟨Z1160,Z5358,Z1160,Z1160⟩,⟨Z2004,(R Z6346 u64 64),Z2004,Z2004⟩,⟨(R u53 Z2821 53),(R (R Z7094 u64 64) u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4254 u91 91),(R Z7726 u64 64),(R u68 Z379 68)⟩,⟨Z1394,(R Z5555 u120 120),Z1394,Z1394⟩,⟨Z2214,Z6602,Z2214,Z2214⟩,⟨(R Z3078 u64 64),Z7207,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4650 u48 48) u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R (R Z5817 u48 48) u112 112),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u15 Z2414 15),(R Z6838 u64 64),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3331,(R (R Z7331 u64 64) u77 77),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5173 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),Z6078,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2680,(R Z6974 u24 24),Z2680,Z2680⟩,⟨Z3593,Z7438,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3645,Z7474,(R u1 Z17 1)⟩,⟨(R u117 Z1067 117),(R Z5213 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),(R Z6162 u74 74),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2735 53),(R Z7015 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3860,(R Z7647 u24 24),(R u65 Z214 65)⟩,⟨(R Z1229 u96 96),Z5403,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2033,Z6442,Z2033,Z2033⟩,⟨(R u57 Z2926 57),(R (R Z7127 u64 64) u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4316 u91 91),(R Z7793 u64 64),(R Z543 u91 91)⟩,⟨Z1447,Z5681,Z1447,Z1447⟩,⟨Z2239,Z6716,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7237 u24 24) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z859,Z4682,Z859,Z859⟩,⟨(R u32 Z1607 32),(R (R Z5850 u48 48) u112 112),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6892 u74 74),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3415,(R Z7367 u77 77),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3724,(R Z7506 u24 24),(R u65 Z34 65)⟩,⟨Z1107,Z5283,Z1107,Z1107⟩,⟨Z1954,(R Z6238 u77 77),Z1954,Z1954⟩,⟨(R u117 Z2752 117),(R (R Z7041 u24 24) u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u15 Z290 15),Z3882,(R Z7671 u24 24),(R u15 Z290 15)⟩,⟨Z1288,(R (R (R Z5447 u48 48) u91 91) u112 112),Z1288,Z1288⟩,⟨(R u57 Z2099 57),Z6502,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2948 57),(R (R Z7176 u24 24) u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4402,(R Z7832 u64 64),(R u68 Z581 68)⟩,⟨Z1500,(R Z5721 u120 120),Z1500,Z1500⟩,⟨Z2316,Z6758,Z2316,Z2316⟩,⟨Z3211,Z7266,Z3211,Z3211⟩⟩,⟨⟨Z913,(R Z5073 u91 91),Z913,Z913⟩,⟨Z1706,Z5954,Z1706,Z1706⟩,⟨(R Z2610 u122 122),(R Z6923 u77 77),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3500,Z7401,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3763,(R Z7568 u24 24),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1126,(R Z5322 u91 91),Z1126,Z1126⟩,⟨Z1977,(R Z6302 u24 24),Z1977,Z1977⟩,⟨(R u117 Z2788 117),(R Z7071 u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4184,Z7695,(R u4 Z345 4)⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R (R Z5492 u48 48) u91 91) u112 112),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6557,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 Z3026 121),Z7193,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 (R (R Z703 u74 74) u77 77) 78),(R (R Z4528 u48 48) u112 112),(R u78 (R (R Z703 u74 74) u77 77) 78),(R u78 (R (R Z703 u74 74) u77 77) 78)⟩,⟨(R u78 Z1536 78),Z5794,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u106 Z2379 106),Z6801,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3261,(R Z7296 u77 77),Z3261,Z3261⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z5131 u48 48) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1788,(R Z6028 u64 64),Z1788,Z1788⟩,⟨Z2663,(R Z6947 u24 24),Z2663,Z2663⟩,⟨Z3568,(R Z7426 u24 24),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3803,(R Z7626 u64 64),(R u68 Z166 68)⟩,⟨Z1164,(R Z5369 u120 120),Z1164,Z1164⟩,⟨Z2010,Z6358,Z2010,Z2010⟩,⟨(R u117 Z2845 117),(R (R Z7106 u64 64) u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4267,(R Z7740 u64 64),(R u1 Z392 1)⟩,⟨(R u32 Z1400 32),(R Z5562 u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2219,(R Z6626 u64 64),Z2219,Z2219⟩,⟨Z3087,(R Z7215 u24 24),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4655 u48 48) u112 112),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z5821 u48 48) u112 112),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2418,(R Z6855 u64 64),Z2418,Z2418⟩,⟨Z3351,(R (R Z7335 u24 24) u77 77),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z5177 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1831 4),(R Z6098 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2701,(R Z6979 u24 24),Z2701,Z2701⟩,⟨Z3613,Z7450,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3674,Z7481,(R u65 Z22 65)⟩,⟨Z1082,(R Z5220 u91 91),Z1082,Z1082⟩,⟨(R u117 Z1917 117),Z6174,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2739 117),(R Z7021 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3864,(R (R Z7651 u24 24) u64 64),(R Z250 u14 14)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5411,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2046,(R Z6454 u24 24),Z2046,Z2046⟩,⟨(R u121 Z2935 121),(R (R Z7136 u64 64) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4344 u48 48) u91 91) u112 112),Z7801,(R u4 Z548 4)⟩,⟨Z1471,(R (R Z5688 u48 48) u112 112),Z1471,Z1471⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6731 u74 74),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R Z3179 u64 64),Z7242,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z885,(R Z4696 u120 120),Z885,Z885⟩,⟨(R (R u32 (R Z1628 u24 24) 32) u64 64),Z5855,(R (R u32 (R Z1628 u24 24) 32) u64 64),(R (R u32 (R Z1628 u24 24) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6902,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,(R (R Z7376 u64 64) u77 77),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3730,Z7512,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,(R (R Z5295 u48 48) u112 112),Z1114,Z1114⟩,⟨Z1963,(R Z6253 u77 77),Z1963,Z1963⟩,⟨(R u53 Z2756 53),(R Z7045 u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z310,Z3886,(R Z7676 u24 24),Z310⟩,⟨Z1302,(R Z5459 u91 91),Z1302,Z1302⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6530 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2955 57),(R Z7180 u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z595 u74 74),Z4478,(R Z7842 u64 64),(R Z595 u74 74)⟩,⟨Z1505,(R (R Z5732 u48 48) u112 112),Z1505,Z1505⟩,⟨Z2321,(R (R Z6767 u24 24) u77 77),Z2321,Z2321⟩,⟨(R Z3235 u64 64),Z7279,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z917,(R (R Z5081 u48 48) u112 112),Z917,Z917⟩,⟨Z1735,Z5974,Z1735,Z1735⟩,⟨Z2634,(R Z6930 u77 77),Z2634,Z2634⟩,⟨Z3528,Z7409,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3780,(R Z7576 u24 24),(R u4 Z152 4)⟩,⟨Z1146,Z5329,Z1146,Z1146⟩,⟨Z1984,Z6314,Z1984,Z1984⟩,⟨(R u53 Z2807 53),(R Z7076 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4226 u48 48) u112 112),Z7706,(R u68 Z365 68)⟩,⟨Z1347,(R (R Z5499 u91 91) u120 120),Z1347,Z1347⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R Z6566 u64 64),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨(R u121 Z3037 121),Z7197,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4594 u48 48) u112 112),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u78 Z1546 78),(R (R Z5800 u48 48) u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u78 Z2384 78),(R Z6822 u24 24),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7303 u77 77),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5141 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1802,Z6042,Z1802,Z1802⟩,⟨Z2668,Z6957,Z2668,Z2668⟩,⟨Z3575,(R Z7430 u24 24),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3827,(R Z7635 u24 24),(R (R u68 Z174 68) u100 100)⟩,⟨Z1169,(R Z5386 u120 120),Z1169,Z1169⟩,⟨Z2016,Z6374,Z2016,Z2016⟩,⟨(R Z2880 u64 64),(R (R Z7110 u24 24) u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z436 u74 74) u77 77),(R (R Z4287 u48 48) u112 112),(R Z7753 u64 64),(R (R Z436 u74 74) u77 77)⟩,⟨(R u32 Z1406 32),(R (R (R Z5568 u48 48) u112 112) u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2223,Z6642,Z2223,Z2223⟩,⟨Z3097,Z7221,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4660 u48 48) u112 112) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1568,(R (R Z5838 u48 48) u112 112),Z1568,Z1568⟩,⟨Z2438,Z6864,Z2438,Z2438⟩,⟨Z3357,(R (R Z7340 u24 24) u77 77),Z3357,Z3357⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5189 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),(R Z6114 u74 74),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2716 u100 100),Z6983,(R Z2716 u100 100),(R Z2716 u100 100)⟩,⟨Z3617,Z7457,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z7466,(R u1 Z7 1)⟩,⟨(R u117 Z1053 117),Z5200,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1879 53),(R Z6130 u74 74),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2723 53),(R Z6991 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3833,(R Z7640 u24 24),(R u1 Z182 1)⟩,⟨Z1177,Z5395,Z1177,Z1177⟩,⟨Z2024,(R Z6402 u24 24),Z2024,Z2024⟩,⟨(R u57 Z2914 57),(R (R Z7115 u24 24) u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4296,(R Z7768 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨Z1436,(R Z5582 u120 120),Z1436,Z1436⟩,⟨Z2232,Z6666,Z2232,Z2232⟩,⟨(R Z3102 u122 122),(R Z7230 u24 24),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4668 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u15 Z1573 15),(R (R (R Z5843 u48 48) u112 112) u120 120),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z6877 u64 64),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3376,(R Z7350 u77 77),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R Z7488 u64 64),(R u65 Z27 65)⟩,⟨(R Z1099 u24 24),(R (R Z5261 u48 48) u112 112),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z1933,Z6193,Z1933,Z1933⟩,⟨(R u117 Z2744 117),(R Z7030 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3875,(R (R Z7659 u24 24) u64 64),(R u78 Z263 78)⟩,⟨(R u57 Z1248 57),(R Z5422 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6486 u24 24),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u121 Z2940 121),(R Z7161 u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4364 u91 91),(R Z7816 u64 64),(R u4 Z560 4)⟩,⟨Z1478,Z5693,Z1478,Z1478⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6742 u74 74),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3199,Z7254,Z3199,Z3199⟩⟩,⟨⟨Z895,Z4724,Z895,Z895⟩,⟨(R u1 Z1663 1),Z5862,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2583,Z6908,Z2583,Z2583⟩,⟨Z3462,(R Z7392 u77 77),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3738,(R Z7538 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1119,Z5312,Z1119,Z1119⟩,⟨Z1969,(R Z6270 u77 77),Z1969,Z1969⟩,⟨(R u53 Z2761 53),(R (R (R Z7056 u24 24) u74 74) u77 77),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z330,(R (R Z4161 u48 48) u112 112),(R Z7683 u24 24),Z330⟩,⟨Z1313,(R Z5479 u91 91),Z1313,Z1313⟩,⟨(R u121 Z2125 121),Z6538,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3003 57),(R Z7186 u77 77),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4498 u120 120),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1515 32),(R (R Z5737 u48 48) u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2345 u77 77),Z6785,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3245,(R Z7286 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z942,(R Z5100 u91 91),Z942,Z942⟩,⟨Z1744,Z5994,Z1744,Z1744⟩,⟨Z2647,Z6935,Z2647,Z2647⟩,⟨Z3538,Z7416,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3792,(R Z7596 u64 64),(R u4 Z157 4)⟩,⟨Z1156,Z5355,Z1156,Z1156⟩,⟨Z1999,Z6334,Z1999,Z1999⟩,⟨(R u53 Z2818 53),(R Z7087 u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4238 u120 120),Z7720,(R u68 Z373 68)⟩,⟨Z1365,Z5536,Z1365,Z1365⟩,⟨Z2207,Z6590,Z2207,Z2207⟩,⟨(R Z3074 u64 64),(R Z7203 u24 24),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4622 u48 48) u112 112),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5809,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2401,(R Z6827 u24 24),Z2401,Z2401⟩,⟨Z3319,(R Z7318 u77 77),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z1002 68),Z5164,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1815 u100 100),Z6061,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2677,(R Z6971 u24 24),Z2677,Z2677⟩,⟨Z3586,Z7435,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,Z7471,(R u1 Z11 1)⟩,⟨(R u117 Z1062 117),Z5207,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),(R Z6154 u74 74),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),Z7003,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3854,(R Z7644 u24 24),(R u65 Z207 65)⟩,⟨Z1181,(R (R Z5400 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2028,Z6418,Z2028,Z2028⟩,⟨(R u57 Z2920 57),(R Z7120 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4306,Z7785,(R u15 Z512 15)⟩,⟨(R Z1444 u91 91),(R (R Z5656 u48 48) u112 112),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2236,Z6702,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7234 u24 24),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4676,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z5847 u48 48) u112 112) u120 120),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6885 u74 74) u77 77),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3385,(R (R Z7361 u64 64) u77 77),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R Z7503 u24 24),(R u65 Z31 65)⟩,⟨Z1103,Z5267,Z1103,Z1103⟩,⟨Z1942,Z6210,Z1942,Z1942⟩,⟨(R u117 Z2749 117),(R (R Z7037 u74 74) u77 77),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3879,(R Z7665 u24 24),(R u78 Z274 78)⟩,⟨(R u121 Z1279 121),(R Z5428 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z6493,Z2083,Z2083⟩,⟨(R u121 Z2944 121),(R (R Z7172 u64 64) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4395 u48 48) u112 112),(R Z7826 u64 64),(R u4 Z566 4)⟩,⟨(R Z1497 u77 77),Z5699,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R (R Z2293 u100 100) u112 112),Z6750,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R Z3207 u122 122),Z7261,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z905,(R (R Z5066 u48 48) u112 112),Z905,Z905⟩,⟨(R u65 Z1692 65),(R Z5871 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,(R Z6916 u64 64),Z2602,Z2602⟩,⟨Z3493,Z7398,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3745,Z7552,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1123,(R Z5318 u91 91),Z1123,Z1123⟩,⟨Z1974,(R (R Z6292 u64 64) u77 77),Z1974,Z1974⟩,⟨(R u117 Z2785 117),(R Z7068 u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4174 u120 120),Z7688,(R u4 Z335 4)⟩,⟨Z1325,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1325,Z1325⟩,⟨(R u106 Z2164 106),Z6546,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3013 57),(R Z7190 u24 24),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 (R (R Z700 u74 74) u77 77) 78),Z4512,(R u78 (R (R Z700 u74 74) u77 77) 78),(R u78 (R (R Z700 u74 74) u77 77) 78)⟩,⟨Z1533,(R Z5748 u120 120),Z1533,Z1533⟩,⟨Z2356,(R Z6794 u24 24),Z2356,Z2356⟩,⟨Z3258,(R Z7291 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z966,Z5113,Z966,Z966⟩,⟨Z1765,Z6018,Z1765,Z1765⟩,⟨Z2659,Z6943,Z2659,Z2659⟩,⟨Z3563,(R Z7423 u24 24),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3799,Z7613,(R u68 Z162 68)⟩,⟨Z1161,(R Z5359 u120 120),Z1161,Z1161⟩,⟨Z2007,(R Z6348 u64 64),Z2007,Z2007⟩,⟨(R u53 Z2822 53),(R Z7096 u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z384,(R Z4256 u91 91),(R Z7729 u64 64),Z384⟩,⟨(R u32 Z1395 32),Z5556,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2215,Z6606,Z2215,Z2215⟩,⟨Z3084,Z7209,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4651 u48 48) u112 112),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1560 32),(R (R Z5818 u48 48) u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2415,Z6842,Z2415,Z2415⟩,⟨Z3337,(R (R Z7332 u24 24) u77 77),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5174 u48 48) u112 112) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),Z6082,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2684,(R Z6976 u24 24),Z2684,Z2684⟩,⟨Z3594,Z7441,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,Z7476,(R u1 Z18 1)⟩,⟨(R u117 Z1069 117),(R (R (R Z5215 u48 48) u91 91) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1911 117),(R (R Z6166 u64 64) u74 74),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2736 53),Z7016,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z225 u77 77),Z3861,(R Z7648 u24 24),(R Z225 u77 77)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5406,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2034,(R Z6446 u64 64),Z2034,Z2034⟩,⟨(R u57 Z2927 57),(R Z7129 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4322 u91 91),(R Z7795 u64 64),(R (R Z544 u79 79) u91 91)⟩,⟨Z1450,(R Z5683 u120 120),Z1450,Z1450⟩,⟨Z2240,(R Z6719 u24 24),Z2240,Z2240⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7238,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z864,Z4686,Z864,Z864⟩,⟨(R u32 Z1609 32),(R (R Z5851 u48 48) u112 112),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6895 u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3417,(R Z7368 u77 77),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3725,(R Z7509 u24 24),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1108,(R (R Z5285 u48 48) u112 112),Z1108,Z1108⟩,⟨Z1957,(R Z6242 u77 77),Z1957,Z1957⟩,⟨Z2753,(R Z7042 u74 74),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z296 15),Z3883,(R (R Z7672 u24 24) u64 64),(R u15 Z296 15)⟩,⟨Z1290,(R (R Z5450 u91 91) u120 120),Z1290,Z1290⟩,⟨(R u57 Z2100 57),Z6506,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2950 57),(R Z7177 u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4406 u120 120),Z7837,(R u68 Z589 68)⟩,⟨(R u32 Z1501 32),Z5723,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2318,Z6761,Z2318,Z2318⟩,⟨(R Z3232 u64 64),Z7272,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z914,Z5074,Z914,Z914⟩,⟨Z1712,(R Z5958 u74 74),Z1712,Z1712⟩,⟨(R Z2611 u122 122),(R Z6926 u77 77),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3505,Z7403,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3775,(R Z7571 u24 24),(R u4 Z145 4)⟩,⟨Z1127,(R Z5324 u91 91),Z1127,Z1127⟩,⟨Z1979,Z6306,Z1979,Z1979⟩,⟨(R u117 Z2789 117),(R Z7072 u74 74),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4194 u91 91),(R Z7696 u64 64),(R u4 Z347 4)⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R (R Z5493 u48 48) u91 91) u112 112),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),Z6561,(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R u121 Z3027 121),Z7194,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 (R Z704 u74 74) 78),Z4536,(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨(R u78 Z1543 78),(R (R Z5796 u48 48) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u106 Z2380 106),(R Z6818 u24 24),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3263,(R Z7297 u77 77),Z3263,Z3263⟩⟩,⟨⟨Z970,(R Z5134 u120 120),Z970,Z970⟩,⟨Z1789,(R Z6030 u74 74),Z1789,Z1789⟩,⟨Z2665,Z6948,Z2665,Z2665⟩,⟨Z3570,(R Z7427 u24 24),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3806,(R Z7632 u64 64),(R u68 Z168 68)⟩,⟨Z1165,Z5371,Z1165,Z1165⟩,⟨Z2012,Z6361,Z2012,Z2012⟩,⟨(R u117 Z2846 117),(R (R Z7107 u24 24) u74 74),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4268,Z7742,(R u1 Z398 1)⟩,⟨(R u32 Z1401 32),Z5564,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2220,(R Z6628 u64 64),Z2220,Z2220⟩,⟨Z3088,Z7216,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4656 u48 48) u112 112),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1565 15),(R (R Z5822 u48 48) u112 112),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2419 15),Z6857,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3352,(R (R Z7337 u24 24) u77 77),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z1016 68),Z5181,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),(R Z6100 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2707,(R Z6980 u24 24),Z2707,Z2707⟩,⟨Z3614,Z7451,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R Z7482 u64 64),(R u65 Z23 65)⟩,⟨Z1093,(R (R Z5228 u48 48) u112 112),Z1093,Z1093⟩,⟨Z1919,Z6178,Z1919,Z1919⟩,⟨(R u117 Z2740 117),Z7022,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z251,Z3866,(R Z7652 u24 24),Z251⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5414 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2052 u48 48),(R Z6456 u24 24),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2936 121),(R (R Z7144 u64 64) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4346 u91 91),Z7806,(R u4 Z551 4)⟩,⟨Z1472,(R (R (R Z5689 u48 48) u112 112) u120 120),Z1472,Z1472⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6733 u74 74),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3180 u64 64),Z7245,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z887,Z4704,Z887,Z887⟩,⟨(R (R u32 Z1629 32) u64 64),Z5856,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2560,Z6904,Z2560,Z2560⟩,⟨Z3424,(R Z7385 u77 77),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3732,Z7516,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1115,(R (R Z5296 u48 48) u112 112),Z1115,Z1115⟩,⟨Z1965,(R Z6254 u77 77),Z1965,Z1965⟩,⟨(R u53 Z2757 53),(R Z7047 u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z317,Z4122,(R (R Z7677 u24 24) u64 64),Z317⟩,⟨Z1305,(R Z5462 u91 91),Z1305,Z1305⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6532 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2999,(R Z7182 u77 77),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4486 u48 48) u112 112),(R Z7845 u64 64),(R u15 Z612 15)⟩,⟨Z1507,(R (R Z5733 u48 48) u112 112),Z1507,Z1507⟩,⟨Z2322,(R (R Z6778 u64 64) u77 77),Z2322,Z2322⟩,⟨Z3237,Z7280,Z3237,Z3237⟩⟩,⟨⟨Z935,Z5086,Z935,Z935⟩,⟨(R Z1736 u42 42),(R Z5982 u24 24),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2635,(R (R Z6931 u64 64) u77 77),Z2635,Z2635⟩,⟨Z3530,(R Z7410 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3783,(R (R Z7577 u24 24) u64 64),(R u4 Z153 4)⟩,⟨(R Z1151 u24 24),Z5331,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1986,Z6318,Z1986,Z1986⟩,⟨(R u53 Z2808 53),(R Z7080 u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4228 u48 48) u112 112),Z7710,(R u68 Z366 68)⟩,⟨Z1349,(R Z5508 u91 91),Z1349,Z1349⟩,⟨Z2189,(R Z6568 u64 64),Z2189,Z2189⟩,⟨(R u121 Z3039 121),Z7198,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4596 u48 48) u112 112),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1548 u96 96),(R (R Z5801 u48 48) u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u106 Z2391 106),(R Z6823 u24 24),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7304 u77 77),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u4 Z984 4),Z5142,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,Z6046,Z1805,Z1805⟩,⟨Z2670,(R Z6958 u64 64),Z2670,Z2670⟩,⟨Z3577,(R Z7431 u24 24),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z175,Z3828,(R Z7636 u24 24),Z175⟩,⟨Z1172,Z5387,Z1172,Z1172⟩,⟨Z2018,Z6378,Z2018,Z2018⟩,⟨(R (R Z2881 u24 24) u64 64),(R (R Z7111 u24 24) u74 74),(R (R Z2881 u24 24) u64 64),(R (R Z2881 u24 24) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4288 u48 48) u112 112),Z7757,(R Z461 u14 14)⟩,⟨(R u32 Z1407 32),(R (R Z5569 u48 48) u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2224,Z6646,Z2224,Z2224⟩,⟨Z3098,(R Z7226 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4662 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u15 Z1569 15),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2439,Z6869,Z2439,Z2439⟩,⟨Z3359,(R (R Z7341 u24 24) u77 77),Z3359,Z3359⟩⟩,⟨⟨(R u53 Z1030 53),Z5192,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1838 4),(R Z6118 u74 74),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2717 u100 100) u120 120),Z6985,(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩,⟨Z3619,Z7459,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R Z7467 u64 64),(R u1 Z8 1)⟩,⟨(R u117 Z1056 117),(R (R Z5201 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),(R Z6138 u74 74),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2724 53),Z6995,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3835,(R Z7641 u24 24),(R u1 Z186 1)⟩,⟨Z1178,(R (R Z5397 u48 48) u112 112),Z1178,Z1178⟩,⟨Z2025,Z6406,Z2025,Z2025⟩,⟨(R u57 Z2916 57),(R (R Z7116 u24 24) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z493,(R Z4298 u120 120),Z7776,Z493⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5583 u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2233,(R Z6670 u64 64),Z2233,Z2233⟩,⟨(R Z3104 u122 122),(R Z7231 u24 24),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4669 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1594,(R (R Z5844 u48 48) u112 112),Z1594,Z1594⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6880 u64 64),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3380,(R (R Z7352 u64 64) u77 77),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R Z7500 u64 64),(R u65 Z28 65)⟩,⟨(R Z1100 u24 24),Z5263,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1935,Z6198,Z1935,Z1935⟩,⟨(R u117 Z2745 117),Z7034,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z264,Z3876,(R Z7661 u24 24),Z264⟩,⟨(R u121 Z1268 121),(R (R (R Z5424 u48 48) u91 91) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z6489 u24 24) u64 64),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z2941 121),(R (R Z7162 u64 64) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4374,Z7820,(R u4 Z561 4)⟩,⟨Z1484,Z5695,Z1484,Z1484⟩,⟨(R u106 Z2271 106),(R Z6746 u74 74),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3200,Z7255,Z3200,Z3200⟩⟩,⟨⟨Z897,Z4730,Z897,Z897⟩,⟨(R u1 Z1668 1),Z5866,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2585,Z6909,Z2585,Z2585⟩,⟨Z3467,(R Z7395 u77 77),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3739,Z7540,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1120,(R Z5313 u91 91),Z1120,Z1120⟩,⟨Z1971,(R Z6282 u77 77),Z1971,Z1971⟩,⟨(R u53 Z2762 53),(R (R Z7060 u74 74) u77 77),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4162 u48 48) u112 112),(R (R Z7684 u24 24) u64 64),(R Z332 u79 79)⟩,⟨Z1315,(R (R (R Z5481 u48 48) u91 91) u112 112),Z1315,Z1315⟩,⟨(R u121 Z2126 121),Z6541,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3010 57),(R (R Z7187 u64 64) u77 77),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4502,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1518,Z5741,Z1518,Z1518⟩,⟨(R Z2346 u77 77),Z6787,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3246,Z7287,Z3246,Z3246⟩⟩,⟨⟨Z950,Z5103,Z950,Z950⟩,⟨(R u106 Z1746 106),Z5998,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2648,Z6936,Z2648,Z2648⟩,⟨Z3539,Z7417,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3793,Z7599,(R u4 Z158 4)⟩,⟨Z1157,(R (R Z5356 u48 48) u112 112),Z1157,Z1157⟩,⟨Z2001,Z6338,Z2001,Z2001⟩,⟨(R u53 Z2819 53),(R Z7089 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4242,Z7721,(R u68 Z377 68)⟩,⟨Z1366,Z5540,Z1366,Z1366⟩,⟨Z2210,Z6594,Z2210,Z2210⟩,⟨(R Z3075 u64 64),Z7204,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4624 u48 48) u112 112),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u32 Z1557 32),(R Z5813 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2412,(R (R Z6828 u24 24) u64 64),Z2412,Z2412⟩,⟨Z3323,(R (R Z7320 u24 24) u77 77),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z5165 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1816 u100 100),Z6070,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2678,(R Z6972 u24 24),Z2678,Z2678⟩,⟨Z3589,Z7436,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,Z7472,(R u1 Z12 1)⟩,⟨(R u117 Z1064 117),(R Z5208 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),(R Z6158 u74 74),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2729 53),(R Z7008 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3858,(R Z7645 u24 24),(R u65 Z208 65)⟩,⟨Z1209,(R (R Z5401 u48 48) u112 112),Z1209,Z1209⟩,⟨Z2029,Z6422,Z2029,Z2029⟩,⟨(R u57 Z2921 57),(R Z7122 u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z517,Z4311,(R Z7786 u64 64),Z517⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5673 u48 48) u112 112),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2237,(R Z6708 u64 64),Z2237,Z2237⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7235 u24 24),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4678 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R (R Z5848 u48 48) u112 112) u120 120),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6886 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3412,(R Z7364 u77 77),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R Z7504 u24 24),(R u65 Z32 65)⟩,⟨Z1104,(R (R Z5278 u48 48) u112 112),Z1104,Z1104⟩,⟨Z1945,Z6226,Z1945,Z1945⟩,⟨(R u117 Z2750 117),(R Z7038 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z277,Z3880,(R (R Z7666 u24 24) u64 64),Z277⟩,⟨(R u121 Z1280 121),(R Z5429 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z6494,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7173 u77 77),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4396 u48 48) u112 112),(R Z7829 u64 64),(R u68 Z577 68)⟩,⟨(R Z1498 u77 77),(R Z5704 u120 120),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2295,(R Z6752 u24 24),Z2295,Z2295⟩,⟨Z3208,Z7263,Z3208,Z3208⟩⟩,⟨⟨Z908,Z5071,Z908,Z908⟩,⟨(R u65 Z1698 65),Z5872,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u122 122),(R Z6917 u77 77),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3495,(R Z7399 u24 24),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3749,Z7555,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1124,(R (R (R Z5320 u48 48) u91 91) u112 112),Z1124,Z1124⟩,⟨Z1975,Z6294,Z1975,Z1975⟩,⟨(R u117 Z2786 117),(R Z7069 u74 74),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4176 u120 120),Z7691,(R u4 Z339 4)⟩,⟨(R Z1336 u122 122),(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u106 Z2167 106),Z6549,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3014 57),Z7191,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 (R (R Z701 u74 74) u77 77) 78),Z4524,(R u78 (R (R Z701 u74 74) u77 77) 78),(R u78 (R (R Z701 u74 74) u77 77) 78)⟩,⟨(R u78 Z1534 78),Z5752,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6798,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3259,(R Z7292 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R Z967 u91 91),Z5114,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1782,Z6022,Z1782,Z1782⟩,⟨Z2660,Z6944,Z2660,Z2660⟩,⟨Z3564,(R Z7424 u24 24),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3800,Z7621,(R u68 Z164 68)⟩,⟨Z1162,(R (R Z5366 u48 48) u112 112),Z1162,Z1162⟩,⟨Z2008,Z6350,Z2008,Z2008⟩,⟨(R u117 Z2843 117),(R Z7097 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z387,Z4258,(R Z7731 u64 64),Z387⟩,⟨Z1398,Z5557,Z1398,Z1398⟩,⟨Z2216,Z6610,Z2216,Z2216⟩,⟨Z3085,Z7213,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4652 u48 48) u112 112),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R (R (R Z5819 u48 48) u112 112) u120 120),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u15 Z2416 15),(R Z6847 u64 64),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3339,(R (R Z7333 u24 24) u77 77),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5175 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),Z6090,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2690,(R Z6977 u24 24),Z2690,Z2690⟩,⟨Z3595,Z7442,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z7477,(R u65 Z20 65)⟩,⟨Z1070,(R Z5216 u91 91),Z1070,Z1070⟩,⟨(R u117 Z1913 117),(R (R Z6168 u64 64) u74 74),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2737 117),Z7017,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z228,Z3862,(R Z7649 u24 24),Z228⟩,⟨(R Z1231 u120 120),Z5407,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2036,(R Z6450 u24 24),Z2036,Z2036⟩,⟨(R u57 Z2928 57),(R Z7131 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z4342 u48 48) u91 91) u112 112),(R Z7796 u64 64),(R (R Z545 u79 79) u91 91)⟩,⟨Z1469,Z5685,Z1469,Z1469⟩,⟨Z2241,Z6725,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7239,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z873,Z4688,Z873,Z873⟩,⟨(R u32 Z1612 32),(R (R Z5852 u48 48) u112 112),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6900 u64 64) u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3418,(R (R Z7369 u64 64) u77 77),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3726,(R Z7510 u24 24),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1110,Z5290,Z1110,Z1110⟩,⟨Z1961,(R (R Z6246 u24 24) u77 77),Z1961,Z1961⟩,⟨(R u53 Z2754 53),(R Z7043 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3884,(R Z7674 u24 24),(R u15 Z301 15)⟩,⟨Z1299,(R Z5452 u91 91),Z1299,Z1299⟩,⟨(R u57 Z2102 57),Z6510,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2951 57),(R Z7178 u77 77),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4414,(R Z7839 u64 64),(R u68 Z590 68)⟩,⟨(R u32 Z1502 32),(R (R Z5725 u48 48) u112 112),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2319,Z6762,Z2319,Z2319⟩,⟨(R Z3233 u64 64),Z7275,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z915,Z5076,Z915,Z915⟩,⟨Z1724,(R Z5966 u77 77),Z1724,Z1724⟩,⟨Z2613,(R Z6927 u77 77),Z2613,Z2613⟩,⟨Z3506,Z7404,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3776,(R Z7572 u24 24),(R u4 Z146 4)⟩,⟨Z1128,(R Z5325 u91 91),Z1128,Z1128⟩,⟨Z1981,Z6309,Z1981,Z1981⟩,⟨(R Z2805 u120 120),(R Z7074 u74 74),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z352 4),Z4198,Z7699,(R u4 Z352 4)⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z5494 u91 91),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6562,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u121 Z3028 121),Z7195,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4538 u120 120),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1544,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1544,Z1544⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6819 u24 24),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3291,(R Z7298 u77 77),Z3291,Z3291⟩⟩,⟨⟨(R u4 Z973 4),Z5136,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1790,Z6034,Z1790,Z1790⟩,⟨Z2666,Z6953,Z2666,Z2666⟩,⟨Z3572,(R Z7428 u24 24),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3823,(R Z7633 u24 24),(R u68 Z169 68)⟩,⟨Z1166,(R (R Z5383 u48 48) u112 112),Z1166,Z1166⟩,⟨Z2013,Z6362,Z2013,Z2013⟩,⟨(R u117 Z2847 117),(R (R Z7108 u24 24) u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4285 u48 48) u112 112),Z7746,(R u65 Z427 65)⟩,⟨Z1404,(R (R Z5566 u48 48) u112 112),Z1404,Z1404⟩,⟨Z2221,Z6630,Z2221,Z2221⟩,⟨Z3095,Z7219,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z723 15),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1566,Z5830,Z1566,Z1566⟩,⟨(R u15 Z2420 15),(R Z6862 u64 64),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3353,(R (R Z7338 u24 24) u77 77),Z3353,Z3353⟩⟩,⟨⟨Z1018,Z5182,Z1018,Z1018⟩,⟨(R u4 Z1834 4),(R (R Z6106 u74 74) u77 77),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2713 u100 100) u120 120),(R (R Z6981 u24 24) u64 64),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3615,(R Z7452 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,Z7483,(R u65 Z24 65)⟩,⟨Z1095,(R Z5231 u120 120),Z1095,Z1095⟩,⟨Z1924,Z6182,Z1924,Z1924⟩,⟨(R u117 Z2741 117),Z7024,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3868,(R Z7654 u24 24),(R Z254 u14 14)⟩,⟨Z1235,Z5417,Z1235,Z1235⟩,⟨Z2053,(R Z6462 u24 24),Z2053,Z2053⟩,⟨(R u121 Z2937 121),(R Z7146 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4354 u91 91) u120 120),(R Z7807 u64 64),(R u4 Z554 4)⟩,⟨Z1473,(R (R Z5690 u48 48) u112 112),Z1473,Z1473⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z6734 u74 74),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R Z3181 u64 64),Z7246,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z888,(R Z4714 u120 120),Z888,Z888⟩,⟨(R (R u32 (R Z1630 u24 24) 32) u64 64),(R Z5859 u120 120),(R (R u32 (R Z1630 u24 24) 32) u64 64),(R (R u32 (R Z1630 u24 24) 32) u64 64)⟩,⟨Z2576,(R Z6905 u24 24),Z2576,Z2576⟩,⟨Z3427,(R Z7386 u77 77),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3733,Z7520,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1116,(R (R Z5297 u48 48) u112 112),Z1116,Z1116⟩,⟨Z1966,(R Z6258 u77 77),Z1966,Z1966⟩,⟨(R u53 Z2758 53),(R Z7050 u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z323,(R Z4130 u91 91),(R Z7679 u24 24),Z323⟩,⟨Z1310,(R (R (R Z5474 u48 48) u91 91) u112 112),Z1310,Z1310⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6533,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3000 57),(R Z7183 u77 77),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4488 u48 48) u112 112),(R Z7847 u64 64),(R u15 Z615 15)⟩,⟨Z1509,(R (R (R Z5734 u48 48) u112 112) u120 120),Z1509,Z1509⟩,⟨Z2323,Z6779,Z2323,Z2323⟩,⟨Z3242,Z7281,Z3242,Z3242⟩⟩,⟨⟨Z938,Z5087,Z938,Z938⟩,⟨(R Z1737 u42 42),Z5986,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2639,Z6932,Z2639,Z2639⟩,⟨Z3531,(R Z7411 u24 24),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3784,Z7582,(R u4 Z154 4)⟩,⟨(R Z1153 u24 24),(R (R Z5333 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1992,Z6322,Z1992,Z1992⟩,⟨(R u53 Z2809 53),(R (R Z7081 u64 64) u74 74),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4230,Z7712,(R u68 Z367 68)⟩,⟨Z1358,(R (R Z5525 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2193,Z6570,Z2193,Z2193⟩,⟨Z3052,Z7199,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z710 15),(R Z4606 u120 120),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1553,Z5802,Z1553,Z1553⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6824 u24 24),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z7306 u64 64) u77 77),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u4 Z986 4),Z5143,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,Z6050,Z1808,Z1808⟩,⟨Z2671,Z6965,Z2671,Z2671⟩,⟨Z3579,(R Z7432 u24 24),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3829,(R Z7637 u24 24),(R u1 Z176 1)⟩,⟨Z1174,Z5388,Z1174,Z1174⟩,⟨Z2021,Z6386,Z2021,Z2021⟩,⟨(R (R Z2883 u24 24) u64 64),(R (R Z7112 u24 24) u74 74),(R (R Z2883 u24 24) u64 64),(R (R Z2883 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4290,(R Z7758 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R u32 Z1412 32),(R (R Z5570 u48 48) u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2225,(R Z6650 u64 64),Z2225,Z2225⟩,⟨(R Z3099 u122 122),(R Z7227 u24 24),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z758,(R (R Z4664 u48 48) u112 112),Z758,Z758⟩,⟨(R u15 Z1570 15),(R (R Z5840 u48 48) u112 112),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2441,Z6872,Z2441,Z2441⟩,⟨Z3372,(R (R (R Z7342 u24 24) u64 64) u77 77),Z3372,Z3372⟩⟩,⟨⟨(R u53 Z1032 53),Z5196,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,(R (R Z6122 u24 24) u74 74),Z1871,Z1871⟩,⟨(R (R Z2718 u100 100) u120 120),Z6986,(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩,⟨Z3620,(R Z7460 u64 64),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,Z7468,(R u1 Z9 1)⟩,⟨(R u117 Z1058 117),Z5203,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1888 53),(R Z6142 u74 74),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2725 53),Z6998,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3837,(R (R Z7642 u24 24) u64 64),(R u1 Z192 1)⟩,⟨Z1179,(R (R Z5398 u48 48) u112 112),Z1179,Z1179⟩,⟨Z2026,Z6409,Z2026,Z2026⟩,⟨(R u57 Z2917 57),(R (R (R Z7117 u24 24) u64 64) u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4300 u120 120),Z7782,(R u15 Z499 15)⟩,⟨(R (R Z1442 u91 91) u96 96),Z5585,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2234,(R Z6672 u64 64),Z2234,Z2234⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7232 u24 24),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4670 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5845 u48 48) u112 112),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z6883 u64 64),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3382,(R Z7356 u77 77),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R Z7501 u24 24),(R u65 Z29 65)⟩,⟨Z1101,(R Z5264 u120 120),Z1101,Z1101⟩,⟨Z1937,Z6202,Z1937,Z1937⟩,⟨(R u117 Z2747 117),(R Z7035 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3877,(R Z7663 u24 24),(R u78 Z268 78)⟩,⟨(R u121 Z1270 121),(R Z5425 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R Z6490 u24 24) u64 64),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z2942 121),(R (R Z7166 u64 64) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4393 u48 48) u112 112),Z7821,(R u4 Z563 4)⟩,⟨Z1495,Z5696,Z1495,Z1495⟩,⟨(R u106 Z2272 106),(R (R Z6747 u64 64) u74 74),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3205 u122 122),(R Z7256 u64 64),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z899,Z4732,Z899,Z899⟩,⟨Z1680,Z5867,Z1680,Z1680⟩,⟨Z2598,Z6911,Z2598,Z2598⟩,⟨Z3488,(R (R Z7396 u64 64) u77 77),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3741,Z7546,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1121,(R Z5315 u91 91),Z1121,Z1121⟩,⟨Z1972,(R Z6286 u77 77),Z1972,Z1972⟩,⟨(R u53 Z2763 53),(R (R Z7062 u74 74) u77 77),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4164 u48 48) u112 112),(R (R Z7686 u24 24) u64 64),(R Z333 u79 79)⟩,⟨Z1316,(R Z5486 u91 91),Z1316,Z1316⟩,⟨(R u121 Z2128 121),Z6542,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3011 57),Z7188,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z698 78),Z4506,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1531,(R Z5743 u120 120),Z1531,Z1531⟩,⟨(R Z2347 u77 77),Z6791,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3247,(R Z7289 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z956,(R (R Z5108 u48 48) u112 112),Z956,Z956⟩,⟨(R u106 Z1755 106),Z6002,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2649,Z6937,Z2649,Z2649⟩,⟨Z3540,Z7421,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3794,(R Z7604 u64 64),(R u68 Z160 68)⟩,⟨Z1158,Z5357,Z1158,Z1158⟩,⟨Z2003,Z6342,Z2003,Z2003⟩,⟨(R u53 Z2820 53),(R Z7093 u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4248,(R Z7722 u64 64),(R u68 Z378 68)⟩,⟨Z1367,(R (R Z5552 u48 48) u112 112),Z1367,Z1367⟩,⟨Z2212,(R Z6600 u64 64),Z2212,Z2212⟩,⟨(R Z3077 u64 64),Z7205,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4634 u120 120),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u32 Z1558 32),Z5816,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2413,Z6833,Z2413,Z2413⟩,⟨Z3325,(R Z7325 u77 77),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z5172 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1817,Z6074,Z1817,Z1817⟩,⟨Z2679,(R Z6973 u24 24),Z2679,Z2679⟩,⟨Z3591,Z7437,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R Z7473 u64 64),(R u1 Z14 1)⟩,⟨(R u117 Z1065 117),(R Z5210 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1907 117),(R Z6160 u74 74),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),Z7010,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3859,(R Z7646 u24 24),(R u65 Z213 65)⟩,⟨Z1211,(R (R Z5402 u48 48) u112 112),Z1211,Z1211⟩,⟨Z2030,Z6426,Z2030,Z2030⟩,⟨(R u57 Z2922 57),(R Z7126 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4314 u91 91),Z7789,(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1446 u96 96),(R (R Z5680 u48 48) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2238,(R Z6710 u64 64),Z2238,Z2238⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7236 u24 24),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4680 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z5849 u48 48) u112 112) u120 120),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6889 u24 24) u74 74),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3413,(R Z7365 u77 77),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R Z7505 u24 24),(R u65 Z33 65)⟩,⟨Z1105,Z5282,Z1105,Z1105⟩,⟨Z1948,(R Z6234 u77 77),Z1948,Z1948⟩,⟨(R u117 Z2751 117),(R Z7039 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z281,Z3881,(R Z7668 u24 24),Z281⟩,⟨(R Z1282 u91 91),(R Z5446 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2097 57),Z6498,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2947 57),(R Z7174 u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4398,(R Z7831 u64 64),(R u68 Z580 68)⟩,⟨(R Z1499 u77 77),(R (R Z5718 u48 48) u112 112),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2299,Z6753,Z2299,Z2299⟩,⟨(R Z3209 u122 122),(R Z7264 u64 64),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z911,Z5072,Z911,Z911⟩,⟨(R u65 Z1700 65),Z5914,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u122 122),(R (R Z6920 u24 24) u77 77),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3498,Z7400,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3756,(R Z7567 u24 24),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1125,(R Z5321 u91 91),Z1125,Z1125⟩,⟨Z1976,Z6298,Z1976,Z1976⟩,⟨(R u117 Z2787 117),(R (R Z7070 u24 24) u74 74),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4182,Z7694,(R u4 Z341 4)⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R (R Z5491 u48 48) u91 91) u112 112),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u106 Z2173 106),Z6554,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3015 57),Z7192,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 (R Z702 u77 77) 78),(R (R Z4526 u48 48) u112 112),(R u78 (R Z702 u77 77) 78),(R u78 (R Z702 u77 77) 78)⟩,⟨Z1535,(R (R Z5789 u48 48) u112 112),Z1535,Z1535⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6800,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3260,(R (R Z7295 u24 24) u77 77),Z3260,Z3260⟩⟩,⟨⟨(R Z968 u91 91),Z5130,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1787,(R Z6026 u64 64),Z1787,Z1787⟩,⟨Z2661,(R Z6945 u64 64),Z2661,Z2661⟩,⟨Z3566,(R Z7425 u24 24),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3801,(R Z7622 u64 64),(R u68 Z165 68)⟩,⟨Z1163,Z5368,Z1163,Z1163⟩,⟨Z2009,(R Z6354 u24 24),Z2009,Z2009⟩,⟨(R u117 Z2844 117),(R Z7101 u74 74),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4266,(R Z7732 u64 64),(R u1 Z389 1)⟩,⟨(R u32 Z1399 32),(R (R Z5559 u48 48) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2217,Z6622,Z2217,Z2217⟩,⟨Z3086,(R Z7214 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4654 u48 48) u112 112),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u32 Z1562 32),(R (R Z5820 u48 48) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u15 Z2417 15),Z6850,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3341,(R (R Z7334 u24 24) u77 77),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z5176 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1828 4),Z6094,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2694,(R Z6978 u24 24),Z2694,Z2694⟩,⟨Z3596,(R Z7443 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R Z7478 u64 64),(R u65 Z21 65)⟩,⟨Z1076,(R Z5219 u91 91),Z1076,Z1076⟩,⟨(R u117 Z1914 117),(R Z6170 u77 77),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2738 117),Z7019,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3863,(R Z7650 u24 24),(R Z249 u14 14)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5410,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2042,(R Z6453 u24 24),Z2042,Z2042⟩,⟨(R u57 Z2929 57),(R Z7135 u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z546,(R (R (R Z4343 u48 48) u91 91) u112 112),Z7797,Z546⟩,⟨Z1470,(R (R Z5687 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2242,(R Z6730 u64 64),Z2242,Z2242⟩,⟨Z3158,Z7240,Z3158,Z3158⟩⟩,⟨⟨Z882,(R Z4694 u120 120),Z882,Z882⟩,⟨(R u32 Z1618 32),Z5854,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6901 u77 77),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3420,(R Z7371 u77 77),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3729,(R (R Z7511 u24 24) u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1113,(R (R (R Z5294 u48 48) u112 112) u120 120),Z1113,Z1113⟩,⟨Z1962,(R Z6250 u77 77),Z1962,Z1962⟩,⟨(R u53 Z2755 53),(R Z7044 u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z304,Z3885,(R Z7675 u24 24),Z304⟩,⟨Z1300,(R (R (R Z5457 u48 48) u91 91) u112 112),Z1300,Z1300⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6526,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2953 57),(R Z7179 u77 77),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4416,(R Z7841 u64 64),(R u68 Z592 68)⟩,⟨(R u32 Z1504 32),Z5730,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2320,(R Z6764 u77 77),Z2320,Z2320⟩,⟨(R Z3234 u64 64),(R Z7277 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z916,Z5077,Z916,Z916⟩,⟨(R Z1734 u42 42),Z5970,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2623,(R Z6929 u77 77),Z2623,Z2623⟩,⟨Z3527,Z7405,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3778,(R Z7575 u24 24),(R u4 Z147 4)⟩,⟨Z1129,(R Z5326 u91 91),Z1129,Z1129⟩,⟨Z1982,Z6310,Z1982,Z1982⟩,⟨Z2806,(R Z7075 u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z361 68),Z4206,(R Z7704 u64 64),(R u68 Z361 68)⟩,⟨Z1346,(R Z5497 u91 91),Z1346,Z1346⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),(R Z6565 u64 64),(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R u121 Z3036 121),Z7196,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4540 u120 120),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u78 Z1545 78),(R (R Z5799 u48 48) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u78 Z2383 78),(R Z6821 u24 24),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7301 u77 77),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u4 Z978 4),Z5137,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1791,(R Z6038 u77 77),Z1791,Z1791⟩,⟨Z2667,Z6954,Z2667,Z2667⟩,⟨Z3574,(R Z7429 u24 24),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3826,(R Z7634 u24 24),(R u68 Z171 68)⟩,⟨Z1167,Z5385,Z1167,Z1167⟩,⟨Z2014,Z6370,Z2014,Z2014⟩,⟨(R u117 Z2848 117),(R (R Z7109 u24 24) u74 74),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4286 u48 48) u112 112),(R Z7747 u64 64),(R u65 Z428 65)⟩,⟨(R u32 Z1405 32),(R (R Z5567 u48 48) u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2222,Z6634,Z2222,Z2222⟩,⟨Z3096,Z7220,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z725 15),(R (R (R Z4659 u48 48) u112 112) u120 120),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u15 Z1567 15),Z5837,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2421 15),Z6863,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3355,(R (R Z7339 u24 24) u77 77),Z3355,Z3355⟩⟩,⟨⟨Z1023,Z5186,Z1023,Z1023⟩,⟨(R u4 Z1836 4),(R Z6110 u74 74),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2715 u100 100) u120 120),Z6982,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,⟨Z3616,Z7455,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R Z7485 u64 64),(R u65 Z25 65)⟩,⟨(R Z1097 u24 24),Z5234,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z1928,(R Z6186 u24 24),Z1928,Z1928⟩,⟨(R u117 Z2742 117),Z7025,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3873,(R Z7655 u24 24),(R u78 Z256 78)⟩,⟨(R u57 Z1239 57),(R Z5419 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2060,(R Z6466 u24 24),Z2060,Z2060⟩,⟨(R u121 Z2938 121),(R (R Z7151 u64 64) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4359 u91 91),Z7810,(R u4 Z555 4)⟩,⟨Z1474,(R (R Z5691 u48 48) u112 112),Z1474,Z1474⟩,⟨(R Z2266 u42 42),(R (R Z6736 u24 24) u74 74),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3182 u64 64),(R Z7247 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z890,(R Z4716 u120 120),Z890,Z890⟩,⟨(R (R u32 (R Z1632 u24 24) 32) u64 64),Z5860,(R (R u32 (R Z1632 u24 24) 32) u64 64),(R (R u32 (R Z1632 u24 24) 32) u64 64)⟩,⟨Z2581,Z6906,Z2581,Z2581⟩,⟨Z3430,(R (R Z7387 u64 64) u77 77),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3735,Z7523,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1117,Z5302,Z1117,Z1117⟩,⟨Z1967,(R Z6262 u77 77),Z1967,Z1967⟩,⟨(R u53 Z2759 53),(R (R Z7052 u64 64) u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4134,(R (R Z7681 u24 24) u64 64),(R Z328 u79 79)⟩,⟨Z1311,(R Z5476 u91 91),Z1311,Z1311⟩,⟨(R u121 Z2121 121),Z6534,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3001 57),(R Z7184 u77 77),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z624 u14 14),Z4490,(R Z7848 u64 64),(R Z624 u14 14)⟩,⟨(R u32 Z1511 32),(R (R Z5735 u48 48) u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2342,(R Z6781 u24 24),Z2342,Z2342⟩,⟨Z3243,(R Z7282 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z940,(R Z5090 u91 91),Z940,Z940⟩,⟨(R Z1738 u42 42),Z5989,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2645,Z6933,Z2645,Z2645⟩,⟨Z3534,Z7412,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3787,(R Z7587 u64 64),(R u4 Z155 4)⟩,⟨(R Z1154 u24 24),Z5338,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1995,Z6326,Z1995,Z1995⟩,⟨(R u53 Z2810 53),(R (R Z7083 u24 24) u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4234,Z7715,(R u68 Z371 68)⟩,⟨Z1363,Z5530,Z1363,Z1363⟩,⟨Z2196,Z6577,Z2196,Z2196⟩,⟨Z3072,Z7200,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z711 15),Z4614,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u32 Z1554 32),Z5806,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6825 u24 24),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R Z7308 u24 24) u77 77),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u4 Z990 4),(R Z5144 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1813 u100 100),(R Z6054 u24 24),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2672,Z6968,Z2672,Z2672⟩,⟨Z3581,(R (R Z7433 u24 24) u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3830,(R Z7638 u24 24),(R u1 Z180 1)⟩,⟨Z1175,Z5389,Z1175,Z1175⟩,⟨Z2022,Z6394,Z2022,Z2022⟩,⟨(R (R Z2884 u24 24) u64 64),(R (R Z7113 u24 24) u74 74),(R (R Z2884 u24 24) u64 64),(R (R Z2884 u24 24) u64 64)⟩⟩,⟨⟨(R Z464 u42 42),Z4291,(R Z7762 u64 64),(R Z464 u42 42)⟩,⟨Z1418,(R (R Z5571 u48 48) u112 112),Z1418,Z1418⟩,⟨Z2226,Z6658,Z2226,Z2226⟩,⟨(R Z3100 u122 122),(R Z7228 u24 24),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z4666 u48 48) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1571,(R (R Z5841 u48 48) u112 112),Z1571,Z1571⟩,⟨Z2444,(R Z6873 u64 64),Z2444,Z2444⟩,⟨Z3373,(R Z7343 u77 77),Z3373,Z3373⟩⟩,⟨⟨(R u53 Z1033 53),Z5197,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1874 53),(R Z6126 u74 74),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2721 53),Z6989,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3625,Z7461,Z3625,Z3625⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33465 ok33465)
