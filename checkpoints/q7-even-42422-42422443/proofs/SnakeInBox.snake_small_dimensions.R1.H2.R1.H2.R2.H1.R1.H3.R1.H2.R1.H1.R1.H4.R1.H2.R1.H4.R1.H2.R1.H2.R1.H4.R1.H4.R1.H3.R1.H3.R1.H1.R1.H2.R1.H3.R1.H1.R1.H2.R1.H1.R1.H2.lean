import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s23084 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954857684640038940) (lf 90117) (lf 90117)) (node (lf 11611234467) (lf 124809334849548) (lf 11611234467) (lf 11611234467)) (node (lf 135804653084887) (lf 1044916484390223892) (lf 135804653084887) (lf 135804653084887)) (lf 2089183)) (node (node (lf 1646761) (lf 102265185058846) (lf 1646761) (lf 1646761)) (node (lf 31339772698647) (lf 1022431475628900388) (lf 31339772698647) (lf 31339772698647)) (node (lf 123710025162911) (lf 118753161838618) (lf 123710025162911) (lf 123710025162911)) (lf 3244337)) (node (node (lf 83417800140907063963435012) (lf 123156980039726) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1035937878814244998) (lf 76969572253708) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 892971) (lf 127558247841824) (lf 892971) (lf 892971)) (lf 3424613)) (node (node (lf 14966579343) (lf 9298167921729048674362) (lf 14966579343) (lf 14966579343)) (node (lf 12322920481182758551622) (lf 999889286759481358) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 679987) (lf 8560262135479863541828) (lf 679987) (lf 679987)) (lf 11543085063))) (node (node (node (lf 1138823) (lf 5234933788) (lf 1138823) (lf 1138823)) (node (lf 90673421238057828838834188) (lf 124804502126612) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1777753) (lf 120956345597974) (lf 1777753) (lf 1777753)) (lf 3260681)) (node (node (lf 80999653353768227677749252) (lf 9298140884738121613342) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 68723570860085) (lf 127558583386160) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321437) (lf 120960775290906) (lf 15101321437) (lf 15101321437)) (lf 3195197)) (node (node (lf 118207768879251) (lf 954862082686828596) (lf 118207768879251) (lf 118207768879251)) (node (lf 14027399367) (lf 1044912086343483404) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 91263492030502) (lf 1859755) (lf 1859755)) (lf 3359091)) (node (node (lf 12013887651) (lf 1144030862041055310) (lf 12013887651) (lf 12013887651)) (node (lf 1008921229187940496) (lf 999913476015652878) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 9224480056518695862450) (lf 102263641899066))) (node (node (node (lf 1613957) (lf 14227767324) (lf 1613957) (lf 1613957)) (node (lf 11745452175) (lf 124809469149206) (lf 11745452175) (lf 11745452175)) (node (lf 1008925627905540248) (lf 122055857405974) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3293461)) (node (node (lf 96217938911371) (lf 837764093925867564) (lf 96217938911371) (lf 96217938911371)) (node (lf 2089119) (lf 1044959921273897028) (lf 2089119) (lf 2089119)) (node (lf 107598678076773038304280612) (lf 107756703318048) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490125)) (node (node (lf 3825475609) (lf 12482723894) (lf 3825475609) (lf 3825475609)) (node (lf 6107521035) (lf 990906276626694156) (lf 6107521035) (lf 6107521035)) (node (lf 16980484269) (lf 14898659376) (lf 16980484269) (lf 16980484269)) (lf 3383707)) (node (node (lf 56628540203047) (lf 139652204838996) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933972369429) (lf 738671705165398036) (lf 48933972369429) (lf 48933972369429)) (lf 7986798647) (lf 963886877550231636))) (node (node (node (lf 598041) (lf 6641602572536254922782) (lf 598041) (lf 598041)) (node (lf 12550824083) (lf 15234105376) (lf 12550824083) (lf 12550824083)) (node (lf 121510733455565) (lf 3758358554) (lf 121510733455565) (lf 121510733455565)) (lf 3277089)) (node (node (lf 5436219409) (lf 126455380754476) (lf 5436219409) (lf 5436219409)) (node (lf 117111747322053) (lf 127558584352872) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 127550328635424) (lf 1908841) (lf 1908841)) (lf 3293529)) (node (node (lf 33537051025421) (lf 112162668904506) (lf 33537051025421) (lf 33537051025421)) (node (lf 112713566560397) (lf 990874390923231246) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449944145) (lf 122058944577596) (lf 7449944145) (lf 7449944145)) (lf 783713205641134110)) (node (node (lf 3825541157) (lf 16912449636) (lf 3825541157) (lf 3825541157)) (node (lf 134704738771093) (lf 747678905762365460) (lf 134704738771093) (lf 134704738771093)) (lf 1711436586065756220) (lf 819207)))) (node (node (node (node (lf 286727) (lf 1135001672419213340) (lf 286727) (lf 286727)) (node (lf 12550758539) (lf 124804099424270) (lf 12550758539) (lf 12550758539)) (node (lf 135804250415255) (lf 999907978860085268) (lf 135804250415255) (lf 135804250415255)) (lf 17047716064)) (node (node (lf 1812045835) (lf 112160789856286) (lf 1812045835) (lf 1812045835)) (node (lf 1405154423445291032) (lf 124805710217254) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1144037465621479638) (lf 14764441626) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3424567)) (node (node (lf 99516071190675) (lf 98961281433652) (lf 99516071190675) (lf 99516071190675)) (node (lf 1646665) (lf 120955674509324) (lf 1646665) (lf 1646665)) (node (lf 811083) (lf 122056796930084) (lf 811083) (lf 811083)) (lf 3342697)) (node (node (lf 53328528793617) (lf 9372080998813587701818) (lf 53328528793617) (lf 53328528793617)) (node (lf 53331750412365) (lf 7969741115451901263886) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007251) (lf 999917877820325958) (lf 2007251) (lf 2007251)) (lf 11678031918))) (node (node (node (lf 1597579) (lf 138546787041308) (lf 1597579) (lf 1597579)) (node (lf 129753983303844) (lf 1022425976996937748) (lf 129753983303844) (lf 129753983303844)) (node (lf 53332287332377) (lf 82466593570838) (lf 53332287332377) (lf 53332287332377)) (lf 3244301)) (node (node (lf 95117487743115) (lf 126454441230366) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538661785629) (lf 124809065988152) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890961617) (lf 90163174998048) (lf 123709890961617) (lf 123709890961617)) (lf 3547567)) (node (node (lf 7895918115861830975622) (lf 1135006070466002996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14564270277) (lf 7969741114352389636108) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 936839987327369254) (lf 1941613) (lf 1941613)) (lf 3252619)) (node (node (lf 55528894341157) (lf 15033172046) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107619411) (lf 675621310113693716) (lf 6107619411) (lf 6107619411)) (lf 8389566517) (lf 1135009369739460666))) (node (node (node (lf 319495) (lf 1144031961552699420) (lf 319495) (lf 319495)) (node (lf 3288719405) (lf 15234105370) (lf 3288719405) (lf 3288719405)) (node (lf 1558312547387064346) (lf 936831191234347030) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3227927)) (node (node (lf 783713206245908614) (lf 9371783753541599313964) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4765294659) (lf 124809469542470) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 14898561056) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178833)) (node (node (lf 14563877015) (lf 639030) (lf 14563877015) (lf 14563877015)) (node (lf 14698504387) (lf 666610812324053006) (lf 14698504387) (lf 14698504387)) (node (lf 1040495) (lf 120960775290928) (lf 1040495) (lf 1040495)) (lf 3506559)) (node (node (lf 88859811120685952419553286) (lf 138552827412566) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12544182333624451366932) (lf 882786895388737556) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16577781975) (lf 14362386518))) (node (node (node (lf 1253511) (lf 7895981169550786134046) (lf 1253511) (lf 1253511)) (node (lf 33538930286613) (lf 124807857881120) (lf 33538930286613) (lf 33538930286613)) (node (lf 139103322218709) (lf 14764212250) (lf 139103322218709) (lf 139103322218709)) (lf 3227943)) (node (node (lf 1204243) (lf 98967723868206) (lf 1204243) (lf 1204243)) (node (lf 954875284410613892) (lf 666609712409772044) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047258185) (lf 1044942872669356064) (lf 7047258185) (lf 7047258185)) (lf 3440987)) (node (node (lf 33537050976269) (lf 1135009369000886330) (lf 33537050976269) (lf 33537050976269)) (node (lf 130306960662733) (lf 78069352316942) (lf 130306960662733) (lf 130306960662733)) (node (lf 1657385143260479568) (lf 122059749982268) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 954849991481524254)) (node (node (lf 7046897705) (lf 139654889193596) (lf 7046897705) (lf 7046897705)) (node (lf 8117540287063797563540) (lf 122055723188244) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16980549853) (lf 16912449541)))) (node (node (node (node (lf 548875) (lf 98961281417244) (lf 548875) (lf 548875)) (node (lf 24741897609229) (lf 124804099702798) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609976533143) (lf 990910675210141716) (lf 122609976533143) (lf 122609976533143)) (lf 3416479)) (node (node (lf 9597722763) (lf 10603839518) (lf 9597722763) (lf 9597722763)) (node (lf 11585104750433446281258) (lf 1044959919260631078) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1144036915530088606) (lf 972885277557686298) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3277113)) (node (node (lf 954846693886673028) (lf 8043618184630142189620) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7047028807) (lf 76969035431948) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 1044925280483213348) (lf 1958125) (lf 1958125)) (lf 3506539)) (node (node (lf 87046200935750735069642768) (lf 119860458373196) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436448785) (lf 122055320600590) (lf 5436448785) (lf 5436448785)) (node (lf 2023635) (lf 8560262142076933308496) (lf 2023635) (lf 2023635)) (lf 12080021511))) (node (node (node (lf 7158066364012550996100) (lf 1144016568389681180) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129753983254668) (lf 124809469132820) (lf 129753983254668) (lf 129753983254668)) (node (lf 12691792317210304249880) (lf 972859988789952534) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3211535)) (node (node (lf 918813498284261508) (lf 95669054717996) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11658617006051033448476) (lf 124807723647036) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1013431976714764496) (lf 972867685371379744) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162439)) (node (node (lf 1253401) (lf 117659824472116) (lf 1253401) (lf 1253401)) (node (lf 15638143177) (lf 120955674689548) (lf 15638143177) (lf 15638143177)) (node (lf 892973) (lf 4026990640) (lf 892973) (lf 892973)) (lf 3375485)) (node (node (lf 99517413531813) (lf 17046683726) (lf 99517413531813) (lf 99517413531813)) (node (lf 14295916739) (lf 81366008152084) (lf 14295916739) (lf 14295916739)) (lf 16980549845) (lf 13691297868))) (node (node (node (lf 1368199) (lf 1144034160575987740) (lf 1368199) (lf 1368199)) (node (lf 3959857203) (lf 124808529051674) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675210) (lf 1044917583901851670) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522845)) (node (node (lf 2214731791) (lf 1008900880974069804) (lf 2214731791) (lf 2214731791)) (node (lf 8338874188302428700867) (lf 122059750137936) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 118753161838624) (lf 135805324288167) (lf 135805324288167)) (lf 3424597)) (node (node (lf 50029859676187) (lf 14630469686) (lf 50029859676187) (lf 50029859676187)) (node (lf 12249124497688531386436) (lf 7969660050658608447502) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927727) (lf 14764441656) (lf 7449927727) (lf 7449927727)) (lf 116553869918215)) (node (node (lf 1035923583082487942) (lf 126458467762266) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121510599237843) (lf 120956211429396) (lf 121510599237843) (lf 121510599237843)) (lf 1007675) (lf 14630821978))) (node (node (node (lf 1253509) (lf 9371729702649489375262) (lf 1253509) (lf 1253509)) (node (lf 93091568025196665124454420) (lf 16846127136) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1135030266232520916) (lf 91263491948570) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3440941)) (node (node (lf 10134659219) (lf 8265060175009817395246) (lf 10134659219) (lf 10134659219)) (node (lf 47834057990211) (lf 990873291277369356) (lf 47834057990211) (lf 47834057990211)) (node (lf 15638249640) (lf 972891874627551264) (lf 15638249640) (lf 15638249640)) (lf 3318163)) (node (node (lf 18144022454287) (lf 9371900854828492554298) (lf 18144022454287) (lf 18144022454287)) (node (lf 130305886822541) (lf 1044913185855062030) (lf 130305886822541) (lf 130305886822541)) (node (lf 958563) (lf 127558113624124) (lf 958563) (lf 958563)) (lf 1035914784774340638)) (node (node (lf 127554691580068) (lf 124803965255692) (lf 127554691580068) (lf 127554691580068)) (node (lf 9003002018649834291348) (lf 120956211626004) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1720444884832141422) (lf 17046741118)))) (node (node (node (node (lf 1138821) (lf 12080021532) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 1022435872199081998) (lf 33538124849165) (lf 33538124849165)) (node (lf 9076798002144061571222) (lf 82465519779862) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3383707)) (node (node (lf 13624270987) (lf 8043744273325080887326) (lf 13624270987) (lf 13624270987)) (node (lf 11585104749883086422042) (lf 114355853721648) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 193520556769312) (lf 972891874627551258) (lf 193520556769312) (lf 193520556769312)) (lf 3440955)) (node (node (lf 47832447049751) (lf 9371783757939645825076) (lf 47832447049751) (lf 47832447049751)) (node (lf 5973352521) (lf 936825693675978764) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 122056797028388) (lf 1941675) (lf 1941675)) (lf 3408241)) (node (node (lf 2617548835) (lf 138552156323916) (lf 2617548835) (lf 2617548835)) (node (lf 1008921229187940496) (lf 122055320633358) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056371) (lf 1044956074325377112) (lf 2056371) (lf 2056371)) (lf 139647037456438))) (node (node (node (lf 565253) (lf 116553870327836) (lf 565253) (lf 565253)) (node (lf 26941189316623) (lf 1022408384944848918) (lf 26941189316623) (lf 26941189316623)) (node (lf 1008925627905638600) (lf 82467130572822) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3178773)) (node (node (lf 43433863667727) (lf 98967589650476) (lf 43433863667727) (lf 43433863667727)) (node (lf 1532063) (lf 16846127164) (lf 1532063) (lf 1532063)) (node (lf 1859779) (lf 936839987327189024) (lf 1859779) (lf 1859779)) (lf 3375437)) (node (node (lf 5972893719) (lf 12080414772) (lf 5972893719) (lf 5972893719)) (node (lf 6107537483) (lf 936825693676208140) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 108856349261872) (lf 8389501005) (lf 8389501005)) (lf 3473789)) (node (node (lf 810742502000967812) (lf 123159530176596) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14430134419) (lf 936830091722440724) (lf 14430134419) (lf 14430134419)) (lf 2023543) (lf 638983))) (node (node (node (lf 204807) (lf 15435874332) (lf 204807) (lf 204807)) (node (lf 12550840499) (lf 16846143514) (lf 12550840499) (lf 12550840499)) (node (lf 1126021967331868874) (lf 990910675344359446) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3522847)) (node (node (lf 3288473613) (lf 119858310889516) (lf 3288473613) (lf 3288473613)) (node (lf 97926090784102505085681668) (lf 124809469689944) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394278) (lf 114354578489376) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178841)) (node (node (lf 18143888236557) (lf 16912449590) (lf 18143888236557) (lf 18143888236557)) (node (lf 12249124496039062568972) (lf 675618012652552206) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718439) (lf 122060286918712) (lf 17114718439) (lf 17114718439)) (lf 229383)) (node (node (lf 3288670247) (lf 126458870415456) (lf 3288670247) (lf 3288670247)) (node (lf 134705007239381) (lf 7231862348601457147924) (lf 134705007239381) (lf 134705007239381)) (lf 2056379) (lf 15033475168))) (node (node (node (lf 1384593) (lf 10603642910) (lf 1384593) (lf 1384593)) (node (lf 134152566751380) (lf 124805575999524) (lf 134152566751380) (lf 134152566751380)) (node (lf 123710025195735) (lf 118753161773082) (lf 123710025195735) (lf 123710025195735)) (lf 3457327)) (node (node (lf 14161207443) (lf 1135002771931119662) (lf 14161207443) (lf 14161207443)) (node (lf 98531217821732469624815622) (lf 7969669056758351577100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638003880) (lf 120960775290912) (lf 15638003880) (lf 15638003880)) (lf 3514795)) (node (node (lf 1288047087694561294) (lf 119859250413626) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 8707800064226900869260) (lf 936826793187606542) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 8560181070686570725444) (lf 974931) (lf 974931)) (lf 1134993976576671774)) (node (node (lf 3959808043) (lf 124803965485068) (lf 3959808043) (lf 3959808043)) (node (lf 12618104419557713788950) (lf 936830091722719252) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1720444884832141422) (lf 1008893184392282140))))) (node (node (node (node (node (lf 548869) (lf 981879282806915100) (lf 548869) (lf 548869)) (node (lf 12550774955) (lf 124809469067276) (lf 12550774955) (lf 12550774955)) (node (lf 122610110881943) (lf 7305793440084505690132) (lf 122610110881943) (lf 122610110881943)) (lf 2089213)) (node (node (lf 7379454317793767374980) (lf 9297996769550045495326) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11437233557518980268054) (lf 1022435873675477028) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 140202699612375) (lf 14898626586) (lf 140202699612375) (lf 140202699612375)) (lf 3260721)) (node (node (lf 83418980732527781374738436) (lf 11677761582) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8486466154191170060422) (lf 76969840689164) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 90163711967268) (lf 909411) (lf 909411)) (lf 3457381)) (node (node (lf 122056462221454) (lf 12483067962) (lf 122056462221454) (lf 122056462221454)) (node (lf 100949364581849158054887438) (lf 747675607495917582) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 111830139851395718072385586) (lf 999913479773749318) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 11543830572))) (node (node (node (lf 1204359) (lf 117653515976732) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 1022407285298987028) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348821) (lf 122055857225750) (lf 53332287348821) (lf 53332287348821)) (lf 3293449)) (node (node (lf 81000833945388945089052676) (lf 9371927861033094037534) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33539064438813) (lf 15234203704) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025179345) (lf 122060286918682) (lf 123710025179345) (lf 123710025179345)) (lf 3244349)) (node (node (lf 118208171548823) (lf 981883680853704756) (lf 118208171548823) (lf 118208171548823)) (node (lf 14564270279) (lf 7231862344203410636812) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 1044926379994775590) (lf 2056363) (lf 2056363)) (lf 3391859)) (node (node (lf 1351717) (lf 981902372551442510) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 999917874062229518) (lf 1728595) (lf 1728595)) (lf 2007157) (lf 12482723845))) (node (node (node (lf 1105927) (lf 1135023662652096540) (lf 1105927) (lf 1105927)) (node (lf 11745419407) (lf 1044959918186889238) (lf 11745419407) (lf 11745419407)) (node (lf 1008925627771322520) (lf 972859988790149142) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3326229)) (node (node (lf 6420178585566483398790) (lf 8264979109117012951084) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 17114292383) (lf 1022431477910601798) (lf 17114292383) (lf 17114292383)) (node (lf 107598678076771388835266596) (lf 114354578391072) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408207)) (node (node (lf 5972959257) (lf 1135009369000722486) (lf 5972959257) (lf 5972959257)) (node (lf 13758980291) (lf 999913475881435148) (lf 13758980291) (lf 13758980291)) (node (lf 15906480301) (lf 127550328635440) (lf 15906480301) (lf 15906480301)) (lf 3408255)) (node (node (lf 88858040197222780681601030) (lf 119861129461846) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933972254741) (lf 81367081943060) (lf 48933972254741) (lf 48933972254741)) (lf 7986667575) (lf 14228168788))) (node (node (node (lf 598057) (lf 6862963501421172195358) (lf 598057) (lf 598057)) (node (lf 837768498751226002) (lf 15234170912) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 139103053766869) (lf 4026794010) (lf 139103053766869) (lf 139103053766869)) (lf 3195173)) (node (node (lf 9731956877) (lf 138550008840236) (lf 9731956877) (lf 9731956877)) (node (lf 7822338331541218279556) (lf 639588115048153100) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274597) (lf 891820483057057824) (lf 7047274597) (lf 7047274597)) (lf 3342681)) (node (node (lf 18143888187405) (lf 963872580610670650) (lf 18143888187405) (lf 18143888187405)) (node (lf 121509793849485) (lf 999881590177972238) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315726417) (lf 122059078811708) (lf 7315726417) (lf 7315726417)) (lf 837756401169678366)) (node (node (lf 7046766629) (lf 17046683748) (lf 7046766629) (lf 7046766629)) (node (lf 121510330671253) (lf 990883187419037716) (lf 121510330671253) (lf 121510330671253)) (lf 1711436586065690684) (lf 15435874309)))) (node (node (node (node (lf 548871) (lf 1144008871808172060) (lf 548871) (lf 548871)) (node (lf 6862972516324592599178) (lf 124804099473422) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 122609976631495) (lf 990906277163565076) (lf 122609976631495) (lf 122609976631495)) (lf 3195139)) (node (node (lf 2885787659) (lf 9298077834343338311710) (lf 2885787659) (lf 2885787659)) (node (lf 1405154423445192728) (lf 1022425978204897318) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1008928926708973726) (lf 14898659354) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3178809)) (node (node (lf 117110136283283) (lf 1008905279020384308) (lf 117110136283283) (lf 117110136283283)) (node (lf 4899528773) (lf 122055186137100) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 1044925280483147812) (lf 811051) (lf 811051)) (lf 3359083)) (node (node (lf 53328528777241) (lf 13690847308) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436465229) (lf 78069352497166) (lf 5436465229) (lf 5436465229)) (node (lf 2007219) (lf 122060556255302) (lf 2007219) (lf 2007219)) (lf 1144009971924451374))) (node (node (node (lf 1335443) (lf 139646432886812) (lf 1335443) (lf 1335443)) (node (lf 1062944631225090188) (lf 1022431474555158548) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103971162662587912732344344) (lf 82467130441750) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3260685)) (node (node (lf 112711552835723) (lf 138549069316126) (lf 112711552835723) (lf 112711552835723)) (node (lf 68723570810925) (lf 15235514424) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101305049) (lf 90163711868960) (lf 15101305049) (lf 15101305049)) (lf 3195205)) (node (node (lf 963853893275631750) (lf 1144013269854961716) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 15638012101) (lf 76969840869388) (lf 15638012101) (lf 15638012101)) (node (lf 893029) (lf 972868784883204134) (lf 893029) (lf 893029)) (lf 3449251)) (node (node (lf 88253503491431971867082756) (lf 819278) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5839151123) (lf 675621311724306452) (lf 5839151123) (lf 5839151123)) (lf 7852564565) (lf 1144016568994218042))) (node (node (node (lf 581639) (lf 1008926169741606940) (lf 581639) (lf 581639)) (node (lf 11215841098488869093392) (lf 15234170906) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1558312547386998810) (lf 972859988790181910) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3277079)) (node (node (lf 783713206178758790) (lf 112161729380396) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 13356277955) (lf 1044959921408114758) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 127550328537120) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260753)) (node (node (lf 14563877013) (lf 14227767350) (lf 14563877013) (lf 14563877013)) (node (lf 14698504331) (lf 666610814203101198) (lf 14698504331) (lf 14698504331)) (node (lf 909391) (lf 14899970096) (lf 909391) (lf 909391)) (lf 3539327)) (node (node (lf 783718705347707014) (lf 139652339056726) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12544308436063486623764) (lf 891794094777696276) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1024123) (lf 14362402902))) (node (node (node (lf 1384583) (lf 94568603549726) (lf 1384583) (lf 1384583)) (node (lf 31339638464533) (lf 124808529051680) (lf 31339638464533) (lf 31339638464533)) (node (lf 139103322218701) (lf 14898429978) (lf 139103322218701) (lf 139103322218701)) (lf 3260711)) (node (node (lf 1543675923) (lf 11677384750) (lf 1543675923) (lf 1543675923)) (node (lf 954875284611965060) (lf 666609712812425228) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047258153) (lf 936857579513495584) (lf 7047258153) (lf 7047258153)) (lf 3473755)) (node (node (lf 10477894764999764770828) (lf 954865382295502906) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 121510062301325) (lf 936826793187557390) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657385143260479536) (lf 120960775290940) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 963857190736281630)) (node (node (lf 11342766245) (lf 1022398488668962828) (lf 11342766245) (lf 11342766245)) (node (lf 9003002018649834406036) (lf 81367887446036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16980484317) (lf 16912523388)))) (node (node (node (node (lf 286739) (lf 1008905279020367900) (lf 286739) (lf 286739)) (node (lf 33538393350181) (lf 1022425976594284558) (lf 33538393350181) (lf 33538393350181)) (node (lf 135804116066455) (lf 999917874464882708) (lf 135804116066455) (lf 135804116066455)) (lf 3449251)) (node (node (lf 11476770955) (lf 1134993975838097438) (lf 11476770955) (lf 11476770955)) (node (lf 11585104750433446281242) (lf 15234170928) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1843297) (lf 936857579513495578) (lf 1843297) (lf 1843297)) (lf 3309881)) (node (node (lf 954862087049461892) (lf 8264979113515059462196) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 5436416069) (lf 76969572302860) (lf 5436416069) (lf 5436416069)) (node (lf 1941731) (lf 936838887815741476) (lf 1941731) (lf 1941731)) (lf 3539307)) (node (node (lf 10625756950164884652056) (lf 123158993305676) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 6510223433) (lf 936826793187835918) (lf 6510223433) (lf 6510223433)) (node (lf 2023603) (lf 122060556337232) (lf 2023603) (lf 2023603)) (lf 12080701492))) (node (node (node (lf 106501) (lf 13690830876) (lf 106501) (lf 106501)) (node (lf 1433647) (lf 1044959918052671508) (lf 1433647) (lf 1433647)) (node (lf 123709622509781) (lf 120956345647126) (lf 123709622509781) (lf 123709622509781)) (lf 3244303)) (node (node (lf 918828891447050372) (lf 6862999537914772619308) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11658900734477227950108) (lf 124808529051708) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 827491) (lf 91262686642208) (lf 827491) (lf 827491)) (lf 3227975)) (node (node (lf 1677910037) (lf 119858847760436) (lf 1677910037) (lf 1677910037)) (node (lf 8560262142083443769540) (lf 122055186317324) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501029) (lf 14764408880) (lf 8389501029) (lf 8389501029)) (lf 3391869)) (node (node (lf 6641602578041397330052) (lf 117661971955796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295916691) (lf 738671705165348884) (lf 14295916691) (lf 14295916691)) (lf 16980549813) (lf 13690830855))) (node (node (node (lf 1630343) (lf 15033171996) (lf 1630343) (lf 1630343)) (node (lf 3557187619) (lf 124809065988122) (lf 3557187619) (lf 3557187619)) (node (lf 1126021967399051474) (lf 999907978994302998) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3359007)) (node (node (lf 3288473615) (lf 11543363628) (lf 3288473615) (lf 3288473615)) (node (lf 1613893) (lf 124809469624400) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 14898626592) (lf 128108608413863) (lf 128108608413863)) (lf 3490133)) (node (node (lf 50031738724379) (lf 15033172022) (lf 50031738724379) (lf 50031738724379)) (node (lf 12248998395249496195084) (lf 990873291411587086) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523735119) (lf 14898659384) (lf 8523735119) (lf 8523735119)) (lf 123151744991239)) (node (node (lf 1035923583015338118) (lf 138553095848026) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311307530437) (lf 122055723057172) (lf 119311307530437) (lf 119311307530437)) (lf 2072827) (lf 14630469639))) (node (node (node (lf 1384581) (lf 98966650126366) (lf 1384581) (lf 1384581)) (node (lf 134702322458773) (lf 15235530784) (lf 134702322458773) (lf 134702322458773)) (node (lf 1135030266232520908) (lf 936839987327189018) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3457325)) (node (node (lf 12013707411) (lf 112161863598126) (lf 12013707411) (lf 12013707411)) (node (lf 56630687948871) (lf 999880490532110348) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108541313192) (lf 120960238354464) (lf 128108541313192) (lf 128108541313192)) (lf 3375457)) (node (node (lf 18144022421519) (lf 8043744288718243676218) (lf 18144022421519) (lf 18144022421519)) (node (lf 130306960629901) (lf 747675606019473422) (lf 130306960629901) (lf 130306960629901)) (node (lf 958547) (lf 127558247841852) (lf 958547) (lf 958547)) (lf 10603446277)) (node (node (lf 1400875) (lf 1022407284762116108) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 1044916484390191124) (lf 1761367) (lf 1761367)) (lf 1720444884832141422) (lf 17046757502)))) (node (node (node (node (lf 1204357) (lf 1135006070465789980) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 124809334865934) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9076770979996205891734) (lf 82466593521686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178761)) (node (node (lf 909820592747806859) (lf 117658348077086) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 137451504287914) (lf 124808529051696) (lf 137451504287914) (lf 137451504287914)) (node (lf 193520556703776) (lf 120960238354458) (lf 193520556703776) (lf 193520556703776)) (lf 3473723)) (node (node (lf 84022336846697872777953286) (lf 918833285265195060) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7047094345) (lf 972854491231813644) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 1044925280483246116) (lf 1958091) (lf 1958091)) (lf 3457393)) (node (node (lf 11208532131) (lf 139651667968076) (lf 11208532131) (lf 11208532131)) (node (lf 114912656949392) (lf 999906878945787918) (lf 114912656949392) (lf 114912656949392)) (node (lf 1859795) (lf 127558248792168) (lf 1859795) (lf 1859795)) (lf 102263641718842))) (node (node (node (lf 1155205) (lf 639004) (lf 1155205) (lf 1155205)) (node (lf 11142328842871013457958) (lf 1022425977131155478) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8265118743802991411352) (lf 82467399008278) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3195157)) (node (node (lf 81604190059559036492267526) (lf 9297969755648862617644) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 2089147) (lf 15235530812) (lf 2089147) (lf 2089147)) (node (lf 1859747) (lf 972868784883023904) (lf 1859747) (lf 1859747)) (lf 3391821)) (node (node (lf 2214797333) (lf 138550545711156) (lf 2214797333) (lf 2214797333)) (node (lf 5302214723) (lf 972854491232043020) (lf 5302214723) (lf 5302214723)) (node (lf 8389500973) (lf 114354578489392) (lf 8389500973) (lf 8389500973)) (lf 3506557)) (node (node (lf 810742502202318980) (lf 14227898452) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14698569923) (lf 120956211380244) (lf 14698569923) (lf 14698569923)) (lf 8523800679) (lf 1105998))) (node (node (node (lf 335889) (lf 16912449564) (lf 335889) (lf 335889)) (node (lf 12148170915) (lf 127558583386138) (lf 12148170915) (lf 12148170915)) (node (lf 123709890978005) (lf 122060555862038) (lf 123709890978005) (lf 123709890978005)) (lf 3178785)) (node (node (lf 5435957261) (lf 123156845821996) (lf 5435957261) (lf 5435957261)) (node (lf 97926681079912863791333380) (lf 1044959922616074328) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8781695141208057757862) (lf 118753161871392) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3211609)) (node (node (lf 33537319477275) (lf 17046683702) (lf 33537319477275) (lf 33537319477275)) (node (lf 12249124497688531337228) (lf 675618013457858574) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040911023) (lf 936856480001851452) (lf 16040911023) (lf 16040911023)) (lf 1105948)) (node (node (lf 3825541159) (lf 138553498501216) (lf 3825541159) (lf 3825541159)) (node (lf 121510599237781) (lf 7674584206371291693076) (lf 121510599237781) (lf 121510599237781)) (lf 2072701) (lf 15033491552))) (node (node (node (lf 1646737) (lf 7527109338470707314718) (lf 1646737) (lf 1646737)) (node (lf 1098977826827436180) (lf 124805576065060) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 140202833862875) (lf 14898561050) (lf 140202833862875) (lf 140202833862875)) (lf 3506479)) (node (node (lf 945853788350218387) (lf 116559910174766) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 127008023060679) (lf 999881590043754508) (lf 127008023060679) (lf 127008023060679)) (node (lf 909421) (lf 1044953867785797664) (lf 909421) (lf 909421)) (lf 3539297)) (node (node (lf 10671546511) (lf 9298140900131284402234) (lf 10671546511) (lf 10671546511)) (node (lf 8707854109071898132620) (lf 120955808776206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 7969930296323065118788) (lf 974899) (lf 974899)) (lf 1144001175697211422)) (node (node (lf 3959775267) (lf 1022425976460066828) (lf 3959775267) (lf 3959775267)) (node (lf 122610110882003) (lf 972858889278554132) (lf 122610110882003) (lf 122610110882003)) (lf 17114783967) (lf 10603446300))))) (node (node (node (node (node (lf 90119) (lf 1008900880973791260) (lf 90119) (lf 90119)) (node (lf 11611234443) (lf 1044959917515800588) (lf 11611234443) (lf 11611234443)) (node (lf 135804250415303) (lf 7969876226739257507860) (lf 135804250415303) (lf 135804250415303)) (lf 2089185)) (node (node (lf 1138699) (lf 9371783745845017919518) (lf 1138699) (lf 1138699)) (node (lf 11437512780695877238806) (lf 124809469263908) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245099679) (lf 114354578489370) (lf 122610245099679) (lf 122610245099679)) (lf 3309873)) (node (node (lf 83418980840614172431630340) (lf 138550143057966) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1035945575462789254) (lf 936825693675929612) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909387) (lf 90163980402724) (lf 909387) (lf 909387)) (lf 3424615)) (node (node (lf 53328528793629) (lf 138550948364346) (lf 53328528793629) (lf 53328528793629)) (node (lf 12322920481182758551566) (lf 7305658328797149446158) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023669) (lf 8560226107782356140102) (lf 2023669) (lf 2023669)) (lf 1135001673023848492))) (node (node (node (lf 1204363) (lf 119852807667740) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 124804502323220) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287348761) (lf 738672804677025814) (lf 53332287348761) (lf 53332287348761)) (lf 3326217)) (node (node (lf 81000834017446539126980612) (lf 123155906297886) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 68723570860077) (lf 124807857881144) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321433) (lf 14899970074) (lf 15101321433) (lf 15101321433)) (lf 3277117)) (node (node (lf 118208171532435) (lf 1008905279020580916) (lf 118208171532435) (lf 118208171532435)) (node (lf 15638012103) (lf 7969732107153134878732) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 120957419585574) (lf 1663147) (lf 1663147)) (lf 3424627)) (node (node (lf 29140078338083) (lf 14362001486) (lf 29140078338083) (lf 29140078338083)) (node (lf 5839167571) (lf 122060555796494) (lf 5839167571) (lf 5839167571)) (lf 8389566565) (lf 12483338298))) (node (node (node (lf 122887) (lf 1144030862041055260) (lf 122887) (lf 122887)) (node (lf 131403384938639) (lf 15233974298) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794139) (lf 122055857471510) (lf 1794139) (lf 1794139)) (lf 3162391)) (node (node (lf 711647915559436422) (lf 102266124582956) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 17114194079) (lf 1022435875957178438) (lf 17114194079) (lf 17114194079)) (node (lf 1892455) (lf 118753161773088) (lf 1892455) (lf 1892455)) (lf 3457359)) (node (node (lf 5973155865) (lf 13690830902) (lf 5973155865) (lf 5973155865)) (node (lf 14698520779) (lf 122060555780108) (lf 14698520779) (lf 14698520779)) (node (lf 1957999) (lf 122059749982256) (lf 1957999) (lf 1957999)) (lf 3441023)) (node (node (lf 88859811084653856798556166) (lf 14362116182) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327403610133) (lf 81367618813972) (lf 64327403610133) (lf 64327403610133)) (lf 17114783975) (lf 1135023663390621780))) (node (node (node (lf 79791760605869320014184452) (lf 7527046288075924013086) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1482805) (lf 15234203680) (lf 1482805) (lf 1482805)) (node (lf 139103053766861) (lf 114354578259994) (lf 139103053766861) (lf 139103053766861)) (lf 3309861)) (node (node (lf 14026940559) (lf 139649520484396) (lf 14026940559) (lf 14026940559)) (node (lf 918844288368394372) (lf 639588116121894924) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274569) (lf 936856480001851424) (lf 7047274569) (lf 7047274569)) (lf 3359067)) (node (node (lf 33537319477269) (lf 1008908577555464250) (lf 33537319477269) (lf 33537319477269)) (node (lf 121510062301381) (lf 78067473268750) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315529777) (lf 972891874627551292) (lf 7315529777) (lf 7315529777)) (lf 918821194462494750)) (node (node (lf 3825606697) (lf 138553901154406) (lf 3825606697) (lf 3825606697)) (node (lf 134705007206549) (lf 81367887380500) (lf 134705007206549) (lf 134705007206549)) (lf 14020088513050675347516) (lf 15436128358)))) (node (node (node (node (lf 155659) (lf 11677319196) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 1022408384407977998) (lf 1417261) (lf 1417261)) (node (lf 118211661586583) (lf 999913476418306068) (lf 118211661586583) (lf 118211661586583)) (lf 3227907)) (node (node (lf 1812062219) (lf 963857187447881758) (lf 1812062219) (lf 1812062219)) (node (lf 1405154423310975000) (lf 936839988602601510) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9371954918371161194654) (lf 127550328635418) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3211577)) (node (node (lf 117110136316053) (lf 12080037940) (lf 117110136316053) (lf 117110136316053)) (node (lf 5436416071) (lf 738667307118886924) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 936838887815708708) (lf 614443) (lf 614443)) (lf 3391851)) (node (node (lf 53328528777233) (lf 116561923440716) (lf 53328528777233) (lf 53328528777233)) (node (lf 6510223439) (lf 936826793187737614) (lf 6510223439) (lf 6510223439)) (node (lf 2056439) (lf 990910679236673616) (lf 2056439) (lf 2056439)) (lf 12080021509))) (node (node (node (lf 1597587) (lf 1008908577555300380) (lf 1597587) (lf 1597587)) (node (lf 129753983303820) (lf 1022435872601735188) (lf 129753983303820) (lf 129753983303820)) (node (lf 12691760790363645214744) (lf 82467398877206) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3293453)) (node (node (lf 112711552868493) (lf 139648580960286) (lf 112711552868493) (lf 112711552868493)) (node (lf 68723570810909) (lf 15235530808) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101305041) (lf 90163980304416) (lf 15101305041) (lf 15101305041)) (lf 3260741)) (node (node (lf 963857191877664902) (lf 116560312827956) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 14564335817) (lf 936825693676109836) (lf 14564335817) (lf 14564335817)) (node (lf 1024109) (lf 120957419618342) (lf 1024109) (lf 1024109)) (lf 3187075)) (node (node (lf 88255274414891845003001860) (lf 15435874382) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430150867) (lf 675621311992741908) (lf 14430150867) (lf 14430150867)) (lf 7852564533) (lf 112159246368844))) (node (node (node (lf 1171591) (lf 14630469660) (lf 1171591) (lf 1171591)) (node (lf 1466419) (lf 15234203674) (lf 1466419) (lf 1466419)) (node (lf 12765696388194831515674) (lf 120956345876502) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293463)) (node (node (lf 1187857) (lf 9298077842039919706156) (lf 1187857) (lf 1187857)) (node (lf 13624729795) (lf 1022435876628267088) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 4026990624) (lf 131407277777095) (lf 131407277777095)) (lf 3342673)) (node (node (lf 118757524684948) (lf 981902372551442486) (lf 118757524684948) (lf 118757524684948)) (node (lf 1679437) (lf 7231790287708884205582) (lf 1679437) (lf 1679437)) (node (lf 909359) (lf 114354578489400) (lf 909359) (lf 909359)) (lf 86870478536709)) (node (node (lf 8486285992611741450374) (lf 123159932829786) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12544308434414017740820) (lf 936830091722489876) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1040507) (lf 1135024762902249558))) (node (node (node (lf 1646727) (lf 9297933719155262193694) (lf 1646727) (lf 1646727)) (node (lf 33538661720085) (lf 124809065988128) (lf 33538661720085) (lf 33538661720085)) (node (lf 139103053717709) (lf 127550328406042) (lf 139103053717709) (lf 139103053717709)) (lf 3309863)) (node (node (lf 1812111379) (lf 102266258800686) (lf 1812111379) (lf 1812111379)) (node (lf 1630279) (lf 666609714691473420) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 120959567183904) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490139)) (node (node (lf 1302559) (lf 116560715481146) (lf 1302559) (lf 1302559)) (node (lf 130306155323533) (lf 120955808727054) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385143260282928) (lf 122060286918716) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 981871589245796382)) (node (node (lf 15637749927) (lf 1022399588180606988) (lf 15637749927) (lf 15637749927)) (node (lf 9002984002601856041108) (lf 936830091722686484) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1139548161054703836) (lf 16912449543)))) (node (node (node (node (lf 548899) (lf 98962757812252) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 936826794463068174) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061571270) (lf 122060555845652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3514795)) (node (node (lf 13624254603) (lf 1144001175227056158) (lf 13624254603) (lf 13624254603)) (node (lf 11585104750433446215706) (lf 15234203696) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 53332287299617) (lf 120959567183898) (lf 53332287299617) (lf 53332287299617)) (lf 3359035)) (node (node (lf 954862087250813060) (lf 102266661453876) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 5973286981) (lf 76969840738316) (lf 5973286981) (lf 5973286981)) (node (lf 2056429) (lf 972867685371576356) (lf 2056429) (lf 2056429)) (lf 3285391)) (node (node (lf 10625756950164884619280) (lf 13691027532) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 101553310987325458780586000) (lf 972855590743670798) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 1044956073788506192) (lf 2056419) (lf 2056419)) (lf 1089590))) (node (node (node (lf 172037) (lf 1135019264605519900) (lf 172037) (lf 172037)) (node (lf 26941189349415) (lf 124804636295190) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311441764553) (lf 122055857274902) (lf 119311441764553) (lf 119311441764553)) (lf 3260687)) (node (node (lf 918828891648401540) (lf 7527082324569524437036) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11658900734476825231388) (lf 124809065988156) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 843875) (lf 91263223513120) (lf 843875) (lf 843875)) (lf 3260743)) (node (node (lf 2214797335) (lf 123157382692916) (lf 2214797335) (lf 2214797335)) (node (lf 1663051) (lf 76969840934924) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 127550328602672) (lf 7315693645) (lf 7315693645)) (lf 3416479)) (node (node (lf 774711505958748292) (lf 9371909876321398472788) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14698602707) (lf 81367081893908) (lf 14698602707) (lf 14698602707)) (lf 16443416757) (lf 638981))) (node (node (node (lf 57349) (lf 1135030259721961500) (lf 57349) (lf 57349)) (node (lf 3557187603) (lf 15235514394) (lf 3557187603) (lf 3557187603)) (node (lf 1126021967399051466) (lf 990906277297782806) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3408159)) (node (node (lf 5435957263) (lf 116559775957036) (lf 5435957263) (lf 5435957263)) (node (lf 55531042054213) (lf 1044959922079203408) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 107756703416352) (lf 131407143297191) (lf 131407143297191)) (lf 3408215)) (node (node (lf 50031738740763) (lf 819254) (lf 50031738740763) (lf 50031738740763)) (node (lf 100344827885064449117683724) (lf 999880490666328078) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735087) (lf 127550328635448) (lf 8523735087) (lf 8523735087)) (lf 229381)) (node (node (lf 1384489) (lf 139652607492186) (lf 1384489) (lf 1384489)) (node (lf 119311307530389) (lf 1044916484389994516) (lf 119311307530389) (lf 119311307530389)) (lf 2089211) (lf 14630838362))) (node (node (node (lf 1646725) (lf 9297969747952281223198) (lf 1646725) (lf 1646725)) (node (lf 99517749035156) (lf 127558583386144) (lf 99517749035156) (lf 99517749035156)) (node (lf 1135028616763703500) (lf 4026925082) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3522861)) (node (node (lf 14161191059) (lf 1008901980485697582) (lf 14161191059) (lf 14161191059)) (node (lf 98530627489893313900199942) (lf 675616911664529420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108541313192) (lf 122059749982240) (lf 128108541313192) (lf 128108541313192)) (lf 3408225)) (node (node (lf 17044242358287) (lf 117660227125306) (lf 17044242358287) (lf 17044242358287)) (node (lf 8707854109071898132676) (lf 78068547059726) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958515) (lf 7674737355146901635140) (lf 958515) (lf 958515)) (lf 10603446279)) (node (node (lf 3154485291) (lf 124803965386764) (lf 3154485291) (lf 3154485291)) (node (lf 48934106488855) (lf 882786895388966932) (lf 48934106488855) (lf 48934106488855)) (lf 210015244730486) (lf 1144052852877934716)))) (node (node (node (node (lf 1335429) (lf 1144013269854748700) (lf 1335429) (lf 1335429)) (node (lf 90673421184014633310388236) (lf 1044959917650018318) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 9076798002144061472918) (lf 82467398828054) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211529)) (node (node (lf 1155085) (lf 8265123216608507674654) (lf 1155085) (lf 1155085)) (node (lf 33539064504365) (lf 114357464334384) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025212121) (lf 122059749982234) (lf 123710025212121) (lf 123710025212121)) (lf 3506491)) (node (node (lf 84023517438318590189256710) (lf 8265060178308352278580) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7047159881) (lf 120955674558476) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 7674728330355460833316) (lf 1958059) (lf 1958059)) (lf 3482023)) (node (node (lf 11476967587) (lf 14227767374) (lf 11476967587) (lf 11476967587)) (node (lf 123159329734800) (lf 7969885230639977381902) (lf 123159329734800) (lf 123159329734800)) (lf 1859763) (lf 954865384644313146))) (node (node (node (lf 1220741) (lf 138546787237916) (lf 1220741) (lf 1220741)) (node (lf 11142328842871013457934) (lf 1022435872735952918) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1008925627905638552) (lf 936831191234248726) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3227925)) (node (node (lf 81605370651179753903570950) (lf 11543167020) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1433759) (lf 127558583386172) (lf 1433759) (lf 1433759)) (node (lf 57731139018789) (lf 3758489632) (lf 57731139018789) (lf 57731139018789)) (lf 3440973)) (node (node (lf 3825410069) (lf 139650057355316) (lf 3825410069) (lf 3825410069)) (node (lf 6107553867) (lf 120955674787852) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 118753161871408) (lf 7315497005) (lf 7315497005)) (lf 3539325)) (node (node (lf 1368103) (lf 126458065109076) (lf 1368103) (lf 1368103)) (node (lf 14698569875) (lf 122055723008020) (lf 14698569875) (lf 14698569875)) (lf 8523800663) (lf 138547525812302))) (node (node (node (lf 598033) (lf 17046683676) (lf 598033) (lf 598033)) (node (lf 12148170899) (lf 124805575901216) (lf 12148170899) (lf 12148170899)) (node (lf 123709890977997) (lf 1044957169407819798) (lf 123709890977997) (lf 123709890977997)) (lf 3211553)) (node (node (lf 3288604689) (lf 9298167914032467279916) (lf 3288604689) (lf 3288604689)) (node (lf 97926681115941660810297348) (lf 15235530972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076843046387410583718) (lf 14764441632) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227993)) (node (node (lf 15944730714125) (lf 918836583800078394) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912724082829) (lf 7305586271203111387150) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718383) (lf 972885277557686332) (lf 17114718383) (lf 17114718383)) (lf 139646432673799)) (node (node (lf 7046766631) (lf 139653010145376) (lf 7046766631) (lf 7046766631)) (node (lf 134704738771141) (lf 990882087907393556) (lf 134704738771141) (lf 134704738771141)) (lf 1711436586065756268) (lf 819205))) (node (node (node (lf 1384601) (lf 7896044219945569435678) (lf 1384601) (lf 1384601)) (node (lf 1098977826827436180) (lf 124805576097828) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025195679) (lf 4026990618) (lf 123710025195679) (lf 123710025195679)) (lf 3522863)) (node (node (lf 1220629) (lf 117659421818926) (lf 1220629) (lf 1220629)) (node (lf 127008023044291) (lf 76967961640972) (lf 127008023044291) (lf 127008023044291)) (node (lf 893027) (lf 14899970080) (lf 893027) (lf 893027)) (lf 3375461)) (node (node (lf 122606218043535) (lf 9371927876426256826426) (lf 122606218043535) (lf 122606218043535)) (node (lf 8707854109071898083468) (lf 122055320403982) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 999913479639531588) (lf 811091) (lf 811091)) (lf 1144001175831429150)) (node (node (lf 3959775243) (lf 1022431474018287628) (lf 3959775243) (lf 3959775243)) (node (lf 119311441748119) (lf 120956211658772) (lf 119311441748119) (lf 119311441748119)) (lf 2089207) (lf 1144001175226662940))))) (node (node (node (node (node (lf 155655) (lf 11543085084) (lf 155655) (lf 155655)) (node (lf 12550758563) (lf 1022399588314824718) (lf 12550758563) (lf 12550758563)) (node (lf 119311441649815) (lf 990900779605344276) (lf 119311441649815) (lf 119311441649815)) (lf 2072801)) (node (node (lf 1006739467) (lf 918821190637289502) (lf 1006739467) (lf 1006739467)) (node (lf 11511025036863824265240) (lf 1044959919126413348) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140202699612319) (lf 118753161871386) (lf 140202699612319) (lf 140202699612319)) (lf 3424565)) (node (node (lf 83418980840616371656237060) (lf 139649654702126) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1035945575395639430) (lf 972854491231764492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 909355) (lf 972867685371478052) (lf 909355) (lf 909355)) (lf 3457383)) (node (node (lf 53328528793625) (lf 139650460008506) (lf 53328528793625) (lf 53328528793625)) (node (lf 12322920481182758518798) (lf 7674593210272011567118) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2007267) (lf 990910678565584966) (lf 2007267) (lf 2007267)) (lf 963865986829303854))) (node (node (node (lf 1335435) (lf 442396) (lf 1335435) (lf 1335435)) (node (lf 95119165653132) (lf 124804502355988) (lf 95119165653132) (lf 95119165653132)) (node (lf 53332287332425) (lf 747680004065984534) (lf 53332287332425) (lf 53332287332425)) (lf 3195149)) (node (node (lf 81000834017453136398098436) (lf 10604019742) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 68723570860061) (lf 124808529051704) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321425) (lf 127558247841818) (lf 15101321425) (lf 15101321425)) (lf 3350935)) (node (node (lf 711652314142883974) (lf 12080234548) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14027399365) (lf 999889286625263628) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 1044926379994841126) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3506547)) (node (node (lf 29140078370853) (lf 14630469710) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107603027) (lf 1044957168870948878) (lf 6107603027) (lf 6107603027)) (lf 8389566549) (lf 12483354682))) (node (node (node (lf 188423) (lf 14362001436) (lf 188423) (lf 188423)) (node (lf 16040452239) (lf 124805575901210) (lf 16040452239) (lf 16040452239)) (node (lf 1558312547387064394) (lf 882787994900594710) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3211543)) (node (node (lf 783705509597364358) (lf 9297996777246626889772) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 139650460401822) (lf 124809335324742) (lf 139650460401822) (lf 139650460401822)) (node (lf 57731273252903) (lf 14764343328) (lf 57731273252903) (lf 57731273252903)) (lf 3490127)) (node (node (lf 10268893333) (lf 117653516173366) (lf 10268893333) (lf 10268893333)) (node (lf 13758980235) (lf 1044956069225103372) (lf 13758980235) (lf 13758980235)) (node (lf 909415) (lf 1044949469739221040) (lf 909415) (lf 909415)) (lf 3473791)) (node (node (lf 88859811120682653817520134) (lf 126458199326806) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12544308436063486623812) (lf 81367887249428) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 17114783959) (lf 14362001413))) (node (node (node (lf 1187975) (lf 7822194193255813709854) (lf 1187975) (lf 1187975)) (node (lf 33538930286629) (lf 124807723647008) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709890928845) (lf 118753161642010) (lf 123709890928845) (lf 123709890928845)) (lf 3162407)) (node (node (lf 14026940557) (lf 9372080991117006307372) (lf 14026940557) (lf 14026940557)) (node (lf 954873085387358340) (lf 7674485122781442850828) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274537) (lf 972885277557686304) (lf 7047274537) (lf 7047274537)) (lf 3391835)) (node (node (lf 33537319477261) (lf 12482887738) (lf 33537319477261) (lf 33537319477261)) (node (lf 114912724033677) (lf 78068547010574) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047094321) (lf 120960238354492) (lf 7047094321) (lf 7047094321)) (lf 86870478929950)) (node (node (lf 7046832169) (lf 139653412798566) (lf 7046832169) (lf 7046832169)) (node (lf 9003002018649834406084) (lf 120956211560468) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980549869) (lf 15435874311)))) (node (node (node (node (lf 286731) (lf 837768490630152220) (lf 286731) (lf 286731)) (node (lf 26941055131661) (lf 124804099604494) (lf 26941055131661) (lf 26941055131661)) (node (lf 135804653068487) (lf 8560226080294565445652) (lf 135804653068487) (lf 135804653068487)) (lf 3293443)) (node (node (lf 2885902347) (lf 981871586225799198) (lf 2885902347) (lf 2885902347)) (node (lf 1531963) (lf 124809335062566) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479582) (lf 936856480001851418) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3227961)) (node (node (lf 810731505810817156) (lf 837768491972378676) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 5973286983) (lf 747674506507845644) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133264657432618) (lf 120957285367844) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457387)) (node (node (lf 10625473221738958618640) (lf 117661435084876) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 6510223437) (lf 120955808972814) (lf 6510223437) (lf 6510223437)) (node (lf 2023651) (lf 999917878491414608) (lf 2023651) (lf 2023651)) (lf 12080685108))) (node (node (node (lf 1597603) (lf 12482723868) (lf 1597603) (lf 1597603)) (node (lf 1062944631225090188) (lf 124809334915092) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12691792317210438467608) (lf 936831191234117654) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3162383)) (node (node (lf 774698310208405636) (lf 9372080983420424912926) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 68723570745373) (lf 127558583386168) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101272273) (lf 936838887815544864) (lf 15101272273) (lf 15101272273)) (lf 3342661)) (node (node (lf 963857191810515078) (lf 9371900851529957670964) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15638077641) (lf 972854491231944716) (lf 15638077641) (lf 15638077641)) (node (lf 893005) (lf 999913477626265638) (lf 893005) (lf 893005)) (lf 3219847)) (node (node (lf 99517413499043) (lf 16912449614) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698586323) (lf 7674521155976508391444) (lf 14698586323) (lf 14698586323)) (lf 7852433461) (lf 13690830853))) (node (node (node (lf 1237127) (lf 1135026961187029020) (lf 1237127) (lf 1237127)) (node (lf 3691421747) (lf 124807723647002) (lf 3691421747) (lf 3691421747)) (node (lf 12765696388194831515674) (lf 122055857504278) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3375389)) (node (node (lf 1140973581) (lf 981879282807193644) (lf 1140973581) (lf 1140973581)) (node (lf 14161600707) (lf 124809335406672) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 114354578456608) (lf 135805324288199) (lf 135805324288199)) (lf 3391829)) (node (node (lf 32437673631771) (lf 14362001462) (lf 32437673631771) (lf 32437673631771)) (node (lf 44535388872717) (lf 7674512145478718750734) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 118753161871416) (lf 8523735143) (lf 8523735143)) (lf 9060139013)) (node (node (lf 1035920284480454790) (lf 14630551642) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12544308436063486509076) (lf 972858889278324756) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1007707) (lf 14630469637))) (node (node (node (lf 1187973) (lf 95668115193886) (lf 1187973) (lf 1187973)) (node (lf 93091568025198314593337380) (lf 15235514400) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008927827197329612) (lf 91263223513114) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3326247)) (node (node (lf 1812127763) (lf 918829986730311726) (lf 1812127763) (lf 1812127763)) (node (lf 47834058006599) (lf 7674512144379207122956) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638249672) (lf 1044943972181000224) (lf 15638249672) (lf 15638249672)) (lf 3539291)) (node (node (lf 18144022454295) (lf 9298113878533520130106) (lf 18144022454295) (lf 18144022454295)) (node (lf 121509793800333) (lf 122055320354830) (lf 121509793800333) (lf 121509793800333)) (node (lf 974965) (lf 14899970108) (lf 974965) (lf 974965)) (lf 86870479110174)) (node (node (lf 15637749925) (lf 124803965206540) (lf 15637749925) (lf 15637749925)) (node (lf 9003002017000365523092) (lf 972858889278521364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2089087) (lf 17046683653)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035926877187244060) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350157) (lf 1022431474152505358) (lf 33538393350157) (lf 33538393350157)) (node (lf 8191327264458147414166) (lf 1044957169273602068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3547567)) (node (node (lf 11476787339) (lf 116558836432926) (lf 11476787339) (lf 11476787339)) (node (lf 94905178115550791936065562) (lf 16844816432) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 193520556769360) (lf 122059078811674) (lf 193520556769360) (lf 193520556769360)) (lf 3391803)) (node (node (lf 1237015) (lf 9297996781644673400884) (lf 1237015) (lf 1237015)) (node (lf 7047028805) (lf 891789696731185164) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 120957285400612) (lf 1941707) (lf 1941707)) (lf 3375473)) (node (node (lf 10625756950164750401552) (lf 126457528238156) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 123159329734856) (lf 120955809005582) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056403) (lf 122060556402776) (lf 2056403) (lf 2056403)) (lf 442375))) (node (node (node (lf 303109) (lf 1144026463994478620) (lf 303109) (lf 303109)) (node (lf 26941189349391) (lf 124804636344342) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709622493385) (lf 1044917583901622294) (lf 123709622493385) (lf 123709622493385)) (lf 3326223)) (node (node (lf 1171471) (lf 8264952087519248678956) (lf 1171471) (lf 1171471)) (node (lf 1532079) (lf 15235514428) (lf 1532079) (lf 1532079)) (node (lf 1892579) (lf 91263491948576) (lf 1892579) (lf 1892579)) (lf 3342663)) (node (node (lf 3825410071) (lf 9298167918430513791028) (lf 3825410071) (lf 3825410071)) (node (lf 5302231115) (lf 972854491232010252) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 107756703416368) (lf 7315693613) (lf 7315693613)) (lf 3441021)) (node (node (lf 810740302977712260) (lf 119860995244116) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14430134467) (lf 81367887200276) (lf 14430134467) (lf 14430134467)) (lf 138554908508340) (lf 1089614))) (node (node (node (lf 139271) (lf 819228) (lf 139271) (lf 139271)) (node (lf 3959873587) (lf 16846127130) (lf 3959873587) (lf 3959873587)) (node (lf 1126020867820241098) (lf 999913476552523798) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3490079)) (node (node (lf 2214731789) (lf 117659287601196) (lf 2214731789) (lf 2214731789)) (node (lf 55531042086981) (lf 124809335472216) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394310) (lf 108856349261856) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424599)) (node (node (lf 18143888236565) (lf 15435874358) (lf 18143888236565) (lf 18143888236565)) (node (lf 12249124497688531386380) (lf 6124994650483552600078) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449731119) (lf 122059749982264) (lf 7449731119) (lf 7449731119)) (lf 1089564)) (node (node (lf 2751782949) (lf 15033204832) (lf 2751782949) (lf 2751782949)) (node (lf 121510599237829) (lf 738671706776043540) (lf 121510599237829) (lf 121510599237829)) (lf 2056411) (lf 1135026961925505114))) (node (node (node (lf 1253521) (lf 9371756724247253647390) (lf 1253521) (lf 1253521)) (node (lf 134152566751396) (lf 1022408385884373028) (lf 134152566751396) (lf 134152566751396)) (node (lf 1135030266232471756) (lf 114354578391066) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3359023)) (node (node (lf 12013723795) (lf 11677581358) (lf 12013723795) (lf 12013723795)) (node (lf 98531217785703672605851654) (lf 675616912067182604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541313192) (lf 1044949469739221024) (lf 128108541313192) (lf 128108541313192)) (lf 3490145)) (node (node (lf 1288047087694594062) (lf 8265123232001670463546) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 8117504253868195217548) (lf 78069352366094) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974947) (lf 999907982081310788) (lf 974947) (lf 974947)) (lf 10604306462)) (node (node (lf 3959791659) (lf 124803965452300) (lf 3959791659) (lf 3959791659)) (node (lf 12618104419557713788998) (lf 891794094777925652) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 210015244730478) (lf 963857187447488540)))) (node (node (node (node (lf 1597573) (lf 112155286749212) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 124804502077460) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 9076798001593970114710) (lf 936831191234068502) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227913)) (node (node (lf 42334217805837) (lf 119857371365406) (lf 42334217805837) (lf 42334217805837)) (node (lf 33539064504349) (lf 15235514416) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025212113) (lf 1044949469739221018) (lf 123710025212113) (lf 123710025212113)) (lf 3522875)) (node (node (lf 87421443301523) (lf 112162266251316) (lf 87421443301523) (lf 87421443301523)) (node (lf 13490512069) (lf 122055186186252) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 91263223595046) (lf 1859787) (lf 1859787)) (lf 3539313)) (node (node (lf 12013838499) (lf 1135023662652096590) (lf 12013838499) (lf 12013838499)) (node (lf 123159329702032) (lf 990906276760911886) (lf 123159329702032) (lf 123159329702032)) (lf 1728691) (lf 963872583899070522))) (node (node (node (lf 1351813) (lf 139646433083420) (lf 1351813) (lf 1351813)) (node (lf 11142328842320922066958) (lf 124809334931478) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 977398781112287384) (lf 120956345778198) (lf 977398781112287384) (lf 977398781112287384)) (lf 3277077)) (node (node (lf 81605370723245044590043142) (lf 1135001672419295276) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 2089135) (lf 1022431477776384068) (lf 2089135) (lf 2089135)) (node (lf 107598678076773038304280644) (lf 4026925088) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457357)) (node (node (lf 5972893717) (lf 9372080995515052818484) (lf 5972893717) (lf 5972893717)) (node (lf 6107521091) (lf 122055186415628) (lf 6107521091) (lf 6107521091)) (node (lf 16980484301) (lf 14764441648) (lf 16980484301) (lf 16980484301)) (lf 3359103)) (node (node (lf 30239724216359) (lf 138552693194836) (lf 30239724216359) (lf 30239724216359)) (node (lf 1744981) (lf 1044916484389945364) (lf 1744981) (lf 1744981)) (lf 8523800631) (lf 139647037456462))) (node (node (node (lf 335897) (lf 1144052852273938460) (lf 335897) (lf 335897)) (node (lf 12550824099) (lf 124805710135328) (lf 12550824099) (lf 12550824099)) (node (lf 139103322218715) (lf 3221487642) (lf 139103322218715) (lf 139103322218715)) (lf 3244321)) (node (node (lf 5436088337) (lf 11543543852) (lf 5436088337) (lf 5436088337)) (node (lf 117111747289283) (lf 127558584336488) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 14898659360) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277145)) (node (node (lf 33537051025429) (lf 8265060181606887161914) (lf 33537051025429) (lf 33537051025429)) (node (lf 121509793849541) (lf 7969669057857863204878) (lf 121509793849541) (lf 121509793849541)) (node (lf 139654017630382) (lf 120959432949820) (lf 139654017630382) (lf 139654017630382)) (lf 774706006386376734)) (node (node (lf 3288670245) (lf 15435874404) (lf 3288670245) (lf 3288670245)) (node (lf 119311307415701) (lf 8560027921910960783380) (lf 119311307415701) (lf 119311307415701)) (lf 14020088513050675347516) (lf 1089636))) (node (node (node (lf 1646745) (lf 8264979101420431556638) (lf 1646745) (lf 1646745)) (node (lf 134152566636692) (lf 1022425978070679588) (lf 134152566636692) (lf 134152566636692)) (node (lf 140202833862871) (lf 114354578456602) (lf 140202833862871) (lf 140202833862871)) (lf 3211569)) (node (node (lf 46732801187861) (lf 119858445107246) (lf 46732801187861) (lf 46732801187861)) (node (lf 963880284776317062) (lf 76969035382796) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 893003) (lf 127558113624096) (lf 893003) (lf 893003)) (lf 3391845)) (node (node (lf 14966579351) (lf 123157785346106) (lf 14966579351) (lf 14966579351)) (node (lf 44535523106831) (lf 1044913185855111182) (lf 44535523106831) (lf 44535523106831)) (node (lf 811059) (lf 8560226106682844512324) (lf 811059) (lf 811059)) (lf 11543814188)) (node (node (lf 11745468587) (lf 1022435872064864268) (lf 11745468587) (lf 11745468587)) (node (lf 122610110881991) (lf 122055723286548) (lf 122610110881991) (lf 122610110881991)) (lf 2089199) (lf 810742494416699420))))))
set_option maxRecDepth 524288 in
private def p23084 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c308870d0f2624ea386cda30aaa17342fb87430c221c34373861912660ae443985d91b5e369449683a71cf936be294853f0a82247c45c8939067207d4259850e9b4715542e685f70e861844373861912660ae44398da3127639f41d3892d08da247c6d788189b4715542e685f70e86184430c8933057221cc3c9ce251bb1186615c88730aaa17343c9878f0536368c49d85f70e7e186437987310a5a17742d3892d08b6118449a88191cdb247c0c28e6c9b471e3c3c9829b057221cc22f8465126a206448f81850aaa173473785f69b3f0d141d7846108ad0a6e2ec8d9f0536368c12f82611c853a163308e838c4201926cfc5d90a4a081c1048d9e9d03197c347c7290d1d1b8637086938de21a4a73ece25089139962198e649cef134c27a4e0d8a923832731c70f0a1d36862ec8e768f1b169c496443d887a39e43c689331cfa24ec21e85cd1b42116c22e892d123e169c29c85dd0e62186439f8e629b431e3449985d908aa114c2928da09cff18443994e7d887a176422f845508a6145c2c485ec9cf70e2c2b6478d90321e340a882b910e5388e2e783390a72388a73cc605127938362e786f71c1a38ea732c3ad08311e362e7843d0f1a24ec37b8605127a38ec29685491c1b1b942f886190ade3832730c7410dc938ee2e7844b0892141471d4dd98b9e1b9c3998e608f1b181c21ece6510320ae44398dd9126605442e78935030a1e34301893d0a9217dc39f87430c32184437986e7093611241c783a70879376615c8873126a20640c2878d0f1e3994232891f1bb239e445c80b3013e2c7a6ecc5d9069637647344e798bb21e4c3c78e731cef167c12f826100620d2422c4e758c0624f2739c2031ce3176414d4e6f8e7e18643798e6d89360e244934e6b8b9a17da734c5d904120a6a733c6f50935399615c8873126a20640c28cfc9cc717d448647918aa617da3c6c9351276172c15c88730f221e3415d893d121a17d439f86190de620640c28cc91cc6334a2fac5bf0be91bde2e5873f0e86186430887310dce398230ac6150ded398e0f2849b0932038418c81451bff01946ff828c9cc3112c22484ff0ae6177272fc93d1cbb243472dc5490bf139662a989269caf0cf449343f988460fe272ac603127510f6496846d123d10e621c807f087910761d883b30061105e20e8591082d394e2aa85f89ca317342dd854f0be5393e25b84bb03991c2e30c870b0a1d1bb630a86ec9c9b14e4725c5cd1c8e1774724c7310c321b9439f8dca9c8f0cf42a985cd0ade15cc2f8839d088d391639a86e69c870d2c1a480309c830d1c1a180309c7f17c41cec39d0dcd38f62a082288e0b1c143a24e3b8af217c271cc4b9097600c271bc53f0bc624ea71ac3b5090a1162719c5bd0be138c639c8e2f8e3a1afa716c6191c371cfc70d85f09c5714c41c58337013e0d5a714cda70e2d19de2988e1d0ad619dc3a087169c4f150c6f64e2582a22062711c7430c221b9c39f86190e6217742b984469c4315242f84e1f9c0e1cfa33ec5a51271185e30b867c8e0b1cac3824e1d83ea092411d4dad9b5a143a70dc5bf1219386628786eb0e3a1c3a70bc5010a1a15b411b83849c2b07e412b82989c2714b4708c5cb0bb9383e49e85f18b9a17c2706c7310bb9382e0c288189c131b94703c7410e6119e638e86789c0b19e438e87469c07032c064802500ee04a2700c1cb0ab6073a145c28b00ca37fe34886218e2a18826fec2cb060109fe01f81eb033606da13ac2750b1609fa6fdc63b0e5e19726fcc3b508a537de06b818e9beb03d407985a09be7164c2cf841487f70fec20085a099f737cc67d831b19e137ce18e831919ed37c60cd81b49bdf09e42da82e699df12e41724ce994d20c345354ce399c633bc1858ce899c70c4418b8ce29bdb176410185269bd707fc2a183450a4d102e207840b0b4137a6190839e9b77014c19280828e4312dc2ea85c50b411af605780b10a8608a2057c03b015d198e39786628d6307ac028819b039d1a5e39686b08cab1a5c39a86548bcb172c34a869d0c32185439886ed0892112c2b984ff0bc919c605c81768c2706a415486128bf317342df85f88a1719c42f287310c321a5439082910a16160a338c4fd0a02160c14887250e561a62309c2d70b56027c25984c30e02184c33886bd1b7614341ac4de780ee10ea1fbc3a508460fda6f2c3b50bae11641a483009bc71d0434a4de18b9a095c2df82991b7e17ca6efcdc5092d37763a086f2873b18443a14397872e01ec1ce4ddb87120cdc1ab4dd98b3e11621ddc3bb08b1375e1c4849a9bab173434b869d0c2218543a186ed0be214142254dbb8a7a36ea6e9c541045909f612c827c9ba302740d1822e9b9f108c24b4dcd8bae0d1422b4dcb8b9a154c19e85f10af2111a6e4c5d30a7e0d142f6858908ad36be0a88dae9b8f055414c4dc59b4e1bca6e1c5a90a760aac2ef4dc18b9a17d42fb856f09f6177a6dfc7431b7b1cd434b4dbb813e08826dcc251052136de1c484969b6b0cac27b4db38b9a1b9437386190c221cc43a185dd09f617c26d8c15503f211242c082988d9318bc39686c89b5f0ce42254dad8e6a1c326d5c257052d36a62e783a7088d369e3a0873e9b4b16c42f64da388ae36862cf829a9b3f115c1ddc3bb077a00c26cec46308a113c60fc81f7116113be277808109e1) (q (ReplayFast.packedGroup 6 0x1240e44103806a040a37cc5d11b550bde02582f685f3012c17c42f580960bd235dc7350d751b3e39a86ce8d971cd437f46538e82194a356c7150d5919ae38a866a8c571c5431546838e2a1a0a31ac7150c691ad638a86ca8d671c5435a460d8e521832334c7290cd1192639486488c7b1ca431e46a98e521aca33ac6a90ce9196635486588ca31aa432846d38df21b4a360c6f90d81195e37c86568de31c7473146d18e3a1c6a343c72b0d0d1abe39586d08d4f1a9c35746e38d4e1c22366c6a70dc51ade35386cc8d571a9c35b46858de21a12336c6f10cd9199637886648c171cbc30546a18e5e1aaa333c72f0d41189639686668b071c9c2c1450f8e26143a311c7110a1d019631280648c3b188c032461b8c3a0192307c61b00c9005e30780168c1b183400b460b8c16005a117c2d70a6a16ac1ac809d045e068c261469f8d3e1aa43a585f08dcf055414985810b9a0a54286857b0a0e17c43a187350dce11323c8c5cd0f210a662e882988527174414942978ba20a5a2f1c5cb0bc5112e2e7844a888f173c22344498b9e1122226c5cf0899130625984c0898712cc26146138a7a184a72fc0531cbd39660268e588e7f013c39f4e0180a238026d2c5d31b4937f60298dfc9c7b080c71e4e8f8aa638ca71ac5d71c6937e62eb8df89be307ac6f841cb80a2072a0e6c0510399073e02881ce83a701440e9430380a60c0a183c053060d0c06029830085ff014c17f430580a60c120e8c05103a106d601f81b488ab175c22a44538bae114a22cc5d708b111462eb845088af175c22b45298bae14a26e4c4651b9102ce01d80b2816300ec05842d189720b42089c03d0225044601e8110821f00f408740c7809a031a065c04d0195137e25b84de8253013c094412b809e04aa097c04f025d04b6027812c8193013406440c3809a030a062c04d018902d601d80b4824f013c0934115807a045226ec4b709b9136e25b84da89b312dc26c44d7896e135a0d9c03f036506ee01f81ba836f00fc0db41b9807e06e2172c04105c90b8e02082e285d3010417442e780820b9a6e1c5cb1b8517b62e985ec9cdf01347374d9f8bae367a386c5d70e19393e0288e4e99df01046774e8d8186025c04c85269d170c0c25c82cf0b413a262908209040e16841dbc3b7077200c2743c5210a3e026c71c4e7d9a4234c41408c3a9cdf039472c4e5f859a0c0272cc0990189302629b81a904350e2619b838907092f2e1d683ec96932f345a4837f17951e4e6068b5506fe30222a8cc69186605d45bd44cb896a15442e084ca8e671e4c39944cb8382132a703c5cb1c0d0a2e09e828a8bbf172c2ef46738e3a19ca72bc33d1b5136e60ae8a448bc3172c2f04c6f83f236e25f0cc6f17c2055c65a4e3787521122703c5df0d2b381c34a46c58e3a1b12716cb03162a05746314b0382ae058c58142918ba207e41484e1b83ae2a426cecd9d00c9383e0328d9d014d377601e804107da108424b47038e3a1c0a264c54f0991187e394861f00c91b1e03286c703551c06380872b0e6d1bf60ca86fd085d1b6636c86458e5a1912391c7350e46160a6ecc1910dcb1b9432446db8db618ee397863a9b3b189c30e4d5f8cbe065a486c0eb02391cfe0a481268d131cac34447258b5a1c3e39587250b051b7639486dc8e0f196c317c72d0c5d1bf636e86e58e52197a313c72f0c4d1b5e140828a8d8f198c30e46218862177603286210dbd113e6d485a709fe17721f8c2950c22113a1f4c3e90b120fc235fc185093519f6130825f1c81184634f86a90ddd17d62e885f48bef126c6ee86e4850b170c14245e78e561b5a294c3af1b39145637c86c6887b1aa434f43a38e3a1c1a175c3a3127a17dc48a85cd0a52145439f87410e6210f428a873f0e821cc449c84b30e8e1c7438783a3127a152417589330bee24542e685290672143c0fb88b90a8219f449d45158746397a21ec91f0a8614fc71b88b9054a24ea175c3a3127a14a428b8515087a14fc2a085eb0bce22e42a482eb075e367470d87410d721c5c48f8927066e0e2c1ab83510ada0b4c10b83e71ace12941cb42eb874624f421e85411172152449c853f123e17ac294892d05ae16ac1758607126a0e3c71684b30dfa1ae4261821906b50bae49c891f125a0b5c3c78d5f05d60c9c6ec8d66887b0e8c49e85f7122a14a428b8515127619f439c871d0d7e243445c85431272182448f8549087a24c41da847908a2116c40c892d054e0b5c308850d06a237661c58926921b0e8c49e85f7122a19f43988741054a07dc6ec86958e7e1a542f9c5cd121a17ca6ecc3a31cb224f2308c7310e821a541d1893d0bee24542e68611121b15ec14846118e7e0e8c707443d8e621d0439f83a31c6624f21d1ce551bb224cc308843d122a37644998e25121a174412b8e5707460ed41d78931125a170c2d3850a9caf145c28a84589c77378c3984e25854e2062705c2571bb717441484dd9887a2454301893b0cfa1cc43a086e51cae376233ec5d10a5219f26eccdaf058221ca6d7c5d102aa112a33ec67d0bb9368e379849a8f271cd437a461188f624d4493838d0a52172c2438873127216942ee87330c221bd4705849a887b180421e470d8a3e166c22b428582320a1237bc6f71c7517de2fb82b711d1186629e809f1bb517de30c8933057221cc2aa85cd0bee) (ReplayFast.packedGroup 6 0x3f36500815914a93dce0738f729f83187c7e04fcb8d0a092a7e4c0e707313f1e5318a5d04d62882520cac915b20fd45204fc587b63caa7e1c33d0895104e19284128bbb17742154e7781e2043a209c1ed1ced103620684130b413f0632f81949f7f03c40a3812a9d3f137c74f84d691df0e3c1c688ee9f7b2cfc68c82151a813eee1a2845d08a936862cf8da0840f1494103820907753c3e25b85c91e1d3ee61f6836f07d53c3e1d68f0e9d5f3abc2f84fb79c2238246d54def871a0cf42a5852d1c221ce4398873b0d8a398430a83851bde112a7dac02b0395368622c834b1b413ece2e484149abf187c6af4fb188da36927d7c4631b493eb61a28e349f5711e46e34fa98c5202827d3c0d904960284313867e9f4b17c42838dda9f470bcc74787470d8a0e027d0cdab0dda3e7e39d85e29f3b1524297838f0ad13e6e0fb8dda9d77167c7c08ebb1ce13e662c982769f2f14b42f14f958b2639c27c9c52d1c22169448146cb8d961c6238fc6750e3d3e4615385e2897f138c25f4f8f9b4e17c27c6c5a90542177a7c5ce290be13e261c784969f0f38a42b44f858b4e3842382c02b004a048438246ab81a205c40c7463781f203dc2d0437d8d5618da1bbc37d0a2e0dda7c1c37306c6149a7c0c25f040e39c2321c30b0592040c32182d8899f035c019813b020e18fc3158e83000a028a202c4cf080a0c0a7bfc0d70066011c075861b0c763df60b181029ef703b40ab81029ef30f0c16482d89eef13dc7bac07d08813dce1b583a09ee3046c00981c29d1b0d1474646a78a863c02321c6a70c853dbe0408079073d3db6188861e9ed7145c29282289ed315041b6c5b30bd90d761ae836d0a4d0f760f08037008e04dc74143d387a60f742d04f67895e11027b2c0eb020518b60cf81b684e707bc0158df504e606da052c1eb0395018631480a480bb018402e806303561994320862d1ec7040400680a09ebf018402e800f00263d7a7b0c4cf09e93d7e0508f1902053d7620882fe9eb701f427c4f59895e0e627abc2cb05cd3d561ed81109ea70e7c7a8c07708813d3e1ee82e68be7024407180c48aef17442bb86f10d361d1c2f945778aee15fc7a6c5f11e9736fc6ed4f498332071c26284f49e8f275c21189ba9e8b16ac2d6892c9e8713ec2f84f418b9e17344ea4f3f8af6376a79ec0d301a2330a79dc08d01793ce606f80d516e92f6601a8039006e2f625a6c03500722d3279bc31915a9394649e85af13811c161db8418899316ec728870509911d0618f87409e6b06640d54f33946609b45434f318bd216c417383749e5f39ac6e2cdc509353cb629d85e29e57052c08a4f298b1639c2793ce1f0bc53c961308e709e47108c07f83a507953c862aa85f09e3f0abc78ec5a71d253c6e21184988c2f14d430b4f198c5618fa1acc33906b13c5e74186df08593c5629c85e29e2715e428284469e2307d411e4f0f8b6a1682786c07702213c2e19884f89e1306a42d684c08e2b0a8438a4f078aaa39aa38ec1f90e393c160fc86ef087a1c72781c1ff04593c060ff85269dff055414b4efd82a23bee1d384488c2f0b5c261450f8c2e143a77cc6811def1a3c1464ef59c223bce70f8e209daf0a9c0a98ed69d133a247384ef18b921682284c509088d3bbe04880309ddb14ec7084eeb8aa617e2774c147024d3b9e38284ca8b83172426c44b5896a17043874ee5855a3b8e2d485e0847b02e42ab823c9dc31a8c31e81009d0b3a140c74edf8c3e18ca76ec08100fa110a76dc0b90aae0e221fcc1190b860e941fc4ed98a4a08b276bc5e505253b560a4812c9da70eb41f54ed185be0f9a767c07707413b360a782929d97096413c4ec980ee110a763c1f705293b162de84231c42371424c4ec384b21682760c6ed0e92388275fc5330b4a384275ec09701953aee104841c9d7306bc114444f874e113a6e3c3451b8d36ce6d9844709fe14147594eb79c3e17c2227c5a7089e36cc22387430a0a17c275ac6ed08913ace2f88eb18e8639fc7084eaf9c3e177a756c55b09ad3aae16582fe9d53177c71d82929c2f053c70b4ea78ab21714191833109ad3a962ac85c509be135c0f684f89d4714cc7254ea1875a0f9a74fc1ed03953a7672284469d37169c73146d59cfe1b5274cc02d06011a16342861c9d2f37d4087490d8a6a243274ace090bbd3a4e29d85de889f391473f844e9d230b5c21183a50b560f1a746c461075e1142731c5391c2138de70485e09c2f07e470b4e1d9c12384270bc2a70bbe383e71d82949c0703940644def82e2126a6f2c339088d371e22e84509b570cf42234da98d5e1ba2637c33908952c0e1da8450921b0b5c25f474185960c0a39ac3391b511cbe0198e0e87e317441f8472d8aae385a395c0411bdd142e2e5850a8e530134746444f8b96113a33bc2490ced0eee2eb83ba8d7b00ec35e472780a6379238ec5d11b8d1c6e0b28b028e2b17446374713808e2432264c4b509911c462e68e368e13153470e46ff809e380a14ac5d1052912fe25984be820300d408041ad806e06b20d5c03703550b6e01c82da85b300e416c42dd80720b72052c0330149028601980a0814700cc05140a78066029a08ec0470239046e023811a820b00d408240bb808a02ea05ec045017902fe02280be838b01240e241c78092071a0e1c0490385041e01a81068393))) (q (ReplayFast.packedGroup 6 0x34e2837d069187610fe21f8f6188063502395d069187600b454a8a9706121cac69c8f611a6e0c5469e840705fd41b669d9035a06a3502835c325206700b48198d40a0d3045c015906b036d3d8619280250046006c015802d205a10740db825d0b6a3d842d0505582da415282bc117005639f465f81cb01a2415a395c30f061634f41398d3689a30dac69f4273866200ac01681b704ba1caa02dcd3103d2350c0f08d0503b634840ea802b152a2a5c02d84d104e5016e834805b20d7097413c858901f541a60158d3103c234140ea81b6a0cf088c7c180b089a313440e750659656418e1b78d3ea0c30094057505f89a6073a82ec3f305fd416e24a8d3b06420bfa372c6e5032941668168d368c870cc4031d0470881017e1b780b080b734c40788be518ea017c0ea80e9005600b454a8a9703b607840f48d211a0a350c0e784d309a234e431b827f0b6a40b469b806300fe052469e8cbf0786055c321834d00b5018e0f48d4303aa00ac0ed8d21039e134c69c802d03c2341454a8a9709a218dc13f85b5205a34dc1648265098a03c45f2806300be03a482c8d3d0786041431c869705f20fcc096817f1a8141660f48d4303aa3c2a6fdc157197d063e0808dfb031d415e1218b8aa0ab03145c5434f869a0d3c0588b2aa0a7073c690405b827e00b482780e9020618ec32e805b032e124c24a83971a7541460b88c74a09f0efc1e182e31a6d413604480a29bb304d40b78dd90239412e1d78456a0930c8c17f5047894a3502822c16d02e6410e2f98b8aa083024407180b09b7707bc6dd503f81e204aa3bec3af08a51dee3be877b01053db60258f6ca07b006c0118082a077067c13150399bea044281bc04702de3a1281ac32d20670ffc17f503186de0f5c1714f7b82763dea049c093012a149a21dc32d0292100c21d502f806a065c32e865f0c76187c00381028dc310c4370828ca05b0cac173502b86fe02f2341c0350d0540a601a813f06321a0a813c2c9098e0bda812c0e3015d408e1968f58a0430fd408e501b865613e27eec61d050f1a4c1434fdb8052031a7aac14b1ea9379e03d8de6835b075c0cc81ac9f8303747e04eab832237ec0814e1b863e3aaa574c039062a3a0a55fc32706ca0f8c1714ab5811a02ea38dc71b15d2056c5764ab39566059c0ad89ee95470fd45214a7b94ee056c55a4a7794a612545284a27892a2aa2511ca2314f62a8c1368a24942f034450b4a1187b6407240ac269027a0402355c4e3132d1a9655f8ac106262b52351ca771c362a1a341ce830c7e040a15ac5410a4208342ed8815202a1a8c7ed82291fba289c0a08a111fa62a8452d81e501ba3fbc521901b056a1a9433386830cba092c355818f046628740b6901f81c60244061501b84ca09a473b8a329fdf050425b80ef02de063c32d864502360a043588a909fbb15042c385ed1fde056c80b8fdc9fdf296c5248567202e29427eecfef15793f6e2a08cef8a4208b2559ca4d02b227e2508cfd315791a8e184808100f6405440a85410b0e17b429084bb0d463bdc0a0822d045233bc0db82651422056c52d8a49149e07a406e8039156602c40488fdb14112ace1b5856714a128460a0807b157a2a5455880dd00722844058836b156528460f48309012228447edc0451bfd3bde551815b14951a8e2908081202a20542a084bb041a176c11481b704ca289c0a08fd3157a2a840f282b51dee1a8a513cfd3155d20562a085870bda289c2558fdb1fda167413c852104523f7440a4fef952a2ace2b38ab2902b16742c3827914c6299453a8a451442057c13488149fdb052c1ed84429fb7289c19683311ffd289e2a085870bda289c677c5210b3a12ec25c8587045a08a41b7900d19de09e404081b6944f12dc27784bb14ce29d47f6901b1fde3f6c5109019203a073c513501d828e03c4088501b896e15042c384ef14ea299c5318a6d1fda00fc0f48315007205142cd8fb107da40745308521045a401c80d501d9cee09fc513501b84ca042c1468e390d220244505804501a63a0a513ca5f096e13bc53a8a63146e0a044aa84e312ad288e80d8a2704ce288a80dc26904d629f27f6ca6514c616742c38a5d04ee099c7f6501980fa06c408a5017895a3dca55acab3092a2ad280ac4b709dd404e1b580b094ef078c0ee8a76957f0c6c18b8abe8d8f06643635011a02205940ad8a1ea023289c0ab8a4ca01f04fc6ce4f638c3e186c314863b1ec540361f1836f05d1402e1b58396a0133fec4fc8163144d3fee0b28ffaa00f008403380b0a00b3f4c52d50039fd60442800cad5092a2b6a506c049008a28327ffca7514d6159c5304ffd8122031a7fdc16713d52a265448aa103b22a42544c1e703ba2a227ebc3231fad3fe65398ff795a6125456c4a2b945a12545154ff594d6055c5284ff3847228727f8c841136e054c4b64fef896e26f64dd84e313793fb625e89389cef051c73b4feb804a02c27f4c4bd14cd3f9e09a811c9477012c0238a3a9fcb02c4012810e9fc7163c2cd84b709720c0420d4fe1959e125456b4fdf8a1a11327eec4bb03de06da1e5cda907953f6e53383c314d93f6625c83d705cd3f5e25b84b907fe0c0a7eac365064e0b927e9c4b71ea7215c2718858902f0cb47a94815896e205c27188149fa30c9c0738367074119fe6de82928c17182c33f4fcf94de) (q (ReplayFast.packedGroup 6 0x56401980df026a40da05fca95152e0c4c18c8d371a7a3d3c20285a0814f0d348264015848a040c63a80151a86029c69e831d017e2f9402d8cbf02ae03e469d8495023e34dc1e1902e823f31d40ab831d00b603a408f8683009634e46a084111c35047e24a8c7502ae0c7401a805b023e0c7c69c81218096357a08fcd3f18ea055c01a805b005a413c755834d1656022405186291eda41ba07ccbe5020631d465f8157048a00546a180a71a7a0c7405f803500b603a4016811f1656022407c83270242186c341862706ba413a090c023003600b402580451a722e2c07282ff0242020a07cc245020603e400a8d43014e34f418e80bf17ca016c0748023003600b469b83c30d06012c02287511a722e2c1f6832101ca16140418f5d0e0a0bfa08fcbe5020631d465f8157048a00546a180a71a7a0c7405f805b01d20094011801b01ce09cc69b83c30d06012c0228d3917160c84041811f018909ce073834e848b040c3158b2b1a8209145c580d1197d09160be85f2820700546a180a71a7a0c7405f8be500b603a40168c3b008e1cac0818d3707861a0c12283f307ea34e417f8321065e34ea122c31d0875040e3958c3b008e00546a180a71a7a0c7405f8be5006a016c074843f197e131408182450c7234ec32282730e25131618e84c5087e011c31244c5808e00d402d83271a76037c26246259a7e0c7401a805b005a413c7558365165634ec06b8495099f3a0c36f842e898b12546af443f805a0fcc1fa8d39063e0bfa21dc1030db610b21a7c025069d104e26284c720a50d761a680a2869f0d9c058405f80be34fa197c0df197d091606f84950bb9090e32281c9a0ba0472053c0a71a720c8c81940a7997e02fc00a8d4317ca00d402d80e9004a012c18880a71a760cb41a781c91876052481e80cd1eda1a0c32f83bf065e10ec6a041c9804a2f9465f80a71a760d3c05f80151a86016c074802b152a2a5c1398243019a035c82b80d11656046c5c5864d0c8e34c4336863b020209941358d050366088c7fe823306ba09140e4435d865a0d747ac4243997e029c69d8273004a2f941a7824284e705b4139434f82c62cac69f82db81ce404a139c02520a22e2c07280c4814f09cc05341c99a42131c0e4427382da2f9465f80df0462090e025805b002a350c18880bf17ca00d47428cbe814f012c02d80151a860c4405f8be5006a32fc06f8e830c7e3db431480e9005a09cc03f80771a620b6c69b834f0d06029c1df8242869f058c1a740a7997e037c05f8be501d200ac016810104ca09ac68281b3041a029c1a7cb2b206234fa16dcbe5006a012c00a8d430622016c05f80df0c361a8401282da84e72f9401a804b002a350c188805b017e32fc06f861b0d420094139903d065234dc16dc2c9069e0b6c025805b002a350c18880bf17ca00d406f8e830c7e183c34b80e9004a00ac54a8a97097a34140db81b504ca04040b18b2b1a7e17cc8338b8b06fe38048138d2084e7016c00a8d43017e2f9401a8cbf01be3db432f807b04e60cbe2498cbf017e2f94267819684e7012c02d80151a860c4405f8be5197e037c07484cf0d060efc2214243869a0b8a05fd04317c900565f29043087e0cbc39582731a0a2f9401a805b01d2008c00d80151a7a0cc465f80bf0106018c06680e301ce0fcc5c58d3b20a2090c3898c3b080e31d469c808d061a3b7c81542438c8e191431d865b020606441df8493088502fe65f8331065e00d402d80e90056052461d8d3104d6040431c863f0c5e1914312906b1a72104c73e905703963a0c11982431716414405f82ef0e2539f607481010c72191465f90450235104e6908e7d1e91005621f832f0e562f9402d80e9005a415408186390c7e1894356902920b20d348318d37062a2ba47bc82d91a720054192841309ea348426281c5046632fc0688ffd171541665f2872b065e10fc01690551fd640a602d80e9019a039c8148d3aa0ab0efc1e18d371a7e0cac1b782e2a08f0bfc69c443f97ca10fc821c13d1a6110fe595843f0c57035c65f443f965610fc39580e917ca0cbc02d802d0d060c24315834d208e0c54821504797ca1cac595843f0c560d3419780e900b61a0c184802d1a7a411c69b82e307ae34fa823c02d06160c4c8368d38a0870b9469b462b81d2040c31f862b0146022463a443f97ca00b41df843f1a7a0f0c82c443f877e1cac1398d0517ca34fc19890431876052421f5043826600d40748cbf01ae410c080826b1a61410e023833100b600b431f8e8320d634e4185830d1a6e34ec1b282e29d570f0c827836f1a6d1cae2678be48463055c63a4227844e146411844cf9bf631d2139c273197d0cbe015904684e71cac8348c3b18ea03e45f2805b005600b40ab832f1a6e0cac81682e504e60efc0db834d04ca16d42678fb916550cbe5f29069187631d40ab813b0e56016c0748023003600ac8388eab1a760cbc0418149023e34f41e190470d06035c06890431655411e02580491a72417c6904eaba0e21cac8348c3b18ea2f9406f8eab1a7a052419890469d57037c0ab813b00b603a401283c3092a1a0c755804520a941c65f29069187631d40ab813b0e56016c074802d00f601dc06690471a7a0f0c341804b20df34e47ae8d40a08f2f948348c3b18ea055c09d872b00b603a483783bf208e1a0c220804b080e) (ReplayFast.packedGroup 6 0x213e0a78155109d15fe2bf86f09ef3027c29e821e9eef2ff459e816319b93d9629e86f0973305cc5cc469799a61a5c6224f6184063d7e12c8e709cf70e9c6d0c33d08990dc62a58e7a840f081c6d08e7086c30d841b885269ebb0e9c19c844c9eb3024c0584243848639c2595cb2b197d31d662f816116212cae595815918e93d5e03286b707290bf602982fd006104a60a481289ea301ec0634f4f9be61cfc20f4f498b9e0e9c3914e9d9c660ea474e87428c4b11ac3124f3d8b0a3e6275cc2011d713ce606580971ce13cd607881289e6304b40a382789dd316fc4a54edf8a6616942604455868a1152721c59f04ba390c22c4ec3868a389a37bc5df1c76382a287c1510ded08f619e850f04793ac610182289d5716944df43f182aa39ac71085070a0a15e41f84e8b864a0bfa744c3b51f55302615581f50492370c60486758cea1cf238acf8d1c761c52265c4e309953a16128829d1f3539f609d902e8dc305143704e5f8bb23a222fcc52d0bf10d76256835c850f07841434e158a7e3cc2702c0531d1536c62e88db08db716fc36d44d1863a13426ecc0ef1bb11c1603887049bfb04d47bf4dfb81e23ba26f8c5531f45379e1988f768cef153433b4d8f84ae3e6a364c5590d9112fe18e84be887704f421d411f81aa047a6c4c0d5205518e609d8f7c868f052431c417d868e05f26a1c1ef203534e60eb8f3499df144c6774d3781aa3cf2690c0e11e712f962e88e14974702448124b8b863e3d5a581c0e31ff92afe1948fd8956b14fc7d84a978642397a3a8c31f1bf91c4e01f8df08db71a7c70546c98b8a3a7a34bc173172117e675885f886eb09741ba464d9c0a08f2323c1530895190e71f844a89f713ec2808f4c8c731024095462b81ce02d2312c53f0bd9183e02381390c3d13460f484c5828a187a25fc145086110fe364839480bb3d7c02e443b84d6041a209cea509dd10160b88ab487330394063437584b600c2052c19b01490d761cb846d0c110d3e29c833906a10cbe2ec8ec285ef0cdc1a8427386420c02122c07b1ea1090e28c85ec80b7016c1ba4223854a20b20e4c4b905cd064e29584be82fb02ac102809a820707e46f040639746363c1bf8d8880b7150c057837680371214581401582663d92001c003002a34e400d8c3b08223502001c02d000602048238015803630ec001807d010200b454a8a97002a0c3c1858d3d1a6e3d3c03184090c6d00560018079004a00545c5805b018903d610681b880b7006c61d817d1a81005600d8c3b01e22f9463a8dfb003630ec63a804b01ea03c45f280350006016c65f905101a23a0c30f86610c5218cc00a819081eb006c61d80f117ca000c03e8081027e34f47b080628037006c001808107e601f407a80631a7903d600d83f30006020401683f5208d02fe04380be8037006c65f40bf819e028a053c2230a4d006e63a8135008e03a40b78fe70c96191432d801b014e34ec05f80d7165604d40c98493000601e404084d1073102fe0538d3b008e04d4074816f1fce192c00d80031bb2124c7b740a7808e04d4074816f1fce192c00d86470c4e000c040805b005a037c6ec84951a7a34fc02f8d3720620f5c59580a705c5017e01c83131d05006e001807900b60094016815702b22f945958d3f01e603d402f80b11a6e0dac01c8d3b01be02fc74140158926023403c8081023e34ec1cc834d01461344595400380b603a4016801501e231d461d8047197e05bc09a80031a7609145c580d1039234f400d80e7165600cc1218d3904e63f9c3258e830616040c69b427387e635042518de707b634fa121c0031a76072469e802d206907261398cbf048a2e2c06880031a7600540788c3b026a31d40b7804700b603a401682431a7234fc55f8d3715d2192c0e44243997e09145c580d1002a03c461d813518ea05bc023805b01d240843258ae9048634da139ccbf048a2e2c06880031a7600540788c3b026a31d40b7804700b603a4190832d064e34e469e8d3720422ba43254245800634ec0728245165613448204245802a000c69d801b1a7a090c69b80f1187632fc09a8c7502de011c02d80e9005a035c0ac824503222ba4325811d20420fcc82d8d388037008c00d814b065a020a122c2431a6e00e400a80f1187632fc09a804700b6197c330861f15d20c2469e814b2079090e0018d3b002a00b4081cabf1a7d000e65f801501e230ec63a80f501e6016c012802d017e03e45958243007234dc00180e300bd000e12180030206350c016801501e603d405f8cbf01be03c461d8c7502de00ac5c582451a72047c1bf86330d52104c17b4245848600e469b8015005a0c7c12282e307c634fa122c243007234dc02d801518ea03c461d8cbf005a03cc07a80bf01f24192121c02d002a03cc07a80bf197e037c0788c3b026a31d40b7804700b603a43078e830c8a198408e83f3048634e417f83231a7a12540ca4243802a03c461d8cbf18ea05bc317805b005a03cc07a80bf01f22cac06f8d41023e2e2c0c085f2823f02348154103805a005407980f5017e32fc06f80f1187604d463a816f008e016c074811f0c1e1914081811d1a720fcc8108d3d0296190a08fc015005600b401c80371a6e3414816810b036d040e19280e9002a31d40788c3b197e00b409a816f048502fe184831b061a350c05f8d3881f3)))) (q (q (ReplayFast.packedGroup 6 0x38c4369408f811e27842998e0f1b8e09947c287390e0638bc368821105ee22243d987af0a663e1439d86150e721b44249839713160e3433d849b1b9e13ac2748189030e263c74184830d220a346ab42f793c20b5c1c7861705ee0d6c1a881a3013a14142b68215044e234a108c53313220bdc4d3408f9b8e0e9c4f085330b96168c81b8e7b0eea1dcc44482d71c123c7c75f87390e6e1c0c71785610d5e185c486834f06b2023c1e683c709d613a41c88211201e028278fc1531f32220478f8f6110d539ee77e87351065383e4f085b5138216cc4f48dc7115a383c4ea885d02a23afc3988e611cf626c2707cdc7115a16cc4f489e110ba3afc39d86151c1e27744d890cd871a1afa707c5891c1e432e22e8dcc9c1f16d44e089e113360b5c2d989e90a56383c74d451589c614526e3c5b31b8e0b044f44dc78582371a0c7c0ed0276063a842c9e1074e14cc2d18fb69b8f371c4ea85b51382278475f82b9130e1cc473089b10cd621726e3c5b5058227044f085330b66168c2c4860908fa371c4cd8e1305ae383e39c8e2f0da626c24f0c9552196260c12b89e10b46383c4f185bf210a215a707ce0f057e240a707ce0f0582229a707d0cb130607e44f085a31c1e215a865d0cb0576278a865c9e10b4617e2847c5bf211d36c67308de31b61432619281ef09f141ae1a284589ebb14b47c24e099eba382474d46958aaa07e4153869520d527862d989e09c3b138c4f04de58a7215e42b78e1d1bc9431e37a86f31c8a369c6f290c58af23882243c4871d19430e1c6852d092e1ccc70843cb9cae03fc1d383ca9ee315cc70846c7868a418a0ebc1d70d8d192632486691ee139a673480b2a183009403b810ea17f0ea46d547019dbe1c0475f509188b6424285ec3390de141ae2d3906a9bd7175c6f5470580d21c12778c5d71de1185e2d586169e03174c780490d8b562432755c5ab1d553c2629b8f08a17701e427c50b98a823692823c53505ed19c62e290468cab06140a78be50caa19c285bc53b0ded42d623d8dc6a167054c77d50b188ca14fe29f836c85ef0b5c17b4ec980f63b22857ce3b21593b3612b8ecc8cf7152c1c685688a2b151c2b4423f9cae20fa0dec55909b2411c0de82ed047e0e1c28a867aa15b095c14843718a5e0dc2294c5290a2e3692165c2cb05c93f7e6de8e451fbd42ae1c6856ca1530e3c297856ca14f15242b450938a5e2332332c48521250b862498608835b00dc33281ac821b16d41f383eb05c20432812c539204942962598535214717442aa81f90de137562e881f70a621bc2321c25702a6375432150a1871e1afa84fc16706ad246e1c7891a85ef0e3c17b4f898e9218547c4509d86520fba321c2990a0e1434321410d821a020a84dc2d307dd1b9e19e864687e31b9c6df83f08e9710f43a5869d0dda0ea42f885050899424623e877c91f3155447c508f84ae13ec2ef908f21212cd659a8ccd02b231f247cc55311f1160e25982d70b0542660c19097857a2c0a081c5550205425672b89689e23092478850938bae390c7784e0f854e41ac0a78e0ea12313ec75744fd874e13f2847c7310a0e378c7054ef1896e3bc244ec15311393ace3a187239cfe3afa07bc0f7025d1bde15286f689fb1c8c27e85031d65420e1d382570ba2420a778c3b51de1363e1518d8ea11b07dc36d496587162592845c52d1de9422631b812ea10f0ed422c90871bf11a7e34f8298a10f0d1423b5085854e41cc835450b854e142a2fcc5490bf13f7e7ef8298a10717d428487450a061c3a78ec1f7054a3c7471d8dda9ecb17440fb8f4280370d14232801a9e870cdc7b247238b961c8c38787430e6e3d0a840c711073a38ca83fc5491c6514262e785f10e8a14243a1457f854607dc298857ea0fb094413850598a7e41627a6c55503f23d3283dc2490ad538fe2aa8e3ea0f31c3c37484468e17155c19b870aa0ef1bac810c33d204141d628e822c9e873d0c70850738e6241c66d38de31f4941be2a985f0a0db383c2f0506b854e17827f5c1b7044d3c761528f1c9c3314ac37849259c323faa48ec91d07162492834c0b3012a115a833c5c70b4141962428df88def07dc37b5063876a120c22c505f82ae2fea79ac1471e6941762e48e5e9c7f38fc39a505b8dda1cd282cc4650bd914263878e450a1107ae0f581cca0af15242968eaea0ab17542ae8deaa0a7387472b50518c02060a827c16915f90bf617e8e9ea08f156426b4f018a820ad478050459c5e0d42821c09301653e663988e611eba0e9c39b86af0e7238bc7cc8358a06f382475f50359c8640ce28f85a08a17095c2d3850a8aff15fc14b4e4384b6390a818c3750b41142e1d2850aa05f05540a78850a057337c2508cdca053057458e502785ae0bda812c3370de140862ab86f08a17170c285466b82a639ea325c05100a6137a115c5250455070e0e1866b0c95406e19c8356838322a40e08708a02733f42568cf48e0f1c1c0c84ffd806a00e41e64feb82aa39ea7f3c0771fd53f666fa81128da70e2c17b456185ae16ac25983390a5e1c0c71786f1121a15841a84583878e1b4c2c14fb1889a143414a4f9b8a963e6a7d5c02502211c7e38f856c9f47037c6ec4f5b80fe3d6a7cdc38b0ad11b2e36585689147054c4514f9982ba0f32332c665002d3dfe2ac85c509b13df601f803b044d) (q (ReplayFast.packedGroup 6 0x2734299835b13b611942c48dcc8a67264c297835b13b615144e6857b0d8214cc46d85411f5e26e44eb86d3135114ce3b989dd0a92214c299897f03ee0a8c4ec47739b8e0d6e3b988530a6625fc153852d0bc61cc46f189bd12020b141ad88a4937b214c299897f054e14b44de85e2937f0a9c0a789bf052926f63988de31379381e04585d70a3e0d2c8184def8bae40cc22c4deb8116175c1da84830b8e40d48314dcf896638626e3c60313b51516299897f10a6054c2a249538e62178a2a2c57b0dda15121adcecd12a50a560fc829486a70d6c27f835289eb12dc27a49d785ae275a4f0ce81032d276636d8952937f10f439e85e2926b381c49a85751e9524d62f8856f1c0d1dce4ee89530a9214b42df85f10e8639fc42985331f2225fa2bdc53312fe1dcc4ed857b126926f68568952926b1dcc4ed852d1f3d1dce30189dd0e921dca492c5bf1f492436152853b03ee1a7439d81530bbe15d414b44df89be13641668e8a915314b438a45338a660aec4ee47db8116029413b47d983de06d2299c2b712021dcc3a386790572229429988db1e2226a23b9ce5b12a514ce29989d68cfb3c9408945459152112a299c2b9114a19f44ed85410a8a27347d789b912a60aec4ee853313260adc4808e531c7a1d1c0d187030c2d19f64a982bb13ba14cc4c985351ec224d42d6890d10a515164a982bb13ba16fc2998993056e240471f8e2113721d0c72285451c46276a2a2c5411b4a214c0a887728a670aec4ee89530b7e214c7b089350a8a2ad44ed82ad0a6616b42ef87311b4e41bc4d4454590a63d8449a85d90fb61f644dc80ff1ce6162c12685930b3a19f47ec89531c4e15144ee86030ab2276c4ec84ef055a138c60045458a8a3d8449a85ad096617342df8925139a0e9c38786e91cae26a2492c5bf1ec224d42d6905913b614cc1568eae921b0ab42ef87311b4e3bac4d448a9867a26a23bacec108951dce77d844b13720ce423689928def1bdc2ef472393ba108c4e5471d8e261be626f90c909b11bde71d82968c1b061478d40598c7a183402c81008d9f055477f86bb8b021122354c54d20f51a060ce820a8443088406c821a873b395c1ce906e8cd70ce474e4669866e42922dac5f5104d16ce0fb86f88b47395c4d8457b854e214a2b0cd3f172e08e4696455d9cd638842838f3e879b3a5472b43c78d9e1bd20dec7471e0d022e04585b5037a152477485b513c216cc4df8eb30be10e46153814f1d5e15ec754438789c622a2141ce53129d06f604585ef0b6618242d981bd0506274c045854913c23acc0de808b0be20d662df89508507022c14189e10a923afc1a7c7310677369c73542118a560b5c1088e9a8507022c19d85b313c20a0c4cc858921950a0e2a4852b05ae1b4c35c8da7050617c219dc54906761d0c73f89e10b663afc4d7433b8be216fc4a4423d8b7e420a0e2c881056e21ba0dec08b13c216cc2da81bd011627840e285331c96022c2d185f91291071604589e1096616cc2c589af0a5607144c2823d05f30ae4455423d856e24142a585cd1ec239c447181f3049208f20e2c5b303890a0e2df8958838b071437687490bea25620e2c66b10b506f64df8ea31339023e2a48e6a811706f404589e1011e14cc70785a305760afc4b388f71c2e20ea0dec08b1b8e2242045c08f0116383c6e381bd038a227c2c490b5114a27842998ebf0e721b4433d84e3115215641c6854b0ada1cc46f18587057e21bc124886b1d8622043fd82a7215a21e20e2cdc7037a16d444b9085011d06f60de89e1011e14cc0458e0f0b6a168c2c481c512da0a0c85a897f071a3e1439d86150d7e20ba141c53320a625e20e2c2bb1c1d06f64f0808f0a66168c1ac905306b206f4047808b1c1e16240e283910506095c1a785890b0e42d482a8f1d11b50a0e4a990b512a107162a589e10a6612cc13285a3071a0bdc7c287390e6e1cc439d86d10d12378c30a856d0cf6126c27584e309d206240c381c5057e23aa0e2c6c50b96095c85b824b0d021a3c3548669051a071414c86f102e20cec17c8386838b095c28681fb070a07140b9828286b306f44f0808f0a66022c70785b50b46161c47d894b0aba0d644db8deb0dee23521acc5b50b460d620dec9e1011e14cc2e5808b1c1e12cc2da858903f20f1c0de894b1372095c85a89b720421a6c38e43c783f2278404785330b9612cc1e385891c1e022c04789e10a66168c70b884d216a1b1c42982f7108d0f1e83b8e568723240485a88fe837b0e342a589e10b6a161405c81f9072213840de89bc872314cc33d87191cfe3e4442042f7871a3e143998dce811f022c7078dc70b66162404789d311560aec15f8985120a25644d790b513b6195442d408f93c214ac2d988ab0b6a26fc25985cf135e152c19e82bf120a0aec4c281f91249022e70785b30116023c15f8904811f022c6e38e0f0b6616d44df89e113320b5c29589af011e1b0c35d86d2811f16cc4558edb0c0a276a045ce0f1b8e16d404788970b6a26344ce83370b6a0e2c2a589e1011623ec05c83850e461b0a045c5b513c2168c11982b712da0bdc19b838b0a9614cc2e584b31cc61ce439d8e2f0da240947b2861506ae0dc433d808b0d7e13ac7d343599bde0bde30289b8811f383c4f085a3011e0bda1a7c60513990bde2998605132626a416b8e630423) (ReplayFast.packedGroup 6 0x3db430d86290c76028c1df8639020e10ec0068265150603d405040a38066186c31d84bb097207241748081069a028c397800d041a04040da89d8832302dc52780851c1e40040608a2b085a385c24a8aa703d202dc0b18a4f010a383c06b84b714ee3b1c0768089006612e40258f6d0d0618a41df84a30145030605b80d7006610b452780851c1e12e41f182e917160d3453b808902b2028c31480c11eda2b1424a8ac281830a1c0f48a26810b02dc0c88fcd010902fe3f184e30fb9021680a80b70cba050c25c8a4f06560c9c172834d032212dc25d86a3017e073c0ea8a01153e02147f18741062228ec4ee4085816e064419584b9149e0c9c172865d0b0e02fc50084b70d62101425d81cf03aa01f40e986a302860d342cd81c907d6010407881d7024e021406080a30ea226e205fc19114022a2405b81910d4619740a184b9149e0cac19382e5069a166c2c381c907d6010425b84bb0066283c7f18741062218f430d872f0c4e083405180bf010a02245098e39021606e44f74a13809a286a507c0b701ae00cc0a18a4f0082075c04280a30c4e2b7c547831d141d26e64dc8d9c93bb00cc397861f041a08543148713209a291a3a8c4b7009601143a88a12937b079c0f28aae9373293c25b8751062119761958a4f064e166c2c381c907d612e4172834d032227fc05b80d70dc2189c32e8a53137210b46fb80b6937305b40b78dfb14791b86051808914a50cae56b80b7159e293c25c85130322147c1bd82e506120ba41df8fe102860cac21586dd0cbe3f3406f8196865702dc5678a4f0972144c0c8851f06f60b9418f832b0612020403f82e9077e287c56f86e103d22aaa370c3f3137a3f8425d89b9006610140db89f704ca1b824ded03f147526e60a180df1fc21882143c1e9154d064605b8a4f15a606440f5c0df159d064680a8adf1fa6064405b8a5502ae28ba0ebc04f158106465278ad3202a385c05b8fe1008212dc25d84b9085a26f40eb8fd3009e03c452d803101222874143819104662a840f589b8937b02dc4d6ca5502b62ada0ebd0051fa602dc52784b71486075c6ec83f30e811c1e0b8811e8d47037406b89f486230c44562831d159519060a18135147918f60258049151510b60a1842182822aa2202c037006627ca0c8c045016e293c25b8171050e0644119865b0cc218bc3a884051d0600dc540811f14fd10160ea8e4f0d450a1e0b88707080907b606f8a1683af296c56a8a431f462b6c5518aca816f293c7618a4f016e282c31e89ad065613d45318a6103ca29ac0708a21027a00d425c902d077e0cac172804d0082147c28984bb03da07bc52f8a5d1f8e01240eb8a6d157e0dec048803101d2041431f86411d060a1c6748281060628da0ebc04914c20384510803508420c646e3842d03ad18f625c89ad0c7a40b24d6cec31ffd18f61f18a6e89470d34174442d897608343ec8dba88070c7c4ee8b8a816f293c4d68ee9096e1d4402084b914d20dfc5358a73064e383c56981c905ca27c41df834d017e18a431e86dd0806345c536830f016e28dc1fa8139085902de05b804f1379100e1df859b0b0e28841f580150946100c51b4ee9935a20ea763c7511585131618784c49b170a942ef4a1f8b3612e42c382e905ca0ca41f549db8c02123a4d6ca4f148a26b453784b9201a28840af8a64935b12e44f88a1f14de383c4ed83e314d629a481689ac95a712e41938d8a95932b4c1bf8ac89d87383c53749db863e276a6e3c59b0972161c1958dc7205926b61bf8a75096e26b427189aa9d8303bc08e4eb3809a3bba751c30706653a2e1b584769d0f052c1968440958303c471c4a679f5602ba527c4b709de2b047e98a4f14cd2ac61ed8470949f2ac45274e8186d618aa558c15b156139ee1968fec8807052420184409c7f022406c80a0941f01240ee861a940f034406e8a0e9147228c0b78171140d228e51b817514151ff681788a30ff938ee0448fa69c63262449f8919054e20724c4ce31055a0a7c4c44e3190be0a844184e278a4216747384e19890237ea705ce0b14d1385e70b831d06362b3270bcf3715b50c46188830f15b5383e25c8fd49c17297c2638a7493b712dc25c830091cf276c53a48c99c16239c40582a71191382e7058989055e20c2705c2a50546217a50fcdb902c6056450f4e0994c2084c5324dc79f720b926ddc9f114c2085452e4a358472297a504ca35141205cc52249ef948e292410a89ee9b7336e45104da185a60fb26c5c36705c90c0e25b84b9080e0c0a68bc3df1399277623382e493b73fa452e49d984d62a0a4ebc0e3010513ce03d807909e5273619481c8937b03c474349b99fe62a424d4c26904d6345a4c9c32d073d25fe2968e4a8d87364c5d2837f1b15171e2e383b50b59192e0368069088115662ac85c50c9517b601f8dba8b5b013c029841e8b07164c7a7453788b61df2261c5410bd90a2e2d5858284e31b0c5688dac84df0a8c76342218e8636f43a286870e8e19cc381853703ee094414e85ad03523c24705821b04de088413884c3062e079c14549018b9e3e842be902091b7181c1ad48a58aaa24d2429c54104063ca42f6474b8c0a0d6a1d4c3a90e963f7c14c87430a0e17c23b9c3a91b4115ee2a08fae8a8b03fc60845338a5e1534124871f1ef10d6e2a289cd06b6276c29990590a8a))) (q (ReplayFast.packedGroup 6 0x39fc6de82511f1a14046ed43c98b5e3c8a1c1c17116c1070e0ec868503850bd61fa806285bb314c1bf8c5684f7057c40a4237811609ea11ac21702c238fa05ec5bf0a923d243a185f0802318d435980bd00220bd2115c2c906160b720f6c5d904b23c3a0e6c5bb13a106a62d389b680eb16a43c640739f764102037c313063635e2020c3370a960e0201fc139023900f61c78964807724f47af8986803b0f3c2b983c880331a7421e86ed0e7a113427f85e2801307b40378075007a18141cf80190f1e06a4004803b007e01043f587890f621f7c604822b0efd00663db842d00320e2c124853d03ea01bc2ab833700ea0d341cd8a9d153236b438c856c80333df40d487850a5e1e3c2e585a91c220e2c2978557066e01bc03a834d073600f400c8009018e007403987390e621b14368856d0ad2138411b8383142a0bb43858671046a07345c34237871614bc004801d00e608dc11c870b03962a32115c54304550bde29283788353180c01ec03d0fe104860908d5504da2fca083c107173500f67be877f085a092401e878f0efe1f7c01f81a905ee3412038c26917bd00f601e8f7d085a15543bf87950f4a01c4846445184a23d32090c267024108ae11583788877169c2fc442d80121e22202c1f9114909f61528934807b00f401f808b04f90c4612783108807169c29c8e950e690fa670f8e128657378c6d3855c86431d1c36890a6863f15242b540598b4a398a004c0091efa1dfa004c7df03da1e3c0d481ed0f1e002402c82f785521d5a02cc7c3007a00fc02c8bd683db00f401f827480e30a8c3ab405981fe1d5a00fc3af08b611f42284009863e01c402c800908b611a43e882f70fd5002603880090f9207b418f8059003e01cc03a84f90f6e0bfc19b838b1be23ab43f2431f80e200f401d8041063e1ec2038c0590bde01c430442f79c9a1eda038c0710f6201641ad85b105ee1f4419c8549071e3a743e483ad218e3772038c0590bde01c4304431f88ce0fa4257837680e301c401e803b008201d42d8846d07d20fbc1bb83ad1ecd0bde1d7803d008216c417b431189661c92181c2171a110bde23183ee85d336bc28686ce859705d461a4287995609b466642738b3e0fba0f6c03d008216142c883ee83d714b417b416997a240a46344059857e1fc202bcaed178e05645db405582822fba004c03d008210cc1f44007863e0b2a002c05500160024003800500ae09b40b480591f51072607283211fb60c020e1c23904950646795808b207104861358c00823711dc8358470820f35f41bf8d7681eb02fc032810701ea282c0698a60820f040403280bf004a0b6c537410180ca29ac0708a6081eb00ec25d84b91d6503062c7859b0182106a05fc0bf01b2019453040c186423f8a05fc06513e102de25b84b904e5028e16482f48143070c08d406581ba037c50386a31536024416d8a9e802b293c05b801501821a8a00aca4f00ca2afc05b89cd077e345c50f834d017e02845278065139a0efc05f80b715a6005407a8f7b0c7e04043188abf06520c0c563804b0292013c09d803500822b3c18687071d06286c0ea89d6802b293c56980b7017e04ec01a8065157e005431f8acf153e28fc0238add1fae2b1c1868e8303ca2aaa00ac0bf149e01944e683bf157e28fc05180148203293c03289cd077e02fc05b863b1ef603d65278065157e2952050ca0101ae29547bd8f19014103065698065157e07ac05b40bf949e019468b8abf145d028e5278065157e02dc0b28ab680cb405403240a182b24132042c157020d019652780851c1e385c05b84b9085a0304050806515aa281406f900d06de28cc17482e5006a0efc18f8acb0096186c31d8f7b14b5019652780850182028405b842d1c1e385c25c80a3077e0f8c0328aa713ee289406f836f006a0b9418f8aa50096186c31d8f7b1495019652780851c1e028c05f80c1014202dc2168e1701ea021452783e3077e383c05b8101159a28b406f80650c3629dc31d8f7a8203021452783e3077e383c05b8101092a28ac4fe836f20823fd453b81ed020f03b43414101810a293c1f183bf1c1e02dc032835b01be07b4233904113f902fe25b80be81eb12dc3f084e30fcd019605b861b00ca18ec36684bf145a3dec52940a3949e021406080a1016e10b47078e1709720ba45c5834d06de27ec4ff89fd0096125406f835b08d61174080901d13d600d40518ffb01e904064fd804b13fe163c2cd841b13da0fd43e384ce818303040f381e9152503060ea84b709762abc0ed81cf1521028605080b701ae10b452780851c1e385c0608101020e0efc1f18e7d1465041e05b80d70066293c5c581211595040605b815914b5030605080b701ae00cc2168a4f010a383c70b84b90182040451683e305d22e2c1a68ac51eda294c31481590dc1040605b80d70066293c25c835b014605640b3840302020efc1f18621009628a2080c35b1c1e12e4174834d08d6117452880f5009628ec80e8a2881eb12dc03286210d6e1b8c1ca856301ea13b44e889e51d56414a07ace1d09c6169c1e689ce8147028c05b40c1814202dc06b8033085a293c0428e0f1c2e058c051c7591abd028605b842d149e02147078e17096e3fdc80080c11456064455481e901422b143a08b8b08220efc6fe8a3c814307a405b816301ae00cc52784bb0096) (q (ReplayFast.packedGroup 6 0x4ae2ea812b0bfa18da4eecd95092a3662470c4e311c11e560228b5c842b08543ca43ef81a6036457142cf9c360bfc16783ee93b30b1406349d782e631724e6c31d1bfd1ab60a4812a865b3dcc7e8832d07d90b6615f8608801704ec7bd80850c7e002c35682d89377124c1bec5d50ba6182208fc5130a3e0de2051c37f023e0df405149b9963605846334977963e31ac0b08cde92cb01240228b7283bb25940ee81e703b2349a0eec9651a3e077469a496583b607a40f28d228fbf0e9c2e3471b80ae059c38d477f871e0e344c5462596ee318c0ba8c2c88d3057c0b08aea80af38b402b400d84720032165c089059605bc5b1408998d60b2c5be40878112021c5b2445f991e31cc3bf8c92817b209c4af845f0c4a1d1c234880703ee1744126885709661f7c419853f216211b405e47df896615247a1883a8c4b117c2da895e817b210442685ab017911a62c5895f0346117c7b4882710ae17d43a387030fbe189423488330c2e21023efcf690bea1d1c38186d112ca13ac3a18e450a8208341ad8977106642c4236884d0fbe21024bbc6d11c5e1c0c29584b30a920e3c30b856d10823ebc42683392036112c8518e3a92cb14ac85384c1108211a4236850986b60e3c4194503874e140c28445578a7607d42e5833d0aae259437886eb0e7236ac2b98eec92cb15f42b88fb68c6318c41bc495f84b220ba13ec1f704f924966f18da704ae24924aec54912b9156e2ad8f0092bb07dc15286da926b3b9c7294435875a10d41f6419d833a06ca47ac0ef063219221f3c58b0b3e0f9a468c13f028605145e248a5806a3d8a165c171059522765b38c5f02e6306a43fc5c31055212e2118ddf20fd20562118f8920fd0ea60a983a88c23054c14b86110e211fae01387ea822f045c2a8816f02e62db2408c07f021e1b823fcc02b021d1ede1c787b688630c6421847f18fe21fe444e887e8fe31fc4416815112ed1fc60a7815510951fae01282628fcb093c2df8508889b050422646339c5e391430a86328fbf16ac11e47d19bbe023a3e4c19f03710c0e7de830304260864599430386062c9a3e3c38b11e91f0e0f4814113c20a32260c5ab09811ede1c588d08f6335845ff83c31ad91e9610c8795897a237a3c7c38d102100f601e895f071a25723c6c21516751e2601c803700662c8a3c2c1530b8d1dfe18581c28eaf060c15e80c68ea3308c0b98b6e8483090473785268e6b023c399c38f1b8916be2d482a1211d0f2e2d783ca8c670ce4297838f0c66112a397c25b03691c9606580c9004e01e40e54665869219922f1c49b0e66178a0bbc4e31e1100ee30382b90c0600ec0bb87248cb30ce41c785f682ef180c4568659156a180c1ad89c110ba0adc77e8151030a241c0bb86ee8cb3180c01d89d482ef19640bb80b913611c9639289d506b6266c456833910ba17de0a881850bee112a392c35b071e266a38fc2031ba51b2e5ff826b1a310d4604e8dd2843b1b041a8403b843a00ec309c3af0e6900ee303821d00760994301835b0c26080c15c867d056e38f46e9827f203e21744e080ff16a62f445f38be3030a08e443846138c062704301821d007623946e4899b10ba03fc154809f17fa1a8c59e421d88c6180c10e89c08a6707d4299421d843a180c4f1421d843a117e301885c843b1194301899b007603fc232846308be0994301821d04060ae433e835b115a06141ad838f072e2f320c9c4e30d96064a10ec03b0c26180c472403b8c0e180c1ad872f071e14bc49e82b7120e2174392854d0076068c472809f03ea092438f821c8077080c301828f00751d061d784630e6b3ebc28b84568e5f180c4cd8603216224f2392c25904ed1c662318f688e1701fc767470783de08da1f4c3e920fd1b8684e83ea8db33d1449c85af1375192609c842f0db200fa319c49b02b2406a1e7c2a1079d140e282850320f1171e75a86d2835b416c36940bb8ade15e42e340a18da6388473586ed1e25003e37586ef087a06b2006c1d90c9218cc05d800d001e0282369c749011d1b3e1ff84888d9b095c0a982988527160414946b7900e2064742882e8d6705147ee442d82a610b2358c5b107d90d0e2e790bc85a30d0c16846a3816602d40128f0c8d3b16a4351454f806600e434e439b8a9e38ca193c32701ce0e6a1aac03300720cdc297838b06a91a8e01b8035054241f234ec38f06a50d861d38ffc85cb00bc0ce836105c9075e0e881d3010200bc18040098012075a342c0091bd519960048e06821b002408642fd80120bf232ec0090cc9081e00482068c7b002482e463b8012390a1bac00906e918e60048eba8c6b002472f43b780120eda14dc009053518c60048e40883b002420e4627801238e21ddc009077500c600480308107002404146218b36426c00a45ef8baa419a2e3ce37089116de12290228b07166c2c885970b124222118c165046106460a58190898b012c26243a98b7a0ea229bc4790a6d15fe2cf85828a6b14d481343cd8b4e0f320ccc049033101061c580408ac714ec6c544df8a36137a13dc0ed04f5028e18580a2800b0864002455d81163b2a197c08b065d09de045827684f3022c13c453d811616da241c4830b8d14060328fee835b17442bf4199833206b227ec5a709f912fe0458f308947173c810446b8a5e1b4a226c1e51f8110b6153906c879f) (ReplayFast.packedGroup 6 0x4a45d185d51bce01c43fd85ff012640447ff40c7807a004c1228601015e00945d180c6829300f4009824501c618040578029209200940758ba31e1619c4063812914bd031e3568182807b00f406384ab01d60f6c0a440e3895e205a063c1bb018e06ac2c98591007a022c37087070b8a0b0476a830b02d20f4407140c787be031a0d5c1bb06160b0401e808b00263b540b483d3095e10dc1bb81ab059e104c3fd83d19ea60f421e9c08b0baa09140758993065a0f4a185c1bb0582129423441bb85820c2c0dd83db1e6a181430083310a121fec50f8cf487a31edc67f433194a60cc459e815919110cc60ad8a5481c71fec1c380e283771814075803d0293004c1ec40c782920dda01ec605007a39dc1ea83e10296043c079872106620f7c1ed814906ee031c0128245018a06ec51685d50bfa28f47e789fd143e1fea0ddc5d50bf6122c3868a3c829312bc74340c78c0a00f40a58245058a031a01ec0130c0a0b0401e8ed50376015c0a441bb81d63c2a0a4c245132603ac0dd83d1057e05221e8c7fb1ea61edc1e8403d8582181401e84699b3e122a1e8ccf7050e0f420d5ce1b1d4900f63028601048a0c2c009860305820afc15d8ed5019200f40d587fb0d2e23c467a84bd04d2206c40782a50ffd00f6512803d13dd06ae6b481ab19e90f66196827887af292c67043d38c420f4a1e8c78f10250cb63978274860b059c59842d982be31a20f1c60508710036140800c802718140094199808e1e52095c25b046d048608b8c20820b1edc2b2806e8027004c21c40718e2a0222037cc4102de31ea02dc9df1436340c0f18d348027016c25580eb048a0f641ed83d1020a11a405580130b1e14842ce85d504f216dc35e40138bfe180402d846908da04141b1854309560f641ed83d1065a0f5c1df820d0baa3e0c6f686a7014e08042fe80eb1e162f642ea85a102560b0416c82750396098c7bf8a0103ba0c1403780130e2a0e1c0388198802704cc503828713c2004a038c275145204840388a1688d3041402d84ab048a02c404a83d10c021164234410580b612ac12283d70c7e150c52381048c7f016c255860107a2180c2398a4708b111a6301847280af1c6c02b8469209e2ec20d5c16502ce2bba082c99306f103ae0408f7480273a0c30d863f0cc6041400980eb03563092341cce314c61a0c5104a5582ce2c22529ccdd163a0584634482d90262154150882c9213216c41782a110310dee0a08dfe86532c640b08c6480b7180402d40c7821e39dc01280c720a10b364fe856882933a9c7528f7f05fe00bc0e5405b80b6052c81f8605048a3a1c19884411d4e297c160890881c733fc5a381671ae1016e30282451326038c7538ea508820b3c70d82ff00fa022c014802f059a06dc02d822681c7181412289931bce0ca40a48a5f01c6291c0b4837b14a50ca63028de7048a264c220832914aa038c1bb816914a73d4c5294a558c0a09144c98de714aa297e0c18a2d0e2a0e1c6cd4a5585823b52529c5091b29016e02d80b094a32fe40ab8c84949f159c6b44a4b997e159c66c4a478a2e3b624fbc51120e905a60b48f7702ce0594578490b99e6242c64d413393ee04ca182c323060928fe0c2835a87a70f4c1bb412b829204aa51ec14b1d2d28b6044838719fd242e0ab8c0a86f7150c1bd4909857e0322112c909071a242a053c225014d285e0018567142d0a1e1438bc1178a099c5e34a2b9d7e24e248eca2b123a2fe41358d128d0704f43414a2b923a09a41338bda94530d6c513c38d124d01c60388d10942f048468d4a138a5a14c484949fb9c3a2792042c13b010924766868bed04da353245ac04b009201145c245b7836e18b450b430b895e16da06dc0db116901be164806f1b0a0c2c6bf479580961e52099c133175204dc5e2491b923a0e3448d49f583aa07440ee49df9436284a4ebc4b709de3ffa466c049008e309a06dc0dd01b522d606d80e101b22c623e3c56719e91ede653816f18b91c5616589fb13ae15962b38a1e89cb005411389f5152a2a843d28a78897b2e646244387870e229a037c30d00dd0b2627484e513bd06666a38d85181e327c67b80dd1436012c0998084811b33945bc8c2f199e319466c8cf7195e33ac65c808d01de099c25e82c9033109ce2c58272807b159401e87c704921edc466871511692896443835a93b307940ec8cb493af275c5b840e381c602444ec85f2943f32740b78c569403011c5004a0f8072037c50749ed81ba27b2503ca07179927864f089ec93ef04ec4fb4a1d83be079465549e181c2278250dc1e703be079450a8d10942728545094a178976168250ac27f03b9284e0f081e91a15283e1898d5e940f2f0c2b38bd4940301240228b56850f0a1c134826b19590b6616c82c1203d27fe6618c7702de30f23d6c38f071a1eb202ac8d100a927f63bf835a826704f409d8133185527ee30089ee89cf13ac27389de93d703344fd804d0105076e0ed8cb281b7036c06b80df1659036e58880db1985033e4f58b75019e2c424fdc9fb13fe27f2443c38f071a221a4ffc0db01aa2b8a4fecb19019e2de24fdc0d701be034457349f7828204d45d549ef859622724f6cd371a422e324f5c0d701a22b92198c33108811c1e04587070e4213da478cbcd175e05cc5a748ef9df2092a3e3c8ef0f8e23c24f0c0d316f1))))) (q (q (q (ReplayFast.packedGroup 6 0xab446346338e8e1d0c3198748903b2e5c6268d511a7e01c469648058166430405a47e398ea056c0b38afe8cff16f433f47739e5a3c5446547078572007a26cc1cb09b11bc6151908c843f14c412481f5043d1ab639686f0801f152c4ea89cb11ca054c19e800f0ee5007e1ad8607003d19fe2df894e8aef07e42bb450b853e0a8c45d401f86b6181400f447d8b4a273a1d4c2a70d5a20144a4401f86b6007c28589cb139214b41d489731c96258a1d4c2a707521a1423e894c87530a9c4a389a30b7e054c1d4450b939627244ba82a7212226cc2d3908f129d11f62df87e2803f007c1ad43a98a5a15247108eaf0e8615d433f401f803e27a400f8987003e256c28583a9212227021d4c2571dae275200fc2bd1046007c4c28257075223e42de85f10e8636f44e9847d0e0e26bc48290ad1f76056c4cc838b2025007e15e881d003d208e4ac8941103b16f440bc2a70a5a388420288138e8639fc7c9401f92ce14b474787470e8638bc7228e7f217e25e400f8f8512d9007e23e852d08b6007c746833512c20e2c7cb909f19f920162e187e384ae0a9c27dc92509f6254a356c6ad1d1d1f1e2d385a512d51e3615682a7121d0a4e0a982931f611bde2ef87311cc2054c22584490a1a160437b40fb821603ea308c543014e0de21d8c3b11da110fe06a843f1e75141e0a986110a0e42022d9c2a30b651dce0a987728ea3249439844538236114a39ec73d02b6057c5ea473d977e0594636471d991a06ac670470f8b86095c387470da0222992370c1e511dd1b2e21e873d1f2d11563658d5287ab119422a42959e4236fc14a40959d1a02c404a83d480e3034c038452988c614a2356c52d1e4d0d162eb85170a360d147ac46658b0e166c6d08014823f0054169811e8137082404d4613850e125448e45898ba6291c4fb82b51e021ca213dcd45193a35a45a18c0d1aae09ec78c82348aa3011c0228b5e84eb00cc13a87e289bf05c40b78b5a898f02f4263848915b9131e38680bd817a0d6a22bc45709be131a2a3c63b04f1137e22b82ad055e22da111c22309be0abc15388c289bf2374151898087a720b41e9882d054e0ab4489422390aa088c40244d7854e1012263c8130556201222bc8dd10aa0aa449b40bd8c1202f40b186e10aa2365c4208423108d0db609c8145185504d60a0813518850a762a38d150f1a34f2131c26314e102f605e84888537050c09a8c5884eb2c3c2638b20817b137c3048dc90c261c6c30484df0b121ab4309829b0bae0a74045836d04ea19942888517017a115c2c890390e3a01fc2778e0509ae1d4214ec29d102e1d0c6de86b68b1337241cb44df8bae18246e484c30a8215ec7b485850b12115c292851b0f8e08a413f84df09de1d447a982d90662045403b8f588fff01fc3ff44d789c2135a40dc1a10b410a76418880b053a207240bd07f108d203e2de85bf10451ffe03b839e8f8f0d141cb47b7853e25a23cac98912320a9c49f41ff845a07fc16343218642023a3c7c07b21751d464ee8cfe8e5f2cdc57c82811651151e2a38b2f0432341a2a3c21704262c920c9c5470325131e2638b168e4704dc618472191f6108c47e471b85b21a8c198466584ee3cf42cf866508ad1c5615788b28e0f2614482810312b11b8655a83968d931524840428b874a0a2a1e3c3c7092d1af639189b508462702356cd6b19ba12546b3416382c633f2355c2010061058e6c984951b2d00365d08d451aae34bc0068c5682bb058c5e98b1f02ba31aa0b1c163177a0564579416382c6055c58546a981ba035c599451f8a3e38d227ec24f09f91a5e5d2817119491a167238e490bc119ee6d38dca81f3005416986a514ea2b545028a5b01f2290a196c52d1c190b2e1968a5a81130b2c3a880888ce339fc7cb88aa89af135c7a9465d876a3732082c1050ba9015609d80548c7f14c435446218a5a19ea241c4830d09070e02481c285fb172417e45ff81161972269c4d303ad17f650a805a89db0c6c27645fb943a32a40f08cbc863f3884714831e8bab34043e38cc88b8b317c636856718c915962b280df01ba35122b2ccc901c233d22a8cd6f194a056c67e42d98aa20b645e8815b17750b662a8816505b115465fe8cdd02ae322225ecbe9182e159c60644779a82293c6b94469994a30540ab8cfc84eb09d405e8278886f084c10b8b0c84c72ae40ad8a56834340ec13181a10451099e5fe8bf104ce2f72209cf8b0ad90fbe295853111bd04a60948cfc87c31aac4ca43df962232a46608cbf0f4a332a1ecc47308ee0f561d7845887a7260414f893687a3238446f438384821ca21bbc865054621ea17bc52d0a5e20d2067c2f7019d0dd65898ae315ee0034587432d82e22e9a037c06f19910c2e4518a08860b28d450542f781ba0fba0bec32d02fa0dd2167c543045909164f689e083c700e401b8d1c82eb2dfc6368175186d06ee1c5883c8357056c0ab8c0082932274090c12102e205bc5ac412196ea05d461441178242045c1c18550825332940b78c5a81c72e5c0ad8b6c818f34fc1828cc680e304dc006403d8a320bda009c1e300e2052c0098ea70c0a1102009c0710296180481f8013007a2e8c1ed80e309de297a038c60500e1024e12c8e6880e300f40098245015e00a40139049057e1b24009803d0c02091405780b501c605241b98025018e) (q (ReplayFast.packedGroup 6 0xc746bf41c3838634f20f1c4bd02ca17520ccc3151ab506060c1812507fa168481d8454827f337c24a8d6c814f029c5e3813f19b505fe18c83131ab903ce02480451705029e0a1813b17f5028e82f8c86811b028c0078481058205b437e80a708e611bc48d83972082174c2f585e9075a0af415c817f0e3a0d6c1228fc5100a0f8c15a83fb0b92103c2af81991eb201e403b84f303a2043c2fe8507005606dc04681e30316056c64c8c9f139a31fa053c6fd0146003c24082c107e605b41b7836b06c60af415c818102fe09143908fc50c120d6c2e985e9156a0454089873311d201f403b8131004a0ee40798a7b1f6a02bc2d0840b1402172414e855f09de056c05385fd044a326464f8c7f03c62732112c35b044a1dfc08187ae8eff0e3449547218c120d6c55a87210e391cce1ad8927071a126c37a8e451266395c04f892e8dfb028c00784810dfa246c1cb83288dfb028c007848105821bf455a835b0572015c08a87ff06521c861c6892312420e9c1c6892b12461e1448746fd801e120416086088d9f03946f445779566299208fc9fd0e39028e051811f2082003c240846f075a11cc2f485eb0ba60e5c160816d057a0ae40bf89fd0e3a0f8c40282b507f61724207855f1eb201e403b84f303a2043c01581b7011a141c0ad8c1f16d631fc63b807118e5141e6a68c491a76141c5c9445f9f8a015a08fc00f0902028c1cb811e85cf159c628411f93fa0ca2051c00f09020b041f9816d057a0ae40c0817f01463f1430485d30bd22ad408a811306b601fc03e807702621ffc015802501e63ed41228a01023e0dbc057820d056a3f6420585c909ee06dc14e829f0f5e02340f1815b16d6117c63b429d8006070c14e8c491726141c6a6429d892a184a0e1cd4f18962e540388d2a823f003c24082c10c122ad408a87ff0ba6044c03e8fb501e600ac016813100fe0d6c08f83291fb2102c2e484f7053a08341af824500061dfc0e1849504eb056459d41c396ee33ec13a81c3196d0a76007848107e605b439081b30efe0b9c3998613092a0a721fdcdf5103505360a186fc814705fc0c082b9057a003c24082c107e605b402b836f06d60dcc30485d30bd22ad438e835b0f6a0ad4056835f0792053436783fb1dba184c0d08fb5000615dc0ab8bf51696028c5fb4577983a2da40388c7086bf0a7c3d7414d829a0f243bf85770f660d7c0ab85ed0c251ed602b800f09021c8438687b507f63b243f580ae8f6b0f24386800f07e605b43bf857706be055c3e4840b0c251ece3bf857702ae0f5a390c29f05521c823d7c38d12cd1cce39988c48eff318c24a8c868e67054c1c688ce8e43230c1c688c08e3b122430c470582be2f0a194c67b06521ab60ad8167160919ee59c8c8502b23362309cc6316ee33540518cd686bf184c1af461994a233622bbcbf9176e2eb45fd8bc7092a23d22a2c6330141141e0388d28891312240ad816517711226632815f179910be39e871c884739dc7e2841887eb0c642ee43c998fa2fac0ab8ccc878f04540898f2b0e090e2618c842e86e31e34494435f97f609ac68a435d9ada0fd462740bd87d60d7c1f6409f871a126c37a86f31c8a19ea020c73320fd003e38383890082027c301800f134a270c4d989cb0cfe0e7204fc389156a003c0208493072e141c4c789a5071a270c2498489139618cc6e58d691cc2368c0ad8c9c80830e243018707001e0e244e58931008226cc07f849308721f2c04f8465077a28bc05e409f8e0e003c4d2893100820e342a5849308720e5c4c783370a5e0d7404f829f0aee0af4390435d9aca0a7c04fc2b912e901061c48463075e1c1c249800f0af6367c4c788d720d20e5c3bf809e801f003c1c48371008224cc85f86ed0e9241fc73a404186e21c1c1c4800f008224b43018423127901061c4800f05d63eba007c3890c060e241b88707001e0104110803b10460f22110c38d0b7a38844258743136e391485f404187121c1c0078371071a0f1c4e080411b922632020c5bd1c421d2430a87470da21b142e6838d0a96124c19b80411b6e1cb46e78f46801f1c1c249822109120e241b8838d0a8a00ec4c3829f001e42e41ae8d688a8b0dc4383838904423d042498489156a16f42a585f10e86391485f87470da21b141c68493072e26445688337008214bc356422185720ebc1c484630af61c1c2498d9f20d20e5c1b8877f0442266c04f88e48443152c2de85f10e8e38bc11089611c562312110c5bd0a9617c414f845100821ebc46587b304422652211c38d10950dc61c48603124e108c4d882b906e2259a211c9270712108c15c854508da42e44d887b90f6a259c469907f044226aa2a2c38908461c1c24989a7131615ec23183af072e1dfc4699069013f027c5a04423924e269c38383890c3211941de8423092610e42a2899c877b044c1de8dcc8c33186438344238846267230cc98b071e0f1c4ce45078c060e221e5cd69092a337a1e3c423078d0e2616082e10e0d0dc614f8506808341fc3a486150e8e1b443628e2f0aa6153c7ce846b00820e241b88db70c320c5c02581e701a610947e543c992e225f421183ca878f0f1c1e4482d855a0a7c4c24715854e1c5214ac915052a054c499482393aa27048598da907910a5648a893b11d20a9c14a450784a2141a285c8230a16245a411c2a9053e) (ReplayFast.packedGroup 6 0x1c8c668413190d60924437402d8c1206840cd8e77027e003c3a083310226045479585eb005a00ac03f807d02621c2c0cc82e306520c640ff81b30f123d6c2fe819504660d6c24a83df0356011c0608c2c8357036c7e5843707ad068609f860908ca367c1de419b827e18240cd857b1b92044c7f38114833f01e403e8fe4833720146cf80a683030604440419984ea26e40b3815b160d065600782c68303054c44f417f8c06123a0bdc6010c1104fe300800f091d049673b8f2b022a01fc0514037871a00da091c8d9049223fa079c30514c103360e881d300fa1fe2039c07308450306060816702b62bd2060caf702c23062053c115022601dc830408d8b7e0232051c3b5082e10642e4872680e70eb41e3405f80e6017c589407382b6059c580405b996e30b402d8ccc80bf058463040558b3e106a01ac3cb1ad900be65f8cb700b630b2007c02f001e419401a845f001e00bc2428fad00020e5c01a80a3065100de3c687b706e100d6000800f005e121416086090036410401a8e77030500d6017800f00020b04304801b072e047a000c00f005e4194017800f0a6e12141da84ab0002106420b85c9006a045403f8726806b0004007802f1d12121402b904103050006017800f095612b430384851d1214dc24985d702da013c0928e770a3e38d438e80570a2e149428d8349069601cc1a29043045200c403d80cd0336067c17280550f1e14f40ee83fd006e10340ca88b50cb6197c330862f0c3e017c01a8001169a3624601408d8b76255a017c02f0582003c04680a701820cc40798f2b02461822079c0e71cee37a43ff810f004a0ee405780f30835030601782d8814f0234017800f090212bc19882d91cee029c0608183082e16342e48ba320822a5c0e482470d4d03ce2c284c30c1102360178331011a00bc16082d90c12048c0898115005a00ac012807f00fa01dc05880f3015d048e55a90b9100903ce26181b701e5047660881571941041e18c830d1b0d03ce7b58e14811b003c240802f096210cc795846880e3301c0ab8c9480b701c45bb402f801e00bc25682c10c1217a402d808d095a003c02b8e771f8a060c367841680b70dac7e482db1fa211bc3858025021e10d2017c05b005e181c046805706523f14051c35b027e028c6358161163d016e02d82b9011a42647e2802f0c0e17a42e9808d0582003c092817b068e1c744fe872106b60d7c3868180814704fc24a815b1945016e0469099005e0ae4303808d058239dc38e89fd06b61c841af813e805f0ae40174037823a08946c883171af500be00780a301e639dc091804f005e0b0430484ab092602341f9816d00aa00dc15e817b014a091438e805b08ea0efc0838d4303ba0ff40ca81ab0cbe0c6c36e81e1085600d46094107801e0eb41df871d048a01541f9816d07da161420a90c903ba0ff40ca81ab0cbe0c6c36e81e1085600d401c8c0480b71c7412280550926003c1f9816d069a0dbc05681e30bda07bc45a80830612016c0ca86610d6a0e54083803900be05fc1188be882ff11340ec8be080b722d438e824500aa184c03189d900b600d401c8bc880c71c1462f405b80c63d5c1fa8b490786041a01bc00f011a028c0798e7705821824255849302f605fc1b78475077e0eb401b80071f6613ba01bc3fd00b600d401b847702b62eca0bfc08d005e0b0430484ab0146013c00781231cee03cc0bd8245057a0154106849307e605b45ec81a108ea0efc1d683ed0b0a105402d832509a61e3c04181d5033206540eb865f03c20c4c0bf831902b632420f0c6dd0c3e10ac0248045171106665ec8055050e06644b2861b0bba198c65d8d391961016e1228055001e0fcc0b6805b07fa06540eb865f0dba06ac18d861f085601145ca816516a106ae39e81ab191906861608609001e0494027846706e602ac11481a10c4e148c10083b700620b4429e840c83af12245284199833233c418a8ce483330c641898ce6823b0c6418740f38332028a02ac05511a20fea051c0a3011a4262051c2bd001e023416086090956105c017849300ae060c053858d0b7217240518795105a0a52051c057001e028c13a40a79cca0f1a051c36d044e029452389f701b633bc1f9816d014611d480c81130c2203a40018db503ba103c0ca865b0c8a04741738c4881470fcc0b683bf07c6028c087802d004a3d4418040a380fe1152017c2c10c1212ac249808d001e0fcc0b6802f1cee102c05381d71746186415e8d210792028c18c80f308ea0dbc81581950cbe1b743d8842a81e72e8c6908493077e119c05a80b300f2009c0d981cb01e611dc1fa85fb03c207941188bd68147028c66d4477806a00dc5eb41d7805e066673b808d02b900be046802f1746060a017c2c10c1212ac046802f05821824255808d001e06642e483c702b90666007841700ae0454089807f1d3100be06d82bd001e105c24983f302da0efc73285c90816015c1f1827506da075c01781b909de016c0cc436d82860db222ac0db00fa04c427b81d113ea066213accdb04ea321a0ccc40f032a197c36e842b06320662207cb15119a33ec01984ce805f00bc015830100fe043a205c50b105a1c520f1c1e308ed0ff62e28a0702be0f5a1fdccd1027a05045e7430f86260c6c6c0406380c6012c0228b9c80c7018c7ab429d861e0c546ba4225862a))) (q (ReplayFast.packedGroup 6 0x1c0445340f191563bcc3b940e78ce21d0a05fc5bd113502de02b871d010a22b40d08549012a01d475b8e12816b13cc1a240a9815221dc457887111522212054c8811156225c34a886e81273d84049409591260e2c4454091906a02444214085a0820212048c52f0e8e1d0c3688e7f0ad23a6c0dd4085811204b47f3812e8107124c35e406581ee12fa02ec4a91cf501267118de51c4100560be8278801705144e640098a7609f2002c005096e13bc56f8fd303de001600482b5000a019c01080af03ae1d6a004c00500160054029804f0b1e166c2d6864b0011005600a80050042012416d81d68093002c002806d0b3a01247f6875b04f200b2024c005001605040298051009a013c25b8609002a03c418590511c161dc200ac75b0009002e00280530942166c2c785ad009e12ac004ca410f95001602e82b500ca3a0405f8083202a00140058009097602a40da81b90e260784040807903aa09941d0846d203a012400a406580ca020e002800b0012163c2cd811f1fda0c8c508841e80bb0174002800b0012148428984bb202a08b404181b501023fb45398f6f03ae03e200ac01500722b8455689cd15b1020e02e85210a2608b480a800b0151017600480050b3a161c2cd800b0b1e37bc558808300b901960058ff900120d6a02ecff906b500162908513202a0194116819b017e02d407984e5042a084c46f80f5042600545438a33140a3ccc0ef80050276229416a805c80cb405403280b5056a020c005859d04f209fc2c3858f0b36005416985950b6e020425b84b90012182416082bf203e0c045188a0d0d4a04042fe81d902363f4c1df808514b5019680a800b0a42144c11480f3174601940ec8fd3157a28cc52d82cb1e66063a041c0e7001600241b581e3012a11ca005c0830012024480a800b056a3a0405f80b71cf6005401c81d71fa62a8455e8adb155e28145658a5b137a13143148234801700240488083202a0ad425d81091fda052c1ed8a1100f6020453381b509ca075c4de800a8213275c07880f9802a3f4c5508ad515b640044de81430ea6283a07ac4b707a103ce290851304520054169829481e329ec1ad40b58b3a12ec13c81b8812300242ce84bb01060ad413c802d03720772041c17b001312b42558607001212840eb90151fa62b82005cfd301f1002600584a101ea40742338009012239dc2ce84bb04ee020c0da80790169020e73b859d04ee0784080901d077e03c40a382310926005401c82d3096e12ec25c8083036203cc80a83331fa6073c1838adb141a2a241f985dc81e739dc2ce82770362051c0788083041a0784080901d077e08c4249801505a612dc25d84b9044a405419989bd060e0fcc0e78a0d0402076c07940f58016128414e85210a2608a407a90151fa629d452d8a430a022aba07ac5210a2608a416881b10942166c2c7841901ea124c00a82d3096e12e41129015137a04e405580ad0c4e0424751903c85a312ec0db819f08ce406214ec59b0b1e10642ce85871bde148473884b709722e8c1858183060e290443487f7113221f40a481531499002e2c7859b0b3a161c33284a11bde11d41a681d9046200542ce810104f240542fe8fd315b629d4519800b14b5077651188188273166c2c78419027216742c38def0462005401c84b7097241040ee818301120efc1838a3b148217744468ac9143102a655d801515c2280c3d28a84810733bc0d89007010602a431342138426085c4f94085802a0b4c07680850d05002e1e1800a852b29744738e0911bd085600a89f914fa085455e42879c323efa13ac45b08ba400a09cc641027107860f0842114d908c600a8313062a2b32115c61b0d4208aa112ca951492056c530420b854e1f1c7094201802a00e47e589d903ca3bda0f7c9ad14dd078e74582b51d0107860a2814314c5077635182b508e9076e5068015007201942ee8ad8827329b409c8a36809301240238a3883b31c348088a4502be28820ebcab30aee27c40b08a4483a7124c240801e83a301b403383a0836712540b3872e835707940ed4175804601a4088414985460abc441414180da01ac27a413186320a72095c6810256082a08fc3db087103860a081aa80b710741f5402d805a389c070860301c2016c08f8131014f201455a80a68263016c070811f001e0b64740813100c71c74217856700c504c63c780b51b92123a08fc02d01c2176442982031ce2164c08f8e3d010e01f4316411f805a080c73880e110a6016c8058e3d00c61c7431681ef0ace10ba070c02d05761822066c2a910e9016e02d859d005a14847384087822a0f9474b405b801e00b40a482bb03420adc2ec8f8100ae0cc473b8fc5033218242f4803b0e3e03340dc8e2106b61d1c1f786d102620c641c784950bf60184070811f00b501863f18b2a80b70db402d8375018210dc01980870c1e0182098c549026215b20a4c057005a0adc00782bb0c1200ec04787490c2a06cc08f83311cee05242b381d1022a3d6c51f817483a3003c0e4c463091d06ce35f835a819b03340e5807d022a3a5c23185c90919017e02f8b34835704dc0a28c30834321e42df88ac833740246dc89f0832b0ab4157886082e7054c440413f983a05cc5b4411f81964304064402d8c0204fc01686091b920e5c6e4811e80c71cac031815b02ca2ed209ac36d026a) (q (ReplayFast.packedGroup 6 0x24cc0aa823f12761f7c55a892c847f389411f80951266176c2968f970c121ce43988e611bc60ba443982c511d2249c0fc8900847f02544998605127a0fc411bc873001e206200cc5730031025640c800f10e608fc1ad8185012a1bcc513849a812b08dc49e8e55047e09042ed82470dea39fc04a42479032003c439835b005a24b43069087126108fe12086071276025411f873084830bac120893d046e1cc4123424184821cc45158e5484830bac120873b048f28ac7d7893a8483185440c800f10e608fc1ad802d1d1a39b211fce79046f369c72e4235830a053c63541e983ca07a42b542318c061d042474171989e05bc66f4167811237ec0b8416598d6322c0b28167177a2c2c6fd85f3011107860f084091da9089618c81450c39086e16e8b62842b12546ac4213994a129c64d420b82a61e1436985790b021bb4323850d0a0a1a7a100c5bf0c8507be045863483c71da41e6876c83c3050439f4001893a00020efc53b1d2619d410d41dd828204ba0dec3850d8a06f20edc64d1dd507660ca84b083af0a9c2f281f7121a0a5c37686ba83530a8419583cf0e621d0c6e0419b9d7a066c065411584b606a203dc11500f50756407887f1091073e4098e5a83770814355417197a62d540b88bbc802303541bf8010835f12740ca41a9835e09da0cdc09901cd0656303800082e705440b9419186ba358a0acce03048e0562000c4ad0001021e0a88153110500160028086831f001474b417d800a3d620bdc005070505660028240829700142f74147800a06420a0c0050c6d04e600286a68203001439440e7800a149a054c0050b41028e29690a68003000405180a908ba2132054c6050146216c051800108ce02a407a80e7015103d608d844e81cf169c70987311cc208fa054c8450a5a392c41c40a38c0a000422e80a30152274a051c0e7015204e4000846701ea028c3a18e4502021b9c4d740f581520be2073c13902a202a4000846701ce03d2080d09512dd03d67e18efb133d02a609c800108ba050405480f50572227a054c00108ce04e40a08147015214b472581010bea25220a3c2b9028d02a63a18e7f0151051e2968e4b1121050609c800108ba119c09681a9025a384c3988da71cb6254209cc9e9000211744ea800108ce050409c8e130e6239840a385a30a5a04e44b882a70ded051e15c88ac8283119c09c8e130e6239840a88efb0272384c3988e611f86268209cc5a7138104b60a8832c823716fc41340f581ea254208ac2a7055e2312066c115019a21b208ac00f0329044e24984810e0d04160a8884f12f503ce15782a710c501ee4c282a311c5000630280f310b603cc03d800108b6274c4cc89e912b20ce42df82b9130a054c3ba40f38c0a0414000845b01e62132084ce4b107503ce07981058c0a0414000807b08b627544a882b901eb25e407a82a70ea10416302807b0a5a0ae407a87311cc2378c08082a7052504064c380f99c96259a07acf971d7e0a9c4c1407b800201ec42d845b109a1814079c83300922172078c549069e3e5a03dc00108b6181403d89d3115605444f489990672112c073c6ed0e92028e72d895880f7000403d860508b6028c4ea40c5854e0e447cb856f0aea41ca051c95108fa17e203dc07b014502fe2c5859300e62f2a051c605111222b4726889080f718140a8832d02a201ec2d289e280f7384c3988e611f8626c203bc24900c101d600285d9065e3a5a031c4930e0d000603180010c0a2172031c063203a00042a48475094203e41da84190b7203d2015d01d022a044c03b8025018a0222000c063203a11d424984a100020ae403d801e8003000401580630942407430281051159000603184a1203a11d424980bf0572000438385ff076a106420b85b905da01d44f289fb099101ee71a80a3069601ec3ab40bf8056018c250901d020a22ac44b843b10f101d677980a880c7018c302885d00c601d442d80f30e62369c2ae85b5105d01d6031860510ba018c42d8075016f17e441340638056018a054c20b1f2d025603a8e128123079c7e5402b88ea024425080950056040204ad01d082e0c94051402b8c0a024425084750236081c2498707015218ec04a8f5b022200ac01283bb148e26c44cd838b119219ea04ac00509261c1c045901d0bae025405f854908b237bc52385b9142617c43a18dbd0212039c07880b702322722078cef5054e1f1a073cc8b2056056459f4095800a022c2eb8095017f16447ad9038812b138422c8a47017e15242f887431cfe1d1c3688a1301e215a40a48377012a3a6c43340a9a03a04540898077005600941dd80b10a2e396404488ad0a92081c05f80a90be23c0c20580e682371e3c7ad82748213308c57d8159186902de4a188bf029e09ba048c4750122042408d84e110b60bdc07987390da202dc419411b800217fc27741098572124c00f81018c0a217407cc80f0a9203d642d8eb701e502de7cd883a81231814048885d10b620ec07980b59c3e1e42048c60508ea024423c80b7000a022c1da863b00ae116477880b4816f02dc72884e113d214b470987390da2266c7cd89b0816f02dc4cc871d071626ba05bc0751c2617e43988da70f222522048c4e1016e181442e880f0a9217c43a180911cfe03ce70985a7108102de27084750942181405b863b00ae08dc04281a31156) (ReplayFast.packedGroup 6 0x10e2e985b100420eb42e480a904c2097c55a817d1d3e0bf400382091796039c20383ff01320ae4044815d0ff500c62e985b1075a1724054826104be07b455a85110bd62044014807d031e09cc00382b71d3d00a627c85c1056e072a010c5b10c0e180c0108da50a22090c7c082b70b2601ac0758f0b09b1008615c86030c0e12340218f810bd62ad4010839700523ac438f81b7010a067c0ba40298b62174c0ee82b70c06181c2468f81156a06e401880290166032c181808910d500c655a8607072e174c2d88051015209840ee82b70c0612347c0803100fe3a7c28d812b0136022405381758ff6289438e412b8e4a03243c784dc80ff174c70d82ff209201fc00286b0804316e42c9803b057238843a18e451ce6180c303848d1f022ad401d81b91cd20c0c0e18807004221aa021c04304b216c43038603098601ac13b80eb1f0206d2021c60700860d6a010c1510e220082021c5eb156a181c30185d3056e09647c087db1ec20ae40498e71091a019428e820902ea09dc09581b5023e020403c83a10202010c044888701c200320e1c8d90c0e0ae42a082b704063e044268eb10e3e407c7b08e71005a06dc130807d024e022444f41bb902641fa0afc15f19bd06ce00783a702e6171a0d7c5410be616220cac4b305ae087431141919c5e14bc1ab809d1e05010e0218cd282f70b5c3818e2f0c2e37441a940e581ca05ea05bc605016e217207ac0f5109902de0c8860710b6169c05b4191886621020bac6a91992036458f41318a3a14640728100821f1284086c4ad095602c2005c00b035d03c600581ee8163002c0ec400180160002057c00b037501de005819480db002c2a3405b8016016a035c00b098d0056005801480d3002c0864067801617fa02ac00b040d014e005863c80a3002c31c404f80161072026c00b077500c60058030808708546ab402f80160f8c08586308043112c19c898e8027095c11f400b821e1f2c3dd800b0c0e043c034806d06b61104017400b809a014c0058021021e01543ad806900ce01ac036801306b6010c383876b0ece1de43bd8e8f0d8625fc3a1876d1cfe116c70985a70ed1010e3ad810f00aa004c028804f00861daa028c75b021e015400980430ecd013e2ac875b00aa004c1ad80210016014c026804f0ef21dc429682f30d86360c1c5876508ce11740ba81e30f26057c64b404f8eb6043c00980438586007a009c2e1021e1f2c08780130f7600be010800b00a60134027838d04fa086a011c38d0bc500860c882b90eb6019c0108043015e0644007826503a20d6c005806900a60144011804f00d601b419889eb00c2072402f81111eaa0f8c0f2819902620a4c01780c106520a043c181b3042e2c3a017c1d1005d010e0c882bd03a2010c017c05500160144027804d0a0e043c1ad806900da11040e18495005e3332021c60101e201dc3d387f30eb6082c02187d480ef1d6c1988077200d010e2a4875b03a20d6c00580670042010c05887ad0d5a3cba021c10f03a20d6c2328d9f0f7a0e34021407783221d6c007808b00d2008c16c84c30222367c03b40f18eb6180408780f1054e1eac3cf83e90b4a1e82078c60103a603c43d541d38eb6180429680f10f1609043cc41d18926043c3ad87070321043e02a8777009a043c240804f0305072602b875a821f0154026804f021e41443bb419180aa1dda087c0550eee18243ad82b903221f5408787bf04161e6a0c8c4850a520ad2087c60900161d6c034802306b60e3438e832902222ad480340438eb6010c3e087c507521e72021c75b10961e7c3c386950f99002e03480230016043c165400b8eb601a40338023009a013c036819105960444021800b0306044c1cf40778eb61fd43d4820b0fad010e30390b908da0742005c07700aa1d8c3a680230eb606441658265008601340368779054e3e5c39c870305a2405c7aa822700be033c0308199034607940058edf0edd0646165806900461d6c0888067004202bc03b804d009e01b41988f550322060c0e9839e832301543ad87630ebe0a8c0c8849f03a22ad423087790eda054c0eb419180aa014c027841703221daa03bc0550eb601a403380230042013402781c903060adc3b082cb00ee043a165c75b00ae0b641b5900683930ae402a82b70ec201543ad80670042072403bcf61015e01dc3af41c98eb6129c016405585aa01a43ad806702da0b2c011802105a6180402a80b100ae04440e4860880ab0b4c30082cb02da1d6c034806d0c1200b48588ab5091a05d4221805504f10b56026804f022d0b2e169804d009e0b2a169c04d009e0222168c051009a013c40e42cb8942045a15ac06900a6013c03684850886105a14ec54908250a566ef85f080ab014c027859300a90a4e021874f0d6509f617a8d8284eb152c855426f99a631140b78c8282571574095425ba15e1782120c2a7215e3e4211fc1f7054a1b2c6ed42378a960cdc1c58384837b154c05c81bc816b02d47314095812a24cc11b8819001e21cc0a88e5d0e8639142878c6f1276247c55a8efb125908de49e82370576245211bc23f1276236c04a8933046e247c19c823f1276180c49e8247048224e2123c6eb0e8e43142234241896608fc49d8603127a15241c7852f012a24cc19c85cf1c5e373c6ea901b03e60d4445c4237846e08fc49d8e75012a)))) (q (q (ReplayFast.packedGroup 6 0x8cc5b280d30dc1047e6308c6306b6036402b862b13fa319206cd01d0d46306457e8137042e036446588e50aaa0e3c79740ff9ed21c6a06cc0d9042e1b82040c16d000a02040b2816d0c0e05fa070c60706b6180c132800f005a038400280810242322c14f8881130e196408f8ab512c103863038265005a01543038265005a003c1ad860301c60f54070888111120a7c1c783971ad10386132802d06b608d44b68961130e03fc1c7881512ea049407041218c0e0994016800f06b6043411a889e823f003c040809519160a7c4b681b312f104360028978821720ec42e884102360e744264109934e259c100894880db01b4294901c820b2e445aa826b1701040610b880681e305440b240eb9bf63b4a072c339071e411412340e388c608c43be40e1872e303206ecd3d03ca353a066c9a91a1e09b46a840cb97ce2f8c11c8b52815b01e47f5407584063e547b080ad0406089c33e8f811ce201440db858b00fa01d2059cf61012902b62ae822713ee09fc37c82bb0e3e0adc0558169101a3d4c413885d126a2162055c10f0c1102a61ed811f210e2ac2053c16d02ca059c0ab815e81473b84158409f9b3e2132034c461109a027c034885c813f0aec236885b00d221744178807013e1fec162880d0aae20ea04fc1f7054a05542f282e9052e1bb42ba873b0ac5026e2f287311cc20ba2034c80708c22134034853b021101a6236885a80b7095c2df84fa809f022c1d8854301163ae40278205015e042c02d404f8a863ae4114822d036202ac056804f00d1026602c80e2811b003c06640878a4604c2042c4a900ed02060c08173029e25e203fc00d106501ce0a4886c8087041402140598662425c2f9404b8b1a165c20c4043810e2282008c30d0021005e371866e801b20ec021800d10b60164726884c801b010c42d807300b220ec00680950b5202d2006c04b100e3d8402c804b0eb21d541df807f1076005c41780810a6e046c006835a81031d643aa85cb066e152c29781d5108e17c414e87470e8a1b143688381070a028c41382f101a6079c42b84b30b4a373c852870f03fa07ec12583ab0c15012e1d780590bae20ec2a58017010a022c04080a90b72152c29785f1053a1d1c3a182491cfe203415b882f054a3d942b885e0801b152c0258f8f0019021602c804300fe20ec04a8dc30e62369c74788470a6e1822040c00912bd016603f885c809714bc2de829d1d1e1d1c36880a303ce0cdc2a586c5070a034c1c082ef009638bc1aa87431cfe0a5402c846b084a08aa03fc601008620ec2a580170a5e0d34302839705821fec15f82bb101a0cdc42d835b105e172c76d81f904e101ce41d88410422215a029c2c51019010e30180319076152c00b885d0c0e0d6c018884110ae411c19d86b88063217442b8031100e12cc0298da50a2e412c19b854b0085014e19b854b08c6010e4268005048e3d9441740318b9a0cdc2a585410af6213412380311b9e215a018c3370d8a1b440c8872d101900a62d78820804304346fc4017871620ea006c38f0a5e152437987170e62125c24d856d0ad23a6c18e814301ba079c78b400785be02ba002c6070076001400389b706b6210415c8897030a027c4ce400791b6001c01d8549000a173404a86d9001a17c43a387450e861c0c33c86d10d5e391401083a70a060d8422387e5049a0954129833f06820adc738879711d625541018017117a19b431f870902ee13ac0e34021856e0ae444f80070076152400685f10e8e0254249800511fe008446c8203109a19f4016818501fe2f4a010c6791e22269a006c03b0b7e254401d85bf0da61bb472b8948800f00ec12c80070b7203c433f400785720adc01d808f0e8639143a386790e0609642e98021074e1f7c22384ff1f023d84738855d0a3214746fd8277034606d403c8101000e003477e8121101a09241e884c111bd001e002849300760adc15c80211f023d8412c8277036a3b743ec855d1bf639c428e85190fb6180c04787431c8a0e9c22384ff0e8a179c3a386d1011609942a4828f00a6123c26d800705da0fdc44d4021939e0ae415b803b011e1d1c1d188ff12a2132c4e887450bce227c1fc89c301160964029400d90d621bc0e08878800f176c2e98efd011209bc07281e901c200d414682b30cce1a32002c03b0c0e152415c8007000a2ad4006835b004214ac014838f131e222441981510d9100a62a48029131e0f844cb8f87073500a62a483391d3a091c4e386d10a2900864e2866b1329003601d86070a920ae40028ab5039a17c43a4861506b6227c42690a11321001e15c8005007602341f98ab50c0e0efc2a4835b0be21d1c3a48e2f0da2185400680070a561524166400786b6139c1c383e113fa0b24271854f0936125c3f38006801b02342a485f10e9218543a386d10fba1f84453899521520e3c7ce87d103ce126c1648007830e062478b4005804200c46d285d30b620eb42e480a904be07b455a8607000a010c17d8007005238041cb82b913b601cc05f8407026600342f9815d0a1209ea006c3970aca022400640058042174c2d883ad0b9202a430380050087098415c89db0afd0016010803100f217240f685d31b4a01f40028081056e010c3038ab5074216c41d680a904be1354266800703e22f2c0dc840707fe0ae40d78089048a04cc006ca250019) (q (ReplayFast.packedGroup 6 0x11e4249805916f633cc67c8c690632019c619841119da0dfc44780491125019e00280110002129c67984a519f20c64634806107e6124c07786488023001403084a7094a00041f984930022056c04c8c9b1942035418c814c80230014240800100b2018425384a508fe11e41f9849300da019c2088dfb002201c4083811d01022db45dd837f078a0f044478893112a02ec6d94081800a055c5a9837f111e224c201843e80cf00141f9848100021294253806100da313414d8c8901be124c033406d80b2124c1098d8d173e242c0a180d11bf63154033c6e51d81004602c83f3082237ec038890b061a019c0ab8c1100222d4a033c30d19422db4008c1430856004436f4061800a000402c80050002120408b8dfb05b1017e02c811680930dfc21f80491129017670987390da21b14296838d1f6e1cb42be84a2808b0cdc0de404182aa36c43988e130ae615d47828448807f00b40c28cde80770014455803f115a068401d908a807f1fec00288ab0a5a0afc43c886f04820aec440403b8b4a229a01ccc41001630fa018c367064d008623c8020804b160c044401d800a182200dc00508e601a423840058c06007442e801b0b9a001400e860706b6180c403857b108200940ea884720fe20541d28745106642c404a803b104d009600e8603004a0014232865c8037001400e8603041a209c00d87fb1cb61d1c3a186791b7a00c441990b10d6e20ec78882b71019006e01c801d000a180c00d80248073007408d88270b9a0014222884720fe1d1401c90b1013e025442083a500770c4442b4039803a180c012c03110650016301801d10ba001400e8025109a00744178833156a2104413823d0b56215a012c5490c0e0d6c297838f004a1b4c0728339218e06b419086ed0d8200e418b8e9d048e0d5c22384971e5e1b4404e857d01ae050c854834303ce07cc1078f171ba61e02012c84d003b181c1ad803b003a0094002803f00ba010402287470e921854319810d071e1b447ce89cf09d21f4c2a490a9041a126c0c6818b012219a44d3405d9322082c4b04041804a00ec303835b008a18cc303835b0076152401280450e8e1b448548081003a010415e8122808b388405083588083227c2a28888804b007401d808101c20254303835b0c060094444804110d6152443c81a11c421d1c3a186d11b7a42a46c78249038901061c78719112e068471087471c5e229c29a8890804b038404a80250e320ae400e803b0c0e0d6c15e804112c225144c688f30b7e095c0818f4d02b63b144c784851c6a01b484c8a4680830af40708095004a1c6415c803b0c0e0d6c1c78041128223b44b68e530e8e38bc4c1853512cd0106303835b071e14bc0708095004a0af438c803b0a921734020894b11d607e4022819512a9011619b894880830e3c38c85410a9217d412b87470e861c0c7178dbd008a010436d829103e6143447d822f1205011612b8103053223ec48181f302f501063a486150e8e38bc1c7852f02b605840208dd706ae0cd471a89a4804b0ae400e803b0a92181c1ad82bd004a0e3c02284f100ba22f42fa8de10db61d240ad86151bae234a02ec549054614cc36d88ea808b15244a088c511da16fc1248f211c5242a2012c961128a1bc4465401d8076020407080952162001400e889f1102080443c401d803a009201fc7a304161f3a012c60706b6038404a90b1000a14fc01d805d00cd007607080950a7e11b430385d3203a007421c8ec9028e3d5420080250ead007615e805f1606038404a853f00be0dbc01f846d203a03f485880050076181c1ad808f048a1d143a486af0c2a01142a887d109320e4c00e8c8118f232440f28060803b3fc40ad801d1a9e0374030c03906f5011601d808f0e8639143a386d10d8a038404a853f06de0af4858800508da1524303835b00c2125408480451fe2056c72b88ff021a254439686da808b2dac63f8c77191e01140f28039062a0dea030c08f0e92185402e849a80bf00fc07080952162001401d860706b60ca402ec38d021100fe07080950a7e01741b5836508da0af48588005007602043038109033240741ad82210ffe3dbc088802501d23ed41cc8a01026a017c03080cf03ca0a3434586910c8a2ba401f80c1188d019e02b836b0e3900ee30189e30c06256c070809500ce42c401d89d50a7e11b44e083a7130e054c2d585a30dde020c21e85b311c9020e301803b130e095c2e886e90dde12d421e89e717ca241c2ad8363148d019e301803b130e020445680e1012a181c1ad809302a627543a0899b0ba2256c12b89e313820e3c29785ab05ae064c4f380671382272c04185c30515024e301899b0076261c04088ad0c0e0d6c4ad8093057a241a049c52f0ba215340fc8be50d361a6435789e30966373c1a1833513aa38d43a089cb1d222702040c0d3029e180c303835b0102038404a90b1030a036401d82b701263d842a4808f1e5e01843a3838f0ace1b44465863f11e503664c3873512c1034e303835b030a317c0708095010242c40b6860301c6318c63080d31ec203642ae40d381c20254303835b030a317c63081e50c060204858816d01c603fc2f5811f041a048407e901d1832011c09b828d0d2607fc0f2818502da02742f9816b16ca193c32880d31b4e1bec047849909361fbc112412180ae2ec416385f3027a) (ReplayFast.packedGroup 6 0x59a026c0bf07cd00ae0b6802a807b003c07240038006201a01ac0af059d00be2f980a9005e015a002c10f005e00141ad80351cde0134083402f80a617cc087805d00b600f4017405b81d2016c046405d8be6291c4fb81070272150c0cd402f80a617cc087802f020e291c02e402f8be6014c087802f00bb03bc039805b830a25da026c36902b100be2f98a4713ee045409c82cf0a86021c04b802f009a028201ec5f300aa096405080711ce20f8c28c81590079014e2f98330808f15840658269171e349411c8d32808b189426f813e8067391473f8f711b55005e00b8846803f1a5c67e4017802e217406b85bd1c421d0c73f8ebf10ad005e41380d7002e1fec00f874b00da21046cf807e803f20bc15f80d7002e1fec40680411099005e41d80d70c0a0d6c0f5801700fe121c4204017909a18141ad80d7002e169442b401780ba014a009c0170026006604a80d70b52209c06b85f905762172009cf610025005e00b801f0066011402d801d0076006404a824f055a3b9439b873101561a2432980471add00660098f610031016e00980191ec200cc00b803b003e01140408e5b0e92195c3a286890026006404a824f003a011c03a901f014d011e000800b002204641428239013205e2022c2bb003100ce00c801700260aec048803b12b604b44a880b3055a16a400e9057004219fa00cc017058e00cc302835b002e00ec0c2801f003214b44df803a8067033c30280170076024400f835b0caa034a00fc017003e0aec047401f807623ac04188ed054e1b2c7664017802e0ae416088eb11da020c48385bf102d005e16080168033259c1c6849b0dea39fc75f8982802f0ae42a6801d0926007c01080170066261c4ad89d503f20a9c3668153003210b2019c54d0926007c01080170a5a135c07c8978802f02040678091013e07e40a98de08027005c00e82bb0006201c06a852d002622c200bc6050006201c06a852d1162239400b807b080a231200bc00311ca0ae4001801711aa201c45880d5007604b409188d30f2202e43a386c5046e367c46540178006201c06a852d1f0a1cc46d38017007600cc1ad860511ca396c45e403381aa14b47c2873b0c2a4334469401780060354296880711620ae4009c8c5048222f2001c045000609244064003800600ec15c80450026217441380d712ba20ba001c0130156004c0b682c70006011400b8dfb0aba025415580d6802f004c00e849302da000c0228017197a30a409b805b094e12946618cc5063200cc80f8245104e0464140838919661b7c05283dd195100ce09b804701b62c4401982191952029465981ab0dad016e614816d13de407c5888219195202946598281104d005e6a58013003a129c252813513fe004c00e84a51a92004c00e8493008a037c0cb865f0dba000c29883890862209c08c85c31872005c06e80d90102134418f4017808a065c32f868f055601843e1828d037e19da001c01302da01146a0801d094e12942498d3b1a7a34c40018cbf01be05140cb865f0d1e1b741c483f3025e30ec08c809112b623ac00b8288808b004c022805b007602741248d4103ea092415780910102076c069409d8026023a02dc01300b60924047c9070106073c475405b8026016c00e810f1a7d016e10682b900f50116009804502260072022c013008a000400e40458076004c00880450492016c040895b055e046400e8c3b021e0a1c16c405b80260044022808f0e8e19cc12480110076007408780c7013a087c15782a90122025408c803980ca00e2022c9070376020a00bc1f50a9a09242988dc30b52302439c81df20ae19e436881a5034e16ec11d863f0ada13b400b81c680270b0415d86050c020d6c01d801304920114067882f055e016a022c2490076011406b82a300b7061465f404584920a946a04013810623ac00988ec8023211c02d804505860042022c0d112ea0a9c02288fd02221cc46f190ad129d011600882c500b50046068852d008a03c44e580110b4a2712022c0c506b6034415682af012a011446b40f1818a1d2a011c2a70a5a008a062c89b02221cec30a90cd134901160628045134903160878605108e124c38380c51386211c44d849101e1031607d80d1009e26cc2d38fbb08f6272c2fc894e808b03444c78539108e124c3028707139615241c5889b018a011408b897481f712947dd405b81a2272c07d8975054e016c4a740fb81a204743a18e7f01f504764e58283022f0adc47e411181a203ee75f89c481e7097407d407381e601ca086c16d1bf6045a084c0a11f7201c2054c1711915001600280a881570014055408d800a0232021c005008501ce0028072820f00141ec407b800a01ea081c0051c6103fe002845281df001411140e9800a115a072c0051211038e00283d281c3001484340dd800a1fa206cc0050fd9035e002885a81ab001447140d3800a26ba068c0051391033e0028984819b001440440c1800a20a205dc005107902860028470813f00144e94093800a217a048c00512b1020e0028904810300144f44071800a11ca033cb1f15f605bc5854037800a00da030c06100ce1d2c036cf5d0daa0fe2033c43b120d01861f98061003a124c437870710190186302835b03d623da024c0cd04cd00462ef87311b4e41fc72d894e800300140088061094e129423f80010902))) (q (q (ReplayFast.packedGroup 5 0x14045801702960072014c025000a022c006802703c1009615d828f001a37ec005803b056e00a401280a105b2007c2f98d4b19fa30546528d6f00ea2d1409d80ed042e22f406688011006202c05185bf09f900a6006800b007603dc76a86ff1ce201ac05382030035009601d82b7001a37ec005855d0052009400080790192029c00d801e8053014400680271bf6002c2c5826103c203ac026807102120b7c01a805700d1009615b800d1bf615747388001033a00346fd803b1e72029c04a880d004a0412013c5d9001626ec3f88a58801b0034013800500b6002c01d802906fa00ec04485f300de00ac2a18a4713ee0564003402b807602242f98067015200bc080400786f2001c073402980e204a2013c5d9001600ec04485f3005e01d400d8128801b002c01d80a10251002e2eb803b00aa002c00b800d005e0222006c00b00aa0194002400b80aa0014241801c800301747b0800d001e00ec00080750be6029a000c00d0002002c7b0800f0076080c73880f700bd003601382b9056e01747c0800d1ec217cc05680c2804f0ae415b805d1ec2009c00685f31fd601e4064400d856e3d84087803b021a025400680a50091009605c883a801b0254023880c800b00a401d8005005639dc0548045001a17cc012833080570014006802900760b64087803f06b50096087802c800b0034014803b000a00940b2802d00520034002803b004a0594302848f00021242012c03b029e054402182ad122100160068005004a18140164025800a0034014803b02061524015833100160092015c005001a00a401d85f30056002c08682d88057040c2a4800d005200ec012c0e3030a00dc7974005804a175c3be800d005200ac2f9800500ad00ae0068029014e00ea012c029001a00ec015807301fe0384012807b8be6015a039c029007600ac0068061821e0b6201ec09b1f2d0036006803d0c0a20bc04a82510052039406b85a90a5a3b8c75487310ffa046c838403d80c2003606b803d06b620bc04a8029007616a415081a90a5a3b8c45487390e6e1cc436886871bc61a74039875d001a20fc41b838d0c4209d40f38d9f108a430c2f18427085206247428fca80e7025441788a900db0afc406403d812a20bc014803b01ae0a840d48ee311521cc44068e611bc60ba415f8850805300f4160800f01ae00a4007883b00da003c42e406d812a16a4007882f0b5e02d400780171f5a207a014c00f105e0254036883f005202ea036c82f00da024c15e80c1101a16fc228406d8b5201b415e882b04b62032036c6850b5e2092030c021002d017615d801c80670e340198e6680b70ecc079405382da) (ReplayFast.packedGroup 4 0x3415d800708fe0d6c00d801f109a269c0c28022803f00ec0aa8041007a0a9c036401b8a5a25e44178967030a00ca00ac2c10c0a122c003400d8582034c04f860506b60e3419e803b0bee035a005c10f00b1001e003800d0bb21664002800b04f2005c6fd80b70095002e006800b04c50036003801500ee003400f803a802b003401d80070956022402980fd1daa0b6405b400d807600346fd8015000d00362f9800d004a001c00d80050042022c03b8ed302d21814085402781ae03d44204025804a0adc7014025801a17cc00380b10037015c05b400d800e00ec0068015821e04a2006c00d000e3b54058400d801a001400a8007010a04a401d400d800e002c00684b10be605a400b825902b214647384015856e1bfa006c00b011600ec0f081288017043c003c00b003602840388007005600a40128005001a009c6fd807b011605040ee8127179601f416f80148037001c0068dfb007605a42f9801e800f0094002808b004e00340158141005237ec005803b06b6001c0b1801f002e00146fd86cf1be609e2003c017000a022c03880a100360eb41f68543021202f41b289f7000d00ae0128005011600ec2c985910056007c0168017029602aa016c59100520094002808b001a37ec005810900ad00ae00680251bf617cc02b85910b26)) (q (ReplayFast.packedGroup 2 0x1603080038006001c300801c80070b0400e40018002003400082bb002e1b1c03f4001803a000400888270002005c15b8003007604640098001000a00e4001c0010572005a000c009105e000415b80028013001442e80d70a92002400e80b7004202ac0138807009e01fa002c0190009003600a82c10076) (ReplayFast.packedGroup 1 0x40028003021e001c089828700be00ea003c003021e0cc40028007001e018c0458009030640742198ea1006202c2004c00b0005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23084 : (runProg 6 (evenMask 217) (s23084,get4 s23084 0) p23084).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h56 h60 h64 h77 h78 h91 h95 h96 h103 h114 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u128 (R u96 (R u95 Z1636 95) 96) 128)
  have u92 := (R u128 (R u96 (R u95 Z1639 95) 96) 128)
  have u88 := (R u128 (R u96 (R u95 Z1641 95) 96) 128)
  have u80 := (R u128 (R u96 (R u95 Z1642 95) 96) 128)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23084 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4758 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1056 117),(R Z6014 u46 46),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2221,(R Z7135 u94 94),Z2221,Z2221⟩,(R u128 (R u95 Z3247 95) 128)⟩,⟨⟨(R u68 Z173 68),(R (R Z4976 u60 60) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1349,Z6378,Z1349,Z1349⟩,⟨Z2434,(R (R Z7348 u77 77) u92 92),Z2434,Z2434⟩,Z3547⟩,⟨⟨Z461,(R (R Z5295 u60 60) u124 124),Z461,Z461⟩,⟨(R Z1814 u103 103),(R (R Z6768 u77 77) u92 92),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2725 53),(R (R Z7486 u47 47) u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3778⟩,⟨⟨(R u95 Z751 95),Z5570,(R u95 Z751 95),(R u95 Z751 95)⟩,⟨(R Z1998 u47 47),(R Z6956 u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2928 57),Z7810,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4179 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,(R Z6110 u80 80),Z1101,Z1101⟩,⟨Z2242,(R (R Z7184 u46 46) u77 77),Z2242,Z2242⟩,Z3355⟩,⟨⟨Z249,Z5034,Z249,Z249⟩,⟨Z1507,(R Z6486 u88 88),Z1507,Z1507⟩,⟨(R u128 Z2483 128),(R (R Z7388 u46 46) u77 77),(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3599⟩,⟨⟨Z523,(R Z5363 u103 103),Z523,Z523⟩,⟨(R u68 Z1851 68),(R Z6791 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),(R (R Z7568 u88 88) u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3833⟩,⟨⟨(R u65 Z854 65),(R Z5716 u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2082 u120 120),(R Z7024 u47 47),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u121 Z2945 121),(R Z4400 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4865 u60 60) u78 78) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u95 Z1169 95),(R Z6222 u47 47),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R Z2293 u124 124),(R (R Z7235 u47 47) u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3418⟩,⟨⟨Z321,(R Z5104 u103 103),Z321,Z321⟩,⟨(R u96 (R u95 Z1589 95) 96),Z6622,(R u96 (R u95 Z1589 95) 96),(R u96 (R u95 Z1589 95) 96)⟩,⟨Z2582,(R (R Z7426 u80 80) u88 88),Z2582,Z2582⟩,Z3677⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5428 u60 60) u91 91) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u53 Z1891 53),(R Z6870 u46 46),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2788 117),(R (R (R Z7649 u47 47) u88 88) u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3881⟩,⟨⟨Z935,(R (R Z5787 u60 60) u124 124),Z935,Z935⟩,⟨Z2140,(R Z7068 u80 80),Z2140,Z2140⟩,(R u57 Z3014 57),Z4556⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4905,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 Z1280 121),(R (R Z6302 u80 80) u88 88),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2379,(R (R (R Z7296 u77 77) u80 80) u92 92),Z2379,Z2379⟩,Z3472⟩,⟨⟨(R u4 Z353 4),(R (R Z5184 u60 60) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1749,(R Z6702 u47 47),Z1749,Z1749⟩,⟨Z2666,(R (R Z7451 u80 80) u94 94),Z2666,Z2666⟩,Z3730⟩,⟨⟨Z660,(R (R Z5529 u60 60) u124 124),Z660,Z660⟩,⟨Z1957,(R Z6913 u46 46),Z1957,Z1957⟩,⟨(R u56 Z2865 56),(R (R Z7745 u47 47) u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩,Z4056⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5860 u60 60) u114 114) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2178,(R Z7096 u92 92),Z2178,Z2178⟩,(R (R Z3181 u46 46) u64 64),(R (R (R Z4683 u60 60) u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4766 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 Z1069 117),(R Z6038 u77 77),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2225,(R Z7155 u47 47),Z2225,Z2225⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨(R u1 Z180 1),(R (R Z4999 u60 60) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1417 u32 32) u60 60),(R Z6402 u88 88),(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,⟨(R Z2448 u103 103),(R (R (R Z7358 u46 46) u77 77) u94 94),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3575⟩,⟨⟨Z469,(R (R Z5316 u91 91) u103 103),Z469,Z469⟩,⟨Z1818,(R (R Z6775 u46 46) u77 77),Z1818,Z1818⟩,⟨(R u53 Z2731 53),(R (R Z7509 u47 47) u88 88),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3800⟩,⟨⟨Z767,Z5586,Z767,Z767⟩,⟨Z2032,Z6966,Z2032,Z2032⟩,⟨(R u121 Z2933 121),(R Z7824 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4811 u78 78) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1124 u88 88) u94 94),Z6142,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2255,(R (R Z7190 u80 80) u88 88),Z2255,Z2255⟩,Z3375⟩,⟨⟨Z257,(R (R Z5048 u60 60) u124 124),Z257,Z257⟩,⟨Z1517,(R Z6514 u92 92),Z1517,Z1517⟩,⟨Z2491,(R (R Z7399 u80 80) u88 88),Z2491,Z2491⟩,Z3620⟩,⟨⟨Z541,(R Z5371 u103 103),Z541,Z541⟩,⟨(R u68 Z1859 68),Z6813,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R Z7591 u94 94),Z2753,Z2753⟩,Z3854⟩,⟨⟨Z882,(R (R (R Z5735 u60 60) u103 103) u124 124),Z882,Z882⟩,⟨(R u57 Z2095 57),(R Z7038 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2953 57),Z4416⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4875 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u56 Z1186 56),(R (R Z6246 u77 77) u88 88),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7251 u94 94),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3425⟩,⟨⟨(R Z332 u103 103),Z5114,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u1 Z1663 1),(R Z6642 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,(R (R (R Z7431 u47 47) u80 80) u88 88),Z2634,Z2634⟩,Z3689⟩,⟨⟨(R u68 Z581 68),(R (R (R (R Z5461 u60 60) u91 91) u103 103) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u117 Z1914 117),(R Z6886 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R (R Z7678 u46 46) u88 88),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,Z3885⟩,⟨⟨Z942,(R (R Z5814 u60 60) u124 124),Z942,Z942⟩,⟨(R Z2158 u46 46),(R Z7074 u80 80),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u121 Z3039 121),(R (R Z4610 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4912,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1300,(R Z6322 u80 80),Z1300,Z1300⟩,⟨Z2386,(R (R (R Z7303 u46 46) u77 77) u80 80),Z2386,Z2386⟩,Z3501⟩,⟨⟨Z387,(R (R Z5205 u60 60) u124 124),Z387,Z387⟩,⟨(R Z1763 u114 114),(R Z6732 u77 77),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u56 Z2678 56),(R Z7466 u80 80),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3737⟩,⟨⟨Z669,(R Z5540 u103 103),Z669,Z669⟩,⟨Z1964,(R (R Z6922 u77 77) u94 94),Z1964,Z1964⟩,⟨(R (R u56 Z2880 56) u64 64),(R (R Z7756 u47 47) u94 94),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩,Z4084⟩,⟨⟨(R u4 Z990 4),(R (R Z5872 u60 60) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2184,(R (R Z7115 u47 47) u88 88),Z2184,Z2184⟩,(R u128 Z3196 128),(R (R Z4721 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4788 u78 78) u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1082,(R Z6062 u94 94),Z1082,Z1082⟩,⟨Z2233,(R Z7163 u46 46),Z2233,Z2233⟩,Z3331⟩,⟨⟨(R u65 Z202 65),(R (R (R Z5009 u60 60) u103 103) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1469 u31 31),Z6442,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2453 u103 103),(R Z7372 u77 77),(R Z2453 u103 103),(R Z2453 u103 103)⟩,Z3585⟩,⟨⟨(R Z488 u78 78),Z5332,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u4 Z1828 4),(R (R Z6781 u80 80) u88 88),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),(R Z7520 u92 92),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3808⟩,⟨⟨Z780,(R (R Z5684 u60 60) u124 124),Z780,Z780⟩,⟨(R u56 Z2046 56),(R (R Z6989 u47 47) u92 92),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z2937 121),Z7835,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4303 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4825 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z6158 u47 47),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R Z2268 u60 60),(R Z7197 u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3384⟩,⟨⟨(R Z276 u78 78),(R (R Z5070 u60 60) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1521 u32 32),(R Z6538 u94 94),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2502 u80 80),(R Z7406 u80 80),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3642⟩,⟨⟨Z546,(R (R Z5387 u60 60) u124 124),Z546,Z546⟩,⟨(R u68 Z1864 68),(R (R Z6825 u46 46) u88 88),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R (R (R Z7633 u88 88) u92 92) u94 94),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,Z3873⟩,⟨⟨Z901,(R (R (R Z5751 u60 60) u103 103) u124 124),Z901,Z901⟩,⟨(R u121 Z2117 121),(R (R Z7053 u77 77) u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2978 121),(R (R Z4502 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4882 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1242 57),(R Z6270 u77 77),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2342,(R Z7255 u94 94),Z2342,Z2342⟩,Z3458⟩,⟨⟨(R u4 Z339 4),(R Z5141 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1706,(R Z6661 u47 47),Z1706,Z1706⟩,⟨Z2648,(R (R Z7439 u80 80) u92 92),Z2648,Z2648⟩,Z3710⟩,⟨⟨Z603,(R (R (R Z5485 u60 60) u91 91) u124 124),Z603,Z603⟩,⟨(R Z1945 u46 46),Z6896,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2819 53),(R (R (R Z7693 u46 46) u92 92) u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4011 u78 78)⟩,⟨⟨(R Z968 u91 91),(R (R Z5829 u60 60) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2163,(R (R Z7078 u46 46) u80 80),Z2163,Z2163⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4638 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4936,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1313,(R (R Z6336 u46 46) u80 80),Z1313,Z1313⟩,⟨(R Z2397 u78 78),(R (R Z7322 u77 77) u94 94),(R Z2397 u78 78),(R Z2397 u78 78)⟩,Z3530⟩,⟨⟨(R u65 Z415 65),Z5251,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1776,(R Z6744 u46 46),Z1776,Z1776⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z7474 u80 80),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,Z3756⟩,⟨⟨Z707,Z5550,Z707,Z707⟩,⟨Z1969,(R Z6930 u77 77),Z1969,Z1969⟩,⟨(R u57 Z2916 57),(R (R Z7764 u46 46) u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4104⟩,⟨⟨(R (R Z1018 u88 88) u92 92),(R Z5970 u80 80),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2188,(R (R Z7124 u46 46) u92 92),Z2188,Z2188⟩,(R (R Z3232 u47 47) u64 64),(R (R Z4726 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4796 u60 60) u78 78) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1093,Z6082,Z1093,Z1093⟩,⟨Z2238,(R (R Z7173 u77 77) u80 80),Z2238,Z2238⟩,Z3341⟩,⟨⟨(R u65 Z214 65),Z5021,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1473 u31 31),(R Z6469 u88 88),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7383 u77 77),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3593⟩,⟨⟨Z512,Z5339,Z512,Z512⟩,⟨(R u4 Z1836 4),(R Z6787 u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),(R (R Z7528 u47 47) u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3827⟩,⟨⟨(R u1 Z814 1),(R (R Z5705 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2078 u103 103),(R (R Z6998 u47 47) u94 94),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2941 121),(R Z7844 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4849 u78 78) u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1135,Z6182,Z1135,Z1135⟩,⟨(R Z2289 u124 124),(R (R Z7227 u88 88) u92 92),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3412⟩,⟨⟨Z301,(R (R Z5085 u60 60) u124 124),Z301,Z301⟩,⟨(R u96 (R u95 Z1582 95) 96),(R (R Z6556 u46 46) u94 94),(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7417 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3671⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5405 u60 60) u114 114) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u53 Z1879 53),(R Z6842 u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),(R (R Z7645 u88 88) u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3877⟩,⟨⟨(R Z915 u114 114),(R (R Z5771 u60 60) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u121 Z2125 121),(R Z7062 u77 77),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2999,(R (R (R Z4543 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4895 u60 60) u78 78) u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u121 Z1268 121),(R (R Z6284 u47 47) u77 77),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2347 u77 77),(R Z7283 u46 46),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3467⟩,⟨⟨(R u4 Z346 4),(R (R Z5169 u60 60) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1734,(R Z6678 u47 47),Z1734,Z1734⟩,⟨Z2661,(R (R Z7447 u80 80) u94 94),Z2661,Z2661⟩,Z3725⟩,⟨⟨Z654,(R (R (R Z5506 u60 60) u91 91) u124 124),Z654,Z654⟩,⟨(R Z1949 u46 46),(R Z6905 u88 88),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2843 117),(R (R Z7724 u47 47) u92 92),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R (R Z4039 u60 60) u78 78) u124 124)⟩,⟨⟨(R u4 Z976 4),(R (R Z5844 u60 60) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2174,Z7087,Z2174,Z2174⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4662 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4963 u60 60) u91 91) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z6354 u88 88),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2428,(R (R Z7338 u77 77) u88 88),Z2428,Z2428⟩,Z3540⟩,⟨⟨(R u65 Z428 65),(R Z5266 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1789,Z6759,Z1789,Z1789⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R Z7479 u46 46) u80 80),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,Z3763⟩,⟨⟨(R (R Z730 u31 31) u47 47),(R (R Z5563 u60 60) u124 124),(R (R Z730 u31 31) u47 47),(R (R Z730 u31 31) u47 47)⟩,⟨Z1973,(R Z6940 u80 80),Z1973,Z1973⟩,⟨(R u57 Z2921 57),Z7801,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4116⟩,⟨⟨(R u53 Z1038 53),(R Z5990 u94 94),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2212 u47 47),(R Z7131 u94 94),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R (R Z3237 u31 31) u47 47),(R Z4744 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4760 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1058 117),(R Z6018 u47 47),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2222,Z7145,Z2222,Z2222⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R u68 Z174 68),Z4977,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1362 u31 31),Z6382,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2439,(R (R (R Z7350 u47 47) u77 77) u92 92),Z2439,Z2439⟩,Z3548⟩,⟨⟨Z462,(R (R (R Z5300 u60 60) u114 114) u124 124),Z462,Z462⟩,⟨Z1815,(R (R Z6769 u77 77) u94 94),Z1815,Z1815⟩,⟨(R u53 Z2726 53),(R (R Z7501 u88 88) u92 92),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3780⟩,⟨⟨(R (R Z753 u77 77) u80 80),(R (R (R Z5574 u60 60) u114 114) u124 124),(R (R Z753 u77 77) u80 80),(R (R Z753 u77 77) u80 80)⟩,⟨Z2000,(R Z6961 u94 94),Z2000,Z2000⟩,⟨(R u57 Z2929 57),(R Z7820 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4804 u78 78) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,Z6114,Z1108,Z1108⟩,⟨Z2243,(R (R Z7185 u47 47) u77 77),Z2243,Z2243⟩,Z3357⟩,⟨⟨Z250,Z5035,Z250,Z250⟩,⟨Z1508,(R (R Z6494 u92 92) u94 94),Z1508,Z1508⟩,⟨Z2485,(R (R Z7389 u47 47) u77 77),Z2485,Z2485⟩,Z3601⟩,⟨⟨Z526,(R Z5365 u103 103),Z526,Z526⟩,⟨(R u68 Z1853 68),Z6798,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),(R Z7576 u88 88),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3835⟩,⟨⟨Z864,(R Z5717 u103 103),Z864,Z864⟩,⟨Z2083,(R Z7028 u47 47),Z2083,Z2083⟩,Z2946,(R (R Z4409 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z4866 u78 78),Z88,Z88⟩,⟨(R u95 Z1172 95),Z6226,(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R Z2294 u124 124),(R Z7243 u92 92),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3420⟩,⟨⟨Z328,Z5108,Z328,Z328⟩,⟨(R u95 Z1595 95),Z6630,(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2585,(R (R Z7428 u80 80) u88 88),Z2585,Z2585⟩,Z3682⟩,⟨⟨(R u4 Z564 4),(R Z5429 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u117 Z1903 117),(R Z6871 u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2789 117),(R (R Z7650 u88 88) u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3882⟩,⟨⟨Z938,(R (R Z5793 u60 60) u124 124),Z938,Z938⟩,⟨Z2151,(R (R Z7070 u80 80) u88 88),Z2151,Z2151⟩,(R u57 Z3015 57),(R (R Z4578 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4907,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1282 u91 91),(R (R Z6306 u80 80) u92 92),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2380,(R (R (R Z7297 u77 77) u80 80) u94 94),Z2380,Z2380⟩,Z3489⟩,⟨⟨(R u68 Z361 68),(R (R Z5190 u60 60) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1760,(R Z6716 u80 80),Z1760,Z1760⟩,⟨(R u56 Z2667 56),(R Z7461 u80 80),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3732⟩,⟨⟨Z663,(R Z5533 u103 103),Z663,Z663⟩,⟨Z1959,(R Z6914 u47 47),Z1959,Z1959⟩,⟨(R u56 Z2871 56),(R (R Z7751 u47 47) u94 94),(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z4068⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5861 u60 60) u114 114) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2180,(R Z7103 u46 46),Z2180,Z2180⟩,(R (R Z3182 u46 46) u64 64),(R (R Z4697 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4767 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1070,(R Z6042 u80 80),Z1070,Z1070⟩,⟨Z2226,(R Z7159 u46 46),Z2226,Z2226⟩,Z3319⟩,⟨⟨(R u1 Z181 1),Z5000,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6422,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2449 u103 103),(R (R (R Z7359 u47 47) u77 77) u94 94),(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3581⟩,⟨⟨Z476,(R Z5320 u91 91),Z476,Z476⟩,⟨(R u4 Z1822 4),(R (R Z6776 u47 47) u77 77),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),(R Z7510 u88 88),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3801⟩,⟨⟨Z771,(R (R (R Z5660 u60 60) u103 103) u124 124),Z771,Z771⟩,⟨(R u56 Z2033 56),(R (R Z6972 u88 88) u94 94),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z2934 121),(R (R Z7827 u46 46) u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4812 u78 78) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1125 u88 88),Z6146,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2264,(R (R Z7191 u80 80) u92 92),Z2264,Z2264⟩,Z3376⟩,⟨⟨Z264,(R (R Z5054 u60 60) u124 124),Z264,Z264⟩,⟨Z1518,(R (R Z6518 u46 46) u92 92),Z1518,Z1518⟩,⟨(R u128 Z2492 128),(R (R Z7400 u80 80) u92 92),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3633⟩,⟨⟨(R Z543 u91 91),(R Z5372 u103 103),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u68 Z1860 68),(R (R Z6819 u88 88) u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z7592 u94 94),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,Z3861⟩,⟨⟨Z885,(R (R (R (R Z5740 u60 60) u103 103) u114 114) u124 124),Z885,Z885⟩,⟨(R u57 Z2099 57),(R Z7042 u92 92),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2954 57),Z4420⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4876 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1203 u32 32),(R (R Z6250 u77 77) u92 92),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7252 u94 94),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3427⟩,⟨⟨(R Z333 u103 103),(R (R Z5135 u60 60) u124 124),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u65 Z1689 65),Z6646,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,(R (R Z7432 u80 80) u88 88),Z2635,Z2635⟩,Z3692⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5470 u60 60) u91 91) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u117 Z1917 117),(R Z6891 u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u56 (R u53 Z2809 53) 56),(R (R (R Z7682 u46 46) u47 47) u88 88),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,Z3886⟩,⟨⟨(R Z964 u91 91),(R (R Z5815 u60 60) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z2159 u46 46),(R Z7075 u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4612 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4918 u60 60) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1302,(R Z6326 u80 80),Z1302,Z1302⟩,⟨Z2388,(R (R (R Z7304 u47 47) u77 77) u80 80),Z2388,Z2388⟩,Z3503⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5219 u60 60) u91 91) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1764 u114 114),(R Z6733 u80 80),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u56 Z2679 56),(R Z7468 u80 80),(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3738⟩,⟨⟨(R Z674 u46 46),(R Z5545 u114 114),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1965,(R Z6926 u77 77),Z1965,Z1965⟩,⟨(R (R u56 Z2881 56) u64 64),(R (R Z7759 u46 46) u94 94),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩,Z4088⟩,⟨⟨(R u68 Z999 68),Z5958,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2185,(R (R Z7118 u92 92) u94 94),Z2185,Z2185⟩,(R u128 Z3198 128),(R (R Z4722 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4792 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1087,Z6074,Z1087,Z1087⟩,⟨Z2235,(R Z7164 u47 47),Z2235,Z2235⟩,Z3333⟩,⟨⟨(R u65 Z207 65),(R Z5010 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1470 u31 31),(R (R Z6450 u88 88) u92 92),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2454,(R Z7377 u77 77),Z2454,Z2454⟩,Z3586⟩,⟨⟨(R Z491 u78 78),Z5333,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u4 Z1831 4),(R (R Z6782 u80 80) u92 92),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2738 117),(R Z7525 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3809⟩,⟨⟨(R Z781 u32 32),(R (R Z5690 u60 60) u124 124),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u56 Z2047 56),(R Z6995 u94 94),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2938 121),(R (R Z7837 u46 46) u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4304 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4846 u60 60) u78 78) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1129,Z6162,Z1129,Z1129⟩,⟨Z2269,(R (R Z7198 u46 46) u80 80),Z2269,Z2269⟩,Z3385⟩,⟨⟨(R Z279 u78 78),Z5074,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1523 u32 32),(R Z6546 u94 94),(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7411 u80 80) u88 88),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3645⟩,⟨⟨(R u4 Z548 4),(R (R Z5394 u60 60) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1865,(R (R Z6826 u47 47) u88 88),Z1865,Z1865⟩,⟨(R u53 Z2758 53),(R (R (R Z7639 u46 46) u88 88) u92 92),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3874⟩,⟨⟨Z911,(R (R Z5758 u60 60) u124 124),Z911,Z911⟩,⟨(R u121 Z2119 121),(R Z7054 u77 77),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2979 121),(R (R Z4503 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4886 u60 60) u78 78) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 Z1244 57),(R Z6274 u77 77),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2344 u77 77),(R Z7275 u47 47),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3460⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5145 u60 60) u103 103) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1712,(R Z6662 u47 47),Z1712,Z1712⟩,⟨Z2649,(R (R (R Z7441 u47 47) u80 80) u92 92),Z2649,Z2649⟩,Z3713⟩,⟨⟨Z609,(R (R (R Z5491 u60 60) u91 91) u124 124),Z609,Z609⟩,⟨(R Z1946 u46 46),(R Z6897 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2820 53),(R (R (R Z7694 u47 47) u92 92) u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4023 u78 78)⟩,⟨⟨(R Z969 u91 91),(R (R Z5835 u60 60) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2164,(R (R Z7079 u47 47) u80 80),Z2164,Z2164⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z4639 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4949 u60 60) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1334,(R (R Z6338 u47 47) u80 80),Z1334,Z1334⟩,⟨(R Z2398 u78 78),(R Z7326 u77 77),(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3531⟩,⟨⟨(R u65 Z421 65),(R (R Z5255 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1782,(R Z6745 u47 47),Z1782,Z1782⟩,⟨(R (R Z2715 u114 114) u120 120),(R (R Z7475 u46 46) u80 80),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,Z3758⟩,⟨⟨Z710,Z5551,Z710,Z710⟩,⟨Z1970,(R Z6933 u80 80),Z1970,Z1970⟩,⟨(R u57 Z2917 57),(R (R Z7766 u47 47) u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4109 u60 60) u124 124)⟩,⟨⟨Z1023,Z5974,Z1023,Z1023⟩,⟨Z2189,(R Z7126 u92 92),Z2189,Z2189⟩,(R (R Z3233 u31 31) u64 64),(R (R Z4728 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4797 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1098,(R Z6086 u46 46),Z1098,Z1098⟩,⟨Z2239,(R (R Z7176 u77 77) u88 88),Z2239,Z2239⟩,Z3351⟩,⟨⟨(R Z225 u77 77),(R (R Z5026 u60 60) u124 124),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨(R (R Z1498 u77 77) u94 94),(R Z6470 u88 88),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z7384 u46 46) u77 77),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3594⟩,⟨⟨Z514,(R Z5352 u103 103),Z514,Z514⟩,⟨(R u4 Z1837 4),(R Z6788 u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),(R Z7529 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3829⟩,⟨⟨(R u65 Z840 65),(R (R Z5706 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z7013 u47 47),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z2942 121),(R (R Z7849 u46 46) u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4380 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R (R Z4856 u60 60) u78 78) u103 103) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1151 u31 31),Z6206,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2290,(R (R Z7228 u88 88) u94 94),Z2290,Z2290⟩,Z3413⟩,⟨⟨Z302,Z5086,Z302,Z302⟩,⟨(R u96 (R u95 Z1583 95) 96),(R (R Z6558 u47 47) u94 94),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7418 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3672⟩,⟨⟨(R u4 Z557 4),(R (R Z5415 u60 60) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u53 Z1883 53),(R Z6843 u94 94),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2762 53),(R (R Z7646 u88 88) u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3878⟩,⟨⟨(R Z916 u114 114),(R (R (R Z5776 u60 60) u114 114) u124 124),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u121 Z2126 121),(R (R Z7064 u46 46) u77 77),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3010 57),(R (R (R Z4544 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4901 u60 60) u78 78) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1270 121),(R Z6286 u77 77),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2375,(R (R Z7287 u46 46) u47 47),Z2375,Z2375⟩,Z3469⟩,⟨⟨(R u4 Z347 4),(R (R Z5175 u60 60) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1735,Z6682,Z1735,Z1735⟩,⟨Z2662,(R (R Z7448 u80 80) u94 94),Z2662,Z2662⟩,Z3726⟩,⟨⟨Z655,(R (R (R Z5507 u60 60) u91 91) u124 124),Z655,Z655⟩,⟨(R Z1950 u46 46),(R Z6907 u94 94),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2845 117),(R Z7742 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R (R Z4040 u60 60) u78 78) u124 124)⟩,⟨⟨(R u4 Z978 4),(R (R Z5850 u60 60) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2175,Z7089,Z2175,Z2175⟩,Z3158,(R (R Z4664 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4967,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1338 u92 92),(R Z6358 u92 92),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2430,(R (R (R Z7340 u47 47) u77 77) u88 88),Z2430,Z2430⟩,Z3542⟩,⟨⟨(R Z436 u77 77),(R (R Z5274 u60 60) u124 124),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1799,(R Z6761 u47 47),Z1799,Z1799⟩,⟨(R u53 Z2721 53),(R Z7481 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3764⟩,⟨⟨(R u95 Z748 95),Z5564,(R u95 Z748 95),(R u95 Z748 95)⟩,⟨Z1974,(R (R Z6942 u46 46) u80 80),Z1974,Z1974⟩,⟨(R u57 Z2922 57),Z7803,(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4118⟩,⟨⟨(R u53 Z1041 53),Z6002,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2216,(R Z7132 u94 94),Z2216,Z2216⟩,(R u128 Z3243 128),(R (R (R Z4748 u60 60) u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4761 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1059 117),Z6022,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2223,Z7147,Z2223,Z2223⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨Z175,Z4978,Z175,Z175⟩,⟨(R Z1367 u31 31),(R Z6390 u47 47),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2440,(R (R Z7356 u77 77) u94 94),Z2440,Z2440⟩,Z3550⟩,⟨⟨Z464,(R (R Z5310 u60 60) u124 124),Z464,Z464⟩,⟨(R Z1816 u103 103),(R Z6773 u77 77),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2728 53),(R (R Z7502 u88 88) u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3787⟩,⟨⟨Z762,(R (R Z5584 u60 60) u124 124),Z762,Z762⟩,⟨(R Z2001 u47 47),Z6964,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2930 121),Z7821,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4182⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4805 u78 78) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1121,(R Z6126 u92 92),Z1121,Z1121⟩,⟨Z2249,(R Z7188 u80 80),Z2249,Z2249⟩,Z3359⟩,⟨⟨Z251,(R (R Z5039 u60 60) u124 124),Z251,Z251⟩,⟨Z1509,(R Z6506 u92 92),Z1509,Z1509⟩,⟨(R u128 Z2486 128),(R (R (R Z7392 u46 46) u47 47) u77 77),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3602⟩,⟨⟨Z532,(R Z5366 u103 103),Z532,Z532⟩,⟨(R u68 Z1854 68),Z6801,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),(R (R Z7584 u46 46) u92 92),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3837⟩,⟨⟨Z869,(R (R (R Z5722 u60 60) u103 103) u124 124),Z869,Z869⟩,⟨(R u57 Z2086 57),(R (R Z7031 u46 46) u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2951 57),(R (R Z4410 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4867 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1174,(R (R Z6234 u77 77) u80 80),Z1174,Z1174⟩,⟨Z2295,(R (R Z7245 u47 47) u92 92),Z2295,Z2295⟩,Z3422⟩,⟨⟨(R Z329 u103 103),(R (R Z5112 u60 60) u124 124),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u95 Z1599 95),Z6634,(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨Z2613,(R (R Z7429 u80 80) u88 88),Z2613,Z2613⟩,Z3684⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5451 u60 60) u91 91) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u117 Z1905 117),(R (R Z6878 u46 46) u47 47),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2806,(R (R Z7675 u47 47) u88 88),Z2806,Z2806⟩,Z3883⟩,⟨⟨Z940,(R (R (R Z5804 u60 60) u114 114) u124 124),Z940,Z940⟩,⟨Z2152,(R (R Z7071 u80 80) u92 92),Z2152,Z2152⟩,(R u121 Z3036 121),Z4584⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4909,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1288,(R (R Z6310 u80 80) u94 94),Z1288,Z1288⟩,⟨Z2382,(R (R Z7301 u77 77) u80 80),Z2382,Z2382⟩,Z3495⟩,⟨⟨(R u68 Z367 68),(R (R Z5191 u60 60) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1761 u114 114),(R Z6719 u88 88),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u56 Z2672 56),(R Z7462 u80 80),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3733⟩,⟨⟨Z664,(R Z5535 u103 103),Z664,Z664⟩,⟨Z1961,(R (R Z6917 u77 77) u80 80),Z1961,Z1961⟩,⟨(R u56 Z2875 56),(R Z7754 u94 94),(R u56 Z2875 56),(R u56 Z2875 56)⟩,Z4076⟩,⟨⟨(R u4 Z987 4),(R (R Z5866 u60 60) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2181,(R (R Z7108 u88 88) u94 94),Z2181,Z2181⟩,(R Z3183 u46 46),(R (R Z4698 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4781 u60 60) u78 78) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,Z6050,Z1076,Z1076⟩,⟨Z2230,(R Z7160 u47 47),Z2230,Z2230⟩,Z3321⟩,⟨⟨(R u1 Z186 1),(R Z5003 u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1420 u32 32) u60 60),Z6425,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2450,(R (R Z7360 u77 77) u94 94),Z2450,Z2450⟩,Z3582⟩,⟨⟨Z482,(R (R (R Z5324 u60 60) u91 91) u124 124),Z482,Z482⟩,⟨(R u4 Z1825 4),(R Z6779 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),(R Z7516 u92 92),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3803⟩,⟨⟨Z773,(R (R Z5669 u60 60) u124 124),Z773,Z773⟩,⟨(R u56 Z2038 56),(R Z6976 u88 88),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2935 121),(R Z7833 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4301 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4819 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1126 u88 88) u94 94),Z6150,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2266 u60 60),(R (R Z7192 u80 80) u94 94),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3378⟩,⟨⟨Z270,(R (R Z5055 u60 60) u124 124),Z270,Z270⟩,⟨Z1519,(R (R Z6522 u47 47) u92 92),Z1519,Z1519⟩,⟨(R u128 Z2494 128),(R (R Z7401 u80 80) u94 94),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3637⟩,⟨⟨(R Z544 u91 91),(R (R Z5379 u60 60) u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u68 Z1862 68),(R Z6823 u88 88),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R (R Z7593 u46 46) u94 94),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,Z3866⟩,⟨⟨Z888,(R (R (R Z5744 u60 60) u103 103) u124 124),Z888,Z888⟩,⟨(R u121 Z2112 121),(R Z7043 u94 94),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2955 57),(R Z4472 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4880 u60 60) u78 78) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1235,(R (R Z6254 u77 77) u94 94),Z1235,Z1235⟩,⟨(R Z2320 u46 46),(R (R Z7253 u46 46) u94 94),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3428⟩,⟨⟨Z334,Z5136,Z334,Z334⟩,⟨(R u65 Z1698 65),Z6654,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,(R (R (R Z7434 u80 80) u92 92) u94 94),Z2645,Z2645⟩,Z3696⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z5473 u91 91),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1924,Z6893,Z1924,Z1924⟩,⟨(R u56 (R u53 Z2810 53) 56),(R (R Z7691 u92 92) u94 94),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,Z3898⟩,⟨⟨Z966,(R (R Z5820 u60 60) u124 124),Z966,Z966⟩,⟨(R Z2161 u46 46),(R Z7076 u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 (R u53 Z3116 53) 57),Z4616⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4919,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1305,(R Z6330 u80 80),Z1305,Z1305⟩,⟨Z2391,(R (R Z7305 u77 77) u80 80),Z2391,Z2391⟩,Z3505⟩,⟨⟨(R u1 Z392 1),(R (R Z5232 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1765,(R Z6738 u94 94),Z1765,Z1765⟩,⟨(R Z2690 u60 60),(R (R Z7470 u46 46) u80 80),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3739⟩,⟨⟨Z705,(R (R Z5548 u60 60) u124 124),Z705,Z705⟩,⟨Z1966,(R (R Z6928 u46 46) u77 77),Z1966,Z1966⟩,⟨(R (R u56 Z2883 56) u64 64),(R (R Z7760 u47 47) u94 94),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩,Z4092⟩,⟨⟨(R u68 Z1006 68),Z5962,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2186,(R Z7122 u92 92),Z2186,Z2186⟩,(R Z3209 u94 94),(R (R Z4723 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4793 u78 78) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,Z6077,Z1088,Z1088⟩,⟨Z2236,(R (R Z7167 u46 46) u47 47),Z2236,Z2236⟩,Z3337⟩,⟨⟨(R u65 Z208 65),(R Z5011 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1471 u31 31),(R (R Z6454 u88 88) u94 94),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2472,(R (R Z7379 u46 46) u77 77),Z2472,Z2472⟩,Z3589⟩,⟨⟨(R Z492 u78 78),(R (R Z5337 u60 60) u124 124),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u4 Z1833 4),(R (R Z6783 u80 80) u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2739 117),(R Z7526 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3823⟩,⟨⟨(R Z783 u32 32),(R (R (R Z5695 u60 60) u114 114) u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z2052,(R Z6996 u94 94),Z2052,Z2052⟩,⟨(R u121 Z2939 121),(R Z7838 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R (R Z4358 u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4847 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1130,(R Z6170 u77 77),Z1130,Z1130⟩,⟨Z2270,(R (R Z7199 u47 47) u80 80),Z2270,Z2270⟩,Z3386⟩,⟨⟨(R Z280 u78 78),Z5076,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1526 u32 32),(R Z6550 u94 94),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7412 u80 80) u92 92),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3647⟩,⟨⟨(R u4 Z551 4),(R (R Z5400 u60 60) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1871,(R (R Z6829 u92 92) u94 94),Z1871,Z1871⟩,⟨(R u53 Z2759 53),(R (R Z7641 u88 88) u92 92),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3875⟩,⟨⟨(R Z913 u114 114),Z5760,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u121 Z2121 121),(R (R Z7056 u77 77) u88 88),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2982 121),(R (R (R Z4541 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4887 u78 78),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u57 Z1245 57),(R (R Z6278 u46 46) u77 77),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2345 u77 77),(R Z7279 u46 46),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3462⟩,⟨⟨(R u4 Z341 4),(R (R Z5154 u60 60) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1726,Z6666,Z1726,Z1726⟩,⟨Z2658,(R (R Z7445 u80 80) u94 94),Z2658,Z2658⟩,Z3718⟩,⟨⟨Z615,(R (R (R (R Z5496 u60 60) u91 91) u114 114) u124 124),Z615,Z615⟩,⟨Z1947,(R Z6898 u47 47),Z1947,Z1947⟩,⟨(R u53 Z2821 53),(R (R Z7695 u92 92) u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R (R Z4037 u60 60) u78 78) u124 124)⟩,⟨⟨Z970,(R (R Z5836 u60 60) u124 124),Z970,Z970⟩,⟨Z2166,(R Z7080 u80 80),Z2166,Z2166⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z4640 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4950,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1335 u92 92) u94 94),(R Z6342 u80 80),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨(R Z2399 u78 78),(R (R (R Z7333 u77 77) u88 88) u94 94),(R Z2399 u78 78),(R Z2399 u78 78)⟩,Z3534⟩,⟨⟨(R u65 Z422 65),(R Z5261 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1787,(R Z6748 u77 77),Z1787,Z1787⟩,⟨(R (R Z2716 u114 114) u124 124),(R (R Z7476 u47 47) u80 80),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3759⟩,⟨⟨Z716,(R (R Z5556 u60 60) u124 124),Z716,Z716⟩,⟨Z1971,(R (R Z6934 u80 80) u88 88),Z1971,Z1971⟩,⟨(R u57 Z2918 57),Z7797,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4111 u60 60) u124 124)⟩,⟨⟨(R u53 Z1027 53),(R Z5982 u88 88),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2198,(R Z7129 u94 94),Z2198,Z2198⟩,(R (R (R Z3234 u31 31) u47 47) u64 64),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4798 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1099,Z6094,Z1099,Z1099⟩,⟨Z2240,(R (R Z7178 u77 77) u94 94),Z2240,Z2240⟩,Z3352⟩,⟨⟨Z228,Z5029,Z228,Z228⟩,⟨Z1505,(R Z6471 u88 88),Z1505,Z1505⟩,⟨Z2481,(R (R Z7385 u47 47) u77 77),Z2481,Z2481⟩,Z3595⟩,⟨⟨Z515,Z5356,Z515,Z515⟩,⟨(R u4 Z1838 4),(R (R Z6789 u46 46) u80 80),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),Z7540,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3830⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5714 u60 60) u103 103) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z2080 u103 103) u120 120),Z7017,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u121 Z2943 121),Z4384⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4857 u78 78) u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1153 u31 31),Z6214,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2291 u124 124),(R Z7232 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3415⟩,⟨⟨Z303,(R (R (R Z5099 u60 60) u91 91) u124 124),Z303,Z303⟩,⟨(R u96 (R u95 Z1587 95) 96),(R Z6562 u94 94),(R u96 (R u95 Z1587 95) 96),(R u96 (R u95 Z1587 95) 96)⟩,⟨Z2576,(R (R (R Z7423 u80 80) u88 88) u92 92),Z2576,Z2576⟩,Z3674⟩,⟨⟨(R u4 Z560 4),(R (R Z5416 u60 60) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u53 Z1885 53),(R (R Z6844 u46 46) u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2763 53),(R (R Z7647 u88 88) u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3879⟩,⟨⟨Z917,(R (R Z5780 u60 60) u124 124),Z917,Z917⟩,⟨(R u121 Z2128 121),(R (R Z7065 u47 47) u77 77),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3011 57),(R Z4548 u103 103)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4902 u60 60) u78 78) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1271 121),(R Z6294 u80 80),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2376,(R Z7290 u47 47),Z2376,Z2376⟩,Z3470⟩,⟨⟨(R u4 Z351 4),Z5176,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1736,(R (R Z6690 u46 46) u47 47),Z1736,Z1736⟩,⟨Z2663,(R (R (R Z7449 u46 46) u80 80) u94 94),Z2663,Z2663⟩,Z3727⟩,⟨⟨Z657,(R Z5521 u103 103),Z657,Z657⟩,⟨Z1954,Z6910,Z1954,Z1954⟩,⟨(R u117 Z2847 117),(R Z7743 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4047 u78 78)⟩,⟨⟨(R u4 Z980 4),(R (R Z5851 u60 60) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2176,(R Z7091 u46 46),Z2176,Z2176⟩,(R (R Z3179 u46 46) u64 64),(R (R (R Z4681 u60 60) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4970,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1339 u94 94),(R Z6362 u94 94),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2431,(R (R (R Z7343 u77 77) u92 92) u94 94),Z2431,Z2431⟩,Z3543⟩,⟨⟨Z440,(R (R Z5282 u60 60) u124 124),Z440,Z440⟩,⟨Z1805,(R (R Z6764 u77 77) u80 80),Z1805,Z1805⟩,⟨(R u53 Z2722 53),(R (R (R Z7483 u46 46) u47 47) u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3775⟩,⟨⟨Z749,Z5565,Z749,Z749⟩,⟨Z1976,(R (R Z6943 u47 47) u80 80),Z1976,Z1976⟩,⟨(R u57 Z2926 57),(R Z7805 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4120⟩,⟨⟨(R u53 Z1043 53),Z6006,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2219,(R (R Z7133 u46 46) u94 94),Z2219,Z2219⟩,(R u128 (R u95 Z3244 95) 128),(R Z4750 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1067 117),Z6034,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2224,(R Z7154 u46 46),Z2224,Z2224⟩,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u1 Z176 1),(R Z4991 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1415 u32 32),Z6394,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2443,(R (R Z7357 u77 77) u94 94),Z2443,Z2443⟩,Z3566⟩,⟨⟨Z466,(R (R Z5311 u60 60) u124 124),Z466,Z466⟩,⟨(R Z1817 u103 103),(R Z6774 u77 77),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2729 53),(R Z7507 u88 88),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3789⟩,⟨⟨Z765,(R (R Z5585 u60 60) u124 124),Z765,Z765⟩,⟨(R Z2002 u47 47),Z6965,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z2932 121),(R Z7823 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z6130 u94 94),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2253,(R Z7189 u80 80),Z2253,Z2253⟩,Z3373⟩,⟨⟨Z254,(R (R (R Z5044 u60 60) u114 114) u124 124),Z254,Z254⟩,⟨Z1510,(R Z6510 u92 92),Z1510,Z1510⟩,⟨(R u128 Z2488 128),(R (R Z7395 u47 47) u77 77),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3613⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5370 u60 60) u103 103) u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u68 Z1857 68),(R Z6803 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),(R Z7586 u92 92),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3840⟩,⟨⟨Z875,(R (R (R Z5729 u60 60) u103 103) u124 124),Z875,Z875⟩,⟨(R u57 Z2089 57),(R Z7034 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2952 57),(R (R Z4412 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4873 u60 60) u78 78) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u95 Z1175 95),(R Z6238 u77 77),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7249 u94 94),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3424⟩,⟨⟨(R Z330 u103 103),Z5113,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u95 (R Z1605 u91 91) 95),(R Z6638 u46 46),(R u95 (R Z1605 u91 91) 95),(R u95 (R Z1605 u91 91) 95)⟩,⟨Z2623,(R (R (R Z7430 u46 46) u80 80) u88 88),Z2623,Z2623⟩,Z3686⟩,⟨⟨(R u68 Z574 68),(R (R Z5455 u91 91) u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u117 Z1907 117),(R Z6879 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z7676 u88 88),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩,Z3884⟩,⟨⟨Z941,(R (R Z5808 u60 60) u124 124),Z941,Z941⟩,⟨(R Z2157 u46 46),(R (R Z7072 u80 80) u94 94),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z3037 121),(R (R Z4609 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4911,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1299,(R Z6318 u80 80),Z1299,Z1299⟩,⟨Z2385,(R (R Z7302 u77 77) u80 80),Z2385,Z2385⟩,Z3498⟩,⟨⟨(R u68 Z373 68),Z5192,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1762 u114 114),Z6725,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u56 Z2673 56),(R Z7463 u80 80),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3735⟩,⟨⟨Z666,(R (R (R Z5539 u60 60) u103 103) u124 124),Z666,Z666⟩,⟨Z1963,(R (R Z6920 u77 77) u88 88),Z1963,Z1963⟩,⟨(R u56 Z2878 56),(R (R Z7755 u46 46) u94 94),(R u56 Z2878 56),(R u56 Z2878 56)⟩,(R Z4080 u103 103)⟩,⟨⟨(R u4 Z989 4),(R (R Z5867 u60 60) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2183,(R (R Z7114 u46 46) u88 88),Z2183,Z2183⟩,(R u128 Z3195 128),(R (R Z4699 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4785 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1079,(R Z6054 u88 88),Z1079,Z1079⟩,⟨Z2232,Z7161,Z2232,Z2232⟩,Z3325⟩,⟨⟨(R u1 Z192 1),(R Z5004 u103 103),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1447,(R Z6434 u46 46),Z1447,Z1447⟩,⟨(R Z2451 u103 103),(R Z7371 u77 77),(R Z2451 u103 103),(R Z2451 u103 103)⟩,Z3583⟩,⟨⟨(R Z487 u78 78),(R Z5329 u103 103),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u4 Z1827 4),(R Z6780 u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2736 53),(R (R Z7518 u46 46) u92 92),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3806⟩,⟨⟨(R Z779 u32 32),(R (R Z5677 u60 60) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u56 Z2044 56),(R (R Z6988 u46 46) u92 92),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2936 121),(R Z7834 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4302 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4823 u60 60) u78 78) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1127 u94 94),(R Z6154 u46 46),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2267 u60 60),(R Z7196 u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3382⟩,⟨⟨(R Z275 u78 78),Z5056,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1520,(R Z6526 u92 92),Z1520,Z1520⟩,⟨(R u128 Z2497 128),(R Z7405 u80 80),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3641⟩,⟨⟨(R Z545 u91 91),Z5381,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u68 Z1863 68),(R Z6824 u88 88),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z7620 u47 47),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,Z3868⟩,⟨⟨Z895,(R (R (R Z5750 u60 60) u103 103) u124 124),Z895,Z895⟩,⟨(R u121 Z2115 121),Z7047,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2956 57),(R (R Z4501 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4881 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1239 57),(R Z6262 u77 77),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2321 u47 47),(R (R Z7254 u47 47) u94 94),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3451⟩,⟨⟨(R u4 Z335 4),(R Z5140 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u65 Z1700 65),(R Z6658 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,(R (R Z7438 u80 80) u92 92),Z2647,Z2647⟩,Z3708⟩,⟨⟨Z602,(R (R (R Z5478 u60 60) u91 91) u124 124),Z602,Z602⟩,⟨Z1937,Z6895,Z1937,Z1937⟩,⟨(R u53 Z2817 53),(R (R Z7692 u92 92) u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z3914 u91 91)⟩,⟨⟨(R Z967 u91 91),(R (R (R Z5825 u60 60) u114 114) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2162 u46 46),(R Z7077 u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4637 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4934 u60 60) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1310,(R (R Z6334 u46 46) u80 80),Z1310,Z1310⟩,⟨(R Z2396 u78 78),(R (R Z7321 u77 77) u92 92),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3506⟩,⟨⟨(R u1 Z398 1),(R Z5247 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1770,Z6742,Z1770,Z1770⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z7472 u80 80),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,Z3741⟩,⟨⟨Z706,Z5549,Z706,Z706⟩,⟨Z1968,(R (R Z6929 u47 47) u77 77),Z1968,Z1968⟩,⟨(R u57 Z2914 57),(R (R (R Z7763 u46 46) u47 47) u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4100 u114 114)⟩,⟨⟨(R u68 Z1012 68),(R Z5966 u77 77),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2187,(R Z7123 u92 92),Z2187,Z2187⟩,Z3211,(R (R Z4725 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4794 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1090,Z6078,Z1090,Z1090⟩,⟨Z2237,(R Z7170 u47 47),Z2237,Z2237⟩,Z3339⟩,⟨⟨(R u65 Z213 65),(R (R Z5018 u60 60) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1472,(R (R Z6456 u88 88) u94 94),Z1472,Z1472⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7380 u47 47) u77 77),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3591⟩,⟨⟨Z493,Z5338,Z493,Z493⟩,⟨(R u4 Z1834 4),(R Z6786 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),(R (R Z7527 u46 46) u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3826⟩,⟨⟨(R Z784 u32 32),(R (R Z5699 u60 60) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6997 u46 46) u94 94),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z2940 121),(R (R Z7843 u46 46) u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R (R Z4359 u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4848 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1132,(R Z6174 u80 80),Z1132,Z1132⟩,⟨Z2279,(R Z7200 u80 80),Z2279,Z2279⟩,Z3390⟩,⟨⟨Z281,Z5081,Z281,Z281⟩,⟨(R u96 (R u95 Z1581 95) 96),(R (R Z6554 u46 46) u94 94),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7413 u80 80) u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3651⟩,⟨⟨(R u4 Z554 4),Z5401,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u53 Z1874 53),(R Z6834 u92 92),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),(R (R Z7644 u88 88) u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3876⟩,⟨⟨(R Z914 u114 114),(R (R Z5765 u60 60) u124 124),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u121 Z2123 121),(R (R Z7058 u77 77) u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z2998 u114 114) u124 124),(R (R (R Z4542 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R (R Z4891 u60 60) u78 78) u114 114) u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u57 Z1248 57),(R (R Z6280 u46 46) u77 77),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2346 u77 77),(R Z7280 u47 47),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3465⟩,⟨⟨(R u4 Z345 4),(R (R Z5162 u60 60) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1729,(R Z6674 u46 46),Z1729,Z1729⟩,⟨Z2660,(R (R Z7446 u80 80) u94 94),Z2660,Z2660⟩,Z3719⟩,⟨⟨Z653,(R (R (R Z5500 u60 60) u91 91) u124 124),Z653,Z653⟩,⟨(R Z1948 u46 46),Z6904,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2822 53),(R (R Z7720 u47 47) u92 92),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R (R Z4038 u60 60) u78 78) u124 124)⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5840 u60 60) u114 114) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2173,(R Z7085 u94 94),Z2173,Z2173⟩,(R u121 (R u117 Z3148 117) 121),Z4644⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4951,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6350,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2400 u78 78),(R (R Z7337 u77 77) u88 88),(R Z2400 u78 78),(R Z2400 u78 78)⟩,Z3536⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5265 u60 60) u103 103) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1788,(R Z6749 u80 80),Z1788,Z1788⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7477 u80 80),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3762⟩,⟨⟨(R (R Z729 u31 31) u47 47),Z5559,(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨Z1972,(R (R Z6936 u80 80) u94 94),Z1972,Z1972⟩,⟨(R u57 Z2920 57),(R Z7800 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4112 u60 60) u124 124)⟩,⟨⟨(R u53 Z1032 53),(R Z5986 u92 92),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2210 u47 47),(R Z7130 u94 94),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z4742 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4801 u78 78) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1100,(R Z6106 u77 77),Z1100,Z1100⟩,⟨Z2241,(R Z7182 u77 77),Z2241,Z2241⟩,Z3353⟩,⟨⟨Z248,(R (R Z5033 u60 60) u124 124),Z248,Z248⟩,⟨Z1506,(R (R Z6478 u46 46) u88 88),Z1506,Z1506⟩,⟨Z2482,(R Z7386 u77 77),Z2482,Z2482⟩,Z3596⟩,⟨⟨Z520,(R (R Z5360 u60 60) u124 124),Z520,Z520⟩,⟨(R u68 Z1848 68),(R (R Z6790 u47 47) u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R (R Z7567 u88 88) u92 92),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3832⟩,⟨⟨(R u65 Z845 65),(R Z5715 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z7023 u46 46),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u121 Z2944 121),Z4388⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4858 u78 78) u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1155 u31 31),(R Z6218 u46 46),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2292 u124 124),(R (R Z7234 u46 46) u88 88),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3417⟩,⟨⟨Z306,(R Z5100 u91 91),Z306,Z306⟩,⟨(R u96 (R u95 Z1588 95) 96),Z6606,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2581,(R (R (R Z7424 u80 80) u88 88) u94 94),Z2581,Z2581⟩,Z3675⟩,⟨⟨(R u4 Z561 4),Z5417,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u53 Z1888 53),(R (R Z6845 u47 47) u94 94),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2787 117),(R (R (R Z7648 u46 46) u88 88) u94 94),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3880⟩,⟨⟨Z922,(R (R Z5786 u60 60) u124 124),Z922,Z922⟩,⟨Z2136,(R Z7066 u77 77),Z2136,Z2136⟩,(R u57 Z3012 57),(R Z4552 u103 103)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4903 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1279 121),(R Z6298 u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2377,(R (R (R Z7295 u77 77) u80 80) u88 88),Z2377,Z2377⟩,Z3471⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5180 u60 60) u114 114) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1743,(R Z6694 u46 46),Z1743,Z1743⟩,⟨Z2665,(R (R (R Z7450 u47 47) u80 80) u94 94),Z2665,Z2665⟩,Z3729⟩,⟨⟨Z658,Z5525,Z658,Z658⟩,⟨Z1955,Z6912,Z1955,Z1955⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7744 u46 46) u94 94),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z4052⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5854 u60 60) u114 114) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2177,Z7093,Z2177,Z2177⟩,(R Z3180 u64 64),(R (R (R Z4682 u60 60) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4972,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6374,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2433,(R (R Z7347 u77 77) u92 92),Z2433,Z2433⟩,Z3546⟩,⟨⟨Z459,(R (R Z5289 u60 60) u124 124),Z459,Z459⟩,⟨(R Z1813 u103 103),(R (R Z6767 u77 77) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2724 53),(R (R Z7484 u46 46) u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3776⟩,⟨⟨(R u95 Z750 95),(R (R Z5569 u60 60) u124 124),(R u95 Z750 95),(R u95 Z750 95)⟩,⟨Z1984,(R Z6944 u80 80),Z1984,Z1984⟩,⟨(R u57 Z2927 57),Z7806,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4178 u60 60) u124 124)⟩,⟨⟨(R u117 Z1053 117),Z6010,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2220,(R (R Z7134 u47 47) u94 94),Z2220,Z2220⟩,(R u128 (R u95 Z3246 95) 128),(R Z4752 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23084 ok23084)
