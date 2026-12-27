import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s30376 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 819750798753185838) (lf 8560136028093227171896) (lf 286739)) (node (lf 7583703087) (lf 1144016568389681196) (lf 7583703087) (lf 7583703087)) (node (lf 48934106587207) (lf 1022425976460066828) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956054201) (lf 855761998686978062) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 401423) (lf 12483338298) (lf 401423) (lf 401423)) (node (lf 34638710399003) (lf 9372026949020989390894) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980353243) (lf 124806381305888) (lf 16980353243) (lf 16980353243)) (node (lf 3195157) (lf 1153018271562596372) (lf 3195157) (lf 3195157))) (node (node (lf 14698373275) (lf 17046741118) (lf 14698373275) (lf 14698373275)) (node (lf 140750106329264) (lf 1135007169977827382) (lf 140750106329264) (lf 140750106329264)) (node (lf 1941675) (lf 140752723574840) (lf 1941675) (lf 1941675)) (node (lf 3457359) (lf 936838887815544864) (lf 3457359) (lf 3457359))) (node (node (lf 819747502366670982) (lf 100066162147382) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912724033677) (lf 138552827412566) (lf 114912724033677) (lf 114912724033677)) (node (lf 958547) (lf 6936615359831718608908) (lf 958547) (lf 958547)) (node (lf 3441021) (lf 7674692301558441803812) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1597587) (lf 1116988374025961518) (lf 8117504244514963456060) (lf 1597587)) (node (lf 12550824083) (lf 16912449580) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 1022420479036063758) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072701) (lf 6936804512115580141582) (lf 2072701) (lf 2072701))) (node (node (lf 10403111059) (lf 13691314252) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860085) (lf 639028) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144036915530088606) (lf 747687706351681572) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3260709) (lf 1153049057888632852) (lf 3260709) (lf 3260709))) (node (node (lf 120956615032972) (lf 139646903238758) (lf 120956615032972) (lf 120956615032972)) (node (lf 918844288368394372) (lf 12483067962) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8389501029) (lf 1044959920737026108) (lf 8389501029) (lf 8389501029)) (node (lf 3342685) (lf 891813885987192864) (lf 3342685) (lf 3342685))) (node (node (lf 3959791659) (lf 14362591318) (lf 3959791659) (lf 3959791659)) (node (lf 52232104534087) (lf 9372026973210245202010) (lf 52232104534087) (lf 52232104534087)) (node (lf 2023635) (lf 6789140486433576091660) (lf 2023635) (lf 2023635)) (node (lf 10604306484) (lf 1153018272770555942) (lf 10604306484) (lf 10604306484)))) (node (node (node (lf 1384581) (lf 8926298164) (lf 1153049060707205182) (lf 1384581)) (node (lf 34638307581975) (lf 100067235512366) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043033) (lf 1022421578950361108) (lf 136903762043033) (lf 136903762043033)) (node (lf 141304358953199) (lf 8191291195521168441358) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 152837887811602) (lf 131950321729614) (lf 152837887811602) (lf 152837887811602)) (node (lf 17114325179) (lf 131948912345140) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798886) (lf 1022418281623388198) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424565) (lf 1153018271696814102) (lf 3424565) (lf 3424565))) (node (node (lf 999886538786652302) (lf 117658348077100) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14564335817) (lf 119860458373196) (lf 14564335817) (lf 14564335817)) (node (lf 7449927759) (lf 1022439174357893188) (lf 7449927759) (lf 7449927759)) (node (lf 3260777) (lf 1044939574134423584) (lf 3260777) (lf 3260777))) (node (node (lf 26941189349415) (lf 139648580960356) (lf 26941189349415) (lf 26941189349415)) (node (lf 6107619411) (lf 139654889193596) (lf 6107619411) (lf 6107619411)) (node (lf 16980582645) (lf 1153022669072302092) (lf 16980582645) (lf 16980582645)) (node (lf 131951999639664) (lf 1153025969352065062) (lf 131951999639664) (lf 131951999639664)))) (node (node (node (lf 13624270987) (lf 12214902838) (lf 1153042464845299792) (lf 13624270987)) (node (lf 9076626847213796245654) (lf 117659421818926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350171) (lf 1022424877619511318) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249067249) (lf 828743699054985236) (lf 17249067249) (lf 17249067249))) (node (node (lf 14563877015) (lf 14630821978) (lf 14563877015) (lf 14563877015)) (node (lf 140200551768223) (lf 8855355989767643299894) (lf 140200551768223) (lf 140200551768223)) (node (lf 1117024664621220008) (lf 936845486160740400) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3244351) (lf 936833390257373210) (lf 3244351) (lf 3244351))) (node (node (lf 1315106069726666786) (lf 1080959578684653614) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1679437) (lf 1135026961187029070) (lf 1679437) (lf 1679437)) (node (lf 141303419363505) (lf 140752723771472) (lf 141303419363505) (lf 141303419363505)) (node (lf 3391859) (lf 7305658340891777351716) (lf 3391859) (lf 3391859))) (node (node (lf 131403519221903) (lf 426028) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443482329) (lf 9372081028500401651824) (lf 16443482329) (lf 16443482329)) (node (lf 16712130743) (lf 8560289126291302236172) (lf 16712130743) (lf 16712130743)) (node (lf 9060335660) (lf 1153029268558086192) (lf 9060335660) (lf 9060335660))))) (node (node (node (node (lf 1138821) (lf 95666437734446) (lf 1153030368606601272) (lf 1138821)) (node (lf 16174686377) (lf 131948912164908) (lf 16174686377) (lf 16174686377)) (node (lf 52232775720983) (lf 1130525561656688652) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445854497302812229816) (lf 7010501416418004992014) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 663565) (lf 102263507697722) (lf 663565) (lf 663565)) (node (lf 94905178124558541550600218) (lf 100062403674164) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353229) (lf 124807320944672) (lf 16980353229) (lf 16980353229)) (node (lf 3326229) (lf 8560117993903508357140) (lf 3326229) (lf 3326229))) (node (node (lf 8043618172539877081226) (lf 131950321729636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 9372062982216054931510) (lf 13356277955) (lf 13356277955)) (node (lf 1958059) (lf 882808887701962812) (lf 1958059) (lf 1958059)) (node (lf 3490135) (lf 828753594659684384) (lf 3490135) (lf 3490135))) (node (node (lf 11879653543) (lf 12483543098) (lf 11879653543) (lf 11879653543)) (node (lf 121509793800333) (lf 1144031961552814166) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 6493920523659648335884) (lf 974899) (lf 974899)) (node (lf 3359103) (lf 8560136017098110894116) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1220741) (lf 1144009971790233646) (lf 8191327249606954909756) (lf 1220741)) (node (lf 33538930286613) (lf 139646433280044) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571222) (lf 1022431474152505358) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852565098911132447113276) (lf 7010609502809062080526) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161240211) (lf 1117004866834595916) (lf 14161240211) (lf 14161240211)) (node (lf 16980091067) (lf 1135024762163740724) (lf 16980091067) (lf 16980091067)) (node (lf 843875) (lf 1022420480512458788) (lf 843875) (lf 843875)) (node (lf 3227943) (lf 828744798566613014) (lf 3227943) (lf 3227943))) (node (node (lf 120958896734348) (lf 1144046255673950320) (lf 120958896734348) (lf 120958896734348)) (node (lf 1468229559387742274) (lf 138550948364346) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 8389500973) (lf 1022424880303865918) (lf 8389500973) (lf 8389500973)) (node (lf 3391845) (lf 855787287454646304) (lf 3391845) (lf 3391845))) (node (node (lf 12550758563) (lf 1080983767940464730) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644899552838074382) (lf 16643981412) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056371) (lf 1153011673955860492) (lf 2056371) (lf 2056371)) (node (lf 102265185689658) (lf 7674674288259443916838) (lf 102265185689658) (lf 102265185689658)))) (node (node (node (lf 1646761) (lf 131950455947316) (lf 8191345268403510935620) (lf 1646761)) (node (lf 101717107957927) (lf 837765193437495342) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 1022431474555158548) (lf 1794139) (lf 1794139)) (node (lf 141304358887615) (lf 1153042460416114702) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 118208171548823) (lf 138547525812302) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226783) (lf 131948912361524) (lf 12819226783) (lf 12819226783)) (node (lf 66527500755045) (lf 1022424878693253158) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424567) (lf 7010609507207108591638) (lf 3424567) (lf 3424567))) (node (node (lf 2359329) (lf 138549069316140) (lf 2359329) (lf 2359329)) (node (lf 1663051) (lf 136353133035596) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 140754334285892) (lf 7449731119) (lf 7449731119)) (node (lf 3391851) (lf 990906273405468704) (lf 3391851) (lf 3391851))) (node (node (lf 34637904994319) (lf 139648580960358) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728707) (lf 1135039055815114852) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 8191210129628363997196) (lf 8523817079) (lf 8523817079)) (node (lf 138549069406332) (lf 1153040263003439142) (lf 138549069406332) (lf 138549069406332)))) (node (node (node (lf 1155085) (lf 100064618659894) (lf 1153043564893814872) (lf 1155085)) (node (lf 66524279136309) (lf 8855419035764380090414) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 1022439171270885398) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018097) (lf 936830091722489876) (lf 17249018097) (lf 17249018097))) (node (node (lf 972878684850667668) (lf 1080983766396960858) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 17248542909) (lf 963870382527004726) (lf 17248542909) (lf 17248542909)) (node (lf 893003) (lf 1044959919931719728) (lf 893003) (lf 893003)) (node (lf 3195205) (lf 1153012774407028762) (lf 3195205) (lf 3195205))) (node (node (lf 92370051022980) (lf 102265185058868) (lf 92370051022980) (lf 92370051022980)) (node (lf 42336231399437) (lf 16643981390) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057660081) (lf 140752723837016) (lf 132507057660081) (lf 132507057660081)) (node (lf 3539315) (lf 7010555471708161441828) (lf 3539315) (lf 3539315))) (node (node (lf 105015105872015) (lf 139646432870444) (lf 105015105872015) (lf 105015105872015)) (node (lf 16443449493) (lf 1022398488668962828) (lf 16443449493) (lf 16443449493)) (node (lf 2039929) (lf 7674512145478718750734) (lf 2039929) (lf 2039929)) (node (lf 8926298156) (lf 8560226095687728234544) (lf 8926298156) (lf 8926298156))))) (node (node (node (node (lf 1138823) (lf 11678031918) (lf 1153043562746331192) (lf 1138823)) (node (lf 3959857203) (lf 1144031961552699436) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038389123694614) (lf 1022398488803180558) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1024123) (lf 6936723447322287325198) (lf 1024123) (lf 1024123))) (node (node (lf 1204243) (lf 1116994971095728186) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 12482723892) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451407) (lf 124809065988128) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 8191201126827155750932) (lf 3277079) (lf 3277079))) (node (node (lf 12684845197) (lf 138547525812324) (lf 12684845197) (lf 12684845197)) (node (lf 8338874188302428700867) (lf 12482887738) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056363) (lf 936852083230507068) (lf 2056363) (lf 2056363)) (node (lf 3277145) (lf 828759092217905184) (lf 3277145) (lf 3277145))) (node (node (lf 12416524453) (lf 1135009371282964538) (lf 12416524453) (lf 12416524453)) (node (lf 8707800064226900869260) (lf 9150666042126304673878) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 111830139851395718072385586) (lf 846753699786391564) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3473791) (lf 7674728330355460833316) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1237127) (lf 102263507337268) (lf 1153043563014766652) (lf 1237127)) (node (lf 93091568025198314593337380) (lf 1144050653250650156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 140754333843470) (lf 1777753) (lf 1777753)) (node (lf 9445872513899808129212) (lf 1153024868229808142) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 18522218514) (lf 117656804573262) (lf 18522218514) (lf 18522218514)) (node (lf 34638576148527) (lf 1135026961187029044) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859747) (lf 936838889090973732) (lf 1859747) (lf 1859747)) (node (lf 3440941) (lf 936831191234117654) (lf 3440941) (lf 3440941))) (node (node (lf 105014032031887) (lf 1144050653854679160) (lf 105014032031887) (lf 105014032031887)) (node (lf 117661100425350) (lf 1144016568390025274) (lf 117661100425350) (lf 117661100425350)) (node (lf 16980484301) (lf 1022435875420307518) (lf 16980484301) (lf 16980484301)) (node (lf 3539301) (lf 972880879511109664) (lf 3539301) (lf 3539301))) (node (node (lf 33538393350181) (lf 16107421808) (lf 33538393350181) (lf 33538393350181)) (node (lf 7583965261) (lf 16643981414) (lf 7583965261) (lf 7583965261)) (node (lf 9224480056518695862450) (lf 6789194529629104635916) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 119857371734106) (lf 7231970444888118886438) (lf 119857371734106) (lf 119857371734106)))) (node (node (node (lf 1812045835) (lf 139647037456436) (lf 1153035867104346182) (lf 1812045835)) (node (lf 101717107859607) (lf 9371783754641110941742) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905947) (lf 1022401787874983958) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445881521099734106334) (lf 6124994653782087483412) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118209782210711) (lf 14362386518) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015911309471) (lf 1117024657037197364) (lf 105015911309471) (lf 105015911309471)) (node (lf 1621361843598311524) (lf 1022435873809694758) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309881) (lf 8191201127926667378710) (lf 3309881) (lf 3309881))) (node (node (lf 12013838499) (lf 837765198806204462) (lf 12013838499) (lf 12013838499)) (node (lf 6107553867) (lf 1080976068271964236) (lf 6107553867) (lf 6107553867)) (node (lf 1974385) (lf 1044959921408114758) (lf 1974385) (lf 1974385)) (node (lf 3539307) (lf 140751984590880) (lf 3539307) (lf 3539307))) (node (node (lf 91277957943850287122169894) (lf 837765192095219756) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569923) (lf 1144052852273938532) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 8560181039900245147660) (lf 8523800679) (lf 8523800679)) (node (lf 95666571690028) (lf 6936804530807277813808) (lf 95666571690028) (lf 95666571690028)))) (node (node (node (lf 5301985295) (lf 1135007170581987382) (lf 1153049062854688862) (lf 5301985295)) (node (lf 171531867463732) (lf 136351119769646) (lf 171531867463732) (lf 171531867463732)) (node (lf 68725718605901) (lf 1022407285701640218) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260675) (lf 7010501419716539875348) (lf 3260675) (lf 3260675))) (node (node (lf 10671579283) (lf 1089638) (lf 10671579283) (lf 10671579283)) (node (lf 12685090993) (lf 12214648886) (lf 12685090993) (lf 12685090993)) (node (lf 909355) (lf 1022420481854636088) (lf 909355) (lf 909355)) (node (lf 3162439) (lf 8191201130125690634266) (lf 3162439) (lf 3162439))) (node (node (lf 56628540203047) (lf 1294388) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132727140365) (lf 139646433263694) (lf 51132727140365) (lf 51132727140365)) (node (lf 141303419117745) (lf 1044959923018727518) (lf 141303419117745) (lf 141303419117745)) (node (lf 3424633) (lf 1153018272636338212) (lf 3424633) (lf 3424633))) (node (node (lf 8781505959783715651750) (lf 1144014369366392876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098999269854691524) (lf 1022407284762116108) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 13872496543863466033208) (lf 7674521152677973508110) (lf 13872496543863466033208) (lf 13872496543863466033208)) (node (lf 131950455947308) (lf 1153043562209460272) (lf 131950455947308) (lf 131950455947308))))) (node (node (node (node (lf 1204363) (lf 95666437931054) (lf 1153025970828460092) (lf 1204363)) (node (lf 12550856883) (lf 819244) (lf 12550856883) (lf 12550856883)) (node (lf 135804653084887) (lf 1022408384407977998) (lf 135804653084887) (lf 135804653084887)) (node (lf 2072827) (lf 6936768483318561112078) (lf 2072827) (lf 2072827))) (node (node (lf 10134659219) (lf 1144016568860000314) (lf 10134659219) (lf 10134659219)) (node (lf 9224218816401005428890) (lf 1144016568389681204) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699612319) (lf 127558583386144) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178785) (lf 7674728321559367811092) (lf 3178785) (lf 3178785))) (node (node (lf 14832279693) (lf 131950455947366) (lf 14832279693) (lf 14832279693)) (node (lf 178127595208773) (lf 9150548933142830039098) (lf 178127595208773) (lf 178127595208773)) (node (lf 7584194661) (lf 999902478013808700) (lf 7584194661) (lf 7584194661)) (node (lf 3440987) (lf 1044931877552914464) (lf 3440987) (lf 3440987))) (node (node (lf 15637881001) (lf 1135019266887614540) (lf 15637881001) (lf 15637881001)) (node (lf 44535523139599) (lf 136354072559706) (lf 44535523139599) (lf 44535523139599)) (node (lf 2007251) (lf 1044912086343483404) (lf 2007251) (lf 2007251)) (node (lf 10604306476) (lf 8191345250811324891172) (lf 10604306476) (lf 10604306476)))) (node (node (node (lf 1253511) (lf 9060335668) (lf 1153035866567475262) (lf 1253511)) (node (lf 31339772796967) (lf 1135002771930906670) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384969) (lf 1022413882368851988) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902529086) (lf 1153029266276384782) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1253525) (lf 8926298190) (lf 1253525) (lf 1253525)) (node (lf 1432213954964668462) (lf 16643981364) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 107598678076773038304280612) (lf 1044959919126413348) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408175) (lf 6936723451720333836310) (lf 3408175) (lf 3408175))) (node (node (lf 122606218043535) (lf 10603626540) (lf 122606218043535) (lf 122606218043535)) (node (lf 15638012103) (lf 9372062984415078187066) (lf 15638012103) (lf 15638012103)) (node (lf 8523751535) (lf 1022425980218163268) (lf 8523751535) (lf 8523751535)) (node (lf 3457383) (lf 140750105313312) (lf 3457383) (lf 3457383))) (node (node (lf 90673421238059478307651620) (lf 10604036196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16107839692) (lf 138554572243056) (lf 16107839692) (lf 16107839692)) (node (lf 8121131061) (lf 1153018271025725452) (lf 8121131061) (lf 8121131061)) (node (lf 10604306532) (lf 1153024869840420902) (lf 10604306532) (lf 10604306532)))) (node (node (node (lf 11476770955) (lf 100064484245558) (lf 1153043563685855302) (lf 11476770955)) (node (lf 135801968320663) (lf 95664357359662) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961242) (lf 1022413882503069718) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9408965512754617893054) (lf 7674539170375017906196) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7896026205551489900678) (lf 1080981567373705302) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 140200551866527) (lf 1144052852273938484) (lf 140200551866527) (lf 140200551866527)) (node (lf 136355549880488) (lf 846773493613166640) (lf 136355549880488) (lf 136355549880488)) (node (lf 3473723) (lf 1153030366324899862) (lf 3473723) (lf 3473723))) (node (node (lf 8338730055520019054755) (lf 981880386882322478) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980235) (lf 117654455763022) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510795824) (lf 1022438075651555408) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3441009) (lf 140753058463776) (lf 3441009) (lf 3441009))) (node (node (lf 97318524510351) (lf 1144009971319816236) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564352149) (lf 1135043453861691494) (lf 14564352149) (lf 14564352149)) (node (lf 7986798647) (lf 1153035863212032012) (lf 7986798647) (lf 7986798647)) (node (lf 100064618266668) (lf 8191201142220318539824) (lf 100064618266668) (lf 100064618266668)))) (node (node (node (lf 95667109314694) (lf 918836587491065914) (lf 95667109314694) (lf 95667109314694)) (node (lf 16711622825) (lf 1144009971320258606) (lf 16711622825) (lf 16711622825)) (node (lf 16980353243) (lf 1022431474957811738) (lf 16980353243) (lf 16980353243)) (node (lf 3482023) (lf 6789149498030877360148) (lf 3482023) (lf 3482023))) (node (node (lf 12550627475) (lf 16644087928) (lf 12550627475) (lf 12550627475)) (node (lf 104466222612656) (lf 139650191573046) (lf 104466222612656) (lf 104466222612656)) (node (lf 1958125) (lf 936849884207251512) (lf 1958125) (lf 1958125)) (node (lf 3457357) (lf 747687700647411744) (lf 3457357) (lf 3457357))) (node (node (lf 96218610196643) (lf 837769596852715574) (lf 96218610196643) (lf 96218610196643)) (node (lf 121510062301387) (lf 14362116182) (lf 121510062301387) (lf 121510062301387)) (node (lf 9445818464107209818288) (lf 140753059471464) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3219847) (lf 7674674287159932289060) (lf 3219847) (lf 3219847))) (node (node (lf 8781505959233624260750) (lf 102261292744748) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269451923604) (lf 846753702403866636) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 136905641238713) (lf 738668406630514702) (lf 136905641238713) (lf 136905641238713)) (node (lf 139646903238700) (lf 7305757431078695960632) (lf 139646903238700) (lf 139646903238700)))))) (node (node (node (node (node (lf 548883) (lf 837765197128482862) (lf 1153024871048380472) (lf 548883)) (node (lf 7583703085) (lf 13690830892) (lf 7583703085) (lf 7583703085)) (node (lf 48934106587159) (lf 1022431474018287628) (lf 48934106587159) (lf 48934106587159)) (node (lf 136904835801273) (lf 936826793187606542) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 663567) (lf 12483354682) (lf 663567) (lf 663567)) (node (lf 34638576115755) (lf 9372062977818008420398) (lf 34638576115755) (lf 34638576115755)) (node (lf 16980353229) (lf 124806918242336) (lf 16980353229) (lf 16980353229)) (node (lf 3227925) (lf 6936804515414115024916) (lf 3227925) (lf 3227925))) (node (node (lf 102815008776339) (lf 17046757502) (lf 102815008776339) (lf 102815008776339)) (node (lf 1597507) (lf 1144014369366786102) (lf 1597507) (lf 1597507)) (node (lf 1958115) (lf 140754334187576) (lf 1958115) (lf 1958115)) (node (lf 3490127) (lf 990882084149297184) (lf 3490127) (lf 3490127))) (node (node (lf 819750800968704134) (lf 1144014371514466358) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 130306960662733) (lf 139652339056726) (lf 130306960662733) (lf 130306960662733)) (node (lf 958515) (lf 7674485122781442850828) (lf 958515) (lf 958515)) (node (lf 3473789) (lf 7969840206738331500580) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1597603) (lf 1116988374160179246) (lf 8191291220809935880252) (lf 1597603)) (node (lf 837769598262853778) (lf 17046683692) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122609976533143) (lf 1022424877082640398) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088513050675347548) (lf 7674674275065304383502) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12013723795) (lf 112159112331340) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860077) (lf 138546787237940) (lf 68723570860077) (lf 68723570860077)) (node (lf 139652943790238) (lf 1022413883442593828) (lf 139652943790238) (lf 139652943790238)) (node (lf 3309861) (lf 6789095455934860443670) (lf 3309861) (lf 3309861))) (node (node (lf 120958896783508) (lf 139647037456486) (lf 120958896783508) (lf 120958896783508)) (node (lf 1630279) (lf 12483084346) (lf 1630279) (lf 1630279)) (node (lf 7315693645) (lf 140750105632828) (lf 7315693645) (lf 7315693645)) (node (lf 3318163) (lf 936849882931986464) (lf 3318163) (lf 3318163))) (node (node (lf 3959808043) (lf 117658348191830) (lf 3959808043) (lf 3959808043)) (node (lf 43435743043599) (lf 9372081016405773746266) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023603) (lf 6936714439023520940044) (lf 2023603) (lf 2023603)) (node (lf 100066162417718) (lf 6936804525309719674918) (lf 100066162417718) (lf 100066162417718)))) (node (node (node (lf 1646725) (lf 8926314548) (lf 1153030369411907652) (lf 1646725)) (node (lf 93696104730989123407855654) (lf 8855256906177794457646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711885001) (lf 1022424877485293588) (lf 16711885001) (lf 16711885001)) (node (lf 141304358953183) (lf 1153035863346249742) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1252047979033059346) (lf 131950455947342) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12819292335) (lf 136347495727156) (lf 12819292335) (lf 12819292335)) (node (lf 108203214782563297027211302) (lf 846767996055027750) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473717) (lf 6936804516513626652694) (lf 3473717) (lf 3473717))) (node (node (lf 999903581552459926) (lf 119857371365420) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15638077641) (lf 13691027532) (lf 15638077641) (lf 15638077641)) (node (lf 7449927727) (lf 1130525565414785092) (lf 7449927727) (lf 7449927727)) (node (lf 3309929) (lf 140750239547424) (lf 3309929) (lf 3309929))) (node (node (lf 26941189349391) (lf 131951999451238) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839151171) (lf 136347495743588) (lf 5839151171) (lf 5839151171)) (node (lf 2040053) (lf 7010609501709550452748) (lf 2040053) (lf 2040053)) (node (lf 136350046134392) (lf 1153030367398641702) (lf 136350046134392) (lf 136350046134392)))) (node (node (node (lf 11476885643) (lf 12214919222) (lf 1153043564356943952) (lf 11476885643)) (node (lf 9076653869361651826838) (lf 963865984614711342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 1022425977131155478) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304224751857) (lf 846758097832902676) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 12416393365) (lf 14630838362) (lf 12416393365) (lf 12416393365)) (node (lf 9371806279240076607646) (lf 12214452278) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 909421) (lf 1022431476434206768) (lf 909421) (lf 909421)) (node (lf 3350935) (lf 1044919782924877850) (lf 3350935) (lf 3350935))) (node (node (lf 1315106070263537698) (lf 1116988375703683118) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 44535388921925) (lf 819278) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507191877809) (lf 140754334384208) (lf 132507191877809) (lf 132507191877809)) (node (lf 3424627) (lf 1153012775078117412) (lf 3424627) (lf 3424627))) (node (node (lf 105015105904807) (lf 6711312428) (lf 105015105904807) (lf 105015105904807)) (node (lf 14832836757) (lf 9372081032898448162936) (lf 14832836757) (lf 14832836757)) (node (lf 17114783959) (lf 1153043559793541132) (lf 17114783959) (lf 17114783959)) (node (lf 117656670355500) (lf 1153030368069730352) (lf 117656670355500) (lf 117656670355500))))) (node (node (node (node (lf 1204357) (lf 95666571952174) (lf 8560226100085774745656) (lf 1204357)) (node (lf 131953275027624) (lf 139646433083436) (lf 131953275027624) (lf 131953275027624)) (node (lf 48934106488855) (lf 1044959917515800588) (lf 48934106488855) (lf 48934106488855)) (node (lf 9187586568371679461560) (lf 7674584203072756809742) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 401441) (lf 102263641915450) (lf 401441) (lf 401441)) (node (lf 94905178115550791936065562) (lf 1135007169977434164) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1826911) (lf 124807723647008) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 7010609506107596963860) (lf 3162391) (lf 3162391))) (node (node (lf 10403094669) (lf 136348368306276) (lf 10403094669) (lf 10403094669)) (node (lf 13624713411) (lf 9372080996614564446262) (lf 13624713411) (lf 13624713411)) (node (lf 1859787) (lf 1022424880169648188) (lf 1859787) (lf 1859787)) (node (lf 3178841) (lf 855775192826560544) (lf 3178841) (lf 3178841))) (node (node (lf 12416524455) (lf 102265185402938) (lf 12416524455) (lf 12416524455)) (node (lf 130305886822541) (lf 1080981565830119510) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 7674512144379207122956) (lf 811091) (lf 811091)) (node (lf 3383707) (lf 1153024869706203172) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1351813) (lf 1144009971924451374) (lf 8560262131081817030716) (lf 1351813)) (node (lf 31339638464533) (lf 1135039055815114796) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 1022435872199081998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513900345131228) (lf 7674692289463813898254) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7748434236364146507923) (lf 1135019265209892940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091067) (lf 1144031961552699444) (lf 16980091067) (lf 16980091067)) (node (lf 811075) (lf 1022421580024102948) (lf 811075) (lf 811075)) (node (lf 3309863) (lf 846759197344530454) (lf 3309863) (lf 3309863))) (node (node (lf 87421577519247) (lf 1135043454465704056) (lf 87421577519247) (lf 87421577519247)) (node (lf 963880284776317062) (lf 139650460008506) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315497005) (lf 1022425979815510078) (lf 7315497005) (lf 7315497005)) (node (lf 3424613) (lf 882808885621522464) (lf 3424613) (lf 3424613))) (node (node (lf 12550758539) (lf 1144034162723766362) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 16912449636) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 6936723446222775697420) (lf 1859795) (lf 1859795)) (node (lf 10604290126) (lf 8560118003799113007142) (lf 10604290126) (lf 10604290126)))) (node (node (node (lf 900812294652477572) (lf 136348368306228) (lf 1153042464039993412) (lf 900812294652477572)) (node (lf 101717107957911) (lf 102266258800686) (lf 101717107957911) (lf 101717107957911)) (node (lf 52233044189211) (lf 1022439171136667668) (lf 52233044189211) (lf 52233044189211)) (node (lf 141304358756543) (lf 1153043559927758862) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 118209782161559) (lf 139646903238734) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325167) (lf 136347495743540) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642343) (lf 1022425978204897318) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473719) (lf 7305757412386998288406) (lf 3473719) (lf 3473719))) (node (node (lf 2617548835) (lf 139648580960300) (lf 2617548835) (lf 2617548835)) (node (lf 5302231115) (lf 138552156323916) (lf 5302231115) (lf 5302231115)) (node (lf 17114734831) (lf 1022431477910601798) (lf 17114734831) (lf 17114734831)) (node (lf 3441003) (lf 999913472794427424) (lf 3441003) (lf 3441003))) (node (node (lf 25841409253391) (lf 1144046257351671920) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728659) (lf 1144046255204073572) (lf 1728659) (lf 1728659)) (node (lf 8121147495) (lf 1153025967607234572) (lf 8121147495) (lf 8121147495)) (node (lf 139648581017726) (lf 1153042462026727462) (lf 139648581017726) (lf 139648581017726)))) (node (node (node (lf 13758472331) (lf 1080963975053443126) (lf 1153049062452035672) (lf 13758472331)) (node (lf 171527639580724) (lf 11677761582) (lf 171527639580724) (lf 171527639580724)) (node (lf 9224362949183415074970) (lf 1044959918186889238) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1157564759124410608) (lf 1044916484389994516) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 1269787) (lf 1144034161046044762) (lf 1269787) (lf 1269787)) (node (lf 12819308721) (lf 119858981978166) (lf 12819308721) (lf 12819308721)) (node (lf 892971) (lf 140752723509296) (lf 892971) (lf 892971)) (node (lf 3260741) (lf 1153018271965249562) (lf 3260741) (lf 3260741))) (node (node (lf 11074289796) (lf 112160789856308) (lf 11074289796) (lf 11074289796)) (node (lf 51132458688525) (lf 16912449614) (lf 51132458688525) (lf 51132458688525)) (node (lf 141303419314385) (lf 140754334449752) (lf 141303419314385) (lf 141303419314385)) (node (lf 3252619) (lf 7674638258362913259556) (lf 3252619) (lf 3252619))) (node (node (lf 131403384938639) (lf 837769590141796396) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832672917) (lf 1022399588180606988) (lf 14832672917) (lf 14832672917)) (node (lf 66527500640313) (lf 8559955861018387841038) (lf 66527500640313) (lf 66527500640313)) (node (lf 8926314540) (lf 1153035865627951152) (lf 8926314540) (lf 8926314540))))) (node (node (node (node (lf 1204359) (lf 11678048302) (lf 7231979464182001549372) (lf 1204359)) (node (lf 3959873587) (lf 14630469676) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 1022399588314824718) (lf 122610110882003) (lf 122610110882003)) (node (lf 1040507) (lf 7674593210272011567118) (lf 1040507) (lf 1040507))) (node (node (lf 1543675923) (lf 1116994971229945914) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029098) (lf 102261292744756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364418639) (lf 124809334456352) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293463) (lf 8560136008302017871892) (lf 3293463) (lf 3293463))) (node (node (lf 14832328845) (lf 139646903238756) (lf 14832328845) (lf 14832328845)) (node (lf 1613893) (lf 1080966172667134010) (lf 1613893) (lf 1613893)) (node (lf 1663147) (lf 1022431477239513148) (lf 1663147) (lf 1663147)) (node (lf 3342681) (lf 846773490995822624) (lf 3342681) (lf 3342681))) (node (node (lf 15637749925) (lf 1144016570537721914) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 14630551642) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023669) (lf 882782497342226444) (lf 2023669) (lf 2023669)) (node (lf 3506559) (lf 1153030367264423972) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1368199) (lf 102263641554996) (lf 1153029269497610302) (lf 1368199)) (node (lf 93091568025198314593337364) (lf 1144052852273938476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 23086178390) (lf 124804502126612) (lf 23086178390) (lf 23086178390)) (node (lf 9335178535360133824700) (lf 7674701296663068655630) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 151736094466066) (lf 119855693643854) (lf 151736094466066) (lf 151736094466066)) (node (lf 69823216705591) (lf 819252) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 1022431475628900388) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457325) (lf 1044917583901622294) (lf 3457325) (lf 3457325))) (node (node (lf 122606218076303) (lf 1144052852743716988) (lf 122606218076303) (lf 122606218076303)) (node (lf 13490512069) (lf 9298239979323086733370) (lf 13490512069) (lf 13490512069)) (node (lf 138554573168844) (lf 1044959920871243838) (lf 138554573168844) (lf 138554573168844)) (node (lf 3359079) (lf 990895278289027104) (lf 3359079) (lf 3359079))) (node (node (lf 26941055082509) (lf 16644292728) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579145) (lf 16912449638) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007157) (lf 7674638245168773726220) (lf 2007157) (lf 2007157)) (node (lf 1294469) (lf 7305757421183091310630) (lf 1294469) (lf 1294469)))) (node (node (node (lf 1812062219) (lf 837769595174993974) (lf 1153040265150922822) (lf 1812062219)) (node (lf 135802102669463) (lf 112161863598126) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 124804636344342) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445881521099734106302) (lf 6493929535256949604372) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6715326495144419672198) (lf 14362402902) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200551866551) (lf 1135039055815114804) (lf 140200551866551) (lf 140200551866551)) (node (lf 136905372803273) (lf 1044959919260631078) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359035) (lf 1153024868766679062) (lf 3359035) (lf 3359035))) (node (node (lf 11476983971) (lf 918829992099020846) (lf 11476983971) (lf 11476983971)) (node (lf 5302214667) (lf 1135019264605716556) (lf 5302214667) (lf 5302214667)) (node (lf 62129454063665) (lf 140752723689542) (lf 62129454063665) (lf 62129454063665)) (node (lf 3285391) (lf 1044956066809085984) (lf 3285391) (lf 3285391))) (node (node (lf 91277957943849737030778894) (lf 963865983540641836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698569875) (lf 1117024657037197414) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 1153030365653811212) (lf 8523800663) (lf 8523800663)) (node (lf 8925904940) (lf 7231952435987167510576) (lf 8925904940) (lf 8925904940)))) (node (node (node (lf 96217938911371) (lf 1135007170716205110) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639145) (lf 138550143057966) (lf 12416639145) (lf 12416639145)) (node (lf 191321265094732) (lf 1022413882771505178) (lf 191321265094732) (lf 191321265094732)) (node (lf 3293443) (lf 7674584206371291693076) (lf 3293443) (lf 3293443))) (node (node (lf 10671579275) (lf 1106022) (lf 10671579275) (lf 10671579275)) (node (lf 17248526521) (lf 131953610063926) (lf 17248526521) (lf 17248526521)) (node (lf 811083) (lf 1022421581366280248) (lf 811083) (lf 811083)) (node (lf 3211591) (lf 1153025968546758682) (lf 3211591) (lf 3211591))) (node (node (lf 1324087980348203042) (lf 10604019764) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 51132458639373) (lf 119861129461846) (lf 51132458639373) (lf 51132458639373)) (node (lf 9445818464107210014928) (lf 1130531064717836382) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3449251) (lf 6936804524210208047140) (lf 3449251) (lf 3449251))) (node (node (lf 8781442908838841073806) (lf 963872580610506796) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 990910679371776148) (lf 1022408384273760268) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 13872496542763149099064) (lf 1153003977508569102) (lf 13872496542763149099064) (lf 13872496542763149099064)) (node (lf 136348368306220) (lf 1153049059767681072) (lf 136348368306220) (lf 136348368306220))))) (node (node (node (node (lf 1335435) (lf 95666572148782) (lf 7969885255928744820796) (lf 1335435)) (node (lf 12282388643) (lf 835628) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881943) (lf 1022413881966198798) (lf 122610110881943) (lf 122610110881943)) (node (lf 2089211) (lf 7674638246268285353998) (lf 2089211) (lf 2089211))) (node (node (lf 10403094675) (lf 1144016568994218042) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 13690830900) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699579551) (lf 17181728800) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211553) (lf 1153030366190682132) (lf 3211553) (lf 3211553))) (node (node (lf 14832607381) (lf 136348368306278) (lf 14832607381) (lf 14832607381)) (node (lf 13490495683) (lf 119859250413626) (lf 13490495683) (lf 13490495683)) (node (lf 8389533805) (lf 1022439173821022268) (lf 8389533805) (lf 8389533805)) (node (lf 3473755) (lf 140749299908640) (lf 3473755) (lf 3473755))) (node (node (lf 8560118009301034123428) (lf 1294414) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 52232238784583) (lf 138553095848026) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007219) (lf 140746883858444) (lf 2007219) (lf 2007219)) (node (lf 95668115906606) (lf 1153043561404153892) (lf 95668115906606) (lf 95668115906606)))) (node (node (node (lf 1384583) (lf 119855693643828) (lf 1153040264614051902) (lf 1384583)) (node (lf 34638441930791) (lf 1144009971319865390) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711885015) (lf 1022418280415428628) (lf 16711885015) (lf 16711885015)) (node (lf 14093884496544902398014) (lf 8117459183229922230286) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1237015) (lf 9060515918) (lf 1237015) (lf 1237015)) (node (lf 12819325111) (lf 16912449588) (lf 12819325111) (lf 12819325111)) (node (lf 107598678076771388835266596) (lf 140752723410980) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440943) (lf 7674593214670058078230) (lf 3440943) (lf 3440943))) (node (node (lf 122608365592727) (lf 102265185058860) (lf 122608365592727) (lf 122608365592727)) (node (lf 14027399365) (lf 9372080998813587701818) (lf 14027399365) (lf 14027399365)) (node (lf 7584211023) (lf 1022431477776384068) (lf 7584211023) (lf 7584211023)) (node (lf 3506535) (lf 891817184522125344) (lf 3506535) (lf 3506535))) (node (node (lf 90673421238059478307651596) (lf 131951999451236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16107839688) (lf 139654083887216) (lf 16107839688) (lf 16107839688)) (node (lf 8389566565) (lf 6936804511016068513804) (lf 8389566565) (lf 8389566565)) (node (lf 10604290150) (lf 7231979452087373643814) (lf 10604290150) (lf 10604290150)))) (node (node (node (lf 13624254603) (lf 100064618463286) (lf 1153049061244076102) (lf 13624254603)) (node (lf 7010591510958326464662) (lf 1080959575597367342) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 1022418280549646358) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249067261) (lf 1153006176934510612) (lf 17249067261) (lf 17249067261))) (node (node (lf 7896026205551422750854) (lf 1135024762902249558) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642808479) (lf 102266795671606) (lf 105015642808479) (lf 105015642808479)) (node (lf 131957033337000) (lf 1022420481317765168) (lf 131957033337000) (lf 131957033337000)) (node (lf 3506491) (lf 1153035863883120662) (lf 3506491) (lf 3506491))) (node (node (lf 29140078338083) (lf 11678236718) (lf 29140078338083) (lf 29140078338083)) (node (lf 14698504387) (lf 1135024762163740750) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488242360368) (lf 1022439175163199568) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3457393) (lf 6789149506826970382372) (lf 3457393) (lf 3457393))) (node (node (lf 105015240155303) (lf 112155286732844) (lf 105015240155303) (lf 105015240155303)) (node (lf 14832787605) (lf 1144050653250650214) (lf 14832787605) (lf 14832787605)) (node (lf 7986667575) (lf 1153040261258608652) (lf 7986667575) (lf 7986667575)) (node (lf 102263507337260) (lf 8560136023695180660784) (lf 102263507337260) (lf 102263507337260)))) (node (node (node (lf 95668115988614) (lf 102263507501114) (lf 95668115988614) (lf 95668115988614)) (node (lf 16711622809) (lf 1080959575597563950) (lf 16711622809) (lf 16711622809)) (node (lf 1810651) (lf 1044959918455324698) (lf 1810651) (lf 1810651)) (node (lf 3514795) (lf 7010510426915794632724) (lf 3514795) (lf 3514795))) (node (node (lf 14698111123) (lf 16644104312) (lf 14698111123) (lf 14698111123)) (node (lf 140750240579768) (lf 100062404050998) (lf 140750240579768) (lf 140750240579768)) (node (lf 1941731) (lf 1022431476971077688) (lf 1941731) (lf 1941731)) (node (lf 3359055) (lf 792723697592205344) (lf 3359055) (lf 3359055))) (node (node (lf 100617059360931) (lf 100066161967158) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912724082829) (lf 14362132566) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445818464106941382832) (lf 140754334580840) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3375485) (lf 8560118002699601379364) (lf 3375485) (lf 3375485))) (node (node (lf 1450033) (lf 1080966172666970156) (lf 1450033) (lf 1450033)) (node (lf 1098999269854576788) (lf 1022420478901846028) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 136905641107641) (lf 792711602964267022) (lf 136905641107641) (lf 136905641107641)) (node (lf 139647037456428) (lf 7674692312553558081592) (lf 139647037456428) (lf 139647037456428)))))) (node (node (node (node (node (lf 548899) (lf 837765197262700590) (lf 7674701319752812838968) (lf 548899)) (node (lf 11879702697) (lf 1080976068271767596) (lf 11879702697) (lf 11879702697)) (node (lf 52232775721031) (lf 1022435872064864268) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445854497302812360920) (lf 140747018076174) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270349) (lf 102263507681338) (lf 270349) (lf 270349)) (node (lf 94905178124558541550665770) (lf 9372080992216517935150) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810637) (lf 103360737280032) (lf 1810637) (lf 1810637)) (node (lf 3277077) (lf 7010591491709087449108) (lf 3277077) (lf 3277077))) (node (node (lf 102815008776331) (lf 8926314596) (lf 102815008776331) (lf 102815008776331)) (node (lf 4765294659) (lf 9298239977124063477814) (lf 4765294659) (lf 4765294659)) (node (lf 2056431) (lf 855787289937690684) (lf 2056431) (lf 2056431)) (node (lf 3424599) (lf 1044925280483049504) (lf 3424599) (lf 3424599))) (node (node (lf 819750800901554310) (lf 918836589168787514) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301325) (lf 117654590095446) (lf 121510062301325) (lf 121510062301325)) (node (lf 974947) (lf 1152999579327774732) (lf 974947) (lf 974947)) (node (lf 3506557) (lf 8117414159328276348964) (lf 3506557) (lf 3506557)))) (node (node (node (lf 7158066364012550996100) (lf 1135002772535476270) (lf 8560226102284798001212) (lf 7158066364012550996100)) (node (lf 31339638579237) (lf 139646433263660) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571270) (lf 1022425976594284558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050675347516) (lf 8560117990604973473806) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14161207443) (lf 112159112347724) (lf 14161207443) (lf 14161207443)) (node (lf 68723570810925) (lf 139646433083444) (lf 68723570810925) (lf 68723570810925)) (node (lf 139652943757470) (lf 1022418281489170468) (lf 139652943757470) (lf 139652943757470)) (node (lf 3162407) (lf 7674539171474529533974) (lf 3162407) (lf 3162407))) (node (node (lf 120958896783500) (lf 1135039056419192944) (lf 120958896783500) (lf 120958896783500)) (node (lf 56630687948871) (lf 131953878499386) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693613) (lf 140752723607612) (lf 7315693613) (lf 7315693613)) (node (lf 3514795) (lf 1044936275599491104) (lf 3514795) (lf 3514795))) (node (node (lf 11745452195) (lf 1144031963700510806) (lf 11745452195) (lf 11745452195)) (node (lf 52232104501263) (lf 835684) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056419) (lf 7674584201973245181964) (lf 2056419) (lf 2056419)) (node (lf 100066162434102) (lf 7010591501604692099110) (lf 100066162434102) (lf 100066162434102)))) (node (node (node (lf 1384601) (lf 9060532276) (lf 8191291225207982391364) (lf 1384601)) (node (lf 93696104730989123407855638) (lf 9297978763947629002798) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711884953) (lf 1022425976996937748) (lf 16711884953) (lf 16711884953)) (node (lf 141304358953151) (lf 1153040261392826382) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 152837888065559) (lf 136348502523982) (lf 152837888065559) (lf 152837888065559)) (node (lf 12819292319) (lf 138546787418164) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 1022420480646676518) (lf 1908841) (lf 1908841)) (node (lf 3522869) (lf 7674674279463350894614) (lf 3522869) (lf 3522869))) (node (node (lf 999903581552459918) (lf 1294380) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15638143177) (lf 13691043916) (lf 15638143177) (lf 15638143177)) (node (lf 8523735119) (lf 1044959921273897028) (lf 8523735119) (lf 8523735119)) (node (lf 3342697) (lf 990899676335603744) (lf 3342697) (lf 3342697))) (node (node (lf 34637904994343) (lf 136350046027878) (lf 34637904994343) (lf 34637904994343)) (node (lf 1761491) (lf 138546787434596) (lf 1761491) (lf 1761491)) (node (lf 2072821) (lf 1153024868095590412) (lf 2072821) (lf 2072821)) (node (lf 136350046150776) (lf 8560226090190170095654) (lf 136350046150776) (lf 136350046150776)))) (node (node (node (lf 13624369291) (lf 100064484425782) (lf 1153049061915164752) (lf 13624369291)) (node (lf 9076653868811560468630) (lf 9298122879135705120814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 1022431474689376278) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050873) (lf 855765297221861396) (lf 17249050873) (lf 17249050873))) (node (node (lf 14563877013) (lf 119855693725786) (lf 14563877013) (lf 14563877013)) (node (lf 12819341497) (lf 1080963973643878454) (lf 12819341497) (lf 12819341497)) (node (lf 893027) (lf 936845487771353136) (lf 893027) (lf 893027)) (node (lf 3547567) (lf 6936714446720102334490) (lf 3547567) (lf 3547567))) (node (node (lf 92370051022980) (lf 1135002774213197870) (lf 92370051022980) (lf 92370051022980)) (node (lf 51132727140427) (lf 835662) (lf 51132727140427) (lf 51132727140427)) (node (lf 132507057856689) (lf 1022439175700070488) (lf 132507057856689) (lf 132507057856689)) (node (lf 3473779) (lf 6789194542823244169252) (lf 3473779) (lf 3473779))) (node (node (lf 96218744414351) (lf 131948911951916) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443449541) (lf 138001326563388) (lf 16443449541) (lf 16443449541)) (node (lf 17114783927) (lf 1153049057351761932) (lf 17114783927) (lf 17114783927)) (node (lf 119855693643820) (lf 8117504237917893689392) (lf 119855693643820) (lf 119855693643820))))) (node (node (node (node (lf 1335429) (lf 963865986829303854) (lf 1153035866164822072) (lf 1335429)) (node (lf 1466419) (lf 14362001452) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 140752723214348) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302006923448) (lf 8560027918612425900046) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 663585) (lf 1080966174076698682) (lf 663585) (lf 663585)) (node (lf 94905178124557991190806554) (lf 102259816349748) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909938767) (lf 124807857881120) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211543) (lf 7674692292762348781588) (lf 3211543) (lf 3211543))) (node (node (lf 12684845205) (lf 136348502524004) (lf 12684845205) (lf 12684845205)) (node (lf 13624729795) (lf 112162668904506) (lf 13624729795) (lf 13624729795)) (node (lf 1859755) (lf 891816086956720188) (lf 1859755) (lf 1859755)) (node (lf 3211609) (lf 936839987327189024) (lf 3211609) (lf 3211609))) (node (node (lf 15637749927) (lf 1080966175754420282) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132676) (lf 1117010363385954390) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811059) (lf 738667307118886924) (lf 811059) (lf 811059)) (node (lf 3408255) (lf 7674701308757696561188) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1613957) (lf 100064484048948) (lf 8191345264005464424508) (lf 1613957)) (node (lf 33538661720085) (lf 1144046255204073516) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061472918) (lf 1044959917650018318) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345131196) (lf 8117414147233648443406) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1220629) (lf 1144026464464650316) (lf 1220629) (lf 1220629)) (node (lf 2072765) (lf 14630469684) (lf 2072765) (lf 2072765)) (node (lf 811043) (lf 1022424878559035428) (lf 811043) (lf 811043)) (node (lf 3326247) (lf 855766396733489174) (lf 3326247) (lf 3326247))) (node (node (lf 105014032031895) (lf 1135043454599921784) (lf 105014032031895) (lf 105014032031895)) (node (lf 109964519030918) (lf 1080966172667314234) (lf 109964519030918) (lf 109964519030918)) (node (lf 16980517101) (lf 936853182742134846) (lf 16980517101) (lf 16980517101)) (node (lf 3457381) (lf 891816085010481184) (lf 3457381) (lf 3457381))) (node (node (lf 837765199679471754) (lf 1294436) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843434573) (lf 17046683748) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859763) (lf 7010510422517748121612) (lf 1859763) (lf 1859763)) (node (lf 10604306510) (lf 1153022670817132582) (lf 10604306510) (lf 10604306510)))) (node (node (node (lf 1138699) (lf 138547391594548) (lf 1153049061109858372) (lf 1138699)) (node (lf 105015777091751) (lf 837765194913890350) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133398278171) (lf 1044959918052671508) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204310257855) (lf 1153049057485979662) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 100615985488019) (lf 139647037456462) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325151) (lf 138546787434548) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642341) (lf 936839988602601510) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522871) (lf 7674692293861860409366) (lf 3522871) (lf 3522871))) (node (node (lf 11208532131) (lf 95668115243054) (lf 11208532131) (lf 11208532131)) (node (lf 6107537483) (lf 139651667968076) (lf 6107537483) (lf 6107537483)) (node (lf 16175194287) (lf 1022435875957178438) (lf 16175194287) (lf 16175194287)) (node (lf 3457387) (lf 1044949469739221024) (lf 3457387) (lf 3457387))) (node (node (lf 34637770743823) (lf 1144050655398183032) (lf 34637770743823) (lf 34637770743823)) (node (lf 14698602707) (lf 1135043453861691492) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 8191237151226128269324) (lf 8121147479) (lf 8121147479)) (node (lf 139648581034110) (lf 1153043561538371622) (lf 139648581034110) (lf 139648581034110)))) (node (node (node (lf 112159649513604) (lf 1080963975187660854) (lf 8560289170271767347292) (lf 112159649513604)) (node (lf 1405189058262908980) (lf 11677777966) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 9224371956382669815962) (lf 140754333909014) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 140747420729364) (lf 3162371) (lf 3162371))) (node (node (lf 50031738707979) (lf 1089636) (lf 50031738707979) (lf 50031738707979)) (node (lf 17248542905) (lf 8855419040162426601526) (lf 17248542905) (lf 17248542905)) (node (lf 909411) (lf 140754334122032) (lf 909411) (lf 909411)) (node (lf 3293509) (lf 1153022670011826202) (lf 3293509) (lf 3293509))) (node (node (lf 11275640964) (lf 10603839540) (lf 11275640964) (lf 11275640964)) (node (lf 51132727140421) (lf 17046683726) (lf 51132727140421) (lf 51132727140421)) (node (lf 141303419314353) (lf 1044959922884509788) (lf 141303419314353) (lf 141303419314353)) (node (lf 3375481) (lf 8191147092427720228900) (lf 3375481) (lf 3375481))) (node (node (lf 131404458745999) (lf 963870381587218476) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443482261) (lf 1022401787203895308) (lf 16443482261) (lf 16443482261)) (node (lf 13872496543863466164312) (lf 1153002877996924942) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 9060532268) (lf 1153040263674527792) (lf 9060532268) (lf 9060532268))))) (node (node (node (node (lf 1335431) (lf 95666437914670) (lf 7674701321951836094524) (lf 1335431)) (node (lf 3959840803) (lf 1080983764853276716) (lf 3959840803) (lf 3959840803)) (node (lf 119311441748119) (lf 124804099473422) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007707) (lf 8560036925811680657422) (lf 1007707) (lf 1007707))) (node (node (lf 1812111379) (lf 1135009369605242938) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150620029082) (lf 1080966172666970164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699612375) (lf 138003473989664) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326231) (lf 1153024868632461332) (lf 3326231) (lf 3326231))) (node (node (lf 14832607387) (lf 139647037456484) (lf 14832607387) (lf 14832607387)) (node (lf 178125984538690) (lf 1135009369000886330) (lf 178125984538690) (lf 178125984538690)) (node (lf 9224444023323630321834) (lf 972880880249536572) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3359067) (lf 936845484885409824) (lf 3359067) (lf 3359067))) (node (node (lf 12416589993) (lf 13691502668) (lf 12416589993) (lf 12416589993)) (node (lf 8707854107422429315212) (lf 14630568026) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056437) (lf 936825693675978764) (lf 2056437) (lf 2056437)) (node (lf 3539327) (lf 8560226089090658467876) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1630343) (lf 112159112134708) (lf 1153030369009254462) (lf 1630343)) (node (lf 93091568025196665124454420) (lf 963865983540690990) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 189124053770326) (lf 1022407285298987028) (lf 189124053770326) (lf 189124053770326)) (node (lf 2089087) (lf 8560145012202737745934) (lf 2089087) (lf 2089087))) (node (node (lf 18522472469) (lf 1089614) (lf 18522472469) (lf 18522472469)) (node (lf 69823216705583) (lf 835636) (lf 69823216705583) (lf 69823216705583)) (node (lf 59930162274341) (lf 1022439172210409508) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522861) (lf 140747554947094) (lf 3522861) (lf 3522861))) (node (node (lf 122608365592731) (lf 1144052852877934716) (lf 122608365592731) (lf 122608365592731)) (node (lf 14027399367) (lf 9372026955618059157562) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 140752723623998) (lf 1957999) (lf 1957999)) (node (lf 3408231) (lf 999902477677985824) (lf 3408231) (lf 3408231))) (node (node (lf 33538393350157) (lf 16912728188) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027423944) (lf 17046683750) (lf 14027423944) (lf 14027423944)) (node (lf 8389599349) (lf 8191147079233580695564) (lf 8389599349) (lf 8389599349)) (node (lf 1294471) (lf 7674692302657953431590) (lf 1294471) (lf 1294471)))) (node (node (node (lf 9597722763) (lf 837769595309211702) (lf 8191345269503022563398) (lf 9597722763)) (node (lf 105015642841239) (lf 963865983540903982) (lf 105015642841239) (lf 105015642841239)) (node (lf 50033349713947) (lf 1022407285433204758) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445881521099733975230) (lf 6789077440436839301140) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7895918115861830975622) (lf 117656670470230) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911243935) (lf 1144046255204073524) (lf 105015911243935) (lf 105015911243935)) (node (lf 136905372803241) (lf 140752723427366) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391803) (lf 7674701301061115166742) (lf 3391803) (lf 3391803))) (node (node (lf 12013854883) (lf 95668115456046) (lf 12013854883) (lf 12013854883)) (node (lf 13758980291) (lf 9372026965513663807564) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510992464) (lf 140754334302278) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3375473) (lf 140752253059104) (lf 3375473) (lf 3375473))) (node (node (lf 97318524510375) (lf 11677319212) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832836819) (lf 1135039055815114854) (lf 14832836819) (lf 14832836819)) (node (lf 8523800631) (lf 8191291194421656813580) (lf 8523800631) (lf 8523800631)) (node (lf 9060122668) (lf 1153022671488221232) (lf 9060122668) (lf 9060122668)))) (node (node (node (lf 783713206178758790) (lf 1144014369836744758) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12416639129) (lf 139649654702126) (lf 12416639129) (lf 12416639129)) (node (lf 191323345494092) (lf 846761398985261082) (lf 191323345494092) (lf 191323345494092)) (node (lf 3326211) (lf 8560027921910960783380) (lf 3326211) (lf 3326211))) (node (node (lf 12550660251) (lf 16107217008) (lf 12550660251) (lf 12550660251)) (node (lf 17248526513) (lf 136351656640566) (lf 17248526513) (lf 17248526513)) (node (lf 811051) (lf 1022424879901212728) (lf 811051) (lf 811051)) (node (lf 3293511) (lf 1153035864151556122) (lf 3293511) (lf 3293511))) (node (node (lf 1324114368627269666) (lf 138549069316148) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 100344827939109294114947140) (lf 8855419057754612645974) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9445818464107210014896) (lf 140752723886174) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3473785) (lf 7010591500505180471332) (lf 3473785) (lf 3473785))) (node (node (lf 8781505959783715651726) (lf 981886979388424236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269854691476) (lf 1022413881831981068) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 136905775456441) (lf 7674539167076483022862) (lf 136905775456441) (lf 136905775456441)) (node (lf 138547391594540) (lf 7010609525898806263864) (lf 138547391594540) (lf 138547391594540))))) (node (node (node (node (lf 1597579) (lf 1080959577006932014) (lf 8191246184813662093372) (lf 1597579)) (node (lf 12282388627) (lf 16107044908) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 1022418280012775438) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056411) (lf 8560081961807954444302) (lf 2056411) (lf 2056411))) (node (node (lf 12013707411) (lf 112159112151116) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 112156897542196) (lf 1548349) (lf 1548349)) (node (lf 139652943790294) (lf 17181925408) (lf 139652943790294) (lf 139652943790294)) (node (lf 3244321) (lf 1153035863748902932) (lf 3244321) (lf 3244321))) (node (node (lf 14832607373) (lf 138547391594598) (lf 14832607373) (lf 14832607373)) (node (lf 13758931139) (lf 8855419042361449857082) (lf 13758931139) (lf 13758931139)) (node (lf 7584194637) (lf 1130525564877914172) (lf 7584194637) (lf 7584194637)) (node (lf 3490139) (lf 846777889042399264) (lf 3490139) (lf 3490139))) (node (node (lf 1400875) (lf 138549069316174) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 139652607492186) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056439) (lf 6125057699778824273932) (lf 2056439) (lf 2056439)) (node (lf 95668115922990) (lf 1153049058962374692) (lf 95668115922990) (lf 95668115922990)))) (node (node (node (lf 1646727) (lf 1089588) (lf 1153042463637340222) (lf 1646727)) (node (lf 34638441930775) (lf 6863008546213539004462) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384921) (lf 846758100450377748) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544365527102) (lf 1153030365788028942) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 47832446984211) (lf 8926314574) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819325103) (lf 17046683700) (lf 12819325103) (lf 12819325103)) (node (lf 57731273252903) (lf 140754334023716) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 8560036930209727168534) (lf 3457327) (lf 3457327))) (node (node (lf 122608365592719) (lf 112160789856300) (lf 122608365592719) (lf 122608365592719)) (node (lf 14564270277) (lf 13690847308) (lf 14564270277) (lf 14564270277)) (node (lf 7584210991) (lf 1022435875822960708) (lf 7584210991) (lf 7584210991)) (node (lf 3539303) (lf 936853181466918944) (lf 3539303) (lf 3539303))) (node (node (lf 90673421238057828838834188) (lf 136350046027876) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131955422757064) (lf 138555109113976) (lf 131955422757064) (lf 131955422757064)) (node (lf 8389566517) (lf 7231952416195958210572) (lf 8389566517) (lf 8389566517)) (node (lf 10604306534) (lf 7674701309857208188966) (lf 10604306534) (lf 10604306534)))) (node (node (node (lf 10403045515) (lf 963870384741597238) (lf 8191345275000580702288) (lf 10403045515)) (node (lf 9076653869361651925158) (lf 1144009971320078382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584816600607743361050) (lf 846759199962005526) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304358969585) (lf 738671705165398036) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10268893333) (lf 1144031962022789206) (lf 10268893333) (lf 10268893333)) (node (lf 140200551833775) (lf 9297996782744185028662) (lf 140200551833775) (lf 140200551833775)) (node (lf 136355079848104) (lf 1022421580829409328) (lf 136355079848104) (lf 136355079848104)) (node (lf 3522875) (lf 1153043560464629782) (lf 3522875) (lf 3522875))) (node (node (lf 55528894341157) (lf 95668115636270) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698504331) (lf 14630469710) (lf 14698504331) (lf 14698504331)) (node (lf 13577312604388730732592) (lf 1044959922079203408) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3482023) (lf 6936723459416915230756) (lf 3482023) (lf 3482023))) (node (node (lf 97318524477583) (lf 5234917420) (lf 97318524477583) (lf 97318524477583)) (node (lf 14161584277) (lf 1144052852273938534) (lf 14161584277) (lf 14161584277)) (node (lf 17114800375) (lf 8191345237617185357836) (lf 17114800375) (lf 17114800375)) (node (lf 112159112134700) (lf 1153024870511509552) (lf 112159112134700) (lf 112159112134700)))) (node (node (node (lf 122893) (lf 102263641718842) (lf 122893) (lf 122893)) (node (lf 1116994424628641944) (lf 1135002771931316270) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 139103053766861) (lf 124805575901216) (lf 139103053766861) (lf 139103053766861)) (node (lf 3383707) (lf 6789194534027151147028) (lf 3383707) (lf 3383707))) (node (node (lf 12550627467) (lf 16912523388) (lf 12550627467) (lf 12550627467)) (node (lf 140750240579760) (lf 1144014369366769718) (lf 140750240579760) (lf 140750240579760)) (node (lf 2056429) (lf 1130524465097834552) (lf 2056429) (lf 2056429)) (node (lf 3408207) (lf 828752495148040224) (lf 3408207) (lf 3408207))) (node (node (lf 6715398561535624495238) (lf 981884784928833590) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 112713566560397) (lf 131955757547606) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445818463007429755056) (lf 639588115048153100) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3391869) (lf 1153022670682914852) (lf 3391869) (lf 3391869))) (node (node (lf 3288719405) (lf 1116994970222805036) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 1022421578413490188) (lf 1761367) (lf 1761367)) (node (lf 141303956185305) (lf 828740400520101902) (lf 141303956185305) (lf 141303956185305)) (node (lf 95666437521454) (lf 7969840217733447778360) (lf 95666437521454) (lf 95666437521454)))))) (node (node (node (node (node (lf 1161964990027153418) (lf 918829990421299246) (lf 1153025970560024632) (lf 1161964990027153418)) (node (lf 16174686383) (lf 639020) (lf 16174686383) (lf 16174686383)) (node (lf 65427317923927) (lf 1022439170599796748) (lf 65427317923927) (lf 65427317923927)) (node (lf 9445854497302812360888) (lf 6125057700878335901710) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 401421) (lf 102263641899066) (lf 401421) (lf 401421)) (node (lf 94905178124558541550665754) (lf 12214255668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2072797) (lf 124807186710560) (lf 2072797) (lf 2072797)) (node (lf 3293461) (lf 7674674278363839266836) (lf 3293461) (lf 3293461))) (node (node (lf 120409073901723) (lf 9060532324) (lf 120409073901723) (lf 120409073901723)) (node (lf 5570601027) (lf 9372026953419035902006) (lf 5570601027) (lf 5570601027)) (node (lf 1958091) (lf 1022421581634715708) (lf 1958091) (lf 1958091)) (node (lf 3473751) (lf 140748494503968) (lf 3473751) (lf 3473751))) (node (node (lf 11342766245) (lf 102265185222714) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323533) (lf 1117010363385938006) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 666609712812425228) (lf 974931) (lf 974931)) (node (lf 3539325) (lf 8191201135623248773156) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1155205) (lf 1135002772669693998) (lf 1153035866433257532) (lf 1155205)) (node (lf 33538930286629) (lf 138546787434540) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191327264458147414166) (lf 936826794463068174) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088513050138345532) (lf 1153022669206519822) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12013756563) (lf 1080976069681348684) (lf 12013756563) (lf 12013756563)) (node (lf 1548475) (lf 14362001460) (lf 1548475) (lf 1548475)) (node (lf 827491) (lf 846766896543399972) (lf 827491) (lf 827491)) (node (lf 3211559) (lf 747680004065984534) (lf 3211559) (lf 3211559))) (node (node (lf 990895282450497676) (lf 1135039056553410672) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1468229558850871362) (lf 136351925076026) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 8389501005) (lf 140754334220348) (lf 8389501005) (lf 8389501005)) (node (lf 3375461) (lf 140749836845088) (lf 3375461) (lf 3375461))) (node (node (lf 12550791339) (lf 14631026778) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644900102929465414) (lf 16107044964) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056403) (lf 8191093036038052151308) (lf 2056403) (lf 2056403)) (node (lf 102265185673274) (lf 7231952430489609371686) (lf 102265185673274) (lf 102265185673274)))) (node (node (node (lf 1646745) (lf 131950321729588) (lf 1153035866970128452) (lf 1646745)) (node (lf 93696104730988573316399126) (lf 9371765740242601426990) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117012018962432152) (lf 936830092997951508) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141304358887647) (lf 8191345238716696985614) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 100615985504407) (lf 138547391594574) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325175) (lf 139646433263668) (lf 17114325175) (lf 17114325175)) (node (lf 62129454243941) (lf 1022421580158320678) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408183) (lf 1153022669743390742) (lf 3408183) (lf 3408183))) (node (node (lf 999903581552427150) (lf 10604036140) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8560262142083443769540) (lf 131955086458956) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735087) (lf 140752723673156) (lf 8523735087) (lf 8523735087)) (node (lf 3359083) (lf 140750776483872) (lf 3359083) (lf 3359083))) (node (node (lf 26941189316623) (lf 138549069316198) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794259) (lf 139646433280100) (lf 1794259) (lf 1794259)) (node (lf 2023543) (lf 7674701295563557027852) (lf 2023543) (lf 2023543)) (node (lf 138549069389948) (lf 1153035864956862502) (lf 138549069389948) (lf 138549069389948)))) (node (node (node (lf 7453250302387237781643) (lf 100064484442166) (lf 8191345279398627213400) (lf 7453250302387237781643)) (node (lf 1515577) (lf 119858445107246) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 1022435872735952918) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050865) (lf 891794094777696276) (lf 17249050865) (lf 17249050865))) (node (node (lf 14564139161) (lf 119855693742170) (lf 14564139161) (lf 14564139161)) (node (lf 12819341489) (lf 117659958689846) (lf 12819341489) (lf 12819341489)) (node (lf 1007725) (lf 1022438073504071728) (lf 1007725) (lf 1007725)) (node (lf 3178821) (lf 1153011674895384602) (lf 3178821) (lf 3178821))) (node (node (lf 92370051022980) (lf 1144009973467955246) (lf 92370051022980) (lf 92370051022980)) (node (lf 51132458688581) (lf 16107044942) (lf 51132458688581) (lf 51132458688581)) (node (lf 141303419347121) (lf 1044959922616074328) (lf 141303419347121) (lf 141303419347121)) (node (lf 3506547) (lf 6936768495413189017636) (lf 3506547) (lf 3506547))) (node (node (lf 105015105904783) (lf 138546787024940) (lf 105015105904783) (lf 105015105904783)) (node (lf 14564237461) (lf 1022395190134030348) (lf 14564237461) (lf 14564237461)) (node (lf 16577650871) (lf 666610812324053006) (lf 16577650871) (lf 16577650871)) (node (lf 1089580) (lf 8191291214212866113584) (lf 1089580) (lf 1089580))))) (node (node (node (node (lf 1597573) (lf 981880385204600878) (lf 8191345261806441168952) (lf 1597573)) (node (lf 3691421747) (lf 117654589980716) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 140754333827084) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854496202495295672) (lf 1153011674090078222) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 663601) (lf 1080966174210916410) (lf 663601) (lf 663601)) (node (lf 105015911276699) (lf 981886979388424244) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451415) (lf 124808529051680) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 7969840197942238478356) (lf 3227927) (lf 3227927))) (node (node (lf 14832328853) (lf 138547391594596) (lf 14832328853) (lf 14832328853)) (node (lf 14161600707) (lf 8855355991966666555450) (lf 14161600707) (lf 14161600707)) (node (lf 2056395) (lf 1022425979681292348) (lf 2056395) (lf 2056395)) (node (lf 3227993) (lf 140748628738080) (lf 3227993) (lf 3227993))) (node (node (lf 11879653541) (lf 1116994972773449786) (lf 11879653541) (lf 11879653541)) (node (lf 8117504253868195217548) (lf 1135024762163871830) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 792710503452639244) (lf 679987) (lf 679987)) (node (lf 3441023) (lf 1153025969217847332) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1171591) (lf 100064618266676) (lf 8560289152679581302844) (lf 1171591)) (node (lf 64324987297813) (lf 1135043453861691436) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 140752723230734) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345000124) (lf 8560136005003482988558) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 151736094466066) (lf 117656670355534) (lf 151736094466066) (lf 151736094466066)) (node (lf 1564735) (lf 1080983764853276724) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 1022425978070679588) (lf 1859779) (lf 1859779)) (node (lf 3375405) (lf 891795194289324054) (lf 3375405) (lf 3375405))) (node (node (lf 122606218076311) (lf 1144050653720461432) (lf 122606218076311) (lf 122606218076311)) (node (lf 117661167575174) (lf 1135009369001066554) (lf 117661167575174) (lf 117661167575174)) (node (lf 16175177933) (lf 1022431477373730878) (lf 16175177933) (lf 16175177933)) (node (lf 3506533) (lf 936852081955274784) (lf 3506533) (lf 3506533))) (node (node (lf 33538124898341) (lf 1294438) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965263) (lf 16107044966) (lf 7583965263) (lf 7583965263)) (node (lf 1728691) (lf 7674593209172499939340) (lf 1728691) (lf 1728691)) (node (lf 117658348478550) (lf 7010609516003201613862) (lf 117658348478550) (lf 117658348478550)))) (node (node (node (lf 1006739467) (lf 139646903238708) (lf 8117504250012521594950) (lf 1006739467)) (node (lf 105015777091735) (lf 9297996778346138517550) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133398212635) (lf 140752723279892) (lf 51133398212635) (lf 51133398212635)) (node (lf 140203773386943) (lf 675621310113693716) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 118208171532435) (lf 981902375437156438) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015911309487) (lf 139646433280052) (lf 105015911309487) (lf 105015911309487)) (node (lf 1621357445551800420) (lf 1022431475763118118) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3211577) (lf 7969840199041750106134) (lf 3211577) (lf 3211577))) (node (node (lf 11476967587) (lf 819750800296689710) (lf 11476967587) (lf 11476967587)) (node (lf 5302214723) (lf 112157031956556) (lf 5302214723) (lf 5302214723)) (node (lf 17114718383) (lf 1022439174492110918) (lf 17114718383) (lf 17114718383)) (node (lf 3506539) (lf 140751447654432) (lf 3506539) (lf 3506539))) (node (node (lf 34637770711055) (lf 819750793317302316) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134467) (lf 1144050653250650212) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 1153029266142167052) (lf 8121147447) (lf 8121147447)) (node (lf 95666437472300) (lf 1153049059096592422) (lf 95666437472300) (lf 95666437472300)))) (node (node (node (lf 1171471) (lf 1116992772072472630) (lf 1153049062720471132) (lf 1171471)) (node (lf 171531867463734) (lf 131953073193006) (lf 171531867463734) (lf 171531867463734)) (node (lf 1810525) (lf 124804904779802) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 6493992585651732906004) (lf 3195139) (lf 3195139))) (node (node (lf 1270064574753816586) (lf 1106020) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 17248542897) (lf 12214632502) (lf 17248542897) (lf 17248542897)) (node (lf 909387) (lf 846777891659677752) (lf 909387) (lf 909387)) (node (lf 3342661) (lf 7231970438291049119770) (lf 3342661) (lf 3342661))) (node (node (lf 1368103) (lf 119857371365428) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 136347495727182) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789224625) (lf 140752723869788) (lf 132506789224625) (lf 132506789224625)) (node (lf 3408249) (lf 8560081973902582349860) (lf 3408249) (lf 3408249))) (node (node (lf 7010555477762724118670) (lf 12214255660) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16443285653) (lf 124803965255692) (lf 16443285653) (lf 16443285653)) (node (lf 13872496543863466164280) (lf 675618011578810382) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 131950321729580) (lf 1153042462697816112) (lf 131950321729580) (lf 131950321729580))))) (node (node (node (node (lf 1597575) (lf 95666572132398) (lf 8191210156016643063868) (lf 1597575)) (node (lf 3959840787) (lf 1135026961187029036) (lf 3959840787) (lf 3959840787)) (node (lf 122610110881991) (lf 1022407284896333838) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007675) (lf 1153012773601722382) (lf 1007675) (lf 1007675))) (node (node (lf 1812127763) (lf 1135009369739460666) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150619963546) (lf 1135009369000722484) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245099679) (lf 124809468690464) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277083) (lf 7674701299961603538964) (lf 3277083) (lf 3277083))) (node (node (lf 12684796045) (lf 131950321729638) (lf 12684796045) (lf 12684796045)) (node (lf 178127595151426) (lf 117660227125306) (lf 178127595151426) (lf 178127595151426)) (node (lf 1941613) (lf 1022438074309378108) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 999895880608120864) (lf 3391835) (lf 3391835))) (node (node (lf 15637815465) (lf 1080976071359070284) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898083468) (lf 131956025983066) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007267) (lf 990868890009731084) (lf 2007267) (lf 2007267)) (node (lf 10604290092) (lf 1153035864822644772) (lf 10604290092) (lf 10604290092)))) (node (node (node (lf 1106053) (lf 8926117940) (lf 8560226103384309628990) (lf 1106053)) (node (lf 1499191) (lf 11677368366) (lf 1499191) (lf 1499191)) (node (lf 23086432345) (lf 1022408384810631188) (lf 23086432345) (lf 23086432345)) (node (lf 14093884496544902529118) (lf 1153025967741452302) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1220755) (lf 1105998) (lf 1220755) (lf 1220755)) (node (lf 69823216672815) (lf 16107044916) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280644) (lf 1130525563267301412) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359023) (lf 6936714444521079078934) (lf 3359023) (lf 3359023))) (node (node (lf 105014031999119) (lf 95668115193900) (lf 105014031999119) (lf 105014031999119)) (node (lf 14564270279) (lf 9298276008120105762874) (lf 14564270279) (lf 14564270279)) (node (lf 7584211047) (lf 140754334236734) (lf 7584211047) (lf 7584211047)) (node (lf 3424615) (lf 1044938474622779424) (lf 3424615) (lf 3424615))) (node (node (lf 33538124849165) (lf 17046945918) (lf 33538124849165) (lf 33538124849165)) (node (lf 131955422757064) (lf 136355548954736) (lf 131955422757064) (lf 131955422757064)) (node (lf 8121131109) (lf 8560081960708442816524) (lf 8121131109) (lf 8121131109)) (node (lf 10604290148) (lf 7969840207837843128358) (lf 10604290148) (lf 10604290148)))) (node (node (node (lf 10403029131) (lf 918834388467810358) (lf 1153042464174211142) (lf 10403029131)) (node (lf 100617327796375) (lf 11677581358) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961290) (lf 1022408384944848918) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445881521099197104318) (lf 7010438369321756573716) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7896026202252887867526) (lf 117656670486614) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 140200551866543) (lf 1144050653250650164) (lf 140200551866543) (lf 140200551866543)) (node (lf 136355549880520) (lf 140754334040102) (lf 136355549880520) (lf 136355549880520)) (node (lf 3440955) (lf 1153025968278323222) (lf 3440955) (lf 3440955))) (node (node (lf 12013887651) (lf 963865988372807726) (lf 12013887651) (lf 12013887651)) (node (lf 14698520779) (lf 14362001486) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510992432) (lf 1022435876628267088) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3408241) (lf 140752387293216) (lf 3408241) (lf 3408241))) (node (node (lf 105015240155307) (lf 1080959575597105196) (lf 105015240155307) (lf 105015240155307)) (node (lf 14564352197) (lf 1144046255204073574) (lf 14564352197) (lf 14564352197)) (node (lf 7986798679) (lf 8560226075896518934540) (lf 7986798679) (lf 7986798679)) (node (lf 100064484048940) (lf 7674692308155511570480) (lf 100064484048940) (lf 100064484048940)))) (node (node (node (lf 86871016292486) (lf 1144014369970962486) (lf 86871016292486) (lf 86871016292486)) (node (lf 16711622839) (lf 95664357539886) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 1022424877887946778) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 6494001592850987663380) (lf 3416479) (lf 3416479))) (node (node (lf 14698143899) (lf 16107233392) (lf 14698143899) (lf 14698143899)) (node (lf 17248493745) (lf 138550679928886) (lf 17248493745) (lf 17248493745)) (node (lf 109412288176133264657432618) (lf 1022425979412856888) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342663) (lf 1153049058291286042) (lf 3342663) (lf 3342663))) (node (node (lf 1324114369164140578) (lf 139648580960308) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 100344827939109294114947084) (lf 9298140915524447191126) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8892402629997261095088) (lf 140754334498910) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3187075) (lf 7231952429390097743908) (lf 3187075) (lf 3187075))) (node (node (lf 8781505959783715618958) (lf 12482723884) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098997070428668052) (lf 1022418279878557708) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 136905641238745) (lf 1153006176531857422) (lf 136905641238745) (lf 136905641238745)) (node (lf 138547525812268) (lf 7231970454783723536440) (lf 138547525812268) (lf 138547525812268))))) (node (node (node (node (lf 1335443) (lf 1080959577141149742) (lf 8560181066288524214332) (lf 1335443)) (node (lf 12550824099) (lf 16643981356) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 846754801915494414) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056379) (lf 1153018271159943182) (lf 2056379) (lf 2056379))) (node (node (lf 14161191059) (lf 13691297868) (lf 14161191059) (lf 14161191059)) (node (lf 33539064504365) (lf 1135019264605519924) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610177982622) (lf 1022408385884373028) (lf 122610177982622) (lf 122610177982622)) (node (lf 3195173) (lf 1153043560330412052) (lf 3195173) (lf 3195173))) (node (node (lf 103364428988556) (lf 138547525812326) (lf 103364428988556) (lf 103364428988556)) (node (lf 13758963909) (lf 9298140900131284402234) (lf 13758963909) (lf 13758963909)) (node (lf 7584194605) (lf 1044938474623098940) (lf 7584194605) (lf 7584194605)) (node (lf 3195229) (lf 855785088431357984) (lf 3195229) (lf 3195229))) (node (node (lf 3154485291) (lf 139648580960334) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784527) (lf 119853613351002) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023651) (lf 6493992581253686394892) (lf 2023651) (lf 2023651)) (node (lf 10604290100) (lf 7010555472807673069606) (lf 10604290100) (lf 10604290100)))) (node (node (node (lf 1253509) (lf 1105972) (lf 1153043563148984382) (lf 1253509)) (node (lf 31339772698647) (lf 7896026214343152943150) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043081) (lf 1022420479438716948) (lf 136903762043081) (lf 136903762043081)) (node (lf 115457101795695841518534718) (lf 8117504219226196017166) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 152835740327954) (lf 9060532302) (lf 152835740327954) (lf 152835740327954)) (node (lf 12819325087) (lf 6845923380) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563847118798918) (lf 1022413883576811558) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375413) (lf 1153012774138593302) (lf 3375413) (lf 3375413))) (node (node (lf 855771350710796430) (lf 10603839532) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15638012101) (lf 117661435084876) (lf 15638012101) (lf 15638012101)) (node (lf 8523735143) (lf 1022438074846249028) (lf 8523735143) (lf 8523735143)) (node (lf 3211625) (lf 999903577189629984) (lf 3211625) (lf 3211625))) (node (node (lf 1433647) (lf 138549069316196) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 139654620758136) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 7674674273965792755724) (lf 7852564533) (lf 7852564533)) (node (lf 131951999623280) (lf 8560145025396877279270) (lf 131951999623280) (lf 131951999623280)))) (node (node (node (lf 11476787339) (lf 981884783251111990) (lf 8560280156475442823248) (lf 11476787339)) (node (lf 9076653869361651925142) (lf 8043744282121173909550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825607806998102042) (lf 1022420479572934678) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249067257) (lf 792714901499150356) (lf 17249067257) (lf 17249067257))) (node (node (lf 12416393367) (lf 1144031962157006934) (lf 12416393367) (lf 12416393367)) (node (lf 140200551833759) (lf 112162400469046) (lf 140200551833759) (lf 140200551833759)) (node (lf 1117024664621220008) (lf 1022424879364341808) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3162431) (lf 1153049058022850582) (lf 3162431) (lf 3162431))) (node (node (lf 1315079681447600162) (lf 95668115652654) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 981896882577490058) (lf 1080983764853276750) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507192074417) (lf 1044949471014486096) (lf 132507192074417) (lf 132507192074417)) (node (lf 3359091) (lf 7010510435711887654948) (lf 3359091) (lf 3359091))) (node (node (lf 105015240155279) (lf 119852807651372) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832836805) (lf 9372063014101892137072) (lf 14832836805) (lf 14832836805)) (node (lf 16712130775) (lf 1153042460281896972) (lf 16712130775) (lf 16712130775)) (node (lf 8926117932) (lf 1153025970023153712) (lf 8926117932) (lf 8926117932)))) (node (node (node (lf 270351) (lf 963872583899070522) (lf 270351) (lf 270351)) (node (lf 1531963) (lf 1144009971320274990) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 124805710135328) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 7674638249566820237332) (lf 3178773) (lf 3178773))) (node (node (lf 14698111115) (lf 16912539772) (lf 14698111115) (lf 14698111115)) (node (lf 140750240546992) (lf 1116992771199909942) (lf 140750240546992) (lf 140750240546992)) (node (lf 1941707) (lf 1044959920468590648) (lf 1941707) (lf 1941707)) (node (lf 3440975) (lf 846766893925957664) (lf 3440975) (lf 3440975))) (node (node (lf 783718705347707014) (lf 12215107638) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121510062301381) (lf 136353804124246) (lf 121510062301381) (lf 121510062301381)) (node (lf 974965) (lf 6493893502061884063756) (lf 974965) (lf 974965)) (node (lf 3416479) (lf 7010609514903689986084) (lf 3416479) (lf 3416479))) (node (node (lf 62125695688749) (lf 1135009369000722476) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775721043) (lf 1022424876948422668) (lf 52232775721043) (lf 52232775721043)) (node (lf 141303956185273) (lf 846754799298019342) (lf 141303956185273) (lf 141303956185273)) (node (lf 819750798618968110) (lf 8191201146618365050936) (lf 819750798618968110) (lf 819750798618968110)))))))
set_option maxRecDepth 524288 in
private def p30376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b744fc8b0aa2cf08441098a8a8d931dcc36450c38b7e35ee3b98d378ec61642387c76b0e1d2dde39c86d896c30ac458547078bae103c38384be96b72d842478b5a96c32ddc2498b60948b0acc4fcc2b51489059640b89e30b3a14142ca85750c0e34dc0ca81651af6012c868803513f2247a0b2c1651af700ac0168d7b197a12cc6a44ac585460a843e941658b2a167430381951a6e186c30f804b21a2005401a82f104ee0bac0b289f91116248c42288690fda057415082b31efd27e66bd8cd7097a35520b2c19502c9278e2ce85050b2a134c2b983410c09205e40b861f1756349c4f189f91525278e1508ac50546278a69bc59d0b2a1814073860693f30a944fc4817902e16742ca86090c0e13542698d3696b3123c2488b589a6f1114443c8ed11de012a40bd16909a60664288850505ca0bc413d82771a6e33b4861881719ae07c40e28814902f186c13d89150c3e42e48b38887056a205a8b4c50505e215d28b3c5110a0a43440259165805e07e248ac913122a012a8b1c2f10c0d4586073804aa2bf081c17f4b5b89222d6a8aec20900950fee30c848720f50fce1f9859907f5456e187830907e143b630e847921d9425630c85c521291c163b9870489b30f1c26c47498a760eb427b8749074d45663928702a10f14e424785d3210d455e37286dc8e731d7439c50f589ee43d436c50f18c2e0acc87846398f121b4c30986390b120a128aad0af0ef544f632d913c8df71dec3c586faa1ef12a487b51538ba214fc31b51518a1616ac2355117864a12fa2c0c581222d453e2cd821f07e20c74012514d8a5a199c316511d867e012a83bc357078e11dc23550758c3e41d414c9077043e088488e50758c3e144c0d481ab20e9452e1539130a1e7086487947498e921dfc37e46d18e461b428a4c5390c6d451e2a685788e9b1d3427b51458a96194288dc5e30ca11df630f85af043e088488d846c8cef19dc3be5143875a1562882c615069a149c882467d8cfa1dec31251418c3e069c15e8296a27f069c28a42d78c3e069c16b854f0cb2168c14d513181ea44c238ac78b0e29445e30a845b08b213bc88b463d8c2618f289ec2ab0c3e44ee2e284870c5d44e62a2863ca153187c85451378a96195a38bc5d50c75160630887890f1a19f433b877b0e2e116c22c84e90b02188a89ac5c507e944ce13381fb05f144c630f821905a20a521e4c3c907960092897c61f05b21962216c5e701a20992213c42d0b42109a896c5470c26175415b8638a2571ae4894c6130ba214fc31c44c38952130a893c2dd0ca54496258817ea10f421c31b51238cfa1d1c27b471d89ee1dec3c587468cf719ec38e51218a4e11c4850c4910c264484311877b0cfa1c543c490a0a24312441a885450c2615fc2c086372026115a88fc77f0e2d44761ae911b86b600921aac35906aa0092809d0130e2d446687d878ea22f161c31b5115895e12c40125113879a125c23651118ba6124c31b510f8f061be63ae86f8a21b1e4431b510b8aae44263be877f0ead441e83e87548d6f147c87c85570d6e1e2c3aa51058f1a19dc38b87890cfa1dec23886230b02115a881c5392203184c31c46d58bce034412f46b9a1d21e220e9c4a909ee1d2433b86b90e6a1e340e984c3074a18fa33cc4a90daa1b6433b86790d721cd43a681d309860e8c27b50ff84320a9c87950fd8d7643ee3b98736a1f3067c0ff81d0a10b421427b50f7864a130a383c7390eba1c1a87ac75d0e9943ce284850505760a4a878c213050943be1e685e7092e034421746378c2618da876c5c50c5543ae38a90e98f161dea35ec75d0d79439e2f082770c15439610e85b1014a097a871c30906594386016805b06fa01b20b3c02b030e059a057c095015e437e0a490dd8d021de434d409f879a119a04ec09f013a16c286dc5a30b5e109286cc413083216c286bc02901c6012a0b3c14d02cd0c3601a830ca1ab0a8c143430d861a0caa869c333066a0e32868c0330316012a731c10b0222398a867c3570a29433619a83baa19700d419c804aa1933d642a98f4e8d3f1de434f50c180664302863c187006605340c050c583b642fa861c033031643060c0800d009542fe019818903051bc63bb86f0a17b186c2ee90bb8a9e0b2c32950b984f209ec02550b78686012a272c4e509d6164414290b58ec61dcc36b50b38bbe10fc21250b1879a1874236835b065942be3c586d2a15b184c10985d5051a427431c50138cee1e321e9c3d308d9370e8098dc306de4052855c613056a151c0d1863d213a0a22849c4a70b7e149484950a9852a0a5c2cd85010c65429e2f385b0a14b07ec0dc50a381a2050a850c6130a8a0d4431b858708ad427e30c853106ae18cc2cc846aa13316f429482a50c4942463099090850f184c84c867d0ef60a1c36a86770f1a424631d863d0afe138c3124287850e160c848509d8f1a426e3bf86d4a133184c3698789050e162431d509784220a1284ac4870c55424e0ae84baa1230a242758624a11f187c846c2a70525422e19f84dea113184c38a87170cfa19dc3bd878d0c46138c31b508789ee1e34842c77f0e91420e2da85270c494206109828aa0ff086410f8180a0fb1e2c3c4507b8b8a18ca83cc67b0f2541de23585af053141d623583d387a20f4c01250738bca196226cc47908c9135e26b804909b1) (ReplayFast.packedGroup 6 0x1eec6d687db056a1fe20fec52302ca1eec7dd8611055e07f43b187fd108220c442185210346084c14281710bb2150c33c88368ec7059429187bb1f7607f415786111f3e14a43b18815110a24140cf909702e217642a1867911711d8e29181650f763eec0fe8f9f0a52083c2de82af0c2200a401684a7113a200c40c81a1050a176436986d70f161dcc3bd8763234522760b285230f763eec0fe8f9f02ba129c00680090a5216f401b8041046e05f41578611004e003c015802d0086067c8c190970da61e2c39386af0ef6463425d81bd0c52141c2a5846f06e601e41968395114a227445888aca30705740159183111143f60b884c09f772b1441882a50fb507f615787bb1f7614a40fe87fd108220b4418819f0b760b1c4278e958a8e18e6308863883fb14a415786111d2a214c43287ff0346425c0ae86d30f161abc0fe81b89d2b0abc3088e95102a221484b86d30f161dec84c4e958bc216f429482af0c22057474a88030422068414286d30f16170c8ce4e9582ba002401b82c500ea09dc006804102fe00ac7078e9505ce3d8c0e38f709f771f4c7cfc2af1b5b1eec2de86110f9e1f6c3f490970a4219f23ddc037008200348c8817d0056009c3dd918f233e3e7c7dd82a50ffa213c42182b702e23d7c0db8dac9f7700a401587cf0ff21f4c3f582b702e23d7c1168e7a9f3f00dc020800d02fa009c015802d2342466c2ea8f9f0ffa21044218547033e0adc25381711f763d7c6d684b3036613047d2d0fd03a13e7e01b8041001a05f401480270056469440a8905056e05c47af8faf1b5a39ec0d9822b1f3e0bc47d251a58a52057410785bd0baa00dc020800d02fa00ac8c991a5046208ec7b151a5894e1844014802d0d8a1b943c38769234718a42c8846f077e170c1fc519b805620a44278913124205748cd51a18f9e1fe43f582b702e20a9c7d7519f90ca20b43ff87d70a4205740cf82a5233e46840dc4e099ebe071c70451a18ffe00dc020800d02fa00ac8c981c51ec5467e30886b50dca1e1c84c519380563e3a3ddc037008200348c882bf23261eec3cb82a50f3d1eee15f87b70082003401b919102fa0afc3cb879f02ba1eea8cec4a70e4e1afc25c8231098a099c30347bb857e00ac3cd87bb233705c41538f5ca33316ec8cbc521232b18443125193857e1e8a8c8c5e1043205fc7d3518f8bba3d828c6c4a70e4e1abc25c81b9098a07ec2ba4eb79ee63adc11f8f5ca3171b0c8c4c75d0d653a56014802b1f163a5411590029efb05747be50978346425a8c3c1fb03a143a60ae8f8a88b30f0424784588c73189487486388e031d743805185891e18da33ec67d0da545de11185b09a93185c0d182b10509231e3ca91288a47231c48e84c5121e129c291854d0fea149410390bd1266174429f884d0b7e057425c87270e5a1e2c3ae86d30e661b0c260816f1a920bf417f81f1053a099c13b81a70462459c44a4d4985860af4438889503420a7c8784ca184621d86396875d0d85148e01b800d008220940bf9177109a231c48e8543098a00b448784a7005200ac2df8d4910e217640b8820f1942130439987350f161dfc39387610972164429183bf1156170c24283f89a93243c2df88c7098a129c13b918506020bfc3fa829d055e0b1c15d8525033e24cc44a84b90c2608446a48730a30b16fc25381fb0fea14940cf84b90e561dcc35881b9053a0a7c17d82bb1129460e0b88f62a3031cac3b986b0a2ef2134487815d0fe92dde2608b77050945ce35e86d89a6f1dcc1df8d36a16b42d42c8503382ba32a27d5c1d903be0a6a7d3c277057609727b0c54b0ca53d6e13b82c504b9381e13b82c505fd35ae3c586d3050922c60cf852502ba22c2463c5c3118d35560ae8f5c9a93455c1424d03805600b47ad8fab09663e9a4f1c49b2289231e0b288c7126617742a586070aea0bac32948c793c6231a66bc3c708f60fe24f1c9e318db1534103857493c7243c3fa891d008200dc006817f0086003c1968525104a067c00480790056205c43888b102ba2132458c5d10a8a184c15b81711c0e3d841d181d2902f09dc2f086068e6f1cdc3b986fe8fbf086412e4505a08240cc2598f8e82cb1414013802d02ca205c4f1861b0a1e22c42b783b5072a11bc47e87df18da1fe23efc5210c3a31b43ef90a10fc931b6013802b18d932f63ae872c98db33b465e81b3181d22c62828027005a143c1c8889f004e00b46b18d4906de303a445c53f097d169e39587730f01144606f804a8a0b059428885a70a0a15e44f1861d0c3616742ca915d217245cc30441db83b605fa422c70b0d171ddc34545a7805e00d44228603111622c42d34c318efe1d842c848b19ac635541ce8c308b4f169c01880350b3a10ac4588d6b08163552445c03118d9211601980310b521674130886318da211411f8d02908b00cc66b451182ca278c28847d585420a8c3ea480d91160a8442245118b3a16548bb86090ade42e46b58ced0b4e16742888505006200bc019803518da30c466b81f31aaa10ac0e3840b10191c3638686818ef21a028bfc471169945f615089f6a2f727a48bcc2a1140145de21d861d0c3645ba8bac093018145ce220916f893a35de6bb861b22de45c68b88b6d091a2e0a8b8c48f09222d5a8b7c61d0c3645b65ce8b5d09262dca8b5c0e101a545a615b8a4e93f3)) (q (ReplayFast.packedGroup 6 0xd3422b50ad831e05b284bc19709b5421e1a88456a0d30ab43164fc98a4218a2146c1a305193eae0c781689f4f065c26f46ff8dfe1c1420749e3833e1d32445cfc9097a414a3c5d0110bd641a23c4c30906551dfe2df919c8c4b2ddc31241d38a92074a3bcc221229d19e62a486788e93184c843470786961d2235bc4a90e0d139e0ff86b687a718741e944e589ce13923bbc5d7222d1dce01a90b08ee30acc856476b8c3a1e223b4c61b224d1d9e30f8faa8ecb185c84b475d8952222a3adc61b13c5076e01981da8ea708647d344598c2611623a7c53d21f11c5e30987168e830d041da42898c2e0a2225bc4a7096d12fe25484be8c77184c31d44c189521302394c77f0e511cce3c5874e8e4b1e2c39946718ea619c2375c7530dd51a863a986a08dcb1d4c3a046a98ed61aa2347c76b0d1d1a0e3b586828d9b1b9436646c58dca1b1235ac6e50d691c2639287088e9b1d743a647458eba1d6a395c7730ee11b063b986c08e431dcc39546e38dc61c82377c6e30ddd1d0e37187448e271b8c38946f78dc61bda391c7230e851aae39186aa8d471c8c351466f8ef219ba38fc7790e3d1ba63bc86e88cdb1ddc33646df8eee1b7a352c7770d4916463b485908ebf1d9c2c847518eca16423a7c75f0b2113de3a884f68e971d3c27b46758e9613da003c675000d19c633880068ce719cc003466f8cde001a89cc61322710a1630b8284851b185c146428b8c2e0a2a311c6110c4518a630886288c4f184431350838c22420a31fc6130c7d116e30a845a88bf185422f44578c2a115a22ec61508b912e625384b88977129c25d485f895e217a8a6c03122d5451630d918e9ec3186c7b041658c32059289bc61b226d44ee30c914ca257186c8a2511b8c36446a83dc61920f5444e30c913aa1c700d487151118a8a444285dc61d2225027e30e809ea13f186c85d417d806605f20bfc03302fd06060198180830b00cc0c24331806a0cc2196c03506590cae01a832a865f00d419746558c361952329c61b0ca5195e30d86568ca3186c32846598c361962839c61b20e5060e019818288d3187423444678c3a119a14dc61f053511b630e846c88cb1874232446b8c3a11aa26cc61d09b111f623e909e8c5f1864317415989620562188c4af062101e6017807881ab00c406a40d78062035a06dc03101b5036601880d880f700bc03d4075805e01d203bc02f00ed01b6013806c81a700c4069416d805605b20b4c02b02d105ae015816a864300b419042938c3e0a4a14ac61f05290a5e30f82968533187c14c50998c224262319c6190c6518c630c86308c5b1864316462b8c3218aa7c7c6111f1d2e8e3088ba2a0ef187483b472d80561cb2892c61d22a143f60199124a17b197c85e426f8da209ba860c1b5036236a2852c32520b519b63368006a11b018428a50819fe63fb42f58fd4a0ff14342858067222941e612e813b04c13eee010801906bd3e7e094812300ae01b2381d0790e053e662cb859f0c093e3e30a8617163d3d6e292815d03712e8e30a861317453cee01a84269d2b129c2548bc49ccf170c2228608971f17442e98b8e9ad72dac2498b8091d741b47cc84b32091231e2ef85c3116310ec30448899e8a12cc781460f878a0fda306c60d0b26183a43ac5f90bee03a242fc337067a0c423c4c5c3078e16c23a3ce691bce0e74733472d807600540b446d39e7638041ce8f3c8a4700c4019826483fb170c2218604806f059402080370a4607f474a8fbb0da51b7636e86e5118d19f6308867c8da70594020803703fa3a5485e85231f1e14a47ad86d3110a21044328905122606842de82b31f3d1b4e020803f18da010c8608037040e153474a84c5217a41fc0f8819d0a261cb43a386d3105a0acc45846d38b76129c294861102ba08446b584b9231a0acc395878b10ce1dcc369875f0ba21e0414585910c5203ac22683bf08de11ac42f47478b76129c294861110ea213c490820f0bb2057425c918d0e561e2c3b986d30ebe1e0484085910c5203ac22683bf08de11ac475472d8b76129c294854d0c2220c4444889910a605742e8853f041e12e48c6887b0e5a1e2c3ae87330e8e1e24361888b098213dc11883a1047618fa83fc5bb0a52153485e8611055e0b2483f87a69eb707f41038f5a916314a430885bb116241fe0d08d6b109e210c7cfc53f0c7135ae0d0815d042235ac8c648b1805622c44184f8f82ca010401b81fd040e3a5485e85230fa61fac3ed87f90b7a3d6c3eb82b32256465c3f44f5b84ee0b0c17f4e95840e15340d382bd03e241fc8464dad856a0ac443a4b778fae1f3c15887da8f7712a42a185d921f918963f587d70f9e1f6c25485430bb205c40d18b7683fb059429187bb1f7607f48c786250ffa2104418884f0a4216ec44ec1a30d651d8e2f08f5a8c4b05940fe918f0a461eec7dd85bd0ec614a43128815110a244c0cf86b3856a3a52312c52302ca1eec7dd81fd0ec6463c0ae86250d66200c41482b323251ace44e8dac8c4b059429187bb1f7607f43b1815d0d661ffc401827703421892359c15d0a4614a40b2918f1f76067c6d686b3056a21d413b8f8f094e16f435887730e5612e426285c3102d1ace0cf815d10a609dc312c5290b7a184431287830eba1acc7c7d0a505fd36b601588b182ba3e3a44ec2b1056e22623b1c7cf231e) (ReplayFast.packedGroup 6 0x8ac6545333998a08a461b5331810a0234601532f80aa01e2996d2bb0aad4c6e19b931a971b1d3436c828a97172e145c684cd17152116060884508652b462638ad0a65713245645329896248f2993d327174a13345d753278992132c5d35325a15e1afa375c4b319151a463758690a647167c2d584af065a10aa6b4cd791ad217ac68053218b3e16b4258818102fe0b7412f531f89624c760c98168a63712bc20b832aa6330dfc98bc33b06414c5611f8c52a60b00a498253138b3e16b4258825f04c20b6c0bf5311898e4c3e65c8c4d045633fa986c34107754c2e19d838107791b7615a86dd0ec94c2647988ef098e23da983c4d30ae53596249899a9a9f320c63e822b186531a66a78d65081631a2982c09b00ae4452981c047008a136a980c34325ff15bc1dd40fb81fe03ec01252fd8a72172488052fb891e2c5a97cc4f90a0207d297bc0e1083a035a97ac6eb0e214bce16482fea5e3062c0c051178b8a445a977c21f03520a4a953c5b7254d4b662ee92d8a5db0bec2b882f8a5d715a42b1851487a7041c3be810707a60a6a3bec5af0ef90f4e28981a903560f4a974c3c108bd4b9e1699072a5cb175488052e386ae1192970c19102d94b7e09a84a2a1f30fdc1c483f4a11343e42389088a5bb14a496dd1c30c6d15f6154913a8af715f427c857a8eef12a43bb50eb8c4643ac84352d985824b5e32f8652a5ab12fc2f6832308621092969c4950cb14b46392877aa59f1e0c3a285548efb11b41ae877ca30b174c8c252cd8bc2483a965c4cd0bd94b2611384b8a58f120c83d52c58552483237dc6fb0c45483e30f920e8f2b455c3ca9100a5874a942f652c18bda1db425f52bfa20213c414252bd8bde4aee3958758a5731d343a852b7832605b295ac20f0e654ace19f83208e030c9488884930f221c041d346b7864a1ada958c1a105094abe0fd8556a5434a843c852ad8e521d5a91bd2370f1d4aae26684b9254a17ba954c3c5088d4a9e26684b6a54b1ca43b752a3898e12da950c7450aad4a7e2de82a123294a7688386368e7b0f348e946cd8f7605c439e86cd048d4a6e06a82df01ad4a6606b9297814a028c2d85295812602ca1cbc4f90a0e0e421c7c39709fe0e3a949c21f03520a62948c0b3251f09ac946c6d10d0d4a2e18280b124ce0c520bac4bd02e94a2606f818b04a209f2943c68b017d4a163019283868a1372940c6f70d2949fe26f906b808a111a445c88b20d549f61c283bca4f702fc0008172a4f3170c2ee8606a4ef499c05852758b86181a939c3c708f649c607b8466a4df0ce4197519386ae464a936c5930b420fd2935c54f05c2195a934c4f90a0e0e4a933c6ef0d1149962638b8ca4c7154c838526180920eea885c51b2215098e1bd83870a29096e13185a304b5497e0cc83450c06138292ec0930816030a92dc14b0d561b44351817704da13240b1525987ae0f942d8497d889625f292bc7390ea1495605385b0a4a7024c058525184a6092c2d8524f812a02c2926c68d0d0202c2925c093016219fc3459174a4931a8c343521f8166487c060524780aa01da922c5ad0b3e0982921c5850b1a4906880923fa13a0a12885d10b0c4548f60c88168a477178412e511d805a447291cc05500d948de39585eea46b123c5c952338b120a12918c097017d48be040807f1e2948b604680831bf544a62e8912922321d72915c5a3245316bc214478986661e22913c72b0f1d057e0a5815ea44b31341168cb8a44712141fa50a78c3e086485352218166487e340868ca43b151c31f521b8552486610c82bb0529485e16082a7052a0a5c2d185090ca548562e4863aa427028406a52118a120a6a907c2190b61483610c82bb0525482e0ae85bf0971482615d8277054e0bea903c2a10ec948162a3863c8ed317942a78768a407172c6bd5201843605fa8ffc277118d47f60ae8230a3f7170c13b8608a3f30d442a483a8a3d716f429491eaa3ef149c5a351f58536045414951f38cbe47c62ee8654a3c7015401251d78a9e475a5e9c5d90b9e2f4a5efc5d50b9e2f7a8d1c21323c5422629391a28b0342242c051ef81ba034a8f6d1190f7547ae1528628a3d312a42ec8d7aa367010c8d949e38a92278a8f3c1ab052d4796399877aa3c7083c54a51e181c203628efc18b030547760b88fae88b743ac22d51db863a0fc28d5d1ab0cb1476617a81f0a3af0b2c32c51d58342084414551d386ae11fc23551d18a4216ec31151cf891218ca8e6c05f00e9472e15e91a889d3422422b84e909de188c35c8636a393131430251c7855a18c28e2c3c707e1470e35c9194a38305440b451bf82020a9c83a51bd8a6614528ddc3c507e13d1e7a78f47073a38128dcd11f08ad1db6392876ca367177c21f8049008e170c1e281fd21960cfc8d951b798621e323afc67b0ebd46d62e184430c1146ce1fb842b0132034a8d8c6770edd46be0cc84daa35b066426f51ab8a120a5a382c1f503ee06940c0440f881e1c1438c51a9834e0a4a8d3d1a308b5469602e80749ea33d647a885eb1e4d1e2e3c59070a34743ac31451a1855a444a8cfc05d00ed46762a7919b8bba19428cbc2050095464e23b9191878e11928c7c2cb231b153c32b51838a4e188a8b5c5e3213d4546293847121f243ac311514f842235ea893c417088d445e29884890c5543e61e084712163))) (q (q (ReplayFast.packedGroup 6 0x13b2a32c1470286518e02e8078a8c3151452b545f86a2278aa2ec9b7134e12444cd545b89222c421e7c429084e0f3c196513f8c36153c89f54598bca0b7c9d6545789361952a2ac0f5093d514e16f85e50ca516362c68c30a25f178c24d912ea8a30b7c83950a38936428aa27c13f0c960502a18c09328614ad62e792b485c3178c2a782e0a89b126c32c42e189360b82a25c5e3084951262a782e185c21962a23c2df01a2126c0a34d919b223cbc1b78f2aa88b17ac79b5443895215041a8874ca88348e408f52038952480a362c6c50f0d50fe28585b08b1b13d42c68284880f101c6bd543d8b3211aaa1dca25098e28a2a1cc34b0e9950de2a4874ca82714dca095435809205faa19c5370996172c2604377876202142ac84ef06ed50c691080bea5cf132c2e585eea4230864169921125cd50be29d8556a83b12a4a0e542d8952175c95c51778042008c8bb4375875a0dd270cc39f1c3150ae06380e8a85312a42a0874ca84f0f342d854258a82448aa11c21d00494aae29d94208b13147c0ae84cd255612e42c48ca0a8430eb42aa541fa54e4ab69568554a83b175c6bd532d8a32133499693d68ce71a8c33942dd8a9e0b748394b538a3a14645a9541b80420422a0cd2550211433e29790cea82f14ac3a6541586a2117a8a1c53b2285504e265855697b313345ec541186fa0e2c28a52ab8a324aaaa07c519099a4a9c9568556a81b13e4283838ca8170c4c1c654098a7a155a9dcc2cf2771501e0c5817ea80b131c5ee54038e4a1d52a00c0e101a94ffe2658bc6a7fb00c40178146a7f701dc0fc53f981ea0a5a9fbc0f5052946e60d382d505351b2e8c283c1091e46e43c646bd8346084c0b8824303a21af436553f5997a1d1425c81b10aad4fce06f80d4a7e3026406a53ef8a4216ec25c43d187a20d6c232445b869a11c422d91d0a7db14642668cbd0e8a4a9c1b68554a7c348dc97e4fa582e23e949f04b8d8c2e2e32950c5390a324bf426692a0a7d713243dd53d58ef613c49ea53d78b7e13349eb51a7869a11c48d353e98c6218bc27c85930ca54af695e8556a54b14942df84cd27ae4a949055227899a489a9a4c519098e4d249f05227856e4f5c91392fca7cf0a940cf81ff21323d6c9f2c6b50f0d470e8e19100a7c74a7c8aa9206a7c3131c3dd53df85920bf2958c211053e4ac29eec6710d2e03ba9ebc2690b9e17ba0e9c61303a54f1e0cb93c6a6ef12a49bb47798b5e1de29d7c51b27ad1c1e28e87068f2b17543ca52fb8b924eba93fd2fb16351c062a28700a4870d1493f46cd8bb21b32276c4ed2485139e29e84e6a7b3084c9ec52e58a724b92129c0df04a547ee2f091faa79703849e5538181ba4e029edc18d03014a9e28c92a68eef15043bb522f810648ba916c08f245947de28d91f68ebb17443ae475b8bc61d6a0edc18903b51d4e2f08752a58f14c4963416589fa0592871c33321c51e56159879521e14f660d082b305094f5e8e192e4a257177489553d5a15e0a129e9c2ad22754f4627184eb24814f3e07a9140a2c306548b053cd8642007403653cb883e035a9e4c335065d4f1e8ae84dea78b0cfc26e425384a609f42ef80d687bb0f741f785b0a33f04ac8cf53c3827201ea0b0c14b02c1423603c805f211942de099919e80cb065c85b406380ca018c28a52f5a5ea0c529e0c5e31ec144ae32e912aa77f153c1708652a77b03f407c911486eb0d2c1ba49ab8b32168430449a5895e16ac2cf8425133f0cd419641f7934a267c24689aa83df07dc28481eea77712a429b9122a77308648d452a38a324a8a9b1c42126c611aa9dbc3cd092a11929dac59b04bd4ece29781970ade44741c653b18a364a7a9d7c5b525b51dc60d18770a75b126432a524d812649329d5c42301a91c463308f60886b1c4421a53a9870201b292ac0a924a94e9e0a58172a74b004c00580e527470d0402553a1866e012a9cfc139248d4e762a883b8a73700849ccc41d06554e5e061925da5020ca2348c30524ba1a4418b52f5a5ea10ca379c3290de60c5a9cac33506554e4e19c832aa7230e041da538f8896269a9c6c47b27170f1c235524da49a4cf29c4c47b093d4e1e94b80d4a28b19748a25385866e0caa9c1c12b26d14e0604c813701a94dfe2f286548f9b0f1c23347cb8f9a1f2c025537da4a2035a9bdc15104454de6004801100954dc60979370a51b4a3405a430b86160c829bbcc310e6a130a9bac19909b94dce5a18b9308e22eaa02dc05900b614529b8c41b26d14dbe04680831bf90c9e18284bd064d4db609891a4a6d71714317536981c2484a9b3c3c5085d4d961a083bc8de71ba437941e18b6a46520ecc1d903c214529b1c12f24254d8620580c0a6bf038420d80d4a6bb1b44135535b8d5605da386c0b10e1a10ca210c421014a03529acc0a122994d5e1989355803a01e29a9c14b02c54d461e2843b0b860fda9a7c3bb076a14bc1ca405f80be076403c534d83ba05fc00d8078a697102c635534989721ca439a534780ba44529a2c031006649129a1c0310142445407980d2987730d46528cf1045a30ea614c07f18514d062a98c8ea67f08a4059533d812602fa99dcabf1586132c560415f845a057a99cc56d09ad4cde02a8074a66b12c47d55265811e02046144b91972249945c34ad195a22b2a61ad335187e089c61a53358452) (ReplayFast.packedGroup 6 0x3dc8e9522181264882a05c46f28155616292874ca16b184c10990b521e1560e26389c4aa33129c15195190f064662ac0c5390c7955fe2638776a1d71484875557d8baa53aaabdc5650a2950ce1668710a5a3146ca1992d10c4555e62a284910c6d48de2e492372025297629d853d14b92f3626584c7179955de2e18608aaeb0b2ca3444d988f61f3426c810d2ae713fc1fd557186260fc2ab7c66523410e8616383a0aadb10ec24f556b80c65062ab4c0a12acf017408455658cc2128aab1c39d1db555861c083f2aabf0b1c9bf555d8ba64522aadc0f720ed55661669144aaaf0b348f8555585be4dfa8a8c48d22a1554e13b85e10c1155462e48636aa9f0ab49634217879a125c10b554d8a5a4252aa5c52d0cce425293dc3df072d1aa61e2843b08511a3e34786a924f5552606c80d30bbe4a5aaa3c5c10c55551619e802d005e4582aa1c783230553968f582a502ba53943c054618cf65182aa0c3c1091a421a9f7d3ef0b4e4742a9fc313015a0fe2a9ec48d211154b6151952d232954ee1a6874ca9171494a4543d385b20f4a867c61d219d44de3309136aa07174ca8144c38ba2130a9fbc2bf27ed2d4e28d8b52a4171494905523d82a248f2650c5252416057465055398a5e15d2a9bc4c91795531e10994c71a9143d60d190f51a9154d606b801900f144de1668499226d54ce1588966a76714bc2b993b30af154c614f8a32aa5f198489b437781160dda560c4cb09922b02a96d1551a9154ae1588a3aaa53186c2f185b1085e436c070929701a5515e2f182cd28ad35261098d48a43f024c90f552783460a128a1c51d22850f3e2138335079d549626c84ff20f5027e240809e86130c2419055238a721552a8dc47b0f99541e9d88a208ce719cc9a944ed81d60492119c23309da0a84a8389e0aa1f03dc091531d829a4c72a1cc527287108ce119950f1441545e19083f8aa1f08cc15985cf16d61514880878d2136543aa83c2a309d908ce30b82130b9e08cc15992fd0f1e1e4465e85c5090e545ca838a18aa2f1caca8d5507856608cca4b8ab30b6e0acc97e878d21361e4429c851f2a2d08ce11991130cce0acc5d38a1d2a3a541aa90c5070729547e30b854703461d32a8ec5b7042609a40ae92b1053e539436b551b894e16dc69b951488ab162c22a95198c2e068428f874caa2f4fd49ec5515a54e4b2c189843107e14b2e2db92caaa2711e49b55511867a0fe2a87d2b1157554360758140aa1702e413e550986260fe2a83cab70e1b171489d45f188f6027a119c29d09da08cc156829d13ce0684a83879489df13bc22f44f5859207c2276c5cf0b6a53aa119c5b904650916265877684670a742e782b3042613b427a872b0d921b0413482330be2091404984030e19541e2a28aa2aa0b14b43338c6ca9ff0684a7f55038a8a124c31f55018592050aa75c21305664f448ca94eb29d953fe29c8794a9fb13fc2838574a4af12a492b87baa9f7099c18053df840e4f7aa7cc14102860b2499747718a8e1dc2a7bc0f300e60512a7ac0f1019e050aa79c06b01e60492a78c06b06b20e4a899c537226553be06e80d6a9db4f448e154eb8ef613c485790f089cf132c0b884e6a9d31a640a454e7850a4554314541f899a507a9d7c539275d4fd626693f4a9cb1b04118512f852e142489754e189f25382a71c51b0c455386934839529bf0cec1dd54dd82ba4d22a6dc2a512e151560809454a9b3065486b51cf8a62473aa6bc53929ab15145b354d3806200bc09f54d1805a009c1ca54cfa0fa44445ae53e98cb64fa2a4bd49725f953360ae8f74a9971204a6154c983421e52a63c1710dae1b2412154c58f1e18faa61c2ad0c6153061d68b10a97f124c58854bd854a470aa5dc343076952e60d19494a587133496192a6a7f30aac9fc54178696505aa5bc18d030552d60b8943287a712641e954b3899612faa58c5450c6d404e2e4914888b311648099184a95f14e48c254ad89ae35e2a55c51903fe482c8c0d1811eb552a60fd826705fd529e0ae920b0ec31d8411a5325842206840ae828b264a08d28a3c207228d490615a854703464902a52c1ff2541089625c82250bdd528e16286d4a943124459e549f8a3e1474501549d8c2612a429f92b88c6314b43338630a9370a2ca4cd0af0e4d4b4e9698507276d525e3c6909b256152562a4834b224550de1a89436874317941a9c49f0ca90d3e10381ee8507086415391ca842f11fc97142158a7e12a415a87390506085c10a874d06a60d3c1d0866f09861a9c0b954938a8a524629492faa91f4cbc0a2548d8cee4262a12c4a92849522e264920aa7ef0a9c9fb44c38a7e130a359c2a3034214a43595489891e2682a43d3b925de05faa42c10129070a9c90c5481899a2e92899c4cb25ce44cc2ab51e58422479494f547f8a321d32a3ec52927c551ee091812900ae04229a6c189269951e60c4820aa8ef17941638710a8eb2d2c5b583ad177151c6a388a9aa8e7179c1e680d1092e10a2a11c21b2845027e07b809ea8e32adc1d68aa0a8df178c2d8409f892e027aa36c4a90a821c72a35c465022a11b2a34c54f25a7178c96953f181ba4fc2a33c547238551863c2918289db184c27652bf855644c22c6c617213616326b2cd65134116462a3946089eb1b5c27a44ed89da16446bd915709eb1e3c95f44ed89ea)) (q (ReplayFast.packedGroup 6 0x11f630e943f08d9027e1e98b9908f60f4c5cc809f0a622ef204fc3d31732027c5a482ad08fa1b6e07b89b2813f0f4c5cc862f0cb6532c5df8bb71366027c5bf8b6906960eb43808bb08c5f18bc4d946758bb2531a317c3d3173203dc2278bbd08f614c63e68499042913ce95884bba13a540a227c48121da0ab427f943d0c5d0f4e2278bbd055a13cc5bf83c5089e2ef42e28531177e18641e98b270c2e4b1c89d8b49176e0d3429c851d090e0fec50f84fb03422ea4253879309ee19d43c886b50e421cbc57a85e70b622ae410d829f0b7e05740b58f85037a0dcc25d44f3943e113c5de84f32a962eda279c3d3164e06842988bbf0a7246143c785d30782113c5de83d3164e185c15686db09e60d345a491cf157216cc8a746db8a622efc29c91850f220f4c59386170f262ea2298cb69089e2ef436d853116920d345d484a707a62c9c50f81a10a5a2edc28b86170a7642143ab870716fe26cc1708a7103fe450a383c6db089e2ef45d484a70a622d241e98b270c2e287c0d0852d176e1234383832517611e4e253947e8db72da42278bbd0cb61b6c5bf945713651b6e2278bbd0db619ecaa0846f238d1d3e32d90688e6701ac1ca458f894e148438e9198889f113c1e98b27143e1ccc5db8529054606845d895a907a62c9c30b93bb0ef6189a227ca1f0e662edc29483d3164e06842c7844f17620f4c593861727761dec91f458f87a62c9c2c78af50426287c29482a303420a2c8ab8787247d163e50f852907a62c9c15181a1157208442de858f0cfb19f4145458f943e163c55c85bd07a62c9c10882150e662edc29481a10c2e113c22689b316d214ec3a7849b16fe50b45d8474f858e0f4c593861726fe1d3ca368bb08b1f0854163852907a62c9c15181a10db619ec2c780eb13662da4aa090a316fd163e36d867b07a62c9c3c9828b0b1e56aa399c21507a62c9ca3b8af504261ccc1e98b2703420a8c14291570f0e14a48804733842a51dc57a86610a9614a41e98b2705460abc32993c10b8e2ec45bf95a109520f043994793a2ae1e1c3134215842a14a450f421587a62c9cad18793176e2efc1e98b2727aa2ec488085d107a62c9c15a8a710a9a081c4d982b315ea0abc3c1877b0e7241f48578215033a07c40b78b69098655e4888832328bd08561e98b2705660852a39c783197a482a9eacbbf2b4a2efc1e98b2727aa18e291fc3d3164e440694f8ab88f272efc3c98a1e8c7318e48808583247d1e4e1e98b2728e60f4c59382a3034214e428d8793220344042bf86388f2756b41e98b270546146ca7687830ef642bc5d883d3164e068410acb6922a617441e98b2713662bd430b9579042a2e6414580eb0f2556b629c83d3164e0acc2ea910128e71e3433b9472a5cb0a8c9ec472f85664b9236dc6db177a1cbc5db878529db0f4c5939473a7622ae23c9c79316fe1dcea3990ef092e1dca3c9d11116d11b6e55c95b10e5e45cc5db8bbf0a7256b43c986db07a62c9c50f92b1053e4f64157828b15ea26cc07594ed0c6e122c0a180d116d244445bf55b187a62c9c9eac1a1143d45ce32d91a08e97146c8ca472fa7aa45cc3978a1f0e962d242978c6d098a2ea49058ab88e972da4ad883d3164e287c0d086170a560d2c3a584a9176156c62a08bb0a7ab1b6c1e98b2714e256c457a82b127a956c636d83d3164e51dc5df82b527ab4f5450f55ad87a62c9c1088ab8ab4b15145b45173a2e6287aa2fcb9921de2dfa8b9c667177a1e1484c8ab883a30ac46a4817122e607428eec51b27c53d7e2e2862c8e9f0f4c593865b27622ef21e9ca1f07a656941539141252648645388af50e9e2efc160913d177a2ae415291dc8e9f5694153874f0b36517c14a474fab4a0a9c90c8af51572083c8a08a71176205c42ea83d30e9e1b24121945f04ce2ae4ad282a7228229c490c8af5176205c4949818507a63ebc1138f5f1f560be23a7d5a5054e4504538921915ea2ec40b89293030a0f4c50f86bb0e9e517c5db8faf22760a945de421f843e06a414d545f857e26ca8eecbb1030a477287bc15d195513be83e87150782123c27791848efb150487b43d3957226ccad68bbd0b7a4fdc106821915ea1df45df83d32132287a47dc0f5242d0f4e47d88f907a62e6450f8bbd0a5218443c1878128be47a45d8477da7ee56b45b4821915ea17545de85bd143e0a9429488fb11f215143be854504322bd42ea8bbd0b7a287c15285291732124496d477d820e1df424592da89d3123c2e984e8a8bf0f045bf858b05c229c4a2f8b68ab5f063412d55ada27a2efcad68a71056e2bd48a589b2ab5b0abc0d393f9136556ae22e95a986a22da2ad3c0570049569607a89b2a84f1874a1354ed8ba22ec29ead2b115714f469e894ed27aa4652ad1c2a115711cce10986110e661dec8ca55a18b7a2ae2acfd1552a4d567625394b90eaa5082960c5cd064a150496054218a765082acdc29d27715636253958ca973185ca5c5599ab320e3296ac5cb25a9566608e8390ab2f0ed42b955958a260e32ac9c0f7094946c68d881e08ee70cdc3b9475d89921d72960c4c9258150862669420ab230ad4950535d837a021c0dc4693a6ba1a4aac7d3ed0d95563629289e294930bac2bd46b98a8a151c524463d8d7218f2ac5c113071953ae15194eaa46718f431d84f1246556261608710ab0f) (ReplayFast.packedGroup 6 0x32e48bc810b053245ec52e8ad8a2f745eca02c2a505462a628bccac7096e4ca465c8d210a1a302c0db8a3313d248348bc5225a652489456c53f597f6342c1b78d12a2ff45fc5e053bd905220ac9de53d5810a302a9d0c7fb0ff24ef28d8d1b10bdd4ace3c090989adb062487e4bbf977e33a225bcac7096e2af46b690990f0632f49058bac9adb2af40338d6d256647fc52e93999946022c63e52b38b3e16b4173825d09624e6225bc9e91ada0a9c51985bd1ada2b1c033859f0b5a12c495982af04ba12dc17f93998412081c0bf44b7944a1484514829d0b56165c334919914621e0c3c085cb197a1cac2f684b708624f529a2c11b07e131066558cf304563102959c06725660b0c10393119912022c66e4d6da3fe4d1456380670b3e16ac28685ad0b2e483498886eb0412081c87e825d055e35b45128a330ff227a44ec8a010a4230ec0d182a101ba14c4690915d08de44741a283f09adb16b42cf80672622081c10490fd04ba0bbc157850d241a47fc6b68ad915320a8c69253118a1a48348ff82f9055e0b0c16292b312ee35b69888b3b14ba35b2988d099054a1dec65490af02ba4ac459852b3944a28cc4f489d9140214849f14bbf99fe32e46908227036227a2563c0670b2e13145df8ac6a48b0e0419050cb895e4e625f1d0fd04b92b1e5d68ac7042a13245da4b71946213245144ad7a77a0a62563c0670b2e13145e88bdd09922efc5f146eb8b3e16b4258825f03b649120fbc6eb18f9019e2cb8bbb03ee019c26293ff102e199415dd40517a1019e56384b115ae019c67f82bb02d632e411382ad1a410aee563806715ae07dc2cf85ad057609740b38a5d19710aee0fb806705762cec5b882e91af12dc60fb806715ae54c4690406795ae2b1c0fb8bbb0b3e16b427d84d7263e019c12e875305862dc41fd90b3967629745198d6d853e32a25b8c29d055a28cc5e892f71509019e56394ab2606135c9a285ab0b2e4e840c685fd223a0fdc26b806721664fc256bcad7055a07dc56c4ad783ee2b6427d83fa958f07dc5dd84fb0b2e09dc99484d727fe32e45638ad913d22b5c690862d03620bdc6744ac7977609dc9ff84d7158e2b5e1798d78958f09dc26b8bbb27fe4ca465c81f70a1a13ec2cb920d1a42489452e862d0c660bb417b810f1a6633a463d81b10502280252ecbd102ba28ca0fbcbbb0a1a07dc13b84d727fe2974563920d1a420a841528a00958f07dc13b84d705e635b252ed3ff09ae099c28d8ac7159e2b5c2dd8537295a4b9c17987751a424fd44f441f7977608dc9a28a5d03ee432c5b88cff189a47fc98792910122025488a8c7b01e625da8ffc4b102d52dc65dd84b1171205ac5dd93ff0b2e07dc40b8a5d0b7a30ec14e82f50e96353ca1d87830e7247fc5b889c0a3ff05740458ca2a19700ac4278913262224820fbca5d219607da873c22b252107de2d6859f2742135c2cb8609068a1d8ca5585ab23fe4da487391d3094207da873c5ab095e165c19083f9094a11ec0fb50cb89ae29742d584af0b2e17f41fb9223256535b65dd8597102e51fa52ecbad268a2eec28d859f0b5a35b426284d72956439c2fe94d100ce4fc4859825d05862974262851b0aae023c2aa50b389ae00a405c85ab0b2e063426d90cb223a42cc1f8847b0945019e01480b7222a02e428585ab0a1a16b42cb876301e6063487e911d00e60fc408c8066a1cf52ac26b85ad274247fc3b193f09adb1884a5194ed00524d1405b91150b2e439c1f183e701f635b4399917fa2fe2e72399c50b09f61ccaa51cbbb098e2ed207dc4b1095e03ea5c4cac7098e2b3a5b8cbc70b5a528c3b18b8902de0ea45b854ab8b3e16b412f9245058652aaa76c66b29594f5618993d4a9a31d5c33b87590e4216ac2cb85bb23a212dc2379570a99732ec67581b3181935d665d8d010456313a0fbc1f71ae952ae0c690fca8ff4ffca5640fb81f64492a36c10d016e045c83f53ffa7fe13342638bdaa7ff4ffc5e7545f8aa633aaa1fc59f0b5a077c0ee825ca68332649a08c80a87b08442df81a102ba3d6c8c58230a85b16ac2cb9415867a0fd29eac3f102360fda9e7c609068a425a9ddc15d14594d1e0509346a743167c2cb84d7031a18249cdc34509b54df66168d33039e334a97bc19f29554b8e1a184dca47f2b5c56384c9159d130e214842b09160c8c8a99119098547be29481e0a39f3fac7cb81b31bb10b4607a82d1043203448dc800900f204fa82ac43b0c09135626984d50095391e82e8e47073a41528e3ce43074a41428afd06320b20e74725514f879a4b8a880c039007a44ac22390ed8bc60f145de50bb8cce18aa851c25b0445421e2a295509b8f131c5914dbf866e4e6c97b4daf9b5e371c6df824d031605f27c2c0b30002058a5dfc669102d2ef60188035085d230646188c100492ede07b90ba976317843b54ba981ca026420d83d907d24df25ccc09923dd2dfe01a93a096d30c44866838c9693144c28094d0964f0a9c2d7829495eb1e448c4852503420a7c0ae935c94e3121409441d18a8607422c2c5850e991c5615181a1056a18e62a386388b171c542c59086943f0a9c9e749b3832a082a397c52929791c1e238918289e31e34278863e8db70f04a0a45838596457a298c2110b7a539a1e9c58323290ea62eb877c80df01bc1d4409f87a62e6436d809f1365)))) (q (q (q (ReplayFast.packedGroup 6 0x2a0c5144b35929645e44e04a518576167c27d8597098a31b430393fe896f47fc25b89d914f2248c28184fb054e294451d8afd22f232ac262952b05d215d2584c23f18b12bf653c815d13b128c625893da94530aec2cf84fb0b2e181c6368b39179e28c49ff9178924712dc4918a291a0e2bf451d82c912ed2bf603384b115fa33140c281e9218a30840408cda95fb0aec6788067096208fc62f8b0915fa011406e816918692c2615d8cf1096212bc04c8c35263e05a46908049097a0cb46874afd81a604dc643807f184128a625b8a2915012a0e1348cfe950314342d68a7f23964ef414c4a7fa2f62ceca988ad894530aec27d84b10b2e18b4333816b0cca135c9ff8d3305de2efa512cc5718d612f463144f58a06143427a49e9a62a31fa491c92317ba12dc53f89e914522f1c258816b20662b3a4f4c5ad23962bf45914923896e29fc2d684fb0b2e18b48e586670cca2c8c9ff8a248bff057465244b78962019c0df81850bfe335425b8171054e248403381bf29462b5a25bc5ff096e12c403381bf030a214466a45ff896e12c403381bf030a17fc0b88cc705de0ba45958cc5197e14342d6829912462fcc0da93a09247331415d8cc10962248c0b589e90362327a491c10b266517fe25b892312422c8c2ff8bc709622b3c514816b21ed237e28685ad05de0bd414945ff85d22b5a25bc4b7144a17fc2588067037e06140b888de944b28945e345ff8bfe05c45e384b7144b28a48bc8ace8bff12c403381bf030a335225bc4b100ce06fc0c284b719aa167c2cb82bb098a12dc3038a25037e019c0b88bdb178e547491f44b7837e17fc332866917c22a040b884b7178d2a062588067030a237a2ffc4b100ce06fc0c293ff0cce17fc46fccc705de32fc0458c7e8bff05c45e38bdd096f14849f18ace8577019c97885ff05da2a0446f84b705620aec66344b7896e140c2ff82f70a1a019c97882ed03e254ac53f8a790cd2132454148df896e16b42ff82f30a1a0bb41498b31164613242638b390cd22cd215dca810b5a17fc179850d05da0a4c28182f700ce4bc40f888df145a341c46f8a8102e2140c2ff82f70a1a019c97882ed03e216b4179829310a212dc58493ff17ae199415d82a117112c262ff82ed0a060bdc286806725e207c42d682f30526237c540817110a2165c89d8bdd15fb0a8c5144a81896e17fc0338afd160613242638b090cd22c1a516c2b110a1237e25b85030bfe0bdc286806725e20bb40f8952b14fe29e433484c917b52146591817114a112de2d685ff05e6143417682930a060bdc03392f103e212dc6698d2119d234cc0e28a51148e20a4140824118f631ac06f93428bff12dc6bc806725e212dc28184fb1b8e237c2ff857517ae2c1c0b8932925c6327a2ffc8df1b8e33ac13380670a1a16b40fd82eb052617fc5eb8b07166a1af62ec854305621af22ffc1950bfe039c033827d0b5a33ac28682eb052607ec2cb84fb0c5a12dc13385030ae600dc1a0915d122a24d43fd940510a1237e6e38a810b5a33ac28682eb052606540fd859709f618b42ff80e704ce019c99a88df04fa50ec5e58b3515aa0a84a1e8a2ca877165c27d8ceb0c5a17fc25b85030ae631b401b8341105642e2540cdc70b2e13ec675862d00ce4bc425b8503096215d49ff8be1150209e4a85816915aa2cd415092e31951371e675806725e215446e3952b2a16165c27d862d2a6e0aea6e3cb890b2e13ec675862d057614342d6943b05d60a4caa882a11b8e2cc2aa8cceb1a4954de8bd8d24a87750ecaa882a519b533ae25b8d7900ce4bc4a9b82e505e212dca3f952b19aa33ac69a4be185762f82aa8c1ff287554ae53f8a81098e29e22ffc4b70b3e165c30285ff2a552f6e5ed8b0902e22a0aa9bc5030a1a0bc417281f0aa17140c28685ad23960af417881f08bff12dc27d85030aea08242cb859f0c0a019c2d585ff2a160fda2ffc4b709f6140c2b98575041231b403392f10b5612bc2cb833b26320fd486b832d0bfd54ae9ff8d78a9db53b46a554d1a9a232329ffd3ff013e54dc5eb5319895e4c62a76cd5d097a333aa68cc7f097a32626a9cd531af152ae656935319914bc625892f09aa7335425e8d52a3734eec8dc54a390ee248c0b8882aa93335e46a384b319754f4e0fb8c98a777040c0829114a5c72f2c9dd8ad495af14342d68ad6a16754ac54c48dfa1662b622ffc067006221dc491882b264605c446f8cd118ae102c66544b7a5c6140c9e9850d00ce12c40cc818103e22be45d684b70bfe131413385ad09f6165c1788abd0c5a0a4c511820f0b7e2f048bd8ca0a7a7019c258819903024c7c9e94ceb838a33aa9e9c067176a2eb453a8af9157a05c4a518c9ea5c712dc2ff84c504ce019c27d859705ca18b45d68af9157a2f04511820f0b7e0a9465044b780ce066426e804704f9019e03384b70b2e4f4a912c6b5037945e6905949925612146428943d11352b1e1a28ac696e306649714ac7832e1372512cb71144912de25b8ac70332019c286827725c64894906917922f64ca49128ca9175a2af4a51c15d1445489628184fb05e20bcc2bc5179896e2b64994850d241a42ca563c4b7158e019c8bc94a328fe489469054a3896e2b1c033850d28fe3484906917aa2f312dc033917928ff140c27d82f105e615d28bcc4b7158e14342d68d212652) (ReplayFast.packedGroup 6 0x12c42578597139231fc0448bef00aa009404c8c5305ee320c30586eb0bd608fc57f90e329a128c66478a3101122fba518c02f095e12c40168055004a02446198c8f193247fc63e85ab0b2e023c64089c918fe052c99781bf03be28c461a80b30cfe1a940ba8c8d0666432c87c9238986b0bdc6a74a31991231f44e48c7f012230cc2d585ad18a602ac1208111250e321c33f8a309847066486b4c2194a20cec97f8bff97de021c6404ad195a24cea5edc5731f3220046bc4bcf8a32507a5e3c2b300cd248e0788922971311940418c8f14a201f45f74b3984a24bc259ac4af067e2cc62428320951b0a8c31449dd951a2a8c15189dc95fb16ac2578597282a0c8252ecd7928be3582528c4af06764912508c2b500cd273663489cd080a102463149cd9a9a103463349cb806202844e649c18d1653a2232c46514211e662cf85ab006200d42154465938200cc664803b007a1e64232931b1a7223cc21d84bd09ba35124e0cc8b14a21e6452e89c1188600a405b91150e6610e402a8c2301060ed469d4801a64e027a3ccc9c11886200452e802915fa03ec892810d0216342c5ff89cb0f312bf62328801093d2b3e5ca8b4508e22eca508ca5d10a316ac2cb83f0900311944008139191601fc61148019382310c25884af18c2200463b8a11008e011407180e5065633d49898d3d1a7206042058cc9047e2b9a400c4651382310c014859f0b5a026c51d80f3026a44546118d290066148c6108cc910a209044004a1181d611944e08c430a1a16b46458a11022e342c14c8ace95ab00bc8f14acf9382310c014808d011601fc69d8cdf18464f24017813d1a720194694934d1a8a0a0466484bd16452aae2b883bc954b039454cc341088d2a0604c911494f315ac26b44658a1629746a08d3f14f231dc22585ab08ca12c40b58cad17262ab40ae8a1294f327046218a7902162ffa53cc9c1188628ec03e8c2294bb27046218119142129460428bfe947700bc5e34a0b895e4e524e5c1b7036a272a4e6c4b1095e009cad349c19382282a4e4c18903ba43f24e0cc8b1382022c66f49c1939a4cd44e48c77012a33d451d80b30d0e1b4434286a1252209c411b89c109ea351c6a294ab0ae213349954a3b939a33d4258822b02d632b24e4cc8b139a02b4045808500fe337c5ff8c23266a009c088802f216e4d1c61d8d4118c2272490f4a31845a02ca516c50b09f604741c692389417282c69d4a1197fe02146454a0b811a322a002c175097a001419449cd939a337c0458c8a939b0bdc6a349cb995a4cd466f49c987fa12bc204840d1a7a4e1469c49c18bd24ce46a3494b832e15b426d4173847e05ca491c0f32229214625881bf039e0614664477d99fe32e41138d208bff01fc0458c1a896f00a4a3642d58992027a15dcc59013230e2033c4b100ce252c0b588510efa0aec25b89c9030213d402082d515322cc4500815d273112de42881bf166a0a7454042bb8efa21444a58923096e0abc15d85030a1a16b40b78241047607e42ff8c5b02560a6a3bec851166a248c25b82af0576019c281850d04fe29fc3be816f047607c467882f5179e29445df477d966a09fc53f84b7055e2144610894b00ce140c28684b1095e27240c08a3109ea012402081f500e6009419689c1166a09fc53f8067139213d4258816b27322cd452e84b7055e214461084af0962019c13f8a7f13920604020894b0a06143427a81f500e6009449185ab0b5a03c44e580ab019e2ed42ec8bad233205743c18a0b14221ce43be49cb90a212dc1578c21095e12c403381810082252c281850d09ea07d403980b70049272642884b7055e0aec03385030a1a07c466282f5179e29446694851896205ac49184b700ce06144e48c9f10a209fc1588afd21652726258816b124612dc15d823b194a28ec03394a31296248c25b82af0a1a16b45168171053624849dd485190a212c4033818502d6248c25b8c9f054e42cc4e4815d140121462588067030a2cd449184b7055e14342d6829314fe214466249c996620ac453c49c19296248c25b82bb159e2a944e08cff1aa208f41928c6b019e2aaa4e0d23f171229443348ad4929712dc4918c3513820abc15d806712ee27244c9953317b6252c0ae8ca5167209a42638a51139a19a44e54c35896e0abc28685ad211d28ee57e8a3a979f140c2868a3123b22f3a610c5030a1a2f86017803303f12f6e281850d218e4cd40f84bd78aae44243a54b358b2e13ec59a9068979f140c2868a3103e2081c58484d69797090462d45ff94022cc415d84b102d617fc54c4bbf99fe08ec6694b39994a32e411d8a31193d2cd6258816b124612dc15d80670cce199426b93ff19fe08ec66984f5055a2efa491c06715f112de0338af9124612dc17382f51a692c262cf8597279e181a27ac4b10312060216ac4f500660b524f4c9e919050b56281850d05aa459427a4a29961232fa27ac5ad237112de25b84f505924c4227ac977096e13d449182bb00ce167c2588597054e2cc40b58a0102ba3294655826905d22cd41648b39145218245188c9f047e315407088c701b12f1e01484b1095e017404d8024966b0ba45284a838a3614845e544f5896e248c15d84b102d613d452882e919ba310408b808717f913d6491827f096e13d469982e9145113d625b8067146213d459a4a298576)) (q (ReplayFast.packedGroup 6 0x2ff40ef813727024f0c21293a3031e26e4076c4b317e103360038029134a02bc04282bb00fe2f9c4e48bf326624c04605866f180212f41c4933517e212cc173859f0a0614342d68bfd05362c8c4dc813900e619645088a76800f02140578bed057601fc5f389c917e64cc49808c0b0cde300425e802f0712167c281850d0b5a4cd45f884b3000e24142ff911517fa0a6c59189b90272033432c8bc715f5001e0578085057601fc5f389c917e62fc40a5838926624c0460584b317d202543378c01097a0c1402680070ce226e437b869702720c9c19480ef091a301a057c2bb011a0e2418984b1004e3eac0768ae9145a32cc02a8d130c5e31e423e89a5189208b4057462f87120c4c28584fb2b1601b223ec08d01da31944e0808d01da0aec574802f004e015488a80911392333c05f8241166103b625882bb1f5601fc1c4859f0b2e4c040768c2d182e12cc3378c2508fa30ac351803309ea076c11b86911672182c60e862f0bd62dbc4de832501a22e1a348cc2b184a0e242cf85ab182610ac20586911822268c982813e8d4701fc076847d0cde30941c482bb260230b42588fab182e12cc60c84bd0c5e0bdc617462f985630b42cf85970c1630742f58bc288fb01fc076866f184a0e2415d9301185a12c47d58c170966009c1a0847d182605d460c84bd120e45843758c1d047e2bea23ec341071201fc076866f184a0c1415d9301185a12c47d58c170966009c01880e122c2012c60e8189183212f423286ed062d11960a586ab0d461c8c0bb935304d213420bac03309ea458437540ed81da00bc0138055222a03c403b40ed805e009c02a91150576272498084b11f5616b42328079037e077c3b3862f0cde03b423e8c9f18e232bc65584bd164632ec14082f5195103b604883890a1616ac2d68c510156315462b8c63144a04640a5830502ea2c8c23580ed0d4d19be257899e88fb0e2431784b300aa01e415d8077005e009c88a89c90b3e16ac2d68597134a4e7c067847d2892282c033866f189630dc6228b59097a2e7a337c389096600bc0138055222a0244036836124ee0c641c4462f8576015403c81df037e11940178027222a02444e4930109623eac6358cd3197234cc4d28c4d1af218bc059867f0d4a4e9c17b8bbe8c5f31342588fab197208b498782f11a4117fe09b81df00e903b61c4814b096619bc0768b9e88cb015403c82bb00aa00bc01391150b5616b405d80ab03be270404882bb139200bc06080bf07fa282c2328241047e34ac6799361032a038c9d18d3088cb02446638ccb047a4d846608cd1032a4e9215dc08b0b5616b42ff8a29005e01540139115057602ec2328ce7022604640554465945217fc017846f004e015488a8389062616ac2cb80b707f10aee017802700aa445415d8c59139631cc86f924e8713252c1c484650c5e2944514462f8712252c046808b19c50e264a5862f08ca0e241f386e3010a2fa2371c46507120cf427d83df07ce2bf4285862f07264bfc4a5808500fe302c5f390e3139255146008bf3266a2fdc25e8bf104562ad2317c62f022212c47d5846514a20e241ef83e715fa0d8419e894b005a16ac2d6808d15d235646248cb318f200bc02a89c92a8a493c88a8ccf19f61a1c34480ab04561b8c07084730096112c0cb8d5b1aba106c09c925b046e0362317c46514a20e244a5862f2a8a2ba2598cd2f03be4cba317c465071218bc4a584b11f560f9c61d90df016918be232838907ce29444a5808d18910e263178465166a18bc1c4836108ca4c644a58ae924724cc21c4c4650c5e4c64598894b011a022c574933119c60e244e494ed16892cc6232862f095e0ccc5984ad183324472540c40b086526960188a80908b16fca53462f92961194317833f108a2944568802f15d1211631784af08ca0cfc190894b0a1613ec1c992ff145118be4a58465005a167c2d585ad0b2e18bc19d8a5107ea02e405b884500622e244d2808b010a012c5f38bf521c627240ca825d287e4e049e18424934b00c49a180d301ae41fc09c89a4908b21145c4c07f12952116317846514a20cec2d5859707ea4c8c3c48845010a252a422cbe7180a2fac6008a3b081621145f64a29811602145fa462f92962ba43178a29005e119401685ab0b2e0fd405b8a3b222a0bcc02a81249453140c27d8bda8c5f167c2cb860b171228a46b4862e971712c40b44b8992962ba60468c28945311940178ad1285a28ec232802f15a20124871802d1296167c2d684b1095e02dc0128b89145205fc0c081e904bd28a602a812518724f5428184fb0aee167c2d682610b5610ac2cb860b14522f2c5c88b8b09922ba25e5c59f0b2e182c5f1809e94530ba45e5808b145130e602a82f5024930866b3934b1aa12f2e6608bcb19e52f8e5f185eb19ee102c62d4be3811a355a5c4ca3b005e12bc2588465005a02dc0128055024a2b44024804721c62e2409c8b9905d2167c4a585ad04ba27240468c03010e338a5c4c59f0b5616b421293f101ae4e04a7b8be295a300b42d584fb095e165c19083f529e202dc88a4ac9830a066a16ad33b15a20b542668ac8946308f49264845812e21124a5cc9b1712119460a8a31067e252c6108c359902023c6474a31946230d42b894de986b29445ff4a31991e28c40478c80946328c41f38c91191e3264017802d0b3e) (ReplayFast.packedGroup 6 0x16f441e42db89060b6c8cc829d27722b143ed42db808200fc02182db11961dec83e91530fd5120e241802d00524d44020803f00860b6c46586cb22a6235c88888bc8d971e3433b9099108214a42dd91992b361a42331c66311d91a8e35188d48cc72164430802d090600a49a888cb11a2217423791d111fa198c46e889f11c20d34365853f11e12176016848300524d44508878d10b9284601680290906170c1fc83bf119617542538613142223f42dd8c31041e20f2508d09b223e00b401484830b860fe41e388e111964d4430783bf004e198c44f834d08be03ac093829d05561f9c9ec8880941755bc241485990b2120c016802926a21dec83e885d91961bdc46585d50c6e454c2a288bc90b3120c016802926a21dec83e88cb10ba444442c49e98a72146c96d49c98baa42d24d1c027005600b47bb8dbd03663f4a348d099232a0a8c4184673869a11c4365460f8c6a19cc34844838906183c44f46eb804e00b46f2904d06de4192307c60f11c223b404f88b511e2232c46e88fd0b9213244d190870dd617c43d949a38b6e00a4016878f0f1a1cac33b85ed23a210c423783f28c1f23b404f85b711961724224860f08621aac45a90870f1e1cac2f684c911e1183e46588b5005200b41f9846f069a151489086cb11fa23442e2860e8f571eac16888588d5f132c4824483919627242a6809f090623f435788b50fce151423b89a31692165c867883d0d560a9497d447788de11dc85088e09393010c013802d090a1b8a4cfc5b5045a08ac8d84483807e00a401680430b8a120c4cf49a3807e00a40168043133f0fcc95483f891bb0f1c014802d0b8a2372465c8cb1201198e013802d0086120c88b838f0cc60eea4a5c4a7218523e60da8f6c917300fc014802d0086164c45c48cba17a23e44d185a11196122ca2487b29197232c47e85b5005200b401f90bd0086268c1e2844707e611bc4a5899e9347268c85e803f005200b402183f7088e0b843d949a39296232c47e90bd007e00a401680430b2616cc3d982e12892111c24583f308de267e46888e1116a23b41e090ea929742f4014802d129611ec1f9494b807e010caba844691bb11e41fc48cf805200b466b46278a36189a465d0bd007e00a401680430b8a196c84f88b98b42178c22383f69167149c8d348af9dfa08b478e48898b5e0fe2428c5930b420fe23d8c5af07ed1ebe4448f528ecf06dc3e946e387760e3a357c5210a521fa2317c4a722461abc7ad42db85b6012c37186ab05b6012c007862f0ece0cb487747678dc60b6c02586f7916a1bae24988d08dc70b6c025848b05ba2402355c8e1092222d2351c915092622e234bd20b053e4602348c8cf092622ca339c691091e19ca348c8dd092222ba339c48d119518be16d87b300950b6e24582dd0c5e00bc01882db0f9519c6019802f0a26141c0fc462f805e00c4245862f0ce20b6e16d81468ce31ebc24987ac8c5f00d401980310916179c21785af079a099416d87ad09221ec22ffc18d0672136a184c333061113d603c801d003650d4196447d866a4d54196432780da048215dc3d907d216c20fbc22b1d25077e2ec925682eb133429c85210b9245243c892fb246e32f49644001800e000462940b3a4ca306c0418ce28003000400380b303be323c041817483bf001c00080b30962077c7d58c7d021631bc04b85ad0a1a045c14c8c8709f6165c08c863307120c4c98093d303ee3054029866f191a0c141938c9b057631fca68814b16460a843394327896226fc5e2813f03b6534215dc4f505ee1baa0fbc4b11f560e24189930127a616b4085850d022e0a6464384fb0b2e046431989c90cde53445918abf05422f120efc0010166001c640808102eb305405b80ae816700041c483130b56165c059811307f102ce0668001004e001c1c483130b5616b425880ab015e30cc60a8093010602046478c8106823eac980817518fa4f4c63f80ef023a321c11680b324924d4a077c389062616ac2cb83f8819b0e2418985ab0b2e0fda057c027096212bc56a4001800e02bc0438c8103be03bc0668a0b000e0e2418993010576000411b84f518a6324464c94d1191a102c5c2932903ed0006057807d000e00044e48c148003077c98080ef019a282c0038389064e324463f94d1191a0c142058329272e1bd4000935a864f001c62942bb83be4c0407780cd1416001c37584f50576167c2cb860b1906324464c94d10bd62bfa15dc6eb09ea27a2066c59f0b56033421540ef815e03bc140c341015e021c0038c81077615c464d41df815e03be0448007191d03b61c4831310a1033619a9322815f2fbc003c389010a01fc15d80af26622f9c98089c918162fcc3378c01060a12f40038beb01de2fb404b80cd01da0ca494080c081db19bc60083890626142c2058c0506820f8c9a740cd815e02140038beb266201fc5f382bb13922fcc9808c0b0cde300425e80cd07120c140178be901da102c602834122c24cd45fb86eb17e208ac11f8a8881df0e243378c01060a28ec85b8be9180e1034076d25d22e9001e04280af05764cc49808c0b00fe2f9c4e48bf30cde300425e80cd005e4d1c00340cd871200ac0768904800f02bc04282bb00fe2f9c4e48bf326624c04605866f180212f401783890b3e16ac28685ad17da001c01480dd019a2fec14c8b230502))) (q (q (ReplayFast.packedGroup 6 0x515c069404f842a00fc020804f109e1984a3b827d105a0da44268215109e1a8c562883108ee1e7a351c04105b600340be803f0016400c7dc823b047e406476982cd01a5013e015836905b600fc005800d008216e4183947702fa09f445c94332b12013c0698885112a1f6c42982a50d23057475b4307842a240203ac2692005013e16d800d0cc23d841579477007e002ca1980d3008205f41b4804f10e21ffca3e87d6809f002416d807504d2173c3cb82110c2e0abc0148027005600b414f92b11d6e36ec7fb8e8319de388476186d702b635ec0278093060e19b433f80b08ce7164c10a884f0ccb50cc3cf45ef8bca0b1c3294369a2e60da22abc5192b3907460d181d089df0b4435744598b7e47f21b4c21512264684332892f0cce24a426682db1052010402184e1109e0da43fc41f783ee40041168e8886d30b6c015804103fe05741058f6e85a313342648916842b085416883690fe619942ab911286d3183c1b484590bde085416884ef02ba027c33286908bdf211c0ff87d288b30da410a82d105b601041058027005617bc42587d30cca3dc46dc81b708b117be1b482db0082082c1688215005200ac2f787f30cca3dc4740822b045a3f547ee82e504ee0aa45bb8fde8bdf183c1b4821505a213bc16d8041041600ac0ae8f710cca155c7b3829f112211dc3e14557855a0852277c2db0082082c01589090fd2242c42081ff0cca3dc42ab8459855a3f72168c21506d2183c16d803f004e00ac02085e905a208dc13e820b0ce60aa422c89090fd221040ff82691fa23d940db8db088b30da430785b708b213bc0ff92270fa513be020803f0bd208dc13e80270056211c3f7815d04d23dcc0da8da088b30da416d80410416183c896878f0e5600fc2f4823704fa0adc2e492a1108e1fbc13485ee85a30b4410a86a3055201041b480430bd213842e4860f0a8e0b6c105845909de219495f87b68aaf00a401381b7045a3622277c027005616dc28c84cd1ede4af46db8fdb044e1d9a22cc36908b10b46351836905a2116643587bf257e0852168c2150d460da4307854703fe1fa43eb84a70a321334962921b033a03ac3cb82d1020e1f8c3f2845909de1d241a6846f0eaa155a351c04106d2010c2f484e10b92183c014802b0d661a8c0ff87e90fb61f4c2db84cd056a18bc9f082270d9708a473a46b38b920da4307888d108e18bc14f87ee8d470da430782db0082082c35187e92b221f6a351c04106d2010c2f484e10c1e1a8c4428841056a525a351c02b099a4a847b782b502ba20c2339c3690c1e0adc119888d0fb65294442436986d2085610a88fc8c7319a4874436986d218e401386670ce61a8c0d982ad1b891a8e31c83690cce1a46339802b055a3e2a339c027005643021b4c369053a1c3410a884d042a0da414e8639053e225423b87c686d30854aa58369121d18be108924086d30854aa5884d0c1e18e40cf85470c26009c015852502ba3d6c31786b10e42424c1b486731b5202147834673804e00ac17a8efb010a367a1b4c349004e00ac0168f8b1ece368c2b8856706d20e4445545ef8b6e00ac4d18f65096617ba31cc2152a961fd2307c2db102107de11381f689ef0a841b544778052009c07a811e86d70ad431c4215842a227c242836a842b11dc29c8635005200b427b82150b864d444688673119e238227bc2db10220dac23784770b6a538c3bd907d25fa44b415a88610f66452c440436b88ee15443108635007e010402184f706c20ef4307866b09c21bac1b5809e8c1f13dc014802d08ee170c9a883f9078e183c348955d11a11a4688288e089ef227c23b8551004e00b402186e286d713344434367854a149c253815d06d6424c1b391eb0f064624401874c86cf0d9c1b9922509ed0dae15285270e4e1cc439091230d6a1e040de836b23d511de365847705b61a4435186b3101e448440446b38052009c23d8101054e049a351c7e70d961a4423b8527005200b43598841054a42643bd907d0d4617242e9890b26a22352351d12d10ca151c31a803f0082010c96d87b705a21a8a359c19f0a8e11dc2938613094e1eac1528835210a1d343c68783225a1c1c3594835869620da3d5c19f0a8e11dc30991990b1e1e0c1a58cbd0f560da484988368f5746643bd907d225a1e0c8c48477033e151c309858f069a149c0de815d0d6720eca42882c8d2311dc29387ab0d661f6c34888848d672b1444e4691894e151c2938613033e1a443598783106232f48c4874d054a0574849880386d206f23d5c4770a4e0b6c3fe87cf102a200c3a9c2a5213205740d086f78f061aae8c4935c88ef11dc3f34639834618e223bc52905b611dc2ea86ab103a211c15b85470b7a52f2355c04105b6003411b817d0c42009c01586ab0cd200dc2978807106a228c452815d02e236740428ef88d570b6c43c809f107a42641078269054a1e043bd86c120fa08c4896815d102911de3a98879107a227c84c877b20fa14a404f86f72222421c468848b0d5611dc8a746f7854a14a416d88090a8e1acc97d887b0f561bda43cc5b50b7a212a3a9c6cb11ea188416d800d008219a401b852f10ae201c359887902fe1d4a42ec2a724192166107894a8fbb034412d46638baa53aa2abc027005a1f743f7838f0756548a241c5390aad0b6e3318a0b11fa0b6c24187e88d97) (ReplayFast.packedGroup 6 0xd9a2c7c6110b1d1e6e28c94208f2f16dc960477f8b7a53923b3c5251089070e1d681c28d2f068434b47498a522a3239bc5b525a119d615886748d5f0a7c357417b8a9e05ea386c1dd28f1183e1e2860e83a717440e947078a0e5382375c5d1293916262dc85888dc714dc7d246c58b7e3282359c5b725851abe2df93248a631854a1b44eb8b724ad21bac51d06e90b7e33b909b04224a7c275828482f7086c16f81a502f614c40fc46ab8b8218ca351c3c5087608ba339c4a523251996049928a8c730dbc7a2462590b61dc4405460f806a00c421d860b8bbe10aa2a4c947127e0c944a0425584aa16c2298c2dd0bca04e4132452b801242e2288cdc11bca17ac6ed426b845609aa277c305062d136e042808d1bb10da62f0860a860f179c212842b01a2128a16dc5cd0a760c9426582d1897e1cdc1d3424d84b6480412f422f8b860fd20e6c3411555070e1a5853b074d07062ef85c320a906ce14f80438342057429286f680834264362820f04d2116201bc009009645840cb8606805b002403291610c0d00ae7918dfd073a3c82014c00900621442013c23d2679003e0048f9e801b0e7482d400b83863932004c1b3107a0da416d8029005607040058037005a002441288071032146c00788210b963a844cf8f9c801300dc006804105b60704013817f0386002201bc0370082010c26d41c3a082073c7e7402d801606cc01b84ef005a003c48d84c71215003e0138307006e003a016c8a5098e228a004c02700120b6c03c8e35001a010416d817f001201e441e8029005638547068deb038a08b41158e1d1c5e0bc47124027860e0da416687c7060e0b0416687a70016146c016802708ba20f2016c307059a0b6c3cd4027860e0b1c16687a280170c1c01b8027058e002c4354027806e070c484830705a2027c0d988a7001f009c0168043042a0eec1cb400b85b600dc40e8307122e05c42ec8369124a24242908611001a0024005800f118220f415782c1111a068c33c9206838700dc4848043077607320e0c03700860eec0e081c3121207360168027036600dc453838f08de0da4492883d27de05743f741c3806e0c1c0e0865f013e0b4448441c1860e197c04f81c1006e13ba0e0c1b3113e20f42dc88b5008600dc1dd8369004e00b41c788fd08de14ec16d910b102207fc3f341b3916a183c0e08037049a00dc16d80410416010c1b083b7001201e441e8027045e07fc0e181b3039a360a117c52b033e00dc16d8041041615241a5804306c20edc41e8369005200ac6728e7f1ed63384117822d210a505c3ab87830ab2465449241c1806e0da43f781c10fe909361d688f4839b0b6c0148027001a00ac6c58da51b6608ac0e481c71b5d070e01b8369124a149c41e85bd0c2215240218361076e0c1c00482db00f2009c015802d19623e447058da506e61efc8c187830ef650e4a5c81cd111a0b647c641c1875a1474021803706c20edc41e8029005600b430885bd0382465431181c306e63e441168e98838700a4013802b1b1608b46d241c1875a14742a48043006e0d841db800905b601e441e800d00821e0c3bd87450ab2070c6139495038205fc70941c3875a147416d8029001a00ac02081c90386071ca4a8ccd1a5a311c658817d049a08ac67c44778b7a538a22ec2b127c508562ee92d681a70f0422e404f8bca0b4c3ef403fa5620574857877e806f0da410a803f0082010c06986250cd200dc297804f046e51dc31c89330ff224544568611033e0d9c2a18920809f1894069804f0b8619a41b48037053a0a9c46788fd05b614bc28b87e710220da47c7819f0a622194433847710ad14c644f819f06d23e3c33283670a862c8c29888e68ccb22144728531856211c42984625809e0a9c10a86250cca51dc48946658c4a034c027829d10ca242c16d82690b9e205444282b1298e2412312c625060e51dc3d188b9286518e610a82db105251dc3ff462581a616fc027829d05b6083c312882104d218e465087ce8c730b6c26488188c4b010401f823704fa034c027829d06d2189449588910a42068c6a487f30db205743554625846e0da410a8625126622642908dad27c518962e7826906d2189444a82b1298e2472312c66104d200ac7be852105b608dc5bb93e30fb5034e3e98041007e0854427947701a609f41b4884d10f2212c41682db001a05f433087fd009e0a740058529033e19cc312883105824f0442180d702e2210402080430992137475e8d03047a3efa312c5cf06d2213430882db0ffa00a40168d4904260ac436b94e7108211bc2538d3707f1034e10a8624809f085402780d30c4b213c2ee866481a70da4334803709f2085431280d30c7224cc3fa92d9053e225231cc215158a0a943ed92d90ff11896a3b830681a70da433480370a5e0b6c06988710ffe1f5c432885710ce18440cf84778a860d9a069c04105b600340be802b06d2034c41287f5121e24740b88d5481a7083c02082db001a05f41b48669006e13e4016802b042a184406987f90f9e1fac3f492d902e218947ae84b31f61034e02082db001a05f41b48669006e13e410a803f004e00ac02180d3122a241440a92d902e222146d58f5d03660742069c02b0c71013e0158369042a0b6c01f800b001a0104027892f10961fcc495866128ee0a940be827d10de242c0ae8eb701ae)) (q (ReplayFast.packedGroup 6 0x2e1e041808d1bcd2e1617c8a01059a4cda4c1c9830855017602e813102112dfe0468b591e312196432865896ef0d142fe84de96df02240468d9a96b32b1404f4b49a13e01ea56bc08d15ad05ce9bc806c8297052c0b94a4790de291a136c23f04d92ce61d883af16792cd65988085011a36ca598cd8f01123c5255fcabf1bf601f46c74aff95fe2cc404480831af92cc66ca807d1c052bfe042808d00fe360a57ec02f00952bee30d80d901aa29dc2f290e495d3475c9974ad780fe390a56ad22f245a386a562c4cb290128a619d8a28957f021403f8d7e8abb16eca9e455b868a111a271c55d09c6156a555c51b0b6a2f5a287c07f1e3513f6166849e872713f4287839284e34a3413848998aa222645294a8f8102380a546c5330ff12a2600c80d694ef186c94d8645252d294606f8a5094b3022c0478f4c94a3094406b4a3b8102021c6be40c38126030a195c78906560c3e18783f8945b3a844ef8ede94534de49d44a258142035a508c4850771282e93e930b06820fda500c2f906020b2c33549f1a51e02d24f5c89f1579277e22383fd2495276619b841d139f038422349a58112377a4d1c4fb0a160e424cfc229045a3dd24c1c12f0849259e11e8693004d24ce8f38024848709a40b88242925f13348bc492b84220a7c34b94a90d89095620a825492532d945888a570cea2b8a492d38b2ad9248e49189251bbe0db46e7492586de0dc48254923a08e37641b990609243457c1cf839b1c7924766c2839d1ba5246e24d9554906f068c41b4917863a009248ac0c901d11ade2a086b6922701fc715490f805e48e402a835506220092207c3c1081e55021e9c2a3034214a41e98284921714dc484c4cb25a9241629b84cb080123f63bd90af11fa2eb4972823317562406ab7809e91fb23f41519173175523f63bd90af0f02185c6a489ad14d60b8485e8b79013e0f048b98bab0b6a50745d248f9836642623cac5390f291c5629487148f2b0684151879491eb47b489648f1805e1e7a0a7c14f02d11bc61158f84800b1a94378800491db0cec9c848e781424fca472c61123c922e6022820a909f006c45c484d909a213a470c155030123764b88989128a45e44d648d79dba08f480848d191a227da451c8a3142523564d583f6916b084445a484f909e2802468c9ef0562275244ec89d136d233e4678d8b011a361a467c089010a39a2465c0310066096a45ec157035a22e600c8222916b083c56d48ad8066063402541df841e077a455c7912b01229e0a8816a807f084414f803e914b14f429d853714b1228e2478a0c913f2ab42478aa6913b52244d341b7913a06c40db8db4913b23e46d3489994de0eb452b4895875a281a448c1b709662862446c04904151aa62ef86a8910f2c94442d4c1161922067758ef50aa63bda43dcaf105662ed243cc50109f22f82427c9d1056e27aa426c84d109d21c64388b2b15f20ac453a487190e2292c15b8ada90e30ad41598a4090df0acc4b3486b856a0ac44c1486782ce05b410281f08487175412148658a0654a2430cd65136d215e8b8916c90a70504a808078909f27c415889d8909b0ad415989ce89db01a4276457d8b8a15f2425c5bd054255f21aecf7f1fea08ac745435b86b60d74012428983460ad41444847869a117a422c49924e5210e2d883f106260e2225fc4c7241510062e690fb0e56480c25f84010bd920b6416913d1579040e110810305292106748822b1f0d20f67fd901504763ed2416d56f105920ee2808830906f14f48914831857e4fe2416c487227a288c416913d175920b604f882d055218c489e8bba905b0aa441692c50a0241ea416c4cd241632f43ba913d27ae2be2274c837106220b427483c5090a11ec5a68b9d16562af42de82a122e2422241bc48709d22f02418c4e90b5e4fdc4db482d89d20f145c1482593be0a8c54744e9904a11ec1e283bf090a11bc4168831155a13a441ac5bb156520c62de84e91682460ca67877a905b2cfc5b9912116ad209623d8487104920a6108894a904b12141df83c5170220b423788250f1a447c414482d891e2e6a414cb9b21622d2a412d11116d52086a8883f4903b10ec04f4095812a439a16fc2a105bd20661a68539230a563c3c84815847a0312408c09708120302407c2b52439202619a83b4900f105c24e406f864601ba401c277058a0bea3ffc7ff09222ed23ffc7ff1766196c2459555135d1ffe4d7848b16ca0d44a28853505ba29b48a58b23156a068c150858f17491ff632f809e8ff3016c03647f583fe50223f9c6152a751fbe16091448fd73e747c984bd1ec51d8619d83b68c53443c31443a9856e0ea237fc60306011a863b090928d0b08d48c581bc82bf057c11686a10d0a4a521d3c5d7064a1504246835107821bfc1d340098012248a3f4c00913491f9e0048ad681f7002407d44d5801213523f2c00916fd1f8e00494228fbf00248b047db80124f1a3ebc009237d019600480648fa700248cb47cf801245723bcc0090ef11f1e004907486ab00241aa43c980120f223e1c00922291efe00490d0804b0024012404b8012012a1d4c17107511ede2d5950907111ece2dd8fc88f57186ca3742d981ea0b6489743a987524464a8141838306477c0c6860c8c7b18f43a547a78a9e05fa3d1c76902fd1e7e00493a286ef14741bb43678c22) (q (ReplayFast.packedGroup 6 0x53c32583cb05f2154430d865f000a191c08b811d089648e4444930d12de07c43db8599015605e45bb8a0a82f301240bc8447082e243a3dbc3cb029e192c00282f9023a154430d865f022e4c3444487b721b2156c505cb5912f63fa40458f4c91fb2acc45a88fc889722240f792f903ea00cc286851300b206941e480ab004a2da43fc43cb8aa24c340a791730cbe112c1f483d9016e0f2c997861b0c8602bc2d8820d05ea07ec32584312282077491c825b20ee23f428c8a0a937f26fc8028ed5047e3ef2505c09f16b223f450585cb28264aec9654a0b94362ad434b8b2291fb28645d58ab317262bbc59088fd213126fe4df8ec504763aea4dfc23d04823ea24c0c23d04823c221e5c44b01ca04640fd814f0c8e192c002865f0aa2513c1e5907712de282c4468b9104b625ce4528b7e92bb28644df897312ba26044c5851f08b92dfe04f897112fe4cb44d64a0b83f22e4421c849e8797053c325944f0c8e45cc32f855114160f2a0ebc99503ae269a225c2f50246121491c85510cbe45cc0a7864b0c8e0bd409184851416513c2254a0b8c36237c546444b824612148b9855107970f2c225497d899a560a1e5c61b040a01b402c81f926422a320a7c005029e042c0898851022215441e5865909f2141c986838d001d22262cd88888aaf007c08443cb85820b3432f82c7055e155a0ebc4711369057e1e583c728f5053e002865f0aa2053c17b82f305da050c9869247141612140af829700b201b20afc3d507c20f8c0eb861b12fa179483985030b62092491e8b7f15aa057a5ebce59249a3a925cfce97249a3b520afc15f1e2a3c040d88f2e96ff050c5eb497d87aa0f844be4a0b8246282c4b78297140250348394a0b8c36282c14b85010a1214343fc4a0b83ae050c2254a0187b20fa44bec0e70c3609f402484470bc62e7a0ebc1ef03162dfa0a7d1730cbe15440eb814f05f2280415782c1059a25c44c4895b23ba26d22abc09f12e226244bf89452a3a26b2225c09f132a26244ad899b0aae26b2148c99512e226244ad89b50a3a4f8a0a7ca0b01ca0f641f4811903ae45cc002865f0aa20bbc0a1829100d64c3492381430f9a15440a7844b12de0a5c0468bf312fa22325f9c61b17e525f616e807f1c4638cc6fa8e3f1be2390411e897c97e7111c5c885e304b62e7e9b384af065925be28095948897050c3e68b9f1e923c8c7a58ee11e023cbc225822712dd2e7e0a18b9e829f063c0b3814f0416153c9fd4b9f81064dbc5cf8970852315441484beb8bca09325ebc885113226b404f89950aae266a5e5c0ab0f852a3e046807f1226388c7198e0b1be237a411689669417075c09183e107aa154432f9173090a282c148923915aa2a3a257c4af22ed2a3e0eb8123090a45cc32f8551151e0a46036801d052210e42f18b89865a4d9a148c533052222f644688b9088d0a4630d854f23ae167c3fc41d78aa24c341748143248e0bd40eacad5151d055e5ac8bc28297179457440b18222042c5c440058c360c4c1f383df07ae0cf41f28389179601ac45e864b0c86191c2d8941102ae0a440d6800501ce1efc17b82f303de42dc0914005979601ac18983890c3622f4323941107ca0f5c32185b102ae0f9c1ef8291035a06fc4538005063a0e2c1be838103aa2b5401781e5004a02440a486990d361a9434080b1011639dc73e8e6f0296394a0eac61b0b620bd40ea81d7014e048a5e1c08b011a3fa256ac08b15a922f619e83d70cbe22f40738beb088d244e0468912917b2f2c1c5837d06260e241f2833d07ae197c30d84310aa22fac2238045117a2f0c923814302220be40ec820a97870c4c0a386b296ff153c16e8704917b0c4c1c4861b0c92191416382c10596504445e85b083c722f4a084005979601ac189838907ca0cf41eb83df07ce197c30d81e30c96190c32385b128220a4400280e705e6111c09192d309365062002cbcb00d6186c189838907ca0f5c0f186430b62191ca08815707ce0f7c14881ad114e192c18e838b06fa0e0419e865f000a055c19e83df07ce1544022803909c20094053812305ea2a3c0f2897b17850a461538291024525ee0478b7e8cff2f5c73440058aa2111c24d8417248e135c54781bf1722075c12d8091000a25ec7274005888e0ff44ef80b11d663abc75380050cfd2fb679780831bfd078e1eb8beb17960f9419e83d707ce197c2188551088e011407384e103c522be11d8ea68da722bc4f889dd047a1b4a0f1c04502da0e2c1be806b07020c4c0f18bed05f204440a19247151f2a3c56a46b3813e26842e686b297db0e2430d85510416475c0ec85c7028e1aca5c4c8af17111ace04f86b31359078e17782c106260e2430d85510c921914a0885b102ae06b40f181e7245a2f0a5f5c5e321c610ba5f4c22b13e125ee73287471cc208f44bd4bcb867a4f3204acbd717963acc7828ee31e8208f404a4a8f811e2a3a0afceb11cd23cbc780815f1e192f9e73483e31e912f8e031802497c3229c0b584b10b612f6e3e185b097af397c2a98e6a97973c442a98f24978f213c08441d78c3616c489f851503ae055c8514bc3a6163ac47348f231e9a3c047869253045608fc92d8686977f0ec40448d8c876302241d88d991b2612cc5a14b9f9bf2089c6ff4b918066062402548af915e08a41158efe9713398c73082271cb9) (ReplayFast.packedGroup 6 0x53c6ae4185858e0ba416693590245055632f855109ae066c32f80050c3615440fa83e907b20f8c0fb8439083e4b4c32c84f90a0e14d4281854f065a16c41dc815522e62d4c59c8b59201640dc82f8fc50aaa08ec3ac809f03ae4dcc87d872b0b6e242c0688af082ab095c0aa818483ef001432f89d903ea02dc1f183d907d2066c07080310c36035406b8aa50bca41cc2838503062216c43f180f3028a052c12a812483eb15440fa8485077207d42a88487000a0f84242847b01c2186c0fb859f0c82178c2f293cb15f6289400c8fbb028a01e429987f903b2021a0fbc1f5090e12145a9865f08de19648eb853503ee053c16b82f903f615643ab87550cee191474a849513ce2a8c51c8a9f204a3e546af81af29291916a7191d10b6a2b0a0fbc1f50cbe0b5c0fb867e85af047412ac2f5010d08a686e924e805708a40158e8d04563e020fac19b0aa2214432c84f90a0e07d41a0832d077107d68b9819b10a2196428384f9071a003c17a82a7010e0444574814503e9066e8b985510cbe135c322800504aa0cf41ef83e701c2066c07a8123028a484410f82d705ea2b2457e419b8c8a1544002865f04aa0c4c1c483e5067a0f5c1f380e100621b4c06887ab019e0b8411188a502aa066c17c81fb07761d1c3478229013e2f3c5594229805608a41138e728d1f20f434747478e8e07dc04f940f156507de5ac81f68e8f2d640468f368cff2d6433f419b85ea066c02546d3800a1b2e32f833d139d1a3e7fd8e8d17d23e020fbc1f70d963dea33fc1f71f111916002831307120f941eb80e115f61074a9490a703e912565e68bd917890956189838907ca038430d864514ee4a5c12a82cd22990cb624283bb071909265518acd15620e9c554402b9ef23a1c1168ffa800b00ac30d832d0c8600141f483d917c10016196800507aa0f8430d802b0c862f82002c65f000a00ac196812902420a9c124816b093612542abc01b0aad17ce22589bf1e7a3ac478682b90d1e1b82225c09f0896132c5b283ad16890cb6015865f049210e42f19367065a008c0b54249849201240b644178c362f82124c447008a05b2055c18b04922382015c551261a02ac01580050be60f8c20b81248be702ac0158005023e105e85b8afe81571544986865f0aa2135c055414f8aa251c2055c2f5000a053c055402b800a197c01586d30e8e0bcc8b982f7082e12142a883b9010f053c0434417825204942f980f5082d17ce2a8925f04ce10c450082dd20e613e4283839507721edc2f98b590cfd17ce5a9855116b2221444c809f28e216e42f987750ede1d1433b87f52a0d1ede2a883b9010d1d1e176802a8da70f9c1ef82f302510ec61898389061646f20abc55109ae4d020a7c08b1669021e59a808f010d00ae002865f0aa200ac26b814f02ae11bc24283df022a0be40e683b116b2023433fc0851bad0ec65df8f3d1e463ac45188be682af1544986917302ad02ae0558b350aa6021e0438d9482af197c00283b10aa2135c0ab855109ae2cc4043897b1b29138600e941a8763154432f802b029e135c002843103f60bd409483e7071e2d4c20b814701ea1c34a3281bf23ae171c1d88b59013e052434c86a5089626fc7ca93a71f89112e2a8888528e216e42f687750ede1d1433b941327622eca1d8c55109ae2d641d844178aa2135c04a89b5128a25c44d6815d054a3e221d8cf4d07623c120a7c0050cbe154420b848507c6047c17a83b90286154426b814f0aa2135c04a8bc2882f050c8b98005024a0a9c0fac9ad02f326d44c4894511f225c2015d1730055053e04a80ab94b23c62015c6450c92001432f861b0aa20ba416082cd00560f8c092861b058e0b0432283d907d212bc055834117122a92058c38917ea336c6748891194502ae165936d15fd00ae094811f08f612141f085332ad630ec26b82d51816021464c40058cbe053c01580e70aa24c3417982f70c86186c058848500d6497c0028033031609f412480ab07d20f6405b8bda815708dc0918b5902f22b540fa409592fa26f426589b8800b154401580b10cbe053c00284850c964c344b782f70c8e190c8b981f1265e025408580aa87970cdc893409583e2039c444826504fa0124223849b012907d633f924d1d6502c62a8814f0c9600ac17b864722e6186c058818b0a6648e403687f900b207d487e40b1a47200ac17982f7029e192c8b981ef0162042c089800e816348e4055d44f012b02ac4d6402b829e02540bc802b008a011c0a7864b000a025432385510776044408581130aa20be4105800f12de07e40588167151d02c60b3810b01620f2c7348f3d1d62259c79143cb970e4dbc04189f11c0208f46f7402b829e025401581798266491a015c65f029e192c04a811105f2190c002810b0226222412f802b0aa207ec45e849b12e500ae2a8814f0c964c3404a811105f2001408581131112191c8b991a9040a003c3f2896f10ce2a3c088810b01622fb44ee874700561b4c1d78eb0812b02549978005029e192c1e582f9022e047404a86431112097c8b982f9289e0a9c4ae80ab92b625c44da93e7128902560a7864b07960be408e81170c8e001432f861b0aa2112c0558047008a0eec32582f92472190c08b811d1112097c323896f03e2154417c923902ce138483b82a7022e45cc04f88fd099a2f0c04a8f4c8157)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12149df861b0ca613e428392692b3253c49979259063a534c3a3813e8f4f13e4a9047978456259a2a4c241047e401a225ced71d7e08ec763418184ee0b1c315409d8302001404e83e307c20f5423d844b0842127c30d82cd023e0bec073827d0ed2514c997850324a204fa225c09d08f606040028443093e0c3616694d305fa1f7c17d409d8302048c0728551013a4d94002855b061a138c225444f83ae1d5a186c09d0842060409180e5024a001430d82cd05f609f43b49453265e140c22742498492027a04ec09d0b861e5c89285dd0ed6110c9c5830d000a1e9c2228181024602dc90b82c704464dec00a80370aa20ee427190271fd641447cb81b10a911e5e04e849e8efb38fc0408fe48dc3228447f847111c5027616685dd000a194c2818181277e11142e1861b024a048c997809d027e200c06b42798596082a0c0c18104f21b82341c1d70be72694830444b812a419213cc1810d0607ec2a8827926ca001431a843108420b341788117055a02dc90b820b16a606fc9df87690b8e4f2c09f934d0be6112c0428dd88edf2d4c49187968aa736e46f285531bb11b86002855126ca0f8c1f3811712462652341c55126ca1dbc0c0462b8ed22faa227cba9027d06060c08487089e4e240c044fd807a00e4223444f889e07ec0c082790aa24d9400286350862047457f813d02724d341789217117a2d4c0df93bf0b8e112c4df8b9f17ae0ae43708683249e233a227c1810aa24d94148c11d010d07e63be8e8083031544002827905221084090806d247222f400d805905ce1da42a7818103f10a4614885c5089e16844288821279a0482227c2910b8a001431584f90ca6113c27e47b7813e26b44a28971125e2622148c2790522164c2d088210c9a001422380e705fd1df675085531d390a463be80050f4e427c90b82908f4f194c1a9850727151df613c80050aa24efc1dc8121265e490c56a83de84f309e4002877d0bba046c3d3938b0a0e0b9c32947a78bba1e9c17383528f4f177416684430b860394a6980368efb15441dc877c8f2f26644b5898527c6254a3bec2790edf045c0434757a0c23fbc2a9906e87630b3417f4291855e0a4213cc00504f2127c22783c70aa2110c2e1861b08f624941fc85130a0e0ec213cc2cd000a177422284430ede00bc02582790ead1dbe00285dd0ca6140c22284430b86186ca69813f006e381c94c4757888a110c2e194d3006e0bfa3a3d2970fc6035a1efd0c91e3507d60fa83e107aa0f7c4d185b083eb03bc0fa412d825a4da2369c05700d91b2e322811913451a3e94b920f01ad19fe0a2814300f20384544464589f6142c1c6439589f6142c1ca435586aa245c0a84643a5de040c49946418b5a16ac5e54099813253ba271c995075a266a257c0e1144905360a687a6892b039c13e424f81c2093a210c04920d5105e0cb8afc866f0f1c1e891932a2d0c9e5b183ad16850b5e166814284ab26bc4d689a113361e5c04f424f8c3603548f085e5252d092626684cb169d07de19b832e83eb49641c7418583422e320accec31fea09047d1415787ae12bc190415592760a844a440b3945e0a844fe402b9c3601f46d940058aa20014015860105ee055432593710c86106c92f82f3030a038420d8447009209f4125833d06824dc4944861b027207bc05983e3175213ec2858157071a30a45ac937d113102ce09183e107aa02cc2d84155805600142a8815924be05520acc60113b203840ac82f3173203649ac82ed02460f1420f83e110c9056630d824b0bca093c83985090a0e140c15d815905e6048c1f083d524a1056612580a111ce0f143d583e1276e0bcc42e947a82ab00ac300800501c20bdc30d815505e60564176814503ea09f40248447083e0b8416c865915d201e4281811f109e0aea0fac61b04961794839814b0a060aec08f4159825a03cc97080e101424a244ec855102b209f49e5804924c2196427c8507065a01b404341598062092c83985090a0e05640a841558056001430080e105ee186c2a8831307ae0f941c4925104fa49845054151804a0f24188402b800a055420d802b0cbe0542015c00501c2055420d937100564fc49af8421093e006423d91d3064d00ae0aa80050272038420d802b0cbe111c1a081d4805700140aa841b05ea4dc40158185a7e2127c23d81228057001407081550836061417a865f088e0d048b993710c86191c365864b0c36154409c802b07c602dc09294ef03ea25bca79888d0fd207e412b82ba83eb106c0708447068215440fa8257057607dc6ae8cfb1966344c11382d483ef2d643be814e83eb154483c85ad151900ae0aa8499000a038420d82f503f6197c223834122e64dc4218812308de121459c802b049219143c1874516b2138a0c2c5fd0ab5055600281550cbe05441e2841f030a0fa420b4185800a055432f8151083e10e48b9861b0aa207d416382ef05d20b340c29359023e45341f0927d170a02cc94b41f583ea00140aa865f02a2107c8eb84390aa2196427c8507065a05ac1dc801b00da01e457f41f5800a055432f8151083e0f1430d83e517c1054607084470092059c0b4801f2536007c0a880d70bca09720aac1550cbe066e2a884d682ab0554002819b058e0b345cc419b800a197c4ec81550aa2061424283e107aa0b1c17482cd23c254a461d83b905aa) (ReplayFast.packedGroup 6 0x3272148ce6d1e4e3ad47838803045650c2043c08705220d042a883b907060de41bf832c85230a4404341e38ab23792060c097018102565e08b2915761b745d940878876066c3db83c50872170404380950836044423381e30eae195c25c40958f6e10f421c843b0b82021c08b80948caf4e3c4404095812a28b231ec5390c79192630a944287bf0ac443743ad8a3e1fd20c3c12b2ad105360c3814c805b0d0401642d18a820b420bac5b902e90bce5b683ad169907e69669548810f021c08b87b6810f19242a88439087646b432482f308c60f7c0438111029243740fc46498c921edc32b846303a904de09b82fe8caf4bcc99746498f6e195c2a882ad08761e9c33586490a9e214699786828f6f118c04347a78cd6178c24d82e90cb11e5e78d876f810a36e2383c5e328991a0e09f841b0289195e32b85c102620bfa32bc11106f9194674e8f97201a40e43cb8eda8aa73a7c2a990108c7316d43a545c18876154400282ad0cd5156603e8e4c83f3220492781f88aa708ac7cd44b9a0c6498c7f8446da55a12e2234c8a314450dbe1b8905d1bba0dbc824444f96f248d45d643f9a206441c241437186e237341b68dd486e30dc41b990448743059c8e0825c871f0e3c046808b1fcd0e3e78b808f1e950d96046807f1c810d6e963923886a701fc0428d808253193c8bf93730252129c1b282552a3e0ad4455431d831e059c8e0876285cb0d6c9c542798c72365a12acb1b08e22ca2094cb4b153613dc58640a3a53a156204ec5190a3e286202bc977127225d44b48715129900ae2a8800500ae0274236809d04aa00ac0518057000a49acaaa932f013204a2015c0a307c60f9c04e800500ae10c42a883a1231e00ac26b9193071e0eac04a84691fe500ae8b9855126ca001402b918f01460e841f183e7013a1544921855300f609e4271802b021a409c49181b5127909e63e68682813b015c00291f10aa2028c13c809c851f0b9482742798bba0fa413c82eb0c0d0276051828f0232001402b919b09f2028c1478117063a0274283855106020f9c92f844323220eec196844e851f028c1f180a3013a015c00283f9233613e430d85030bba47c48ce9547055e0f9c1f483d90f4e16c4147835288d317040ff865087f3015c002919b0a0e11a427c9547014602741f387a70aa20ee40eb84e320c104a608581408147028c094800500ae195c1fc800500ae028c09482cd0caf4dfc8c691e1095e523a1fcc2c723c109e60cb827882530fe409482548ca31edc4aa45c19282251c49f83a712850956218825487f3118c00280570146177457481f723e2467409482c12ade0abc1278955133a261c8ee896c863b1704316424f9242471c8af41298146001402b82cd24d64cbc0a340a380ae001430d83f9063a04a48f094010bca028c3288503049e140c92c83e10f4d04a6002805702520fe418e80e1088e0d0419e8397059a195a18ec3f9090a001418e8057231e1dbc38347b792b2257c1d38956863b1544094800509ae0c743b7c057000a49ac16694648e0f4694090446da31e22f21fcc55107f2001402b918f025222f21fcc55126ca021a1d0c00500ae555493582cd074212bca3243a1800a015caaa926b0cfd0df61be8abe86a715441dc876e85cb0e9471f41298aa2001402b919b02521214383412980ae00148f882e50b86466c28185dd0c36027416082c7074204a41ea847b06a616c21d0c057000a47c416382c1233613e4172809d212a46742ee85030c3615441dc8507055e04548c8835324b21dba172c057000a466c28185dd0b8604841ea850708da110c22291f1013a093c08f83a105ca181c45683f8813b015c002955680af027402b810b10a11ace1a0838e87f315441dc84e312fe3b6c7e3823f2019015e04e88510226015a18ec0951c9a01fc7ac40578aa24c341fc8057013a0c7415794550f6d0c7602b8865000a0fe4218831d06261aca1fcc85100ae02740028551026a4c34432831d067a111c07383f890cb02743698851813a42dc2a8930d15fd205e1f085b08ed7023403f8e3e8e8f01fc0428d848c9f29cc533847114a5015e02b84638682078e2a883ba80af02740f180570c060d1400285510222425c18043f982220bea0f1c85100ae13140f182c1055e23721a9c0a7178d078e02b8603068a00142a8909705fd055ead7862a80af02741a98057217a1d1c2ee80050c36170c303881702ae118c32782c105d60b9452e9255022604240af876b03c60fe2231c09d000a154408889b305f90d4e3a385dd013a00142e18607093e1184231835302ad118e172812882af17742e1809d0c361d1c24f846108c60fe4002881703fa51540ab47478bba02740028551026a4efc329886510ce04443a34867a4f649a2432c09d10a2044c04e88510222003a428c09d02662bfa1a9c3530ca6118493448039e4e3ad411f8f0e8e8f0bf44d982fa801b0034832417d8f3a1ef40b887a482a7054c0be430d92ea24e41518968813b027483b830d093d10861f3838e86fb022c51d430d859a02742428551061a4c34210800506fa0f9ca06838f28a6045c1c5c49505f50df6242861b01de0c7419e844702420384073837d071604fc99781d905fd0c76a0688510ca50c3604e80050aa2110c1868485088a110c2e185dd07760c741f38117071d0c7624280ef059a)) (q (ReplayFast.packedGroup 6 0x4dac28b87a7071e02b4085892f20261e3488f8403124a01741be440396f22e4c4238b42871f4b1c00740a982be0d5c054809b2ace042c05680eb2ade027c31892c720f64dac28b87a7125e26b4492837d85de0df2054d47b015244d20afc35711020d5cab7863101d603dc0af435791460d5c1c783d18fae227407a914b0246026428243b38792476c012438f86ae228c3eb8ba30766450490c8123013214144db89a1134e256c4bf85d30782151c15b863f0f1e26d44b8838f0b7a083c68c8d7a87670d5c45183b301ea0e3c81643b386ae03d407e87d703ae0ecc3bc91ca87670d5c07a83b2879b2a8455383a915690ece4da89b7134225144b8895b071e174c29485bd0a8e4b6a1c7c9b529b625121abc8a306ae0e3c3e68856872705140a082c501310e3e45188ab1e6a40a41ab81490d3a1c3c1c785e9086e40a21c7c123024a3bc479a83930f9a40b404f83d1079a01aca7c8099058a051403c93df040e0ecc1c743cda472242c1628144872734649f88ed1012e26d44db89a1131225144b881490b7a100c0d0869913924a1a1abc35701d622ac1c9868313d611a410881a10516455c3c383cd21322f021e6d09916b50e4e45588a31e6a052434e870f0d361c7c814902d079a0d841ab8ba301d611d42398657086e22ac68c85b507262e0c5958b6d157a0f042e68351042235ec490439391560e4c45585910832233a32bc8a32052195c1e8c66b20610f361ab88a310ae22ac075902d20523cd40a4869d0e1e0f341dc83d10caf17a421b43cd84aa45fc45588e10c9e0e4e103808b1fb10d5e07b83cd114603ac455919123260d5c4309023110e51c4a3a8895042247dc2de839287a319ac8189063110e51c41509474879b03ac451919110c2464c1e88657079a027a32bc50709fe19a436e830b262e4c1a1e6c8ab079a22ac32b415f813e17140af91c5015a0c4c49788dd20261e4465e92a7135924be5928ab7143a1abc5d349258b6e133429c9013246e1e441338745255e0be23d3cb8316562e7455e8b4d175a17341e0834d0f4e248638c845e922f2df45cb8b47108f0f04423490fa9ae18da44aca03112a2872485c35922fe0954485823308e22baa451c49d0c3a228c092938b20ee13fc28387f892172c345a6823315bd23f645c82f891cf0be42b382fa91c322ac85548dd9656288c55e86af17590f361e68b2a8833172420c863721561e344ea948d14e5233e4558abb15222af44f08a370a520daa45ecaad08e22a6a455c8bd11560a948be48bd95762a4415189e09157288414f8b289147564c24e467d8b7a084433e43b38246049404c80dd27e20b140a282f904e609dc33583b3247116a62ce85a904bd22262b487f8910b403c83685eb20cd057e0af83f486af0d5c1dc4881aae64e2a437c9fb054a2a52433c4cb1645219625291909053291c4a8481782160fca407c3a9164518be150862e842f14a410b456b8ad615bc18041538316054a401c27504e6012a339d55b0ce51fd615082a313b51f1e08387c68f6f04bc09247a78c2e20a23abc0f708d50bce1798bba8dbb170c8e246b389aa18121d9c3b300951a0e93f8b2a8caf25144cd949313690d661ac8b288cab13fc28385788ca32004a56462b950a2d8459d45f3975a2c841198aee86b30d645e045c1858e18ac12d818905fd15665dd8b2504662bca2abc52d2175141615f814289c70e241b9836d180513863c786c10f2232f40ae84b9a12654fc11a425584aa2c32233ced91dbe12f475f4463a0b241c425e8fcc8843155c27080a117c50f365e08abd079a288a20fc5290725106659489f729262c42209c54525f50fa61a283410aed0f362da852904220e4e0d0867c86cb0cf4359435984662bda196c65f28ad0a16a938285034224da148c6130ba246dc8a94223a13a203a04ac09514e5085e2908a18807f149401f41e3963a0acc57640879aa6241a00dc08700360bd42a882f116122d64a56401b855a006a0c3c02f006d01de1ac80788037021c10b801b00ee01ec1028129887210f49bc401b810e118c17882f505ce061c15382172472078c2a8870d005e2d4c00d848b0836125c12d8439087a1f4c57e8079079a213c08d83e921b217cc0948d628037021c17a82e7030e0a9c10b923903c600bca7a8439078a10f42f884170fa62bf403c9465031e006c079841f01a2088c19683e705210cb6090832d102d085e0c3808705ea118c10b84e315ae3d3a10bc08705ce0d9434141878872061a0f1c5e328ae2d220c3c1e3010e00bc0c3841300f5061e04382e703c60a9c0178217072642dc0c39465082710f43e94393810e118c17882f505ce078c153802f0726106c21e84850fa62bf49978421079b063c5b78650872700bc0a1841f01c203443e9932f00f2213c242839305760482148c8710a0a23f20f1c439010e0b9c0f1841905ea0f34329909f08360bc423190ad0522046c08b92688523154445c8b910522023432843cd83c6104c23183cd09460d948e943cd83c6106c04382e708c604fc1b2c11115fd078e04382f505ce0f7c23181e3079a0d921efc5e30ca90f361e6835728d50d9604382e705ea051ca2e83651ead078e04382f508c610740f1824f1335078e04382e705ea051408885510876135c5ac81e287070ac4591437f87be0adc4a8437984662902196cc0f010a) (ReplayFast.packedGroup 6 0x12140e6405781de09c424483890626142c27d8271072200b40da9335096e30ec07680370cbe237c035847f032a1f0c07083b7087e033c3e98056876f019c44f849d000e325a138c037005a06d499a8669000e25b201bc1b50b3e165c0168607260200dc0768389062609c41f1843b0d9635bc01a838911a623cc45b88a1064a0db46a54271836a4cd40168270832b01ac0898640806f03b422281b50b3e165c016860701da0d143e78b08805b06d4076859f0b2e18040738603032a4ca401b83410f7e00b43f2808787120c4ca4c8086806f03b43018601006e140c27d8573261235e201bc0ed01ce167c3008597036a110c01b422d871234946bc8c0d112232ea0ebcd25189e08b465d41b583ae0e2418981b5076e1ccc3f48000876f03bc0ebc485036902a6076843b01de12dc27d86ab021648e4892865f0152075a0dac1b512ba19a41dc41b581da140c27d86ff0aea4d941db850d09f612dc0da859f0b2e1bfc30385030aea18b42d68a5d0aba0a641c488ab168e345c1b68d128abb4ca4085894c876f06d42cf85970dfe181c9948119129906d637f80ed0aba0d0427d85030aea0eda0d8c1b1036a2fc22aec0ef0dfe167c2cb86070aba4ca44a6455d81da10ec37f8a5d0b2e140c27d8579096e18b428685ad02260a6423d8b47174e2df45dc8b97115615745b346ff896e1bfc07644b787120c4c4b3897512ee25ec17a897b01da167c2cb84b706824c044be83ba896f25ec2cf859722c603b44b3897b12ea045c0728345082e35bc27188a1096d25f6a3f860692f7259c4ba811701da25741a083890626142c9a74977822e0e524bac0ef12cf046c4ba89670cd228424b3c9670b3e165c303931f04e125d64b3895d0b3e165c4ba82f50c0d25d607685fd12ea140c27d9335032615e49cd497592ce03b42fe82718bd2313c6808d7504e125361c483131299259e07680e70c02167c2cb8967023a257c0168973806200024b3c0ed0c0204746b08089181903b62d2830d019a043c076850d0b5a259c14c80cd023255bc4abc8ab12ad25b66478d4f28e125ae003895392a60e224b3c11b0199258601e83b492bf001c5ff495d800e30d24acc13f01e1255e6438955810a2fea4a9cc7d190e2fbc4488c988ecb27e43b29168877b00f41de41b7826606da4a8c09f11de1324479494da932532c50c46278a0613ec313494b807a00ec26e490b8abe55ea225c44b047a242a313c41b07d2273a12fc62704bd25260bf825a92873c7c11f8f0a8a933f042a48ed68f47011c024827c84e70b1c13985e50f4525061c283b4927f13742bd493d8c960be249cc43d01d124ce00d802a8f471e8c132492f92c2270c33a898c8d5f164c35741058c860414012492b89662e9a444c5cf1111242e1208fac82b3242c0ac8ec9047e3eba490d4ad1aea0b5248bc52d1ebd242e0ac823d04763ae2472ce551cf2090474248e1878a10aa444c5cb160516660e28888849b179c126405b819a0fdc2ca805a8737164c2cc8428851f0a3c1cd839f1c75237606882c5028d01de8718076919f179c467407780ee0e42220c441087e012a467c0d124521b52457c09f157a2a1c1198a90914722bc7544895933e39c41138e849113072470848859ffa3a3c1158f82880f40a42058ed087ff0ffc20341bd82ba14940de48818342185ca1248598b7e1382421c5c323911e9e3d39178908307dc42146c7880a1034767446d8a3211b2123c171056e14fc254820f0ba6210461893770d8e103412348478bb62162421d15b066121062a382b7041e47a4a6248358a52278a1e4c5c307924b323d3c2af12550a4625482908edb1db49734765948a18aa387c147144a051236ec09925321abe2d083f68bdb16d42f6469d81be4a62342c5c90ba62c62341c1cf23f10a2615a8288875f146c2da84cb0e961e0c3a283af0aa9195e80e901b08123b2a112c72b0b7214642668225129508e6973823908010f0e25583c31af518fea0185548c63168c3044627a80e09922ffc4cd24150b4619282d0861b167c18645918ba6466429087830f024b6c39c872b0b2117e68cc91950a5228622c8c4c90b221d722fac4cb1555164620285ec8a0b16f447244ff8b7a20d2276c40307190f2e07283ca84470ad4111876485130a24a8144798cf61e14313444f891a2d9a21bc8411ffd0a2684e828888330adc579440389fe141c2b943d18b46181a1c7c5990b42181a1bec47911010da6a6b92fa861f4e143c4830e86b70e2418989a2861b165c2d685ab108503c6078830c86af4a4c14b81ab06a90af612d85ff06d106de10391a482bf17e42fa85b082ab158c44440f182aa0a7c152899080bb03b402e40a9893a0e4a02ec3572ade027c02e88a32a4a41ec28b8469089e16dc1e8838f0d0627ac05681a1053e08440ae86af09da1a1202ec3572ade027c318805d0fae03c485482bf015103c61ab805d114603d407587d7105a55bc04f8631258e4dac1c7810b02be0bb417780f1110a40b495b81b71289057e83d8517258e55bc04f882d0b9218c4487878d223e245c492840281e30abc15e92150f221e3488f8917080614e49f692a114a607fc501405d86ae228c0af805d02460494078835b072503c6ab7809f0c6202a696389b71342269c4d689b11032265202ec15f06ae55bc04f863101d602a407892c720f6))) (q (q (ReplayFast.packedGroup 6 0x12cc27d450384fe0b1416488af15ee18bc52044fb84fe22ac2a290870f221e3433b84fa89fb147495544fb8c2e17e45cd8a2117560d440d084a72b09138e24d84e3178113962a084a906a2185c29481a1030a220495c877b089a1d22271c49b09b32af425bcbad0542466425ac1b3144512ce2db85b9156512c629b85f48913080c34b4469855a171489d8b46880f197c24f840688b70adc2ea946688af177c2e183c5032910fe19284a90c2e0f041a88c3126ee4ae437e868309c910d6296865b2a0a52ec8a344218a52465219bc5c509b20cda20dc53b2245103e84c85a70bfd101e16091f087d320a4435899287bb166c12e4009864a00221b3c19f06cd0f2632b86c7080d0ede1e2944a872b175c16840018002242a1c4c0010d390e1600086dc86b700041e4415f8002057a0aac00102a90d060008420861b00049c342ed80024a6216ac0010d1d0aee00087f885030004a08427180024942131c0010f55092600082ba848700045d842398002509a031c00100c508b6000913e83f3000486741f580020f720f9c0012119076600081d883b7000497541d7800249620e6c00104c506c60008514832b00042d8419380020f1430f85c3118e1aa406f81f8830314042848572827716d42c841298dca10d2082c5b5054622ca07dd2ef020903be2de85bb153903b65708233161d033e3b680ae819b16d4a7187810e56184429b84cb04721cda057c5cb0a6e52ca054d015073e38a204ac59b0c6101ae150867c805b083c01640678b92222201bc471220a45242bf834d0b0e518422b402d856e090a00cc65f03010026246840e800f170c46a400192e600041c48313000e1ccc3e180b7000203ba003c02d000e0a040044007800e006401684e300d500b60008007003203bc07d84c5022e1f9c258816b0b2e000427d8633115600dc9b9401986b652ec0048007005a006464c8ac712b9006600080ef0032357403380891815019e00084fb0b2e045c31980a91a41006600080ef01ca00b456384d7068a00644568193016e019c2718b4314062a6c0ae808d1965019e00080fb0a0613ec2bc850d022e02bc3f381f30cc2019c2cb800109f618cc1c488ab26e609543278095195212d41b540078002001c64940a98fce22aa035c02d013e2d0c2648b44803300b494140098b4a0c34000c487000200f424283b509f6140c01680011296006400483e300d602a42bb82f705ea07d2054c02d0cd6001447b4087807a0eea035c033005a252c01d8b8b006a021a004c0090001006601680350062167c2d58bbd09fa27344694009805a252c01a80310f32234c4a88c208003121c004800102361f9c4ab40098232000600080190012073499a896a8033002400082f501d900060678009023a01ac2cb913b0002002408e81cd022601ac28184fb0ae61f9c0668485247201b400c81b104120bbc094814528022562035c4b11f560734016819509623eac17b81d68013257c8ff806b001209c428184fb015215dc067c3850e820332054cc3b005a04ea004c001022609c43f3806b001200b428184fb015215dc1c2806d2472006433382ed028a03341a080e7100645344ac8c3f13be317a054c0090002167c016850305da1964243866a80d700b40048a7912b9002628184fb001209c4035857523fe075a035c02d00d6135a004c50309f615e401686508003002406780010232046c0548571142102a69809335045900060548009019e4c04016933500020bd42b88195987604ee16a835a800302a40049335019e4c040ca822d260212c417d81db266a30ec337802d070a000409d806d00324d7c6b48acb000e53420cac11d01db326c0428c0c8153002417b80a8819f121c00493350012033c3f3819503ea046412488ab01d907d6124933512d64cd461d81f505de00b42cf85ad019a0d6c16a82071ada097400080e10836121406b8391803201b21adc00719310656067800904920d6c08c819486b70bdc28184fb0ae64cd40ebcd79005a0e24189949903ae4cea124c02d267202a20d8c007190d033e0049335023600b428184fb0362073417a80ce83eb00b428184fb019d07360168ac7019906c6178800881630d043ef4009801204644af406b96e215aa004c487019a01ac27d8503049215dc1f4835b04e22504004811e80d70d6c138802d039a4ca4066835b04e228441248391023e02c403581b114321184075802d0cd6122c2cf85ad0b4a07d40028a2b140a116c50a4391819a0e444ae435b84e20c041248271019a4ca411684fb0a0615d41ad8a5d07230d0493e435b805a027c5d781d7158235e2138c11d12bd092601680cd09ae189c000400988c20024ab241cd927a19aa0dac2a51431065699482f7045903b64aa8952819f15cc49040a9800e326a035c35b005a0e2418993f5006e34841248b5080af27ac234829f24fd00b64b9802c806f0e2465484b31a4100b60768037036a01ac06780ed01f606d499a80370bfa12dc1c4865f005a015c00484a30876215c6038d71196a224468d4057805a12dc0678124805b06d401b82ef11be033c1c483130c8a015c07680e5096e13ec355802d0b5a042c21d8443172248ec91c80a90132256468b40cf81da0f8c02b406b8ae24c3202bc1b5096e00dc02b806b024603b40e6838906260e544e5800080d700dc0da80ed00ae) (ReplayFast.packedGroup 6 0x37cc0608e270066385c1b0831501161b9c013868b01760bac71b40c3806237cc01a8e3d007200ec01e817306c21992060c033006237cc2ae80c5022e03040618dec8183045c0628033006215746f98131021637dc34980c0822f005401d811702d2383a08bc22b044e37b4718811702631d1c70240c5806600c42ae8863026200c46f980351c7a102c72283fd0072031454c41319c86023470240c5806237cc01a8e3d0816391413380330bc209842cd86070e8200d471e80311be6102c722803907fa2a642f4803306c20314713855d026238e4182831504de1bb2098c039153217a40198e17006237cc1f38ded24a61a1c368826d04561cb470740c3a442030a062c3fd081639143018a98817f04941f6811e804f009c78d409391961e92013c5771e361dbc2d680bf07fa009c7f6818d1d82102c7f187891fc2024c3748809272a0d841818314817f02fc34a8713004e10cc7f640bf831a02fc7604093831a3b043468797012602fe8ba80c10b4a3a02049c68d01263f7c0c68ec1017e09047d08797004e3fb478d850f1c3e33b42058fe3265e07940f585ab039a202205fc0271fda0634760850f1c3e48c42cf80c48127009c7f6818d1d82143c70f8131027a3bac4088ff0804f0634760850f1c3e02fc0f68feb11e203940738e811faa024c013933d1fbe08fc7d081e909ea45d409e8fe3081a3fc2049c18d1d823a040498fd51e361a34340933f1fba02146dc8111249e3baa0c6cf1b017e063474080dd0aae3fb42878e1f02723fc478d818d1d02037401780bf011a02140258feb1b720cd419d8fe31fc2101418292f506c248e20c6cf1b0292143c70f812b04523baa09bc23f246102fe05f8eeb0b4e15fc6dc811129f502fe78d876f017e15d40f385a704ce04dc76084e7008a012474089df090a170c21d830e826f15d405f81e70b4e099c024841d13b212142e184e7065502fe2d38267017e04dc76040bf9e3627042d3809704ce02fc11f8fa1031a165a2bac5751e35079e0f38f1a8aeb012404683b51fd5079e3b781e700fe161a0f3c1e70b4e099c09bcf1b00fe04dc70f41e79fc633b478d85750b6202146dc808d03ce3faa2d8c5a704ce3c6c03f8e1f027a0bfa2bacf1b1d8216c47f881330ae916c678d85a7081a01fc70f81311fbe270440a45ad83da3faa2d3cf1b0b4e16ae0468fea8b4f3f540cc87971e3601241da83bb2a72153499785748b4b042c775459f88123bac0998ff08b2f4204306809e8b230d0c4564587a472387a0f6c08d1e35079e0a18141265e079c0f681cc8aff021478d457780fe387c04292471b7115d603f8e1e8aaf023403f8feb11e2387a273c11706010b06306878b013d0a1629e84cb0c7e52d20e8c47b0fad03662a786528177025c12080be80eb02ec03a82eb05ce0b3416582c705de0b040fd82af050a431427380d9118e446c27c8f5f03a1139e0fd912b122e074206cc8b901b2139c2ee956f0b861824078802b0aae24ba273c09f1362256c4a284e7135d074607881d08ad70aec092428585820a1416682ef05ce245c078864d09c60bac28580bb00ea0b2c0fd82af03a1143605c8938850b01d405d82e7059a0b2c17782c1055e1434109888d0509157670b823f1be50a1603d849f0776544c0788285204e38c469186d9136a256c4a2899b073213ea286c0750176084c17582cd05960bbc16082af118e26c48b989b50a3603c414291570f0e11068ca830d8b6a027a0e8c213050a455c3c3830d03a227144e391ef128d0c364b1896523de24da05dc2cd058e25fa03ac2cd058e0b044bc80bb00ea0bac16682ef0582231c2ee898d005655da05dc4e300ea42b416082c7059a0b9c17590c5041255bc22080bb1732143205dc07509c60bbc175860d09aa1774304887500ea0bbc175860d098a0b0416382cb059a0b9c59190c52ade0abc05d8969041e1b341868a4e888355bc22091e10a1b24ec4c5896901e21a4203ac2c1059a263c177850d0c420bac173896901e201d2286d173059a0b044c844e3859a0b043d482eb05ce0b3416582c705de14343d2855d0a2a00ec2ba84e30ad6209a2bac03b123e15ae2e2913b0415138e0d181710a86138c35d90fb0f8a4fac3dc455daade1f2428ac2a10f41143616682cb03f61454286879c8aaf3b4c11f8fb88a2b0b1c16687a48a1b07443de450b9cce46d43e7430d8bba197430d8a3d13a20a9452690ad02ba3adc46385c31cce0c32284c509104a0a9415089f48a132c7c50b829f156113ee308883488b30a9422c41b98a5210849f281b889c70bec18082af230d13860188f3a887f175c21f44d9a1fe17ba259c49b05e6027cab784d917810c9e30b90f485e7126c271832705e62be4aa58bbb157a09a4511829f0b122eb2179c5c5078a18642f38abd090e0ab4aa78a230aae0a7c5d68be105e60ee40ae8f80864f1724271848b096617141e28327154208442438a070aae0a7c5b184e1121d0c9e271848b210e1e443a283270b8a121caa7855715362acc3cd8ab6864f122c843823309c6126c2e283c504fe0844193848713de0a7c42c85f2864f084424590870f221d1427185c5078a0b1424382ad2a9e41ec2ab8517064e28745d3829f10b10c9e2f48925064e2d64a9144e38966122c27185c909f62dac55082a1140e14a496d853f16c913ee271848b092e)) (q (ReplayFast.packedGroup 6 0x5a626590a4829f0abc017803303de03642ee85c703f61da404f814f0faa15040b4414f90d2072c120814e82d316d415785f510da1fc410987c109ca0ba44744135918622fc462887d0fc214dc15185f48073024c01c813502d205cc7b085e5053207ac42d880b056221f20b9c8cd02e60aac4054173856a1eb4130887c82d300e404983052071053e01780c1006a00c40a741358072024c09a414faac63b6209ac1cb005e030401a8117039e0aac4094117a0720e7481a4039812600e401a802f0916053a01cc093026a045c0d7854b0072232429681688073024c09a8117035e152c01c852f02d301d42bc4039807200f401d8173002a05a40498135022e06bc0e382352a9a1fda11ac075239d071e0178035011224720d7c0932a9a24d208bc135007200ec01e82350f9608d40d78093055e045c0e5802f018207ac2718027038e1e7208bc5dd117614842dd947703d6562442d880b10fa1f841098116846b06bcaac8135119a0b2404981cb058a528a0e5c02f018200d40198fc3073a3f1a0d7c135055e00e401d803d035e24c42da87cb05920984162828e835f024c01d803d00ea24fa09ac0932a9a04d4049802f01820abc01d803d116e44e43c8878d0e7208d413781af12221374187891e835f19dc04982af035e19dc2a28613005e030401a80330062241c25391990a420c148288edb1f8e0e8c11f908510d2072c40d82cf10190c160178083018106be2da87390c26024c01780c1006a00cc01d803d09ba0c3c182832b20a20e642fc80350066005401d821702d22864a1481af0fd50cae1ce84bd1f8d0c161829128861f13243ae8305873a4192137c093026a0abc89c878d0cee00e400b803b007a24b448691d108de09bc29788a9064205cc4914235805e030401a8235007600f426e8a4884df04d4049826f228e208a137c093005e01c4060426d84c21e7211ad00d073a402209ac093006a00bc09a814f849e22da09ac635029e18d40498039007600f4182826d08de1ed41e3813508d61954173823484db024c31a8305005e030423d807f1ea905ae8a99139117d031610c8522812703143fe890302d609b413788f70c4219ac049814f829e0c16307849c829f556c3da40938a72122c182814f2b0218dc15785d505d21e9413b809285d303dca69414f8022053c23787b501ee534c174830980da04920a7c78d0cee11dc3da802f01ee534c177847b029e1df2182c48b0c1e0c143c6955d11a50c1631086e10cee11dc41f429984c21eb2137c0c50cd2027a062c26d0c4205ac01780310bd209bc335864b018a126424d813f01ea23dc28d88f311c6234c44184a90b960f04282883e818b1884062426f82d60a643da8661005e00c409f80f701ea09ba155c033005e0d3a14cc66104da05ac24582af0f6a0afc16282c90b6a0a3c2e4863b0f1a426c33b888304660f4c3ec428f913620ac43b87fb042614a408b426d84da23fc32d82ad2a9e05ac008848707f61ed403685011062049407b826f893a0bcc441426d920223fa130c2bf01ea534a11ac173024907b6119882e82d722dc0b581ed11c608a6422804083db05ac01a803103da123411488d283db05ac87681ed11a508a62f1936683db0d440f692e90e361ce447788f30eee55fc4a8865d11ed07b6017803101d6513c020416b805e00c445b81ed06a205ac2468229120505ae48188d309c200bc01a803102d61ed49fe814101ea4d9c40e860f1106171c1198502845344441e0878d223e1ed4a86845e83db238c23d87cd01ee1ed20b5c65b116e0ab401a8011002e00bc01e8903090e553c0b5833703ce01b445088e309220dc20f5d4770a9600bc01d820705961c120f4d26d07e60c2421241e7851e391a08bc2a3022d07962548504832707dc9378604831b068c21f4179884e0e6c87191ba82d74b1c1904131855a0df208bd59f23290106062804113120ab4ab79113013e199c4d88945135a13342448970818b26b40208178818742f404f404192e22514098897f041e030c08082a7008255bc4da85bd054a14a406289b102d6045c32f81c1236646bc463411792e216f40618101136e175429c811682d7269c30a89a1080e227425083c10bb626dcaae8d19236d03164b8956f136a16f40618101134e185407e80eb0f6a19a43f789ad018a22cc4ca848502d626841e088470e321b6c4cd416b8bd2187c22b881d0ef103162458193113901064a2813112fe25c404f80c50afa26b44da82a500810316098897f12e226c40b580c5135905ae4d8813112fe25c404f8269136a0a942c489ac826325c406180fd02021ed410c82a7239621744ad850103520fec1ad89b50b7a0a94294813128ee26c49f389ac8263027c4da89b70b92151c08bd45d25b5030e4b880c3136a0aac1fd89ad0a0214b44a28299136208644bf80c5aade4a9404f40c392e2251415285290b7a030c4d38615054e48648a0929312fe256c107819f018a027c4d6816b094e0574772811708de113409886c30ea208d42ed80ad0d462682098c4a7033e14c44cd411782ba0a9429486f723d503164a2921912fe4a4c4b889a7135a09a410782a50c2a129c0ae877f08b205ac35f8ee5089a13aa061c7b503a1030670280390076030471c87471452023472140c18e8e030c6f6810b007200ec01e8173006237dc01a8e3d060a) (q (ReplayFast.packedGroup 6 0x1a9c34f804b187a058c65380a51a2a1ab43a18249256e347a0b1c4ad094e08ac0b1404b814a34546778237095a12a40ca8cc302ee1ab43a182491a3e03741288d09190a022c66c81970095094611b84ad09520654661829902ed06560528d1504a233bc25384ab04ae09645f2819503ea342418b86ed0e46092468f80dd190a16440468d10832b094467780a51a2a08dc61e81950d9e1cfc1248d1f263a09ac65342498952129c2f584d0832b30f467784a70d021a7c37882ce82cf12ac2538316825b02340458d1119b206240a740a5990a029415a86a529d1029668482a91a12092461e8237095a12a42538cef014a164c2cd8167198609740bb86a70d021ba492784ef18ea343420e812c82cf08dc0b38be9194d029668480a5046e2f9425684a9032a0a6625584a705310b3e0b38ca6814b10540529401190a092461e84ab094e0c5c3778689249e31d4095807f183d0aa611b84ad095612a4253825105510b2e66c82f71a450ad611b8be5095a12a41f283d7032b05dc661825704b20652155c4ab09520ff420e83291a19092611b8be5095a12ac25484a707ce342412482a9998605dc14cc6a70dd20c5a124c25704b2092207dc10301f50a3e30a835108350a363d187be850f06ac07e829684e7121c02082a9107641ea061c2870cb62ca40618b170c420a1c1b082cb217a1984a34809f16222c9412a85b504e6550a061c0c30b6a0104588884522a22c6a143d0bd06c2027c143926b09320a345918435110e0ee459284cb09ae4192143c28f050e0b2c15693e8850f0a1c1fe8481093e463a147c229051b2c6c04f8b29162216d48a88287a2d62c5a139c51d0e8a219c955426f8cc2160a136c593276906c61af81b084c303dc3b9424f854606840dc4235853a4bea116c5b90b921cba0f7c0e1029d068e0d1806a801b003428541d1801a074207dc00d01f502c600680b083db00341ab41eb801a1f1a0f0c00d29b1072e00683b2838f0034359405d801a01720d7c00d068105f600682e482e700343214151801a05420b5c00d06a905a60068ad0829f00343cf4135801a308a08bc00d09a9031600693b2818300343f140a3801a1f7a049c00d0fb5021e00687d680cb0034032404b801a447201ec00d0fa500ee00687ce8067003486b4025801a0092018c00d009500be006852a805b00b44c08942805b228c7564019a59e0782009c53b075d004629c80a2801b004c46980110032238c00683ab116e0d4438088f28033004c00886350075004e0188013002200bc020826111ba05049fe888310c603ac16487711025004e006803d0776006400988ff006600b445b403381d6122c008810101ee1ea40198515050d00ce00882af056a0aac3ce402d8022004c00c88ff01d6122c31a92df09460aac07a802d11060ad4409402d802244e43c6909b11060aac008803321aa00b41068213085a218a016c28d0fa1004e016801280e3083c272402d802200340178031007a04fc13082af05920b141dd8019005a01c4307808680e3183c130848b002205ac3c6809f00e2215416f882e80e300bc0608011046621f40388804805b003401e83bb003200443348087013e0abc245801102d61e343c786c9012621545918805005a20ca049c2af00220b7c0f6408790e6225c119892c8033199c00c4013802218d4009873d0945006600691170b8a0ab489d83bc8023240c00c8661002100ee006803d0ce60ed200cc019120500d603a93c08033003401e801907761d6c020401991e600341d5803d11a60eec45b8019086244041d3803a803300d446988f3116e0c940188ed9001a175c1d590530812416400c84c505a20d4401dc8e300731264020401991e600644a880178bba00562e18604802725840064011810e003601c800d0026004400a801700762302006c00d0077024c017803515ae3d1a006c093001a00ec245802f018223343d6826110fa031408b885b119620e41338277118a16e40b99236822f0acc03f8f42818b098443e82c50592216c4058233118a55bc464851b08ba20e201dc035002200bc018824f119a1eb4130887d27fa214c16282c901d61892006c8b7012600e40068035005e03040e5811705960b34163817c803300d4019803120b6222c2058466801b003400c82610f81006600c82af001a00cc017803b007a031426f82610f7a053c3e240c5855e177406282610f7a1eb43d2817103950066157800d04da19c443c822c801b00d4017803b007a04d400c85e909be003440f881b0996030482d9065073a202a006c03b007a00642f484df001a16d401781af02d203040e781ca835f0abc00a80311232223c2a182b110da1f04465945904e6557c48d884911d2083424588d911860a840c64019826a204c44182b1013e00c401d801910c500360069173119105a60b48173899622fa0b4c2af006600bc005414f8996002a006c03b007a053c44b888f16460034ab78892829f04d4018803b029e45cc413892d05620064439400d8bd2137c006414f807600f42f484df026a082c0a7800d10361fb40ff8026829f0abc49382ad05f9003601a802f099600340604135855e00d401d803d10f203642c985e30bba137c3a78135124e247c46488db02d224b209ac03b007a0abc06c85dd09be178c01a802f006607bc0fd8135029e223c591889310fe) (ReplayFast.packedGroup 6 0x16fc35041d983b22c3210dc0e105d905f623d8243043a086c0be413d8ba204f2123c0f72719079e30b84a90ba21bac1488d7b03cd03fe06886a8818303fc060423f85664f6484e871684731324591422b82ba1c8436084b881cb039478e42278922089a004c5d7001107a62f3823883b3030c525406b834201aa00cc51b00310656086926c830b01b41c3837b03b2082a098c0e70c06156a093c10d0329023e139808f024e552c5924127811e08ac2e28901055a553c1fd84692276145c5d38ab7143a0a7c0208131172e0d34a6b8184811f121c156822b258e527c29c85c5120217243098247011e2d0c50c8ab303420a7c2dc8211009601040988b93069a1fcc95c8b8d0f221144809408fa93e133409389e1153606840f4823f0e421d64241808f2a4508fe26685390b92184ca8a92a70eea1d143c983632a4507a61e383c5155a206455341278b92184c0938a0304921c84395823f03d109263ac879b140d091e29c855115222c844fb85b9099a0574443846c847f0efca8a41858342084425385b90b92184c0c292b90e9a1144886422b847e45cc4168901055a121c5958bad14462af4093c1a1099a084414f85ff04561d9c39880eb015a1ad40938069037908feaa59173177508ae10885ff03420a7ca4d42278c921e448a942159446027c4f7823313ed06a6525837914e9005e2628016826303dc09841518a2606ac0d4815083f30f1413141e78dae114c14541ad8bde08543d1419781ea04920cac10f00b9053e297833d068a13b2072d4451e6103160a2804080af0f8c02080c505ea0bbc3308177032a44c4103820901ca053c01d833d068a010406282f505ee0bbc2b086610ace05dc856819700ae0d944b781f90216029a02bc0570c3a03dc2b54057a98608ac02b81ad0c9d015e0f38057047e1dac64a8f031e921ebc15d822704f22a7211fccfd201e0aec3db422b94fe45fc0f3d021011a3cca0cbc197027d065607280990e1e06460c8813e818b0394104814f00760d142018041018a0f643ab40c5818a0824072814f0fca00ec1a28041067a00040bb90ad032a215c24e81e711d62d8a062c0e50412053c01d833d068a100c06294c30082081c000864f02ee06b40cad477059a06520d6c857093a45fc1c980eb0da603d41b7825511562cfc1448b3c818b50340624195813204fc08687a305f505de21e8439007501d603a952e82cb000433482fe80d714a4035413d898e0fe208bd3f12426047a017c02f008103f61a58394805f19a40008e06801b13149058b230e4e1c943dd4007aab20102000c00100ea4512000c2070cd255bc006802f02ee03f40008117027a129417182fb023a11fc003889d1e7e02146e4413d800214bc07e81770cd200bc1038165032a0b9c08a847f027a18342af849d03e6051209ec2070002065417380fd022a11fc0bb800d093a19fa08bc041054e0652000c669041200bc000811700621832010c59b07a1001e15782fb054e04f442683e9000e253c38a8978800f1d943154001808e08ac0bb8669001a0824017820702ca00c4003860d012a03a4190830b003a00840118001035a4fdc06d422b8cd2082401780310c1a02e408b42258c2e20da03bc47d00ed080e10e801f0142097a02bc63500ad07a6390822483c309b415e4077a65e01da0eec613048d071e30f82d4832b55bc017866905f60afc0ca40fd841203f4018c443088a00c20cbd465032303dc24e40fd8cd200bc3068117135602e411740a7893a0512017c669005e134c0c88181080609ec17582f1032e4bbc14982970b36168c2d780a7038e217c012c0fd0049065e33482f12ade06564558052832300bc269827b05d60bc40bb800d0cd2059410482072ade053c2b48563067601740f9819100ba170c0fe83850d5e043c09f80f100a506460fe86af0b46043c14a41778cd205dc01784d3038105de33488c6801b09dc33485e10019059e97793b91291058e46b903e82c3112c2a4413d846e0dfc1f4413791ca04dc73d823f1cad04de11e823b1ca104b6803903b0bd64102094c59b0f61037e44a835c8177164c1ee40a5858e41ca045c65f24f101962ef88b080a73ce404690271a4e022c042807f1fba37147189239265e0dec1c381d8809b0f140f4404b809a012c68488ed02c101365fc80851909012e0b38c850dce1a2c0258c5d009a34540328c3d01ca022c046812d00a633646888cc318ea02c409b8cee80cb1bbc344804b24a63172026c6ef0d12012c62e804d24a630f2026c6e7190a013463a8c8500a7042c06f404d8d16012c62e84ad0956025c408866d1a3201340298051183e2fe49238079027a341405d8cc303ba04a2025c041009631d40958c1f00fe3212025c0a51a12012c61e816724ce493a025c0a51a12012c25584a9094e02641fe80650de63432032c04b01323214045808d19b2344419a80648253022c66c40a5814a33640458c84814b32140b080a50702037e0428bf8814b058469185710ec101961fe80dd03c201940188b9119de347c0c78cc3194e029468a85eb02520922052c4a9094e0aac23286f480970944684804b014a064406f81619a22023464240df867600a2052c237095a12a40ca8cc302ee1a9c34f84a7194e058402586ad0e86094468480df02d2347c26782030595012e6778195198608dc25684a902ee))))) (q (q (q (ReplayFast.packedGroup 6 0x122c04f80210062045408d811d090a0114016813702921a6c34080b524a6493c1348ea2808b04e402281ef15fd01162a5803d00924f14022404d946e0ac454840498ad22bfa022c5730676565a018c01f000250cc2d0859328ee0bd4a2b83810036122c17a82e728ae1264178801f04de51dc0d3829b00432bc457582e5150e2b9c5718a4101f22b6a00fc2f1003e42f444690970115007e15382f528ae006c24c829d0042027c2e7801f00562c948d18048803f0bd404f801f05e2011402682f5008a027c00f82f1277e081401e908b0061013645c888d012600c2022d26107760cec105803d277d008617a801f28ae0bc40fd829d004217043b480c7111a024c22383bb013e00c656b8f508043027c5788af309620b9200fc01b09320bd4a2b82e70c6a0bc409c870d0b82007c0df93bf0a9e01cc85e816100423e9c04f8045006101265d78b67061628745cb85b509c900863868161004201160158af28043017c010803d8b42164c9a286ae80633d4409682b90dbe53a2010c61b06360c7c12b81b0803f0bd41789457265e22e444684170116111c04f8511010a3d4200dc2f505ce006c1ef8075231e557c020946504da22e4a9a401b80820bd400f8207024e006c03e803d00be4cbc03c8d772a36018442b81db09b63d5a00fc03100360bd417882e7053a0104153804500fa00f400f804d0042012444694f71aee215c7ab8085011a378c0c2906280431c3405d8021082e111c42b82c080431d8c2f095530042061a00fc70d03f6035c04c801f01223eac033806b00a22af454889e1156e1e541714051916a154c0288b2b297e2c5a028c05104d6212c511405180a20b44a7f830a80a3068430b85bd0a52426442581b90f061e045c1815b2312176c0dd83c322e201449ee406b950e2be4573855309262b8a033cee91dda396c7798ee70476439a022c041054e0bd417882e7028e050c38680eb04b6058456d82e5150e01ac4f740318082019c0708127008a006c17a82f105ce0a9c0a381430e1a03ac07b825b10ae00c404f88af042a0d640b185b9116a0e8c56d412785ce081ca32804080cf006c17a82f105ce049c0338207054e0e4c0978871072a0102097c12f072a218481f412f873206a2033c041008e0eec17a801b00ce546c42b8f57011a418a093c2f505e20b9c0b293030c1903a616582d105660b92033c01b05e201f409380e880370104153801b05ce0bc446782f503f60a74463809f06b222bc45a80db0ab212c403340db915e085404f820710e206a485685f304d25332033c3590b6a2c8c0338bb510f64f4200dc2e705ea0bc414e843b0036027c0bb8439087a0c2c5dd817f172216d42e48a6f143a01042a385290fba10648e1407d825600f2026d19f2a3500f615382e7018a043407b8111022a00f402682f500f900de17189eb156e2af45568037153501f642b8242809b0b9c06280a105ea0f7c8c7955f04da036a01ec12f007a10e41f9831f009900f617a82e705e204bc1ef80c9007600f4095812f072609b40a3888d1172063c46e88711c6e01f46e5418f944a063c42b8552831f063c18e83a1088e49b2136d45700ea557c45c870e84bb2c8c136829f04b90e761ce826a874f124484343a38546107a163c2c704ee0bfa16fc1a105bd0dd628d862906e9008604a834500410e76501847114250e6ea7981ca806b127c01a84a28733027c11b826910e2401a0d4c09f03520d6410a8adb0e2a2be21cac0b928550e4e1718a3715222af438a89e081bf21c406f88ae86af0dbc02942df856612ec87842d385be1e34150923322aa4242037c0d10bce2374037842e850715441ab425f857e03ec00e92ef020603d49fb819702460a5c2cd806d12de0f9c0e54219857e03d4a47819683ab2ae4152829f061d069e1c39588831b084c0c4c2a309c905fe01e82fe81f3150c15085bd04220632052c0f100a5013e14182d309b20a9c97780f9014a0bdc027818902fd03e6169821927ee069a052c2d3054e4bbc10c838704be21740d5948301f20b4c15392ef21e6029410c93f7072609d49d5816b077207521c9c2a705a60be21c3c5a306fd0e1604c84af07e90e0604c83f51042273a14dd0bf02c1069e0d391a505350dfe9fb804086fb16f42dd8a9281a70d34238847901a50dee2b081f282fb03dc0be415182a20a5a1aec35d05a1086e5cb844f16f9069e0d391cc8283187c07a821b0281020e71480832029023e0478ace86f3023c28440f1811e03c21acc08f06b10dc6047947486df023c4554255811e0952059c08f01650d960478a7e86c7023c5c7435f811e3e3a1aec08f1ad50d6e047916686af023c3354355811e2eaa1a7c08f17a10d060478b00866f023c56e432b811e29f2194c08f14c90c5e0478b14861f023c59b430b811e2ee2182c08f17350bb60478a9685d7023c58f42e9811e2b4a172c08f15ed0b8e0478aba85ab023c5d942d1811e2f02167c08f16150b2e0478b28857b023c5c042b5811e2642156c08f16950aae0478b6a8553023c5394299811e2f72149c08f16090a460478bc88517023c5194289811e2cca13dc08f17a909e60478a8a84e7023c56c426d811e2b32135c08f1441098e04789fe84bb023c5134259811e28aa12bc08f0a6509460478b2e84930d448f587830ef6162c27d42439bc601f4725421d82ba) (ReplayFast.packedGroup 6 0x2142b690ad08f6081c00580f3023e0fac24e814510ae01f40f9408588f6121400581132472029a039c0d50722045a035c06b00c5005602e847b002a1274031c041040e002ca324015802a01cc000800b05f61e8c023805d09d2121403181690abe15941fb85950576047c08b80f506ad018e00582fb049606048fa8356802b01cc000800b05f61e8c023805d09d211ec242846f040e08242b785690ac60cd419d83f702521abc42b849d0b2a16cc0aa811f01d6018c101808501aa294407a8053002a0d941bc84630b92160412e4085840651941329487021101ce000800b05f601cc3d1407d9ae6350c65b8d1d11223022039c05d021e0fb400582fb09d211ec039916f04e101ce005806b02860102035c05d08f6127202ec00b00d602e401d805d00e319842a581ad05f501ae936871100b9019e000820905ee125494280b10302483201cc485029d00ae0ec89d50552299c0828a52804f2c6c57586bd172900560ea8014804722149b88436802f026408f401581662ae2005c04105de0afc173835680134514033800916fa1774004806701b2005401382c700824eb400582fd04ce0a74153801703fe27b4507867513e5005e1948a6314aa297c51a8a3f13a6292c2ec85bd00e1005600480670022014c15e8aa7054a2832005c2fb00220bfa004c009228a2ebc033802b0bba210c0049145175e019c01585dd0ca601ac28384f900824eb4005871b0e8a0eb450d400b96ca2e54aa0846f011e170cabb8605235e0c7c1a1838c801301ac8a2800906160aac192800b002a13143bb90fb0eb20eb41354015a0b6131c1aa400b80ce4514185802b0bba03649ab833124de008c306940706aa131c005400980ce1774004926f0029002600b861100d601cc01c800916ba0f0455085bd03be47ec57140098bba00242378073228a47c42458653002e01f42e186050bae01ac28384f901b2186c1928777206a1cec87d87090eb202141df85af0822022c74d924d046e05c40c18fc2811711bc0fa9043026a0d0c828838d06da47dc5a38201285d02160cc85c302be0fc411780ab067e038c7e181cf15fa38f201cc03923e101f62ee957680e7005c004846f00d6019c2ee86530a0e47c424580d9228a10c40158b67064a1adc81a905b078217dc0988345172e399c03e849926c63f0c0ab94b6802f01ac03385dd0ca645142628073064a005481a801724ea00ac30d85dd098a00542fd80e703fa01f47e180ab029a075c7c9892b208501f60e281cf004e061c71e401583fa0cba004c06b00ce1774329853501b24514004903d002a1314039832520ae4d5c19881f71c92008c30681cf280e3f2a00ac5d720de49bc82b832516ce01f426081c5221616f4550400980d6019c2ee9145090a47dc00485c3032600545b3802b2aee01f43dd827715c501f639a867708ee2a8200ac3b9064a1ddc82887350cee188c2de94708013451424291f700ce17748f8848b098a01cc19280090056131c3028b430b661bec0e14009a28a177403984c523e20054218800900722e5a039cb67098e2d8a035c06b0bba036432984f90a0e0aa45368a5700e61ddc39a87290cee47c424583250e7645640e18a530a6a146c87d87590aaa0eac53591d10b76502c9514073898e29aa035c5dd01b245145374067a3e2126c0204061890a5102024c12b2349011615f866900020bf2018c2bf01ea0a9c14b81ab0a2605cc9fb85af034e287c03c8145027e00c42118311090a0fac18d93cd023d00c624e809908fe01b408f401f842e188a00dc34f05160574139401180920a9c0228011040e000400f801b091607ec14e809f0b920e4c11182a914d600c44ea4049854e0114008801b053a122c00082071496151c03086130092125c032830f04c60c5c175908706a21e44ac6825080cb019429489f680c324ec4c79491056901261038a4b0a8e122c00086850c6e1e448c48049040e292c2a3848b00021a1431b878d0cee0df42fc4049840e292c0fd826305da067c7ad82508023007c02482d1003e010402480110036027c0308b830966019a030c01b003e0ff424e8041009201840fd829d0b6a1d2c3c1874516da556c8a18b4c80cf0a9c5954061803e2eea024c01100920c2c14e801b0916027c2e485b5143a535c96e40498036004424581fb053a019c030804880cf14e428d8065a5f6027a030c09f09960b52024c26b0a3e120c3aa907d2026027a008c041003e006c24582f505e20b9c0fd8045009214e41538061002210ec3068095098a1b5404e84830eaa41f431b85d515de27bc19b87a704f1004617882f50036007c02080450092018424581fb093a556ca4f836306e20042030c1fb053a018403284ff0e95019628d848b03f61e0c3bd874520fa120caae84c5071e019459f914316ad0196ac3849c80c3146c14e843b00ca18342d984c50e9644242414049808a006c245804900c20bd4904828904b20ba413d915315ea0a42030c0450036122c14e8ab70b7a2ebc2e8853f042e4b6a024c2a70036122c024829d15e6175402889fb152a14a42de94d525b5014611f884b13c90126149829d054e096411f8288808b007c1538a23157a2cac16881fb175a00c62dd815d049d007e00f8040805b27dc1658a9106ce2c8200fc2f528ae007c0d382e705e209bca3b90bf041250cc000801b0932)) (q (ReplayFast.packedGroup 6 0x2854294845a805701245ba802b009a2e845578b5f09e62852026c009135100ae13f803b046e078c158802a809300945cb403b80762e5a023c30b0a422e9a01dc04115e605f404f803b290a2c9201dc03b06162114aad8ab723ee2eec15083688077122c93940398936005616682a701ea005201acaaf054a2852005c30100160bea004c65f059a0022019c65f001100ae53490bd174100a643782a105462792013c2e109360344a3240238876130a010c0410046012c2f186590a9e14d428383df003a0b645db835f23e60f1401381fb05f2099c014802b000a0084214806b009202a2015ca6f061628745cb819f0a520c3421083510e3900861e285e30cb2153c1ef8005076e10a494490e3009200842cc8397113100a62f186590a9e4054811802928c638aa014c09f074a072453782a914da0c340674027a3e6008c2f186590a9e0f7c013944700520bdc44690bf1f4e00ac80a8e2b107a3ed40e78a40805700ac0468dfe80570e7c400902e80533f5c70c8fd8804f178c32c854f28c60072011c5e30cb2153c00e80eb00820aac52b8a0705b214a458881a3154100860898816803b010400e814505c2050c0688015265e02fc0fc884f00f100760208145003a0184091401da3e601040a281430132052c09283e3017e54bc00a861b090a0f6c138836f0772027c26b880101ca02348124015870e46aa008d14b0061003e2e4809e800300441038209001600540bb800f003a009c000824d004248ac14a80228043002c00082fb0ac200544738021001e005c1e284a30c3a474c23d856a8003009c00a8177003a008400783c500020bdc3d185e70852238419c8335006a100c9c64027803a00840078001004e0bdc3d192190149009e00582fb0ada158447392ed003a00840078015002e05dc1038027173248640148125266e0314211834721c24e34251402988f6517403d84a300e5009e1e2811f0246121423d806d0576016c2ce84a30666109200ec00f002a05dc1e28209001600ec013802901ba0bec4738561023e048c242806d003a0c8402d40278076082401382f700660084007800b023e048c242806d00b2014c14b80f0804f143400a4021801e00540bb82070042009c01d932f005602e448a402b841200cc08f4027801e0084005805f052e009c17b8356804f003c0058021002a009c02f8297040e005c0008209049a036a013c021002a081c000800b01a21e8c17d88e70ac2008c30f81f28047002c00087a3002a005c06d4021801e002c00a801702ee000409f814501920344211803b0f460bec976856d068e0c6c07d80da801f081ca31800b002a005c01182f7001e00841ab400f841200540bb800f00460bdc013802b02f200a419983f302162bfa015c11315fd009e2b785690ac60cd4acb8033090a55845384023802a008c012c5f10081008e0058015002e081c00080230082002c00a801702ee000407a88cf01b5008e04f848b09460084179836f16560b2c35c8064801f082400a83c502ee002c00b800f25da00940108022804b109c21280a104a5008e0058015002e003c97685710ac615a42b781770002082405283c5092e260c18385930f46565c0199222802f19849e0400f802e003a010c1d101ea128a00bc00b0412000400a8177002e15b417b809b078a02e401d834707de0c6c01080db25de0092010c307018207a200bc3c505f600cc3d18307290a0d5a007c017002a05dc1e28021130623842518461002a05dc85683f3040e0004104800b0202003c18f803b0052032c06f4021802e00540bb82070016179c9368461094603d41b788710105005e00a8177078a081c00082090016436c21384250142179c129801702da0dfc06f4017840e00040058b99021e086406d4015840e0004104800b002a10c400b8041004e00ac01089d9139e0cf4856804d008e03dc9c1805710ae0174007803905ee008a02ed37110ae273c19e84af08620f541f0811300fa09c4011c36f00460e4a023c015000201040058209002e011c091847b00c2029a023c015040e0f8c0238056809b03d408181508043005401580410412002c010806702ce00c412f4021802a002c1048001002e008411b8495009a0f8c0058001046e081c85680de809b002c020820728ca002c0008209002a008411b849505f615844738041002e081c24e861d2a1e07cc02b4021802a081c01083e300ae018c0db8047a65e0492010c015005601041038021008e0bdc0518039001e01840798078808f011c010800b040e0bec47385a906f5011e00a800b0412000400b8207035100ae00580b125d9009e104800b250a15b417d4021802a002c1048001002e01040c88146802f1984a3b838a802b081c0008209001607ec02e846f090a11ec00a86611ec201d40d3947700e20bec2c985a10916099c01983f7279a047c07581b7076a027c1b780210056020c494804d004e0ac446882490595005602e80150076005c02080470061005e00b804080e70dbc0628d1d035d01ae1b79016802f005401d805d08f6005c023c2750729005e24e820700160dbc4388857202d005602e8485008e01ac0398085002a289400b401580ba011c00a848500d601cc17b90ad08f6452c045849d040e002c0a2810f10ae0dbc21b83928117022c103807881170174242804700d601cc00a85610ace) (ReplayFast.packedGroup 6 0x2dc03d81bf017204e404f863506c2000c3c4896f00c60ae436f805480c7018c11b808480c70be40318158810b0bdc13e818b03e101563c486990dce0524795831506320c0c26693931e6d000e1b0800500de186c092932f024602dc03d81bf0172015432f863502d605ec0d2828100061a6438581491d563cc45408f2c80071a2c36f82b900063aac0468ecc800708f4120808500063ff41468fb68007000c9b040859ff20a347d940038006025c05e92f51ddd01ee02a939d00f607340d2816a80c3197c04f806f006a121400f803321061e0c37c874500c212149ce801f08de01bc08c83eb06ee3642002c00500de014a03ec005076d01be01a836e80d70214135404787824ae2019c229060a00cc02382bd091a0aaa023c033057a007c1a6804100d6002404f82ab05b60b52019c04700de00cc154806b003e01f4004804080fb12a428e82ab013e0a141a584cb066e08943aa84fc806701ac037801f0a3a0cac03e82af0066027c04a834080fb14f49ce806b003e1474155834b00820b3412e8d2d16460c9c1a0406f85c2010200fc01f0559011e02083c50bca515c24d80d1000a10a200fc01f008200240238001009e016c1d887a3076a013603e81990099011e020801f108a007c0208009013e2d040378b3f0b9a007c28d8047161a0f0454d81e5168901be00f80410012011c58682cd0936515c00b809f0fea001431c83b70f060c8c39c80af1689007e5a68041003e01bc07a8027054e0afc14380310611007e05280ab055a03bc03780110c7a56043c68677003e22f4152839c814b0744037c0a5161a010405380a904c202ac04f8b45167a2d041e282f3074e14fc1a8870300dd02aea508b4081532cfc15680a7161a027c54d82a101522cf42a292fb0a52280a054c4931679029e05280a700820abc15680a901562cfc068843b078a182c13b8073005d02ae2e980a5008205f41568a9b0b7a00bc4f4848f168102a63fa8b0c814f0ab458680a701522cfca508025168102a659e8b0d055a124c053c2d31535029658682ad15be212c54d40a38b7a0a843099099034214a43c1858525b502861538045008102460be8040803709ac15482e325ee0d52007c00f29610046020914b054e0104157801b01220a5c0d582950442166c977809b008e0044092808700da0e6c0f688070431006e05080470136010401c80a3059e0a64139834f003616fc9a440a3856e0b92050c0470136010401c80a109fe028c5da8abd15f253745d640a3856e2bbc9f38a86814327bc15b8a228137287c0204095850a0e0a02ec05d0081024e5868b11162e03f4591403b943e00ea048c0f50081023e29b84cb0031022e5438ae715e208444824085a9920b9201bc2cd008100d62a880348043154401b40158aa20082008c011002900c60188014808b011400a4017802e0052000c0010029020e0b28014805f00bc00a4007800e005203ec93f002901ee2a890cc80eb54bc00a40738aa20782038c655002901ae2a8837080cf4f7c00a4065a9fa0052031c5510e19017ea9c801480bb44dc00a405ba8ee005202cc6690029015e2a6801480a3152c00a404f8cc20052026c57b0029011e0d38034807300ec01c82a7008900ee07a8039057e4fdc15394830022087c2cd85a304420a1c091819700da0e6c0f6807910a20f2c0a04039854e074415f80f5052e067401a801514ea0aa45338a6d0a36089c52b40378a0e13e486990e30776503201ac041007200da015c519027900a629f813a804f452c0204015806a010401d849b002a0c2c196809f0b6a011c1708027005228245728b132a5a296a014c30b013e16d4170802b0052275c5218a7b14962f4c0c64029808e0c2c5798029232a1dec8578d491649009e16680268093043c08d801c807700ec027804917760c2c55b804d21322872026c04d0055013e01d809f0082452c015830b008e2eec55b8b25253e1724026c77b20fa55e45b34049813e17245ef8b06807700d401d8bbb0876170c8dd846f008e00ac18590a116cd00ee01a8041177610ec01d83c5156e00ac224830b164a212c57990e3060d00ee01d8a1f14dd00ee0238ab717760c2c2de914b0a8e2bcc2ea82b723860a9450e4035806a010201bc387059a186c02780f511f6287c9fb82a7052e166c2d781ab00f2513c0e3838911f900d6015844906162df41e08035168e11c401d8bbb091e42c433d8785230616f401b403b861600ac01a8b4708e22df41e08449043642c433d8785061600ac238918300120c3201acb7d174e00d401d8b2500922adc0d98a1c8093011c185929f156d00ee5d3802b07820c2c308804f15e6287455b8847256500d65be802b1776123c01a8a1d01ea2e9c242830b057e287c9fb914b164e29bc2cd820d156e2bcc15b9205054a216201acbbb0ba60c2c5d384a700560f040238b250a0a2ada015c041006a2e5c015809f007608dc185884508f603dca8d8bbb0ab207ac5b3848b0a8a08d201acb9703a200d41858527132e00ac5cb809f007608dc076884516a900d601a8b97232641dc18585210056027c01d810709322cb41198a82806b0c2c29089ba805700d40e8802a806b010401580f700520024a8d848b164a2eec01d8051061500a6014830a805700ac01a830a805726a40048ba1005626a458e8a1f14d200ec1858aaf0b7a))) (q (q (ReplayFast.packedGroup 6 0x12da00cc8f9000d003e00180070a42003c3a98a22801f0a8400385210012129c2e991990a0a1dec1e094ce8013000c00c8021034209fc00d836f0422001c2df8009001e0f1c23d85c304561ac436b8781037a4754958806901d603a409090770f6602b400f837304390086001801904fe006c1b780070b7e003c1358a232afa27ba00dc003001e009400c827f06de2a1c55e8aa713c20b7c55040098006003c00c827f115e000c0078009003209fc10a82a3000e14940218440801f000c010801b005e027c012800f05a20af413580230f1e44441554023800e1c84a4582d4801f000c010801904fe006c017836f000e148422084b5000e148400c827f003600bc1b784410ef641f402092730916003c8a98b648043000c00c827f003600bc1b78007013e009455e82e3154e00a455a401b80060064003809100362af417189e10a7254640208349048d006e0018007013e1334141801900361e9c135401b80060064108827f06de001c04f84cd0b6e14640128617094e110420787811446283439581750b920ffc2f64019803211ec1e3801a8033000c01081d11656001c00c80090a42027c245836f08262c42010c1d10042556c02040218082008402c8001048e49cc2f8806500e2122c26283ab01250086001801915b62cac2ea8007059616ec020927306de122c4f44019804e0064548401d805a007a00dd2710081006600c8007004e0b2c2dd809f04720dbc2fc947313ed006601382cb000e00bc00ac9f721321e0c65e84bf1645001e00a801901220054013801d1636010400a8027000e0d5400c802f0a36006c2de836f232a1dec83e94af162e09dc16280d10daa1f742d7816f00462c8a00ec01d002a001c00d8355003200bc02082c50a7209dc01080d10daa1f742d7816f0046286c5b287ff06a2028a011c0150032001c2f080228043001c1aa8015003200bc28d801b0b7a009c1b791950ef641f4a578211215e1e0c29c8a0d16f606848ea845503cd0076001800706aa005400c802f0a36006c27b85bd004e0dbc8ca877b215e41f45338a13058647545ca804101d6454c245814301a2215a00dc0410032005400d817d1559006e1aa8015003200bc003851b004e2a444f081a1156a089c550400780062af400180150032009c5958041000e000c1aa8015004e2cac00c802f00362e749d88781042216f43088b83078250745da401b802a024400cc003175a286400a802716422acc1088355013e16d4020861121320e8c3c0877b20fa2e949019153091611449398b92802b000c1aa8015013e17cc5d68011013629ac50c8547045a2aca00bcb6d176a17640c4400b802e006429485d50c2216f4152800b16f629845ab819f02e219e40e9920706a22c5c0438b728017000c02c800b14ae2d940ee83c116ba091c432400b841e13cca81878f0d8208c4133800b054e203c5254019879a28da00bca1b140e27541d48a0c802b000c5778015175a2acc1aa80a110962c8200ac003002a2eb4559835509fe06d49d7401580062eb400882b31641004e00182d105960dbc03540098006027c0e88358800b0c1417282e306b60d5415e80050baa129c2df83c10b1a13c44e44007896603fa002c35d000700dc001805b000e017400b8075093e000c0288001009e0ec43d18005076a4dd402f40058006013c000804c8007010400480030932027c01a835f093601bc00980050a360c3422087830f021ce400a8a1b156a103c5d240158a6e132c12284011542084458840058b9a0d7c13582cb05c60b5415583050a3e068410885b9095214dc1a880468007000c020893300120b340378005028a04540868111013e00541f991d721c60edc8718018800b006c8eb85a10b260b740028041000624cc004806f006a211401e801506be027c18982d70132488c936801f006611bc0619083061a1e041ba8013011603345b2401b800a4d5c9978041001201bc04f8019833602744528b590026006c00c85cd08821e0439585ed011237842028dd0802b04540ca400580820b340018933001201bc01a85e30e0e0b8427c8535013e0edc1e28077003e00cc841830d0f061e0439c872b12122c8c50d8ba511f22ad2001c06f00a600dc001806f000a244c002800300de2fb2002c65f013e000c002806f002a37fc00e80811e25007617b930101c9005632f939d090a0d8400a80410932126c323800300de012c0a4869b0e3e007403f8e2d08e60d4c037865f0a3611043bd83ab013e023c9ce861b039a06741478b64803b00d41af809f05560c1415e82e3059611d41e085cd2a8216e4108875e802b197c00e800300de010407b809f028e00140248659002a1214010819b158a01f4817902b203e101400940158cbe0074037804101ee027c0758035003e00cc9ce851d210616d400a87830f02004c3a2872b01a644cc5ca404981d601bc01a85930b4217942f183850132004c23784850d5e007c019831301a616d41ba8b5c8007000c32f800500de0104099812b013e015400983c90092475c9ab40498f12164c42080490d5d004e5ab82bd00262dea02ac00500de178c1e78014800701bc0018055024a047c24283eb003e4e746e1405580de000c794801d0c8e186c9979239090a048c05b807b011a4052001c061024a48e432f801d0c8e0104383806100de186c092932f0246) (ReplayFast.packedGroup 4 0x9c15382bf01ea4fdc0188103050e4bbc2cd819700da01e40e581ed1b7e04fa008c0130002001400382cb004e004404d82a70552010415f80f527ee0b8c135828705f20a5c453815d02a63da403c8e08802700140098a910596005400340138006001c013801101360a9c0208039057e03d414b819d002e07fc0098af90dc62ed2009c09b008200e400b81ff0026004400393e700562ad200bc0030136010401c8027000e288c4f78a1b098e23d2009c041000e026c01c802705ca0b8c13585bf02ba4d2416a400f800600245ce80051636026c5338547004e2bac2ea8011000e0c1429085bb142652f45564005800600240078005060a2e744258aac800b000c003800505a216ec0078213002e288a002c005000e16ec007866310962782002c00f0466027c11b827f000a016429c8012800b003c119809f05c6170c159823704fe0024003826b06de00fc2ef8004801f003c001800700120c14168826b0342149416a82270555003e007801900122ab413f800706de27840d08aa106a215142c7401980062af2007c00f0036007c00c89ee803f0084161801e80430a8400391990a420dac0d989d4803f0a84003919903660a840048a13000e46643bd907d0082007c04f83a7140d007e01782770bc228341e280d1087601cc215401b8006)) (q (ReplayFast.packedGroup 2 0x2a004c013001e00bc0028a91116a016402080110002002400380570592019c041829d13ee099c362877f098a017c12a400f800a003c548809b0029003e04f804100220014003800f007627dc84c8783197a08e4905400f8006027c00380110a42003c00281bf002a2cac2a3836f28b64bea00ac0410026) (q (ReplayFast.packedGroup 1 0x3c00082a700890006001800f000a2cac0048a4b0a8e00740018013005e21c40028a4b15b62a44595805900220004003848513ee057400680650382) (ReplayFast.packedGroup 0 0x130082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30376 : (runProg 6 (evenMask 217) (s30376,get4 s30376 0) p30376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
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
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h15 h48 h64 h78 h80 h86 h90 h96 h103 h106 h112 h114 h115
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u3 := (R u8 (R u4 Z144 4) 8)
  have u2 := (R u8 (R u4 Z148 4) 8)
  have u12 := (R u8 (R u4 Z152 4) 8)
  have u20 := (R u8 (R u4 Z153 4) 8)
  have u36 := (R u8 (R u4 Z154 4) 8)
  have u72 := (R u8 Z334 8)
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30376 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4196,Z7695,(R u1 Z15 1)⟩,⟨(R u8 Z1192 8),(R Z5114 u86 86),(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨Z2191,Z6002,Z2191,Z2191⟩,⟨Z3097,(R Z6937 u80 80),Z3097,Z3097⟩⟩,⟨⟨(R u8 (R u4 Z340 4) 8),(R (R Z4394 u48 48) u112 112),(R u8 (R u4 Z340 4) 8),(R u8 (R u4 Z340 4) 8)⟩,⟨Z1450,Z5309,Z1450,Z1450⟩,⟨(R u78 Z2384 78),(R Z6302 u80 80),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3413,(R Z7117 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4670 u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 (R Z1658 u80 80) 96),(R Z5501 u115 115),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u117 Z2741 117),(R Z6530 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3684,(R Z7405 u80 80),Z3684,Z3684⟩⟩,⟨⟨(R Z967 u115 115),(R (R Z4960 u15 15) u114 114),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1963,(R (R Z5800 u48 48) u112 112),Z1963,Z1963⟩,⟨(R u57 Z2917 57),Z6721,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3876,Z7525,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4242,Z7755,(R u65 Z32 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5176 u48 48) u86 86) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,Z6062,Z2228,Z2228⟩,⟨Z3158,Z6982,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4488 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1507,(R (R (R (R Z5366 u48 48) u90 90) u103 103) u112 112),Z1507,Z1507⟩,⟨(R Z2450 u112 112),Z6351,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3493,(R Z7172 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4706 u115 115),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R Z1761 u114 114),(R (R (R Z5566 u48 48) u112 112) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2758 53),Z6562,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3749,(R Z7437 u80 80),Z3749,Z3749⟩⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z5022 u15 15) u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1988,Z5834,Z1988,Z1988⟩,⟨(R u121 Z2937 121),Z6795,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R (R Z4060 u15 15) u90 90),(R Z7577 u64 64),(R (R Z4060 u15 15) u90 90),(R (R Z4060 u15 15) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4290 u90 90) u114 114),(R Z7796 u64 64),(R u68 Z166 68)⟩,⟨Z1358,(R (R Z5215 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2278,Z6134,Z2278,Z2278⟩,⟨Z3242,Z7024,Z3242,Z3242⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z4538 u103 103),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u96 Z1583 96),(R (R Z5404 u90 90) u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2635,Z6406,Z2635,Z2635⟩,⟨Z3566,(R Z7237 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R Z753 u80 80),(R (R Z4912 u15 15) u86 86),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u68 Z1862 68),(R (R Z5680 u48 48) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2818 53),Z6618,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3797,(R Z7459 u80 80),Z3797,Z3797⟩⟩,⟨⟨Z1130,(R (R Z5046 u15 15) u114 114),Z1130,Z1130⟩,⟨(R u57 Z2095 57),(R (R Z5852 u48 48) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2973 121),(R Z6838 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩,⟨(R Z4108 u15 15),(R Z7604 u64 64),(R Z4108 u15 15),(R Z4108 u15 15)⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4342 u48 48) u112 112),(R Z7839 u64 64),(R u65 Z214 65)⟩,⟨Z1391,(R (R Z5278 u48 48) u112 112),Z1391,Z1391⟩,⟨Z2325,Z6202,Z2325,Z2325⟩,⟨(R u96 Z3299 96),(R Z7071 u80 80),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4622 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1599,Z5450,Z1599,Z1599⟩,⟨(R Z2718 u114 114),Z6469,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3609,(R Z7301 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R (R Z887 u2 2) u20 20),(R Z4933 u15 15),(R (R Z887 u2 2) u20 20),(R (R Z887 u2 2) u20 20)⟩,⟨Z1924,(R Z5730 u103 103),Z1924,Z1924⟩,⟨Z2894,(R Z6670 u64 64),Z2894,Z2894⟩,⟨Z3835,Z7494,Z3835,Z3835⟩⟩,⟨⟨Z1165,(R (R (R (R Z5081 u48 48) u86 86) u90 90) u112 112),Z1165,Z1165⟩,⟨(R u106 Z2174 106),Z5871,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z3029 121),Z6881,(R u121 Z3029 121),(R u121 Z3029 121)⟩,⟨(R (R Z4148 u86 86) u103 103),(R Z7666 u64 64),(R (R Z4148 u86 86) u103 103),(R (R Z4148 u86 86) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4210 u103 103),(R Z7717 u64 64),(R u65 Z20 65)⟩,⟨(R u96 Z1226 96),(R (R Z5144 u86 86) u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2196,Z6020,Z2196,Z2196⟩,⟨Z3101,Z6950,Z3101,Z3101⟩⟩,⟨⟨(R u8 (R u4 Z347 4) 8),(R Z4402 u115 115),(R u8 (R u4 Z347 4) 8),(R u8 (R u4 Z347 4) 8)⟩,⟨Z1471,(R (R Z5322 u90 90) u115 115),Z1471,Z1471⟩,⟨(R u78 Z2394 78),(R Z6314 u80 80),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3420,Z7126,Z3420,Z3420⟩⟩,⟨⟨Z651,(R Z4678 u114 114),Z651,Z651⟩,⟨(R u65 Z1689 65),Z5507,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2745 117),Z6537,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3722,(R Z7412 u80 80),Z3722,Z3722⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4972 u15 15) u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1968,(R Z5806 u114 114),Z1968,Z1968⟩,⟨(R u57 Z2922 57),Z6736,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3880,Z7529,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4250,Z7760,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1300,(R (R Z5186 u86 86) u115 115),Z1300,Z1300⟩,⟨Z2238,Z6078,Z2238,Z2238⟩,⟨Z3183,Z6992,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z431 65),Z4504,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1530 96),(R Z5388 u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6362,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3501,(R Z7191 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4718,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R (R Z1789 u3 3) u36 36),(R (R Z5570 u48 48) u112 112),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R u53 Z2762 53),Z6570,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3776,(R Z7444 u80 80),Z3776,Z3776⟩⟩,⟨⟨(R u117 Z1067 117),(R Z5032 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2003,(R (R (R Z5840 u48 48) u112 112) u114 114),Z2003,Z2003⟩,⟨(R u121 Z2941 121),(R Z6805 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R Z4068 u15 15),Z7582,(R Z4068 u15 15),(R Z4068 u15 15)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4300 u90 90),Z7812,(R u68 Z173 68)⟩,⟨Z1369,(R Z5224 u103 103),Z1369,Z1369⟩,⟨Z2295,Z6146,Z2295,Z2295⟩,⟨Z3246,(R Z7033 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z526,(R Z4548 u103 103),Z526,Z526⟩,⟨(R u96 Z1587 96),(R (R Z5408 u90 90) u115 115),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2668,Z6418,Z2668,Z2668⟩,⟨Z3575,Z7248,Z3575,Z3575⟩⟩,⟨⟨(R (R (R (R (R Z781 u12 12) u14 14) u15 15) u32 32) u48 48),(R (R Z4919 u15 15) u86 86),(R (R (R (R (R Z781 u12 12) u14 14) u15 15) u32 32) u48 48),(R (R (R (R (R Z781 u12 12) u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1871,(R (R Z5690 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u53 Z2822 53),(R Z6628 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3803,(R Z7475 u80 80),Z3803,Z3803⟩⟩,⟨⟨Z1137,(R (R Z5050 u15 15) u115 115),Z1137,Z1137⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5858 u114 114),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3000 57),Z6853,(R u57 Z3000 57),(R u57 Z3000 57)⟩,⟨(R Z4116 u15 15),(R Z7626 u64 64),(R Z4116 u15 15),(R Z4116 u15 15)⟩⟩⟩,⟨⟨⟨Z228,(R Z4352 u115 115),(R Z7847 u64 64),Z228⟩,⟨Z1398,Z5288,Z1398,Z1398⟩,⟨Z2345,Z6222,Z2345,Z2345⟩,⟨(R u96 Z3308 96),(R Z7076 u80 80),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R Z595 u80 80),Z4636,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u96 Z1636 96),(R Z5475 u114 114),(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨(R u53 Z2724 53),Z6486,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3633,(R Z7331 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z4938 u15 15) u90 90),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1931,(R (R (R Z5735 u48 48) u103 103) u112 112),Z1931,Z1931⟩,⟨Z2901,(R Z6686 u64 64),Z2901,Z2901⟩,⟨Z3841,Z7503,Z3841,Z3841⟩⟩,⟨⟨Z1172,(R (R Z5087 u86 86) u90 90),Z1172,Z1172⟩,⟨(R u106 Z2178 106),Z5958,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3052,Z6895,Z3052,Z3052⟩,⟨(R (R Z4166 u86 86) u114 114),Z7676,(R (R Z4166 u86 86) u114 114),(R (R Z4166 u86 86) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4226 u48 48) u112 112),(R Z7731 u64 64),(R u65 Z24 65)⟩,⟨(R u57 Z1242 57),(R Z5164 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2215,Z6030,Z2215,Z2215⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6961,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z387,Z4410,Z387,Z387⟩,⟨Z1490,(R (R (R Z5333 u48 48) u90 90) u112 112),Z1490,Z1490⟩,⟨Z2415,(R Z6330 u80 80),Z2415,Z2415⟩,⟨Z3427,Z7134,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z686 78),(R Z4688 u114 114),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1706,(R (R (R Z5535 u48 48) u103 103) u112 112),Z1706,Z1706⟩,⟨(R u117 Z2750 117),Z6545,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3729,(R Z7423 u80 80),Z3729,Z3729⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4977 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1973,Z5811,Z1973,Z1973⟩,⟨(R u57 Z2929 57),(R Z6783 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3884,Z7540,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4258 u90 90),(R Z7767 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1310,(R Z5191 u86 86),Z1310,Z1310⟩,⟨Z2242,(R Z6100 u64 64),Z2242,Z2242⟩,⟨Z3208,(R Z7000 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R (R (R (R Z462 u2 2) u12 12) u14 14) u42 42),(R Z4520 u103 103),(R (R (R (R Z462 u2 2) u12 12) u14 14) u42 42),(R (R (R (R Z462 u2 2) u12 12) u14 14) u42 42)⟩,⟨Z1564,(R Z5395 u90 90),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6377,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3530,(R Z7196 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z745,Z4728,Z745,Z745⟩,⟨(R (R Z1817 u103 103) u115 115),(R Z5576 u114 114),(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,⟨(R u117 Z2787 117),Z6582,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3783,(R Z7448 u80 80),Z3783,Z3783⟩⟩,⟨⟨Z1087,(R (R (R Z5038 u15 15) u48 48) u112 112),Z1087,Z1087⟩,⟨(R u8 Z2046 8),(R (R (R Z5844 u48 48) u112 112) u115 115),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u121 Z2945 121),Z6818,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R Z4092 u15 15),Z7589,(R Z4092 u15 15),(R Z4092 u15 15)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4312 u90 90),(R Z7822 u64 64),(R u1 Z180 1)⟩,⟨Z1375,Z5234,Z1375,Z1375⟩,⟨Z2308,Z6170,Z2308,Z2308⟩,⟨Z3258,Z7040,Z3258,Z3258⟩⟩,⟨⟨Z538,(R (R Z4594 u48 48) u112 112),Z538,Z538⟩,⟨Z1591,(R Z5412 u90 90),Z1591,Z1591⟩,⟨(R (R Z2690 u20 20) u36 36),Z6430,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3586,Z7254,Z3586,Z3586⟩⟩,⟨⟨(R u65 Z845 65),(R Z4923 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1885 53),(R Z5694 u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2859,Z6646,Z2859,Z2859⟩,⟨Z3809,(R (R Z7482 u64 64) u80 80),Z3809,Z3809⟩⟩,⟨⟨Z1151,(R Z5059 u86 86),Z1151,Z1151⟩,⟨(R u121 Z2126 121),(R Z5862 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3010 57),Z6867,(R u57 Z3010 57),(R u57 Z3010 57)⟩,⟨(R Z4124 u86 86),Z7633,(R Z4124 u86 86),(R Z4124 u86 86)⟩⟩⟩,⟨⟨⟨(R u8 Z291 8),Z4362,(R Z7852 u64 64),(R u8 Z291 8)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R Z5295 u48 48) u112 112),(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨Z2356,Z6238,Z2356,Z2356⟩,⟨Z3323,Z7086,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z626 78),(R (R (R Z4654 u48 48) u112 112) u115 115),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u96 Z1643 96),(R (R (R Z5489 u48 48) u112 112) u115 115),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u53 Z2729 53),Z6494,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3642,Z7359,Z3642,Z3642⟩⟩,⟨⟨Z935,(R (R (R (R Z4945 u15 15) u48 48) u90 90) u112 112),Z935,Z935⟩,⟨Z1939,(R (R Z5742 u103 103) u114 114),Z1939,Z1939⟩,⟨Z2905,Z6702,Z2905,Z2905⟩,⟨Z3860,(R Z7511 u64 64),Z3860,Z3860⟩⟩,⟨⟨Z1177,(R Z5101 u86 86),Z1177,Z1177⟩,⟨(R u106 Z2183 106),Z5974,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z3075 u64 64),Z6911,(R Z3075 u64 64),(R Z3075 u64 64)⟩,⟨(R Z4176 u86 86),(R Z7686 u64 64),(R Z4176 u86 86),(R Z4176 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4234 u115 115),(R Z7740 u64 64),(R u65 Z28 65)⟩,⟨(R u121 Z1274 121),(R (R (R (R Z5172 u48 48) u86 86) u112 112) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2221,Z6050,Z2221,Z2221⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6972,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4418,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1498,(R Z5339 u90 90),Z1498,Z1498⟩,⟨Z2443,(R Z6342 u80 80),Z2443,Z2443⟩,⟨Z3469,Z7146,Z3469,Z3469⟩⟩,⟨⟨(R u78 Z696 78),(R Z4696 u115 115),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R (R Z1738 u2 2) u36 36) u42 42),Z5556,(R (R (R Z1738 u2 2) u36 36) u42 42),(R (R (R Z1738 u2 2) u36 36) u42 42)⟩,⟨(R u53 Z2754 53),Z6557,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3737,(R Z7432 u80 80),Z3737,Z3737⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5000 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1981,(R (R Z5820 u48 48) u112 112),Z1981,Z1981⟩,⟨(R u121 Z2933 121),(R Z6791 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R (R Z4052 u15 15) u86 86),Z7561,(R (R Z4052 u15 15) u86 86),(R (R Z4052 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4272 u90 90) u103 103),(R Z7786 u64 64),(R u68 Z161 68)⟩,⟨Z1343,(R Z5206 u90 90),Z1343,Z1343⟩,⟨(R u106 Z2270 106),Z6122,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3233 u64 64),(R Z7015 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z4530 u103 103) u114 114),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R (R Z5400 u48 48) u90 90) u112 112),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2582,Z6394,Z2582,Z2582⟩,⟨Z3538,Z7217,Z3538,Z3538⟩⟩,⟨⟨Z749,(R (R (R Z4905 u15 15) u86 86) u90 90),Z749,Z749⟩,⟨(R u68 Z1854 68),Z5585,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2808 53),Z6602,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3789,(R (R Z7452 u64 64) u80 80),Z3789,Z3789⟩⟩,⟨⟨Z1098,(R (R (R Z5042 u15 15) u114 114) u115 115),Z1098,Z1098⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R Z5848 u48 48) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨(R u57 Z2950 57),(R Z6828 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨(R (R Z4100 u15 15) u114 114),(R Z7596 u64 64),(R (R Z4100 u15 15) u114 114),(R (R Z4100 u15 15) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4326 u103 103),(R Z7831 u64 64),(R u65 Z207 65)⟩,⟨Z1387,(R (R Z5263 u103 103) u115 115),Z1387,Z1387⟩,⟨Z2318,Z6186,Z2318,Z2318⟩,⟨Z3263,Z7062,Z3263,Z3263⟩⟩,⟨⟨Z544,Z4608,Z544,Z544⟩,⟨Z1595,(R Z5417 u90 90),Z1595,Z1595⟩,⟨(R (R Z2714 u114 114) u115 115),Z6453,(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩,⟨Z3594,(R Z7277 u64 64),Z3594,Z3594⟩⟩,⟨⟨Z859,(R Z4929 u15 15),Z859,Z859⟩,⟨(R u117 Z1907 117),(R (R Z5719 u103 103) u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2883 u64 64),Z6658,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3828,(R (R Z7488 u64 64) u80 80),Z3828,Z3828⟩⟩,⟨⟨Z1158,(R Z5072 u86 86),Z1158,Z1158⟩,⟨(R u106 Z2166 106),(R Z5866 u115 115),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3014 57),(R Z6873 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩,⟨(R Z4132 u86 86),Z7649,(R Z4132 u86 86),(R Z4132 u86 86)⟩⟩⟩,⟨⟨⟨(R (R Z330 u72 72) u103 103),Z4374,(R (R Z330 u72 72) u103 103),(R (R Z330 u72 72) u103 103)⟩,⟨(R u96 Z1438 96),(R Z5302 u114 114),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 Z2380 106),Z6270,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3335,Z7096,Z3335,Z3335⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4662 u48 48) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 (R Z1653 u80 80) 96),(R (R Z5493 u48 48) u112 112),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u117 Z2737 117),Z6509,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3675,(R Z7398 u80 80),Z3675,Z3675⟩⟩,⟨⟨Z944,(R Z4952 u15 15),Z944,Z944⟩,⟨Z1952,(R (R (R Z5796 u48 48) u112 112) u114 114),Z1952,Z1952⟩,⟨Z2909,(R Z6710 u64 64),Z2909,Z2909⟩,⟨Z3868,Z7516,Z3868,Z3868⟩⟩,⟨⟨Z1181,(R (R Z5109 u86 86) u114 114),Z1181,Z1181⟩,⟨(R u106 Z2187 106),Z5989,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3093,(R Z6932 u80 80),Z3093,Z3093⟩,⟨(R Z4186 u86 86),Z7690,(R Z4186 u86 86),(R Z4186 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4198,(R Z7696 u64 64),(R u1 Z16 1)⟩,⟨(R u8 Z1198 8),(R (R (R Z5131 u48 48) u86 86) u112 112),(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨Z2193,Z6006,Z2193,Z2193⟩,⟨Z3098,(R Z6940 u80 80),Z3098,Z3098⟩⟩,⟨⟨(R u8 (R u4 Z341 4) 8),(R (R Z4396 u48 48) u112 112),(R u8 (R u4 Z341 4) 8),(R u8 (R u4 Z341 4) 8)⟩,⟨Z1458,Z5311,Z1458,Z1458⟩,⟨(R u106 Z2391 106),(R Z6306 u80 80),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3415,Z7118,Z3415,Z3415⟩⟩,⟨⟨Z637,(R (R Z4672 u48 48) u112 112),Z637,Z637⟩,⟨Z1659,(R Z5502 u115 115),Z1659,Z1659⟩,⟨(R u117 Z2742 117),(R Z6532 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3686,(R Z7407 u80 80),Z3686,Z3686⟩⟩,⟨⟨(R Z968 u115 115),(R Z4965 u15 15),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1964,(R (R Z5801 u48 48) u112 112),Z1964,Z1964⟩,⟨(R u57 Z2918 57),Z6725,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3877,Z7526,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4244,Z7756,(R u65 Z33 65)⟩,⟨(R Z1282 u90 90),(R (R (R Z5177 u48 48) u86 86) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2233,Z6070,Z2233,Z2233⟩,⟨(R Z3179 u64 64),Z6986,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4490 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1509,(R (R Z5371 u90 90) u103 103),Z1509,Z1509⟩,⟨(R (R Z2451 u103 103) u112 112),Z6354,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3495,Z7177,Z3495,Z3495⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4708 u115 115),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1765,(R (R (R Z5567 u48 48) u112 112) u115 115),Z1765,Z1765⟩,⟨(R u53 Z2759 53),(R Z6565 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3756,(R Z7438 u80 80),Z3756,Z3756⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z5023 u15 15) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1990,Z5837,Z1990,Z1990⟩,⟨(R u121 Z2938 121),Z6796,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z4062 u15 15),Z7578,(R Z4062 u15 15),(R Z4062 u15 15)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4294 u90 90) u115 115),(R Z7802 u64 64),(R u68 Z167 68)⟩,⟨Z1363,Z5218,Z1363,Z1363⟩,⟨(R u106 Z2282 106),Z6138,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3243,(R Z7026 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z4540 u103 103),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u96 Z1584 96),(R (R Z5405 u90 90) u114 114),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2639,Z6409,Z2639,Z2639⟩,⟨Z3568,Z7238,Z3568,Z3568⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4913 u15 15) u86 86),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u68 Z1863 68),(R (R (R Z5687 u48 48) u112 112) u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2819 53),Z6620,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3799,(R (R Z7460 u64 64) u80 80),Z3799,Z3799⟩⟩,⟨⟨Z1132,(R (R Z5047 u15 15) u115 115),Z1132,Z1132⟩,⟨(R u57 Z2097 57),(R (R Z5854 u114 114) u115 115),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6839,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,⟨(R Z4110 u15 15),(R Z7617 u64 64),(R Z4110 u15 15),(R Z4110 u15 15)⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4344 u48 48) u112 112),(R Z7841 u64 64),(R u65 Z218 65)⟩,⟨Z1392,(R Z5280 u115 115),Z1392,Z1392⟩,⟨Z2334,Z6206,Z2334,Z2334⟩,⟨Z3301,(R Z7072 u80 80),Z3301,Z3301⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4624 u48 48) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1605,(R (R (R Z5457 u48 48) u103 103) u112 112),Z1605,Z1605⟩,⟨(R u53 Z2721 53),Z6470,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3613,(R Z7305 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R (R Z888 u2 2) u20 20),(R Z4934 u15 15),(R (R Z888 u2 2) u20 20),(R (R Z888 u2 2) u20 20)⟩,⟨Z1925,(R (R (R (R Z5732 u48 48) u103 103) u112 112) u114 114),Z1925,Z1925⟩,⟨Z2895,(R Z6672 u64 64),Z2895,Z2895⟩,⟨Z3837,(R Z7500 u64 64),Z3837,Z3837⟩⟩,⟨⟨Z1166,(R (R (R Z5082 u86 86) u90 90) u114 114),Z1166,Z1166⟩,⟨(R u106 Z2175 106),Z5872,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z3037 121),(R Z6882 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩,⟨(R Z4154 u86 86),(R Z7672 u64 64),(R Z4154 u86 86),(R Z4154 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4212 u103 103),Z7721,(R u65 Z21 65)⟩,⟨(R (R Z1231 u72 72) u86 86),(R (R Z5147 u86 86) u103 103),(R (R Z1231 u72 72) u86 86),(R (R Z1231 u72 72) u86 86)⟩,⟨Z2198,Z6022,Z2198,Z2198⟩,⟨Z3102,Z6953,Z3102,Z3102⟩⟩,⟨⟨(R u8 (R u4 Z351 4) 8),(R Z4404 u115 115),(R u8 (R u4 Z351 4) 8),(R u8 (R u4 Z351 4) 8)⟩,⟨Z1472,(R Z5325 u90 90),Z1472,Z1472⟩,⟨Z2401,(R Z6318 u80 80),Z2401,Z2401⟩,⟨Z3422,Z7128,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z683 78),(R Z4682 u114 114),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1692 65),Z5508,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2747 117),Z6538,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3725,(R Z7414 u80 80),Z3725,Z3725⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4973 u15 15) u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1969,(R Z5807 u115 115),Z1969,Z1969⟩,⟨(R u57 Z2926 57),Z6742,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3881,(R Z7530 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4252,Z7761,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1302,(R Z5188 u86 86),Z1302,Z1302⟩,⟨Z2239,Z6082,Z2239,Z2239⟩,⟨Z3205,Z6995,Z3205,Z3205⟩⟩,⟨⟨Z436,Z4506,Z436,Z436⟩,⟨(R u78 Z1536 78),(R Z5389 u90 90),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6366,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3505,(R Z7192 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z742,Z4722,Z742,Z742⟩,⟨(R Z1813 u103 103),(R (R Z5571 u48 48) u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2763 53),Z6574,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3778,(R Z7445 u80 80),Z3778,Z3778⟩⟩,⟨⟨(R u117 Z1069 117),(R Z5035 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2030,(R (R (R Z5841 u48 48) u112 112) u114 114),Z2030,Z2030⟩,⟨(R u121 Z2942 121),Z6808,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R (R Z4078 u15 15) u103 103),Z7586,(R (R Z4078 u15 15) u103 103),(R (R Z4078 u15 15) u103 103)⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u72 72),(R Z4302 u90 90),(R Z7814 u64 64),(R (R u68 Z174 68) u72 72)⟩,⟨Z1370,(R (R Z5228 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2299,Z6158,Z2299,Z2299⟩,⟨Z3247,(R Z7035 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z529,(R Z4550 u103 103),Z529,Z529⟩,⟨(R u96 Z1588 96),(R (R Z5409 u90 90) u115 115),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2671,Z6422,Z2671,Z2671⟩,⟨Z3577,Z7250,Z3577,Z3577⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4920 u15 15) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1874 53),(R (R Z5691 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2834 117),Z6630,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3805,(R Z7476 u80 80),Z3805,Z3805⟩⟩,⟨⟨Z1141,(R Z5053 u15 15),Z1141,Z1141⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5859 u114 114),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3001 57),(R Z6855 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩,⟨(R Z4118 u15 15),(R Z7629 u64 64),(R Z4118 u15 15),(R Z4118 u15 15)⟩⟩⟩,⟨⟨⟨(R u78 Z263 78),Z4354,(R Z7848 u64 64),(R u78 Z263 78)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z5292 u48 48) u112 112) u114 114),(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨Z2346,Z6226,Z2346,Z2346⟩,⟨(R Z3311 u112 112),(R Z7080 u80 80),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z599,Z4646,Z599,Z599⟩,⟨(R u96 Z1637 96),(R (R Z5481 u48 48) u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u53 Z2725 53),(R Z6490 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3637,(R Z7342 u64 64),Z3637,Z3637⟩⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R Z4940 u15 15) u90 90),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1933,(R (R (R Z5736 u48 48) u103 103) u112 112),Z1933,Z1933⟩,⟨Z2902,(R Z6688 u64 64),Z2902,Z2902⟩,⟨Z3854,Z7506,Z3854,Z3854⟩⟩,⟨⟨Z1174,(R Z5088 u86 86),Z1174,Z1174⟩,⟨(R u106 Z2180 106),Z5962,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3072,Z6899,Z3072,Z3072⟩,⟨(R (R Z4170 u86 86) u115 115),(R Z7677 u64 64),(R (R Z4170 u86 86) u115 115),(R (R Z4170 u86 86) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4228 u48 48) u112 112),Z7733,(R u65 Z25 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5165 u48 48) u86 86) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,Z6034,Z2216,Z2216⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6965,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4412,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1495,(R (R Z5334 u90 90) u114 114),Z1495,Z1495⟩,⟨Z2418,(R Z6334 u80 80),Z2418,Z2418⟩,⟨Z3428,Z7135,Z3428,Z3428⟩⟩,⟨⟨(R u78 Z687 78),(R Z4690 u114 114),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1712,(R Z5538 u103 103),Z1712,Z1712⟩,⟨(R u117 Z2751 117),Z6546,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3732,(R Z7424 u80 80),Z3732,Z3732⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4978 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1974,(R (R (R Z5817 u48 48) u112 112) u114 114),Z1974,Z1974⟩,⟨(R u121 Z2930 121),(R Z6785 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3885,(R Z7551 u64 64),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4260 u90 90),(R Z7775 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1311,(R Z5192 u86 86),Z1311,Z1311⟩,⟨(R (R (R (R Z2264 u12 12) u36 36) u42 42) u48 48),(R Z6110 u80 80),(R (R (R (R Z2264 u12 12) u36 36) u42 42) u48 48),(R (R (R (R Z2264 u12 12) u36 36) u42 42) u48 48)⟩,⟨Z3209,Z7003,Z3209,Z3209⟩⟩,⟨⟨(R (R (R Z464 u2 2) u12 12) u42 42),(R Z4522 u103 103),(R (R (R Z464 u2 2) u12 12) u42 42),(R (R (R Z464 u2 2) u12 12) u42 42)⟩,⟨Z1566,(R (R (R (R Z5397 u48 48) u90 90) u112 112) u114 114),Z1566,Z1566⟩,⟨Z2576,Z6378,Z2576,Z2576⟩,⟨Z3531,(R Z7200 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z746,Z4730,Z746,Z746⟩,⟨(R u68 Z1848 68),Z5582,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2805 u86 86) u114 114),Z6594,(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩,⟨Z3784,(R Z7449 u80 80),Z3784,Z3784⟩⟩,⟨⟨Z1088,(R (R (R Z5039 u15 15) u48 48) u112 112),Z1088,Z1088⟩,⟨Z2068,(R (R (R Z5845 u48 48) u112 112) u115 115),Z2068,Z2068⟩,⟨Z2946,Z6823,Z2946,Z2946⟩,⟨(R (R (R Z4094 u15 15) u48 48) u112 112),Z7590,(R (R (R Z4094 u15 15) u48 48) u112 112),(R (R (R Z4094 u15 15) u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4314,(R Z7826 u64 64),(R u1 Z186 1)⟩,⟨Z1377,(R (R Z5251 u48 48) u112 112),Z1377,Z1377⟩,⟨Z2310,(R Z6174 u80 80),Z2310,Z2310⟩,⟨Z3259,Z7041,Z3259,Z3259⟩⟩,⟨⟨Z540,(R (R Z4596 u48 48) u112 112),Z540,Z540⟩,⟨Z1592,(R Z5413 u90 90),Z1592,Z1592⟩,⟨Z2709,Z6442,Z2709,Z2709⟩,⟨Z3589,(R Z7256 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z849 65),(R Z4925 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1887 53),(R Z5696 u114 114),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2878,(R Z6650 u64 64),Z2878,Z2878⟩,⟨Z3823,(R Z7484 u80 80),Z3823,Z3823⟩⟩,⟨⟨Z1155,(R Z5064 u86 86),Z1155,Z1155⟩,⟨(R u121 Z2128 121),(R Z5863 u115 115),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3011 57),(R Z6868 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩,⟨(R (R Z4126 u86 86) u90 90),Z7635,(R (R Z4126 u86 86) u90 90),(R (R Z4126 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨Z321,Z4364,Z321,Z321⟩,⟨(R u96 Z1425 96),(R (R Z5296 u48 48) u112 112),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6246,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3325,Z7089,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z627 78),(R (R (R Z4656 u48 48) u112 112) u115 115),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u96 Z1645 96),(R (R Z5490 u48 48) u112 112),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u53 Z2731 53),Z6498,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3644,(R Z7369 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R (R Z4946 u15 15) u90 90) u114 114),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1942,(R (R Z5789 u48 48) u112 112),Z1942,Z1942⟩,⟨Z2906,Z6704,Z2906,Z2906⟩,⟨Z3861,Z7512,Z3861,Z3861⟩⟩,⟨⟨Z1178,(R Z5106 u86 86),Z1178,Z1178⟩,⟨(R u106 Z2184 106),Z5978,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z3078 u64 64),(R Z6916 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩,⟨(R Z4178 u86 86),(R Z7687 u64 64),(R Z4178 u86 86),(R Z4178 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4236 u115 115),Z7749,(R u65 Z29 65)⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5173 u48 48) u86 86) u112 112) u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2222,Z6054,Z2222,Z2222⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6976,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4420,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1499,(R (R (R Z5356 u48 48) u90 90) u112 112),Z1499,Z1499⟩,⟨Z2446,(R (R Z6346 u64 64) u80 80),Z2446,Z2446⟩,⟨Z3470,(R Z7157 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z697 78),(R Z4698 u115 115),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u106 Z1740 106),(R (R Z5559 u48 48) u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2755 53),Z6558,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3738,(R (R Z7433 u64 64) u80 80),Z3738,Z3738⟩⟩,⟨⟨Z1018,(R (R (R (R Z5005 u15 15) u48 48) u103 103) u112 112),Z1018,Z1018⟩,⟨Z1982,(R (R Z5821 u48 48) u112 112),Z1982,Z1982⟩,⟨(R u121 Z2934 121),(R (R Z6792 u64 64) u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R Z4054 u15 15),(R Z7565 u64 64),(R Z4054 u15 15),(R Z4054 u15 15)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4282 u90 90),(R Z7790 u64 64),(R u68 Z162 68)⟩,⟨Z1346,(R Z5207 u90 90),Z1346,Z1346⟩,⟨(R u106 Z2271 106),Z6126,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3234 u64 64),Z7018,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z493,(R (R Z4532 u103 103) u114 114),Z493,Z493⟩,⟨(R u96 Z1580 96),(R (R (R Z5401 u48 48) u90 90) u112 112),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2585,(R Z6398 u64 64),Z2585,Z2585⟩,⟨Z3539,Z7221,Z3539,Z3539⟩⟩,⟨⟨Z750,(R (R Z4907 u15 15) u86 86),Z750,Z750⟩,⟨(R u68 Z1857 68),Z5586,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2809 53),Z6606,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3791,(R Z7454 u80 80),Z3791,Z3791⟩⟩,⟨⟨Z1100,(R (R Z5043 u15 15) u114 114),Z1100,Z1100⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R Z5849 u48 48) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨(R u57 Z2951 57),Z6829,(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R (R Z4102 u15 15) u115 115),Z7597,(R (R Z4102 u15 15) u115 115),(R (R Z4102 u15 15) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4328 u103 103),(R Z7832 u64 64),(R u65 Z208 65)⟩,⟨Z1388,(R Z5264 u103 103),Z1388,Z1388⟩,⟨Z2319,Z6190,Z2319,Z2319⟩,⟨(R u96 Z3294 96),(R Z7067 u64 64),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z545,Z4616,Z545,Z545⟩,⟨Z1596,(R (R Z5424 u48 48) u112 112),Z1596,Z1596⟩,⟨(R (R Z2715 u114 114) u115 115),Z6454,(R (R Z2715 u114 114) u115 115),(R (R Z2715 u114 114) u115 115)⟩,⟨Z3595,(R Z7282 u64 64),Z3595,Z3595⟩⟩,⟨⟨Z869,(R (R (R Z4930 u15 15) u48 48) u112 112),Z869,Z869⟩,⟨(R u117 Z1914 117),(R Z5723 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2884 u64 64),Z6662,(R Z2884 u64 64),(R Z2884 u64 64)⟩,⟨Z3829,Z7490,Z3829,Z3829⟩⟩,⟨⟨Z1160,(R (R Z5076 u86 86) u90 90),Z1160,Z1160⟩,⟨(R u106 Z2169 106),(R Z5867 u115 115),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3015 57),(R Z6877 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩,⟨(R Z4134 u86 86),Z7650,(R Z4134 u86 86),(R Z4134 u86 86)⟩⟩⟩,⟨⟨⟨(R (R Z332 u72 72) u103 103),(R Z4378 u103 103),(R (R Z332 u72 72) u103 103),(R (R Z332 u72 72) u103 103)⟩,⟨(R u96 Z1439 96),(R Z5303 u115 115),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6286,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3337,Z7098,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4664 u48 48) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 (R Z1655 u80 80) 96),(R (R Z5494 u114 114) u115 115),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u117 Z2738 117),Z6510,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3680,(R Z7399 u80 80),Z3680,Z3680⟩⟩,⟨⟨Z954,(R (R Z4955 u15 15) u103 103),Z954,Z954⟩,⟨Z1954,(R (R (R Z5797 u48 48) u112 112) u115 115),Z1954,Z1954⟩,⟨Z2910,(R Z6712 u64 64),Z2910,Z2910⟩,⟨Z3873,Z7520,Z3873,Z3873⟩⟩,⟨⟨Z1182,(R Z5111 u86 86),Z1182,Z1182⟩,⟨(R u106 Z2188 106),Z5990,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3094,(R Z6934 u80 80),Z3094,Z3094⟩,⟨(R Z4188 u86 86),Z7691,(R Z4188 u86 86),(R Z4188 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4200,Z7699,(R u1 Z17 1)⟩,⟨(R u96 Z1213 96),(R Z5134 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2194,Z6010,Z2194,Z2194⟩,⟨Z3099,(R (R Z6945 u64 64) u80 80),Z3099,Z3099⟩⟩,⟨⟨(R u8 (R u4 Z345 4) 8),(R Z4398 u114 114),(R u8 (R u4 Z345 4) 8),(R u8 (R u4 Z345 4) 8)⟩,⟨Z1469,Z5312,Z1469,Z1469⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6309 u80 80),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3417,Z7119,Z3417,Z3417⟩⟩,⟨⟨Z639,(R (R Z4674 u114 114) u115 115),Z639,Z639⟩,⟨(R u1 Z1663 1),Z5504,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2743 117),Z6533,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3719,(R Z7409 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R Z969 u115 115),(R Z4967 u15 15),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1965,(R (R Z5802 u114 114) u115 115),Z1965,Z1965⟩,⟨(R u57 Z2920 57),(R Z6730 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3878,Z7527,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4246,Z7757,(R u65 Z34 65)⟩,⟨Z1290,(R (R Z5182 u86 86) u114 114),Z1290,Z1290⟩,⟨Z2236,Z6074,Z2236,Z2236⟩,⟨(R Z3180 u64 64),Z6990,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4494 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1518,(R (R Z5372 u90 90) u103 103),Z1518,Z1518⟩,⟨(R (R Z2452 u103 103) u112 112),Z6358,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3498,Z7182,Z3498,Z3498⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4714,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1782,(R (R Z5568 u48 48) u112 112),Z1782,Z1782⟩,⟨(R u53 Z2760 53),(R Z6566 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3763,(R Z7442 u80 80),Z3763,Z3763⟩⟩,⟨⟨(R u117 Z1062 117),(R Z5028 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1995,(R (R (R (R Z5838 u48 48) u112 112) u114 114) u115 115),Z1995,Z1995⟩,⟨(R u121 Z2939 121),Z6800,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R Z4064 u15 15),Z7579,(R Z4064 u15 15),(R Z4064 u15 15)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4296 u90 90) u115 115),Z7805,(R u68 Z171 68)⟩,⟨Z1364,Z5220,Z1364,Z1364⟩,⟨(R u106 Z2284 106),Z6142,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3244,(R Z7030 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R Z4544 u103 103),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R u96 Z1585 96),(R (R Z5406 u90 90) u114 114),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2666,Z6410,Z2666,Z2666⟩,⟨Z3570,Z7242,Z3570,Z3570⟩⟩,⟨⟨(R Z755 u80 80),(R (R (R (R Z4914 u15 15) u48 48) u86 86) u112 112),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u68 Z1864 68),(R (R (R Z5688 u48 48) u112 112) u115 115),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2820 53),Z6622,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3800,(R Z7464 u80 80),Z3800,Z3800⟩⟩,⟨⟨Z1134,(R (R Z5048 u15 15) u115 115),Z1134,Z1134⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5855 u114 114) u115 115),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6847 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,⟨(R Z4112 u15 15),Z7621,(R Z4112 u15 15),(R Z4112 u15 15)⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4346 u114 114),(R Z7842 u64 64),(R u65 Z219 65)⟩,⟨Z1393,Z5283,Z1393,Z1393⟩,⟨Z2342,Z6210,Z2342,Z2342⟩,⟨(R u96 Z3303 96),(R Z7073 u80 80),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4626 u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1633 96),(R Z5460 u103 103),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u53 Z2722 53),Z6471,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3620,Z7310,Z3620,Z3620⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4935 u15 15),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1926,(R (R (R (R Z5733 u48 48) u103 103) u112 112) u115 115),Z1926,Z1926⟩,⟨Z2898,Z6678,Z2898,Z2898⟩,⟨Z3839,Z7501,Z3839,Z3839⟩⟩,⟨⟨Z1167,(R (R Z5084 u86 86) u90 90),Z1167,Z1167⟩,⟨(R u106 Z2176 106),Z5914,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3038 121),(R Z6883 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩,⟨(R Z4158 u86 86),Z7674,(R Z4158 u86 86),(R Z4158 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4220,(R Z7722 u64 64),(R u65 Z22 65)⟩,⟨Z1235,(R (R (R Z5158 u48 48) u86 86) u112 112),Z1235,Z1235⟩,⟨Z2207,(R Z6026 u64 64),Z2207,Z2207⟩,⟨Z3103,Z6957,Z3103,Z3103⟩⟩,⟨⟨(R u8 (R u4 Z352 4) 8),Z4406,(R u8 (R u4 Z352 4) 8),(R u8 (R u4 Z352 4) 8)⟩,⟨Z1473,(R (R Z5329 u90 90) u103 103),Z1473,Z1473⟩,⟨Z2412,(R Z6322 u80 80),Z2412,Z2412⟩,⟨Z3424,Z7131,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z684 78),(R Z4684 u114 114),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1698 65),(R (R Z5525 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2748 117),Z6541,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3726,(R Z7417 u80 80),Z3726,Z3726⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4975 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1971,(R Z5808 u115 115),Z1971,Z1971⟩,⟨(R u57 Z2927 57),(R Z6779 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3882,Z7533,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4254 u90 90),Z7763,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1305,(R Z5189 u86 86),Z1305,Z1305⟩,⟨Z2240,Z6094,Z2240,Z2240⟩,⟨Z3206,Z6997,Z3206,Z3206⟩⟩,⟨⟨Z440,Z4510,Z440,Z440⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R (R Z5390 u48 48) u90 90) u112 112),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6370,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3506,(R Z7193 u80 80),Z3506,Z3506⟩⟩,⟨⟨Z743,Z4724,Z743,Z743⟩,⟨(R (R Z1814 u103 103) u115 115),(R Z5573 u114 114),(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,⟨(R u117 Z2781 117),Z6577,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3780,(R Z7446 u80 80),Z3780,Z3780⟩⟩,⟨⟨(R Z1070 u86 86),(R (R (R (R Z5036 u15 15) u48 48) u112 112) u114 114),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2033,(R (R (R Z5842 u48 48) u112 112) u114 114),Z2033,Z2033⟩,⟨(R u121 Z2943 121),Z6809,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R (R Z4080 u15 15) u103 103),(R Z7587 u64 64),(R (R Z4080 u15 15) u103 103),(R (R Z4080 u15 15) u103 103)⟩⟩⟩,⟨⟨⟨Z175,(R Z4306 u90 90),(R Z7817 u64 64),Z175⟩,⟨Z1372,(R Z5229 u114 114),Z1372,Z1372⟩,⟨Z2302,Z6162,Z2302,Z2302⟩,⟨Z3256,(R Z7036 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z531,(R Z4552 u103 103),Z531,Z531⟩,⟨(R u96 Z1589 96),(R (R Z5410 u90 90) u115 115),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2677,Z6425,Z2677,Z2677⟩,⟨Z3579,Z7251,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4921 u15 15) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1879 53),(R (R Z5692 u48 48) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2836 117),Z6634,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3806,(R Z7477 u80 80),Z3806,Z3806⟩⟩,⟨⟨Z1143,(R Z5055 u15 15),Z1143,Z1143⟩,⟨(R u121 Z2121 121),(R Z5860 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3002 57),Z6860,(R u57 Z3002 57),(R u57 Z3002 57)⟩,⟨(R Z4120 u15 15),(R Z7631 u64 64),(R Z4120 u15 15),(R Z4120 u15 15)⟩⟩⟩,⟨⟨⟨(R (R Z277 u72 72) u86 86),Z4356,Z7849,(R (R Z277 u72 72) u86 86)⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R (R Z5293 u48 48) u112 112) u115 115),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2347,(R Z6232 u64 64),Z2347,Z2347⟩,⟨Z3317,(R (R Z7081 u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z619,(R (R (R Z4650 u48 48) u112 112) u114 114),Z619,Z619⟩,⟨(R u96 Z1639 96),Z5484,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u53 Z2726 53),(R Z6492 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3639,(R Z7352 u64 64),Z3639,Z3639⟩⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z4941 u15 15) u90 90) u103 103),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨Z1935,(R (R (R Z5737 u48 48) u103 103) u112 112),Z1935,Z1935⟩,⟨Z2903,Z6694,Z2903,Z2903⟩,⟨Z3858,Z7509,Z3858,Z3858⟩⟩,⟨⟨Z1175,(R Z5093 u86 86),Z1175,Z1175⟩,⟨(R u106 Z2181 106),Z5966,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z3073 u64 64),(R Z6900 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩,⟨(R (R Z4172 u86 86) u115 115),(R Z7681 u64 64),(R (R Z4172 u86 86) u115 115),(R (R Z4172 u86 86) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4230 u114 114),Z7735,(R u65 Z26 65)⟩,⟨(R u57 Z1253 57),(R Z5168 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2219,(R Z6042 u80 80),Z2219,Z2219⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6969,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4414,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1496,(R Z5336 u90 90),Z1496,Z1496⟩,⟨Z2439,(R Z6336 u80 80),Z2439,Z2439⟩,⟨Z3430,(R Z7136 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z688 78),(R Z4692 u114 114),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u42 42),(R Z5540 u103 103),(R (R (R Z1734 u2 2) u36 36) u42 42),(R (R (R Z1734 u2 2) u36 36) u42 42)⟩,⟨(R u117 Z2752 117),Z6549,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3733,(R Z7428 u80 80),Z3733,Z3733⟩⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z4995 u15 15) u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1975,(R (R (R Z5818 u48 48) u112 112) u115 115),Z1975,Z1975⟩,⟨(R u121 Z2931 121),(R Z6787 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3886,Z7555,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4266 u90 90),(R Z7781 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1313,(R Z5199 u90 90),Z1313,Z1313⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z6114,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨Z3211,Z7007,Z3211,Z3211⟩⟩,⟨⟨(R (R (R (R Z466 u2 2) u12 12) u14 14) u42 42),(R (R (R Z4526 u48 48) u103 103) u112 112),(R (R (R (R Z466 u2 2) u12 12) u14 14) u42 42),(R (R (R (R Z466 u2 2) u12 12) u14 14) u42 42)⟩,⟨Z1568,(R (R (R (R Z5398 u48 48) u90 90) u112 112) u115 115),Z1568,Z1568⟩,⟨Z2579,Z6390,Z2579,Z2579⟩,⟨Z3534,(R (R Z7201 u64 64) u80 80),Z3534,Z3534⟩⟩,⟨⟨Z747,Z4732,Z747,Z747⟩,⟨(R u68 Z1851 68),Z5583,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2806,(R Z6598 u64 64),Z2806,Z2806⟩,⟨Z3786,(R Z7450 u80 80),Z3786,Z3786⟩⟩,⟨⟨Z1090,(R (R (R Z5040 u15 15) u48 48) u112 112),Z1090,Z1090⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z5846 u48 48) u112 112) u115 115),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨(R u57 Z2947 57),Z6826,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R (R Z4096 u15 15) u48 48) u112 112),Z7591,(R (R (R Z4096 u15 15) u48 48) u112 112),(R (R (R Z4096 u15 15) u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4316,Z7827,(R u65 Z202 65)⟩,⟨Z1379,(R Z5259 u103 103),Z1379,Z1379⟩,⟨Z2313,Z6178,Z2313,Z2313⟩,⟨Z3260,Z7042,Z3260,Z3260⟩⟩,⟨⟨Z541,(R Z4598 u114 114),Z541,Z541⟩,⟨Z1593,(R Z5414 u90 90),Z1593,Z1593⟩,⟨Z2710,(R Z6446 u64 64),Z2710,Z2710⟩,⟨Z3591,Z7259,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4926 u15 15) u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1903 117),Z5704,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2880 u64 64),(R Z6652 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3826,(R (R Z7485 u64 64) u80 80),Z3826,Z3826⟩⟩,⟨⟨Z1156,(R (R (R Z5066 u48 48) u86 86) u112 112),Z1156,Z1156⟩,⟨(R u106 Z2163 106),(R Z5864 u115 115),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3012 57),Z6871,(R u57 Z3012 57),(R u57 Z3012 57)⟩,⟨(R (R Z4128 u86 86) u90 90),(R Z7642 u64 64),(R (R Z4128 u86 86) u90 90),(R (R Z4128 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R Z328 u72 72),Z4366,(R Z328 u72 72),(R Z328 u72 72)⟩,⟨(R u96 Z1426 96),(R (R Z5297 u48 48) u112 112),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6253,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3327,Z7093,Z3327,Z3327⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4658 u48 48) u112 112),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u96 Z1647 96),(R (R Z5491 u48 48) u112 112),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u53 Z2732 53),Z6502,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3649,(R Z7387 u64 64),Z3649,Z3649⟩⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R Z4950 u15 15) u90 90),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1945,Z5792,Z1945,Z1945⟩,⟨Z2907,(R Z6706 u64 64),Z2907,Z2907⟩,⟨Z3862,Z7513,Z3862,Z3862⟩⟩,⟨⟨Z1179,(R Z5107 u86 86),Z1179,Z1179⟩,⟨(R u106 Z2185 106),Z5982,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3087,Z6926,Z3087,Z3087⟩,⟨(R Z4182 u86 86),Z7688,(R Z4182 u86 86),(R Z4182 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4238,Z7751,(R u65 Z30 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5174 u48 48) u86 86) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2224,Z6058,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6980,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4470 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1500,(R (R Z5357 u90 90) u114 114),Z1500,Z1500⟩,⟨(R (R Z2448 u103 103) u112 112),(R (R Z6348 u64 64) u80 80),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3471,(R Z7162 u64 64),Z3471,Z3471⟩⟩,⟨⟨(R u78 Z698 78),(R Z4702 u115 115),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u106 Z1743 106),Z5562,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2756 53),Z6560,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3739,(R Z7434 u80 80),Z3739,Z3739⟩⟩,⟨⟨Z1023,(R (R Z5010 u15 15) u103 103),Z1023,Z1023⟩,⟨Z1984,(R (R Z5822 u48 48) u112 112),Z1984,Z1984⟩,⟨(R u121 Z2935 121),Z6793,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R Z4056 u15 15),(R Z7566 u64 64),(R Z4056 u15 15),(R Z4056 u15 15)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4286 u48 48) u90 90) u112 112),(R Z7793 u64 64),(R u68 Z163 68)⟩,⟨Z1347,Z5208,Z1347,Z1347⟩,⟨(R u106 Z2272 106),Z6129,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3235 u64 64),(R Z7021 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z509,(R (R Z4534 u103 103) u115 115),Z509,Z509⟩,⟨(R u96 Z1581 96),(R (R (R Z5402 u48 48) u90 90) u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2623,(R Z6400 u64 64),Z2623,Z2623⟩,⟨Z3540,Z7225,Z3540,Z3540⟩⟩,⟨⟨Z751,(R (R Z4909 u15 15) u86 86),Z751,Z751⟩,⟨(R u68 Z1859 68),(R (R (R Z5656 u48 48) u103 103) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2810 53),Z6610,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3792,(R Z7455 u80 80),Z3792,Z3792⟩⟩,⟨⟨Z1101,(R (R Z5044 u15 15) u114 114),Z1101,Z1101⟩,⟨(R (R Z2082 u72 72) u112 112),(R (R Z5850 u48 48) u112 112),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨(R u57 Z2953 57),Z6831,(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨(R (R Z4104 u15 15) u115 115),Z7599,(R (R Z4104 u15 15) u115 115),(R (R Z4104 u15 15) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4334,Z7837,(R u65 Z212 65)⟩,⟨Z1389,(R Z5267 u103 103),Z1389,Z1389⟩,⟨Z2320,Z6193,Z2320,Z2320⟩,⟨Z3295,(R Z7068 u80 80),Z3295,Z3295⟩⟩,⟨⟨(R u68 Z574 68),Z4618,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1597,Z5429,Z1597,Z1597⟩,⟨(R (R Z2716 u114 114) u115 115),Z6458,(R (R Z2716 u114 114) u115 115),(R (R Z2716 u114 114) u115 115)⟩,⟨Z3596,(R Z7291 u64 64),Z3596,Z3596⟩⟩,⟨⟨Z882,(R (R Z4931 u15 15) u114 114),Z882,Z882⟩,⟨(R u117 Z1917 117),(R (R (R Z5725 u48 48) u103 103) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2885 u64 64),Z6666,(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3830,Z7491,Z3830,Z3830⟩⟩,⟨⟨Z1161,(R (R (R Z5077 u86 86) u90 90) u103 103),Z1161,Z1161⟩,⟨(R u106 Z2171 106),(R Z5868 u115 115),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z3026 121),Z6878,(R u121 Z3026 121),(R u121 Z3026 121)⟩,⟨(R Z4142 u86 86),(R Z7651 u64 64),(R Z4142 u86 86),(R Z4142 u86 86)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z335 4) 8),(R Z4380 u103 103),(R u8 (R u4 Z335 4) 8),(R u8 (R u4 Z335 4) 8)⟩,⟨(R Z1444 u90 90),(R Z5305 u115 115),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2382,(R Z6294 u80 80),Z2382,Z2382⟩,⟨Z3341,Z7107,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4666 u48 48) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 (R Z1656 u80 80) 96),(R Z5498 u114 114),(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R u117 Z2739 117),Z6520,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3682,(R Z7400 u80 80),Z3682,Z3682⟩⟩,⟨⟨Z964,(R Z4958 u15 15),Z964,Z964⟩,⟨Z1957,(R (R Z5798 u48 48) u112 112),Z1957,Z1957⟩,⟨Z2911,(R Z6716 u80 80),Z2911,Z2911⟩,⟨Z3874,(R Z7521 u64 64),Z3874,Z3874⟩⟩,⟨⟨(R u8 Z1185 8),(R Z5112 u86 86),(R u8 Z1185 8),(R u8 Z1185 8)⟩,⟨Z2189,Z5994,Z2189,Z2189⟩,⟨Z3095,(R Z6935 u80 80),Z3095,Z3095⟩,⟨(R Z4190 u90 90),Z7692,(R Z4190 u90 90),(R Z4190 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4206,(R Z7704 u64 64),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u96 Z1217 96),(R (R (R (R Z5141 u48 48) u86 86) u103 103) u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2195,Z6018,Z2195,Z2195⟩,⟨Z3100,Z6946,Z3100,Z3100⟩⟩,⟨⟨(R u8 (R u4 Z346 4) 8),(R Z4400 u114 114),(R u8 (R u4 Z346 4) 8),(R u8 (R u4 Z346 4) 8)⟩,⟨Z1470,(R (R (R Z5320 u48 48) u90 90) u112 112),Z1470,Z1470⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6310 u80 80),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3418,Z7122,Z3418,Z3418⟩⟩,⟨⟨Z641,(R (R Z4676 u114 114) u115 115),Z641,Z641⟩,⟨(R u1 Z1668 1),Z5505,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2744 117),Z6534,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3721,(R (R Z7410 u64 64) u80 80),Z3721,Z3721⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4968 u15 15) u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1966,(R Z5804 u114 114),Z1966,Z1966⟩,⟨(R u57 Z2921 57),(R Z6733 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3879,Z7528,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4248,(R Z7758 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1299,(R (R Z5185 u86 86) u115 115),Z1299,Z1299⟩,⟨Z2237,Z6077,Z2237,Z2237⟩,⟨(R Z3182 u64 64),(R Z6991 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4498,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R (R Z5383 u48 48) u90 90) u112 112),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6361,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3500,(R Z7189 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u78 Z703 78),Z4716,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R Z5569 u48 48) u112 112),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R u53 Z2761 53),(R Z6568 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3775,(R (R Z7443 u64 64) u80 80),Z3775,Z3775⟩⟩,⟨⟨(R u117 Z1064 117),(R (R (R Z5029 u15 15) u48 48) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1998,(R (R (R Z5839 u48 48) u112 112) u114 114),Z1998,Z1998⟩,⟨(R u121 Z2940 121),Z6803,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R Z4066 u15 15),Z7580,(R Z4066 u15 15),(R Z4066 u15 15)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4298 u90 90),(R Z7807 u64 64),(R u68 Z172 68)⟩,⟨Z1367,Z5221,Z1367,Z1367⟩,⟨(R Z2293 u112 112),Z6145,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3245,Z7031,Z3245,Z3245⟩⟩,⟨⟨Z525,(R Z4546 u103 103),Z525,Z525⟩,⟨(R u96 Z1586 96),(R (R Z5407 u90 90) u114 114),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2667,Z6414,Z2667,Z2667⟩,⟨Z3574,(R Z7247 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R Z756 u80 80),(R (R (R Z4916 u15 15) u86 86) u115 115),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1865,(R (R Z5689 u48 48) u112 112),Z1865,Z1865⟩,⟨(R u53 Z2821 53),(R Z6626 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3801,(R (R Z7473 u64 64) u80 80),Z3801,Z3801⟩⟩,⟨⟨Z1135,(R (R Z5049 u15 15) u115 115),Z1135,Z1135⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5856 u114 114) u115 115),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2999,Z6850,Z2999,Z2999⟩,⟨(R Z4114 u15 15),(R Z7622 u64 64),(R Z4114 u15 15),(R Z4114 u15 15)⟩⟩⟩,⟨⟨⟨Z225,(R Z4350 u115 115),Z7843,Z225⟩,⟨Z1394,(R (R Z5285 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2344,Z6214,Z2344,Z2344⟩,⟨(R u96 Z3305 96),(R Z7075 u80 80),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4630 u115 115),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1634 96),(R (R Z5474 u48 48) u112 112),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u53 Z2723 53),Z6478,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3632,(R Z7319 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R Z4936 u15 15),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨Z1929,(R (R (R Z5734 u48 48) u103 103) u112 112),Z1929,Z1929⟩,⟨Z2900,Z6682,Z2900,Z2900⟩,⟨Z3840,Z7502,Z3840,Z3840⟩⟩,⟨⟨Z1169,(R (R Z5086 u86 86) u90 90),Z1169,Z1169⟩,⟨(R u106 Z2177 106),Z5954,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3041 121),(R Z6886 u80 80),(R u121 Z3041 121),(R u121 Z3041 121)⟩,⟨(R (R (R Z4162 u48 48) u86 86) u112 112),Z7675,(R (R (R Z4162 u48 48) u86 86) u112 112),(R (R (R Z4162 u48 48) u86 86) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4222,Z7727,(R u65 Z23 65)⟩,⟨(R u57 Z1239 57),(R (R Z5160 u86 86) u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,(R Z6028 u64 64),Z2210,Z2210⟩,⟨Z3104,(R Z6958 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u8 (R u4 Z353 4) 8),Z4408,(R u8 (R u4 Z353 4) 8),(R u8 (R u4 Z353 4) 8)⟩,⟨Z1485,(R Z5332 u90 90),Z1485,Z1485⟩,⟨Z2413,(R Z6326 u80 80),Z2413,Z2413⟩,⟨Z3425,Z7132,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z685 78),(R Z4686 u114 114),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1700 65),Z5528,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2749 117),Z6542,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3727,(R (R Z7422 u64 64) u80 80),Z3727,Z3727⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4976 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1972,(R Z5809 u115 115),Z1972,Z1972⟩,⟨(R u57 Z2928 57),(R Z6781 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3883,(R Z7538 u64 64),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4256 u90 90),Z7766,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1308,(R Z5190 u86 86),Z1308,Z1308⟩,⟨Z2241,(R Z6098 u64 64),Z2241,Z2241⟩,⟨Z3207,Z6999,Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z461 u2 2) u12 12) u14 14),(R Z4518 u103 103),(R (R (R Z461 u2 2) u12 12) u14 14),(R (R (R Z461 u2 2) u12 12) u14 14)⟩,⟨Z1553,(R Z5393 u90 90),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6374,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3527,(R Z7195 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z744,Z4726,Z744,Z744⟩,⟨(R (R Z1816 u103 103) u115 115),(R Z5575 u114 114),(R (R Z1816 u103 103) u115 115),(R (R Z1816 u103 103) u115 115)⟩,⟨(R u117 Z2782 117),Z6578,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3782,(R Z7447 u80 80),Z3782,Z3782⟩⟩,⟨⟨Z1081,(R (R (R (R Z5037 u15 15) u48 48) u112 112) u115 115),Z1081,Z1081⟩,⟨(R u8 Z2040 8),(R (R (R Z5843 u48 48) u112 112) u115 115),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u121 Z2944 121),Z6812,(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R Z4088 u15 15),Z7588,(R Z4088 u15 15),(R Z4088 u15 15)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4310 u90 90),Z7819,(R u1 Z176 1)⟩,⟨Z1373,Z5233,Z1373,Z1373⟩,⟨Z2304,(R Z6166 u64 64),Z2304,Z2304⟩,⟨Z3257,(R Z7038 u80 80),Z3257,Z3257⟩⟩,⟨⟨Z532,Z4590,Z532,Z532⟩,⟨Z1590,(R (R Z5411 u90 90) u115 115),Z1590,Z1590⟩,⟨(R (R Z2689 u20 20) u36 36),Z6426,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3582,Z7252,Z3582,Z3582⟩⟩,⟨⟨(R u65 Z843 65),(R Z4922 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1883 53),(R (R Z5693 u114 114) u115 115),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2847 117),Z6642,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3808,(R (R Z7478 u64 64) u80 80),Z3808,Z3808⟩⟩,⟨⟨Z1146,(R Z5058 u86 86),Z1146,Z1146⟩,⟨(R u121 Z2123 121),(R Z5861 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3003 57),(R Z6862 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩,⟨(R Z4122 u86 86),(R Z7632 u64 64),(R Z4122 u86 86),(R Z4122 u86 86)⟩⟩⟩,⟨⟨⟨Z281,Z4358,(R Z7851 u64 64),Z281⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R Z5294 u48 48) u112 112),(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨Z2348,(R Z6234 u80 80),Z2348,Z2348⟩,⟨Z3319,Z7083,Z3319,Z3319⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z4652 u48 48) u112 112) u114 114),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1641 96),(R (R (R Z5488 u48 48) u112 112) u114 114),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u53 Z2728 53),Z6493,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3641,Z7354,Z3641,Z3641⟩⟩,⟨⟨Z917,(R (R Z4944 u15 15) u90 90),Z917,Z917⟩,⟨Z1937,(R (R Z5740 u103 103) u114 114),Z1937,Z1937⟩,⟨Z2904,(R Z6698 u64 64),Z2904,Z2904⟩,⟨Z3859,Z7510,Z3859,Z3859⟩⟩,⟨⟨Z1176,(R (R (R Z5095 u48 48) u86 86) u112 112),Z1176,Z1176⟩,⟨(R u106 Z2182 106),(R Z5970 u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3074 u64 64),(R Z6902 u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩,⟨(R Z4174 u86 86),(R Z7684 u64 64),(R Z4174 u86 86),(R Z4174 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4232 u114 114),Z7738,(R u65 Z27 65)⟩,⟨(R u57 Z1254 57),(R Z5170 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2220,Z6046,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4416,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1497,(R Z5338 u90 90),Z1497,Z1497⟩,⟨Z2440,(R Z6338 u80 80),Z2440,Z2440⟩,⟨Z3446,Z7139,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z695 78),(R Z4694 u115 115),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R (R Z1736 u2 2) u36 36) u42 42),(R (R Z5552 u48 48) u112 112),(R (R (R Z1736 u2 2) u36 36) u42 42),(R (R (R Z1736 u2 2) u36 36) u42 42)⟩,⟨Z2753,Z6554,Z2753,Z2753⟩,⟨Z3735,(R Z7431 u80 80),Z3735,Z3735⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4998 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1976,(R (R Z5819 u48 48) u112 112),Z1976,Z1976⟩,⟨(R u121 Z2932 121),(R Z6789 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R (R Z4050 u15 15) u86 86),(R Z7556 u64 64),(R (R Z4050 u15 15) u86 86),(R (R Z4050 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4270 u90 90) u103 103),Z7785,(R u68 Z159 68)⟩,⟨Z1341,(R (R (R Z5201 u48 48) u90 90) u112 112),Z1341,Z1341⟩,⟨(R (R (R (R Z2268 u12 12) u36 36) u42 42) u48 48),Z6118,(R (R (R (R Z2268 u12 12) u36 36) u42 42) u48 48),(R (R (R (R Z2268 u12 12) u36 36) u42 42) u48 48)⟩,⟨(R Z3232 u64 64),(R Z7008 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R (R Z4528 u48 48) u103 103) u112 112),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1571,(R (R (R Z5399 u48 48) u90 90) u112 112),Z1571,Z1571⟩,⟨Z2581,Z6392,Z2581,Z2581⟩,⟨Z3536,Z7205,Z3536,Z3536⟩⟩,⟨⟨Z748,(R (R Z4904 u15 15) u86 86),Z748,Z748⟩,⟨(R u68 Z1853 68),Z5584,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2807 53),(R Z6600 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3787,(R Z7451 u80 80),Z3787,Z3787⟩⟩,⟨⟨Z1093,(R (R (R Z5041 u15 15) u48 48) u112 112),Z1093,Z1093⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5847 u48 48) u112 112),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u57 Z2948 57),Z6827,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R Z4098 u15 15) u114 114),Z7592,(R (R Z4098 u15 15) u114 114),(R (R Z4098 u15 15) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4322,(R Z7829 u64 64),(R u65 Z206 65)⟩,⟨Z1381,(R (R (R Z5261 u48 48) u103 103) u112 112),Z1381,Z1381⟩,⟨Z2316,Z6182,Z2316,Z2316⟩,⟨Z3261,Z7044,Z3261,Z3261⟩⟩,⟨⟨Z543,(R Z4602 u115 115),Z543,Z543⟩,⟨Z1594,(R Z5416 u90 90),Z1594,Z1594⟩,⟨(R (R Z2713 u114 114) u115 115),(R Z6448 u64 64),(R (R Z2713 u114 114) u115 115),(R (R Z2713 u114 114) u115 115)⟩,⟨Z3593,(R Z7264 u64 64),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z854 65),(R Z4928 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1905 117),(R (R (R Z5718 u48 48) u103 103) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2881 u64 64),Z6654,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3827,(R (R Z7487 u64 64) u80 80),Z3827,Z3827⟩⟩,⟨⟨Z1157,(R Z5069 u86 86),Z1157,Z1157⟩,⟨(R u106 Z2164 106),(R Z5865 u115 115),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3013 57),Z6872,(R u57 Z3013 57),(R u57 Z3013 57)⟩,⟨(R Z4130 u86 86),Z7646,(R Z4130 u86 86),(R Z4130 u86 86)⟩⟩⟩,⟨⟨⟨(R (R Z329 u72 72) u103 103),Z4368,(R (R Z329 u72 72) u103 103),(R (R Z329 u72 72) u103 103)⟩,⟨(R u96 Z1427 96),(R (R Z5298 u114 114) u115 115),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u106 Z2379 106),Z6262,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3331,Z7095,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4660 u48 48) u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u96 Z1650 96),(R (R Z5492 u48 48) u112 112),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u53 Z2736 53),Z6506,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3651,(R Z7397 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R (R Z4951 u15 15) u90 90),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1948,Z5794,Z1948,Z1948⟩,⟨Z2908,(R Z6708 u64 64),Z2908,Z2908⟩,⟨Z3866,Z7514,Z3866,Z3866⟩⟩,⟨⟨Z1180,(R (R (R Z5108 u48 48) u86 86) u112 112),Z1180,Z1180⟩,⟨(R u106 Z2186 106),Z5986,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3092,(R Z6931 u64 64),Z3092,Z3092⟩,⟨(R Z4184 u86 86),Z7689,(R Z4184 u86 86),(R Z4184 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4240,Z7752,(R u65 Z31 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5175 u48 48) u86 86) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,Z6061,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6981 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4486 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1505,(R Z5361 u90 90),Z1505,Z1505⟩,⟨(R (R Z2449 u103 103) u112 112),Z6350,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3489,(R Z7171 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4704 u115 115),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u106 Z1749 106),Z5564,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2757 53),Z6561,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3743,(R Z7435 u80 80),Z3743,Z3743⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z5011 u15 15) u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1986,(R (R Z5823 u114 114) u115 115),Z1986,Z1986⟩,⟨(R u121 Z2936 121),Z6794,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R (R Z4058 u15 15) u90 90),Z7569,(R (R Z4058 u15 15) u90 90),(R (R Z4058 u15 15) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4288 u48 48) u90 90) u112 112),(R Z7795 u64 64),(R u68 Z165 68)⟩,⟨Z1349,Z5213,Z1349,Z1349⟩,⟨Z2276,Z6130,Z2276,Z2276⟩,⟨Z3237,Z7023,Z3237,Z3237⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z4536 u103 103) u115 115),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u96 Z1582 96),(R (R (R Z5403 u90 90) u114 114) u115 115),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2634,Z6402,Z2634,Z2634⟩,⟨Z3563,(R Z7226 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R Z752 u80 80),(R (R (R Z4910 u15 15) u86 86) u103 103),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u68 Z1860 68),(R (R Z5673 u48 48) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2817 53),Z6614,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3794,(R Z7458 u80 80),Z3794,Z3794⟩⟩,⟨⟨Z1129,(R (R Z5045 u15 15) u114 114),Z1129,Z1129⟩,⟨Z2083,(R (R Z5851 u48 48) u112 112),Z2083,Z2083⟩,⟨(R u57 Z2955 57),Z6833,(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨(R Z4106 u15 15),Z7603,(R Z4106 u15 15),(R Z4106 u15 15)⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4338,Z7838,(R u65 Z213 65)⟩,⟨Z1390,Z5277,Z1390,Z1390⟩,⟨Z2321,Z6194,Z2321,Z2321⟩,⟨(R u96 Z3297 96),(R Z7070 u80 80),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u68 Z580 68),Z4620,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1598,(R (R Z5447 u48 48) u112 112),Z1598,Z1598⟩,⟨(R Z2717 u115 115),Z6462,(R Z2717 u115 115),(R Z2717 u115 115)⟩,⟨Z3606,(R Z7292 u64 64),Z3606,Z3606⟩⟩,⟨⟨(R (R Z885 u2 2) u20 20),(R (R Z4932 u15 15) u115 115),(R (R Z885 u2 2) u20 20),(R (R Z885 u2 2) u20 20)⟩,⟨(R Z1919 u103 103),(R Z5728 u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2892,Z6667,Z2892,Z2892⟩,⟨Z3833,Z7492,Z3833,Z3833⟩⟩,⟨⟨Z1163,(R (R Z5080 u86 86) u90 90),Z1163,Z1163⟩,⟨(R u106 Z2173 106),Z5870,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3028 121),(R Z6880 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩,⟨(R (R Z4146 u86 86) u103 103),(R Z7659 u64 64),(R (R Z4146 u86 86) u103 103),(R (R Z4146 u86 86) u103 103)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z339 4) 8),Z4388,(R u8 (R u4 Z339 4) 8),(R u8 (R u4 Z339 4) 8)⟩,⟨Z1447,(R Z5306 u115 115),Z1447,Z1447⟩,⟨(R u78 Z2383 78),(R Z6298 u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3412,Z7112,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4668 u48 48) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R Z1657 u80 80) 96),(R Z5500 u115 115),(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R u117 Z2740 117),Z6526,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3683,(R Z7401 u80 80),Z3683,Z3683⟩⟩,⟨⟨(R Z966 u115 115),(R (R (R Z4959 u15 15) u48 48) u112 112),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1961,(R (R Z5799 u48 48) u112 112),Z1961,Z1961⟩,⟨(R u57 Z2914 57),Z6719,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3875,Z7522,Z3875,Z3875⟩⟩,⟨⟨Z1186,(R Z5113 u86 86),Z1186,Z1186⟩,⟨Z2190,Z5998,Z2190,Z2190⟩,⟨Z3096,(R Z6936 u80 80),Z3096,Z3096⟩,⟨Z4194,Z7694,Z4194,Z4194⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30376 ok30376)
