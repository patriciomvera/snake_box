import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s35281 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94561490010117) (lf 90117) (lf 90117)) (node (lf 97318524510351) (lf 9150548926545760272430) (lf 97318524510351) (lf 97318524510351)) (node (lf 1777875) (lf 1022401787874983958) (lf 1777875) (lf 1777875)) (node (lf 13651122103079349665842) (lf 10737909792) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 9887797121270329483268) (lf 136347495350279) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11511025036863824265240) (lf 1035953265466703924) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510321741) (lf 1044959919931719728) (lf 6510321741) (lf 6510321741)) (node (lf 7852630109) (lf 12348522552) (lf 7852630109) (lf 7852630109))) (node (node (lf 1810593) (lf 1144039658738401380) (lf 1810593) (lf 1810593)) (node (lf 56630687899719) (lf 9371909862027747311674) (lf 56630687899719) (lf 56630687899719)) (node (lf 8781695141208057757862) (lf 999895883695128588) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522861)) (node (node (lf 3825541157) (lf 9150548925446248644652) (lf 3825541157) (lf 3825541157)) (node (lf 130306155323533) (lf 9372062999808240975958) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194661) (lf 7305658333195195957270) (lf 7584194661) (lf 7584194661)) (lf 3539291))) (node (node (node (lf 106663500660870) (lf 1144008872412823596) (lf 106663500660870) (lf 106663500660870)) (node (lf 26941189365777) (lf 9150620984139798331438) (lf 26941189365777) (lf 26941189365777)) (node (lf 12618104419557713788950) (lf 1022425977399590938) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9224480056518695862450) (lf 96768029491236) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473615) (lf 1144016568994218042) (lf 3288473615) (lf 3288473615)) (node (lf 1126004372998078634) (lf 1080966172666970166) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401323098192) (lf 2056252) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1148555360443678942) (lf 14496235580) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1319057) (lf 7895990184446622285868) (lf 1319057) (lf 1319057)) (node (lf 7047028807) (lf 9150620990736868098106) (lf 7047028807) (lf 7047028807)) (node (lf 108807751456828358694338600) (lf 7305586271203111387150) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211577)) (node (node (lf 1400875) (lf 9371972904725949218860) (lf 1400875) (lf 1400875)) (node (lf 13624729743) (lf 8486529217773582450784) (lf 13624729743) (lf 13624729743)) (node (lf 1080994217999302828) (lf 972881983183716374) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3457383))) (node (node (node (lf 335889) (lf 9060139060) (lf 335889) (lf 335889)) (node (lf 132503030833297) (lf 102260621656116) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798001593970114710) (lf 15235022880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800679) (lf 7674674288259443916838) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 1144026464598868044) (lf 14027202705) (lf 14027202705)) (node (lf 12819308705) (lf 1144031961552699446) (lf 12819308705) (lf 12819308705)) (node (lf 1013430876934635680) (lf 124809469624400) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293449) (lf 999920076709396548) (lf 3293449) (lf 3293449))) (node (node (lf 88253503491431971867082756) (lf 1116987273641361452) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638143177) (lf 1117004865827717196) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579048063144) (lf 101164599672846) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178821)) (node (node (lf 6862972516324592599178) (lf 1116988373152989230) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750395921) (lf 1022395190134030348) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718383) (lf 8117288053041151606810) (lf 17114718383) (lf 17114718383)) (lf 3391859))) (node (node (node (lf 5033271307) (lf 139646432870407) (lf 5033271307) (lf 5033271307)) (node (lf 11363716797751741530148) (lf 1008923970718318644) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 136903762043081) (lf 124807321796646) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543863466164312) (lf 828759092486406192) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972959257) (lf 126450683035653) (lf 5972959257) (lf 5972959257)) (node (lf 1613893) (lf 1117024657037197366) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 16846225512) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359007) (lf 127557308317776) (lf 3359007) (lf 3359007))) (node (node (lf 56628540203047) (lf 8412553061706957799468) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132727140421) (lf 9372062994310682837068) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958125) (lf 14899331086) (lf 1958125) (lf 1958125)) (lf 3342673)) (node (node (lf 792728653582860428) (lf 8412553062806469427246) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174948497) (lf 1022399588314824718) (lf 16174948497) (lf 16174948497)) (node (lf 132506789224625) (lf 114359544709146) (lf 132506789224625) (lf 132506789224625)) (lf 3416479)))) (node (node (node (node (lf 548871) (lf 963864887317676076) (lf 548871) (lf 548871)) (node (lf 105015240155279) (lf 1080959575597465646) (lf 105015240155279) (lf 105015240155279)) (node (lf 1810649) (lf 1022413882503069718) (lf 1810649) (lf 1810649)) (node (lf 2007251) (lf 12751994912) (lf 2007251) (lf 2007251))) (node (node (lf 13758505101) (lf 963872580610506757) (lf 13758505101) (lf 13758505101)) (node (lf 16644513960) (lf 1080990361923141684) (lf 16644513960) (lf 16644513960)) (node (lf 15101305037) (lf 1044959920468590648) (lf 15101305037) (lf 15101305037)) (node (lf 208914994790460) (lf 114361557975096) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 2214813719) (lf 1144040757645852677) (lf 2214813719) (lf 2214813719)) (node (lf 98531217821732469624815622) (lf 1080966172667232314) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 12751831052) (lf 62129454243941) (lf 62129454243941)) (lf 3457327)) (node (node (lf 7046897705) (lf 1035922479141044268) (lf 7046897705) (lf 7046897705)) (node (lf 8707800064226900869260) (lf 1117015860944044122) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893029) (lf 8560081966206000955414) (lf 893029) (lf 893029)) (lf 3408225))) (node (node (node (lf 1105927) (lf 837765197262700590) (lf 1105927) (lf 1105927)) (node (lf 11215841098488869093392) (lf 9372062977818008420398) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881991) (lf 1022408385615937568) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131061) (lf 11006345252) (lf 8121131061) (lf 8121131061))) (node (node (lf 5435957261) (lf 112159246467148) (lf 5435957261) (lf 5435957261)) (node (lf 9224227823600260169882) (lf 112156226453558) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025212121) (lf 2056382) (lf 123710025212121) (lf 123710025212121)) (node (lf 9408965512754617893054) (lf 15570108476) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1335331) (lf 8855220876281263800364) (lf 1335331) (lf 1335331)) (node (lf 5973352521) (lf 9372062984415078187066) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404873) (lf 855768601125404686) (lf 132506789404873) (lf 132506789404873)) (lf 3359035)) (node (node (lf 3959808043) (lf 9150666019036560490540) (lf 3959808043) (lf 3959808043)) (node (lf 16040648847) (lf 8855473106447699329120) (lf 16040648847) (lf 16040648847)) (node (lf 7584210991) (lf 107762206408726) (lf 7584210991) (lf 7584210991)) (lf 3391851))) (node (node (node (lf 598057) (lf 112155286732807) (lf 598057) (lf 598057)) (node (lf 1466419) (lf 1080966172666970164) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 1022418281489170468) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798647) (lf 990896382766972966) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 1035945571099918422) (lf 1237015) (lf 1237015)) (node (lf 12752191664) (lf 136347495645238) (lf 12752191664) (lf 12752191664)) (node (lf 811043) (lf 124809469689944) (lf 811043) (lf 811043)) (node (lf 3244301) (lf 114362497499206) (lf 3244301) (lf 3244301))) (node (node (lf 125905692565667) (lf 963864884029079596) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107521035) (lf 8855446073854818779212) (lf 6107521035) (lf 6107521035)) (node (lf 9150666052578913616040) (lf 936853185627815950) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342661)) (node (node (lf 33538393350181) (lf 963865983540707374) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396644407632368042000) (lf 1022407284762116108) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129454063665) (lf 91269800181786) (lf 62129454063665) (lf 62129454063665)) (lf 3539315))) (node (node (node (lf 11476770955) (lf 102263641554998) (lf 11476770955) (lf 11476770955)) (node (lf 11437512781245968695334) (lf 1144031961552699444) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 136904298930377) (lf 1022438072832983078) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775456441) (lf 122057602334768) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3959644171) (lf 139647037456474) (lf 3959644171) (lf 3959644171)) (node (lf 11953940559313576148996) (lf 8265060181606887161914) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003056068993060733092) (lf 999881590043754508) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211553) (lf 127557845188696) (lf 3211553) (lf 3211553))) (node (node (lf 127005338427555) (lf 7896125292435443646508) (lf 127005338427555) (lf 127005338427555)) (node (lf 100344827939109294114947140) (lf 1080981565830021206) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941675) (lf 999883789738131478) (lf 1941675) (lf 1941675)) (lf 3473751)) (node (node (lf 1062944631225090188) (lf 9371783754641110941742) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178579089) (lf 1022408384407977998) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919390896) (lf 1044957169676255258) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3539325)))) (node (node (node (node (lf 548883) (lf 1008900880973791237) (lf 548883) (lf 548883)) (node (lf 7010555477762724118670) (lf 8855446057362144362542) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 2007261) (lf 1022431474689376278) (lf 2007261) (lf 2007261)) (node (lf 2023635) (lf 118757993938976) (lf 2023635) (lf 2023635))) (node (node (lf 1171471) (lf 1008908577555300357) (lf 1171471) (lf 1171471)) (node (lf 1414163272303001642) (lf 1144046255204073524) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 17114603743) (lf 124807857881148) (lf 17114603743) (lf 17114603743)) (node (lf 2089087) (lf 127555697705016) (lf 2089087) (lf 2089087))) (node (node (lf 157232310468630) (lf 1117024658043895920) (lf 157232310468630) (lf 157232310468630)) (node (lf 15503777987) (lf 8486511182484352008250) (lf 15503777987) (lf 15503777987)) (node (lf 62129454243881) (lf 999913475881435148) (lf 62129454243881) (lf 62129454243881)) (lf 3309873)) (node (node (lf 15637749927) (lf 8412724198492798189612) (lf 15637749927) (lf 15637749927)) (node (lf 14966989003) (lf 1117018059967332442) (lf 14966989003) (lf 14966989003)) (node (lf 892973) (lf 999900282412793878) (lf 892973) (lf 892973)) (lf 3375461))) (node (node (node (lf 581639) (lf 1008901983103090734) (lf 581639) (lf 581639)) (node (lf 132503030849709) (lf 6040240180) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441649815) (lf 1022424878290599968) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114405) (lf 8117540260117842952228) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731956877) (lf 1026932871938015239) (lf 9731956877) (lf 9731956877)) (node (lf 4094074925) (lf 1117004865827602486) (lf 4094074925) (lf 4094074925)) (node (lf 123710025113761) (lf 1022435875957178438) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326211) (lf 14497071192) (lf 3326211) (lf 3326211))) (node (node (lf 12013838499) (lf 837764092583641132) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 8486466156383682871372) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803301) (lf 855771899660337166) (lf 136905372803301) (lf 136905372803301)) (lf 3506491)) (node (node (lf 11745468587) (lf 837765192095268910) (lf 11745468587) (lf 11745468587)) (node (lf 1071971074081079438) (lf 9372026976508780085344) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175194343) (lf 118757322850326) (lf 16175194343) (lf 16175194343)) (lf 3539307))) (node (node (node (lf 1646727) (lf 123151745187845) (lf 1646727) (lf 1646727)) (node (lf 3691405347) (lf 112156226453556) (lf 3691405347) (lf 3691405347)) (node (lf 12691792317210438467608) (lf 1022435873675477028) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16712130775) (lf 8117504232420335550502) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 1117010364392734806) (lf 5838921751) (lf 5838921751)) (node (lf 12349472928) (lf 1117015860944044086) (lf 12349472928) (lf 12349472928)) (node (lf 1859747) (lf 1044959922884509788) (lf 1859747) (lf 1859747)) (node (lf 3162383) (lf 120959567364166) (lf 3162383) (lf 3162383))) (node (node (lf 125355601207458) (lf 1035922479140749356) (lf 125355601207458) (lf 125355601207458)) (node (lf 1663171) (lf 8855464088253328293964) (lf 1663171) (lf 1663171)) (node (lf 892971) (lf 107761669537806) (lf 892971) (lf 892971)) (lf 3260743)) (node (node (lf 59927477723173) (lf 1035923578652377134) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027432137) (lf 124803965485068) (lf 14027432137) (lf 14027432137)) (node (lf 13577312605488242360368) (lf 990876586591354906) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3424633))) (node (node (node (lf 13624270987) (lf 123154362794038) (lf 13624270987) (lf 13624270987)) (node (lf 1515577) (lf 131948912263220) (lf 1515577) (lf 1515577)) (node (lf 1558296054712647706) (lf 1022418282294476848) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 1121531563521933528) (lf 108863462883376) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12483518602) (lf 1035951068658057312) (lf 12483518602) (lf 12483518602)) (node (lf 125907840311491) (lf 9150503897146556252218) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 84671790792716) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227941)) (node (node (lf 1035923583082487942) (lf 8855355984270085161004) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100344827939107644646129676) (lf 8486511197877514797142) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958059) (lf 8117288050842128351254) (lf 1958059) (lf 1958059)) (lf 3277145)) (node (node (lf 26941189349391) (lf 8412634127599762243630) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728595) (lf 1022425976594284558) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 91270202834976) (lf 958563) (lf 958563)) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 1035922481355735084) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715618958) (lf 8855464071760653877294) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106587207) (lf 1044959918186889238) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056371) (lf 14899478560) (lf 2056371) (lf 2056371))) (node (node (lf 783705509597364358) (lf 1080966174210916410) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1414162721943142426) (lf 102260621656118) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332555800657) (lf 15235530812) (lf 53332555800657) (lf 53332555800657)) (node (lf 25636626542) (lf 1556540) (lf 25636626542) (lf 25636626542))) (node (node (lf 1318945) (lf 783720896652492844) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 8855464078357723643962) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 120955675049996) (lf 62129454227529) (lf 62129454227529)) (lf 3408183)) (node (node (lf 12416589993) (lf 9371954890327439704108) (lf 12416589993) (lf 12416589993)) (node (lf 16040845521) (lf 1144040757645852762) (lf 16040845521) (lf 16040845521)) (node (lf 16175177901) (lf 122055857504278) (lf 16175177901) (lf 16175177901)) (lf 3539301))) (node (node (node (lf 1630343) (lf 1080959577141149742) (lf 1630343) (lf 1630343)) (node (lf 11879686313) (lf 136347495350324) (lf 11879686313) (lf 11879686313)) (node (lf 8191327264458147414166) (lf 1022438072430329888) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523817079) (lf 127554355527716) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 1080976069815566412) (lf 11879456909) (lf 11879456909)) (node (lf 17114325167) (lf 1026938369496236086) (lf 17114325167) (lf 17114325167)) (node (lf 8302034753247350751392) (lf 15235334214) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178761) (lf 15570813032) (lf 3178761) (lf 3178761))) (node (node (lf 8338730055520019054755) (lf 1008900880973856812) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 1008918473160212556) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899561) (lf 90169483231246) (lf 136904835899561) (lf 136904835899561)) (lf 3277117)) (node (node (lf 11745452195) (lf 1008901980485484590) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 9372026978707803340900) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 1044957169407819798) (lf 17114718439) (lf 17114718439)) (lf 3441009))) (node (node (node (lf 109962438246534) (lf 126452897726516) (lf 109962438246534) (lf 109962438246534)) (node (lf 33538930286643) (lf 1080976068271767604) (lf 33538930286643) (lf 33538930286643)) (node (lf 14564384969) (lf 15235055652) (lf 14564384969) (lf 14564384969)) (node (lf 2039929) (lf 8560280133385698639910) (lf 2039929) (lf 2039929))) (node (node (lf 2214797335) (lf 123151745499141) (lf 2214797335) (lf 2214797335)) (node (lf 13624713411) (lf 1117018059967332406) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 127558584352872) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162391) (lf 999920077514702928) (lf 3162391) (lf 3162391))) (node (node (lf 30239724216359) (lf 7527109346167288709164) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 9150621000632472748108) (lf 44535388921869) (lf 44535388921869)) (node (lf 811083) (lf 118756785979406) (lf 811083) (lf 811083)) (lf 3457357)) (node (node (lf 90673421238057828838834188) (lf 7527109347266800336942) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15101206729) (lf 1022438071088152588) (lf 15101206729) (lf 15101206729)) (node (lf 132507191877809) (lf 936853186433122330) (lf 132507191877809) (lf 132507191877809)) (lf 3187075))) (node (node (node (lf 1155085) (lf 131948911968261) (lf 1155085) (lf 1155085)) (node (lf 66524279136297) (lf 1035951066443415604) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 1022431476434206768) (lf 1810525) (lf 1810525)) (node (lf 1121531562716496056) (lf 120958090969136) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1269901) (lf 1035953265466703877) (lf 1269901) (lf 1269901)) (node (lf 15369576645) (lf 8412679170193105797178) (lf 15369576645) (lf 15369576645)) (node (lf 128108608413863) (lf 999889286625263628) (lf 128108608413863) (lf 128108608413863)) (lf 3260711)) (node (node (lf 3288670247) (lf 8265105209906579554348) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323589) (lf 8855473100950141190230) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056363) (lf 90170020102166) (lf 2056363) (lf 2056363)) (lf 3391835)) (node (node (lf 11142328842871013457934) (lf 963865983809404974) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1761491) (lf 124809469083662) (lf 1761491) (lf 1761491)) (node (lf 974931) (lf 999895885037305888) (lf 974931) (lf 974931)) (lf 112159246352389))))) (node (node (node (node (node (lf 155653) (lf 94561490010119) (lf 155653) (lf 155653)) (node (lf 105015240155303) (lf 9371909855430677545006) (lf 105015240155303) (lf 105015240155303)) (node (lf 1810643) (lf 1022405086409916438) (lf 1810643) (lf 1810643)) (node (lf 2023669) (lf 882809991307231264) (lf 2023669) (lf 2023669))) (node (node (lf 11610988683) (lf 136348502523958) (lf 11610988683) (lf 11610988683)) (node (lf 11511308765289750265880) (lf 1080989262411497524) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1567305453124927564) (lf 15235153968) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 7852499005) (lf 122058542874680) (lf 7852499005) (lf 7852499005))) (node (node (lf 14832377997) (lf 1080990361923141637) (lf 14832377997) (lf 14832377997)) (node (lf 56630687883331) (lf 1008908577555562554) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076843046387410583718) (lf 96766418878476) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359023)) (node (node (lf 7046766629) (lf 9371909854331165917228) (lf 7046766629) (lf 7046766629)) (node (lf 130306960629901) (lf 1026943867054456922) (lf 130306960629901) (lf 130306960629901)) (node (lf 925805) (lf 999890386807996438) (lf 925805) (lf 925805)) (lf 3277149))) (node (node (node (lf 106501) (lf 95661001654277) (lf 106501) (lf 106501)) (node (lf 62125695688749) (lf 9371981913024715604014) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104419557713690646) (lf 1022431474957811738) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2007157) (lf 101166076067876) (lf 2007157) (lf 2007157))) (node (node (lf 5435957263) (lf 963882476215304197) (lf 5435957263) (lf 5435957263)) (node (lf 1126004372998078618) (lf 1116994970222805046) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401323098144) (lf 124808529952848) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 1148555360443678910) (lf 122060555386940) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15100813457) (lf 783720899202629676) (lf 15100813457) (lf 15100813457)) (node (lf 5436416069) (lf 9371981919621785370682) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404901) (lf 8117243010447808053262) (lf 132506789404901) (lf 132506789404901)) (lf 3227961)) (node (node (lf 3154485291) (lf 8855473077860397006892) (lf 3154485291) (lf 3154485291)) (node (lf 14966939791) (lf 8855464099248444571744) (lf 14966939791) (lf 14966939791)) (node (lf 1957999) (lf 990896381693231126) (lf 1957999) (lf 1957999)) (lf 3211625))) (node (node (node (lf 598033) (lf 102258474123269) (lf 598033) (lf 598033)) (node (lf 16174686377) (lf 1008908577555300404) (lf 16174686377) (lf 16174686377)) (node (lf 1777753) (lf 16845635616) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 101166210285606) (lf 8523800663) (lf 8523800663))) (node (node (lf 7674638256168252850316) (lf 117656804606038) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819243169) (lf 123151745499190) (lf 12819243169) (lf 12819243169)) (node (lf 827491) (lf 1044959922079203408) (lf 827491) (lf 827491)) (node (lf 3326217) (lf 120959433146436) (lf 3326217) (lf 3326217))) (node (node (lf 88255274378863047984037892) (lf 1144008871808237612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 1144026463994593356) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 990869989521588238) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195205)) (node (node (lf 1417261) (lf 1144009971319865390) (lf 1417261) (lf 1417261)) (node (lf 62127843418129) (lf 1022399588180606988) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958063) (lf 999887088541499418) (lf 1958063) (lf 1958063)) (lf 3424627))) (node (node (node (lf 1812062219) (lf 139647037456436) (lf 1812062219) (lf 1812062219)) (node (lf 11363716799950764785700) (lf 1035945568885194804) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 15101272265) (lf 1022425978204897318) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466164280) (lf 8560118009296671146032) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5973155865) (lf 126452897726554) (lf 5973155865) (lf 5973155865)) (node (lf 55530505183301) (lf 1144046255204073526) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229124) (lf 855762003921321996) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408159) (lf 999920078051573848) (lf 3408159) (lf 3408159))) (node (node (lf 88858040197222780681601030) (lf 8855274919476792344620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 1008923970718351446) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 127552879132686) (lf 1941731) (lf 1941731)) (lf 3359063)) (node (node (lf 1062946280693907620) (lf 8486340039101441851438) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085556937) (lf 1022401787338113038) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919587536) (lf 118757591285786) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3441021)))) (node (node (node (node (lf 155659) (lf 94564040146949) (lf 155659) (lf 155659)) (node (lf 131403519221903) (lf 1116988373153300526) (lf 131403519221903) (lf 131403519221903)) (node (lf 1777861) (lf 1022418280549646358) (lf 1777861) (lf 1777861)) (node (lf 2007219) (lf 107762877497376) (lf 2007219) (lf 2007219))) (node (node (lf 112711552868493) (lf 963872580610506759) (lf 112711552868493) (lf 112711552868493)) (node (lf 1531963) (lf 1117019159478976564) (lf 1531963) (lf 1531963)) (node (lf 1810637) (lf 15235219512) (lf 1810637) (lf 1810637)) (node (lf 208914994659388) (lf 999920075904090168) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 2214813711) (lf 1144040758250029158) (lf 2214813711) (lf 2214813711)) (node (lf 13490512067) (lf 1116994970223067194) (lf 13490512067) (lf 13490512067)) (node (lf 66527500755045) (lf 999906878811570188) (lf 66527500755045) (lf 66527500755045)) (lf 3211569)) (node (node (lf 11342766245) (lf 1080958476085837868) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132620) (lf 1144037459110920282) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693645) (lf 96767089967126) (lf 7315693645) (lf 7315693645)) (lf 3473761))) (node (node (node (lf 122887) (lf 918829990555516974) (lf 122887) (lf 122887)) (node (lf 11216124826914795094032) (lf 102258474139700) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804653084887) (lf 1022413883174158368) (lf 135804653084887) (lf 135804653084887)) (node (lf 958565) (lf 122058542710820) (lf 958565) (lf 958565))) (node (node (lf 3288604689) (lf 1008918473160097797) (lf 3288604689) (lf 3288604689)) (node (lf 33539064504365) (lf 1008918473160097846) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025212065) (lf 1022431477776384068) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162371) (lf 13154893892) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 9150368781461153497132) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 963882476483821644) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404841) (lf 8117261024846317568014) (lf 132506789404841) (lf 132506789404841)) (lf 3391803)) (node (node (lf 3154468875) (lf 9372026947921477763116) (lf 3154468875) (lf 3154468875)) (node (lf 16040845455) (lf 9150621011627589025888) (lf 16040845455) (lf 16040845455)) (node (lf 8523735143) (lf 999907978994302998) (lf 8523735143) (lf 8523735143)) (lf 3441003))) (node (node (node (lf 79791760605869320014184452) (lf 6040223749) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3691421747) (lf 1116994970222805044) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882073) (lf 124805576097828) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986667575) (lf 122058542727206) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 1080981567373705302) (lf 3691192343) (lf 3691192343)) (node (lf 12752191648) (lf 139646433181750) (lf 12752191648) (lf 12752191648)) (node (lf 1876195) (lf 1044959922616074328) (lf 1876195) (lf 1876195)) (node (lf 3260685) (lf 118760544075846) (lf 3260685) (lf 3260685))) (node (node (lf 125905692598437) (lf 94564040228908) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679563) (lf 9150593979034708475980) (lf 1679563) (lf 1679563)) (node (lf 909421) (lf 990896381156360206) (lf 909421) (lf 909421)) (lf 3162439)) (node (node (lf 26941055082509) (lf 95663551856686) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226405969936) (lf 1022408384273760268) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488510992464) (lf 96767358402586) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3252619))) (node (node (node (lf 13624254603) (lf 112159246352438) (lf 13624254603) (lf 13624254603)) (node (lf 11437512781245968695318) (lf 123151745499188) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1117015867454570696) (lf 1044959919260631078) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775325369) (lf 11811651632) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6107127819) (lf 1026943867054456837) (lf 6107127819) (lf 6107127819)) (node (lf 11953940561512800755716) (lf 8412634134196832010298) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003074083391570215076) (lf 82472767504396) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244321) (lf 14899970140) (lf 3244321) (lf 3244321))) (node (node (lf 783718705347707014) (lf 918828888023990316) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100344237589254090412032012) (lf 1117010363385856086) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958115) (lf 84672461881366) (lf 1958115) (lf 1958115)) (lf 3490135)) (node (node (lf 1062946280693858444) (lf 7896125293534955274286) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353737) (lf 1022413881966198798) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367650955440) (lf 14899429402) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900883591462956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959783715651750) (lf 9150593962542034059310) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 2007237) (lf 1022435872735952918) (lf 2007237) (lf 2007237)) (node (lf 2023603) (lf 999920074293477408) (lf 2023603) (lf 2023603))) (node (node (lf 3154255887) (lf 1008908580172857402) (lf 3154255887) (lf 3154255887)) (node (lf 1414163272303001626) (lf 1144050653250650164) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 17114587351) (lf 124808529051708) (lf 17114587351) (lf 17114587351)) (node (lf 210015244697710) (lf 118760007204924) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 157232310468622) (lf 1144046255808168048) (lf 157232310468622) (lf 157232310468622)) (node (lf 127008023044291) (lf 8855446063959214129210) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755017) (lf 114358605185036) (lf 66527500755017) (lf 66527500755017)) (lf 3375413)) (node (node (lf 11879653541) (lf 8486511174787770613804) (lf 11879653541) (lf 11879653541)) (node (lf 14027415695) (lf 1144039658134208602) (lf 14027415695) (lf 14027415695)) (node (lf 7315497005) (lf 101165136543766) (lf 7315497005) (lf 7315497005)) (lf 3391845))) (node (node (node (lf 1171591) (lf 1026916381612605486) (lf 1171591) (lf 1171591)) (node (lf 11879702697) (lf 123151745204276) (lf 11879702697) (lf 11879702697)) (node (lf 135804653068487) (lf 1022425977802244128) (lf 135804653068487) (lf 135804653068487)) (node (lf 2040053) (lf 118758262374436) (lf 2040053) (lf 2040053))) (node (node (lf 10805715087) (lf 1026932874287022156) (lf 10805715087) (lf 10805715087)) (node (lf 1423171021246464044) (lf 1144026463994478646) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 123709890896033) (lf 1022438074980466758) (lf 123709890896033) (lf 123709890896033)) (node (lf 3416479) (lf 122060556189788) (lf 3416479) (lf 3416479))) (node (node (lf 11476983971) (lf 918828887084269612) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 8855401037858544992332) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388489) (lf 8117288046444081840142) (lf 132506789388489) (lf 132506789388489)) (lf 3522875)) (node (node (lf 11611234467) (lf 918829986595897390) (lf 11611234467) (lf 11611234467)) (node (lf 1071978771065159822) (lf 9372063005305799114848) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114734831) (lf 999920073622388758) (lf 17114734831) (lf 17114734831)) (lf 3285391))) (node (node (node (lf 1384593) (lf 123154362794036) (lf 1384593) (lf 1384593)) (node (lf 3691405331) (lf 1008918473160097844) (lf 3691405331) (lf 3691405331)) (node (lf 12691900403601495359512) (lf 1022438072698765348) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114783975) (lf 114360350015526) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517546404981246148614) (lf 1144031961552699397) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1597507) (lf 1144037459110920246) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 14764761180) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 14899789894) (lf 3211535) (lf 3211535))) (node (node (lf 125355869642914) (lf 1080958476085542956) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663115) (lf 9150611993433217990732) (lf 1663115) (lf 1663115)) (node (lf 909411) (lf 108861181181966) (lf 909411) (lf 909411)) (lf 3293511)) (node (node (lf 90673421238059478307651620) (lf 1080959575597170734) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15101206733) (lf 1022425976460066828) (lf 15101206733) (lf 15101206733)) (node (lf 13577312604388730732592) (lf 122056125939738) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3449251))) (node (node (node (lf 11476885643) (lf 125353386082358) (lf 11476885643) (lf 11476885643)) (node (lf 31339772813353) (lf 136347495645236) (lf 31339772813353) (lf 31339772813353)) (node (lf 1558296054712582170) (lf 124806381404208) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 1121531563521933496) (lf 114361021104176) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1319067) (lf 1080987064931844192) (lf 1319067) (lf 1319067)) (node (lf 15369543875) (lf 9371864826031473524794) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 855771899526119436) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260709)) (node (node (lf 1035923583015338118) (lf 9150503889449974857772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114897932) (lf 8855446079352376918102) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859787) (lf 999887088273063958) (lf 1859787) (lf 1859787)) (lf 3293529)) (node (node (lf 26941189316623) (lf 8855355985369596788782) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 1022431474152505358) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 6789194540624220913696) (lf 958547) (lf 958547)) (lf 3473791)))) (node (node (node (node (lf 1335435) (lf 1116987274648551468) (lf 1335435) (lf 1335435)) (node (lf 8781505959233624260750) (lf 9150611976940543574062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 15234940950) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 127554087092256) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 1116994971229945914) (lf 1187857) (lf 1187857)) (node (lf 105015911276715) (lf 1008908577555300406) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332555800609) (lf 127558583386172) (lf 53332555800609) (lf 53332555800609)) (node (lf 210015244697710) (lf 13153894460) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 6509830169) (lf 783720896786710572) (lf 6509830169) (lf 6509830169)) (node (lf 4899528773) (lf 9150611983537613340730) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738633) (lf 14899314700) (lf 66527500738633) (lf 66527500738633)) (lf 3424567)) (node (node (lf 15637815465) (lf 8486529189186280128556) (lf 15637815465) (lf 15637815465)) (node (lf 14966988943) (lf 1117024657037197402) (lf 14966988943) (lf 14966988943)) (node (lf 15906676941) (lf 10066821142) (lf 15906676941) (lf 15906676941)) (lf 3359079))) (node (node (node (lf 598023) (lf 1116988374160179246) (lf 598023) (lf 598023)) (node (lf 132503030833321) (lf 139646432886836) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061571222) (lf 124809469231136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147495) (lf 8560081975002093977638) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 1117004865827602437) (lf 14026940557) (lf 14026940557)) (node (lf 140200551866543) (lf 1035945568885194806) (lf 140200551866543) (lf 140200551866543)) (node (lf 1013431976714764448) (lf 16845946950) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211529) (lf 108864805060676) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 1026915279751774252) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 1026932871938129996) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803273) (lf 91268994875406) (lf 136905372803273) (lf 136905372803273)) (lf 3309885)) (node (node (lf 12550791339) (lf 1026916379263402030) (lf 12550791339) (lf 12550791339)) (node (lf 53331750395977) (lf 9150666050922397696102) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958119) (lf 14899396630) (lf 1958119) (lf 1958119)) (lf 3457393))) (node (node (node (lf 1138699) (lf 131950455947316) (lf 1138699) (lf 1138699)) (node (lf 33538930286629) (lf 1117004865827602484) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711885015) (lf 1022413883576811558) (lf 16711885015) (lf 16711885015)) (node (lf 66528440295481) (lf 120957419880486) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3825410071) (lf 123151745499143) (lf 3825410071) (lf 3825410071)) (node (lf 13624729795) (lf 1144039658134208566) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 1859806) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211543) (lf 8560280156475442823248) (lf 3211543) (lf 3211543))) (node (node (lf 56628003282983) (lf 7896044227642150830124) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132458688581) (lf 9371981929517390020684) (lf 51132458688581) (lf 51132458688581)) (node (lf 811051) (lf 999920073085517838) (lf 811051) (lf 811051)) (lf 3211601)) (node (node (lf 97318390292645) (lf 7896044228741662457902) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948553) (lf 124809469067276) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856721) (lf 990896381961666586) (lf 132507057856721) (lf 132507057856721)) (lf 3219847))) (node (node (node (lf 9887652990688889487364) (lf 131948911968263) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 66524279136281) (lf 1080987063388209204) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555817037) (lf 1022435874480783408) (lf 53332555817037) (lf 53332555817037)) (node (lf 1121530463204868280) (lf 14899609648) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1810587) (lf 1035953267681312868) (lf 1810587) (lf 1810587)) (node (lf 15369609413) (lf 8486466146488078221370) (lf 15369609413) (lf 15369609413)) (node (lf 135805189808295) (lf 90169349013516) (lf 135805189808295) (lf 135805189808295)) (lf 3309863)) (node (node (lf 3825541159) (lf 8412679162496524402732) (lf 3825541159) (lf 3825541159)) (node (lf 114912724033677) (lf 9150621006130030886998) (lf 114912724033677) (lf 114912724033677)) (node (lf 1663147) (lf 6494001593950499291158) (lf 1663147) (lf 1663147)) (lf 3440987)) (node (node (lf 11142328842871013425166) (lf 8265105211006091182126) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1728707) (lf 1044959917650018318) (lf 1728707) (lf 1728707)) (node (lf 974899) (lf 96767761055776) (lf 974899) (lf 974899)) (lf 9060433925))))) (node (node (node (node (node (lf 548869) (lf 94567060111404) (lf 548869) (lf 548869)) (node (lf 97318524477583) (lf 1008901980485795886) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728709) (lf 1022407285433204758) (lf 1728709) (lf 1728709)) (node (lf 2056437) (lf 936853186835775520) (lf 2056437) (lf 2056437))) (node (node (lf 13758472331) (lf 139647037456438) (lf 13758472331) (lf 13758472331)) (node (lf 11511308765289616048152) (lf 1117018059967332404) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101305037) (lf 16845766704) (lf 15101305037) (lf 15101305037)) (node (lf 7315628093) (lf 12752191544) (lf 7315628093) (lf 7315628093))) (node (node (lf 1810573) (lf 1080990363466727526) (lf 1810573) (lf 1810573)) (node (lf 12027664485213765386246) (lf 1026922976333479994) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870067985174806694) (lf 122055186415628) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408175)) (node (node (lf 3825606697) (lf 1008900880974168108) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132676) (lf 1035951066443415642) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194637) (lf 91269531746326) (lf 7584194637) (lf 7584194637)) (lf 3318163))) (node (node (node (lf 303109) (lf 95666571739182) (lf 303109) (lf 303109)) (node (lf 62125695688745) (lf 9150666020136072118318) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104419007622332438) (lf 16845586458) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 991349) (lf 104464610983972) (lf 991349) (lf 991349))) (node (node (lf 2214731789) (lf 963882476215304199) (lf 2214731789) (lf 2214731789)) (node (lf 1126004372998013082) (lf 1144016568389681206) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1585320401323032608) (lf 15235530942) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 1148555360443547838) (lf 14764703804) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1843361) (lf 8264925065921484406828) (lf 1843361) (lf 1843361)) (node (lf 5973286981) (lf 9150666026733141884986) (lf 5973286981) (lf 5973286981)) (node (lf 136904835916005) (lf 999881590177972238) (lf 136904835916005) (lf 136904835916005)) (lf 3277113)) (node (node (lf 3959791659) (lf 9150620983040286703660) (lf 3959791659) (lf 3959791659)) (node (lf 16040845511) (lf 9150612004428334268512) (lf 16040845511) (lf 16040845511)) (node (lf 7584211047) (lf 122058542596118) (lf 7584211047) (lf 7584211047)) (lf 3309929))) (node (node (node (lf 335897) (lf 102258474123271) (lf 335897) (lf 335897)) (node (lf 16174686353) (lf 1026922976333217844) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348809) (lf 1022408385884373028) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800631) (lf 104464745201702) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 1008923973335646294) (lf 1812127763) (lf 1812127763)) (node (lf 12416589985) (lf 125351037190198) (lf 12416589985) (lf 12416589985)) (node (lf 843875) (lf 15235416144) (lf 843875) (lf 843875)) (node (lf 3178765) (lf 14899773508) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414891845003001860) (lf 837764092583657516) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107537483) (lf 8412724216084984234060) (lf 6107537483) (lf 6107537483)) (node (lf 9150634525732254580904) (lf 122055320633358) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227973)) (node (node (lf 26941055131661) (lf 837765192095285294) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 1022401787203895308) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 87971265249306) (lf 1974385) (lf 1974385)) (lf 3473779))) (node (node (node (lf 9597722763) (lf 102258474139653) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 1080981565829988404) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711950553) (lf 1022431475763118118) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466033208) (lf 101166881374256) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1269787) (lf 131950455947354) (lf 1269787) (lf 1269787)) (node (lf 11953832472922519257092) (lf 7896125300132025040954) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003074085041039229092) (lf 78074720927756) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490079) (lf 120960775323736) (lf 3490079) (lf 3490079))) (node (node (lf 88859811084653856798556166) (lf 9150422824656682041388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140365) (lf 1026938369496268886) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056429) (lf 855768601662275606) (lf 2056429) (lf 2056429)) (lf 3408215)) (node (node (lf 8707655931444491223180) (lf 8855274920576303972398) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353741) (lf 1022405085873045518) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587504) (lf 999920073890824218) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3473789)))) (node (node (node (node (lf 286731) (lf 94564040146951) (lf 286731) (lf 286731)) (node (lf 105015105904783) (lf 1144009971320176686) (lf 105015105904783) (lf 105015105904783)) (node (lf 2007257) (lf 124804636573718) (lf 2007257) (lf 2007257)) (node (lf 2056439) (lf 108862389141536) (lf 2056439) (lf 2056439))) (node (node (lf 13758734477) (lf 963872583899070522) (lf 13758734477) (lf 13758734477)) (node (lf 33539064487979) (lf 1144040757645852724) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101321431) (lf 16845832248) (lf 15101321431) (lf 15101321431)) (node (lf 208914457788476) (lf 120958627840056) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 2214780943) (lf 1117024657037197317) (lf 2214780943) (lf 2214780943)) (node (lf 14430052551) (lf 1144016568389943354) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642343) (lf 107761535320076) (lf 66528037642343) (lf 66528037642343)) (lf 3244337)) (node (node (lf 11879653543) (lf 1116987273641672748) (lf 11879653543) (lf 11879653543)) (node (lf 8707854107422429315212) (lf 1035953265466703962) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693613) (lf 7969822184643240591382) (lf 7315693613) (lf 7315693613)) (lf 3490145))) (node (node (node (lf 188423) (lf 963865986829303854) (lf 188423) (lf 188423)) (node (lf 11216124826914660876304) (lf 112155286749236) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110881943) (lf 1022418281220735008) (lf 122610110881943) (lf 122610110881943)) (node (lf 958517) (lf 12752027684) (lf 958517) (lf 958517))) (node (node (lf 5436088337) (lf 1008918475777507404) (lf 5436088337) (lf 5436088337)) (node (lf 4094124085) (lf 1026932871938015286) (lf 4094124085) (lf 4094124085)) (node (lf 123710025179345) (lf 1044959921273897028) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195139) (lf 13289111622) (lf 3195139) (lf 3195139))) (node (node (lf 11208532131) (lf 9371729710346070769708) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 8265105227498765598796) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915977) (lf 999883789201260558) (lf 136904835915977) (lf 136904835915977)) (lf 3440955)) (node (node (lf 3959775267) (lf 9372062976718496792620) (lf 3959775267) (lf 3959775267)) (node (lf 1071978771065159878) (lf 9371981940512506298464) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7449927727) (lf 108861718052886) (lf 7449927727) (lf 7449927727)) (lf 3457387))) (node (node (node (lf 1187975) (lf 6040223751) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 1144016568389681204) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 1022425978070679588) (lf 66526963769417) (lf 66526963769417)) (node (lf 17114800375) (lf 12752044070) (lf 17114800375) (lf 17114800375))) (node (node (lf 5838675991) (lf 1117010363385823237) (lf 5838675991) (lf 5838675991)) (node (lf 12752126112) (lf 1026943867054456886) (lf 12752126112) (lf 12752126112)) (node (lf 1892579) (lf 15235481688) (lf 1892579) (lf 1892579)) (node (lf 3293453) (lf 999920076843614278) (lf 3293453) (lf 3293453))) (node (node (lf 94569275629730) (lf 1008900880973873196) (lf 94569275629730) (lf 94569275629730)) (node (lf 13758980291) (lf 9371954907919625748556) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 122058542530574) (lf 893027) (lf 893027)) (lf 3211591)) (node (node (lf 33538393350157) (lf 1008901980485500974) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396716473473078722576) (lf 1022413881831981068) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312605488510992432) (lf 8117396139432208695322) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3375481))) (node (node (node (lf 10403045515) (lf 117656804573238) (lf 10403045515) (lf 10403045515)) (node (lf 11437512781245968597014) (lf 125351037190196) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 51133398212635) (lf 15235072038) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905641238713) (lf 12752126000) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107389979) (lf 1026943869403299936) (lf 6107389979) (lf 6107389979)) (node (lf 125907571876035) (lf 8486421110491804434490) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 855768600991186956) (lf 1892455) (lf 1892455)) (node (lf 3277089) (lf 127558113624156) (lf 3277089) (lf 3277089))) (node (node (lf 8486285992611741450374) (lf 8265060173910305767468) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827885064449117683724) (lf 1144031961552732246) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056431) (lf 6493974572352735019030) (lf 2056431) (lf 2056431)) (lf 3211609)) (node (node (lf 1433647) (lf 918829987535618094) (lf 1433647) (lf 1433647)) (node (lf 132506252353681) (lf 1022418280012775438) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085497268139327664) (lf 127553684439066) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 1026915282100977708) (lf 1138823) (lf 1138823)) (node (lf 8781442908838841073806) (lf 9371954891426951331886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269854691524) (lf 1022438071759241238) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2056419) (lf 120957017227296) (lf 2056419) (lf 2056419))) (node (node (lf 9961448974183116652550) (lf 1026922978682372154) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1414163272302936090) (lf 918836583665713206) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 139653010940118) (lf 124809065988156) (lf 139653010940118) (lf 139653010940118)) (node (lf 210015244697710) (lf 120959030493244) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 157232310435854) (lf 1144050653250650119) (lf 157232310435854) (lf 157232310435854)) (node (lf 15503909063) (lf 9150593969139103825978) (lf 15503909063) (lf 15503909063)) (node (lf 66527500754985) (lf 118756651761676) (lf 66527500754985) (lf 66527500754985)) (lf 3424565)) (node (node (lf 12416524453) (lf 8855446056262632734764) (lf 12416524453) (lf 12416524453)) (node (lf 14966988999) (lf 1080990361923141722) (lf 14966988999) (lf 14966988999)) (node (lf 16175177957) (lf 104463671459862) (lf 16175177957) (lf 16175177957)) (lf 3424613))) (node (node (node (lf 1237127) (lf 1035923578652311557) (lf 1237127) (lf 1237127)) (node (lf 11879702673) (lf 125351036895284) (lf 11879702673) (lf 11879702673)) (node (lf 122609976533143) (lf 1022431475360464928) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007269) (lf 120957285662756) (lf 2007269) (lf 2007269))) (node (node (lf 11879456911) (lf 1035940071326973957) (lf 11879456911) (lf 11879456911)) (node (lf 12819325103) (lf 117653784674358) (lf 12819325103) (lf 12819325103)) (node (lf 123709622460577) (lf 124809469542470) (lf 123709622460577) (lf 123709622460577)) (node (lf 3514795) (lf 14765506652) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 963864884029063212) (lf 12013854883) (lf 12013854883)) (node (lf 15638012103) (lf 9150548943038434689100) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388457) (lf 999887087736193038) (lf 132506789388457) (lf 132506789388457)) (lf 3195197)) (node (node (lf 12550774955) (lf 963865983540690990) (lf 12550774955) (lf 12550774955)) (node (lf 1071978771065127054) (lf 9371981942711529554020) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1974511) (lf 8560280124589605617686) (lf 1974511) (lf 1974511)) (lf 3375473))) (node (node (node (lf 1646737) (lf 125353386082356) (lf 1646737) (lf 1646737)) (node (lf 12550824099) (lf 1026932871938015284) (lf 12550824099) (lf 12550824099)) (node (lf 12691900407449987383320) (lf 124809469263908) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17114783959) (lf 118758396592166) (lf 17114783959) (lf 17114783959))) (node (node (lf 1237126) (lf 1144031961552699399) (lf 1237126) (lf 1237126)) (node (lf 4765294659) (lf 1035953265466703926) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 15235514460) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244303) (lf 127556637229126) (lf 3244303) (lf 3244303))) (node (node (lf 125355869667493) (lf 1116987273641377836) (lf 125355869667493) (lf 125355869667493)) (node (lf 1679437) (lf 9371972922318135263308) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 8117504219226196017166) (lf 909387) (lf 909387)) (lf 3342663)) (node (node (lf 90673421184014633310388236) (lf 1116988373153005614) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16174948557) (lf 1022431474018287628) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074449) (lf 10335256602) (lf 132507192074449) (lf 132507192074449)) (lf 3473785))) (node (node (node (lf 13624369291) (lf 126450682740741) (lf 13624369291) (lf 13624369291)) (node (lf 31339772813337) (lf 139646433181748) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765561280206010400794) (lf 124807321878576) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1121531563521802424) (lf 118759067680816) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805797005) (lf 1117015861950873696) (lf 10805797005) (lf 10805797005)) (node (lf 13758963909) (lf 963872580879171642) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563297027211302) (lf 999887087601975308) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309861)) (node (node (lf 1384489) (lf 9371864818334892130348) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 9371954913417183887446) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859755) (lf 87970996813846) (lf 1859755) (lf 1859755)) (lf 3342681)) (node (node (lf 25841409253391) (lf 9150503890549486485550) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107586627) (lf 1022435872199081998) (lf 6107586627) (lf 6107586627)) (node (lf 958515) (lf 792721499374354464) (lf 958515) (lf 958515)) (lf 3506559)))) (node (node (node (node (lf 1597579) (lf 1144008871808172037) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 9371972905825460846638) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 16845553686) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859763) (lf 91270471270436) (lf 1859763) (lf 1859763))) (node (node (lf 1140973581) (lf 1144016568389681157) (lf 1140973581) (lf 1140973581)) (node (lf 105015911276699) (lf 1026922976333217846) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555735073) (lf 811068) (lf 53332555735073) (lf 53332555735073)) (node (lf 140204310257855) (lf 13288128572) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6509830161) (lf 6862972516317008347180) (lf 6509830161) (lf 6509830161)) (node (lf 5436416071) (lf 9371972912422530613306) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642313) (lf 127552744914956) (lf 66528037642313) (lf 66528037642313)) (lf 3473719)) (node (node (lf 15637881001) (lf 8855464070661142249516) (lf 15637881001) (lf 15637881001)) (node (lf 16040730767) (lf 1144046255204073562) (lf 16040730767) (lf 16040730767)) (node (lf 15906676909) (lf 882809990636142614) (lf 15906676909) (lf 15906676909)) (lf 3408231))) (node (node (node (lf 335877) (lf 1144009971319816199) (lf 335877) (lf 335877)) (node (lf 11879686289) (lf 918836583665713204) (lf 11879686289) (lf 11879686289)) (node (lf 9076770979996205891734) (lf 1044959918857977888) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 96768163708966) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879587985) (lf 1117004865827602439) (lf 11879587985) (lf 11879587985)) (node (lf 139650796044462) (lf 1080981565829988406) (lf 139650796044462) (lf 139650796044462)) (node (lf 1013431976714698912) (lf 1022435876628267088) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227913) (lf 999913479639531588) (lf 3227913) (lf 3227913))) (node (node (lf 29140078370853) (lf 1035922479140732972) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564335817) (lf 1035940071327088716) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803241) (lf 96766553096206) (lf 136905372803241) (lf 136905372803241)) (lf 3350935)) (node (node (lf 12550758563) (lf 1035923578652360750) (lf 12550758563) (lf 12550758563)) (node (lf 62127843418185) (lf 9372026979807314968678) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911023) (lf 127553416003606) (lf 16040911023) (lf 16040911023)) (lf 3482023))) (node (node (node (lf 1006739467) (lf 136348502523956) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 1144026463994478644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509769) (lf 1022418281623388198) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528305946681) (lf 14899527718) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5972893719) (lf 123154362794074) (lf 5972893719) (lf 5972893719)) (node (lf 14161600707) (lf 1080990361923141686) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132933) (lf 2056414) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227927) (lf 120960238452816) (lf 3227927) (lf 3227927))) (node (node (lf 56628540153895) (lf 837764094731173932) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 9150666036628746534988) (lf 42336231399437) (lf 42336231399437)) (node (lf 614443) (lf 8560280120191559106574) (lf 614443) (lf 614443)) (lf 3244369)) (node (node (lf 97318390243469) (lf 837765194242801710) (lf 97318390243469) (lf 97318390243469)) (node (lf 16175079633) (lf 1044959917515800588) (lf 16175079633) (lf 16175079633)) (node (lf 132507057856689) (lf 122058542628890) (lf 132507057856689) (lf 132507057856689)) (lf 3375485))) (node (node (node (lf 9887797105876965343236) (lf 131950455947318) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 66524279119913) (lf 1117015860944044084) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321755) (lf 1022438073504071728) (lf 6510321755) (lf 6510321755)) (node (lf 2089211) (lf 127555160834096) (lf 2089211) (lf 2089211))) (node (node (lf 14832328845) (lf 1080989263955099748) (lf 14832328845) (lf 14832328845)) (node (lf 1026932878649893058) (lf 8855401027962940342330) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076870068535266394310) (lf 855775198061051916) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440941)) (node (node (lf 7046766631) (lf 8486466138791496826924) (lf 7046766631) (lf 7046766631)) (node (lf 130306960662733) (lf 9150666042126304673878) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023323630321834) (lf 6789149499130388987926) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473755)) (node (node (lf 11142328842320922066958) (lf 8486466139891008454702) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430134467) (lf 15234875406) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 101165807632416) (lf 811091) (lf 811091)) (lf 126452897726469))))) (node (node (node (node (node (lf 90119) (lf 918828891043889196) (lf 90119) (lf 90119)) (node (lf 131403519221927) (lf 1026916379263713326) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832836805) (lf 1022408384944848918) (lf 14832836805) (lf 14832836805)) (node (lf 2007267) (lf 122058542678048) (lf 2007267) (lf 2007267))) (node (node (lf 11611021453) (lf 918836587625283642) (lf 11611021453) (lf 11611021453)) (node (lf 16711622825) (lf 1144039658134208564) (lf 16711622825) (lf 16711622825)) (node (lf 1843421) (lf 124807321944120) (lf 1843421) (lf 1843421)) (node (lf 208914994790492) (lf 108863999754296) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 120957017735308) (lf 1117019160485757030) (lf 120957017735308) (lf 120957017735308)) (node (lf 12027736542807803314182) (lf 1035930175722438714) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 9395732492) (lf 1908841) (lf 1908841)) (lf 3440943)) (node (node (lf 7046832169) (lf 1026915279752085548) (lf 7046832169) (lf 7046832169)) (node (lf 8117504253868195217548) (lf 1080987063388209242) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194605) (lf 999895884366217238) (lf 7584194605) (lf 7584194605)) (lf 3375457))) (node (node (node (lf 565253) (lf 95666571755566) (lf 565253) (lf 565253)) (node (lf 62125695688721) (lf 9372026949020989390894) (lf 62125695688721) (lf 62125695688721)) (node (lf 122610110882003) (lf 1022407286104293408) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131109) (lf 122056797028388) (lf 8121131109) (lf 8121131109))) (node (node (lf 3288473613) (lf 963882479503720524) (lf 3288473613) (lf 3288473613)) (node (lf 1126002723126591642) (lf 963882476215304246) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401054597152) (lf 1556579) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1148555359906676926) (lf 1818684) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15100813457) (lf 8412499018511429255212) (lf 15100813457) (lf 15100813457)) (node (lf 7047028805) (lf 9372026955618059157562) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803303) (lf 82472901722126) (lf 136905372803303) (lf 136905372803303)) (lf 3309881)) (node (node (lf 3154468899) (lf 9371981911925203976236) (lf 3154468899) (lf 3154468899)) (node (lf 14966907023) (lf 9371972933313251541088) (lf 14966907023) (lf 14966907023)) (node (lf 8523751535) (lf 12751912982) (lf 8523751535) (lf 8523751535)) (lf 3359083))) (node (node (node (lf 598041) (lf 112155286732805) (lf 598041) (lf 598041)) (node (lf 8855234388183685070992) (lf 1035930175722176564) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526963769431) (lf 1022413883442593828) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 11140562982) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422740499) (lf 1026938371845161046) (lf 3422740499) (lf 3422740499)) (node (lf 104465954111648) (lf 131948912263222) (lf 104465954111648) (lf 104465954111648)) (node (lf 811075) (lf 1022438076188426328) (lf 811075) (lf 811075)) (node (lf 3195149) (lf 8117504250012521594950) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414894044227608580) (lf 918828887084285996) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 6107521091) (lf 8486511192379956658252) (lf 6107521091) (lf 6107521091)) (node (lf 9150666052579047833768) (lf 9529950222) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3293509)) (node (node (lf 33538124898341) (lf 918829986595913774) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396716473473078755400) (lf 1022405085738827788) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856913457) (lf 90170288537626) (lf 62129856913457) (lf 62129856913457)) (lf 3506547))) (node (node (node (lf 10403029131) (lf 102258474139655) (lf 10403029131) (lf 10403029131)) (node (lf 31339772698647) (lf 1117010363385823284) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885001) (lf 1022435873809694758) (lf 16711885001) (lf 16711885001)) (node (lf 136905775456473) (lf 990888681219260464) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3959644179) (lf 136348502523994) (lf 3959644179) (lf 3959644179)) (node (lf 97926681079912863791333380) (lf 918836584605384762) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8707908163813707907236) (lf 855766401967898636) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522847) (lf 14899937368) (lf 3522847) (lf 3522847))) (node (node (lf 88859811120682653817520134) (lf 9371783753541599313964) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458639373) (lf 1035945568885227606) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941707) (lf 8117261029244364079126) (lf 1941707) (lf 1941707)) (lf 3424599)) (node (node (lf 1062946280693907596) (lf 9150422825756193669166) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085556881) (lf 1022407284896333838) (lf 123709085556881) (lf 123709085556881)) (node (lf 8892402629997261095088) (lf 120956614574106) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3506557)))) (node (node (node (node (lf 548875) (lf 94567060422700) (lf 548875) (lf 548875)) (node (lf 105015105872015) (lf 8412724199592309817390) (lf 105015105872015) (lf 105015105872015)) (node (lf 1810629) (lf 1022425977131155478) (lf 1810629) (lf 1810629)) (node (lf 2023651) (lf 114359947362336) (lf 2023651) (lf 2023651))) (node (node (lf 918828891648401546) (lf 102263641817146) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 33539064422427) (lf 1117024657037197364) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202833862871) (lf 124807723647036) (lf 140202833862871) (lf 140202833862871)) (node (lf 1711431637323710524) (lf 14899675192) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1812127759) (lf 1117024657037197319) (lf 1812127759) (lf 1812127759)) (node (lf 14430036163) (lf 8412724206189379584058) (lf 14430036163) (lf 14430036163)) (node (lf 62129454243913) (lf 108861046964236) (lf 62129454243913) (lf 62129454243913)) (lf 3260721)) (node (node (lf 12416524455) (lf 1144008871808548908) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898083468) (lf 1080989262411497562) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893005) (lf 8117396137233185439766) (lf 893005) (lf 893005)) (lf 3514795))) (node (node (node (lf 319495) (lf 95666572050478) (lf 319495) (lf 319495)) (node (lf 11879702701) (lf 117653515976756) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415303) (lf 124805307662368) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564533) (lf 8117459195324550135844) (lf 7852564533) (lf 7852564533))) (node (node (lf 5436219409) (lf 1026932871938015237) (lf 5436219409) (lf 5436219409)) (node (lf 4094124077) (lf 1080976068271767606) (lf 4094124077) (lf 4094124077)) (node (lf 123710025179297) (lf 15235317828) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293443) (lf 13960200272) (lf 3293443) (lf 3293443))) (node (node (lf 11476967587) (lf 94561624293420) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 8412679180088710447180) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915945) (lf 84671925010446) (lf 136904835915945) (lf 136904835915945)) (lf 3473723)) (node (node (lf 3959775243) (lf 95661135921198) (lf 3959775243) (lf 3959775243)) (node (lf 999913480043151502) (lf 9150666047623862812768) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8523735087) (lf 114359276273686) (lf 8523735087) (lf 8523735087)) (lf 3506539))) (node (node (node (lf 1384583) (lf 9060433972) (lf 1384583) (lf 1384583)) (node (lf 3959873587) (lf 963882476215304244) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769369) (lf 1022431475628900388) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130791) (lf 108862791794726) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838659603) (lf 1117010363385823239) (lf 5838659603) (lf 5838659603)) (node (lf 104465954111648) (lf 1080987063388209206) (lf 104465954111648) (lf 104465954111648)) (node (lf 1859779) (lf 16846094424) (lf 1859779) (lf 1859779)) (node (lf 3326221) (lf 8560280150977884684358) (lf 3326221) (lf 3326221))) (node (node (lf 1026915284316102818) (lf 1026915279751790636) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13758980235) (lf 8486529206778466173004) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 12751847438) (lf 893003) (lf 893003)) (lf 3227975)) (node (node (lf 33538124849165) (lf 1026916379263418414) (lf 33538124849165) (lf 33538124849165)) (node (lf 101553901350691461164236816) (lf 1022418279878557708) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510795824) (lf 101165404979226) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3408249))) (node (node (node (lf 11476787339) (lf 9060433974) (lf 11476787339) (lf 11476787339)) (node (lf 11437512780695877238806) (lf 126450683035700) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558296054712647754) (lf 16845684774) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 136904835801273) (lf 107763951239216) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12550627467) (lf 1035951066443415557) (lf 12550627467) (lf 12550627467)) (node (lf 13758931139) (lf 8855355991966666555450) (lf 13758931139) (lf 13758931139)) (node (lf 57731273252903) (lf 999883789067042828) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195173) (lf 15571075176) (lf 3195173) (lf 3195173))) (node (node (lf 1035920284480454790) (lf 8412634126500250615852) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939109294114947084) (lf 8412724221582542372950) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958091) (lf 855771900197208086) (lf 1958091) (lf 1958091)) (lf 3227993)) (node (node (lf 26941189349415) (lf 8265060175009817395246) (lf 26941189349415) (lf 26941189349415)) (node (lf 8855446076609772716176) (lf 124804099702798) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974965) (lf 90170691190816) (lf 974965) (lf 974965)) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 1035922479140667397) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715651726) (lf 8486529190285791756334) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 124809469149206) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 1044957170078908448) (lf 2056403) (lf 2056403))) (node (node (lf 11745239183) (lf 1035930177937129530) (lf 11745239183) (lf 11745239183)) (node (lf 11584825526706189451290) (lf 963872580610506806) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1843297) (lf 124809334456380) (lf 1843297) (lf 1843297)) (node (lf 25636626550) (lf 14899724348) (lf 25636626550) (lf 25636626550))) (node (node (lf 157231907782670) (lf 1144050653854679160) (lf 157231907782670) (lf 157231907782670)) (node (lf 8486466154191170060422) (lf 9371954898024021098554) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 999920072951300108) (lf 66528037642341) (lf 66528037642341)) (lf 3359031)) (node (node (lf 15637749925) (lf 9150593961442522431532) (lf 15637749925) (lf 15637749925)) (node (lf 14027382927) (lf 1117019159478976602) (lf 14027382927) (lf 14027382927)) (node (lf 16175177933) (lf 990874387568099350) (lf 16175177933) (lf 16175177933)) (lf 3457381))) (node (node (node (lf 1368199) (lf 1035923580867362862) (lf 1368199) (lf 1368199)) (node (lf 16174686383) (lf 131948911968308) (lf 16174686383) (lf 16174686383)) (node (lf 9076798002144061571270) (lf 1022435873407041568) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 14899511332) (lf 2023543) (lf 2023543))) (node (node (lf 14026940559) (lf 1035940073541779532) (lf 14026940559) (lf 14026940559)) (node (lf 17114325179) (lf 1008923970718318646) (lf 17114325179) (lf 17114325179)) (node (lf 1013431976714764496) (lf 1044959921408114758) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3383707) (lf 1818814) (lf 3383707) (lf 3383707))) (node (node (lf 12013887651) (lf 94564040212524) (lf 12013887651) (lf 12013887651)) (node (lf 14027399365) (lf 9371909871923351961676) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899593) (lf 87970459942926) (lf 136904835899593) (lf 136904835899593)) (lf 3244349)) (node (node (lf 11611234443) (lf 95663551840302) (lf 11611234443) (lf 11611234443)) (node (lf 1071978770662473870) (lf 9150666049822886068324) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194287) (lf 120956346138646) (lf 16175194287) (lf 16175194287)) (lf 3408241))) (node (node (node (lf 1646761) (lf 126450682724357) (lf 1646761) (lf 1646761)) (node (lf 12483715234) (lf 1035940071326974004) (lf 12483715234) (lf 12483715234)) (node (lf 15101272279) (lf 1044959919126413348) (lf 15101272279) (lf 15101272279)) (node (lf 16577781975) (lf 999920074696130598) (lf 16577781975) (lf 16577781975))) (node (node (lf 14362534022) (lf 1144031962157006934) (lf 14362534022) (lf 14362534022)) (node (lf 13356277955) (lf 1080989262411497526) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 16846127196) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293455) (lf 118761215164496) (lf 3293455) (lf 3293455))) (node (node (lf 1368103) (lf 1144008871808253996) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 8855473095452583051340) (lf 51132727140427) (lf 51132727140427)) (node (lf 909355) (lf 114358739402766) (lf 909355) (lf 909355)) (lf 3375437)) (node (node (lf 90673421238059478307651596) (lf 1144009971319881774) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027432081) (lf 1022435872064864268) (lf 14027432081) (lf 14027432081)) (node (lf 132507192074417) (lf 882809990904578074) (lf 132507192074417) (lf 132507192074417)) (lf 3539321))) (node (node (node (lf 7453250302387237781643) (lf 126452897726518) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279136309) (lf 1026943867054456884) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558295504352788506) (lf 1022425978875985968) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 9187586568371679461560) (lf 999920075367219248) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14832378011) (lf 1144037459715145824) (lf 14832378011) (lf 14832378011)) (node (lf 125907840344261) (lf 8265105217603160948794) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777063) (lf 87970325725196) (lf 131407277777063) (lf 131407277777063)) (lf 3227943)) (node (node (lf 2751782949) (lf 963864884297777196) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849485) (lf 8486529212276024311894) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056395) (lf 8117306065240637866006) (lf 2056395) (lf 2056395)) (lf 3359067)) (node (node (lf 11142328842871013457958) (lf 9371864819434403758126) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 6107586579) (lf 1022438071222370318) (lf 6107586579) (lf 6107586579)) (node (lf 974947) (lf 855780696961450016) (lf 974947) (lf 974947)) (lf 3539327)))) (node (node (node (node (lf 1597603) (lf 1144008871808172039) (lf 1597603) (lf 1597603)) (node (lf 26941189365801) (lf 8855473078959908634670) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104419557713788998) (lf 1022405086678351898) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1728691) (lf 999895885305741348) (lf 1728691) (lf 1728691))) (node (node (lf 2214731791) (lf 1144016568389681159) (lf 2214731791) (lf 2214731791)) (node (lf 105015911211163) (lf 1035930175722176566) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287299617) (lf 1859644) (lf 53332287299617) (lf 53332287299617)) (node (lf 140203773386943) (lf 13959299132) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1297089471455625232) (lf 7527055302971760164908) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973286983) (lf 8855473085556978401338) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642281) (lf 855766402102116366) (lf 66528037642281) (lf 66528037642281)) (lf 3522871)) (node (node (lf 8560118009301034123428) (lf 9150611975841031946284) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14966939847) (lf 1144050653250650202) (lf 14966939847) (lf 14966939847)) (node (lf 15906480301) (lf 936853186164686870) (lf 15906480301) (lf 15906480301)) (lf 3424615))) (node (node (node (lf 204817) (lf 1144009971924451374) (lf 204817) (lf 204817)) (node (lf 16174686381) (lf 963872580610506804) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061472918) (lf 10738229280) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 7305739406784581795878) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027071633) (lf 1117004866834595916) (lf 14027071633) (lf 14027071633)) (node (lf 12819308721) (lf 1117010363385823286) (lf 12819308721) (lf 12819308721)) (node (lf 1013431976446263456) (lf 1022438075651555408) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260681) (lf 114362363281476) (lf 3260681) (lf 3260681))) (node (node (lf 55528894341157) (lf 1080958476085526572) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 1080976068271882316) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063176) (lf 8117396132835138928654) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3547567)) (node (node (lf 12550758539) (lf 1080959575597154350) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192781) (lf 9372063014101892137072) (lf 62128917192781) (lf 62128917192781)) (node (lf 2089199) (lf 855771900465643546) (lf 2089199) (lf 2089199)) (lf 3359091))) (node (node (node (lf 1812045835) (lf 139646432870405) (lf 1812045835) (lf 1812045835)) (node (lf 11363716799950966136882) (lf 117653784674356) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 136904298930391) (lf 124805710315558) (lf 136904298930391) (lf 136904298930391)) (node (lf 66527500640313) (lf 127554489745446) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825475609) (lf 125353386082394) (lf 3825475609) (lf 3825475609)) (node (lf 8338874188302428700867) (lf 1117019159478976566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132901) (lf 15571116136) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277079) (lf 14899871824) (lf 3277079) (lf 3277079))) (node (node (lf 56628003266595) (lf 8264979109117012951084) (lf 56628003266595) (lf 56628003266595)) (node (lf 51132458688525) (lf 9372026965513663807564) (lf 51132458688525) (lf 51132458688525)) (node (lf 13355938164704931299370) (lf 120955809267726) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3260753)) (node (node (lf 130304007577765) (lf 8264979110216524578862) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206673) (lf 15234859020) (lf 15101206673) (lf 15101206673)) (node (lf 132507057660081) (lf 12751945754) (lf 132507057660081) (lf 132507057660081)) (lf 3391869))) (node (node (node (lf 9887797121270128132100) (lf 136347495350277) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 66524279119897) (lf 1144037459110920244) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241869901) (lf 124809469362224) (lf 6241869901) (lf 6241869901)) (node (lf 2056379) (lf 1044936275599523896) (lf 2056379) (lf 2056379))) (node (node (lf 1319053) (lf 1117018060974129252) (lf 1319053) (lf 1319053)) (node (lf 1630279) (lf 9150548933142830039098) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 91268860657676) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457325)) (node (node (lf 3288670245) (lf 8855401020266358947884) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301325) (lf 9372026971011221946454) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 855775198732140566) (lf 1941613) (lf 1941613)) (lf 3490139)) (node (node (lf 97318524510375) (lf 8855401021365870575662) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564352197) (lf 16845488142) (lf 14564352197) (lf 14564352197)) (node (lf 679987) (lf 122056528592928) (lf 679987) (lf 679987)) (lf 139647037456389))))))
set_option maxRecDepth 524288 in
private def p35281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x328442a80bb03ce416482a8a44a0b30ab482c48559e7a22541568854a0bf0f8402c505d817e0162827c60d0c0a19cc29e853b209d416e08c82d0a09f328482782ad20b9413e2b6867f112a413c82d8058a0bb15e482c505b8bd202fc168505990aa0abc02c90411276415e04381e6a0ab0ac44b0505387c217a246fc8df00b141464768058a09f2254820504d9e3a1c62825c45509ef012c27b8770a08b411435e50498652038424f8455079e411e3b790458f961d72378c7cb0de1410e05b8058a08309141218058a07f06941578294a07b08c481dc5b7042d40e614a873308ed40de0db81b3004140d616e82d7082940ce12780ed1e1211c4399c7330e7e1e02818c67d0ca616e435150118c964042150c2a10d4540be3e98766a05b0664815c0c100b140a639f8732a04f08bc1095025845e085a38ec71d20471ef43d05021862a13f280fc7eb0e521a5480ec5fb0521406e3218692a0333cc43ee501787e611ba80ac0ed08e5404e3f08788a02303441374fad8f1a3eb2807c60b04aa403620a900b85de0082804c5c30af9401e1df84a4a00b0f541d850038b5e1e3434c500186960e127ffc33b00b13ff627b804a9ff71bac391c7cb0e453fe60cb85468ee71dcc393c7850e4d3fde1f984209fb7115c7ed4ff588ae12ea7f9c5970bc53fc62d386b68543184c1504fef8b6e17a27f6c7ad0abd3fae2d986a09fd303446dd4fe78caa1a82359c6b30fbd3f961a2858f1f353f8e33f81bb056a0a927f0c1bb0af93f7e17d83848d6f1e3435b8fac9fbb0f4c25c4fc99f921d9a7edc3f908751dde2cf87769fb306d43bbc08d03cd1ade3bb86930d6e17bc3ee86869faf1fb43bb4fad88e611c42aa8fac9f9b1de43ef8fcc9fab1e242524fd38a8228e27e8c5b30d4d3f3e0688da48f1b1fac3f786b70d661f743bc8fcc8d6b1ad43c64fcd88e611c42a785f30d0d35fe138821d058d0fee1fd8020887f03440b08d7e887310fc30884389f9716bc79d4fc98fa61fc27e3c6871f223f1632085ab0d293f0e26284f49f8313342dd83150cae14127dfc34b1f413ef60c8818b09c93dee2b9819103163dea7ddc4cd09a205b27dccfb90abd1e9e3bb87a708de17f42af47a98d6e1e9c2af47058abe07dc3d487e10e093bee265860b1df63d340c884e49f731ebc237877f8d6a1dfa7dbc5910d113ed63f08778869b0d3c1a680209f670d4c1a880209e533ca43bc4fb18a1213ca7d7cf8d0fe13eb62fc86929f57133c26880209f531f943acc7bd0eb13e9e2e68fa58fbe1f843db4fa39dee1ed2381c5871f12173438187ed0f693e862cf8f5e9f3f0fcc06884249f3b0d147cdc7ef0d661de43f586b70fba11fc34385f308dd3e662d386949ef7159c7bd4f97826a05ca7cac09107613e4e265859d1ebd3e467ba87ea9f1f1c1c7c6c7d30f3d3e2e0d481f69f13068c11181f69f0f15c42b682a08ed31e843de87689edf1a6c7b781f69f0b157c3be87bd0f593e0e04681e89f03093c1484f7f83523df612782989ef718d42724f7988de0dbc3bb87ed0ead3dde3bb8f758fda1f727b9c69b1ede07ea7b8c7bd0e113dbe38487bd0fe53db60b585bd02dd3dae141804b0e4a13de3d986be840f00dc27b820702d93da60c5812d02a13d9e01b818d040605aa7b2c7db0dd100f6020803d00be01ea213c427085618827b1c18d0316078a7b0c59b0b2e150a7afc67f036a15f27aec5bb069615f27adc037031e0162000c00d000206040a04f598fb61c2a7abc039066a01627aace1b0b92383a7a9c2bf1bf53d46266867d0ca61882377c7db0ddd3d360c58f4c9e9f0b047264f4d806e04b40b74f4b84063d2601b818d02e11d2e3ec874a9e8f19f43268f3e9e8b0f8c02c472b8532045c39587e10dc53d0e7a0847305261ddc2fa86b70fba1a3a7a0c7290e621adc35a87dd0efe11c423985f30a9e1a3a79fc5c105721a8a79ec28700b13cee322869a9e730cfc02c4f379e6e1a3c3ee86b70e521efc148855b0c013cde2a685510c020a4479ac7c30fa61cb2799c46509753cc63f687289e5f093c32282991e5b3c7c34a4f2b9de61282794c6b30fdd3c1e33f8f069e33130c317858d1e313c9e26584e29347268c5de4f23867219c2784c0ed05313bce77b87869de3034408849a393462c7c77886b70fba3bcc7844f118aa20a42784cf231e221a2a778c7290fd61a5c34c85fb0aae0a640768b949347268c3ee86b70fd63bc24d1cf091e4e268a77ac4cb05f613aa4d1c9a31e46039479485ef0be61a5c3f786b3172a1de423849a38cfe0a9c0da89a31e463bd2794c0e51e461a1c2a5854f0d321fbc3598b950ef211ca793c29d05362a243168f2513463c8c343857f0b1e2d5c04681e70586122c0834f258c5a164415886889e133bc454487ef0c5a1acc3bc8f231e122e52791c47d17293c8634b86990bde152c3444f1f8fde3c763f0872a9e3709341484f19827e136a78bc7dd1e2b1adc3f586969e2719fc1504f11855a2a22787c7770ef21adc35987dd0fde3c363438f0b8a961a4a784c67f1de21fac35b87dd0d0e153c2c8847313460394783c1b505493c1607681a908e217fc14c4f038b5e3c060d186951dff157c3f787e10f513bf6312858f0d113bee12a816e9df303b414a4ef78fda1faa77ac5910d0e3bce3168a889de32b742a0c6450d2d14fe29f80570a81) (ReplayFast.packedGroup 6 0x197c6be8e549c83132c7218d7d8c6a3ef2271c4cb08d618d424b84e31f7a35f41798e531b0a036c18b80af1102393a71fcfbd0d7935f6265863509c63ef41798e411afa0c5c05780cd110238fa030c0611af7141c33c844315ba13bc55e864713a61bfc571869b0fe21f4c3b38729883e0fcc56346ff8c9a0b4e319867280c32b744e9815f09de05f40ab85070b5a131455e887b10f2035c570850f0d7a142c2898053033e07cc0f78ad70276052c51b8953056216441108d891af63c9406d80cf0fca1f7402587bd0fda1ae437f87ad0e521fac3ec81d90abe3c6c7e286ab00c22a845718013056e0b4c18b8eac9b13349c60d8c1d00e11afe35f80ab015e383a6bdcd411d0e144604c801d062d143e2a3850f02e2035c02c85111af6362473e4d7b97762b845128d7b16f9362606b81710a8e438435ecadd0a162b5c2658e3d09de3624738451181ae05c42888bbb15c2289486d8b7c8a2321fc0c3809b01ae05c4288887910f62b7455e89d30a26433c6c28e531c86033432f804b1caa1af423587cb092e1d741e650cf95ba144c55e8187013613bc0f990450cbe434c35f80df019a35d235fc87b10f2012c35e86bf0f961ecc3868725219d434e0598d5908d612bc16d50cf845a0a041678f2505621f743f687290fd63c6c7e28aa1056e2b8a822cd411d0e0e9c747451190fe035c0b88e63208a14446c98277137d41160b081f316f203448738d269cc7390c32f90d71ca9362631a831705ae138a43fc1710a8e21fc4e990e91cbd220618e904490ff05c42a390dc8a2303444ff450fa19e05c406b8059013636244ea8adf10fe22047318e7d0a1e144473290d91b15398e06b8d89110221fc56f809b1cc608940f990d30b92143c7448daf21b3036c7b550d381ae2afc440887f01363b847488dbd21a6358c06d846b01623dac1de8ab1069612141c54d89a1b2437c6c450d99cc6437c74882671b7901c604c806f00e215f2867c17121c6016486c90cf1cfa320c286851715aa18d420584e2a1b3438c73190d90a1a17244e881f321ce355a86cc0d721ca274486c8abaa1cb4394874c1f31ac6439e05982d0a1cb18ec06b862521ca110c23586610f9a1fb43f58eef1f3212444eb50e5939236f48698ee9021a111c7aa81271399438e86e80d721bf437c870ce3d1cca099c6c550df9cc6172474482671b5d437672f8e9104ce035c6de4e639cbe17247294e3b9ac6042c6f64d899c76398c1338d88a1b705840688d84a1b307cc86990d788d6435609382d0a1a736f47748d6308363bbc1d38ed4a1a3111c6d84d7b81a205846bd50cf9cfa39d432f8e6485b70ed41d982db062d0b7618b84cf05ba1882866c575037e06f431090cb87fa0082864ce011d3e127c75050c78aea15cc03b8faaa18b16ac27950c38c0e183c33850c1806600dc10a50bf8c6214c433850bd8b1a04fc0e950218ca216d42668527204142ee01c84388d3716b4320869aa0a7090482950b99a9e07cc7264f238c623c8c27150b78ca210ec3048674a0d71944319845b0ce919ee00e835320d519e633c86030cf542d626090b388d201626e0c5b506960eca6b8c04f002e0542699cdc11ae2043c69950b18b6a0f542f450af8c66119c33850538b6a414a856c5b50a760f6c2f150ab9dee1e42809c4c50b5a192485547dfa0261f7a855c16109e542a60b08e44a14f18ac2c48688a147133485150a58c9a422238dc64b01a21f4c38d826a9eeb1ef437f47a79eea1e9a78dc1a91e35428e293864f2105427684e8157214308740fb509f8b6a0f742f4509d8a4e16c42f2509b87e611c280fc6891eea407a84cc57b0719425e12b8620a12b06a41485093847e07aa848c5710bd1423e7b8872e9e6b3cd4300508d82ee31aa838d0710095422e0259071010142262d986a2a10f16d41ee85e2a10b16d42f250838b6213fa840c65108be19c283fc5b7046e179283ec4cb0c6214c4271507b88f640523cbc7bd0f2d41e62d584f0a0b31f2c35e804aa08b0f3440cd0450095185e17f83b08aef416440c853d0ada185c2f48577048a016265dc7950fa61f8a36cc7d90db11f063f087c10c01185e40c905907c2185a413c2ad055e201230bc60d0c0a209c33a85e11e7a333c64286170c1a15e42b68035006600dc01c8c1d17fe31bc10a8cbb087a07cc20d882c9eb311fc5a646c78d8e3d641165077855a257a83ac943055a259a839c04b00f641c682786ba8edf1dbc3e5906f8dd6047a413c3e10cde178429e882700b141b623f847d1159209e2b680330af200dc10a8035191a321460e8bff18de099c0f988269ecb3d94363506b862e0eda834c3ed00b1419e3e9871aa0cb18bc3e1c7d30f861802831c7cb0edd1b463ec86d090ab19042d588550879418632085ab0762215617f869b1f5e13c23b4c647083e1da427845778aee15b442a504f8fb61b1a44bc0bd00b1215601980390761206642a90590ada17942f180c10c0a183433981990c2a15b433f80591eb6005c01c84ff047e0afc8279061112e216440c813f055a3892830cce118de13bc65d4855a0b21854306856d0c0a215429885e50bc619cc27281990182016400b904f833208fc0a64855a0b215b48278855033214f42f250598c1a15b4302853b0bc6415619e867090ab413c82a867f1942091442a5055a09e15e42b6867f0bd2)) (q (ReplayFast.packedGroup 6 0x1a9e33e86a68d4319f435045058cfa1aa20b8c03702e10aa633f82a88273134409c42df899e0b7a281c4cd0a09035e01a80d6813300cc04c40d5806a0352272c4cb09c913a626584e88a03133428144ff899a140227ec4cd09fd13ae26684fc854719fc15142a58cfe0a92153c67f054d139e26584e689bf132c275444b8b2a41f20afc0371f75018656e89d300c215842b3857f02be112c28386ff15c2142c56b859b0b3a2abc4a981a315c218944e98add0b5a137c2488acf158e12041a287a70d0d137e57089d301ae0b6c1d68317003a007c04c81731cba433c73d444b82be1c242258ae10ace15844e98abd09be11ac56784471dce1abc758444b80a6112c2a38e7c8e1315942b089d3157a193435086a30d5f12445678ac708fa1abc4a981a30d7a0adc55046bd855e13d2357c47d0afe16742cf8ad7155e18ac288c3450d0e3ddc80b44f581da3d0477c44df89220b6c28883ac8897014c43f415f8afe158456e8abd0c8e13144e980d715c61a6c3f587ed0fba057c283844b02ae35ec57086250a161a1c56b859b0b3a138c557895300b23c0c86783571ce5112e3f987bd0f421c242bf85670ac2191c2d684c509ea0bfc1d8809103fa15740d189530b3e2abc7cd8ac682bf2b744e98ae30d361fcc3de87a10fd61fb43e686470b5a131443d887909e243140ad815f15c21894330844b0836111c642415f8ace2b7426289d315c6158432385ad0d361fcc3de87a120c20244862815f02b613c4181870910f621e432c84df1cca362c0fc80cd019e06ac00986af0a1f1c9c14144df90f221ec56e864713a616b4571869b0fe61ef43d084c509e20c04862815b0cb2143c2b3856120c21eb43f587ed0fba1e442bf81ef0abe1af40298c8d01623d842a18aaf0b3a137c24089530d1a1ca60e681c919f51af602c80990a72019456b862b09ae1a1c170847906b60e1c557406195ba2af432380d700c21af42df8ae31f8a1fc43e987671afa141c33c84430e52035c56e8abd0d7a16fc6be89d315c63f143f987bd0e1219642d6887b10f20c842778ce11cca362c0fd8189019a3622670c0d715ba2af435e85bf1afa13bc190865910f621e40c38ce100a605c486c8e4299c3035c56e8abd0d7a16fc6be818709de0c8417f89d315c63f143f987bd0e1219642b785ad00b2338404883af0a0e19e424a84af05a133864e981fd0346254c2b8887b10f233847b180af1ca535f64e98ae31f8a1fcc3de87a10cb2191c2d684c510f621e427890c50602056c6be8e651b1639ec06683ab1a7a36260498f6a9afb21e443d865913a62b8c2628fc50fe61ef43d08647218a056c2d684f10602143c0f981ef0dc62b5c29c80590136338667083ab1a82434c69346bd8ad62b7455e864713a616b4262887b10f2035c57086250b7e2b8c7e287eb0fe61fb43de87cd0f421af427886610cc64314071841b088e056c642cdaf1c7e362a35ecadd13a62b8c7e287f10fa61d9c3f587ed0fba2b8435e8c8502e2398c02c4c8595c22b742858ad70a0e35f427146bd95c22b742838abd0c8e055c27786bd03e6411432f872889c7067c0a5879e80c32b7455e864713a616b4262887b10f2035c03084e30cb2044c5718fc50fe61ef43d090c509e2056c1808d891cca39cc6428d8b190603347b5809b014601c469e4d8981ae21e443d8abd0cb2274c57184c50c8e3f143f987bd0f4243140ad85ad09e20c0428781ef0dc62b5c29c8059191a125c04d849519c336ec8698e8e991b4354567479f92a63c9451b46e39f8a1fcc3de87ad0fd61fb43c884c50b1218ac26b8fc70abe0b8423c835b06860e14557450f9dc23a4473e90d71b79044e55e80d70cfa193435084910a1e2b3c5638d8b08fa39e4089810d021e37ec07b8dca822711f433e864d0225143e33e864d0d422b7432389d30b5a13142488acf158e0fcc23e850f03e613cc3ce87e10ef23f34237810f0686361460d857d026605ca287c67d0c9a1a842488acf158e11f4089c6a3056e2a840768fcd0fc21b8c82d811289c7018456e8abd0c8e274c2d684c501ae2b84287862500a605d4646853f0996362467084f30f361e7c3f687d30f9a1fc43308fc5088e2b8c2718ace9b132b7426289d3157a21ec43c80d71ce632146c58071019a34f416d80931b12125c271888115c639c41cf90609b132b8455e846b159e111c73a4ce195c22b7455e864713a616b426280d703e636246708ae30d361fac3f987ed0f7a1f343d08661083613c2670cae1157a19f4271807108d62b3c2238d58991b191c2d684c519c2337c73e8dbd00e2358c0f98e5f09e605cc3cd801f0fda0c5c3e68ed508361982271c67d09221a8416d860f00e1018603084e3191a38f46428c8302e23d340b981331c42007c2be8f7b06962b5c17e84d51cdd323632c8abd10f621e406b8187191a014c04d81711ca6390c6c2832b21a532360c386590a0e2b7455e864713a616b4262887b10f2035c64686ff15c61a6c3f987bd0f4213d417f832121b205cc00d809907620d2c86dcac71fca2aba86cce531b0a435e05790d3819a3daa646c9d315ba32347218c8b02e604cc2be86ff06962b8c5638aaf1c833f9434d46ab8d56004a71fc0af1101138e0308507157a2b7443d887901ae2b84287850b0a2a2b5c2658e4109c618d471f4e4195ba142c56b84cb1c82) (ReplayFast.packedGroup 6 0x44c060819b00b13d261f9847f1ceb0d1423740cf8c9a16fc24886a080c30184067887b8caa124c7314879832605523f6c19b0a851e7e11e823900b11b8e06a844089c7035421d40cf80c22b7406784e31e920b6c57089d315c61a6c3f786b30fe21e543f990230c4a1b8c3f6850b15ae18d43cf8ae31e4e12347b08ace8fdb274c571869b0fe63dc42d681ab1cea397421884ef1da51b8e571864113a616b443c8e911dc213cc2788eb90cc2056c16180e31c3602b424f87ec89c7033c57089d315c62b7434d87ef0d661fcc3cb84e30ac2158c2b3857f0c4a1a247e386e30f3f16743cf46e395c22b7429f8ad70a16135c26c8ee11d7239f41b081c9057a2abc7d089528c0b0d1423944e3819e2b8403089d315c62b7434d87f32046189430286e315ae138c5678e53155e145631a851385f63c9a271cadd019e2b844e98ae30c821a6c3f990230fe21e543f786b300c218143718ad709c6144c28a8a371e4a21ec2468e7490f7189443c887b0886199413f848d1cf63b7c05786bf8d761c4411644e38c4a16b443e8e911dc213cc27886611cfa061418e815701c607cc35f84e31ac602cc02c46e38c8216b428586e309e607bc73e460595c2189456e869b0fea1b943f887950fe6408c32085ad0a0e14fc2a384f309e219840cb82ff08861814567863509be3d8617d8aaf1ca7163c2408fc68c0b123421c8e7b097e03240f981190229139e06a8438819f41ac030c061019e0b6c5708625157a035c56e89d30b5a13143028f610a162b5c27385610afe16742cd8953155e068c72986a7056e3a9c7b1c2af1541139e56e8ae10a162b5c16d8f491ec63db416d8ae1157a16fc2488acf08d6111c7658317073e39bc00f84e69edb2b8417f84ef1c86197c248846b1df53d8e7a48add1cc6397430184ef1e4e39bc7694f6195c22af47778dbd1ec2106c774849108d53d8656e8abd0c8e13c481184910faa2b3c791c4470cc11f660d482988c0b18947a48add157a191c06b89d30b5a1314571869b0fe61fc43ec8f7120461e540d583030a1613bc56b8f23074a0c5c1cf8e6f003e139c2ce859b0afe254c5578fc71e060d5c1ad8ebe89cf132c79384e70c0a064c2be81db02993c8e4e98ead1b5a3c8c1618d530ed3043470643038c8e13c4330841b1b790b6e0cd85468357274c75b8dbb1e460b0c6b0810d1c31069e3268e62819f018456e8abd0c8e274c2d684c510fa21e443d82db0c9a398c2df86ff0922141c0cd8543158e2b3c02c863107e611f404d80b50cea110c3b482ff06020c0c1d883430696405c557877d0ef61dfc2c79023205e1b0c2798ff70356069c0ad80ce9ea740bc20f42db8cb2018456e8abd01ae274c2d68ae30d361fcc7b882db1ea6141c7b047d9843a39343ec8d85058604346f84f5393a621e443d8e8f1d6e3b7c6dd818905860cac0668f231c323dac04f8d6085b7274c5718add0d361fcc8118061157a191c2d6887d09e20bfc16d8f5300b2066c7b0c67908ca12527a9c0bd092a119479fc4c1158e3f942428aae85b7274c5718add0d361fcc7b885ad10fa3c8c16d83af8ade0eba791c21d10fa024405a81f900b2068c11c895280c321f40304efb9caa13bc7654e759d1e197c7734e6f85ae0c5a731c5bf0d41394e2488ac7159e0fcc1a2847b1f7122062858660819f033406786ab0d611fb601888808fc3008c84546bd834a1af2038c03300e119ee00a867a8ed313143b447db87d641a2381c2230e051f662d78f728fa7132c79147d1815a4122150c67d05411f2e2c18f9c8f93131486247c7898a41e23e2c59921251efe0cc88968f7b00dc77d47b38b523e223d5c59f1f051e6e1608f5289af130c26b44f1898a13c20a1c025028505160128144828300940a042e7804e0b9a172c02705c90ba601382e880ff008c03f407b804601ea03ec02300f90206011808081a700b40694095805602520b2c02f02c9059e017816682c700bc0b142eb804e0baa0a3c025028d0c1e0188306861300c4184430580620c12279c4c509e51e4e3f087928f1f1fb43d547638fda1e6a3afc7ed0ec51c5e3f687168dc31fb437046f98f661be2379c7b30de51b2e3d986ca8e1f1ecc38747518f661d7a3a7c7b30ea11d163e587448def1f2c37b46dd8f961b7239fc7cb0e9d1c7e39f871e8e031cfc38046e78e7e1b9a3b5c78f0ed51b963c786e48f771ef47f647a58f7a1eea3cac7d30fa11c563e987148e931f4c3ca473d8e7a1d223bac73d0ee91d8639e87608eab1cf43aa47858f0a1e9239dc7850e751c463c287108df71e1437d46f58f0a1bd2356c7db0d591d0e3ed87428e6b1f6c39a46ab8fb21aaa300c7c90c011ec63e386008f5f1f1430047ab8f7e18022afc7b10abd1b0e3d7855e8d831eac2af404b8d86012a35dc6c100951ae635d804a8d631ae402540138d62004a356c6ad002538fe2d284c51f611de607682930bfe0a542ae85fb0aae1a4c3f787e10ef211da26cc4c309b1136e26184da9b8316648294d898cfa42926bec67d211135ee266908299c30f546e04c8d8b2e42c2642c59f1fb121fe0d8903c8fd719f47e847ad8cfa3faa3d3c67d1fcd1e8601b8f96840f06341034767806e3db2384c4cb1f791aa633e8f3e82d700dc0b5416d806e05b20b7c03702dd05ce01b8172862f00e418b46a58cfa1a92351c67d0d45))) (q (q (ReplayFast.packedGroup 6 0x3d843f3510582121082881c6892203406414950ff8b72194c199834109d5439e2dc86530a0613ac0c88548a1cb048c26050dd88d214b43384fbb87f2105279fc1091b4d2b760bf909288bb1acc34385890c6a2b5a1e3c19102d50c0e3f3868685ef04d40b5406180c23cfc1ec8ac7092e0c0c56e8edf08ba2af486e8ae11f76134c18c8fb9155e0f1c17b875d1d8a1d1417550dd834e2b8c8728fc488bb3cfc181806115ba3e5c22e8ae321ce3f127b6cfb508dd3cfe567830300c22b745638f3f15c2414c7e28ae31f2e2af47b6844706823b9a79fcac7159e0c0c56e81a715c6414c7e24f3785ca1cf402545158c4e135a181c06115ba145479b8abd01ae3cfc570849107b22b8c56385ab1f8a3ee43f987f1155e408c3ca834b06060bdc2cd848507093cfe28a806115ba11a42488ae31f8a0f6479f8ac709563f94557834b05ea03fc1c34fed87c643ba79bc48d0a2b2b745678f3715c218ec3128515157a111c7f68ae31f8a1fc43f787950d6619847e690dc9fdb145455e8f3715c22b3c030805700aa19f42df8ac71eda3ee419f853f1eae0d0455784cb1fda166c1a590fd80e20ec287dc7630f99145679b8ae1159e018456e849315c62b1c7e28fd90a2a3f942b0856f07320cec55790f589160e1279bcadd21ea2af43238495159e19342df86a3158e0fcc79b50f99c22383420d8d74a1ef1acc3b250f5a1e601823e9c5370fa543ce328846100ae01541fc90af1eae3e6a878c47921df049426050ed8b360bdc79350eb8f821fba3d8c77f0f61436e03680989f7b18cc23386749f37035421e408b8d661f3a030cadd21b62b8431d808b1f3601841388fbd1f2e2b8c7e287f10f2a1894332844321cd436e0458f9b21b62b8c56e8fc5158e439623290e4a1d3435c33850e7958e43967f28aaf21bf0f4c24284b6a1b73e6c0d350d39e7a3e2687083df097d022e7cd8061159e022c86f8ae31f2e3e22045cacf1f3601840d3808b15c53e6e030827115ba434c8728ae10c7612445718fc50fe21e5431286631f36436a872d0d300c22b742488ae31f8a2b1c871c87d1fca119455783d31e7e43860938f3ca1af06742a150d380c22b3c8698ae321ae437e56e8fc50fde1acc3f887950c8209c457086251f9a198c86ecf9b155d4366313850b0cc5435e567808b81162b1a86ac1b5054d022e56e8fc50fde1acc23e8fe501162aba869c06121a643542498f6ca1ab06742a350d3958e2b3c2498abd0c9a16fc35183f315ba191c79bc47d056e28dc550862d055a093479b408b946e18b434586871e4a15fc4a9887d1e7a28dc3cf808b055a079c0da8aa08373085c10c81b902dd433e817877aa18b1c4435d50b18a8619c2289c59b0a25429670d8e110cbe37f2849c6bb0e2208aa845cf770d1d416e24484c09fcf06ec7894f6d957a2b3c5708add158e3ee423e8aaf1f36122c7764f6381a61b6636c86b08a2b1fbc359862508fa1a1c7f2857f0b122abc28a8ad6812f18d4793406195ba01847b680971fce2b8c7b180d7157a3ef46dd8ac71f8a0fcc82d841b08ca3b9a7b1c0611eda025c8358fe715c62b7466e8cdb1f8a3eec56385c30fde3c747f28aaf0696166c2be81bb1ec61de45505083890a0bec1fc84570c6a10527f3d04921063ef67dd8fbd155e3f7e1e9834b0b3612147ef40979eda018456e8ac721162b8c7f380d7157a025c849430395c22b7456b853f0c4e142c181509395c22b747e287f10f2a1fcc81185ab0c4a3ee455783d306963e6c24283030a7e3f462cd8fde812f0fcc7e2905b05fe170c3f9879710fa11947f28679155e141c1e9834b0c6612141d88675012e184402c84150a720b8456b862b1fa1422e2488f6ca1130f4c1a583aca107170483ec64d0d4141e62328678a0b7191c3f9905b0fe141a611a823300b1416e811902f0f8e107c28384430cf13f9e2468f6d80c22b745678fe720b62b847c490491ed9416e7f38add034e2b8c82d8fc4a0c311ec1a29016a0b72b3c563905388fa3f94775848b155d41262e087a6a08b11ec73a503d85723fae2e086a69fcf01847f38feb08d62af45678ae1088e125415c8eb09fdb2b1c2238ccd199e170c7dc8aaf0696166c2be8f631d413fae7f380611e8e12527b1c1b103763d8c4a94fe780c2170c5678add09262b8c5638fc520d62b847ecc7ef0d66189423e8fe50f1a1a1c55780ed0b1216441a58aa115ae3e4c4a94fd18b12135a7e6c4811f3b163c3434f9b8a0e142c56b8f738b361452089c6550d51018603089d315ba044c7b983d3155e3e747de8f971f353ef65708abd1f722b1a7ddcae115ba2b5c29f850b1ddd3ee631285118b1e11fc2884fb19eee1a1a7cec4911f372b8c7208ac69ee7044c570806115ba2b3c7b98f891f2e3db657186251ca62abc2458f6d1dd53e5e2df87a69f132b3c5708abd08d63e0e2238ee69ee70ee44e9839b159e3dcc571869b0fea1ad457086251ca62abc2458ac708fa1e346af8f7b821612927b9cacf15c2124c06b8abd08d62b1c22383f308fa35646d884a1021e1e247da8470835710a4235411380c2274c56e8113019e2b8c34d83d321b5044e0308add0226069c4e98ae30d361fd435a87f31ee22b3c1dc85ad20d6035c0d582d1023212947b6c47d158d3d8635a84a0822741ac24a8abd00c20e644e9887d0c9a1bfc35185070d5e) (ReplayFast.packedGroup 6 0x44562118061222a2ec42a08fe509162d228a6c6450ef61dfc3e187f50aa63cea88ad14d0846125423c8061222a45e4322854122de1fbc7f280e501da1acc2458b5d15de18947838687230316444b8517988f22efc312848b16be0d147e687e30fba419c3ca8fd708e6405423780e5164e17fc7f19178a22b4534211849500c2194424583f90c66116c338850722fe329c2a091151f363f945ab843510a945fe835845b12262a448798f3d02420b3411e80c113560ac4864514d8846125423c8061091645345d88b4922fb3f942a051779f5e404a8a6c3f900c245dc8bd86450a8245bc3f887ef1fca039407690670f2a1acc45c8b5d15de189455786870bfe16242c88b5112e206d4153861304aa29647d982771f26199413583a5229945ee5df8b5f0c4a0d147e687e30fba419c3ca8fd7202a11bc59385ff056a45e6513917904ee2a428bcc63f0cc609a4283815702c22ef42dd865709f945de030863308b61944338850722ee19148b7854101da1fcc7f28aef20460ad488a89f320262d5a8bbcb5f1522163c1a29175164e03b41568f42a2eb01848358a91049618cc328845b0ce2141c13882b5222a289c4d1871d8c920584809871d04d145ce158868ea2e3131432487c2a2df1e3434b516da1e6435a8b5c63f01a20fcc22390cfa19e41828b4c1bf0549459e084826aa2cb141c27e516387e62cca867d0cf084145863168a8ea2bf153c2a8824f01da0a643999014a2bb18b4345515b834a0abc7c051598f2a199289bc0ed049e44da8abc08d0b3e45560d8822f03cd454e3c787dca2a30874642514d8192110c21e51318bfa1eea211c47900c2108c8189131170e2e54324848b228a2cfc5cd858f0c4a1a1c3f187e720ce1e5435a914d14121aa432a8b69088e1994251827102320b2a8a6d031172a0584249914d16d22c2489fc24f202144c6211847900c2122c8a29131227e03b423c86bd22a21aa432a80611bbe03dc06b82cd1b4e08bc068897ea2a3284451289f30c4a0d147e68f772029453e1a285ad0f7544c6245914d15de44c4592514d8b7e1a8c30980fb0545452e0b08e4ca28b193489ec5bf0d45108e030869d0d3e0adc15c913d170e2c24504824f09162cfc2119145173545263168a70884718fc3128fcd0fc6419c817879509262da406884472022108c330816105fe141c2758b94a28b0adc58482b9141206a4127869f0d3a18cc2498b6901a245143968f81228f0ab453851458c96419c817826f04d6055c0b08271172a19d4281844305fe108a89ec47909160ae4030913d01da44fc4f9858f068a3d0c8a1c2ad137d45063128fcca27f03b40d48f7f20661cc41f9877f202a0d142498b32a27b0adc5779131227a2c92898cfb9226144f615b8aef0d3a0184319849315fa03443258f490ef6419c8178ff7088619d4138826b2277092c524513981a23fda89bd03308e2156c3d851358af6079a899c0d10c963fda898c49315f944be1278292a25b3d04149512b831e05c2894c5c103760a82893cf7708e544960de8f12a247167426f5113888609c433250f1836a3c4a86ec59f011a0e3a869c63d1f72111c25184a10cca198408d811d06560624829c81907953d460728fe295c70fcc557c6390c4a447251bc7ef0d661a1a4e9c5890c561a1a22ec1bf07f50186563806108ba1a845718aaf0c12180c4e98a37157a0c547a84aaf958e018422e86a115c62abc4e990f1157a3d4e32b831507f23d4622b8436959f14bc33947098c9e1c22557c0610c9e274c86e845d10fa1194869867493a72b3c030845d0d422b8c56385bb1ea6018422e8acf0d422b8c4e98abd0c86414c34b46af88fa18b488e45138a4a144a350c6530b721a8222ec6af08ba12442468ae3158e2af451bc3f30c86188c288911d155e11e41e9834b0c6a448456b8a3712a61624158813f1e4a1f943ee87971eea3bdc26d869305c2155c1c3807903b1117656780610d5e16ec3198ae108ba2b8c7a88ac688bb188c30185bb09262af456383f30c7a111c23e845d0eca1f3c88950e3856a3f9a357c6af092212345718ac7157a438c878cae107e6190c7dc8625155e0f4c88e90f10d2d447e0cc8288a1e33ee455783f3223e110c87851218b3e02341c5511f8fde1acc3f887950c4a198433285070a262b5c26185890f861a2412c8a36a23b3c3c237854f0aaa446e3438f910d25438e357849115c62b1c2468abd0c86018432790dd08ca19d487186969fb30e340d9900a8d5f2b3c03085bb158e1abc571849513a63d4e5708f518c723f6434b49d3a22a0182357c493157a0fcc818867d0b76133423e8f510d5e2b8431e84470c4a3ee4557834b091615f4772857f0b3643fc34390e70fc60bfc7a946af89262af481886530cfa16ec2668f4713a61abc2be839f069613ac55785250a2218ac56b4f5190fa068488d8aa101da1af423889530f0206dc0d9902907f63c241248f50a2370a6c0de81bf07f63d427e4cfc9084144663c48787222f1acc77b8f0ca227444c33051158c9e0c541fc845b1f35444e20f850705fe13aa384c5250e113a1e743841b1b25442e0a480208e1313ac28085610b7a1c24885816aa223110c330510f9f221a22886c13102991d9e32785250ce219cc2218287083e0bfc27585010ac21d9c885c12d09c9442612682ad2205441e1a0846a9ec3)) (q (ReplayFast.packedGroup 6 0x4ac63c0902905254abe2d386390d294ab601680d51a4d13de27b8450842f15842b48216a5571d3c3b852a984b6351a09ac13504ad4a9e2ce8f26a54b063c0b752a3825a05328efc3f323bd4a86316862b1375449612a9124a53f140c1e384eaa4fb137c0cb8f26a47b167c0f44e698c4e48f2713c64d24f934166828e27039639a294ec0b321b54a6e2ef85d90af94a661f98476a2b345643f85297856e1faa94ac0d11b654a4e2f582c50cf14a4679e80590a7a19e2947c23f0bc94a3623e8686a51706540aa52898b62149c2f152878c860fcc941508b9e9211fc8455285a21e1a4a941c47d223917b682085eb8bda15842f552818b2e0f942f1527f9eee11d293ec2b70d4549ee31e847d088e022e343808b0cc149e6125864b0f1d49de278866105fe110c21b5275862a1b8a939c7630fb949c63f287a50b95185e30b8424a4df0c5432b8436a0df4164837526d8b3a079a935c3b924d3141c2e552678a2e19827aec4cd1eb9499617084d6a4c71fc43ca8660a4c33bdc7e24ef58c6a3bd2385c0a7045201ec827870aa4bf1a542ab8290a4bb198c3ca87b88f4f16cc3d3525ba3b21a5292cc4910d41495e0cb8154a4ab092c3c7525386760bf2928c77f0fce1a32927c0ed01a235aa926c5f50bde17cc3119067205e09ac2108271088619d2925c5a70b0a0efc2e55249834a0a42923c5071ee54916096816aa45f169c31c8517245e1a5222ec61f244e1174153524387a6400291cd2390fe549063c987b6a3c347843f8523f8a2e136491dd23b0cc548f628b84d6a4771e4c3e751ab8f2e46aa91cc7a50b991ade07286b6a46f18b41568688a46b102c79352339f461a4a918c4ef1dd948be7d185caa45b268c5d442f78a5e0bdc281522b8a7a0162914cf5d062d461e1a585c3230d0e3e2a191910a910e1e1c78567070d0dde1c183770af9489e12a81bd054d48960a492238b3a1392910c18f0511487e2b4857b071548760598ffe8edf176c2ea857c808b012402280410ede114226ec33b0b2e137290dc5950a890ed616a82e4875f0ebc1da52198b72141290bc49f1dcd485617292138e7a1b3a908c0c107dd3bee77d8ee8a41f0dfc1f7438187020fba906c5610ade0e2a8c3c59f230d482e2e48eeea41319bc2a34fa78b063e9a903c32120b1481606880d71b61480e2b3857b03c50e061ba83810af9480623586330c9e18828ffc34b07151ebe81187aea3fb067414444dd89ba0bf28f2c0b123c947ee0e1814ca3f318848fbc13102a11bd633782888d9b1bd436651f58d9201ea8f9c2670256059a8f8c05d012947be34a91ed9e3e0a428f5c19302a13e9e7d38686a38f3ecc8e351e988fa45ba8f3cffd00961b7c3aa80d300220c128f2c065011d478e1a58489224147863ca8662a3bf18f4223841e9e17189c31c86630faa1f343cb8ef71e16135a829c17720a547766588c6709de332a8edc6411f8a3ebc3e34e6f865e39ba8ecc7950fe1475e0958140a3ab07740a751d38c563f1a8e8c6450ecd473e34c91cd9de612928e5c3a70a05472674c82c11d01471e2dd857c9a63043c69851c58e2a097a8e1c24b22e1470615b82a3054a184c2b886a2a3773ff48dd51bf8c721a5a8dec0e5054d44a615d9128a3771dc422951b98bf246de2aa846ea36b092c13551b38fea1f9c8d8c6990d2e152c2f78686a35f03441354ef983523be28d6c6390ecd3dbe2d78f6ea35704ec26c51a98b76195c18a84eaa34f04fc31784d8a34b092c3e151a38aba0a628d0c2ad1e35467e2d78698a33b18ec3e1519b83523c228ccc1a90f0240a478451978aa21a3a8c9c1b103cd461e0d8857ca30703b414b5181827e09728bfc58f230145ee2c48591133945e6326917588ca19c28b3c5c1057614128b1c1611c8545362dc85029f9f0ee41d846a78b7e1a9a7c3c16120213c5e7d9857c8c031c7c30046af8e1a1c8c142442380c21abc2118f17173a121c8c14f1780c20adc2df85050caa2da406b8fce8ecf3c5c34346af80c21d9c322842308f2121c24586af22de1a5c3f88fe520ce2d7455785ff1f0e3a3c13b8a589f0f3adc13882c122ce3862357c0610c8a3e1c34b8fe514b22ef48b186ae9f0f01845a48a7b049618b45de8b7307e645347a44bbd87f2194422d84e28ecf11e40308f870ece2c9c12780ed22f244b23b3c4870ecd2ee626686570c411d9e7c38767177e108c23c80611762122c5af8fb916fe45ec75b4767890e18cc7c38a910c5a01841258bb109162d7c8ba8b7f0c960fcc7a4877b205e2ef43e1876709862ee28bad17522fd1c263188708a2e71564237515f8c5a16448b94f978a0e404a7c3c42300c23e1c0d386a1207a464c7cb8479230e0fcc243915ea30f299457e9187055a03b47a04f8788460adc35286a70c263e1a8cac5910d0d464e324863f1775457e8af8479232a1e048149187232603b47bf91370c4a28928c9cb13088e2c928afc479232646542f983f315fa461c8af90290fd21a1a8cac47908de11c41a280ed09162bba8c9c77b0f0240bc8149139230d464632785028847121c211518f8c621d9a8c6c2b5045e0b328c5c2e106e12ef65488bbd2313092c3169170a277093c89d518795fa27fc0768f7ea117163c84551858c5a44567878fac8847108c0309115173a460e2a087ef0d662e1c2458b3f22923f328bcc2ad1521) (q (ReplayFast.packedGroup 6 0x35c693406f80de0a9a9d6c24f01da0fcc79a912ea093123c82453ab8b1218ac26c51278b3e0e327a2c34508fe449c4e943e787ce3d129d4c5810a2e1e5c3d28e6906c2172a8b7c0ed08fe45ba9d3c68920323e029d2c599274706d40f153a18a2e47868f092aea473169c2c092af0a2e48e29cfc50b20254dde3ee855726ed427684e90a2a73b06c42cc857ca07303b434c86970aae15542fc9038a3c70f4c8f1539b8d124e667c88540a72f3c947c8919ea72b18bc28b9384a3d7167c91e91eb03cd497692e85cc8f2716042848793270d4e4e9c291d9255d4e4615881a304463c9485ed0bd271f1c043f4538d8cf212d42f5538b8b0618b431c92af0a2e1fcc3f887ef0f2e1e5435984d90cc6096c3445389a46e40648d053878a12404a924c24d055649229c2c2770c7e198a3b9c0e30ee5031e1fb80c6870302ec1c0522b8a7648aa900c4cd2401471e26691c6800700b40014855898a2152807c61f201d28de2c18a36a6fb160c9be442f80aa10ba97dc31b25f51b360bb86cc82cf05f40b342f78c260bda866c67f21990b7601c82dc9ef30d147bc4f2d8c8a3cb29b1c32d26c54cde31c9336a60b029498247038b521c0a9c1c24f24914dfe2dc937ea703169c79d46df81ba1b7a173c19b05cd417601a905ca68b06649a252f5864e4bd295cc599257148760ce921ca413067490450d98c7643629b2c19726c94d4e19f93528deb067437a52f786764bda8b3c65522cd475e0bb91d69cd31604734508d8ac642328f8c09d23e147560c991d4a2ff160c8bf45138c62144a8bdc58322f51f2632087c88f8f19043e352e581624b92922c18b24894ab601592aca433194c90c45778aca15da796cf2d1f014dfe329929e9dff131477f8fc4946f28dc79d537da21e3cea9bdd0290fd21a2a9bcc64d0f594dde7988290a6eb06d49b9c2b705414dc67948692a3df152c2a891eea6df066402c536d8b7a13fa97ec19302994aae3e0871904d1479e31a84e8885f180c30892fd082a10bc10c4413880a104c31046df883603140694501a5561142002c6570a01000e8f3800500061b7c069536b805a037482c414382fa13540958142a42718c427242e78bba077c123404980920104040921305cd4da62b383b2a6cf170c1d8536589c205429b1c18926c3038c82c4009804e1d1482c800905c94d7e05a90daa6bb15c42bd83b6a1cf439c29f535b8ac215c40f1470f8e1e1bb2996c0bb26593ce60cd8f3880eb01d4039857ca6b30f5429f532f8c6a4cba9abc0c1033617841235355817e0fba9a9c5e105b54d460318094a69f16d41a585970af94b46968825e86d3163c1a2847f06d14136127826f209a0a429a6c6551af94d2e0778faaa69308049a3c0b500e14d160ca81e0843301542354211843215c410853438b5207e29a0c4c50b4a1ea299fcef10dce4cf63fb8f3aa6771f943cb84da894f3e6477984a6a07708dc81d4fff8b2e066c2f08fff07094ce62c19236a66f1894942533583523cba999c43501ad4cc6056906ea65f1654272532d86f6023a3c2c7850a414cae0358316a6530d94993c05d264d3bd62cd8ef4a64f027403e53258b361392991c02706463ff2990c33300b14b4e969922ca63f1d841e4521586c6485498c41eb867e16742ed854883c307842b481eaa5df4bbc174430585aa0c1298ec63502a14c6e0a692a702a14c66054836300f94c5e1b2807ca62b017c03e46a58caa124c3525313833a0162988c5310b2a1792987d305261b1ba408f530b86c20b92984c1971ead4c16827874326094c1e19e84b508d54c161b382e5001e01f2903c031240d4c0e0988256a603005402c52ff86ce01f216cc2d905f94bf6328864f062d4bee01882d51e6d4be60ce854497072d1423f8b8280d716ec27e406980d201ac2be477388aa1dcc14252f789c20bf2951c18b25454bd616a84ef060d4bce1fc8440a5e30c6c16a830505ca4bbe3a1874ca5cb170c97251678926459a105c3a1075215f2100c201041615f21bac0bb06ea01ac04746cd80fe1b348eb442d885a035a393c6bb0e4e0a020b3c02f064213bc35d86fb02cd4bb600d8098828b05dc09581448e9f06740ca84e4800b1d3c7fe80050609031e06280c70f6211d279cc0c11e714bae01383251ff91e4e26c87930f394ba60368faaa11b15d484652dd813e2fca846c1e925be079a656c363015202025acc50916b132ae6558cad0646330a62bd2dd211a315a973c0b125cb019404c52e39ffa197c3928284a5c3029402f807aa5bf132c26891eaa5bb060c0be8c4499570cac1938caaa5b702940568bd4a5b34b64640817918d54b660c3817d18b54afe19992bea5af07cc5fd522f8b0248ba544ca830a162a2296ac4cb09a232d25d4d2d31742145c5d452d38a1614345d152d19e621c4a618c4d518614b3e018802d181d4b3605586bea597183c30d843d072a10ea964ccdf199a197c64552c78682151265fccbf093e12746634cbf997e126c65e52c58aba11d2961c4cb09a24b060cb81508f0b1e1435d52bf899a133c2148316a57b3334662849f18814aee19b82fca57308ec0ce85e48e7b099c60142eb80961cf417552b7866e02ec1bd83eea56b132c26688f111da1424479520f8176483a82acf69042533263078607067e415265ac19502a1305e65a8cc90836305a959c0671f55) (ReplayFast.packedGroup 6 0x1e0c2c192af0fde1acc91b8625146e121c3f985a723560394083808d090546ae40287830b064abc3f786b3246e3c7412793350532068491c91570b3e46ac4dd52398c4a28dc95787f30b4e120e5368483275221223c1c583255e1fbc3599237296e24da241c625146e4abc3f887950fe61e5c2d3863f24724e849178e6924ce4ea4057827b04f24bac3c18482a8434abc3f887950fe61e5c31f824f0986189c91c93a1245e39a493387c3015e09ec13c832507e613da402d4a3055a201453d880529460ab4312863f024a121ca10948d297229648ab808d137e5224083548da28e528aa10c80529460ab4a5b893e900b528c15686250c7e5234a5c8805296252f4a108a52a97b52c4a4688050c7e1894a5c94c3091652f44f754c381da4cd4a0e89eea9635234a6188058c7e1894a5c94a3055a52dc0928805047e514ca4a869105160af2402c691051652c424381251009468e8d18476900b18fc48c8805126650cc1f287f109821e5422184630cca4104a47548da9460ab4a468a6aa987528c15694c1a96e24e2a5fc12d26c952363488659051652c4092869105160af4a4682cd04860a22a5ec0ed26691d3e3a78288a96308dca5854b98b1e52e2a5dc23f0a4552e623f8766897f0f7425f54b7855e528a83dc34520f552d62b7838ca70b18a49c252678c4e499aa59c3bf09414ec631393b0a96304941ee84870982523437a85eaa95f118c2604ff5890e3fd2a56c1b103c552ae22384a0a0730cb482c47f78ef240a43fb9038a95340a43fb87310efe0fcc34994a78aaa11daa4bc3e5292d52962db8214a94718fc312947ea4df115c937547f849e47bc344947f290152860d88214a93f0e8c2be549d8ace15bc2f245bd8cae16f427e549b80a60a22a4cc1250599525e2cb8fee83b7076c0ef857ca92b06c42cc85b71fde41fc0f190c1032e1f6aa49c2d11ece0b2aa48c23f0b32427a3d7c4c50f5e404aa47c27105a1523616882cb291708dc15e548981ca4cd62d79334a82319842e584432821521e042834f071549b60da926ca90b1acca23548384ee46d2a40d1ef250951fe3ee85571e623e02381c50d02c21c0aa3ec0d11b6151ee0d4855283ab068c11181d4a8f34e149df8260a8ef0ab44dc511b8b3217922a9c55305213c36157915b0aa7406434745238b62148a2a6cf0d0a9a154c88d53eb8a2e4faa9bec5a726f94f562dc865327a94ec628b93b0a8eb06cc9b254738e2a0972a38c3130a0540962e09024a8df160c3434f85898a16b47c2546d847e32128a9c4c322a6274aa35c30f05bd51a68e287e2a837195ca0d52b98eaa004a8cbc19526b64ae28b9c7e30fba1f0c7eb917284233c743599197052106e62db907f042206440dc52c585624a12291c5950a4528de2d38a369e9b3d341095275a58a0a627c7c65724e907f67c781fca8cf06440b8546582c213caa31c55d0ab23cd4784546184ee3a32786c7c10f861fbc3f18f0ca7b7093c07693da9e533ca480d545f8b4e406aa2ec2371919516e266853f19bd3fbe11b8feea8b31d441e4545781da466c9ed872d27ca11da291c5230bc951564cc82b114fd514e11f82cca8a316747b4544f8ae2079aa26c5951e4d512e2cc81e69f8716ac7e14ba18a2e2e829bdc2ad26f551260c68246a88f45ec3435445816e436aa21c1a5274d510618a8657287f16ec94f543d8b563bfaa1dc5af250914163098504a8731f9c7ce4705898a16b40b08704a86f148c8d4543582c23f0aa19c5af0d2950c677b92aea85f38446d881091bc550b62d3858325090fa61f48f5aa6f74dec78d4fe18b6e3f829cec5b7273950ae19a8438a85319f42e08fe0a84f38446ac810d1b61509629185e6a847165c1ea91fea84308c4a0fc1b10eed50761ea834b2241506e189929ea8334f5c1c6541785763f9a92ac63f24a913ae2dc84eaa82b0ee41d7519d898a4672a09c21d03cd50461dc84b8a81f141c1388676a81b0cac82c540b8b860eca8d7c64b235d502628382e11e4d501e32784ea83f700bc01581faa80b182c3098676a807166c9095401821e356a9ffc0370072140a9e8c5a527a14ff61a2836ea7f705843d953f9825a05b2279c5a50a1a18ec27953f7877244829fac50d0c76198a4f1c9db2352278a9f1c4c527c5425e00f9096a6834d043da53f3811a487c3bb53f1803e0bc49dc53ef88ea157414a53ed8b860eb29f5ce6927d349042e553e7831e08429f2c5590f854f8e32387c2a7c33dc43d281f70b9a45960ab9164a7bf16e432984fca7bb16fc9e753db8ef61e043e190290ab60a629ecc083020d4f5e2b3857b03d14f3e1a593cea7ab055c27e435986b2173a8d2c63f234935ee32b8d7aa7a702e40474d459b3204346a250fb82c243ea9e8c50d0b994f3e1e983b2a79b1c6413552ab898a19240b092aaa7971e942e7523f8b0248fa9e4c5810a2e39a492085cca78f15842b78384a78b16a42e653c38a4a4f0632784fca63f4c7c02553bf8a0e04ec272478586561e125dac51717690c4e01c831300411d8e3b187b4a1fb15c42ba857b21f92ed62868bb4a77b49f42a38f26a1f718ec2d2850d09e643ec33153bb869a0e2a9dcc4df24fa05327b6d01b07e63db43f751ab8a2e189c2c09239255e08743f991ab03c54ede11f93b58b3217a29d9ce2d039e34229d8c7970f4a13640e485cca75f))))) (q (q (q (ReplayFast.packedGroup 6 0x2cd2a7ac5a70d3153ce0d194f184464d0aa77c1a5055e4e9a395c0d10e5553b62849264a9d71f944e9547f8c8a51faa74cfd71e623c12a73c2b91af9539619a81970a9117762ee857c9fc3165c7f054db8b2e16644b754d18c76160c286808aa4e7160c27992730d0d50960598098a6e34dc484d51e18c724782379c6f30e7146ce232916b8c6619d23e9c6310b6619343e94b23877e3caa590c3ad160f0ccc18b4a47948e2c1a58fc23f0eed2bb611f944a948f2c7c5768a4716422c8a816d093030a061c3314fb182021052590cfe529b52c462c7847b0bf217bc7d8904495f711ec7f291b30d2e1dfc2fc9044953f1dfc3f39140948f291c5908b1f15da509443d8b1115f645ac54f47d38b2a14c498887d30bc640b433951b58fbe1292523c633163e2bb454f94d10c9a3d2432580d10ef6419c8179139088619d452382712369537603a80f0963f122ca128b1108fa3bac58f849315f6537406b8db6a9bf111c7724b1fa84a2c4423e848b163e3854775835516461254a6f8d5f02160c0e3c68fad23d21a643bf85ef0a960c0aa6fc417074e0e6c7688edd25e2127c761840b1dc92c7ea128b11091611f477594df1646125475a82c1058641ac6468b21163e538e312863929c3160c3b354df89162a7c43d8afb01ae03446db54dd81a22a7aa6dc541153d536603680f0a9af0f4402c5425960e535c591942515f6190ca6c8696a84b1234a1254d99fca2bb43f8902f090e0494a6b8b230c860f4c260844322722a7aa6bc4912849535631a82fb070e49f41f354d3867e4c4aa68c87b15f550962439425160d533e6b0810d1b755096775847f15da0494a12541589420bfca0a54cd88ca1302a65c48b0d59139631a84e4a99316541a582fb07aa43d2a63c47d13a5531609b8256a9870fe422d843aa98312541d641ff831a04cc0ff816aa97b0d2c1ea8384a9731f8c34454b78b3e06d43d5808d05f605241a6838ca8e7457c158813f28e61f8a7f9c3d50b6a3fca804c1bb201150e63bf943899774eac65d89d2a9670c941948368a9631c4411454ad868a1eeaa2dc4cb28b53f8633f8fe0a7e3166c9f84f53891a3d4a3c1c5950f053f0e3208fc2a34f16348d3521d80664872904c341241145e63199178996b04c465a54a3845e52b2a46c0530a9152261a2847b06dd45c62cb85e48d8345c436044eb8ca613aa2adc77b0f021f0c814855b052d3c362c88f0ca32f08fc8cb542587a612f2a10c6b5296550460998172a8130c4494f52eb8a1a142c54150179f6a405a953c789094149962d285ca83fb05840fe939ea473274c939939ea46b093c84a51ab824a3f762468fdc8f4f123c3d351a3865a13da8c5ccbb0d0d16f60ab85bca22f141c9d5511185ae0bf2885cf1d1f6a468a84cc635254d3cbe2da83b09e2f088c77fc3bf0b0a173a411c5a70b9520161cc857c8edb141c272813b0e2a09820d6c59f05f603a61a5838c802718fc312801308f203a4a5b81ad0ed91e0e2d89424835b122c009c63f0c4a52dc07481ad002606bc3b6c7670aa2152c2c78f2f01da25aa342c01d01e106be23e848112d506b60748013035a528c15694b70c4a18fc49b847d250606bc1f886ac835b18fc0098625296e528c15680e9127606b449b454d8bce0e14241c50724c906b62c483f681d3189431f80e908f2120c0d641af8f9e445c3e641ad8c7e03a4a5182ad0026122c0d68a5081d31894009863f06ae06bca5182ad0c4a18fc12780e90aa2152c34286950a9a1fc41f887950d5a29440768f2e8d5b18d47b982fb0a0e444420a40e9835e03a4a5182ad0c4a004c31f83f70b3a29c4528823f011a0bec264d0990eed131e03c918a8907163c3b3436d8b6a3c5a0d7c0e929460ab431280130c7e0db42c483f7035e120c2458a5089072944a0e8a7087ef11f43b3436d835a29b21abc58f035f12043b341ad81da47a2074c63f0026189451b80e7090211f423c94a3055a29b4528859d011a0bec77a838d0292213c1a640e7a55e1fc43ca922f0932499a009c805255e1fbc359933901ce004ca6040e7802629ac076863f0c4a52e400993351372455c5294013802603b4009824f100a4abc3f887ef1e3a0a642ad863f0c4a1f0c1f983f507ee52e42a886b3246e0d5c0d681af266a039c4119157108d039e127863f255e1fc483380e728421ab43b680e90a0e14341b691e314a90db67b98a572352293a1abc24f100a4abc3f78f1d053206942a880130d6618fc3129237297224cc400824f255e1fc42ad863f0f860fcc1fa83f7034a06b40d7855120ce039ca1086ad0eda03a42838f73127503a695787f10f2a1fcc3d285a70c7e172c33091e1065209ec22840e7805e00b41374013824a201495787ef0d66121c312937d0b0628dc91b8783090646ac072828f020e0234528859d024a121c0728107010601e431a92af0fe61e942d3884f00260d5c2e585071e4e1394179910a802721344258635255e1fc43ca902f0fe61e943ac85a70c7e3bfc3dd85fd098e13241b683b9077a48d42468a5f01ce03a40688013084a1d563aa8306a46b18d4a0884b90a0e48d21b6c5cb28120db28d5c483100a1e0c2c192af0fde1acc91b86251e3a1fc431f824f266a0a640d0855b0f860fc42ce884f136e08bc0f181e70292052c043808300b23ecc01082f906160b7a241c805024a) (ReplayFast.packedGroup 6 0x12bc00a888f01e211945db8a470066013c028889b121a16d444c85470a1a2eee71d8e1a921b00e4019890c976f00e401985bb121b243423f8886955f12bc2548443091a1244446888f11420fcc5db8a470b764ffc3278aaf11352ede3238015006600d424880f1111e228469985ab0d264dc43f8902f22092ebe2da85670722178a5cdc2b909223faa5bec527280d2d768308b0928be2c32592c18f02d52b8601a803908812a3e9e1859d0a4a49149094a25840201c24d4c34708ed244601c9320921f0614966472b822e2e6a178c24f0e55098e09f8262822f2a3c48789a905e22efc08b86e31649045e08b847d122244043f78fe50d662d744e98bb70eab122ca5b42f18c5a045c23e8a25055a2c940da82b71e260a9430e80e50eaa11cc3bf87e7056e06d41528f1301de244489280210c3e182c08b847d0d0e274c8d0857f176e2d747ae82f1011a0d3416f838906624ef2512c11708fa289459281b5056e3c4c152861d01ca1d549f88472944b045c23e824d01da44b2487ca8f022e11f4158890f022e11f48af87dd1e623f5c1588a25164a0694a894a2595c2289415c811708fa457c3ee8fd7175e3f8a570c11708fa457c3ee8f311fae0ac44878b7d1e0a2c9415b8ae096fb3cc47eb86a5056e3c145924ae196fa0fcc23880e515c2035c8ae490f977e44047c891608eab0d0c1a28b5d0b7e3e8208bc11715c11b8e15687f68c2f184c30f86e2822f52ec32283730d2e1fbc08b8b7d024a2a3c3598373173618b422b84871fba46845ae411797361d54512811701ca03b47f18b24822f03445cd83f32976185c08b950b0dce155499e461797360fcca5d80910c2e11dc3bf87f5220124361a583d30761185e3aa8a250b8603441b98b9b07e652ec32283430aaa0d1479d8b5d0fe20f4c81786168eab03445cd83f329761914487890d0b5e1a5c3f887ef0fea40bc7da86e52272109418f94ef02c205645dd933f08ee045c04f80e1068e1d540254bbb973652ec32283f301a21a5c3f8902f084a0bfca778161177616ec0ab85030c26056489c831f0fea1b943f78fb50fe63dc42d7890f121a03940768b2521aa26a40d1910f012204540fc80e1044241ba887c373173603b459280e5054e15ec1d883d3221d53bea5d86450d2e1fc483380d104de092c54754bb86e62e6c5df94bb164a03b4570824f092221ec92c903d16fa2eec51283f302c2442c38c913ea9772efc1b994a9856e502e24886a6976716b45d953fd855e06942d7901ea7e33ddc8b0525f8332091a91ac5912589468623f8f9ca2c3458434551698132436c8b4515d96fa03446b280ed164a3c1c4d48a8f05623652887cf4916b944062a08ae085330fcca54910b05321fbc2ab8692975f03945cd847d08e20fcc3528b7c97130d2ca054b4b9f8a3ebc3e44b1f86620c5a58ac5f50d112b46068904c94fb1c54131437386e62e22509c59129dd1e4e042838c86e70dcc53e879308fe2d2c8ab8b1f14251e4e3c98b1514fa0ab412680ed22021e4c58a8a7d055a45724cbc7dd0d190dce3c98b1501da1e4c58a8ad1049e265c2c882af034a0a5c81487e9221d0a560d4829486d70dcc2a7836a975713342658544974b163c23f93fc963f1e4c58a91a10e5e408c56893890afe160c2c78baf169608fc58f8571174a17947cb8baa974b16242c88ba52976265a8f6d5050fb9443e3c98b15246e29f280fd01f221e17d48f6510f8d2a17bc80f50a98b061a22847c64524bd409e2c5862b1c4b11fc3474bb3a46a058484781f691eb06c4813479391ea1e4c4cb93f11fc6489c5098ad1221e2ecc15b8e2514fa546c15890a8aa37489c15182a50c16184c2b48571037e4ee494f82d700410aa612a81bd055153960688d86a7e34fc45c454819b3604346a350a9975605cc85453f1a9022d2c8878bb3056e23d4077912527e20082a53c2f107194fc63c994a727e23892a53c6351c4952068878bb3056e11fc3c9899701f63a541588a7ca21f29f43c989970b220ac4316910f290138965d291250f26265c53e8153056204fc71254818a822b4280dcef71fae0fcca53901aa6e70fcc321911c8f7b16cc9b9479395a21ef45d98645036a2e2434b8793175e2c7c7f28b4a8f2729f43168793174a23d43e58a37169611e4a5b47bd95a21e4c5d2859d036a23d415b90f11e0e3d745d587bd204e284c0b080fb17121e4c5d288f51c9211fca5b8b4aa04f17048134f5d856e44942ce81b50cfe471a3c9cb8915a23d745d986450f262d2c7f286969ebb1e4c5a581b5056e0a940728f4517111e4e2cf81b50f5604ec53e862f0cfe51b48ab8ad1175e284c3c98f5d1755474e2c491d2a6ef47bca4093770d1113f628194e509f9546680c9094a2cb16a42c186870fca3dc411187b322ca3e9aa8bc2b70d4954566a08d93021a37f2a89c0ed230617fc2385511811a50662cf9418a7571e5c9d5550f87e603b423b550baa1611daa75c7bb29d5543680c90a6aa171e0437381169e4718f479141c1825e070293bc63b24ed4a3e2cc928eaa1315ec1c25507a3522db2a82cef71f95540e0c093aaaa033b7c25a8e18a4cf110c1dc84c09ff7037c08f8ffb050110de2468436a3b318e495791d924cd53fe8d48a46a9fb3e4434c501d8d321a5c2ab901ca9f70adc6be505b87ca416aa7cc2270786173aa7bc98122ae)) (q (ReplayFast.packedGroup 6 0xe6c66d443581fe0e2a0b6c5a90b024faa0afc179039a07cc3854095995e02540af8c3302da0e5461d416d8996133c19782fd007205b49598435183d05b62b98563081e0e2a0afccaf02be05b404886d3181e00d496646d3821e03cc610416d86f602440798039218d057e657809102bd02566578fcf012a4d8a0afc0ff0202551a04ac09502be15cc17f856b1f29057e0b6815f0da60b141608c748da731c4115c2c3190d057e20595210da6132c267833705fa0d5499386c50da247c40f6904f0d920274011802b09a208ac82e815f02a2315c35c936101b6304a115c091009e4b320b6c6d30996133c19b82fd06aa4c9c36286d123e207b4364904f013a008c0158091099a13440f9822b18d605b40c7817519124d842058cca84570c840c386b906f603cc115837b0816431c01b8c6701ba301a369c0f306f62f14369810f17851b4e048822b806a431a04ac2ff0676025404e80a10dae0dec6308bcc812b132c267833b05fa0d5417f822b0d921b5499386d706f631845e68711012a018c369471183da07cc9538bca8daf0244aa6422b85fe0244115805d00c655341bd86d381e62f12115c09105fe328c62e84cb099e0cec17e83550056025436b86d30e22413c03e954d06f62f345e785c504563fbc0bc8bca979f132c19d84cd0a86435c0ba8197179e2f24012936108162f5aaa6c56b0ae60ec2651c33b0ad615cc63083b098bb07b49538c5d18ca07cc63c82c3194531760f692a706760dec6308c5d00462f2c0f98bcc98c3132c266954c98bb553c0f692a70056316c63082c118ba06149b0840b18cd553e01581f32a9e178463a9551058231c2aa8c17b26c2102c63d5361863e4d82aa7c4cb0676183c26686070a7e435c2058674a6c7132c26684cf186a0cdc1bd82fd178e0d54011805d013a01f436486c50da202540f69363254e30a40f98c2b2a9b17843f65363987a4d8c2058c36a6c70c840159363185a4b54613818326d603546014fcf85fe02442b585731f9d552e663841b18295526157868eaa8f15cc2658563099e0e2c17e8051259910d6048856b0ae6133473783b3086a54aa8dbccdf236e33121bdc4cb099e0cdc1bd518b8c5616248c55545806a4acaaa1c5730ad60ecaaa0c60f0c3654fe01a8039087954f60d7896caa770a0c1b9553991c611f44784ba9970a11fc5a347258c36181c20a46f9867a11aa141c4cb099a2ea20b1c0db04ce058c14186f90e494ba601992e8963f13342678b1eaa6f0634102815eaa6b017c053807aa697082486d400d801a01ea880c1cf23ad058e0bd826702c541fe04f80ab17d53fbe2b5856326963fbc95385e49fdf54d42b1907f1fde064488055358c1e181c95295250ce544e63078607227219caa99c50b0a121caaa95d52b0212042c5f05531806600dc10d4fa58b9a3e94854552f8ad6158c2f480bf2455457630784cb099a181c8ae8672aa5b1334268818d02dd1cf639e8c2caa57300c0878be4aa53017c385512d81da11f48965527834a154aa92c4cd09a206440b75523980e30642778c0e8e7b1cf4614551faa3e30caa90c321063e332aa8fcc2909de30f265cccb919bd4cee2c4862b2676274a952c4cd09a24a9265ccc6d09de32e2a8ec8851216058441f551b99be32bc26a8c58aa1730c461e52d78aea187496b5505890e1302a80c70103b153be1a094baa9a3067488054bb83362eaa8b0c4cb09a2458283acc2b039230ba649d07505620abc5264c8f97a2323c1b18c92a96f2f1c61581cb184d30060f9811497c730045f1810d183d51c63f18f24a7e30d045d553c380aa014c5d553bd989631cc0e58bd0a6d306040c28c46a69713342688243046e05b299fc60f0c0e19d299ec5e105a108b60c280ab04590dee1bd82fca643163c240868ca613197c7b552d7a6960a9a618cc31184d4b3607f80f3218d3d66966847d1eb14b365c5848116851e4e2b985630f250e3e0cb930906820e3a8c5d18b09ad320e62c8c8303962f7a953c19102bd498626584cd00aa014c2a151b78b92320a8b0c193029d457633a83410fd944e630784cb099a181c29f81910cea443e1a0854298d74b5c6355105849609a2880c33f1755410e2b485710bc93f0e19e90429f5f3f147d78fc2a1eb3854772849f1db940162b093689fd71e347e24ed7893a126c76b4e3ba8d21a3a5dbc45b0ce122862c786250a1a49c47ce489b9142224c44d8039006600d41d783b9299e5402591c62529a122864478b23110e11f444d80390066110c1d7834b07720edc25085bf0b761e1c71d88a09647226c01c8033075e110c1dc890d88fa3c14953489b88862434449888f08fa2edc4438b11113616fc59188a09137110c4868893111e2edc443847d007200dc00a801700663f94782878909420ee41df83b11132226c3ee8fd71e922234249842b28e222847aecfc5148d226e23e914113a6226c44a8531175d3c167da86b3208a17cc8d04bb788fa00e4019834b177e22642c18f0507620ee4250878b0f121e947da86b30d0e17cc8db8bb69e0b0d2c23e85610b7e16ec1cc88a1148e3f143f786b313a6225417d90f4976f2efc44c8039006e00cc1d883b90b96141c7b984ff176e225271dd261148d2c8e2d185b50d262c8c44c4bbf8b6a00e4019834b2009220631d8880976f14245234aaf8b72194c9ff490d955e) (q (ReplayFast.packedGroup 6 0xe1a5fbc7f30f4a208a5fac5a70b992fb615a82cc97d7055c8514be98c563f325f3c34508fe3db212ec277049609725f2c02d1ec52f8609f8cba97b30efc9384bd785624cda5e9c4c320c92f460e68e1e9797160c3464bc5a02a1574a894bc3821e35ca5e0cdbf1a6235ba5bbc0ed256211c25b7d24d0ef51ebe068924c8e9b189493d473d8b22549a392c5831f8d19de01b80330af615bc10d4501816a5122197c32f222112ce0f98228895710042068620888319243d7422b8b664eda0a2c041028a03fc07c8c1f028654aa0a2c041012a0b8430d860717be029c0a2822b1f6230aa115c441028a4b2c58f8041012a0b8426584cd179e08aca9682c5180630dc61e951f1866106c5bb92d5186108ae2208bcf028a4b2c58f8bdf013a010430784cd0c0e19dca96822b0956304c60c8c0b2a46197c56f44abaa5a183c5e786070cee4b2c58f84cd25922b7c55f91dd0836305c1cd8bf0845754b439e822b1836099c636444189562f7a0a2cbdf015233140a28bdf014e02745e18bea828b12cc0a28bdf013a11041cb8bfc88830b142808bcf2a5a11045fd8bf109de2fa2280cbcf067a54b4162850108832f3c19e860f0c36181c339846b07361102280c095099613345f08bfb17d22fb4133887715aa135444b819317cd12ce5ef809d00822f941cd8041187505165ef8041028a12ac25a84ad187512ae0548cc4828b183c30d8145091a10ea0a2cbdf014e0274020809505c2186c303814509561d3425985010e4a300a259c095099a30dc5fa8c7b096212cc5e79537182e331c8ee836716611d3604a82e10ae6158c1c684b31881140624b80a7013a010401f8043012a1d345f28c2b18662f3ca9b82d50836547c28083088e9b0254170861b0c0e1c962598414895705145ef80a9008215ac2b98c350dae12ac1d646d7812a0b84392414597be02740548b1f17e60e9c66040418082029404f8bc125b60e6c5ed404180821b5c0a1c03300ca3eaa020c095013e2f2c5e88bf105aa2f145e78bfb09a2132c8ea8be709aa010c04d8041006a050c19e805905d206343a08be90e964bd20a1cbcb09a22f1426591d5013e2f9c5e88041006a2fc45e78bfb0086026c0a1814517d21bee0c68058828b025416a84d525de4bd20a1cbcb09a22f1426591d5013e2f9c5e880412a8a2fc404a8bcf17f613542ba861d099a0f641ed86fb254a2fa45f782a725ea13bc3a68a470dde051415581428df7027c5e58bf5178a2f3c5fd860f0c0e19dca9d849b020a2fda020c09f17e202545e28bcf17f61354307861b09962f84020833d07b22fd421e841b023a2dba020c09f178a2f3c5fd809f17c2025426a8bc50082026c26584cd2a5a2fa497a84ef0ea623ec37d936f23e62fb25e8c09f17960e545fc42998c8a093c14c4bcb80ca0e6c5e2809b17952f3e19f8c60979702641048ca4978b02ac83f80ad18f22f0e1cd8c7e8fa3336c2168c1a8e2302ac08f4095995e102c04a46d3841202621f4c4cb09a24b648ea8c5686f702d49a54095995e103c04a42838836114204ac095195e132c26684cf05060cec17e835525860fa41bd80f901122f3c3698bab0a863d5c01a8033005200dc32c85c518d61b5c3888cbd18a232c4633831d004a414a388c7d11846042460843e98506133c65784cb25860cec17e80950ae6158c1c58bcb18c231d41f48c7b18fa311c070849b2a4a1c440bb8c5a8e230cec6308c7b099a549406a8c5b259630240178e6f178631da1f4c0d5195e0a0c19d84cb099e0bf496185630ae60e2c1f48711012a318463a8bcb06aa13349658c6b1cde2f1466643e998c2132c266817526d205fc0bc854318920fa46224bc5a59e2f140e58c53180a313424d8bc2978b4b3c3f08081063e413c65986e90936047a388c095050632bc19d85630996133c17e857307162f5c5ec849b0e212f0e18f8c208e2332bc19d8c61179a4b0c5e4817f012a038463a8bcb17862f043888bd10392047c3878228978702540708caf0676318463a839717a600c418f906e850703546578283066e132c26782fd06f615d42688bc5178647ac0a94bc3812a027c2668caf259639bc6388c6b259e0dec5e58c5d17ba2f5c5ec8bc317a62f2424d841b030613da62eccaf06f62f2c04a809f0996133c19b82fd06aa133426893270d9241640ba816f18ad2f162668caf05064b2c737837b012a132c2688bc525d23174631d08d02a52f1604a8caf06f613349658e6f18e22f142658c6318ba35c48634c63812a029401184cd195e0cdc9658e6f259e132c26782fd06aa0dec2688033016e008402c805b02ea318a5e2cbc117864ba45e24c75815602945e64c6398d6318a638d52119620cb465b4c6b81c203646094c638d72413c03e8bc3178b04245e24c5d97964b3c5fd8bf517ee2f9c5e08be117e20cb4070849b03060294610c41b09ed0a0e04a81190982025465f856b0ac60a0a607c031005e318a603d54b19650a0e86183730bc60a0c66f4bcf80ae013c3694bcb804a008c5e446d7815a4b72369c4cb0ac6133c17e94871f5510d649b847d1271025604a8c41195e102c65786d3086a1b5c90e8bfc8daf133c265833b05fa181c30784cd0cea4d6221ac33b08691b4e36981250202158c2b585e3218633346628cdf19aa1264a9d44358ae6132c2b184cf05fa122c21a46d397fa) (ReplayFast.packedGroup 6 0x3d5a273c45f09cd205e24484bc8ef33cf4835475784e219e21b8c023004e0d1423f83708dfb11947f64683850e43841f384c08c3319bc168436b877e0daa0ecc023004e18640ec88b50b1e3b6c47041d991c2076448183d50696186434188170b221bf423c8fd111f223bc3a487e31e151bf60ec885712051a0e0ec8903004e009434181d9120611e4a0e46198dfa21d445a858f004620d401388e1068a0dc43ab8fd703b2240c30c877891df009401387fd8c56136a30cc5990ffa009c04a861921aa0394239487583b2240c41a8857804a009c341d4c90d0520d6470847f08fa22d447791e30df91de63bc8a468d074cec47c41d983b222d478888e083b317143418a4703b22382341c027012a19fc79c87e51df242a43418835230e1bf640b82b110ad1a0e79c87f30696009c04a8683102e3e842df89091f9621d2341cf390fca3be4854946f0b06075447086fd0e921a0a79ccef90f4a3dd43cb834b0b06009c04a802509b623e42cd8d6f106a075440b8f5f0b7e24248a88583248e2fd20eac023004a0752788c5830046009c23f834506e21d643f291a11df318b442b4683804a009c341847d09b623bc7ef88f883b3240c2c1877903b240a43f48f0a8ef30ab442b41d99206160c01180251df220d43bc8817034a07647ba87e51e17429c34688f908fa11fc4778fdf11691de648185830046009c3bc88b51db711fc1a2868d1f520dc23bcc027012a461c33e877912113b3e053817920e254d2610c0dd184138fe2d78e3e9d8f341c0e58e2899134e1464487cc8c33186412a81b506d918be261862f04961f02735c5510aae53f43434e59a9fa42a2728c33d205507f62d681fc8b1b16349d844b3814212ca609c24d18253906018936082c705ec0b14e3f8c864dc270fc62d28e536d63159152999b15e46664c5388f6314a6b7c67f201135762c895489353189493948978c4e225a182c31b06091b4e05a86d28a03081428043f587ea26a21fec3fd28d523d615c88f49aab1654a6d407d857201f2698c02d1b7515362cb854c9a4708c4a4a4ccd8ad243f2665c6292725331e20b9204998318b49bd4c898c52495260fc629234923f6313923e912f18e49d04821804e4bea03ec1b1204900261a0819b112d001e1b180090d9201f4003800f183d07d63598f1d049a3c4491b40e7a3da3e72001c03300720ebc24a80e7000607d441088a907f2322447384810c72163c3128766906f3f142a088769043039c0fa847d10421dfc3fa8fc50a82467c47e85c30b7620da47ec11710ed21ce6db8d5f021a3852410c1f51f5a00cc01a87cb9b6e043c6af469b8216348a0adc1091b6d039e00181f5006600e446e88ad01ce23cc2da83b1022e23c40ad8e411061056e2bd82372181039e46e85a701ce170c08b88f10c821f2c34941178cae4ffa073c8dd002a005c41880e711e216eca0d40e78f961a6a001c34b1fa2039c01c8033076216ec2d18caf070a0b849b38bbf03ea0fe464484170006045c41d8833255e42ac734411787f23224028804f0a8a467c3f98797022e23ec7348906822f467c3f987a520461e5c1fc8c89006619040ad811711fd056e2c085091c7e17340f98d5c822f39a4a328872800701440278545007200dc019803511ca20e491688fd022e142c7678d5d1db639646da8f0b063a028c0b0815b01b6000a073c03900660d2c1d885bb195e0e141709367177e07d407388f3106223c434d87f30f2e0134027805107f23f4464490511cd20dca073c03900660d2c1d885bb177e07d4a9c864107f23f44644804d009e014423e88e511be039c47341f591ee23a423e81f5118233042da89130b8620fc2b7804d009e44844108247044639e20faccc10b6a244c2c288f7077e16ec48585c3107e168c0198039006e23a423d83451ca23b1c6aa84ef03ea4d042e54cc191ee00cc01c83af006a013c1d883430696230424a88e908f632fc48b91410fba3f5c23988850512218c13b8d3f021e363a65fc039006a194422d8cb187f210f2657c5610ace0ec2652c179218a12ca651c6030c1210f2644c039006a116c643c651087931fe07080df0cc931f607f84c098f70f4c84483af25ca483263ccff3191a066c1ea85b5069633841d680b51ead31de1d5949e98eb0eac9a34c71839a54d2636c0b521b60d2c10042e985aa0c6c1744c6b8646009c05680df0d71319e16a930a98c3008c04e86b098bb02940568d1298b70154029854698af1e54833863f04ee4e14134850727a919ee036867a976f19443198bb698a70efc8308fd70f0e52aa53ec5870346088c0e942ab8556093409f862f14fa1f8a628c24b04ee1e62570c6130c3e2b84a35802088eb1cc4814877f0fd211d42a7868c989306ec1094c4583c2079c0978150987701649b7819b0ce530de0608f3926de19ca619c03500b1307e013836306463cda60dc5610ae207a260bd50d0521304e31682ad28f53046316946e9817160c9c44c098b124e225d9c3950d412df60d48bb28f3318bc8c047019c42340c0e78e6a8abf141c7d3435f89020efc76e435b8562163c261813f06be3c641ad915f0fca3dd45be87ba86b70d6c1b395010abd0d7e158858f0f221e643a487a90e021f8c0ec835f22bd2df61ae81d88b6316c45be4c05855e407a5e9c24b17a5300e7c8946e89d318c42744bf9895a)))) (q (q (ReplayFast.packedGroup 6 0x3b0c6f3805f05aa485290bc5630ae60e22721ce4302f23992909c12d1ecd48160c4940ca3e70814763c18d02d5215e32188569b87111c8994dbf8cae10f26b7c27702c225ba13dc27b04d603743324d29856a35bc8928fb29a3f35946df810d1a512f065e0810b0212347a5e1cd35178604246924d359b862f0c69a4ebf9d7e3b1c68c83611a193b1e1b183651d853afe75f8d1306ce3b72710c181030a3882003c323000d1c0638087298e523b1a3d4c1a90f5147b619b83ee962b02e492f4291855e06942c88b15052147ae32583f308fe44da8eec50d24ed0b3e1f583ed0fb63cf412182ce853303b414c51d5817e534a8e6c1b12373132c2ce857c980b0694602508f9e623bdc127908ea36316449fe4f2d834a0abc7965177a2ee3f2a7e1c0331f854696097814ca303182c30f8414a2f7018413b872a9787042c5e1516d8036095a88ec94d01a225e2695c0c91a6604240868d2a92c30b744b08316a1df09341278a3aa1d31e949254abb8c8a19043218abaa1cb127c6f04f9f849a3e7a676cdd71bb20d8c67650df816a0162862cd791a7204346f750b789c2495a84ec2e124a6025484b4fdd869616ec1d844e7891a139a7cfc24b153539ae78f94f49bdb00dc0c880588883092c220497790f625da4c8c991216d35ee0aa9257050e19e26b4cf2b29e904c609881529a0b194418a830d21d133e61ef83d900b126463288439132219c418a90d697a334145e881c9039e34025e8cbd119f134b690b8ede994f073c26a8468983f015402b824693431944a61499f9b9637842e48dec93231944a158670930f15a42b0953092f74a8c0aa8233042525be32282688eaf141c3ab4961803e095a4a7cd69021a34b2493ca95049628f240aca4104962a62340caa504962932106c20d072615f22f6c54f0be61a042374469930e20544b084691f3e268415a8927129e16bc79d899f0bda3f944b745ed88d220544b0894f1f3e268415a89270b5e3cec3f8902f12f617b486f899092f717b44c8844308ae44cc4bd499f8bda26442468f9f134220544b08469056a249c2d7894f130e3cec3f78fb50fe240bc2f6899112f63d24899896f08860f4c4cdc48721dd17b62f6898692770efc8e645ed902a258423e84691f3e26847ca87ef0d661fc483387f31ee20ad4493894f0b5e19148f480e521ca25ec49d862d04960fdc7359447223a15fc2f6899f213a266a4cec62d055a51fa40acf9f134224ec31682ad28fe253a181c0ed06051bf622b8fdc88d311a47cf89a1183e2644862899d130e169c37e896f17ce25ec8358bb71ea645b237ecc1f1322261c23486fd090a3ad237ec81508fe25bc09286fd0595307e8d8898708d23e7c4d0894f0c8a24ec125862d26e625ec5db8f9507ee1fc48bd90670a4e266e7b1899a8bdb3e7c4d0801312c23f8c4938d7b1f9511a64c3899f129e3e7c4d0801312c2329c2a08d7b0fe2307c49d4127824e46049158469096a17b2862c81508ca46048629504a303049c948922b07d64a4a862c3ed07d63cf433c85e1059d3e7e86286551f3e1aa449350c592f6261c8c090c509222642862c94f1f3e249c35482b91e8e194c4cf899b088e44cc3b28fb520c225bc862945d0a7e3ae2862c5070a1a3fcc4ce4f9f929e3e7c4cd8161130e21ec4bd83f3218a25848a9c24f227e03b48d250c5a18a253a7cfd031056e25848a982ff130e253c12781a91e121cb4817887b12f6192c7cf5153929e258412781a90b72194c2818157130e454c78451b188fa261a8c0c94f2302069c4cf51818d42266c8d8929712c246044c351b1a07a249c350899b133a1434a3290230faa4e1449d51a5a2161c628cec18520dd461e25287df0d19460681e8927129e0584127919b22a71cb4833913f10f625ea6bdc93b07e625ec2ff87ef0d661fc43ca90670c7218948a9847d288e46140728fe3129e249c13b93850a0e09a40ab81611af6266a8a9c3f312f618943f786b3234225bc245899122a3115c8d55111830e13da87ec621082a0b8404a50e587e603443259067205e44cc212844705fe267c49d824b1f0e266c2d8862d133a11f48b9946ea18b25ec06882b72183035c6d350ab8c7a3e343ca919d09e2106433050a38b5a50d2844c2770c7e199283fd07f02d51ea62d487a8a0ff063c0c88672a0e30d1423d8472a0cb4f2c3f9505d88ca121c092905387ba1302828cdaf06c633aa815ccaf0bd140963158510a03f16141df9264a013163c92890609fdb24dc1578a409807300ca2f4fcfa7fe241a36fc45b08ae0dca36cc02d0dbe0c7c36c428381ba0c7c14143598b0a1e941ac87ba86db0a9c913861d06d907d615681f49f934ea43f94fc7899618c43104f959e721a5c34c877f23713e460c495029f1316749094f6da6de4f9a37ec465090a1bf43414f638c8a194422d906b07f22edc138850704d6032442a4f398fea1f9c23e91b09e23193c29690ae9e1717fc1494ef9868a468423f927e8317062c9fc406980d2023a76dc33f07dd345611193c49a1f02349eb912092130adc6c4490390a20ab444848f9824248aa0eac58703a90dae011802706d50dc62c783708ffb009401385890ff923be319846511c3193433a48b599d6345420d8d0e90eb0fb4872485781a23f2479d48358172091a273c63108be194433886750a6e14e427380391f12) (ReplayFast.packedGroup 6 0x47e460d51a5a34a15f2932d2651c353ea62ce94dc9d9333dc70a83651c1d36e67648fa920dd311e04f80a519c92ff61338dac959f096c3664961940a11fc4f747d1988e2ff408687d087ff1a14a6e8b07195d0e0686d83b0869f4b3c7074131892204c20b5cdfd1aea099c6f84133826605aa199c34b26cd04c61c086f901ae04c4199869d01fe3822199c5c507020ffc245834f1b72035c9fc8131011202341a585bf227a1aa4a2b92e7133e0ec4199946a87030ffc0988089069616fc33e85c50c9a18cc23391c11e8e4b9c06b8961076203fc5f1840126160e024b0c0391222258479e8ace82630ffc2458131212f1be4205838682630ffc245834b0cfa193431984670816100406b8387071a449c9ff86210736166c09891c104ae005c61b84358e021f2c84b9277055a10d293bc95f08fa25725f1d52b17c5480e2cf81e6a2db036406f8d92a1ff36f46c585c91b5d34762e48eb899171584a5a4bbb84ce3a121ffc4090922322c08383ff28ba110c9fc846b220e43fc06b91c11a3a0ae49738de1212e2eec9e293ad2741347614482ca99170ffca2e84af28d6441c0d590ff0672322c16180ff063234748b68edc9a3b34748b6cebf1d7245b41b9850d168d45b69a3847d2819322e1ff84af220e51748db91c128d643fc9fc82190cfa110c06b828905921a7415c8c8b013245b42554c8b8b06378469e9097278a4bbc2e493a104ee3a421ffc4650c9a119c319867d0b8a0ffc645810724a610048e08f4725ce4fac3108257002e30ec30c944899170ffc32686330cfa47047a3842d02421f2c04c916d0802335431043ff87fe041c06b8f4716734b9c6b543ff88ca1934319867d0b8a47047a3842d02424b8c1ff8b39013245b42008cc50c412ce623292e31bc10ffe2e284650c9a44f4161812125c618cc95386731e8e4704233867d292a14e40cb83ff24064b9c59c8ebf25f6327c62c825b1915480e33e846708ca193489e869f0586470431992a70ce63d1c09094950a5e25840cb85390b8a4b8c9f58b3924ee480c1d8549580b2226c97583bf25f6302c41552eb915a11fc46e50979a8e366c0878dd4967318cc232864d0cfa425c205840125d63afc3108249167251fe38081aea8af0ae4123524d8d3e15f26f0cd571bc2043c6d74de787e6515a3e5c7cb1bcd485690a8fc6987702e461d499f9eaa267c08492731a5617246de5215a49a479c0ca910c9c133cfc7044d1da42a3b42689cd031a3a17246894f3f9e7e377aa39c05108d528961d18a24a8d712bc235545d867a12b42354b39a5f62ba459c8b2d13de2aac31683f30c96515aa27c0ed2205512676e8e790b923bb2971c33d07dd4b660cb910c9ad74b646b38d2f021a35aa6b3c10b0212349a699c0b51875056e0ad8e1496ef0fcc5bb4d2ba5c6372a0adc15b1bcd1a6e6b38d2b0d3634caa23c52f00b13d567aa8dfaa86b37940848db2a857007c583541b8b4a291a804c47d20113f4603693eb00e90d3e1a58fd080cf019c0474077869e01daa06c50d16790e162b1857307094ffe2b185730719402e1a6900b26f54ff651e83bf1485359e6958d66a7f3015c23553eba57e5532893c34b224d4f9e2b1857503d144d62b39134a7ab1584a274f4d8a2e14345a745c1a43217047a653cb8b3e0e2a097c12f02a5488e31a9222a78b4f141b983bf14b54f169e28a5725f62c8a9e2c3bf06e64ec65358fb914c14bbe97793b127122a529d8c3bf06e62b0c7dc8ab6a5f7294423e8a52a5df271c1df89cca5d74bbc9818fc6a12f0784846840125f50ffe1ff909705f92a062e292eb0a2e2a029d6c50d055a291a9d0c373077e0ab45785393855a25929bdc02107f60b7a9a3c47d09022d0298ed31d2635439e873822308d2145c4a050e79376145c4e04ff98c5a42a26f4c3411ff135260868d489baf04246eb4db9868206ac8734c819bd204246dc4c73875e0ccc9a34c47aa1652dc2344bcd812a07845e68c731902329c623537181e2041a0d5c33303554da61a583b0a6c711ac9b0c05705114d669738bc0a69715a4a845097899e425a9a3c5bf07660ebc1a88316a68302b4195906e9b0300b46c0530ba98a1882980c1091bb94bee98186209e6f021c02c400f804e4164364836725fe003c79b52f580ea0082977c13102a613443104d1fa2da03c2175c02509aa0c9c1754c619a3e31826c0c031005e360237dc0370df54b961f991369ce30e9c7384d3d9a7a372c0878d8aa5c737ec0848d8aa5bb353c704810d1b4d49560c4925497432e841b952db803603c27d4c0ad1f51437e98080f09dc300cc86f4d1f8da247c25e0cbc11a3d3b2696d8ee106423b2296dc32b063a3b5296ccdc51a6e043c6ba52cf9aae04346d740b1806602c402c4fa9813e355a5d0c50d1741174e7d483688ba3192c9d64123824601622a5c5d30a961742965c49d1ce53e962c186251f494b0e69e8dfb021a362a958cabb0d2548ce2d38823157648ca953c2c122794a4e23e8eea81d303a41f7527f84ce1c9a93dcd931b9e043c6a052739bc249cc707521da43a0b42357c3bf06d108a63578228a4ef16840345273821236ba938c1cd010130860168c20a4cb36f40868d62a4bf02dc8f65255865a4b8a929c0bb07dd49462cb94bca49b1674793c6311e4d491e199843108d548fe0138f36a43b048402c52159a32)) (q (ReplayFast.packedGroup 6 0x3f641508c6d02aa403c87141559fb2125410c80f901ae0a8463680ef0cfe403c1498387241a487c17782fb082600847e390db0696014c1d681551cde13ec09c4293843203bc06b83d701320a4a6a2c2b1133131b67ac949f18da0ac474b82b5272e2582636c98508fe25b21a6cd4d1b4a043470342d985b24c2a150c34d043203e421780d7054110be33f82b5045e438c16381e1226a4f548e68cb4869b31b410c42a1843206d457684951fb23d644b0829326be436c0f0913503ce4f5402a8053016e04ec922859d070205441d6919f1706007c21787f326561e5c88b4293892a3f1a10cc495043237fc14982a11ba5086610c8fd920ed086614984950432374c6ff82a181ae04246cc42198526125415080d704310a867ec8293020e0234a6142939fb20a4c83b84951bfe035ca6c8d448527039424a8fd905425204a628ea327d63d6460d8293293d0a8696d808d0b3e0d340db93bb28d60a82a62d4c329b2347aa61cc1b055a527a40ad261102952f63168a36a96b0cfc92948058c4a4e6a1bcc379100952ae9a2828887030cbca5a83b1070252ac86d54b5a57647b4a55c01f00a60542a4fca6b08fe4bea83bd49f056241daa4fca43055e24e2903c189240d363606f80d91b1952567728db708363b4282fc3db20bd347e06b8d1e8f070cbc3c18e6e8eef184420a41b78b3e44d40db8776a91b4b6c0a84fd9892a50323e2c23f0b321f140f39345036605420dbc1b71fb1520611f9480a6170cbc98554818b3203e40f381b701e104de09b8620a8d70cdc1c64bf797ee53d2a2ec055291949564b182b114914846071925480cf02ec033503b983e4842198c1bb056a40ea16fc33706620b7a8d6c3e107b646b265cc591197146b679e933d0cf10e0617e832f00aa0e0287ac625235908562b482149e53169c7948476852709341494ed79dae43d2a06d40d1dd50a4678e86b30521515e30486110ce150d691586709daf3b5c70884991c1d01a605d806898db19fc642808d0b3e041c24a80d718da3f1aa06ce1909363b9a626c09505d6208462652cf8b6a0f549678c8ca80318e47b753ed974e2c3c0098acc99fb33f46714bd5812a0d9c1b08bd4a7d72e1c23f8b48a7d30254170808d27fd098e38a82629837306c57453e18b664ed26f2cdb3280237929eecdad1b7a13bc6c253c59da63bbc2778e5ca5eb4b6c34292f4a75b120423e89eca74311f459f53679a4e07cc6c2530b8b6a0eda680c0ab014a34021ffc341067a17aa19cc33907fd4bbe76192f11da10c9e04a8327063632da8acc6390c52150413b9158a59f4d241d85231806600e41d742419da248c472d423b8476090402c45ed8d1a17b434550eb8c8243ac7e2528b9fca3f1293bc4a30d6a3ce2930c24f049a28c265cc58908d12e2665c88fa84030d2c1008b889a6700cc6995215861e0082905ceeb1dbe127470c4ff18b063fc289cc39b1781448e6a78da7021e377a189c31325e534d67d993ec8e971d2c1844d2182160424690494f9786253c69a4fd1984a042460e4fc7a99e38627d1c6251f4d001e05480069cb3169c72c4bc381ca2f0a340d0ef0d010c0e23e83029a2b161c68a4c678636319a259c17909653e269f595429e9b12449ee4c738a7231ca1fec35107f93af62d493e0994b00bc6524c37867a30da71dc62d1c7522862d288a09cd737c46c2810d1a75347668e8eae852739ac1494cfd83e633f2744cedf241639ea70ec99904462852290c32b0a41385e9f484d89a17342c76c8d1706c63b02590cf4d164134467cc8fa317e9342e70b8d0b06c2344270bc36506ce3af2109c5610ad2084a0a5c14b2445347e6ad8e13021a36ca09bd30304ae04dc0f14c81853a0af2639c14b1f11306e23f8b028cf716042c38468843350d4709413182621a9c35082b7043216fca6c80f118e60cf433d42198262086406b8b599c3237ac0848dba96432d645a9435381f235aa10cc131207a086435085bf260e31cc0598099003a0d4c590420d841a01c25fecc811c2d2fe605380a91ce51fb62e48e888fa306040bd8e1c89bf2ff472742a1847a08e486f4219834e04c609880f9043204c407d82a108162fe484b43ff867a0e1a150c67d0262193410c80fb0816103420093ff19161884351829d1a3d08661ff945d026210342008491043206ac150806d29b244a404c42a18b7e19f49f58caf07623f442bd80f105421a7433e869f22450ffe09880f90c9a04c433e840d08020ffc97486210b7e1a8c14e94d887ff100420684650cfa04c432685c518361f4426f83ff0d3e1684891926125c64faa1ffc7d10cfa19342008fc70262137c14e84cb0a4a1a7c23384650b8a1fb490883fea21b520470047ed826203cc30c87d089bf1f443378c1b08ce1004206840b0c9a19f42e290310d4615842b5862109be1fb416444df8a72443426f47d1a28a19342068673057e04c40798c1b0c9a1034339867d0816100490a928b228a1a7c2e285a10fa2448e310829d29b9306e2e28c1b0cde451434f912324ee158c2ba926122ba44e41c781e4a4ef306c2e291452246119c200840d0c9a19f431091f903c21fb4557879ea3f3065c8fb512382621004206840b0c9a19f47e39123053a4c0a60dc401081a102c326867d213219cc60d86a323f24b549f351f9880210343108cb5057e078260dd3450ad6) (q (ReplayFast.packedGroup 6 0x2fca6990c28013186430786070c362e2400486730c3618645c484670f7d2e265c48c0f0c3630ec6254bdb97b63262625c09505c20e142b186190aea443c0f180ff19aa2f54380953c9877186c337861925aa03fc62f4c0f820218625edc095099633645ed8ca718a9186e3038619012a0b8430d8fb09713049430c44d5812a312c26a8c9a8f271e4c7d546198c32183c3038b890ce62f3c61d8c0f188300cc7c44c3b8c32183c3038b890ce6303c1a0904122b92e2630c8c0f0c1e181c337819925aa30ec06092a5186e244404a82e109961334a8d8b8898773324607866f193e30ec620856b0ac6178c66f8cc519aa127495a4c3b981e183c30386190cde119c96a8c3b18b1327e607866f25aa041462cd3e7012a132c64f8cdf17be329c62c4619981e186404a82e124a64ffc07c845b0286435a929c48b0c31443e307856b0996158c26686070bd2443c33950d781ae2f8a30ccc0f0c1e15ac2b186070c32179433992d51992435c19e925318bd2f260e481cd1791435e30c860f0c0e19cc2b1857521ae079ca298c5ea1af303c30c860f0c0e19cc96a85630aea078c8f28f888c3318646074cc988ca303a65ec0d71f8d320e24583ee98bf15d42b181e5012a0b842658c82981f317c99f402b805654dc6074c5f997a317c30784cb099a181c3388cc9033a435c82f803500662f8a62fccbd18bd31969f380950996319262fc09505c215cc2b1945d07124b54a2392bd27ce317c61a8c27178e30bc1b181cf12d9317ea2e92d527ce15d430e82a7257a0c94a238095004e0104952907718be2fc4625802f02ee41baa2ec615020a345aa29c4d118d930ae0208c35015e30aaa23c60f0c0e19d4a82860f0996158c26686070ce233245e7909f21ad32f630a80fb1a2d3256613817718512fc661780e1192900ae018802b17e10c9604a8323064a32f2887c197221d31966138c2f178e329c61e4c4f98ca05dc62753ef80a201341f753eb87fe11aa9e0c4ef11914dae196936aa6930dcc476850b11e1320ea8d8c8308d1085e2b58563042e17925d5c051009e2eaa10bd4d10bd106e610b81b8a657342471681cb1cd9177677b854087470e8c2da839b269217a22ebc5d70bb94c2e9398329285d4c0606d80df1ae93f662d98fd8a57714fca2e85491eae0cfc7ee4e438b2a165c26e92bb0bd535366a68e42a49b19fc14f924ca5a74f540f091351f260542955c9d51392111c4e6525b8b2a4ee26f1c5b50afa0e442f447838f06378a5ddce4d1776369a92bcea51d42126474f4133832204ca90dc5eb243617a21d4c3a91d61468e0f0947503cd15e62bc81e6a1730c546df470d8c72496c33246f7988e352c67b44b3931a088c505416582f207cc25981650dee1c320fcc5af03f1424685c8e6c9d7715a4848432f863e0c9475d42eb887a0cbc20a418383060baa823c49b23450f362289047079934b631c86451a59487e30f843c8877180c304843a9a5b190456f4c5b8b920f3a27ccd2d09f2316a189c657062511862308058a42f14b4a23520d86e629fc5198013148547e60cb814c942f143428b8a16a34b0ca427b4ca581423292544ca890e5531162cf8c44a113495c0cb859b234924ee49d945ea02f111c8444f239e461d343e7854f202d47360da94531e0e03d4576517587e645ca8a7c629211144767b98468a22f106c25050ed8c6214dc8764e178b02385a794c3f31e5143f61118468a1d713148a74e7f8c8639fa872c6250c5a299a82ac64b17a5403631991749fb316542f44f0b8c4a51ba1c5c3e50b2e0e2a76cc9b71e4a248a73fc6451cfd3b06312862d15253ace2c382230346075a494c1a5035224a2751c4c521d53a5e31286609cff18e455f481787a6205a73bc6310ce11d8e3b193d09c7b18d4a264c578496315a709cf0b27dd381e9fa8265215537662cd8dd89bbb1d8c2e54ddb8b764f022adc6130ce911de2ad84769bb30bec31a93b88eaf1d5c9554d178c1e345a2dbc5b7046e4c426e2c24f1465368e316862b14ed08c62db8231276908a60c28228827306f412a813898c300ac6304b1f8ad62c7c1db4d658c2619ca6adcfb326f52ebe5d78f2e97430dcc5d092d29a3b347473642198432381a592cb252925057e02e815e9a9b05ec0c28e3c9a97311c04e8d369a5b0cd46f64d1f812a0b8490b4d178c0e187430d90fc995b06140c38e7e98db06540a6407380e603c2141c2831c092fb66a58da3021e376a3c1d0e51b891c2e8e681b120a91b5e0c2870a8a6b34b470c45338a6a14cc02c406380be018c672466d839a1b1c63844fb9a9a37740878da488274f5498887c487533abc24c8eb4843308649808d64874319b43348620870307842ce91f8850737640848d9e843304246d241558dae0552105c3fb2019055610c849502aa3f8c08380d725ce253a0aac219092a3f640aa8ea31c263b8c070820b06aa03e468b80a5023e1ba482793270102356c0e68e7706f63aca105cee31c26038407c80d71a2e36cc052811f0dd21bac827906305063b34209820b056a3aca105ce131a2e029406b8db31d46082c88e8d1f039a4d7c73b420b9a2e19fc0e181b500f6020402e8d5b26be0e5c1d4820b07420784685859d0701104e68b8ea31a3e3acc15a935f072e39dc3c18ed9039a32b476042a1836a2bb2149c23717d9055610c80ef092a) (ReplayFast.packedGroup 6 0x422209bc009026d0e8600483a086f300241bc4ac780124b3a034c00900d1289600492f484030024100420d801208324c8c0091f5125ee0048a2492c3002469448a1801231d244dc00918ed209e0048fe083b700240ed44ab801212aa3c9c00929b91d760048fbe80eb002403a4751801250a23a5c00927391cf6004934e8db3002494d46cd801248a21bbc00906ed01c600480708d6300247d044278012109a339c0091ebd15f6004857c8c430024310466d8b06208a300c4c50c023e1a268c4d10e5518760b08e6a8c370a1c1684615a2e61a3a303c5ef28dd15d69d587f28ae7198c888866483cb16640da81e48ad718b43158a5489a32e74563801316110f0e312946f0fc61e543f287a50b062c8c4d488a127a24fd40178179078613422b1c3450b0651bc77c91310fc9156e312946f0fc61e542d2850d1c0e26a226ad1dd148d134607191a4899f28c40b08a6e899b038406e8d748997182c2ad443b8656316a216cbaf075d0b6667082d887d348c469a43c9849635ba167c127059d051602b81448083121402042f785ee501a1dac0791a950e160708d8c86db11fc7f28f990bde0d142fc943908dd0c9e9568db884f718fc13d43258876264210bc0231d9d04be097897a83cb19fc1b6414f81ba1b620a2c04f1ed9025618f8c208083166ca6a402ba75a2582007c591180900262b18573012a0b84015800f0012010430d80ff071a1efa004c009001e132c2688145259a03fc846815307362f6a0a2c145001215ac2b185e2828b05140078615008200ac04a82e10ac602fc19e8c3a828b00ac004861b0082003c04a82e1099613441c280ff211a2f54a9e815325f60ac430e4009801e186c04a80ff00120d9c5ef40098056025417085730ac601040048615001e03fc1c6908d0c0e065ca77861b25f654f415893bc8287029c3364041824a003e0158009012a0b8426584cd09a20ed4007804f006e00e45d580411872547c61e88f111f630c40a7848127d222da020c00f006a05140048bab007200dc014804f076a00ac04a82e1099613342688143269201041aa93ff27d20fa40a6811b189901060078041076a1efa020c00f076a00243a88041082e51ca0a1c00f00122eac01a8c19006604345fd404180122eac01c8327006a051401b8029005602540138c1518d232cc66880d902fa0b54277874b0d61003e015809505c21e4c26584d1001e141c0a1804118c63192020c0410c36120430d804102860ed4007802b0a0e185426584d1020e42340d792fb25d2054c5ed82b1085a2fbc0868c0c8083050c1da861b001e141c96b908d0081050e0048615076a186c00781430df2105c26884cf0042141c04192d7008206bc240809525e24bec1588c91257e32620a1c61b001e141c2b5856302862f5439e414389a2133c1da861b001e008428380952566050c04192d7008206bc0f28c35185e0d8415892fa83cb1274611810b17e5010626884cb02a641dc26a8b82801f337c00482170c2a186c1da8009012a15d42658563099a13442678041187a30d4a7783250682181c6f6832306c230ac97c8175032e30a46168c27005e008402d83c9178e52dc0f2800f0d9a09fc4b943c9876a020c83a953c8083025417084d1099e01043398cab19860d8424e80210eba2f74982875b07911d760418c9b25ae41da303c00927e10ed61da86070c2a15ac01c8573006612b41db4751aa8200245d58039006e00d401584cd19a231a46598c072781181e3a883b50c2a186c30385630ad6179419e90408c0f00ac04a82e10ac6490c2568573012a115c303836717be050c58f46078012181ca2d475180121334265853f0ac61854a77909e876b185426684cf076a115c58343b58ea2186c015809505c20e142b58563076a30f461a83610e7b178c303c009099a132c5908b512a662d5a1dac0410ea2186c04a8607092e15ac2b185e3012a0b84655802b070a002426584cd19be33145908009012a132c26683610e7a2d445ab875d2a661d141da8cb68ea31854339c00929de19ca39ec361079d185630a802b1a2d186e66a802b820200aa30cc48b27dd00ae0158035006603ec5f1402b8056336a192c0092785085e26584cd0c3614fa015c217005604145e792df18b100ae080821725be121c10b92d7020a3164004856b09961334a77853f29764af42e2833500564edc7f79161020a41dc61780410649179e060833d26dd085e0808409090e041410b85e701f604141cd90c68bcf18642b1856b0bce15d40f384cb25aa2f3430e8bc90ac615ac2f392bd236e265230dd4d12679085e00484cd099614fc10b856b0ac64cf42f44325864a02541708c8f17e2186a339c0090ad6132c2b184cd0bd214fa30ecd1f0012025417084cb099a323c26a8c9b16422d4230dc61b192a047c3768751079e313a30dc095004e012c8378761079e30d230cc0090ad6132c2b184cd0bd214fc8db92c90e550026607861b0012186404a82e10ae6158c33984b50e7a0e3430e87bfa5d641b424088a88c3b1cf484680090c3615d430e861901e60a9c44d8c0f104e325a39ec0ff0c3119ce30d8c410011183e157873c8c0f0d846624009981e2e2430c87bf001202fc19e84b50ac60254170860f0c0e30dc339952f18751efe3df933e987703fc0744b898c32002405f87bf067a3cf23dfc6190012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x397216dc5830b4a04c429a940d077211e42e787b70d661a1c6088625149507ae589837313be160c3b141e990f60adc16182b9057e06cc7a581eb183e124416d80d708d605ac1c281e906f64b9c1cd83a71dc249cca17930b18ba36040ba849f112241ba0f4ca4703d20e220f5c49105860adc15c82bf03663d2c0f58a470cfa21ec1cf837b11420e9c2ce80d70a7e05ac9ee80d10212276c0b08dc8873f291c06b83899cd605ac1a7816113ce277c4f289db093a156a0f5d353073603540f4ca47072a5454735926509de137a0d9c2c3056e0ae415f86a10b72194c41281b309d64f7ca49933303d106ce16182b705720afc32985b90d4220940d9935703d6194c2dc86a10a064ccc24881ab221a5454735816b069e41dc133849f1b6107aea4980d503d34b6c6b541b383360ae432985b90d42209411e81b303d63d5c65741b385860adc15c82bf0ca616e4350882510d206cc27c81e9071203543508491221a5454735834f04ce35e412d85d6871319f416bc39f03b507a62dc867d011a07a41a581da83d30c5c9eb81e907120b5c81b4b25885204c20d9c2c30572194c2dc86a1104a4dfc28181b3248a2cc40f448698b721a8433e8bb326fe06cc1c8857c8ec71d8ca3248598a1a142458d482990f6035a2ebd3fd149101ce6b586a10cfa4b6c039937f164a4f7c1cf85d6904b02d404c83a700364a7a30ec1091b910c5e15c82b7058600d40198037155e0c5c52388290c3a21a218bc2b905860c5c41282ad1081209655782ad104a00dc01980350c3a216218bc035058600cc88642dd9f7a410212bd2890b6642b46c493790cfa0e7c18b82dd0afa007c14d825695cb18e484383dd0a0e1304553c4431d2d293e7f682b1055a25723ccc2b10f31074e2c88fb7271e074a50dd0a105a127ae01a90ba92d304941b948a78b7e389a452c87b0261228e12486210cfe3e7c6e28a428d9b1b7c115c2fb09163eea097c22b1666160c30d8ae5149e04bc59b810327122e6c4f5422b8c362b9452782ad0c5a08ac4b48591034a4e9c553422b825e2cdc08183dd0455186e0978b372952040a198c6250c7250b2097caa7025e286c572412f8c362ccc366812f046e27ac4b49397149d04be09789eb0b5e186c59988a30b2a2cbc31586cd12d216445538645250a0ac4527412f8c362ccc45185950ac21b344b482b5066204bc8f2932a9147040c30d909f16651b36081861b29222cca30dcaa70c8a040c45288a71146160c9c087f30fe21fbc3d286b3149e26746088f2515ca11e44b481250d9a2cbc9c58bd3166a0fc423286330982105419b8cf90f3e186a366c1b5024a125c2ce89610d9a2cac5e1d2e7166303e4596c0d51ad52cae2d38645020e079c0f480d7043a0afc9af92451a22173ca8a816b031209d49a046cd8c6a16740da8f07224a43c407780210d9a03e417982c70f3e07a493e931d0682460225cc4870971287e322943a854311f45e24103954e040c1508b371e8e2cd431f8a4f04ee092c3168a1f15ca0ab40fa871904d2055c47a89690b22510a50fcb2d1e8e2cd452782770c5a06ec59587bd08fa2ccc60887e30f2a315c9fa8b3085432a9c5968a1f0c8a2b945f98fe282072a9c5278b2d13d62f5c59b8a1f0a8219149cb8ae50fde25a43598b2b092a11f48f48eeb18222ccc15080d725ce040c5e14bf381ca47a45954bd793d6293c5eb8b330b064e2457282b7224a27ac553903116622fc60b9914a97af293c5f88aa713d62cb45eb8b3504ee3a6474091c9056e4d8c7008ae51d42126c6604bf1855a0ac45728969056e47325ebc9eb149e229c3e98909165e30245724ad188fa1e3250fcaa7143726745274997a3de423c4cb469b820e4b9c06a869a9433194431983f90c41285e0d4864702c22b423b5c77f0d6a1dac84d84a302123fda42bc2c525b91b3630980f901f64d1414492d30f3e119c857833b230115c63168f25056251a211dc23b0b3206d49d281e7032e3cda2b6c98b0262263a1d8c3d3076212141c381250816130225bd38b1361107e50b9533143e145c51043b187163f7c24283d325ce3d341d885610ada15c49e385bb05ea0bbc20f848d024a130422184650a7e2fc470d8d63021a035c6de441f890a0f4c63d84b708ae1b321d8d2e71e9a478c09283d306964b9c1d882ff279e12341c58fdf090a1304221846517e6286450d841f0e5628042d383f310ae275220fc63923b227fc1f9841f00c240bc3f885409437130c5138a291406145c1f989d71912270a50cccb9143a28642348a1b1376169c5eb4bf3940e282450591d914192fc650b95331446287c8ec8a20942f286c50b8a18871712141a5838b090a0d2c2cb85b5177e427c94080b91ffd2fbe02990da811718940454be385960dec1684bab97562d625efc1a909e921fe2cc86728bc7165429985e282d305a41f443938b1e162459d423184621d2c1c9887e8eaf16442c7896a8d83131436042f7862a0bda30bc2b51fc6438c89280ef242a185a220c24b0eae11025eec50723522d6a5edc63f29052f560728ff0979f3ed473a46018c9618025e6c5070a1a53fa5e4c9c928822742361c4c50b5a1b0a5e3d043054d2ebea1887b49757436c7e34b89a88a3f1a2e1c5c318910e8e0768f42801300241d14b23801249323b7c0090edd175e00485d6963f00246f14b078012) (ReplayFast.packedGroup 6 0x354c6938bff053a21b4437842708fa02546ac45ad821234ba287c0351a4e00e46a9841b1ab219842d6840b0812143c9548d388a1f105c01a8d270072354c20d8d591ac212b437c8051009a005c0278d71029a4c74225859d0a1e52d407445ad9aae00d469380391aa6106c6ac80371a7605ec06d92ad081610246a885ad0e86001c6358ce501fe34da330c037006a0b74420450f8072354c01a8d270836356420b8d61095a1be432c80371a760d543308d4101b605ec16e840b1aa20c6c16a82e50a1e1d1a330c4170836356433786f88c1305ec1338be48baf0ca407186ba815b02b46fd80d51b1600b43308d3d1cda39ec1608e6501b603fc6818023073639cc5fc85d70c121b2482c92051a9a388473e820f025a0f1a2ebc6611b9602b46fd80ff1a06017c0808e790bae39ca330c0ad01e637ea32ec0e1207118560f093d5226a1c2a2ebcbf9262d02b608c80d5258639ec1cd8e730c1202b42eb865d1cf24b2c30a811f1a061bb41b294588cbb035408c80fb1a55187600f93648c2b035408c80f91a55182618e8e70815b02b41cd8e728baf036406a8d8a8ba329b423f8a548b73121c09294af0f3d16b66af8d5118ce355a2b6c56d0eb915be17a83868adb15bc2b6848b224115b664280c1036a1eac0c994d68abf068c1118ebc8ab716a42868ddd28c9153e3f987f10f4a1e542e592670cc112fe245879f036d0c5e22f8651097e4204304953f0cf20c5c2f583eb07da3cf218bc45f097e19e40cc865121021824a9f84870fb60c5a25fc48d0a76153c29e812308be12fa2a7c45f091a27aa26fc4c30c56174218bc679058a130216ecd3b04ce349a0ecc491070906ce0d98073062e0afc15c82c30d22076432688ef20d618cc7de82dd11c234cc3cf81311252137c2b6897f132a0fcc23e903289bf0abc26f442184d61974210450381a22f6a27cc46320810e7e0728d6a83b301cc0ec839f055a0abc27c8a71058601cc0d981d9073e0ab443d82db026229cc52f8a6b01a2035c86844f9847e24da1cfc87b0586380426f837b1baa042406b8d9a8713192c97241d9871201cc07681b3049e0c5c15b867d03b216cc27c83730c4a0e7c11f907689f30b0c0f544df81ae44321cfd1031baa15fc51241d9871201cc07681b3049e0afc15c82c303b20e7c3958a110c4a450c64e8dd50ba22f8c4ff848f09bd0e7e076858305b60dcc31294772205076603980ed0366093c161821d03521f64397872d20523dc43d290670f2a1fa41cf85830b524d0c0fd8f8b0b9a173c049815702b20584283832b27be076427c82db06e513e6312827b23424c7a1cfc0730366093c07687d920521fa4395863f0c4a46841cf887b1bce2dca26fcff519790e7e0d982c324b212447a58e5d102e05845ab438980e606cc12782b908fa44b415681d7138218fc312913707e621ec4da41d788fa093c0d490330be611f407694e90fb21f7439886870efe153c80a41b380e60ae40d981d7071208fc1cf847d0d7a246c660892e873f272c4a58591271228c21c4c0610712272c6058a30871311f4076838908fa2754312946f0fba21ec7eb909b13910e2660594e90fba51bc3128a3883af06cc03982b9058608741c4823f03d62b0c1b989cd129a03b431281a9055e164481f872f20523dd43f481d71aba01e423c847f28462aaa1c4c073057201842c18389139a4e24519438980c20b0c16d41b3862e0afc0d9806106ef19341c442db90f612441cf4073862e0afc15c82b7058601cc16d8a9b10ce2714432821d06ee171411f89450346164426f847909f22a8c31286870fc61f9c3ca86b510f62a5c8698a9889f325143e98a9d1456457c15890bc89bf0b6c54d85030d362f8c414887286ef2a6c4e2821d154216a426f8aa306ee13e4281c47d153113e67d18e8d0a0e143432f8a471dca1a8459284ea86ef18942c189c50b5219f410e84791f461a1c283850d0fca291c3d285b90ca645949ef8eff128a49140ff8a9506ee48f226fcaa1138a16a410e864d09be11e445286750cf2188c2af44df95362a6423e869b17c621cc83580d685b707ac16d80cf15450b6e55089c50b52125c4338865043a196416d8a9d1532121c26f847f152a420c7b9859b026213049a9886926ad137e31285a91f4e3854746869b0a3e147406f906f17c6024c6af42db8c4a160c28b93c91f4e17347d282e10f721d2426c813b05b62a621cfc13107090b6e23c847f152a28ac1589511128907ae24381e987ba124425e4073857e0adc03981e903d6033c43d82db12c62c4c57e8a4922762c2415885910c9618b41f9847d0c290b6e32682da871321ec16d41eb80e60c5c15f864d03d50b6e098916a83d70b4c8b583410f3d07a618b8073057e06ce32682dc80e70ae415b82c3036607a4523887b0d42194c2d9882501ae01ca0f4c1b3048a0ae416181e90f4e12440f541e9836608fc15f82b9056e0b0c43d81e910f613b47a581b3047e0ae415b82c305b605846f880d71cd636141bd861c85b7277c48e89db0b2227743a68fb90a0e3fcc4ec41eb81ae2eaa0f4c9e712ca2bfc0b085ad0346286c38390671f0e092c52541b385720adc161821d03663d2c52381e905b607aa1c2c48709750b6e3248e5d02c2279c4f286250a1a160c2d28fa70b9a11e43dc84bb0f2a2a9a0f5c21d03d621ec16d89e502c2)) (q (ReplayFast.packedGroup 6 0xebc1e683a9063a013401b8033006a013c02885bf092628e486f91231bc206cc15c80ad0ea20efc097886b0cee20aa3a8c037006600d44628871106219de0689366879b0c740268035009e014444c92310926239446590df249e21f21e5c039006e00d476a8efb08364f7218ec3a9056e0f2c33b83cd0cee0adc18e8aaf11e248c42df84930d46238c51c88c90c9a22dc6298906863b0adc18e8037229519de15b83cb063a2abc01b8905229620e218ec2b710fa2abc02780510b7e1a8c3268547155e220c18e8876879b48c42df849309221a8c51c882f105a20c4326882b18a620ea1e5c677130e1d421d4c49124610c762868eb8851b0a3475780391d5a0c74019803d014600d46d385c5079620cc755840b081e3ac41d4841b01ba0f321e5c0a307961d6c827810f264e377c07c8d0890670d841b18eb5020a342215dc833057622521d1c47f0745292624394cc8b63068c875457b836617a2146c28d007200cc2da8f2f20560d0c2bd81b3177e00cc01a8917118223a4312847f058646843ee8fd7073e11ca2bdc28d006600e42168bbf0a6215ec46088e9120232fc315851111ad15ee01980390b6a06cc815428d851a2efc01980390b6a40ac657857b237e18943f786b3149216c43df9195047e201a2d8c033007232bc8df87f10f2a121c2d84a498fde1acc3f887950c4a45047f28f9d11ba11e42d8c12515c915ee47388bf1fca3f1434b86371f9d0a365df80390b62013400c8033009e01442168f2f0a620d0c2bd82fd197e0a3452487ef0d66292c3df8fe514b7274c46f4a4b890e119463e8ebe94933f1434b864311910a3645b88a9116604bc32085ab1f8a18ac2c483f30fde4a14751943d1f6a09241469299237a221a2fcc5f907e61a5c7f28102947300e40199368944b0dcc4568fb911b9213e99c884e94370ab40ec4a11922623cc001842311320c0c47249eb917223947dc88ca9383223c4379335105d1d5e7878fad0eae1d9a4b1c039006a184c90f4929891a235a48ec039006e242c2dd9190913700e401a890b11ae0fe46df48919196143446848699f821252433c45713d50e861d091fc87670ad4161929d27aa44d41d948659ec21a3242ec649214505b617083b902d9216631c9263255d20a61fc8f8e904b276c4ee88179f7227623f0d061068a068c7c247d990b2291a3d5c2771cc11e9e223906108f61dec7eb902f0f0e50548ef478d8ed61f9a3bbc7e926711d761a581ad0eb91d8e04691268ebb3dcc5838ef48e9b0c5438447478c961d0623e91748e67122ca0e41ad811a122c0d642578b2e18cc326867d06960f5412b8ac68b730abc49741d994e616e454981d91382044c15c8a3914ce1c2e06890c083b307643858a4b03ae28e20ecc70b149606a42dc8a9314721c2c52580ed06e63df4396902f024a1d040ec45b98e16292c2dc830306e516e63858a4b0b72270451c86450e6645bc52d47338e16292c8ab949712821cac2d3800e8b731c2c525885d236216bc4a081250b72296c5f38a670e6312347fa45b9890a02340db84bf07c616e2385c7310e661c2c0928fe30e87041c06a8b388e631c2c539873115263f4c3f8902f092e1d0c3a08a388e871c2c3988a9310ba29cc7e98fe514b60e2c39585a7024a15b44a085910fe61e9407787330982403c1dc90e30b9e088c4e0474188861b7c8998a668e67121c3854731a9521c2e38589c10e6244a4549473186e61c2c4e08fe314e6039423e878d1fa51c2e53981ed06e61c2c54982b72062449451c8bf115151c2e2d786990fde1acc42e847d15f61e344e98a5b01ca2a142b692271bb11b6e4e98dd9150917067f1869a80fb19f415c807d036208bc44d85c103c51af63ee8fd71e62384a35dc0df01564672355ce051a92367a2d6c18503121732287c73320f50bae1fc82ea85d3456439542179b3204246ff420b88b604c20a7d5190d11031681a843c812b156494c407f8916082a031c63500420bcc92d40498c061dda01ecd47007a34dc02480f5012a350401a82c12245012601e8d370072354c01b8d3b006a349c00b804f255a339401180f3020234bc6af8063018a01246a8831b05aa0d9c17287410e8a1aac364812b00fe47ec69c4049806a349c01e8d3701e634bc67280951a8200e46a980371a764ab40a7840b1ab2037416280ad039a085a01ec50f1a7216b46728c47004635c4269804f002e05340e180351a4e036401c8d53006e34ec956803d1aa21384207840b1ac6357c6ac817d0836411a01ec0391aa6053c01192ad05aa0ba43a187450d721b2401e80491a5e0d9c330c0fb1abd143e28785ad806a349c07c85ac8a1f143c6a880371a7605dc01280351a4e036401c8d53255a311c207814f0816357c6ac841b093613da287c0371a7605dc01280351a4e036401c8d53255a0c6c2878ce5188e073c3f086b906ce413c6af92e101f634ba287c0f902320ed601a8d6a829f0c6c18f8d510816356204ac66104e2005c02792a91a72053404a81dd01fe0b4204acce5004600dc01a82dd1a7605ec01c8d531a4e0254204810101f635641da814f1a5d0256672850f006e00d416e8d2701b6025469b80f31a8e34bc06280d30db6413c63880ad0586353a04acd5f255234e46b8863519ca008c01a80150232311c08392dd1f8e03c42878037006a0b7469d817b0072) (q (ReplayFast.packedGroup 6 0x49401484cd003100a625d8033007a00e401a809f21f224a200cc00510c6125c0928019122e01a422187ff007200a401a804f008a43e4837827d05123a1a022c913000a125c0928019122e01a422187ff0052013c028889b09ee13b428680450a8e386a034c033007a00e401a831f0ed236b200cc005090e110c0018497024a218c3168033007a00e400a80350cb232fc46b888511d2031c87c801908fe038404f811f00d21ba4375904f20c64c9c22a88b5065e0234996406987e623047a4877b27c6247200cc24b10c500160028069155e090400183d510f6045c23c83b9009e014400c846b0a8a069c05088f126920f2a050c051155e013c2a281a708d600e401b80a111c6239c2238efa81430144557804f0a8a069c019803d007200dc01a82e3030a4f7422388bf014223fa0d3caaf006600f401c8037006a232446388c3025e4f74050c10f1e8900661ea803310f611e433e803d0772193431981a71b120e440c284430ce2141c2f0876f015a068400c88c5118e230c0978f051e8a1e247bd4019806600f405080390032014417e887b030a0cbc2e2831d08920ccc557837111f622cc83083450b1e14443c0877f0d8617d48148f0905750dc601c8033006a18ac4e98cbb231614443ee87e702fe3f5c35a8821213634842524333806600f4050804d006e00a401a804f00a21fec46f88a917d232ec3f3817f0d6a1294086936721250616026804f00a2061418e84a10f123ed4359833320c2296a199c9d311650c7646e88ad204a23b20c2c8c51186243409740698006090443d811700d21be4203844a80d3090408b803300060f542ca8aaf10f611e433e803d07720ea418e93530a0e02b40348b1f05c6068419988c5118604bc468890d0b1e3c145888625089a450422787cf0fca198c3ac90eb030a31845d243338c8e289419988e71152163c223808a866700cc01e803506e222fc22383331b610dc6019803d006e00d4830877d1fae1d643c384a509420464070844520122e941b88e6b039a3292034c003022e090401c803307aa165418e8aaf07524d4c056887b0b7e19f49ae84ff03c601a439488071026203c40487a7103513fe0019353002e013c082944b02990c761d483d510f60c721d4c64d217d0c7623c8aaf006600f41dc8039006e00d417193dd063a04bc068886a863b0c7446288c3021a3c147ea431d81a221bc7dc888285c7238c45b88c91f72241a120c2e3022f21ec08b88c5155e23c433e8003009e01442df88dd048241b45df88f30eba04c447685430a120f2a120c039006616fc4628aaf11e200dc00a8035018e090437c81310cce3bac47986a30722176c3e58b2301e1045e43d811707520c7455788c9009e01445df88c30a8e22441e6c47d1dd90c7608b831c8753045c1d4831d825e12042c7831c875318cc3268117155e19f40278051177e232c2df875d026242c208bc003022e00d46db80391da20ee420d84a10f121acc4e98fb5082e031c37c820b155e00cc01e804d006e013c02883a90666238c46f853104810cce25087891f6a0cca1d4c8e50667043c84d4117882e000c23e81170df2082c3df8bbf11c9045e23e8035066636c424d8447022e35d2199c47d0666106c557867d007200dc02780510b7e1efc4718bbf1df61d742a14333807200d4765849b088e43e408bc8e70c9a18cc95388e0818f00e401a9494800b23dc474847d018e335c00183b9022e0ccc46b8cbf07f2001448b83a90886258c4428863074251821d4c47d0072243446082fb25dd0cce00188e9018e045c47b847d00723b4401a8db719ae0ee420d8eeb121a23041cc875c822f23dc23e80391da200d46db83b91202274c3f386b5022e32fc88b88d6822f23dc0288917022e235c23594de822f013c02880050a9215142ea8116800b00e401b80050482242a063c863000601340288c830c5a031c47488f70666000c1dc848b1c7a230417085d31f990cce31680c711ee141c2988917091623047e687e30f2a4e1444242e38c32000a063c8f711d211f400183b9007200dc019804f120216244e987e50f4a031c4608bbf122653b4485891d0b764aec27f40c791ee23a423e890113a61f747eb87e30f2a1f943ac84c30ffe00cc01e83b9007200dc01a804f00a20d141b48ba520c20b8c04e88d7197e3f0448b890b0a8a18ec285866327ba031c72f832781b6182218ec033007a000c1dc8037006a396c6db8eb510e61f2c08682c301ea461c056815f1a310a3617d90dd1bb1000e1468003063a04940268039006e00cc01a804f24621234524872b13d600f4735833323c620e412381f301590c76146831d1422000e18e8033006a0c9c00183a901f635aa1d4c31d064e04040014327863a013401c8037006600d40278051024a3f1c96e8e6b1ad60c9c24688e921be235c15a883f110a54740b08fdd123a23047dc8916864f00cc01a81251ad64b7400a8327056a03c2193c28d006a00cc092834f009a00e4027832723c63f742448247098202b416892090b924992193c035006604947e3848d006e39ac2d3803d064e07cc416882b17ce20ba193c033006a049496e858329ea1fcc3d2834f006e39ac24b8039015a2fd415f850702fa0cac1d4836d0ff621bc0b5916d064d0ea6019803d014600dc01480350ff221ac98f916d02d50c7614680390066) (ReplayFast.packedGroup 6 0x1d642c2836f0b9e01e410e91928b6f0674619420da51e0cfc9db40b7816e08322b6cebb0872410a2afc2b1143d151e1dc91fe8a6718a431c92348a6334046fc80a719e9142e232864f1e220c4c8d944ff85e6008227cc47d0c4a3c8a266c4c30b1253aa001c00309f101fe001807e80c7000c03144bf800615b225dc003097d12d600190368963000c2f1423b800608ea253c0030c2d1186001877883cb000c0f2445d8006179a21cc00323a9109e001921687f7000c23043ef8006356a1f3c0030a650f2e001905e876f000ca1a43b5800646b20aac00302a906de00181b68753000c9dd437d80064dea1bcc00320150dc600189608247000c091433380064872197c00319f10b3e00182ce824f000c093431d800623e2189c0030d050c060018e5085fb000ca6942e380064c4a15dc00324550106001804084fb000c3e9424180061d5210dc00307cd06ee00187da834f000c9b7415d80064a42085c00308b9040e00191c681e3000c86540c7800641a2050c00321c101a600190cc80b3000c3cf4051800642d2027c003216501360019040808b000c807403d80063eca01bc00307f500860018020806b000c02c403380063cf200ccdb1002f35d424f8dae802b125c84d8473068a040a002c5870abd000e00a8003002e04940198035056a01141a64003800a006400b800307720f4c01e804d009e169c2c1836d203620ac3da80370b9d013e026803d002e000c1e983dd0032001441c88b908fe38fa026c0e5002e049413e403d807a160c00183b9000a169c00c86431f321fcc3d285cf006e20ba00ac017024a0054019803501e235aa01ec01700060f74472403981b203846d84037806600f400c8017000600e401b803526ce07cc72e8e4f095a106c72a40198032005c002800307ba0f4c09788cb06da230a022c003006e00cc15a81bb0732086a00bc017000a01a41818044802f0014034828b008a005c00180c707720134019804f00a2238c7e287ef0fea1acc35a884f11ca2efc01e88a90f7e2fa425288df021616dc4e0406980d20284002804510de4a1c3168840814300644364069803200143488495008a00cc01a864500d2230c44691e908fa2bec30d80e509163792034c0050c8a00643488495008a005c00180c7077200cc01a80d11a4a01a44718f3923d211f435a8f7a80d300640028691092a00d40688da5006e360c0b08069111e0ad44174069800a3f143f78fb50fe240bc01a80190d22125401c80d11b560c0401b8d8302c205746d280331a4a0114001804d009e01448999061088611246308ce900d20ad486f888708fa0dfc6f24069803200143488495008a000c415847d06fe0282022c017018e00640028691006e00d446288f110e20114449849501a2360c6d28161056a20c2022c8710032231400288dd07e6005c06388f1098a190c1278fc50fe21fbc3e18fb51e3a18ac7a4915b11da22b40d6881280531604a764017800a006400b88d10c721894462869100060ee4461847d2232445425280e5023212541204017800a00a41b988dd15c61efc4298005002e2efc479938b00d223b2014c045000a190c00c802911ce4a0c08bc62d03b1011622380050c86000c1dc804509423c543c3404588fa111c002801900061be4026804f00a21efc5df88e5199e3e0c8ec83990eba237a00cc01910ce011400281170a8221c208bc04511ba00e401a80190872110c0028015002e1fc47f28795115a32fc1fc848b0dbe0c4c31c86251d2e1ab49a44045807200d400c84390886001400183b9009a00dc0198051008a0fbc1a58fc1076e168c08b8641030a0aeca6784a6822f001434880030772268c471847d1ad1011601c8035003210e42218003077200dc7e08bbf0f7e1284779800500060ee47e288e3121a22da00cc037000a1a4408b812510d2006408c800307722efc3df8045094a1e1c77b8836808b2374456928b11e1006608b8125000a01140d382bb29ea1fbc00c889303ea214a00cc033022e04940028691009e0144001804d07de011486f8035034e0aec01b8fc1197e151c7b98d7122460b0c08c83b9002e0af407f91570e02006440742bb91e611f447241a7822e0494019804f00a2000c02683ef21be00d417140458576045c019803522460b0402281a685c7122c3e540459fc6045c001805107320134092839107de1ac401b8fc102320ee465f804522f6216a15dc0f3022f09f400a80f10cfe00cc01a811725ba0a742068426822f0aec001804d07320e4408b827d002a03c4358867f007200d40278ca312c6438c12382cd053e15f41bc837d1f750aee00183d5022f123413e80e5000a000c01b801527de045c7e0839101e21efc43f8cbf0576239c7f58906857718e4312875684fb00cc1da4241806600d44a741a7806600f401a8dcf021e364a0c2cf2b0d25031e2dd80c6822f16d49f740c7807200dc8c840a1807200d46d98ecd08363b8a034c1ad1bb1011600b8583008a006447888711062156c1b9401988fa0062022c8e310de20bc2ad88e6803312943c486b328de304431286da800b001400c8125002a00cc01a849128160adc078894e8053239c1f988d0803300640028003006600d401e8029008a12b46d8810d1c21011600c8029006600d47e34029800a000c25884b51dcd0066002800307ba00142438443006a)))) (q (q (ReplayFast.packedGroup 6 0x2fac59e461b8c9a124c3d645e388ca414a209d3e12236104c05d82fc8b733234202c4050366362225dc60b1ac90a6e1aa829a893718d43664455857e215a0dbc08d036d0eae1d5845485f318d417c42d580ae0b5212ec62904b9123e3138880803f007c2f1414580a60512165c5b3251d0b2616482050595104e11f8412836f122c0db4455816a25ea228c03d15c10b7616e8d40880b091412184050853119c01a4405848a101415d8678880b090c12282050852186c202443b81de0082202c24500660afc202820508ce055406b80fb092a0862214c24507b600ca202c24520d600cc29d8bb6873b0e7415882ad12890b164a682b114650b0e51882b11295081620282c3040a03cc7834205880a0b0c8928007040a0b1497e8429125e03fc9d944299d0a096c716440581aa001c09280bd058a0b0c07f810101e610141178d091d0a3ad46ef805f1952070c8918eb7013222841cd801b03be3abc7638e2d06ca2b3c7264405a0ee3ad41e7c47d149d0e762dc8a2a85f30be41f3944c840b035407980bd058a0b0c5dd9123040a4bb48f9433593860ac4496431b9af2073c67542e59d0a3ac432f8eb885ab18d417c931b23cd05d6325904c826b02340f08d0f28320cdc02c40cd811a12ea05bc48f0ccd02ce1ce80b681530d046f6404b9aee38c420d8e2e800f001c21d804b1d3e03546cd810f05ca3a9a025c007009602cc6a3849b1baa03540878d9a809704d424d8dd50772012c003810101fe102c6838e9b070e3afc02f80a906464c64097904f000e03fc683802301aa366c01680cd0d723a640ba82c3058200d40568341195904d600381011d420ca406a8d9b01ba126c6ea83b9005a3a9492b81351a0e008c1b280a9262a1b24367906320b21d840ba83cf006a114422a841b0a3e3a7419a8ea88097001c0798ea701aa366c6ea804b1d3a043c351404b81aa0b5417f8ca30096001c0808fba85ab012c74d800708123a9475384291d3a03cc07f8dd51a0e017c1b3831b05aa4bfa025c40b1d4e04d468384171d4203546cd8405093637540878d4700963a6224dc0f3000d10160038405087703cc6ea4405800e03546cd810f1a8e0404353404b800e101401180d51b360374016845105860b043ba839b17f21a0c025440586521aa209ac0ff000f1b0c00380d51b36380407d86b0800f341c75280071d42041c700849b014a008c75380d51b360364016910d1d320e6c1bd8e9f015a0d9419486bb1d021b4c74d8405026a3aa40c38819087504d670080a5004603546cd80d9005a32841d091fd053a04d432c8e4702f2412a369c0a5261d001e7528ea71c020354003849d1d3e0e6c88640079a0e102c74d8ea7020e008c06a8d9b1c020364016910d1d320e6c1bd8e9f015a0c8c00386bb030e3a0437a8ea88d87380406a8d9b01f21ac60848dd48d530e6c74f46a78736495a351c3a71a8d1a0e74081810d0638a216ac6c90e8a0b52341ce8102f6062472394bf1d510c6e054809d1d3e0b961cd8d4685ab0b5418d82e4871b166c31a82fb24fa3dcc1a5848b071a400405d833f006919de82787a28ccf19547ed406580ca1b4a332c0d501fe2f02116c22d0e1e1c42303c7e50fe6181c7cc464799d633940868cf68c37121c028448997c2266210dc489056a04941668233046a086c0284619891a49ba23dca7f077e2972002c5bb0009113639d85d687cb088c68842a5837e03bc15242eb81aa0baa14dc47b002901a614d80688783111c8a0848107c9045e7a3844d16160f047a4877f0fce045c8d0444d889a3ee41e0444d878218f43128b9b1606111c24091410fc61f9c3ca86b50cca128c138811905720b2a1e0c6190782044c57f43c18c4a0ae408986a915ee18dc24091410fc61f743f387951fae1ad41e0848106aa186c00a8af48783222c44481ed09461294227844d077e0f048168afd046e02b230dc0e501ae3cfa30cd04915ea11fc24382b91d69112e316862503b10f96a1087e682b7277422589db02b60f944ef84470c7a13e441285070c323dcc4f0461988fa1e34a6345ed88fa17b2039c4910d4e01cc84f460988c600d226ac08900690f964ee844b13b6056c1d88816800704941f285970b66416c00185e8896f124c414444b896e277c22589e50b06056c31283f913ba11f434387e50fc61f7481187951dee4abc4f4849309aa3e3ca0d44d58caa124c7c784d4896f056c304844b13ca27741b689d9210612dc4f0444b8896277c246844b13be185e0928ff48897112c304c87b13d1112e0ad86250c72277494183f10c12278422587f11fca1e54a6589d88c1326c40ad89dd082e531c3f187dd0f2a3bdc7e289e30a0e4e144e2444ba86e3d72167c4871e65056e4f3844b02b627a423289c5057a0b3c4f29381076227647f289dc859f049c16795048897279c0ad89e913be112c4f294f50fde1acc4d88c1108fa2772225c9e713be16d40ad89e9138a15043f786b304ae2784a6389dc84af112c17c804d2621056e43d860913b219342df86a304ae279409889dd019e277c4ed916b01ae11f430b87dd1fae426c072848b0582056a30bc0cf13be27742df867d298e1d744f0460984ae27944ee80cf13be276c2c2847b20c21dfc3f389b10c5a1a1a12bc9db04ae27644ee827d204a27822f3c3f31d45178e2dd94088bab2a040ec45d38f4a) (ReplayFast.packedGroup 6 0x49042a546c38f2a1c549c293bf04b90d7e232835f10ea0aea35dc2b103b11ac61588006812b092c314863f01a20fcc5ed87191f6a02543e046a9890a4542353cf3523051a3604681070d1708140db46098c6a008401b82f3082a49f4304455180b24f4a23ac0c726bd0a5e345868d0be617d42a88475052d13f629f865309f91a8e28b838e8d27045c0ad46839fae0fcca8785590f1d199e12783f328c6543c1f993da8c3b16a4a7c400b801647d22f0c3731f323e543228ac88453029c0e682288a2b2664217c373129a004c4af421b9c4638cc32f8e3880072b1410d8adb0006187210dc42f153a086c56b851506062b32217c21b15ae178456d8515085e2b32001c0030cce10bc56d46678006086c56b817515b2199c165850709f22b12333c5e1153a11a430ac2af000d178610d8ad70b664dd42348007056228d2001cacd04362b5c28a8adb000605d456c40038c4a086c56b851515b6000c55685111589000e10d800315ad086e10d8adb114a086c56d85e105720adc4e786151539189e2cf87928c2b160c9c48a348bc31784566821b15b617148188ad50c2a2b6429f850d1dd2111c30ec87b1571185610d914515b5178610d8adb0ac3049416d454388be0e1228ac51520ba2b6228acac50716189455685111fca2ae47e28f5315a9086e562836d155a28d410d8469097e1b8c54e421b8b4e003c54e8583085e2b341589397266e273c10d8ad8885f2b142178a9d08fa14545568b111fca1a4c2d789cf146a3d448c24515869611f42178a9d0a2a467c4e788271fc62f5403045158fde1acc51a84bf09733c94234442f86062b121f6cfbb02a90ece1ee849487430aec2f54027876621440128027020a03e400383a11d864cec48182b111d6489c40882f3010600821d9c023004e34342078d190743214400389030562204446c84bf08fe22aa1c7d23b0a290d7e0938678864b187497b42158ac208520ddc0ff00a505466d98e5704ce3a2a029c32508120c941af83ed0cfe0e841c7842f020e0354200863308b6119c029834d053a188433582d080a744d49ea926d03c219fc0dd90db288a0a7402994c1240250ac0a8438f836a078493685e1064a3da4a2593d5076604841c743b385920c941af83a1024206d4a25920325c612ec1d982a687430c94232835e864b06d493681e1074232d42a181b524da07841d08cb5054e0c941af83ed01aa12e44d0850487430b441af81b5099603cc153432586be0e8433c81e124da06d419285e1996a150e1608f12864b0d7c1d0867906be0fb40da944b24da150c06a8385064a05522a1c1b524da078465a80fb054d0e8693681e1032e0cfc0da944b0a860fb4901867f23ee0e84091935487430e142f083a105a11786201882902a9141607d815486bf06d41af86130a0a0a9a29eca75159609dc5cf435f836a512c93681e127aa3da427e853f06be3bba282d4ab01e60b421afc1b528964f5493681e106be3da427e435f836a512c936842d07da06d4a2581e124da480ca558f6905a20b2407982b5244e107c0a88057020204945d093550a0a0d7c590450580c245ec8b1922c87db4f5415b83ec885b175454443ed8a0a43c21f5c87306f63ad2121c04d0682090c1808245122210b20ddd1250c2a2fbc9694127824e06eca8240bd824e02f42328479098206ee1f683eb006502f683c853d037602f483c853b0c4e292205ed0790bc2292405e82ba8c4f048c29e938c8c37380c6eb8d9c8c1f4d7c08345ff99c6339c0868cf28bc7142468845b98c7a111c3b542a1834a0abc0768f4105420a5c3bf85f50fce35722a9cf410fba3f5c15044f5849e19144cb44df87e6454a20ec64d1ced104e19b8048879718e42d38fc91f310e8e156800680e316d40384393a78a291a1c4c41d10b905d60ba831d02ea362416086fe852b12047864175880a0b441c4890902ea16e413e8271050e0a541c981bb07460f2c51e892712b22bac574847d1c3d0f2e23f8413204e0f2c3ee85ff1fae39d2209c27d148a186c316908b15f10f2e23f827d197218ac8458e3b0c3628fa1d1cae7102a2c145208b0312ba120470f439384e224247a3817502b616e420285eb0a0e149c52383a30726205438e8a988747249c38e8a9487270e2420285eb0cde4324484817504fa186ca828af71b46422a1c4c9091e8e05d40ad85b9080a0e8c1688271052a293c1ce83930bd6141c2938a4720261c743ce85ff179e249a0bac40505a20e240ba8909080a0b4414a8a4f01da17ac33782bb0796541483b43cb9dae1e0c07e94d901850e8e20282d1052a242423c83930bd619bc2608ed720ed0e4e20282d107130a1c1e542958b6610142094175852a05d423c85b912123d1c30d85e30056205484a872d20ce0e24097848116c50e261c484811586285c89f8beb17510e265548a170c4e44fa14ac17508f216e413e847d08fe186c2f1812f1706137c55541758b723d1c0ba80ed07123d0414a912f138d05d60ba85b904fa3d1c1c9861b156a2d944fc824f0c5651ea1c4c58f068a0e8a0bac3890bea3d1c13e85b902ea422c93043898b7219343d6827d1e8e10142bb8b7707260e24503862b0c1e154c49181a10b322c7a1c4cb77035242542a9872d0c561ebc562417582ea271c5ef8aa882eb05d44f889ed0c560e220bac0d10352285c27a81750c4f)) (q (ReplayFast.packedGroup 6 0x584726912b28ce05c49fc82e485f318b43158a44846f1a24853862d148907f609082f907ce052c01a40b7952a01cc5798645016e2bac31581fd086e01cc57981fd016e2bac2c4862b0c8a12445238509046e135c3cf8790846f01cc57980b715d607f42488a470a1208dc20b92f123b512467a98237825e2b9c0398af303fa02dc575864507e6517c3f88bd3147907f60398af3017a2bc457785b5016e2bac0fe823709222ba41ee93b70bd602b44ac8507092716244028541039215d2248c07315e602dc57585890c56191424841fd80e62bcc05e8af1016e2bac315864502b60af47e587f30fe2408c3ca939f03fa291a248c3f715cd07f616482710cc6141c8d4870b025d02f6577807315e6150405b8aeb0fde1acc4e980bd15d2531c57340b783fa2bc405b8aef0b6a095a05bca3d0c5a07f4578807315e6191405b843795d22b9c12ec47d29c102de2738437016d07f60398af30c4a191451e827703fa2bbc2d3869523c21fc45e690670417140c09741fd841625640fe949115d1082e51e8f2505621f8c38a879504ba4e1409d850704164cbc577420b80e62bcc312937c83fb28f40fe89591e4a0ac43f187150f2a09749c2914f0276141c223932f025e2f3457741fd947a09dc31a859d124e18940fe87f10e2a1e54a3c41fd80e6150457940918c661194092867124d65412039c4e3152a124c574820b15e201cc248925917360f742ca8599200a291c0ad8aeb12b202440d181fc89c72bbc249856115d1124e1058af110f604bc57384930ea22bba249c20b15e221ec0978ae709f2141c23e862505962a544ac8dc321ee4652105c20b02ea2bba105c20b15d22b9c23e8a3d0c5a304443d812f152a249c3a3420b816e082c32683f1086e124c2714437825e0fcc57340b7952a10dc5798f4722f223bc0ad8507147a249c138871d01aa291c05b8525025e2bac325856f81a218bc9e6443788ca18cc2e2856f025e0fe4835865109ce341421b456f8c86517c3f88a9508ca121c0928a3d09820e143168bd323860e545758709148d14e62d3933687c7023406683e30add12ee283911c886b2ca459385711549109e08d91ba881b29d415682b1161a12fc4c740a98242049405443a99bd636ec0878d6081530ea405482c908ce00ca200d3a116910ea60548151a6c60b22054c40b040a0b0406b80ff020203cc21a8fe32382489c24a86a300a61b5c2338035081a100425d85070152065c213853917a202140a883a90afe16841c383b90f061e3491989988f1b11f45fb898e8f07262c23e8994875303a41d48d0b2a7912ee913867f0976480415381730ad2067c93e81528daf081418e84bb178d10d610286d7057210d40ba93ea886b04c433e80f3020203fc06b8205081601843c1868d212e0e1c645864d20fa1034200839b0eaa10d2150c47d05411e0e09892e31d7e2cfc5a489f303ae2bba36bc2bd03da03cc07f82c1040a125405680071d1e37ac68d81cd00be1b5a351c495020203fc205846b260e441c84b83ff1a163a2452c917b1d1d060e0c18e3680ab015c02a8051067e40322b8ca4d0c5a1a8c23c946f0ae21f8a351c62d0d462bcc2b887e30f0515c613b824b0ae218b438a879504c24e149ca813b0a0e488c58e46a384ee092c2b885830c7e18b40469127035a0b843514783a3422c32351c6a3163915ee2d9857a8ef30d0401a4117822e2bba10bc2171ba51dd667a8ce9021233ba3b5c0a720e51da64ce8af68ae3259c2b88a4c8d8f035410c409d80ba0274363807a88c339fc7cc41eb856e52620b4d0f308c102164a5816912a6021413e894d08fe0e2c4a34169810a09f44a68169129611fc4a3812507a629220b4c1690ed6255a0b4c1691292255431e86250b06021423c827d129a169ca2f81eb08d204944a5854f08fe141c7b9894683d71da44aa4169810a09f44a6894b08fe251c22b84792355021613e894d010a0f4c4a3877912a607ac4ab836d129502163bc89530f1e07ac4ab80850f062522042c0850fde1acc3ba408583d6255c0b4827d129a3d4c4a88641010905a60f589570ef2254c13e894d0f1a25240b489510c821dd43ee879f9dee3e623bac7790eea254a3c6c77912a61e343c7c7ef0d661dd23c6c1eb12ae1e0e3bc945f12a505a67e08315091a05a23bcc94b0ef209f4092894c8ef309f44a683dd03d6255c24384bd091a25245718a4912a907ae13e894d024a1dac0f589528ed709f42b0894c84fb1dac43d827c8ed7252c23e89570ef21f744e984690ed625241c6894706da3f944a98fc5286e25423bcc303128a11f47eb8ef71f5a467c0728fe312351dae4ab894b08fa4dcc316892e84fb252413e895312961d444aa847d0b7e1dac3bacc11125d1dae23e87dd1fae426c0768e2712891d4623e86250c7a111c3c6946e84fb252c4a4827d0ea2251a13ecfb90a222554315827d08d11d464a4875109f2141c7f94769a71624ba042d433123501de04280768ec303bc86a40db805a036c93f475da0c21df42d8c593148e16c4349475ba34e000a3abc031005a10923aad3030c411d460ba89548e8b11f407694e90fba51bc2f985f5233211c2387c1250709178e32085e286b3068c7ba83591d651bfe22d82ea8db74e0c78f85408da713142d594ac890745ac33c848300911b3e2d38baf0b951b3617083b91cd2) (q (ReplayFast.packedGroup 6 0xe746498eb91a3a0ba4216428987f60a220f3c19d02421de20d8c22f03621674a5181e70292139e243808701061822093c465024d0e0631984150c4204141c0813689ab19e4168852f0a5a048401a441d8a4a1072242c4850a15010626a804085ab0fcc1a286c0835f080c7b392270579052e0d7953c8247429c23440978b3a121c04b814b05aa0bcc091802101de4f620d7c1af08fe261224fd2fb08fe120453542ed8a6e0bb479344999ab2127c6ab442798fe4d021acc5a906b10fd6649801307390a6e283825884ff16ec547427588f2055202ac46523660154189425997b23f320bcc5830c7614342d28629255e2d2c3928d110d9e478442c87f102f21264057827f04b242ac8d241eb83ea1fbc156901d20323c8200fc50f1e11005624881d9043a321400a8479003e27d45588b41117a0894113824b0b0618b49a38373295204945b093810fe61fc43f787970e2a3ed40f581e124da041c09d8b5301ca098426c84db07ea09d428c923e83d7124410e8c85002a4d1c1b981251785007e00a8491043a32149a38491043a07641b994a9003e2b245cf93810fe21c540f580f91592092c3168373024a078409d948f04c107ae00a847906e604943a1401f88fe0056248821d190a07643168c110fba3f5c00f8ab1168228dc5b094a9056e0dcc78380e50d4a005200fc49103b230443ee8fd70fc6419c21380f7056e07ac783912504920394077802105361814352801f01ba2e5c7c38ac8884f0764316842713aa28dc5144427892208740ec8c110fca1f7477b87e70d6a3f5c3d287590b520894113842709ae0394273848d01f2014a273c0dd08c2426c5cf44d7824a121c34d44278b060dcc2f0836b077e2e7c48a85cb094a12847a4832d084d12ce0688c012021124621b892b0b5212cc248896509ae26b434c836d0fe21fbc4b989410d66304423e8373024a122c37e8fdf01ba11a41f990550109135ea5482b7010a0dcc23e89410896092c60886a50e8e0372248cc0b1281123e15f80ac887f4b9c30740db82f6036a21bc6bb000d07e60d185a90446161c792862d27221f9494281d31eea3dc43d285f70c8204f475981f91a2a173c1ac93270cee14821abd38903b10a6e4ea940b06e61a9450580dd08fa192c225946f0e82092c0ec42938896284a0bbc1a50b2252b423f872f0fca42542fa8d5c81bb037457f83a303b1037614990e506ae2e0415b80dd130212fc783812f01ca2dac7e68f77053503761498357170203dca7d81d91e4a1f747eb8abf0e5604c415b9125119e233406b80dd14023f8c87180e501de2dac305847d00fe005206ecf250fca1e947b88f750562160c0d185a904461ecc9c88a7d1a2a53c49fd8e931b2a173c0bb809301ba1e121abc29321ca2afc73f8437130212fc1ab812e886f07649cc8f24852710dc1b994a9170225a40ec90e516d639fc21f82930e5510fea16836d056253da21bca0103b20dcca548b810b5e2dac21b8981097e04bc2c7847f06da1cac35b81e4886f0dcca54939717010de605681b328150b967da86b30bd909f6245868c837f3d245b7851081ef0adc07b415197122d6207bd40b01ed03f606b912281ef193407b83730c4a054422180fd0ca619543098603056e438c789912501ae06fca08807f02e22b0c2888aaa82e305c42888b85087e28120b8c9ef087e2d1a0a8c2b70c9a03dc1b980fd0ca6195430986030c4a05445618f13224a14440df8aab06f2122c03f8e6f0df24d2a0a8c0f70c2607ac0a881710f9e1acc4c28f2514d505c60a8864d01ee0dcc8a78a6a82a3193407b83730c4a03f432986370a2244cc3af87cd229e3a5c53c85070c9a03dc1b9848f02a23dcc529415194ee03de07b843704fa054407e86530c9a195430986030922111c56f82b721c63c4c8928ac9255606fc0b882e489230adc75844378c2607aa0a8c6550c9a0adc0a840f781fa194c32686550c260adc0f590e31e26449415180d702e606fc5dd936301ee0084301807f206a526c9b08c6d011e52540d3947e81ef03dc166935f08a90b9603f8ab082e3164c3f040fd8caa184c0b880fd295225e40f5c2b721e103f63099417056e05c4329864d0caa19f407e812f03d62adc1b98b7113f605843818b730b66165c1a58a610afa0ac417241eb856e19340f581a1a23e0b2207ec613056e0a8c3298f13282215a40d0859302e2193432a867d28162adc1b98b7113f62d8c0b0834508fe26a47248e450e0a2dcc07e81cd19fa002494b41718ca6193432a86370c260adc8788171086e02144c0897d12fe1244a0b8920892314342c194650ab6058481189a90faa126474b44378c9a0adc32986550c2610dc55f8b7b21c63c4c5009411229510de0b882b70ca6195430986030c4a10dc5bc813121c63c4c89282a313fa06840df80e50b5212445b344378c4a05c432a843709ae272455e85a9044614347d3847d1569135e0b88437056e194c32a86131e26449415181a1037e504407284d713fe2da40b0847d09c7108c72444d78c4a195430181310b4a1c0c4fc849188fa158c03f812e886f184ca0b41718c26505c30982b721e2194c32a8171010a25f449081610f7a504472641718c9a0adc329865502e2076455f8b7b14020ac40b087bd05cb50447224171892e0b9421b81710d6228ba21bc6b114c50b9635889b482e3) (ReplayFast.packedGroup 6 0xd540518d75069e0064828849d1b52101c6db40a3a076177c2ec839100ea1b6414f81c0808f010c0d982bd040a016c6ba803f19d6029428793010002064c0a0904f0dd2047c051834f008e12741e282450171028e06080a28283016c693803f19d6000499380a3040a349c0608245069e4ca41de80b9884636da051c193008d026e00080432489016e0218001248a143c02d817b040a39ac287805b02f6010c0c48e5f0002064c10280b5048e0b9c05c405b800221e402d802d008600fc102850f260200040c980a3183e091c770809b018204343238d6b069e008c0a0811f093a19820a0d3010dd61bb4902932324ca13846a840a3808608142878001048a16540518267248a02e663780711cd5028e02d802d008600fc102850f2602028c37b80b91ff60434323802304861c9c6ac8499065a4d5c93240b9800e0ac404240a3848a0dec0848c2500e1016e021803f040a143c980800103260afc621803b00b6019605a824710f21654038405b840a0004287805b02f649146f8405b840a33dc01186f700b6383c69b805d005a00040328e1b01460ca41918e110816382a051c0230d72413c98c90b71c1501961028e0f19ee34dc37b80230a1e0afc283832b240a3dac36490a5264e1024764405b805a00040c9850f057e08140609357048e386c0c482431c2242941968f6a8087081401f8209040608d40f6850f260200040c980431a4e33ac6c2817b18c2011e18c8034808708141048203056a000400382bf008600ec1ce4043821a0b741ce403f840a019201dd21302d5000601d820500b60afc0d9850f007e028c0218047000233dc032c0f900ca35aa01dc20500b60afc0d9850f007e028c0218047000233dc05c803b0632001c6f7825b004a035c01a819b1c360ba419084311c1900066f78181000e096c0e780010e420a14140811185160fd2051c50f000e081402d8def04b600fc0d982bf043a028c4a1892f0502191414583f5013e101449f85831a22141c33c81b3057e081415e82350466080c1fd80d702d5028e0888007055e081402d8def039e33dc0e8850f04b6310c01f81b3057e019469b80a31c1e050415a80d5031a05ac04989ae82830874649839d291649542d3906527010446003820500b600fc0d982bf02220e7415e820301aa05aa088c20500b637bc00381cf19ee02e40e3850f04b600fc0d982bf043a0ad403292ad020a38540a08111147629d453f847f14ba0e2c3548c1f01ae1bec0b54111800e37bc12d81c70302073c67b81051c2a05040e88025028e11fc088872701aa4c02088ce151bde009461f811113720ec44d941118a821fd437286451ede3c0c06d846d0221051e51889b70b5e3f2c3f98f7103ee055c267816b1f82035a0a0c49708fa29d451889b70c8a38647b7815710d2133a094c943125e0acc49b86450e6a47a4986405b8a1e001c0a3825b03fe037c01f82bf040a0354094805b06f603e407d8e6b0c8e0fac0e79101125e14b437882dd023e1b24240932682530354287800704b606cc10282031d8e06bc15e812906f603e41458647039e0acc379814080b7081402d82091659016e1028b2d03660af414581ff0a1e001c0a380b500ca026402d852f039e33c408480d5063507fe052823900ca31741cd8d1a831b0dd40c681ff0db220d211cc20516621bda000c6ef209e096c0e7800100f5051e28d8d3906f614da04fd39303b100fe28782bf040a070c11c823f0a420a2c01f92ad0502146406f809f028e146e06a810d1af1051e003802504b6060415987370e461bc482c82850282051c8eb83190cb2146c09484d30a92524c72f4519800e34e412d82b30e6e1bc40a091d70252524c69d4281800e37bc12d82b30e6e1bc428c8140807f148415f828b047a08bc0e1850f000e06cc102837b013201940d7805b0fa2156c01f856904b60acc39b80d50e461bc414091d702d6029467f45699bde029467d455b8a5e37bc29bcdc7021203546bc452f84b60acc39b87390de21b2c8eb807b19fd14b6003825b0dd2413c37781410002475c094807b292633fa0a0c25b03020502290c22f03660af228cd1d70252524c6f8450f857e081406a8d931bfa5454084837b1b9d142e53082b112f10b4ea33912b05a5126624c8d36896b12d4901406f80de0262018c02f0062291c7d7889e89df035469844e599721a1a22ec63d0c962ac221cc457230110b66098a14867b1b6c4ce893e85d337f470892111c35063e53f8a6b06da294a0c2c47d161905969a38372828b029c93840f592b60ab449a40bf824a063c05f833d006611ac43d818f08ba02fc19e8f5b058210e401a8145088600cc235800702ca0e5c84883b9235210b40c2818f08ba02fc19e8f5b058200d40a284430066001c0b283972122491c0ca80f5268a1c0419a891922b224aa0a2c2e9028905960b280ac830b275c4e689cb1a5a16ac23e8184885b27444de8a2122b2288a0b2c19508723ae47568f4f1c5a13bc0e4812b02ca353c174c39b1d6d079e24a8e88831f063c05440f581ea4b9c891418f85d2079c10282c1088604841448287000e063c43d85eb1a3a1cac0308a2722b226fa0c7c18f032a17ac08c909125ce45a435293450e0241dc5278c931a3a1e0c93b42e98242044c0f382050bd60b042218289032a063c1438fc10426170c00384e52946))))) (q (q (q (ReplayFast.packedGroup 6 0x33c01780d300fe2a4415889ab036a12fc0308b5f049646847828b110fba1c643ce8fd70c0a03947f182a7244e289ca2089a302c2404c134850704e245ec22d9404819f00bc069807f16fe14445af848b019d039e54882b11355034e017862d1521033e24a802f16fe035c94a8060818b00bc0928487164e01fc548862d056226ac25f8b5f068a46843ee8fd708e603942e040c190f62bf204dc1251336444c02e402f813600bc09287308137018403f85410fde3f94359809b16920e345d190a701462c4c0f58a7a814729ec25f80c0813701fc03085411fca0c0c3f786b3298e0284211806100fe15047f287ef0d66531c32291e901ca0c0c050809b071a3f8c172847d0d36296410282b112e203fc936409b96a2122c34680a308d100be030802f0136122c03f8691092a4a4c03f80610a821fc4017809b071a2dcc5d183f320aa29ea060c2b11329026e322807f0a8217e43f78fe50d662d24a6392830c5a027a017c02f00c2191403f85410fe23f94833902f025e0fcc04d8a590a064624395918f16ad026e03f80610a821fc40178fe5025e0fcc5a8905514b100be2438061071a00bc1f1809b0a821fbc359805b067a08da02ac465090e049402a831305ea0122017c4bf01360e341aa849700c2191403f85410fe61fc43f787970d6603141f980c7013e00bc7c880c0818f1acc31784b8818b2994792897e818318ac261902f0c8a01fc1f980d1226641543e18425127e0924132831f21c61dcc4df865f0346124ca00402f80fe15043f987970ffa18ac26187f1205e419c38a8645018200bc06283f301a244cc82a87c3084a24fc124825104a60c7c87189bf1e0605841a3834925720c1a062ca6512fe092c3cc40c18c8a25bc136824b01a2299205cc465014b04944cd83df07b200cc02e40a39e4a027a050cb19071a02da04dc09b197101fe0518b8700fe2da4050872b00c2189405c80a50fc61e5480b8a70817302840518b8700fe2da4395862500c2451c5848a710562405c4c587cf097e1acc8a08b3e814702e4584914700c2028405c84d10e562c24a0582b9141206a43128f8120521fa405140b9a9522e74030807f16d2028439585410fe2419c2818a70814329c403080a1161203044ce8b9c814301840608b9d00fe2da4068864b017229c4125826b20ce02843f88fc5172902e68a4827100c203045ce807f01722e1c2328b6901a2192c8d990790c9e141c5ca84c51f8a1fcc3f7902320261f1c3e48a0904ca0ad43e0841901ae3682050c0b9170e11943278f1123660284a828287065d030605c80cf170d02e606080a5018a2e7405c8b0914e218b41588fcd131612fc59f40c5914e451c58440c180fe2da403087e30fba419c77b8f310dc215045ce864d01ae229c8a28f47161200045048fe9049e44fc7bf80ad1f0e1a7c25981571ace472c5ca407f94e218b40608061018e282415a8fe321c64494077860b0c2600840698b9d018a2e1c073854108b61fbc03f86b31f9a2cfa062c3f908ae121c06a80c481cf034c3958061173a03040638a0921c63f8c15a912501de0084309860b14e20fe48ac844301aa108c06240d38182031c8b38a08818f030406395171739031e0308a710c5a0304063838d097e32e42af898a818f0184538862d07f22cfc0638b9501ce120430c8b86818f01845388fcb22ee1fc4283906707922edc39540c190f62c245ce80b980c2267453840a3a14e1a245c7858f014502968539321171e028e1c68b3e813f29641c68a8281370e348bf406584e2110c470405d85a20004164405ba4aa0ab4157893e80a319fc1fc8f731dea18d4115824108b637a496c8bb8809f18cc22d83f90ca23eec09b81050af101361f986a6808f03dc15b913c80870fcc867403f8332000410282351fce031c028804f0c16184c19f867080774b9c083401b80020b24026840526c10046302909b025d003635d809e8017117c24683848003035400081930a1e0afc102803f038608bc11e81dd03be006c5d58011021a00ec1d5800b0dee191c93292450312008c01693011cd60b740068d53122235641969308801b008c90381670d92003201dcbff06f63f42005c01b00220434102803f047a08bc5d5800103be07740e1850f26020eac37b8647248a39ac023805b1ab2354c0bd8023005a0c7c20d832720b2002a008c205007e08f41178bab003600040ef81dd0386143c9808193057e310c01d8cf70756008c37b8d3700ba01ec364873f0dba010c70d80471c220194069801100b6383418f8e41061205ec276818b1be1019662190f900b70e9416b404786820162021c02d031248149b58e0f0602384200dc2051aea000401f81dd19d602940118c1d03be08f411781c30a1e4c045d583ab255a349c02e807b0d92006c0968d8502f6011a00dc001007e307400d804300420d440ed4043840a143c9808d75000200fc0ee8ceb014a070c0ef8c1d047a08bc5d583ab1a4e017403d86c9255a008c021401b840a143c9808d75000200fc0ee8ceb014a070c0ef8c1d047a08bc5d583ab1a4e017403d86c91ad64ab4011801b00ea010e0218047a0b20c6402c4043831205ec6de82071b0900fe00081930086016c60e80650a1e016c04d8d8502f600bc1028d75007e33ac0528023183a010c98080011a4e3f1c6b580470d7241bc8278497264e) (ReplayFast.packedGroup 6 0x160c5a18ec11eb211e4261851719120e3c1f982e1027610e4097413b808e12fc87890d502f2000419e8ab316aa18fc13b88fd027603e40f04179889612fc8df87f120ce0cc49c58639067a22c459d88af000605e412e8503169e2d147a9812e867b43c400090d501f249b211bc029036f1a2c11b9145000206da11bd1e30c66122c066846705ea0fb2014c4bf035a00a4522915723c626ec53b874514d900a60ec8625091612fc26185170b020ecc014813b09b21e4477b9157255e29344e182370f52385c1a193f6805307640d68625091602342cf83b30a8e076428b8581027613643a487b91ed2385c014854b0b4616a410e833d283e4f7c4de43b38a2e02340f094191a1e087436642378b5208da1c9cb1715a6284c4cc420f85822d647e38151056a53620e3c40f07dd06360c9818d00660b041d9860d076a071c00381c106020e5c0a882b50572083c9b6800d02220e4a1dac2c11f8d0ece1608fc71cc606340c9803303020e5c97982c126c62d64160850485af035407c894e842b464c0f094510429019e129816b05ae019a1d8d3d503c246e496041c7838e02ca1d7c55317950eae70e80ac87430494005438b85c21aba192c38b03c20c9420183808717167c046848b234613221bdc007015a07243508cbb0a0e13ac1ca816a86eb1d6c042430b8b22474204cc02106160ebc1f4809885e7115c24382eb05e610521afc58f1c4900bea52802e827f04fc01740518b8a01421a8d34d005d006e00d802e8693171421a41fd83fa00ba1a3c57b005d0d06842802e867b171427e432f86be00ba093c127005d0cae1d0802e864f0ecc0174323a92200ba038c071005d05d60ba802e841b083401742cb859600ba190c733005d0c5e18b802e80c7018c01741e983d200ba118c231005d0c7e258802e847708ec01741e583ca00ba18ece43005d0026004802e86371dbc01740a3814600ba18cd25b005d0c4e90d802e86232c7c017430f8fd600ba12bc257005d0c261f3802e860f171492f4301a51e00ba16cc2d9005d0bc699e802e85d32bb401742e78f8a00ba172c3b7005d0b761da802e85af446c01741b9837200ba169c3ff005d0b469da802e857f17149aa42bb8b8a4b8a15bc5c523d90a7e928802e81d31714074428d8b8a2c52142c31d005d0a062e28eda84db17142804269a08600ba133c2bb005d09962e28b5c84a745c40174251a9ce00ba123cd55005d09162a6802e8487465c01742419a4600ba11fd46d005d08f6291802e847331e40174237a83a00ba119c74b005d08b69db802e84571cf401742099afa00ba103c5c5256d02862e280a082bb0574017420389ba00ba0ffd021005d07ce6e0802e83bf323401741dd8aee00ba0edc52b005d0746294802e839f149c01741c78bb600ba0e0c5b5005d06fe2d9802e8367166401741af8b2e00ba0cdc595005d066629d802e83270f84017418d87b600ba0c5c3d5005d06262e2853e83030f74017417b8bd200ba0b8c5e5005d05ae2f5802e828b121c24b84c108ae02b47aa840b01ae43fc06c899f01f2001c6898ebf028a3d94388403781aa00dc0a3c14708160ff20b3c45b028f0c3c21e414181e60b3209fc2a500360b341648121063a02fc2b6815d07425274a2b8f1305be03da09bc47d1f2904b650e813f13850146017805129ea1fbc35989b918223c9401584bf124901460a0802f0b06105c33f813706da11f4a7186070f4a2fd400a8a1904aa04b431692a100a226ca09bc02f082e19fc0a38051097e26dc09b8a07124628649c58436828f00ac4f690e90c0d050601781410056051c1b689cb297a26da0a3c02f138e52f44d941418a0e00bc20b867f1ee604dc2838a192352107a09bc58304aa4a8409689cb136e4e6c15884bf124504b623e825d146e19045e4411f9452285451189f70b0618942d2850d04b1045e21b892a821b03e41c340f784aa0082073caab08fe2b0a06fc2490c16387ca078be081a70b040548674819f16042f140c589160a32060c635045502f62c2861c8147006c7ec40a1890e483a04fc19d0ef101fe06f890e80e711fc2b1406181be08b2017c02f000d016e35e8296805f00bc03982ad00b60de4a058061057201fc076887b137e29940d482f103e6137a02dc073055a0a2c03f805b14f611f4050809f14b2531c8ab87dd29d226fa050c07f08fa01cc145805b005e0ab4076858f20f63d143c0877f150640a43f3859d0d0e01f42fa919b137d00be03982ad005e2a42039c02f00fe028423f8073164e2d7c25f80e680e70284039807f08fe11f4a5480a3080101ce03f80a108fe11f423c8b1300e60f8c02d40a1818a033c050811722ae016a050c0c5019e030405084b715f90286060865300c201fc1f9864b017a1cac7dc80a1227636d205ec0d1082e035c6db848b037e02f2060c06102b6291c0b080c1082e0344069872b0c9a035c1698d8481a701fc7dc92390141033e453872b0c4a01fc030863f2a2e033ca0b8fe3049203941b8857f0d0e1f748b98fd707e6004453284bf056225fa067c2b72a2e035c89288a70e5652a4067921926fe108c1d3831108762fb2067c0d700c21894892807f02e6034c06785111b8603dc3b2838d097e5212067c9ff019e2de207bc9f3019e2d5a069cb73014605c2067c06109da05840b984e2818b00bc59380c51762)) (q (ReplayFast.packedGroup 6 0x1b601b82c1024201b49138001056a042c03786030c26195c2198fb1054e05cc666819f066e00d2037c037021601b4160922700020ad409091a902e6067c01a830d1f3501b601b82c1244e00ec00082b5095e06ac215806d033e50fc0b9406d806e0b040008459066500ee079803b024200dc1608bbd015201b4265806e80db035c1d4403b806e0b04023812520d6125201bc1c7059a00fc8928141008e0a940108037092a03c432880d502cd00de11a9125003600ec04b826d016a4d7c97e83710ace00ec03690e301ee187c0f691250282196401b84a701ae36947258e2b0256058c04c8e82806f00fc0238037092905060d08140838f03cc01d4141828200ea01fd499007600fc9af812501aa4b7201fc03f2931051e426884906da218201dc147090e051c06a91231fc6049401d4147808e3f8c15282a301ee184c30f81c7284a035427d81470929071e7f1827d0d8e0a9415480d517820e9c0e3427d820e4b9c3324279926e250c8018918846b03541a6403f840a01747f1823501f6069c01f9360813300cc16f8098806f44947f180ef21c6184c01b8020849311e435641cb84e2120a04ec5c90159018e2dd864f253d00e6a24816a80471bdc9568647284e4994011832d030e018c35f809d007234da031c1c30396018c0a990c4843b112c34441ef81ae03ec080894e83d31e4c6b540658c960194311866680cb0fcc076824f22161c643b291af00ca44ca05fc0bf0591079607683f30c7a093c33380d122161c643b2842083b721ec0ed856106e6079423e80dd0b06011c22580e70a221f747eb909b01ca03b413e80b683cb160c0238b0b03ca0d5c50541e583b6455c0238b0b143615841b98b41077e4d1c0ed8583230e046415c88f5045e488416341db808e079421b896503b60dcca058379057212420edc0ed08fa076c1d741e5931a011c58582931591076e15782ad1281074651493891651043e6c78d3f021e37320a8c12502a106ee6cb8dd1021e350a0bcc1db03a200d20a8c48703d104ee0ba949b00b9047e9fc854482070be412e40e788961a1a037c2b500dd02ce15a8014813719f40598346812f08bc9af4027836a009c17480f903c9009e25f844b0276011c013809b01ce2b2c29e810328de3d6404b87cd0e2e047c2818b6c823f011c5658f53091a2e6425390fb1419025e0238acb270a4e5428380971725040e0238acb0fc6419c3ca938527ea141c5cc85032a0d039e07380e5097e112c09d8047004e026c0a8810318221f8c3ee87951fae426c08f4151a34211fc0a8411f956604bc13b938527ea2f72073c4bf0896009c04d811f234211fc07381518fba3f5c302411f804e04ec02390d51fc6092491384bf0896026c4fb81031566304426b863f04ee2d3487d874116b6510409740e79e0e00047f190d5244e160c02391a108fe0d143f287dd0fce3f5c35a84d7015a0354073846f0bfa047ca208494823f011c81187a1023e16a4a5681ef09e636145d68109200d039e0dd8b588137011c5b08b9f23421f747eb809b01ca3c1c7f180e681372d8423f8604804f04ec22584bf004e05448788f07224a0a9430582490c26187c072802102f24d1c1b9812505e603742308e7f0fe208748338ac9168246bc6bf809a843b0fcc9f28f2882f328dc7f88ac882a30ad4073c001002a02b204dc5a70b0611fc564864504964e049be8d110fe61fc428387970f4a419c04b85cf17220d842848bd309b62e5c1f8825b0c3246bc06e4027804e0ad40bc402782f20874957813b271618e42d3800108961fbc359946f08f245048d087f10f2a419c3f987a50b0604ec25f80ad01aa009c092809b0a9e05442838097091a2d942818002804f039c015802711b6092c13b827b0a064e1405e851d0ae505e6225821d255e1fbc359946f228204ec9c584bf21e2182c0bc8b83059216743a7421d88964abc3f786b3020651ba105cf5301b904ee0ec8047097e082c09d810329c62972105c1d9008e12fc14581c3000e0acc39c86cb0416160c24f8f0b0fca1f743ac8fd71dee4abc53a8a5d08f629fc1a2800106de41c4a9a80ac841712fc783849f01f63ad20bcc1251e0e5264164918d26be035422a413b8896125c023813b10be29d423f8511078629a47a98a8c8277161425f828b038618e495783310fde0acc359873b234251bc425884d0796174451880970362141c4db91e110b23444367822704f2175a04bc635244a025a081c625043a082c0bc8639097e0a2c0e181031092211c516858304f250b442c8d110d9e0acc057844c8207082c0bc827702764e2c0818002843b082c25f85070a2e087452a82770005082e0bc91e10a2e141c2d38479097e087452a800327021c343f8813b0886419c305861305d6082a10ec63502064264912876109fd040e12a81790c72169c25f828b0386160c081849f1092211c51680970a0e478413c81b113664a1442c8d110d9e0acc113844c8207160c12a859d0c72169c25f810304ee2aa412e94f515561fcc04b87a50a0e173410e84e724d9040e12486350b3a12fc0818aa9270247843b687f0820709542ce8639097e06d433f825d23c2141c286809702062d1a0bcc047097e06d47ac8a5d1d82160c559863f04ee05e45aa81b10b3a0cf44fb82550b52025c283925d09ce504a0bcc4bf008e297455982770c7e) (q (ReplayFast.packedGroup 6 0x3be094809d015204c4232863308ce19ac337828701ae3f1c7e18d3303cd02c609891070df2079a04ec0d70262125425684a90152118c094809d025638240778001016206740a2412b88c6027423a86f50289027637a809c81df102c077412981520172093d1390431042e0858283024e186c1b18ce6824f042467640ef870e03ba085ce0319e60d8c702409da4ca0d3c22a809c81df3afc01140b78816503205ac513004501068768ef51ee6065c02040b3898649e412587910e26072c3cc408f9f9a1f7479887e50f4a1d641df84810b063c347c0912f0aae157477f8259011e0dba04cc3f30c961ec47a4408f830e54a203fc48b0045016e1818f5c807708bc10a40238076016c092802305b60542011c02314ba01fc31680b7055a008c04c8b61011e0c8c4ba408f80462acc13b824d25a2492203fc0b70046160c126862d055a513c5a1405b807601fc0118b4300462d3423e80b701da2974156805a80ff00ec05b808f01da21ec09783f3016605d422e80b5054211f484d877b205e1d5c03f8ab1010a13e428382ca80ff00ec05b80ed08fa426c3c086e70ef640bc83382a10036093c0f28ef1226646bc05688bb088a01fa05ac37303ca2aaa059c12f016602d47a389ef1816294a05ac1db14a6112c31e824d26721a0c3ee40b38b0603b423e8745075e426c156877f0fce26cc7a380e6811f02dc1d18a508077015c01d8023008e00ac01b8b4d0002023c02e812726c2526c1718095830205aa047c04700462d340008ab3011e02544ba822301722d842478a5d05621eaa04ac0b9004d00ee011803b008e2d0a01dc08f0076008c0238975008e008c52e862d004e11f404a946f01b102560238023156600dc52e824b0c5a009c33f87470fca04bc81180951902286204ac0270ca2011c0118ab321aa489c305944108b62d6c7cb8670811f008c02389f68077008c02386b114b9008e01d80b50046036401340238076006c05a802b00ae0254077810b0166017406a812726c2526c04790db1f8e00d48fe8f5b032a05ac09c84ad004602b2059c0b5005604a402e82710d2200dc02b8095190219fc4f78aab14a6092c7e587f11432419c0594129816a015c08589ef12da294c1b985af0a65042e05a809501ca015c0858ad113da25ac9cb8a50812b02d404a847900ae04a44d9891f138e18b41854129825202149cb8a2c825302d401d809508f2489c7e587ef0d66274c094824708d2103c20893b8825311e401d91950c4615ac2078318821702d402b919f0a82271a078c1c104ad025605a802b020e4794596403b81e202d4a7a87f10f2a00ec2b58e59006e02e40138095056225cc042939508d103c601d856b016a53d43f786b328de11e472c8037000200ac02b869101e2127c158814b0122125401c8052812318cc32886fe807718d405a867f0d2200eca7a87f30fde1e943598091092a03c4328845b1432095402b803700a2000433885071a2a03dc0a58c11126503de01e859d0ce64e8c93683a509c2020c1be4091807653d43f786b30fe2419c3f987a50b06169c05a803f012202547928085017225cc281848d025d025604a89328123009c19e86130121025605a80571366018e0008223015900ee2c180b529ea1fbc35980f7025e018c243810b043a039c0928057007e035c0008039020e039404a8a2d0076539204ac0b5004e53d43f786b31e4a25ac4b980950109042e09282ce80c703dc097864329ea1fbc3598fb50fe240bc83380b501e2042ca378c110be617d4528847100ae039451689b3244e03447c3842514ae0bfc031410b816a1a4423c92fb1e4a052c015803702aa06d42ce8c730002415c21440f18b06169c07880b481ef53d43f786b30b06169c05a8617177a03c601380e702ca052c29992fa81b3006c0e082d103e608341808033050a0bc205ac0b7016a267452880b7016a036414c812e81b302dc05a899d0026076406c85410fe61e9432883170b4e160c04840d9816a02dc4ce830314a502d605b8a2d0dc62aa2059d1af025d0266243832e812f0b9c02e40818c8a0f92037c1c1062501b649289b917c2283a02bc2b5006d00ee06a802b006e0ad401c803b01ca000402980470516015c15989370e7211fc3658531010233d467480d90251015e0158037056a00e40e68d1a807700dc0008053056a00ac023828b020e1dd423c81cd056609e439c86cb18e100e697382d6805700ac0928037000202b401c803b004e040407f8eeb0e52052c11c8039006e00ac0808eeb024a00ec0138001015a03fc394814b1dea02141608047016619ec31f862500ae24e44a183f7126d015e13b8e8e8073049401b80f3244e00ac01d80270002054c8fc814d00ae00e4744838d057d00e601b80f3244e00ec01391f900020262015c0f3006e000415a806d015a0494913803b004e01bc04b81010132053402b82bf007200ac111814a81330d040cd8152812f00ec013806d244e0e340a9406fa44e47e2036c037244e00ec01382c100020ad4023806d078e0494434810100de37640c481de80df001c04b814b00de3a3412d8e34812f03fc380406f928624e449e89330896394a036c0370002011c036806f064e05aa037c06d01ae02a401b82c10076009c00080ad000e02cc10d81c9010a01bc12d8935198e034432f8dbc80df49ec748839b0fd9) (ReplayFast.packedGroup 6 0x18b412582b1008e193c292806b2546500c0118009193a02645c5404780122dd43258a7f049626640788bad008e2c5c02b8a1527f6058438390671f1a46241c4826e808f00240788bad13320e3400481a50b4a29fc125862d16ea160c01182d51715010e6d18a770006010c023804b01b211a2025c009174e3c348af8b0f0fba015c77b8fcb141d011e00180430036077c5c1404380122e9c53b8da3146e4df44ce82b1161e11a425f8b82803b1acc1488122802f06b40114009802e0544004801d02ea0dca00ec009002e054433e801d008e010c0258a6b16060ab428187191e3a3c6c8ad8a05130a0ae4118404b8086011c00b801b003a00240a881e50096130c2628b0f047a291a025c043008e002400b8151003a0794521824b0c4a006c04c80188087189400b8047003a18f4004815115362b0c51980ed055a09341f984770aba1564026401d90f60074004801702a2298200ec87b0012005c0a883a3008e2bda008d4b3237500260258011002e0074004809b035e008c0d9804322821f747eb907b000e0abc4bb404b802e0074004809b035e008c24080470086012c43d8af48097004400b801d0012026c0d7802322821f94023819b0366006c021887b12b62be41bd85b08023005c0ba804310f60372004c04b0012005c023801b02ea010c43d81df01ba035c0118481002227e457a858f1826297a008c023073e2a7c008404b90f6005c021804b0366011c09580068097005c0ba804301ba046402580ef0045012e00b801b037e05ec1dc8049890246d48a0401d802e006c00e80a30336064c1848340803b005c00d835101ae082430886030012011c024801d0d0a0c74025805f25b9012e94e82cc803b005c1a8801b061e077c10480490046035c308860300120194973839b009605ac00e820300be042a032c01706a203f202fc0bf1f61012e00b835101ae0024a128e088013005c023801b02ea19f412882b9022640f430186110ca606e41cd800901ae028c0b58213032205bc03792c725b60cec7d88e088087017c00b815102ea03bc0118165002e06fc025819b082e011c33e804303fa01f409d807101ae07a2021c01702ea011c02f806500862634585844b1e19010e00b805f02ea011c032858f0096028c1dc801b047a0fcc7bc80430eba2592021c3f3208a1dfc3f3877b20ce192c0688043089247ac12781d701da0a5c31691af045202b2032cac9010a0a84551404b802e012c0d98175008e017c00680068097005c0a8805f02ea03bc0b28417003606fc0bd8171067e01247318251072a0e6c03d92f90a8a047c0cb80d700be005c0ba81d905e20404079804b0376096c0874049802e006c0df817102f60cfc0ba865325f2012434e82c88093005c00d81bf02e205ec19f817502a2194c08f830f01360b640f7804880bf005c02f80eb0045017e02f8065002e06fc00d804700ea141c16581710336028203ac4470c7a163c03a40ef802e03ae00d81de8143000c58284690c4a0a5202fc065088e005c0df801b008e0284165805f02d605c401183b90afe293c240886481a7035c0c640a1802e006c00c85070c7a111c2c5807480f7194c00b867d072a0e44275914d02660c6a03ac4810115019627c86250a0e1444011805f802e06fc00d82528033077c0114017800e21ec00c856100be076c7a38075002e0ab403d8745136a01944d7407ba28a00043268131008e19f45188a5f01a206dc3198023093e035c33883bf1b6e36bc19f80a10649005e7a3864d0b0604c4023815b0b52005c520862d036e18cc011829b0ce1005e8a28001015a011c7a3815b044a16fc0e1847d002e222c4448a3f18221f943ee87e70eb23f5c35a81b708fa160c0118011077e2434a4480eb094a52cc08d876a802f41f48a2864d0262011c33e807b0c4618b417c80d701a628ac4c8942f1ad603441cd801680f714440db802280eb017c0ed9145000221ec7a385610262011c03a8af71606290c0ad8a9b07e618b47cf864b0882291c20e84d5161e09c42b74075855a298453580651465017e2b0887b0032011c312805f0232081403a807b055a2984535823701dd01ee3128af7160614440119157035a122c9f9876302b605b458740758cb201d403d847908fa12040119157035a4fcc3b1815b02da2c1203dc58301ce1f9c35a84a507720efc011848b27e501d632c8583055a01ec23e80ed01ce1f747eb82370021017e2b085bf10f60064023867d025e017c15686590b06011c33e807500f7297c1e08237004501d623e80ed01ce1f747eb80750021017e32c85bf0b06050423e80e70fca1f743f387590f4a3f5c35a85b908fa011c31285830386222c4448145004600441df8693121a522402f84a50b5202f403d82590d92147c32e41458b7e19f403a4141808e19f457a83c100ea008a097c075004604bc15693b0825f2bdc7dc8b0280eb02342cf848b26e201d4083401990f6011c095812f0032003422380d702810066023812b073a03448a280011e8e19340978131015a18cc1bb80d701a619c41438fe900320e6c19f93af006a35ac05d8ceb02be4b6c83f8d84825f011c0974141808e04ac098947d073904be2b09076825703d415882af147d04a6240802280ff0efc03f40ef8a22008a058c0fb129d027606b80ef025202740548eb7000202c4243820f0979)))) (q (q (ReplayFast.packedGroup 6 0x240028029162e45f454d4019802e18ac01c801b000a00a426984c30cb218cc0ee801914862a6c7cf80450046306c04c8af707f2194436f8a19176e42741c080df12bd006601c801b0032002401c8005002e11fc0238507033208ec01e848914fd00f601c800508fe011c0e7805728ce005c269802b00ba066411d866f1af604e43198669007a099c0c9850700da0d1413880d5009a0fe442a88a31326387c53c404d801216bc01c81c1002e1624261849525622aec1d687f31e020bfc81184f11325011e00480390056017409f80d500362edc0b58495041d01160758039801200a401c8b17002e290c0228009005200e45218b170b4e257c79287dd15363bdc79d4045808a4e2c1b94045801200a401c8b17000a06dc0234039801200dc00080570cfe001400b84d3098618ac01c8ad3142a16a402680231eb2011432c805f133206d453f8633049602645ba86df0ca22864048867104aa00f408283b080bf00141a2801703461332022c057004e0112026c039006e000402b8c85008b00241d54039802e18ac01b8001005619fc002836d1cb253d401187f3190a122c01c83730c66010c1fc86df0ca22ef450c806901aa321c022829d074e01da021c00900bd00e62d380172716163449c4005801200a400b8b8b160618ac02b8ac3140a010c51b938108f21fcc8119387170a00ac002865700bd0016004802916062b0c00b804300ae28145c593810fe6408c9c38b85007200dc0008c85000a2612021c00900722e2c0148b0300ae28142d78ac30c8a005c2c4862b047e26149628a6a807300a458180570cfe01340da802b006e000403081b300860c4401c4061801200a4581804d0056009c56180170c562e2c2698a3708f2024402fc09d02a901360048023171600a45818057140a16bc00b898503460d6c5354043802e134c04b40298012010c0148b8b133a29aa014c0090086093c00b804d00be01840db915706e628540d48f090e5a1e541909395005101860048017009a16243158f5914fe0ab434787dd1e623f5c5e2405f801201344cc82af034a005c021824f182d0136021824f0516005c00983730c56013483b937d0036077c011847f21163c3410889790e3207fc7b18992809b005c315804300260dcc0db802308fe28dc06c404394660194021404786da008a021c00915a5005e004804306e6005c9f68ba700ae009c50784690b5e14cc53b40178012010c1b98625002e2b4c53f8047162e0ab402681ad0046163ca5c804f849609dc8e2404d802e011c1b980090c4a0e4a023c017004e012c00340178012005c1fc83730c4a18e4023920d1466015c01389b9127229ac7e5859122fa1fc487a80230f2a0922023c3730c72189402382ad049a4dda023c009002e18d41b98047009a2a6c02780230b3606b436194710a29013e54d86351dfa1f8c3ca86c3270a2f340cd404d86e618e431a862500ae50b40cd838d0046163c77e92850fc616bc36189cc808f005c1b986250562011c02b8027124a02144c285af04ee45f4386802308860302023d077035a008c54d917d1605005e00483730c4a0134906801720ee0ab40d68af7004614445814017801201349068f9f008e066c31a83730c4a013c02f8a9b0d861f8c7db8efd002e10ba02fc6390c4a4dda027c04d06e618940048b7515a6192c58b8667171501360038009005612540138057008e066c00d8635058a142c06880d700721d3c6b98ce91b22361c0e6806080970024a2a40478012011c53f804b004e3514003404b80120e8c58b404780120dcc023920d000e3e7c1568a9b15ee09dc31c8f990e361fc2023c00906e618e43128027285a0b1404e8a37005609d2021c043008e31cc2ce804b036a00dc00081e324da0524043808300420bb401a404b81e2012c0238659009a1d34027849b00be2674032c2ad0fee2b0a02fc02306da2c0a027ca33148629e40278a37036e127a027d3810fde3c747da87f3049e160c2f98237004629ac24f86d309ea0a3c93a404d801203c4023804d046e063a026c04b009a1da455b404d8c5a03c402580470c860134a1682ad160501362888016809700240238ad314fe18b4125804b16ea192c5c583f3009a199c58b404d80122b4c02b8a1504fe18045d6404b801229fc31680470b3a03c42c18659171601340258023068a017c58b82ad18261a3c50a87e5045e45543ac84c7009d017e32c86df0ca218c433f8a1904aa00dc01e80010ce23e4c9ad926d01ee4d9404184508097002453f84bf22ae10b458b4047801203c42c18659008e012c53f89990562017c02b8a15193a16a40d18b8b009a457c3f294ad0936008a02fc009009629fc4cc80f1162e49248148776809b002424d8f588097012c07885a7009a41dc02f862d26f9017e49c8f2d14850136025804701e2196402b93810fe61fbc7b886b3009a24e44dc93fb0e9a29e2026cf251822126c0a5404b801203c432c8ad3010a0b14519804b00ae07e44e6404b801203c456985a7001e2a6a023c00901e2011c5698085156e28cc321804a808f03c40238645009a2984285862d285901360788047009a24e4316824b146e26140a585e70a26264a026c0f10b4e19142c18f2d0096290c02b938113721fcc0d1822301023dc40fb850727f6055c6ed8a78809718b4158942c808f002453f899916ea) (ReplayFast.packedGroup 6 0x173c9178059004e018c01180730a664472031c36d1db1016601a815b00260ab44d7402d802e0164016802700c502262d385ad0a3e4782043d1e101c6216202cc035007e1fbc35990a928de016431c87f10f2a1fcc3d28f711eea169c2c18017024a125c79281d504461ecca798d1503f6173c0be80930a3a109c6fb879b1be6036c06a8d6c805b005c016806281070db4527406381d65262016c035007e1fbc35990a928de01643f8879520ce1c543f987a50b06005c24b828b010a02b4113822500c60db4011802d10062004159873b00e6208c8f085d710b101ce2838f7321cd00b611386391996140c5ed82770496147401680cb0ae600941304063844e18e4406880b126e332c2818bdb04ee1474065857280b300d401f87ef0b06005c21b80630c8a01642488d110a0e26341b6802312823dcc23480c7019e0fcc10589a480b300d4013813500460db402c4063810a009c50d8aa280b3286c585403fa9ea00d601a8057027e00d402b810f0896160c01f82ad246e44243f180ed0e2a04c412f403f802e00d422580f1142601848ab81b10046006403780ed1e8900d600b8125006a016404c8015007e123c02e405980e6005c02c802700c200fc031808080e7005c02c803f004e112c039807f825e001a039c0010b06005c09284970b5201cc0d182231e4a0ac424781d31f4a37d43f287e31cc2009409e8f710f4a1e5432d81fb084e173a039c497010a012c13b90fb008a01cc8d0802300fe1c7c3eb9385272a12ea03fc5031ea6011a039c24b04ee18fc01e80fd0fca1f8c3d290670f2a140c8829385229e09ec9ca804702b2147422184f708d2030405e802280b304fc01ac44b0b06005c145810b00e600d4040814f0222478c02c8022806b160c9c482ad246e03bc01a87e280e705140ec40598c4a160c2d49389035201bc0768072809f06c400140358c52013a00bc017020200d200bc083165a005c01a800501060e6c03f8058810703ec01a405981aa49ca01ac017006a0d2c02c8027011a4f2c09a868d0732335c3134059810e00d4002805900ae00ac01b838d00ba001c13891fd091e46a400a8083026604ec1e6408380ae014444b90fc80b3021c01a800500b2020c06083cf011204e4053847d012d029e312847d215201bc02582ab004102261e7867b011253d400e87ee811314e423e8b0a8107110c003800d020a4abc31c87f10f2a04445e68e9680b3001c00694e3020900d6041800500460efc00b80351dba0e6c07f80588107001401183bf0b0a005c0418119024208140568087082e00d476e8cd31a3212941ca839b05020adc053878b1da2357c7768ec3030e171c1ae83050f761d4c0f881c52961021e0488016810700d40028023077e3b7400b839b00b30354439403580b2008a00bc005002e346c0418eeb006a008c1df83671dbe3b1415b8307024203547e34035806a020c00b80f3000a5034905833907ae01740d380d5041e0b3201ac083002e37ac0438089006a3bac1aa84171a360484102802b015a029c98a86c50da202dc4148ec5071a06249788eef1da617543ec83871a360f44074857f072e4e248f88d60816f001417d882903123bbc2ea87d908fa07ac09d809681133bac68d800500460efc1b38edf1d8a02dc09082b6810f020c7758005013a3b9ca06802b0252001409a80070256111c0064083820203ec01ac0d516b1005e07f8005006a008c1df8edf01760aec03c8017281900d600280ff1c32046c08e805d006a14d41bf940c806b02340448cdd000a027c01a920b1d120e0c100828c806b022404f8eef06aa081c1e88ec5006a06542778182807704d4011803b00b31204002403b810604940648135004603e4a6c803b01d617fc1b286ab07b201641664083824a032423c8107024e06c41208083091a3d4c1678087042d049e0759358810704d4064812508f2041c191809d0105021e0c48bfd0baa0ab43ec40838106021c092805d2a0a0e141ec839b024e0e642a88f5b294203aa09ac08d097e04d49a2915701d60b2209ac4bf011a11e40a38205020e06b4a468134828f167c0468479226a12d4a538c44801300240a34145801207420a0c00904c904fe0048348827700245da412d801204b2018c009006104e6004818482670024206411180120442098c0090a7904be00483348247002423d411f80120552089c0091901043e00486808217002487741058012324a07ec009103903de004896681e3002451d40ef8012275a075c0090579037e0048a2281bb002441e40d980122c0205fc0091405028e0048a688143002446a409b8012234a04cc0091651025e0048b9e8123002424a40818012270a03ec009158101ee0048aa480ef002458640758012227a038c009113901be0048a7480db0024506406b80122b2a034c009151901960048a4c80c300244a1405f801226b2026c0091259012e004898e808f00244c140458012269a01ec009103d00e60048b1c8053002450e402180122e4a00cc009150d005e0828d1a800b00e401480050042008a002c01906e6005c315800523421f8c3ee87151dee46fc00480290032009c1b9801715a629fc4cc804b18a1008633f848b035e062c14f822b290e0bbc0de80208053002400b85890c5600e400d8029162e00f4011848b153615043f987970382062c1a58244807b)) (q (ReplayFast.packedGroup 6 0x1b4025806f04464e447fc80210fca0e341ac8022803b003c004804b056201ba00ac057001e002408280068023160c0048a4701be304c034400f802606dc00a800b000a007c60887e70d6a1f747eb87e50f4a1d64016800f0b060024009865900460efc1b5801d007616a460580bd0b9e01d403b8225121a004408d84a48077056c83d806c803b002c0028023077e005400f8c110fba3f5c3f28759005a004c00e86510b0607b4117803b2912411403c83f122aa078431985650ea900ee3168009007601da00fc009005a043c0058005002a03c4032806f03ae03b404091570046048c00f907b068a3d142ab877d0ba6167400c402d80260074328800b000a002402b84bf004600b404085a900de0efc2c18013121a3c1422187b70c66172c01ac5070ce100b60058005097e008c1df8057003a00540078009002619643168c110fca1f8c3ee87e70eb2419c7eb86b506d600b406e80ef00da1284252824b0c0a2c4407094b3023a04248dd827304d500b6005800500460efc0098651002a160c2d482590a0e128422186330ce100760058005002a003c2c1800900261964051809b014218b460887e50fce1e9435a801d01b2015c25f80bf004616a405e83bf04b2173c25084a5030e038419691ba803b18b4007800900fa002c00280150b060ab460980bf011e00d2007c00f002b0054028400f803a160c004800b000a1a1c3ee8fd71dee00b40f6805722ae008c0079061028200ee156808f00d500b600e8583082e002c34387dd1dee3f5c016809d0122035c0158037023e000402992e7016100b600580050026160c00481b7004641840168140801f0014830800e803b0024316806f082e00740278004803b18ac3168009046e008c00c859d0be6160c78283bf20c21edc7bc877d00f21d648aa836901020b842d492692131003e03780098b4e00ec028800f002a0074004864328be300c3f987f10fea17cc2fa87a520ce40bc35a8757046e212c01183bf1276492c77f84a1015628c490891ae80130074004803b14bd00763168051001e00546018009007628dc55a401589020052007c03b0b4e53d43f786b30086293c00e8ff9001e24da021c05129ea1fbc35987f30f4a00ec00484970b4e015c0158ed9008611e42458c1100463c5c49b401da9ea1fbc359803b149e3fe4520400980a2002400e93810fe61e943cb8001002619442c1803b0c66116c33885072496208c01183b9091603049f98fbb05c20fe422d865101aa32c442a8315171a262478c8a6e803b002400080130ca2160c028803b29ea1fcc3cb87a50c66116c33885072496208c01183b9091603049f983751461002620b801d00a2008c1df84810b06169c0098659239e181c6b48bf729ea046c08e87590f4a0cb422987ef06d63bfc3b886b3030e3ff46088008803b004c319845b07f2122c060841505ea033401d8037149e53d472c87ef003a0be202cc0d52171002e005801280a3004c002800b824a002c027c013013a029201fc3a1002500ee01f8051013a0db4011804f0e1e00ea028c03f06da008c354803b800a11f47f880e503da0db4011848b007600ac34d403f86da008c01f864100a2015c0398059013a1c3c002838d00c50166039803f0c82014402b801300b2018c00281250a8501ce01f864100a20db40118057009e0164031848d0009018e1818102809f0244092804e80b30db402ac38d0045013e04e809107a6541201fc03f0c8a013c028c05502b600ac1b680230026122c05c8051008501561b680230b4e003c07681eb1fe204d448c404f86da008c00980590606013c02a800480b30db40118057148e0164002825d071a0be202cc4850025013e1818005024a017201fc36d0046160c009803f13a253d424285130fde001495086b3251900fe1b680230b4e004c02b9157010a003c5238a2b090a144c31682b11e4a001408180030fc617ec131403b802611f457d813700461fbc0db838d0d6651bc4e992a105f246c42344035a2ae008a016c06d271201ba00bc0610446020200ac1350045004e01a801500ae00b48ab802306da004c5858013007e1fbc0fa81d8802700d400a802d22ae008c22580170076004c01f87ef0d6651bc1e5804e8077455c011805700b251bc0d885a700764abc3f987f12752419c5228bdb00050166a1887dc805b00d4016844b255e1fbc35990a90222112c01a8015005a4abc3f786b321521fc4833863900ae169c1ce80630a0e143428b8a4700b224c413b8503220a16f407a40598a6629147b9805880c7160c01a844b002e005401692af0fe61e9402b87ef0d6642a43f88795073a02243fa86e50c7207b42d384970b964e145fa8e97010e211442180af0652416499884f70daa3bc40689351022900b6225801500ae00d42d3802d001e003485487dd1dee4e04551402d802a015c4b2803f0fde07d44a040158896035400b8125002a00b401f87ef0d6651bc23c843f00024b7202cc0830045005601a85a7002e00fc00a87f30fe21fbc1dc90670d6642a4a37847900b2009c08b806300460234049938b00e5024e48c858d1375023606282fb021a489a039c533010a11a42819083124101660ad82ad00b2076200ac0350b4e160c01f87f30fde1e9435985cf215201cc00a8a1b02b501ce01f87ef0d6642a401a87f30f4a19b428385a70b06) (q (ReplayFast.packedGroup 5 0x2b47ce87e50fc61f743ac90671fae3bdc00880850a82012c030804d291241c4588910502b2050a008c58f09020ac40e6836f174a15541618f3b00dd002e000805d001e0024005801b059a077c0118011041e0e541c88cb101d6183431b8233000e112c2c7800509021d9c08240118002017400781930036077c01181c1000a16dc1808007020a2bec527400f801601740028ed70a6a0004004801b038205ec0cd816b033a151420180590121002e000805d00360024005816b2936027a005c00100360024169805d08d60b340ef81c103260a2417e8f5b048609a40b885650016004400780671659003e235800f01aa083c21581130955004686d91e5001f1024083400b8002006c017839b01aa083a004c0010036003c0b5800908b602a4169800b00b9003e004845b015219bc02e400b832600ca004c0010c66006c0048403001604847d8832b066e0572005c0010012100c00d80050016035400785350122321c1d383530185003e0008192801700140b480910a6a000416e400980020014004940d1dae02440c9816880130004319801b02420cac172841302b90006004800f003a000400885a90042002c002847d09ca1f943d28017002611a411182b11dfe008c245803a8027006400780090022007400080210016001400b939108fa13943f29023002a004c33f808504964e1c3a38045008e16ec17b8a188033005c0089391003d005e00e800900020084005800508fa003c00885a9002a004c00b806100323e9c28480690c9e16ec8b240218c5618b400c4011801200740008015001e160c009804d01024a840148011000a121c01f846501de02fc1f980b2802300240078015009a0004096802900260074319847d1976141c28480df0c9e19c48d4809c80030054007800900fe00841118011006e00040564021802618c400e800f00120184042862d049602e4002847d18221f943a3838d0f4a011c011865108b61d3401a80208023003c0048105002a004407b807b00ca056c316802d148e01043f28ff880833dc49fd402d834616a400e85830026144c011847f06be1f943ee94ad1fae17f473a401180260074008847d08fe001402080228023003c0048105003a0054009802d0be218b400b80f1010201842d48b7d02ee02d4008402d8012160c00a810f001e0414009868f0fca1f743ac8f31009e010c008864f0a4a40340098525001e001401692a31bb5013e84a804c80871694262801d0b060694a5680548077399c0008e94805b004c318801d264a13a41c58022804300542c1800904b2407c2d480de803f00540078009009a302c07b401d803a327400a800f0012) (ReplayFast.packedGroup 4 0x10006001400d8094800b000c00081811336049437a805c80070004004801b000a07040ef80230902163c0058119024200ac0568003000e00341dc80af077605ac18f850702f211a465d8be9004a05fc3ee87e71dee1ad4251800f00be00f422786be801f016c7e28988801b120402484a500be1e243c386b31dee3f342f78696800f000408c822d077212943ef80e6800718540008003001600ac09081190036077c011858f000a12040e0800902b6001c9cb90f503b1001e00080ad043e0884240809900ea01c48a080490fc61f9c1dc83bb0f2a1ad40b5831f0946141c0bc8039089e291c5f090d924721c9a001c001003602b4005802b024204640ef80230b1e001424081c1001207b430a8003000e0ee405783bb02d60c7c2838179148e00c4324800d013201c401c808b1976113c56e400da3a643d458d40078902012425280990bba1e1a001c001000a006c0ef80230902002c0e181c10006001c00083b9001600ac08c801b03be008c004800500920032001c001003602b4090816b063e141c00381c91976000a005c00900ba4d84000805d00360b34007800b00020244069400b80020174007800908960ee4138801b03be008c2c780050902002c02b8027000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35281 : (runProg 6 (evenMask 217) (s35281,get4 s35281 0) p35281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h47 h62 h64 h74 h78 h91 h94 h96 h103 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s35281 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4125 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1158,Z5282,Z1158,Z1158⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6170,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R (R Z7452 u64 64) u94 94) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4359 u91 91),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1415 u32 32),(R Z5403 u90 90),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u62 Z2362 62),Z6486,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u62 Z3175 62),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R u78 (R u74 Z691 74) 78),Z4692,(R u78 (R u74 Z691 74) 78),(R u78 (R u74 Z691 74) 78)⟩,⟨Z1773,Z5558,Z1773,Z1773⟩,⟨Z2662,(R Z6826 u47 47),Z2662,Z2662⟩,Z3534⟩,⟨⟨(R u4 Z984 4),Z5162,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1966,Z5815,Z1966,Z1966⟩,⟨(R u53 Z2754 53),Z7220,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3741⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4188,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1185,Z5304,Z1185,Z1185⟩,⟨(R Z2212 u47 47),Z6266,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2945 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4420,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1495 u94 94),(R Z5427 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R (R Z6568 u64 64) u94 94) u128 128),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R Z3258 u128 128),(R (R (R Z7762 u64 64) u94 94) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5064,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1828 4),Z5578,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2690,Z6910,Z2690,Z2690⟩,Z3582⟩,⟨⟨Z1023,Z5182,Z1023,Z1023⟩,⟨(R u103 Z2016 103),Z5838,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2805 u126 126),(R Z7260 u31 31),(R Z2805 u126 126),(R Z2805 u126 126)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4256 u90 90) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1224,(R (R Z5332 u90 90) u109 109),Z1224,Z1224⟩,⟨Z2241,(R (R Z6346 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u57 Z3010 57),Z7582,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4512,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1638 96),(R Z5480 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2506 u128 128),(R Z6662 u47 47),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3357,(R Z7812 u47 47),Z3357,Z3357⟩⟩,⟨⟨Z885,(R Z5085 u90 90),Z885,Z885⟩,⟨(R u68 Z1864 68),(R Z5684 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2714,(R (R Z6991 u64 64) u128 128),Z2714,Z2714⟩,Z3632⟩,⟨⟨Z1070,(R Z5205 u90 90),Z1070,Z1070⟩,⟨Z2045,Z5954,Z2045,Z2045⟩,⟨(R u117 Z2847 117),Z7303,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4311 u90 90),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1312 u10 10),(R Z5383 u90 90),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2276,(R Z6414 u31 31),Z2276,Z2276⟩,⟨(R Z3073 u64 64),(R Z7633 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4629 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1712,(R Z5503 u91 91),Z1712,Z1712⟩,⟨Z2602,(R (R Z6712 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3460,(R (R Z7842 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z935,Z5109,Z935,Z935⟩,⟨Z1935,Z5706,Z1935,Z1935⟩,⟨(R u117 Z2737 117),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3696⟩,⟨⟨(R Z1123 u94 94),Z5229,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2066 103),Z6034,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2904,(R (R Z7387 u64 64) u128 128),Z2904,Z2904⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4156,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1163,(R Z5288 u109 109),Z1163,Z1163⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6186,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u121 Z2933 121),(R (R (R Z7460 u31 31) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z269 78),Z4385,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u91 91),(R Z5408 u90 90),(R (R (R Z1444 u76 76) u90 90) u91 91),(R (R (R Z1444 u76 76) u90 90) u91 91)⟩,⟨(R u78 Z2389 78),Z6526,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7722 u64 64) u128 128),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4705,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1789,(R Z5562 u109 109),Z1789,Z1789⟩,⟨Z2667,(R (R (R Z6855 u31 31) u64 64) u128 128),Z2667,Z2667⟩,Z3540⟩,⟨⟨(R u4 Z990 4),(R Z5167 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1973,(R Z5820 u109 109),Z1973,Z1973⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7236,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,Z3759⟩⟩,⟨⟨⟨Z88,Z4200,Z88,Z88⟩,⟨(R Z1203 u32 32),Z5311,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2220,Z6298,Z2220,Z2220⟩,⟨(R u57 Z2950 57),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4484 u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1499,(R (R Z5446 u91 91) u109 109),Z1499,Z1499⟩,⟨Z2481,(R (R (R Z6600 u31 31) u64 64) u128 128),Z2481,Z2481⟩,⟨Z3263,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z811,Z5069,Z811,Z811⟩,⟨(R u4 Z1836 4),Z5585,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2698,(R Z6923 u31 31),Z2698,Z2698⟩,Z3589⟩,⟨⟨(R u53 Z1038 53),Z5187,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2022 103),Z5843,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2810 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4267 u90 90),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1235,(R Z5336 u90 90),Z1235,Z1235⟩,⟨Z2249,Z6358,Z2249,Z2249⟩,⟨(R u57 Z3014 57),(R Z7601 u31 31),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z493,Z4604,Z493,Z493⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5485 u91 91) u109 109),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6678 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3375,(R (R Z7822 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z897,(R Z5093 u91 91),Z897,Z897⟩,⟨(R u53 Z1891 53),Z5689,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2718,(R Z7003 u31 31),Z2718,Z2718⟩,Z3641⟩,⟨⟨Z1087,(R Z5213 u91 91),Z1087,Z1087⟩,⟨(R Z2052 u39 39),Z5974,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2878,(R (R Z7331 u64 64) u128 128),Z2878,Z2878⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4316 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1363 u31 31),(R Z5389 u90 90),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2285,Z6434,Z2285,Z2285⟩,⟨Z3087,(R (R Z7649 u47 47) u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z613 15),(R Z4648 u109 109),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R Z1736 u42 42),Z5525,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2610,(R Z6761 u47 47),Z2610,Z2610⟩,⟨Z3470,(R (R Z7848 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨Z956,Z5129,Z956,Z956⟩,⟨Z1945,(R Z5792 u109 109),Z1945,Z1945⟩,⟨(R u117 Z2741 117),(R Z7185 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3721⟩,⟨⟨(R Z1127 u94 94),Z5234,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2072,Z6050,Z2072,Z2072⟩,⟨(R Z2909 u128 128),(R Z7395 u47 47),(R Z2909 u128 128),(R Z2909 u128 128)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4161,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1176,Z5294,Z1176,Z1176⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6210,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u121 Z2937 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z281,Z4393,Z281,Z281⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5414 u90 90),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u103 Z2435 103),(R Z6542 u94 94),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3211,(R (R Z7732 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4712,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u103 Z1803 103),Z5567,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2673,(R Z6871 u47 47),Z2673,Z2673⟩,Z3550⟩,⟨⟨(R u68 Z1006 68),Z5172,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2005 103),(R Z5825 u109 109),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z7245 u47 47),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4228,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1212,(R (R (R Z5319 u90 90) u91 91) u109 109),Z1212,Z1212⟩,⟨Z2224,Z6318,Z2224,Z2224⟩,⟨(R u121 Z2974 121),Z7557,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4491,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u62 Z1518 62),(R Z5451 u91 91),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2489,Z6634,Z2489,Z2489⟩,⟨Z3327,(R (R (R Z7790 u31 31) u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z845 65),(R Z5074 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),Z5675,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2703,(R Z6937 u31 31),Z2703,Z2703⟩,Z3595⟩,⟨⟨(R u117 Z1053 117),(R Z5194 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2026 103),Z5849,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2833 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4285 u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1250 57),(R (R Z5355 u90 90) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2264 u42 42),Z6382,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3028 121),Z7619,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4612,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5491 u91 91),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6694,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3382,(R (R Z7829 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z5097 u91 91),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5694,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2725 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3647⟩,⟨⟨Z1094,(R Z5217 u91 91),Z1094,Z1094⟩,⟨(R u103 Z2057 103),(R Z5990 u94 94),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2884 u64 64),(R Z7358 u94 94),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4344 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1394,(R (R Z5393 u90 90) u109 109),Z1394,Z1394⟩,⟨(R (R Z2318 u47 47) u61 61),Z6450,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R Z3099 u128 128),(R (R Z7672 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R (R Z651 u73 73) u79 79) u109 109),Z4656,(R (R (R Z651 u73 73) u79 79) u109 109),(R (R (R Z651 u73 73) u79 79) u109 109)⟩,⟨Z1744,Z5529,Z1744,Z1744⟩,⟨Z2634,(R (R Z6778 u64 64) u128 128),Z2634,Z2634⟩,Z3491⟩,⟨⟨(R Z968 u91 91),Z5134,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1949,Z5797,Z1949,Z1949⟩,⟨(R u117 Z2745 117),Z7198,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3729⟩,⟨⟨Z1132,Z5252,Z1132,Z1132⟩,⟨Z2083,Z6074,Z2083,Z2083⟩,⟨(R u57 Z2916 57),(R (R Z7422 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4172,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1180,Z5299,Z1180,Z1180⟩,⟨Z2191,Z6226,Z2191,Z2191⟩,⟨(R u121 Z2941 121),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z328 u79 79),Z4408,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5423 u91 91) u109 109),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2465,(R (R Z6558 u47 47) u94 94),Z2465,Z2465⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z7740 u31 31) u64 64) u94 94) u128 128),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z758,(R Z5057 u90 90),Z758,Z758⟩,⟨Z1818,Z5573,Z1818,Z1818⟩,⟨Z2678,(R (R Z6880 u64 64) u128 128),Z2678,Z2678⟩,Z3574⟩,⟨⟨(R u68 Z1013 68),Z5177,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2011 103),(R Z5831 u109 109),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2783 117),(R (R Z7254 u47 47) u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4240,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1219 96),(R (R Z5324 u90 90) u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2237,Z6334,Z2237,Z2237⟩,⟨(R u57 Z3000 57),(R (R Z7566 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4500,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1588 96),(R Z5475 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2502,(R (R Z6650 u64 64) u128 128),Z2502,Z2502⟩,⟨Z3351,(R (R (R Z7796 u31 31) u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z859,(R Z5081 u90 90),Z859,Z859⟩,⟨(R u68 Z1859 68),(R Z5680 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2707,(R (R Z6958 u64 64) u128 128),Z2707,Z2707⟩,Z3602⟩,⟨⟨(R u117 Z1062 117),(R Z5201 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,Z5859,Z2030,Z2030⟩,⟨(R u117 Z2843 117),(R Z7290 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3828⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),(R Z4296 u90 90),(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1289,(R Z5359 u90 90),Z1289,Z1289⟩,⟨(R u106 Z2270 106),(R (R Z6398 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3052,Z7628,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z551 4),(R Z4621 u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1692 65),(R Z5496 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,(R Z6702 u47 47),Z2582,Z2582⟩,⟨Z3422,(R Z7837 u47 47),Z3422,Z3422⟩⟩,⟨⟨Z922,Z5103,Z922,Z922⟩,⟨Z1928,Z5699,Z1928,Z1928⟩,⟨(R u53 Z2731 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3675⟩,⟨⟨Z1101,Z5223,Z1101,Z1101⟩,⟨(R u103 Z2061 103),Z6014,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2895,(R Z7364 u31 31),Z2895,Z2895⟩,Z3866⟩⟩,⟨⟨⟨Z228,(R Z4353 u91 91),Z228,Z228⟩,⟨Z1403,(R Z5398 u90 90),Z1403,Z1403⟩,⟨Z2348,Z6470,Z2348,Z2348⟩,⟨(R Z3103 u128 128),(R (R Z7684 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z4673,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R u106 Z1752 106),Z5553,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2649,(R Z6803 u47 47),Z2649,Z2649⟩,Z3503⟩,⟨⟨(R u4 Z976 4),Z5158,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1962,Z5807,Z1962,Z1962⟩,⟨(R u117 Z2750 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3735⟩,⟨⟨(R Z1153 u31 31),(R Z5277 u109 109),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6090 u47 47),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2921 57),(R Z7431 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4127 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1160,Z5284,Z1160,Z1160⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6174,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u121 Z2930 121),(R Z7453 u31 31),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4360 u91 91),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1419 u32 32),(R Z5404 u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2370 u14 14) u42 42),(R (R Z6490 u64 64) u128 128),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u62 Z3177 62),(R (R Z7702 u31 31) u47 47),(R u62 Z3177 62),(R u62 Z3177 62)⟩⟩,⟨⟨(R u78 Z693 78),Z4693,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1779,(R Z5559 u109 109),Z1779,Z1779⟩,⟨Z2663,(R (R Z6828 u64 64) u128 128),Z2663,Z2663⟩,Z3536⟩,⟨⟨(R u4 Z986 4),Z5164,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1970,(R Z5817 u109 109),Z1970,Z1970⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7224 u47 47),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,Z3746⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4189 u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1186,Z5306,Z1186,Z1186⟩,⟨(R Z2214 u47 47),Z6270,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2946,(R (R Z7521 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z341 4),Z4477,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1496 u94 94),(R Z5428 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6578 u31 31),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R Z3259 u128 128),(R (R Z7763 u47 47) u94 94),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u78 Z799 78),(R Z5065 u109 109),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1831 4),Z5580,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2693,Z6913,Z2693,Z2693⟩,Z3583⟩,⟨⟨(R u53 Z1027 53),Z5183,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2018 103),Z5839,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2806,(R Z7261 u31 31),Z2806,Z2806⟩,Z3794⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4257 u90 90),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u96 Z1226 96),(R Z5333 u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2242,(R (R Z6348 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u57 Z3011 57),(R (R Z7587 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z384,(R Z4592 u109 109),Z384,Z384⟩,⟨(R u96 Z1640 96),(R (R Z5481 u91 91) u109 109),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6666,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3359,(R (R Z7814 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z887,(R Z5087 u90 90),Z887,Z887⟩,⟨Z1871,(R Z5686 u109 109),Z1871,Z1871⟩,⟨Z2715,(R Z6997 u94 94),Z2715,Z2715⟩,Z3633⟩,⟨⟨Z1076,(R Z5207 u90 90),Z1076,Z1076⟩,⟨Z2046,Z5962,Z2046,Z2046⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7304 u47 47),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4312 u90 90),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1313 u10 10),(R Z5385 u90 90),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u106 Z2279 106),Z6422,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3074 u64 64),Z7641,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4632 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1724,(R Z5505 u91 91),Z1724,Z1724⟩,⟨Z2607,(R Z6722 u31 31),Z2607,Z2607⟩,⟨Z3462,(R Z7843 u47 47),Z3462,Z3462⟩⟩,⟨⟨Z938,Z5111,Z938,Z938⟩,⟨Z1937,(R Z5789 u109 109),Z1937,Z1937⟩,⟨(R u117 Z2738 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3716⟩,⟨⟨(R Z1124 u94 94),Z5230,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2067,Z6038,Z2067,Z2067⟩,⟨(R Z2906 u128 128),(R (R Z7391 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4157 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1165,(R Z5289 u109 109),Z1165,Z1165⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6190,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u121 Z2934 121),(R (R Z7467 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z270,Z4387,Z270,Z270⟩,⟨Z1447,(R Z5409 u90 90),Z1447,Z1447⟩,⟨(R u106 (R u78 Z2392 78) 106),(R (R Z6530 u64 64) u128 128),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7727 u47 47),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z4708,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u103 Z1792 103),(R Z5563 u109 109),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2668,(R Z6860 u47 47),Z2668,Z2668⟩,Z3546⟩,⟨⟨(R u68 Z999 68),(R Z5168 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1974,(R Z5822 u109 109),Z1974,Z1974⟩,⟨(R u53 Z2759 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4208,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1207 u32 32),(R (R Z5313 u90 90) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2221,Z6302,Z2221,Z2221⟩,⟨(R u62 (R u57 Z2951 57) 62),(R (R Z7536 u31 31) u47 47),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u4 Z351 4),Z4485,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1505,(R Z5447 u91 91),Z1505,Z1505⟩,⟨Z2484,Z6606,Z2484,Z2484⟩,⟨Z3317,(R (R (R Z7775 u31 31) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),Z5070,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R Z5672 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2699,Z6928,Z2699,Z2699⟩,Z3591⟩,⟨⟨(R u53 Z1039 53),Z5189,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2023 103),Z5844,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2817 53),(R Z7275 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3805⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4281 u90 90) u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1239 57),(R Z5337 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2252,(R Z6362 u94 94),Z2252,Z2252⟩,⟨(R u57 Z3015 57),(R (R Z7602 u31 31) u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z499 15),Z4608,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z5487 u91 91) u109 109),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6682,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3376,(R (R Z7826 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z903,(R (R Z5094 u91 91) u109 109),Z903,Z903⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5690,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2721 53),(R Z7005 u31 31),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3642⟩,⟨⟨Z1088,(R (R Z5214 u91 91) u109 109),Z1088,Z1088⟩,⟨(R Z2053 u39 39),Z5978,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2880 u64 64),(R (R Z7342 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4324 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1364 u31 31),(R (R Z5390 u90 90) u109 109),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2293 u76 76),Z6442,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3088,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z614 15),Z4649,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1738 u42 42),Z5526,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2611,(R (R Z6763 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3471,(R (R (R Z7850 u47 47) u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R Z964 u91 91),(R Z5130 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1946,(R Z5793 u109 109),Z1946,Z1946⟩,⟨(R u117 Z2742 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3722⟩,⟨⟨(R Z1128 u94 94),Z5249,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2073,Z6054,Z2073,Z2073⟩,⟨(R Z2910 u128 128),(R (R (R Z7396 u47 47) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4164,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1177,Z5295,Z1177,Z1177⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6214,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u121 Z2938 121),(R Z7483 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z289 15),Z4396,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5416 u90 90),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u103 Z2444 103),(R Z6546 u94 94),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7736 u31 31) u94 94),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4720,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1805,Z5568,Z1805,Z1805⟩,⟨Z2674,(R (R Z6873 u64 64) u128 128),Z2674,Z2674⟩,Z3563⟩,⟨⟨(R u68 Z1008 68),Z5173,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2007 103),(R Z5827 u109 109),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2763 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4232,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1213 96),(R (R Z5320 u90 90) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2232,Z6322,Z2232,Z2232⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7560 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4492,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5453 u91 91),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2495,Z6638,Z2495,Z2495⟩,⟨Z3331,(R (R Z7791 u31 31) u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z849 65),(R Z5076 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),Z5676,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2704,Z6942,Z2704,Z2704⟩,Z3596⟩,⟨⟨(R u117 Z1056 117),(R Z5196 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2027 103),Z5851,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2834 117),(R Z7287 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4288 u90 90),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1251 57),(R Z5356 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2266 u42 42),Z6386,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3036 121),(R (R Z7622 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z517,Z4617,Z517,Z517⟩,⟨Z1659,(R Z5493 u91 91),Z1659,Z1659⟩,⟨Z2560,(R (R Z6697 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3384,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z5098 u91 91),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5695,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2726 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3649⟩,⟨⟨Z1098,(R Z5218 u91 91),Z1098,Z1098⟩,⟨(R u103 Z2058 103),Z6002,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2885 u64 64),(R (R Z7359 u47 47) u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4348 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1396,(R (R Z5394 u90 90) u109 109),Z1396,Z1396⟩,⟨(R (R Z2319 u47 47) u61 61),(R Z6454 u94 94),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨(R Z3100 u128 128),(R (R Z7677 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z4660,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R u106 Z1746 106),Z5531,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2635,(R Z6784 u31 31),Z2635,Z2635⟩,Z3493⟩,⟨⟨(R Z969 u91 91),Z5135,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1950,Z5798,Z1950,Z1950⟩,⟨(R u117 Z2747 117),(R Z7199 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3730⟩,⟨⟨Z1135,Z5254,Z1135,Z1135⟩,⟨(R u57 Z2095 57),Z6078,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),Z7423,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4180,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,Z5300,Z1181,Z1181⟩,⟨Z2198,(R (R Z6230 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u121 Z2942 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z334,Z4412,Z334,Z334⟩,⟨Z1484,(R Z5424 u91 91),Z1484,Z1484⟩,⟨Z2467,(R Z6562 u94 94),Z2467,Z2467⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z7747 u64 64) u94 94) u128 128),(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨(R u15 Z765 15),(R Z5058 u91 91),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1822 4),Z5574,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2680,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2680,Z2680⟩,Z3575⟩,⟨⟨(R u68 Z1015 68),Z5178,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2012 103),(R Z5832 u109 109),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2785 117),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4244,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1221,(R (R Z5326 u90 90) u91 91),Z1221,Z1221⟩,⟨Z2238,(R Z6338 u47 47),Z2238,Z2238⟩,⟨(R u57 Z3001 57),Z7576,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4501,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1594,(R Z5476 u91 91),Z1594,Z1594⟩,⟨(R Z2503 u128 128),(R (R Z6652 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3352,(R (R Z7802 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z864,(R Z5082 u90 90),Z864,Z864⟩,⟨(R u68 Z1860 68),(R Z5681 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2709,(R (R Z6970 u64 64) u128 128),Z2709,Z2709⟩,Z3603⟩,⟨⟨(R u117 Z1064 117),(R Z5202 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2041,Z5863,Z2041,Z2041⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3829⟩⟩,⟨⟨⟨Z175,(R Z4300 u90 90),Z175,Z175⟩,⟨Z1299,(R Z5360 u90 90),Z1299,Z1299⟩,⟨(R u106 Z2271 106),Z6402,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3061,(R (R Z7629 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u4 Z554 4),(R Z4623 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1698 65),(R Z5498 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2585,Z2585⟩,⟨Z3424,Z7838,Z3424,Z3424⟩⟩,⟨⟨Z924,Z5106,Z924,Z924⟩,⟨Z1929,Z5701,Z1929,Z1929⟩,⟨(R u53 Z2732 53),(R Z7031 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3690⟩,⟨⟨Z1103,Z5226,Z1103,Z1103⟩,⟨(R u103 Z2062 103),(R Z6018 u47 47),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2897,(R Z7366 u31 31),Z2897,Z2897⟩,Z3868⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z4355 u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1404,(R Z5399 u90 90),Z1404,Z1404⟩,⟨Z2350,Z6474,Z2350,Z2350⟩,⟨(R Z3104 u128 128),(R (R (R Z7686 u47 47) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),Z4676,(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨(R u106 Z1755 106),Z5554,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2659,(R (R Z6805 u64 64) u128 128),Z2659,Z2659⟩,Z3505⟩,⟨⟨(R u4 Z978 4),Z5159,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1963,Z5808,Z1963,Z1963⟩,⟨(R u117 Z2751 117),Z7215,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3737⟩,⟨⟨(R Z1154 u31 31),Z5278,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6094,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2922 57),(R (R Z7433 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z3942 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4128 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1161,(R Z5285 u109 109),Z1161,Z1161⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6178,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u121 Z2931 121),(R Z7455 u31 31),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4368 u91 91),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1420 u32 32),(R Z5405 u90 90),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2385 106),(R (R Z6492 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u62 Z3178 62),(R (R (R Z7704 u31 31) u64 64) u128 128),(R u62 Z3178 62),(R u62 Z3178 62)⟩⟩,⟨⟨(R u78 (R u74 Z696 74) 78),Z4696,(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,⟨(R Z1787 u39 39),(R Z5560 u109 109),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2665,(R (R Z6845 u47 47) u94 94),Z2665,Z2665⟩,Z3538⟩,⟨⟨(R u4 Z987 4),(R Z5165 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1971,(R Z5818 u109 109),Z1971,Z1971⟩,⟨(R u53 Z2756 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4192 u90 90),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1189,Z5307,Z1189,Z1189⟩,⟨(R Z2215 u47 47),(R (R Z6292 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u62 (R u57 Z2947 57) 62),(R (R Z7522 u31 31) u94 94),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u4 Z345 4),Z4479,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1497 u94 94),(R Z5430 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z6590 u31 31) u47 47),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R Z3260 u128 128),(R (R (R Z7765 u64 64) u94 94) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5066,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u4 Z1833 4),Z5581,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2694,(R Z6914 u47 47),Z2694,Z2694⟩,Z3585⟩,⟨⟨(R u53 Z1032 53),Z5184,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2020 103),Z5840,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2807 53),(R (R Z7262 u31 31) u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4259 u90 90),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u96 Z1228 96),(R Z5334 u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2247,Z6350,Z2247,Z2247⟩,⟨(R u57 Z3012 57),(R (R Z7588 u31 31) u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4596,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1649 96),(R (R Z5482 u91 91) u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6670 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3372,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z888,(R Z5088 u91 91),Z888,Z888⟩,⟨(R u53 Z1879 53),Z5687,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2716,(R (R Z6998 u47 47) u94 94),Z2716,Z2716⟩,Z3635⟩,⟨⟨Z1079,(R Z5208 u91 91),Z1079,Z1079⟩,⟨Z2047,Z5966,Z2047,Z2047⟩,⟨Z2859,(R (R Z7306 u64 64) u128 128),Z2859,Z2859⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4313 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1343,(R Z5386 u90 90),Z1343,Z1343⟩,⟨(R u106 Z2280 106),Z6426,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3075 u64 64),(R (R Z7642 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z599,(R Z4636 u109 109),Z599,Z599⟩,⟨(R Z1734 u42 42),Z5523,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2608,(R (R Z6730 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3465,(R (R Z7845 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z940,Z5112,Z940,Z940⟩,⟨Z1939,(R Z5790 u109 109),Z1939,Z1939⟩,⟨(R u117 Z2739 117),(R Z7179 u31 31),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3718⟩,⟨⟨Z1125,Z5231,Z1125,Z1125⟩,⟨Z2070,Z6042,Z2070,Z2070⟩,⟨(R Z2907 u128 128),(R Z7392 u47 47),(R Z2907 u128 128),(R Z2907 u128 128)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4159 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1169,(R Z5291 u109 109),Z1169,Z1169⟩,⟨(R u106 (R u74 Z2178 74) 106),(R Z6194 u94 94),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u121 Z2935 121),(R (R Z7473 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z274 78),Z4388,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1452,(R Z5411 u90 90),Z1452,Z1452⟩,⟨(R u103 Z2432 103),(R (R Z6532 u64 64) u128 128),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7729 u64 64) u128 128),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4709,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u103 Z1796 103),(R Z5565 u109 109),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2671,(R (R Z6862 u64 64) u128 128),Z2671,Z2671⟩,Z3547⟩,⟨⟨(R u68 Z1002 68),(R Z5169 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1975,(R Z5823 u109 109),Z1975,Z1975⟩,⟨(R u53 Z2760 53),Z7243,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4220,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1208 u32 32),(R (R Z5315 u90 90) u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2222,Z6306,Z2222,Z2222⟩,⟨(R u62 (R u57 Z2953 57) 62),(R (R (R Z7538 u31 31) u64 64) u128 128),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u4 Z352 4),Z4488,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u62 Z1507 62),(R Z5448 u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2485,Z6622,Z2485,Z2485⟩,⟨Z3319,(R (R (R Z7781 u31 31) u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z840 65),Z5072,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),Z5673,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2700,(R Z6929 u47 47),Z2700,Z2700⟩,Z3593⟩,⟨⟨(R u53 Z1041 53),Z5191,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2024 103),Z5846,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2819 53),(R (R Z7277 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4283 u90 90) u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1242 57),(R Z5339 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,Z6374,Z2259,Z2259⟩,⟨(R u121 Z3026 121),(R (R (R Z7604 u31 31) u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4609,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5488 u91 91),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6686 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3378,(R Z7827 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R Z5095 u91 91),(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨(R u117 Z1903 117),Z5692,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),(R (R Z7006 u31 31) u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3644⟩,⟨⟨Z1090,(R Z5215 u91 91),Z1090,Z1090⟩,⟨(R Z2055 u39 39),Z5982,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2881 u64 64),Z7349,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4336 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1366 u31 31),(R (R Z5391 u90 90) u109 109),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2304,(R (R Z6446 u64 64) u128 128),Z2304,Z2304⟩,⟨Z3093,(R (R (R Z7659 u31 31) u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z615 15),Z4652,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1741,Z5527,Z1741,Z1741⟩,⟨Z2613,(R Z6770 u31 31),Z2613,Z2613⟩,⟨Z3472,(R (R Z7851 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨Z966,Z5131,Z966,Z966⟩,⟨Z1947,(R Z5795 u109 109),Z1947,Z1947⟩,⟨(R u117 Z2743 117),Z7190,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3726⟩,⟨⟨Z1129,(R Z5250 u109 109),Z1129,Z1129⟩,⟨Z2076,Z6058,Z2076,Z2076⟩,⟨(R Z2911 u128 128),(R (R Z7397 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4168,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1178,Z5297,Z1178,Z1178⟩,⟨(R u106 Z2183 106),Z6218,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2939 121),(R (R Z7485 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z304 u39 39),Z4400,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5419 u91 91),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z6550 u94 94),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R Z7737 u31 31) u94 94),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4727,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u103 Z1808 103),Z5569,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2675,(R (R Z6877 u64 64) u128 128),Z2675,Z2675⟩,Z3566⟩,⟨⟨(R u68 Z1010 68),Z5174,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2008 103),(R Z5828 u109 109),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2780 117),(R (R Z7248 u31 31) u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4233,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1216 96),(R (R Z5321 u90 90) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2233,Z6326,Z2233,Z2233⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7563 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4493,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1581 96),(R (R Z5473 u91 91) u109 109),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2498,(R Z6642 u47 47),Z2498,Z2498⟩,⟨Z3337,(R (R (R Z7793 u31 31) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z851 65),(R Z5079 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1854 68),Z5677,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2705,(R Z6943 u47 47),Z2705,Z2705⟩,Z3599⟩,⟨⟨(R u117 Z1058 117),(R Z5199 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2028 103),Z5856,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7288,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4292 u90 90),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1279 121),(R Z5357 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2268 u42 42),(R Z6390 u47 47),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3037 121),(R (R Z7626 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),Z4619,(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91)⟩,⟨(R u1 Z1663 1),(R Z5494 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R (R Z6698 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3385,(R (R Z7832 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R (R Z916 u66 66) u90 90),(R Z5099 u91 91),(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨Z1924,Z5697,Z1924,Z1924⟩,⟨(R u53 Z2728 53),Z7023,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3651⟩,⟨⟨Z1099,(R Z5219 u91 91),Z1099,Z1099⟩,⟨(R u103 Z2059 103),Z6006,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2891,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2891,Z2891⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4349 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1397,(R (R Z5396 u90 90) u109 109),Z1397,Z1397⟩,⟨(R Z2320 u61 61),(R Z6458 u31 31),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3101 u128 128),(R (R Z7681 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u78 Z680 78),Z4664,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u106 Z1749 106),(R Z5551 u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2639,(R Z6790 u47 47),Z2639,Z2639⟩,Z3495⟩,⟨⟨Z970,Z5137,Z970,Z970⟩,⟨Z1954,Z5801,Z1954,Z1954⟩,⟨(R u117 Z2748 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3732⟩,⟨⟨Z1141,Z5255,Z1141,Z1141⟩,⟨(R u57 Z2100 57),Z6082,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2918 57),(R Z7424 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4185,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,Z5302,Z1182,Z1182⟩,⟨Z2204,(R (R Z6232 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u121 Z2943 121),(R (R Z7500 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4417,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1485,(R Z5425 u91 91),Z1485,Z1485⟩,⟨Z2469,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2469,Z2469⟩,⟨Z3256,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R u15 Z767 15),Z5059,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1825 4),Z5576,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2683,(R (R Z6883 u64 64) u128 128),Z2683,Z2683⟩,Z3577⟩,⟨⟨(R u68 Z1016 68),Z5179,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2013 103),(R Z5834 u109 109),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2786 117),(R Z7257 u31 31),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4251,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u96 Z1222 96),(R Z5328 u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2239,Z6342,Z2239,Z2239⟩,⟨(R u57 Z3002 57),(R (R Z7577 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4503,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5477 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R Z2504 u128 128),Z6654,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3353,(R Z7805 u47 47),Z3353,Z3353⟩⟩,⟨⟨Z875,(R Z5083 u90 90),Z875,Z875⟩,⟨(R u68 Z1862 68),(R Z5682 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2710,(R (R Z6981 u64 64) u128 128),Z2710,Z2710⟩,Z3613⟩,⟨⟨(R u117 Z1067 117),(R Z5203 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2042,Z5865,Z2042,Z2042⟩,⟨(R u117 Z2845 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4304 u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1310,(R Z5362 u90 90),Z1310,Z1310⟩,⟨Z2273,Z6406,Z2273,Z2273⟩,⟨Z3068,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u4 Z555 4),(R Z4624 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1700 65),(R Z5499 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2598,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2598,Z2598⟩,⟨Z3425,(R (R Z7839 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z926,(R Z5107 u109 109),Z926,Z926⟩,⟨Z1931,Z5702,Z1931,Z1931⟩,⟨(R u53 Z2735 53),Z7032,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3691⟩,⟨⟨Z1114,(R Z5227 u109 109),Z1114,Z1114⟩,⟨(R u103 Z2064 103),Z6022,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2898,(R (R Z7367 u31 31) u47 47),Z2898,Z2898⟩,Z3873⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z4356 u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1409,(R Z5400 u90 90),Z1409,Z1409⟩,⟨(R u62 Z2351 62),Z6478,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7687 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4680,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1761 u66 66),Z5555,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2660,(R Z6809 u31 31),Z2660,Z2660⟩,Z3530⟩,⟨⟨(R u4 Z980 4),Z5160,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1964,Z5811,Z1964,Z1964⟩,⟨(R u117 Z2752 117),Z7216,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3738⟩,⟨⟨(R Z1155 u31 31),Z5280,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u121 Z2123 121),(R (R Z6098 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),(R (R Z7443 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4144,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1162,(R Z5286 u109 109),Z1162,Z1162⟩,⟨(R u106 Z2173 106),Z6182,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2932 121),(R (R Z7458 u31 31) u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z268 78),Z4376,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1438 96),(R Z5407 u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 (R u78 Z2387 78) 106),(R Z6498 u31 31),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7717 u64 64) u128 128),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4700,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1788 u39 39),(R Z5561 u109 109),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2666,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2666,Z2666⟩,Z3539⟩,⟨⟨(R u4 Z989 4),(R Z5166 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1972,(R Z5819 u109 109),Z1972,Z1972⟩,⟨(R u53 Z2757 53),(R Z7235 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4196 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1192,Z5309,Z1192,Z1192⟩,⟨Z2216,Z6294,Z2216,Z2216⟩,⟨(R u57 Z2948 57),(R (R Z7528 u47 47) u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4480,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1498 u94 94),(R Z5445 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R (R Z6597 u31 31) u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R Z3261 u128 128),(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z5067,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1834 4),Z5583,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2697,(R (R Z6916 u64 64) u128 128),Z2697,Z2697⟩,Z3586⟩,⟨⟨(R u53 Z1036 53),Z5186,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z2021 103),Z5842,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2808 53),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4265 u90 90),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1231,(R Z5335 u90 90),Z1231,Z1231⟩,⟨Z2248,Z6354,Z2248,Z2248⟩,⟨(R u57 Z3013 57),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4600,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5484 u91 91) u109 109),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6674,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3373,Z7819,Z3373,Z3373⟩⟩,⟨⟨Z890,(R Z5090 u91 91),Z890,Z890⟩,⟨(R u53 Z1888 53),Z5688,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2717,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2717,Z2717⟩,Z3639⟩,⟨⟨Z1081,(R Z5210 u91 91),Z1081,Z1081⟩,⟨(R Z2051 u39 39),Z5970,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2866,(R (R Z7319 u64 64) u128 128),Z2866,Z2866⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4315 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1349,(R Z5387 u90 90),Z1349,Z1349⟩,⟨(R u106 Z2282 106),Z6430,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3086,(R Z7648 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z611 15),(R Z4640 u109 109),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1735,(R Z5524 u109 109),Z1735,Z1735⟩,⟨Z2609,(R Z6755 u31 31),Z2609,Z2609⟩,⟨Z3467,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z941,Z5114,Z941,Z941⟩,⟨Z1942,(R Z5791 u109 109),Z1942,Z1942⟩,⟨(R u117 Z2740 117),Z7184,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3719⟩,⟨⟨(R Z1126 u94 94),Z5232,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2071,Z6046,Z2071,Z2071⟩,⟨Z2908,(R (R Z7394 u64 64) u128 128),Z2908,Z2908⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4160 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1172,Z5292,Z1172,Z1172⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6206,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u121 Z2936 121),(R (R Z7478 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z277 u66 66),(R Z4392 u109 109),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1455,(R Z5412 u90 90),Z1455,Z1455⟩,⟨Z2433,(R Z6538 u94 94),Z2433,Z2433⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u15 Z716 15),Z4711,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u103 Z1802 103),Z5566,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2672,(R (R Z6868 u64 64) u128 128),Z2672,Z2672⟩,Z3548⟩,⟨⟨(R u68 Z1004 68),(R Z5171 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1976,(R Z5824 u109 109),Z1976,Z1976⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7244,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4224 u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1210 96),(R (R Z5318 u90 90) u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2223,(R Z6310 u94 94),Z2223,Z2223⟩,⟨(R u57 Z2955 57),Z7548,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4489,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u62 Z1509 62),(R Z5450 u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2487,(R (R Z6626 u64 64) u128 128),Z2487,Z2487⟩,⟨Z3325,(R (R (R Z7786 u31 31) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5073 u90 90) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),Z5674,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2701,(R (R Z6931 u64 64) u128 128),Z2701,Z2701⟩,Z3594⟩,⟨⟨(R u53 Z1043 53),(R (R Z5193 u90 90) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2025 103),Z5847,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2821 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4284 u90 90) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1248 57),(R Z5354 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2261,Z6378,Z2261,Z2261⟩,⟨(R u121 Z3027 121),(R (R Z7617 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z506 15),Z4611,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5490 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6688 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3380,Z7828,Z3380,Z3380⟩⟩,⟨⟨(R Z913 u66 66),(R Z5096 u91 91),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u117 Z1907 117),Z5693,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3645⟩,⟨⟨Z1093,(R Z5216 u91 91),Z1093,Z1093⟩,⟨Z2056,Z5986,Z2056,Z2056⟩,⟨(R Z2883 u64 64),(R (R Z7352 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4340 u91 91) u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1367 u31 31),(R (R Z5392 u90 90) u109 109),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R Z2316 u47 47) u61 61),(R (R Z6448 u64 64) u128 128),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3098,(R (R Z7666 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z633 78),Z4653,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u106 Z1743 106),Z5528,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2623,(R Z6776 u47 47),Z2623,Z2623⟩,⟨Z3489,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R Z967 u91 91),Z5132,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1948,Z5796,Z1948,Z1948⟩,⟨(R u117 Z2744 117),(R Z7193 u31 31),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3727⟩,⟨⟨Z1130,Z5251,Z1130,Z1130⟩,⟨Z2082,(R Z6062 u94 94),Z2082,Z2082⟩,⟨(R u57 Z2914 57),(R (R Z7410 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4169,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1179,Z5298,Z1179,Z1179⟩,⟨Z2189,(R Z6222 u47 47),Z2189,Z2189⟩,⟨(R u121 Z2940 121),(R Z7486 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u103 Z317 103),Z4404,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R Z1472 u61 61),(R Z5422 u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2454,(R Z6554 u94 94),Z2454,Z2454⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R Z7738 u31 31) u47 47) u94 94),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z4728,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨Z1815,Z5571,Z1815,Z1815⟩,⟨Z2677,(R Z6878 u47 47),Z2677,Z2677⟩,Z3572⟩,⟨⟨(R u68 Z1012 68),Z5175,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2010 103),(R Z5829 u109 109),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2782 117),(R Z7253 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4236,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1217 96),(R (R Z5323 u90 90) u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2236,Z6330,Z2236,Z2236⟩,⟨Z2999,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z367 68),Z4496,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1583 96),(R Z5474 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2501 u128 128),Z6646,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3341,(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5080 u90 90) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1857 68),Z5679,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2706,(R (R Z6945 u64 64) u128 128),Z2706,Z2706⟩,Z3601⟩,⟨⟨(R u117 Z1059 117),(R (R Z5200 u90 90) u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2029 103),Z5857,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2836 117),(R (R Z7289 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4293 u90 90),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R Z5358 u90 90),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨(R u106 Z2269 106),Z6394,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3039 121),(R Z7627 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),Z4620,(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R u65 Z1689 65),(R Z5495 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,(R (R Z6700 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3388,(R (R Z7836 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨Z917,(R Z5101 u91 91),Z917,Z917⟩,⟨Z1926,Z5698,Z1926,Z1926⟩,⟨(R u53 Z2729 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3671⟩,⟨⟨Z1100,(R Z5221 u91 91),Z1100,Z1100⟩,⟨(R u103 Z2060 103),Z6010,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2892,(R Z7362 u31 31),Z2892,Z2892⟩,Z3864⟩⟩,⟨⟨⟨Z225,(R Z4352 u91 91),Z225,Z225⟩,⟨Z1398,(R Z5397 u90 90),Z1398,Z1398⟩,⟨(R (R Z2321 u47 47) u61 61),Z6466,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3102,(R Z7682 u47 47),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z682 78),Z4672,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1750,Z5552,Z1750,Z1750⟩,⟨Z2646,(R (R Z6792 u64 64) u128 128),Z2646,Z2646⟩,Z3501⟩,⟨⟨(R u4 Z973 4),(R Z5157 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1959,Z5802,Z1959,Z1959⟩,⟨(R u117 Z2749 117),Z7211,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3733⟩,⟨⟨(R Z1151 u31 31),Z5257,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u57 Z2102 57),Z6086,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2920 57),(R Z7425 u31 31),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4187,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1183,Z5303,Z1183,Z1183⟩,⟨(R Z2210 u47 47),Z6234,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2944 121),(R Z7509 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4419,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1487,(R Z5426 u91 91),Z1487,Z1487⟩,⟨Z2472,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2472,Z2472⟩,⟨Z3257,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5061,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1827 4),Z5577,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2684,(R Z6908 u31 31),Z2684,Z2684⟩,Z3579⟩,⟨⟨Z1018,Z5180,Z1018,Z1018⟩,⟨(R u103 Z2014 103),(R Z5836 u109 109),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2789 117),(R Z7259 u31 31),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4252,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u96 Z1223 96),(R Z5331 u90 90),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2240,(R (R Z6345 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u57 Z3003 57),Z7581,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4504,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1637 96),(R Z5478 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2505 u128 128),Z6658,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3355,(R (R Z7807 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z882,(R Z5084 u90 90),Z882,Z882⟩,⟨(R u68 Z1863 68),(R Z5683 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2713,Z6988,Z2713,Z2713⟩,Z3620⟩,⟨⟨(R u117 Z1069 117),(R Z5204 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2044,Z5870,Z2044,Z2044⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7298 u31 31),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4309 u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1311 u10 10),(R (R Z5382 u90 90) u109 109),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2274,(R Z6410 u94 94),Z2274,Z2274⟩,⟨Z3072,(R (R Z7632 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z563 4),(R Z4628 u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1706,(R Z5500 u91 91),Z1706,Z1706⟩,⟨Z2599,(R (R Z6710 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3427,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨Z930,Z5108,Z930,Z930⟩,⟨Z1933,Z5704,Z1933,Z1933⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7033 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3692⟩,⟨⟨Z1115,Z5228,Z1115,Z1115⟩,⟨(R u103 Z2065 103),(R (R Z6026 u64 64) u128 128),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2901,(R (R (R Z7369 u31 31) u64 64) u128 128),Z2901,Z2901⟩,Z3874⟩⟩,⟨⟨⟨(R Z253 u14 14),(R Z4357 u91 91),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1410,(R Z5402 u90 90),Z1410,Z1410⟩,⟨(R u62 Z2356 62),(R Z6482 u47 47),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7695 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z4684,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1765,Z5556,Z1765,Z1765⟩,⟨Z2661,(R (R Z6817 u64 64) u128 128),Z2661,Z2661⟩,Z3531⟩,⟨⟨(R u4 Z982 4),Z5161,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1965,Z5813,Z1965,Z1965⟩,⟨Z2753,(R Z7218 u31 31),Z2753,Z2753⟩,Z3739⟩,⟨⟨Z1156,Z5281,Z1156,Z1156⟩,⟨(R u106 Z2164 106),(R (R Z6100 u64 64) u128 128),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2928 57),(R (R Z7450 u47 47) u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3970⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35281 ok35281)
