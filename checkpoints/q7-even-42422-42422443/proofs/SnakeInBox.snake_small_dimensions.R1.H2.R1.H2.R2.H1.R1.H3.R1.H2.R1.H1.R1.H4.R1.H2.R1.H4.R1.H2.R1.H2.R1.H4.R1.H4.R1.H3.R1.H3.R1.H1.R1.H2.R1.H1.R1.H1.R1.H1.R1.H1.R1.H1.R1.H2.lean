import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s15662 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 675616914080448524) (lf 155659) (lf 155659)) (lf 1126002723126591642) (lf 66528037642341) (lf 3424633)) (node (node (lf 11879456909) (lf 11007066148) (lf 11879456909) (lf 11879456909)) (lf 13758980291) (lf 8523735087) (lf 123156980039726)) (node (node (lf 18144022421519) (lf 972878680487821344) (lf 18144022421519) (lf 18144022421519)) (lf 132506252353741) (lf 17114783975) (lf 113263388508236)) (node (lf 385067) (lf 138553499295948) (lf 3506477) (lf 15234924576))) (node (node (node (lf 1384601) (lf 81373390176270) (lf 1384601) (lf 1384601)) (lf 13624729795) (lf 9150634525732254580904) (lf 3473791)) (node (node (lf 10201768082) (lf 120960238911568) (lf 10201768082) (lf 10201768082)) (lf 130306960629957) (lf 13577312605488510992432) (lf 117660227125306)) (node (node (lf 6509830175) (lf 91270471270436) (lf 6509830175) (lf 6509830175)) (lf 22817685572) (lf 1040507) (lf 136353267253326)) (node (lf 34637904994319) (lf 1008928926440472734) (lf 3522875) (lf 936833391532834842))) (node (node (node (lf 139277) (lf 936826793187606542) (lf 139277) (lf 139277)) (lf 127008023060679) (lf 1958115) (lf 138549069316126)) (node (node (lf 3825410071) (lf 10066591766) (lf 3825410071) (lf 3825410071)) (lf 122609573945487) (lf 974899) (lf 126458199326806)) (node (node (lf 125355601207458) (lf 1802428) (lf 125355601207458) (lf 125355601207458)) (lf 118211661586583) (lf 1720444884832141374) (lf 131956831289446)) (node (lf 7583703057) (lf 123709958062288) (lf 3490133) (lf 15235153968))) (node (node (node (lf 927837191354318991) (lf 127552879132686) (lf 927837191354318991) (lf 927837191354318991)) (lf 5973352521) (lf 893005) (lf 131951999451166)) (node (node (lf 102815008776339) (lf 12617728026) (lf 102815008776339) (lf 102815008776339)) (lf 62128917192781) (lf 1728691) (lf 139654620758136)) (node (node (lf 3288670245) (lf 15571075176) (lf 3288670245) (lf 3288670245)) (lf 8120901657) (lf 3326217) (lf 1022407284762116108)) (node (lf 20669939748) (lf 9003074085041039229092) (lf 3457383) (lf 14496325720)))) (node (node (node (node (lf 1204363) (lf 9395503116) (lf 1204363) (lf 1204363)) (lf 69823216705583) (lf 136904835916005) (lf 3219847)) (node (node (lf 1204243) (lf 891809493175287856) (lf 1204243) (lf 1204243)) (lf 1679437) (lf 16175194319) (lf 138550143057966)) (node (node (lf 34636696870935) (lf 1540128) (lf 34636696870935) (lf 34636696870935)) (lf 132506252353681) (lf 66527500640313) (lf 117661435084876)) (node (lf 12550791339) (lf 16913244364) (lf 3424565) (lf 124807858520134))) (node (node (node (lf 1812062219) (lf 9933275150) (lf 1812062219) (lf 1812062219)) (lf 11953940561512800755778) (lf 893027) (lf 95668115193886)) (node (node (lf 10256777031044749778962) (lf 14899970196) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 8117504253868195217548) (lf 132507191877809) (lf 139650460008506)) (node (node (lf 11208532131) (lf 11140579366) (lf 11208532131) (lf 11208532131)) (lf 12618104419557713788998) (lf 2056379) (lf 9150621001731984375886)) (node (lf 97318524477583) (lf 1144036915261587614) (lf 3195205) (lf 124809334964250))) (node (node (node (lf 13691363466) (lf 91268994875406) (lf 13691363466) (lf 13691363466)) (lf 127008023109831) (lf 1859755) (lf 112160789856286)) (node (node (lf 5973155865) (lf 114359276273686) (lf 5973155865) (lf 5973155865)) (lf 122609439694991) (lf 13651140118577370775602) (lf 1884262)) (node (node (lf 127004935774371) (lf 1818686) (lf 127004935774371) (lf 127004935774371)) (lf 135804116066455) (lf 140204511707358) (lf 138554572243056)) (node (lf 16174686383) (lf 811075) (lf 3277145) (lf 2056380))) (node (node (node (lf 2214731791) (lf 122055858225174) (lf 2214731791) (lf 2214731791)) (lf 14027399367) (lf 16980484325) (lf 8412724190796216795166)) (node (node (lf 102265185853586) (lf 114359544709146) (lf 102265185853586) (lf 102265185853586)) (lf 101553901283135817486237712) (lf 16980549861) (lf 9150503897146556252218)) (node (lf 7046832169) (lf 123709622509721) (lf 3227927) (lf 1022425976460066828)) (node (lf 16711622809) (lf 108203214782563847118798918) (lf 3285391) (lf 1859806)))) (node (node (node (node (lf 1597587) (lf 9395748876) (lf 1597587) (lf 1597587)) (lf 12685090993) (lf 136904835915945) (lf 3441021)) (node (node (lf 12013707411) (lf 12617678910) (lf 12013707411) (lf 12013707411)) (lf 121510062301387) (lf 16040911023) (lf 9371873826633658515502)) (node (node (lf 122606218076311) (lf 13153894432) (lf 122606218076311) (lf 122606218076311)) (lf 8855446076609906966672) (lf 136904835801273) (lf 138552156323916)) (node (lf 837765199679471754) (lf 123710025162911) (lf 3178809) (lf 14899380323))) (node (node (node (lf 13624254603) (lf 675618013592076302) (lf 13624254603) (lf 13624254603)) (lf 1026932878649893058) (lf 811051) (lf 9297942726354516951070)) (node (node (lf 118208171532435) (lf 846761402407534614) (lf 118208171532435) (lf 118208171532435)) (lf 8707854109071898083468) (lf 1085498367919587536) (lf 117661569302606)) (node (node (lf 12013854883) (lf 11811668016) (lf 12013854883) (lf 12013854883)) (lf 122610110881991) (lf 208915598884972) (lf 139652339056726)) (node (lf 1071953480082866342) (lf 193520556769312) (lf 3457357) (lf 15235514400))) (node (node (node (lf 96217938927759) (lf 122058408312846) (lf 96217938927759) (lf 96217938927759)) (lf 1035945575865450695) (lf 8389533805) (lf 8486430102297896402974)) (node (node (lf 12416393365) (lf 127553416003606) (lf 12416393365) (lf 12416393365)) (lf 8191291231262545068174) (lf 2007219) (lf 2080894)) (node (node (lf 126455112851618) (lf 14899789894) (lf 126455112851618) (lf 126455112851618)) (lf 9076770979996205891734) (lf 3449251) (lf 139654889193596)) (node (lf 1466419) (lf 1859747) (lf 3473761) (lf 15235334214))) (node (node (node (lf 3288473613) (lf 84672327958554) (lf 3288473613) (lf 3288473613)) (lf 14564270277) (lf 1957999) (lf 8855464062964560855070)) (node (node (lf 19059179546) (lf 127553684439066) (lf 19059179546) (lf 19059179546)) (lf 114912858316945) (lf 8121147495) (lf 9150548933142830039098)) (node (lf 12416524455) (lf 136904298930329) (lf 3375389) (lf 124809469067276)) (node (lf 11585104751532957843482) (lf 9076870068535266394278) (lf 3482023) (lf 7674485122781442850828)))) (node (node (node (node (lf 1188989886728962064) (lf 14765096972) (lf 1188989886728962064) (lf 1188989886728962064)) (lf 1507504) (lf 136905372803241) (lf 3359103)) (node (node (lf 14161207443) (lf 14765162558) (lf 14161207443) (lf 14161207443)) (lf 121510062301381) (lf 9372026984762097385646) (lf 136351119769646)) (node (node (lf 999886538786652302) (lf 1802272) (lf 999886538786652302) (lf 999886538786652302)) (lf 14430134467) (lf 9187586568371679461560) (lf 9371981929517390020684)) (node (lf 1351139264657915916) (lf 122609976598687) (lf 3391803) (lf 1859732))) (node (node (node (lf 11476885643) (lf 84671925010446) (lf 11476885643) (lf 11476885643)) (lf 56630687948871) (lf 1941731) (lf 1294366)) (node (node (lf 117658348617879) (lf 792716001010778134) (lf 117658348617879) (lf 117658348617879)) (lf 114912858300559) (lf 1085498367650955440) (lf 138552290541646)) (node (node (lf 303139) (lf 114361557975096) (lf 303139) (lf 303139)) (lf 119311441649815) (lf 1139548161054703804) (lf 126459138850916)) (node (lf 1071952929991475342) (lf 123710025179345) (lf 3375445) (lf 1022418281489170468))) (node (node (node (lf 113811198828687) (lf 114358739402766) (lf 113811198828687) (lf 113811198828687)) (lf 5436416071) (lf 7315693645) (lf 8486466131094915432478)) (node (node (lf 1269787) (lf 10335027226) (lf 1269787) (lf 1269787)) (lf 8781650092016033906830) (lf 2056403) (lf 139653010145376)) (node (node (lf 2751782949) (lf 14765719640) (lf 2751782949) (lf 2751782949)) (lf 6510288983) (lf 3211529) (lf 124804503011340)) (node (lf 12550824083) (lf 13134568226422340206628) (lf 3391845) (lf 122060287008856))) (node (node (node (lf 5436219409) (lf 9932619808) (lf 5436219409) (lf 5436219409)) (lf 15638143177) (lf 7584210991) (lf 102266258800686)) (node (node (lf 1302559) (lf 11140382752) (lf 1302559) (lf 1302559)) (lf 123709085573265) (lf 7986798679) (lf 131953878499386)) (node (lf 15637749925) (lf 1117012018962432152) (lf 3227943) (lf 124804503027726)) (node (lf 1126003273486450858) (lf 62129454243941) (lf 3539315) (lf 120956212314124))))) (node (node (node (node (node (lf 286731) (lf 82472767504396) (lf 286731) (lf 286731)) (lf 16980091067) (lf 62129454227529) (lf 3449251)) (node (node (lf 14026940557) (lf 792724803814817830) (lf 14026940557) (lf 14026940557)) (lf 13758980235) (lf 7449731119) (lf 125356003328046)) (node (node (lf 34636831121431) (lf 12348489760) (lf 34636831121431) (lf 34636831121431)) (lf 123709085556881) (lf 17114783959) (lf 8412643151291691417676)) (node (lf 483371) (lf 15034196172) (lf 3522861) (lf 124806382125104))) (node (node (node (lf 1646745) (lf 792714907807514638) (lf 1646745) (lf 1646745)) (lf 8338874188302428700867) (lf 9150666052579047833768) (lf 3539327)) (node (node (lf 1220754) (lf 13959856208) (lf 1220754) (lf 1220754)) (lf 121509793800333) (lf 13577312605488510795824) (lf 1523770)) (node (node (lf 6509830169) (lf 990888686185218086) (lf 6509830169) (lf 6509830169)) (lf 22817734724) (lf 1007675) (lf 139651802185806)) (node (lf 34637770711055) (lf 1144037465621446814) (lf 3162431) (lf 1022431474957811738))) (node (node (node (lf 630797) (lf 122055320403982) (lf 630797) (lf 630797)) (lf 118211393151171) (lf 1958091) (lf 139648580960286)) (node (node (lf 5972893719) (lf 96767089967126) (lf 5972893719) (lf 5972893719)) (lf 131405666967695) (lf 811091) (lf 136353804124246)) (node (node (lf 15302172834) (lf 13959299134) (lf 15302172834) (lf 15302172834)) (lf 135804653068487) (lf 1720444884832075838) (lf 136354877866086)) (node (lf 11216124826914795094032) (lf 123709823844560) (lf 3539285) (lf 1022435875017654328))) (node (node (node (lf 927837191354310794) (lf 82473304457238) (lf 927837191354310794) (lf 927837191354310794)) (lf 7047094345) (lf 16175177957) (lf 136350046027806)) (node (node (lf 102815008776331) (lf 120956614328346) (lf 102815008776331) (lf 102815008776331)) (lf 62128917192777) (lf 9224480056518695862450) (lf 139654889193596)) (node (lf 3825541157) (lf 103972048137830297584074776) (lf 3244303) (lf 1022408384273760268)) (node (lf 1515577) (lf 9003056068993060733092) (lf 3359083) (lf 15235481688)))) (node (node (node (node (lf 1335435) (lf 96766418878476) (lf 1335435) (lf 1335435)) (lf 69823216705567) (lf 136905372803303) (lf 3375485)) (node (node (lf 1812127763) (lf 11812372528) (lf 1812127763) (lf 1812127763)) (lf 12249124497688531386436) (lf 16175194287) (lf 102266258800686)) (node (node (lf 34636696870927) (lf 14764458016) (lf 34636696870927) (lf 34636696870927)) (lf 8855446076609906966728) (lf 1693419988264484952) (lf 123158993305676)) (node (lf 11745452171) (lf 138553499295948) (lf 3473717) (lf 124808529608784))) (node (node (node (lf 9597722763) (lf 5682272792713718054926) (lf 9597722763) (lf 9597722763)) (lf 112713432342723) (lf 892971) (lf 8264925058224903012382)) (node (node (lf 1252047977422454807) (lf 1802388) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 8707800064226900869260) (lf 132507057856721) (lf 117661435084876)) (node (node (lf 11476967587) (lf 114360350015526) (lf 11476967587) (lf 11476967587)) (lf 122610110882003) (lf 208915598884972) (lf 125358687682646)) (node (lf 131403519221903) (lf 1843297) (lf 3342663) (lf 138003608715290))) (node (node (node (lf 13691388045) (lf 7674638246268285353998) (lf 13691388045) (lf 13691388045)) (lf 963883583378350274) (lf 2056395) (lf 9150503881753393463326)) (node (node (lf 10268893333) (lf 118757322850326) (lf 10268893333) (lf 10268893333)) (lf 122609439662223) (lf 2023669) (lf 1966192)) (node (node (lf 127005338427555) (lf 7969930296323065118788) (lf 127005338427555) (lf 127005338427555)) (lf 9076798002144061571270) (lf 1148555360443678942) (lf 139654083887216)) (node (lf 16174686377) (lf 1876195) (lf 3318163) (lf 16846143550))) (node (node (node (lf 3288473615) (lf 10067542038) (lf 3288473615) (lf 3288473615)) (lf 14564270279) (lf 15906676941) (lf 8855446048566051340318)) (node (node (lf 102265185853578) (lf 118757591285786) (lf 102265185853578) (lf 102265185853578)) (lf 101553901350691461164236816) (lf 138555110105316) (lf 113262180548666)) (node (lf 7046897705) (lf 136903762043081) (lf 3277079) (lf 1022431474018287628)) (node (lf 136351858360472) (lf 131407277777095) (lf 3375473) (lf 15571116136)))) (node (node (node (node (lf 1597603) (lf 108861046964236) (lf 1597603) (lf 1597603)) (lf 12617973936) (lf 136905372803301) (lf 3473789)) (node (node (lf 14161191059) (lf 14765490324) (lf 14161191059) (lf 14161191059)) (lf 114912724082829) (lf 17114718415) (lf 117659421818926)) (node (node (lf 122606218076303) (lf 13288128544) (lf 122606218076303) (lf 122606218076303)) (lf 8855446076609906933904) (lf 1121531563521933528) (lf 139651667968076)) (node (lf 3288637453) (lf 140202833862863) (lf 3277113) (lf 15235530900))) (node (node (node (lf 10403045515) (lf 82472901722126) (lf 10403045515) (lf 10403045515)) (lf 125357748953282) (lf 614443) (lf 9371729702649489375262)) (node (node (lf 86871620378770) (lf 693636810148102166) (lf 86871620378770) (lf 86871620378770)) (lf 1695823) (lf 1085498367919587504) (lf 1687630)) (node (node (lf 12013887651) (lf 114361021104176) (lf 12013887651) (lf 12013887651)) (lf 135804653084887) (lf 139104664395965) (lf 125359358771296)) (node (lf 8781442908838841073806) (lf 193520556703776) (lf 3490125) (lf 16846143520))) (node (node (node (lf 113810124972175) (lf 120955809021966) (lf 113810124972175) (lf 113810124972175)) (lf 1035945575865442498) (lf 7584194637) (lf 8855364983772758523934)) (node (node (lf 14563877013) (lf 103364428038170) (lf 14563877013) (lf 14563877013)) (lf 8781587041621250719886) (lf 2023651) (lf 125359358771296)) (node (node (lf 126455515512999) (lf 8560262142076933308496) (lf 126455515512999) (lf 126455515512999)) (lf 9076798002144061472918) (lf 3514795) (lf 8486529217773582450784)) (node (lf 483379) (lf 1876069) (lf 3490145) (lf 1022435876628267088))) (node (node (node (lf 5435957261) (lf 120956615032858) (lf 5435957261) (lf 5435957261)) (lf 15638012101) (lf 7584211047) (lf 9150611968144450551838)) (node (node (lf 156132798840844) (lf 792723697592205344) (lf 156132798840844) (lf 156132798840844)) (lf 123709085573321) (lf 8121147479) (lf 123157785346106)) (node (lf 15637749927) (lf 1117015867454570696) (lf 3440925) (lf 1044959917515800588)) (node (lf 11585104749883086422042) (lf 9076843046387410583718) (lf 3359091) (lf 78074720927756)))) (node (node (node (node (lf 1253521) (lf 14899314700) (lf 1253521) (lf 1253521)) (lf 12617973936) (lf 9150666052579048063176) (lf 3383707)) (node (node (lf 12013756563) (lf 1212478) (lf 12013756563) (lf 12013756563)) (lf 130306960662733) (lf 1974385) (lf 139649654702126)) (node (node (lf 122056462254230) (lf 1818656) (lf 122056462254230) (lf 122056462254230)) (lf 14430134419) (lf 1121531562716496056) (lf 117661569302606)) (node (lf 1433647) (lf 140202699579551) (lf 3440955) (lf 124809469149206))) (node (node (node (lf 13624369291) (lf 792711602964267022) (lf 13624369291) (lf 13624369291)) (lf 12027664488512367419458) (lf 2056429) (lf 123155906297886)) (node (node (lf 117658348609682) (lf 828744798566613014) (lf 117658348609682) (lf 117658348609682)) (lf 122609573945543) (lf 1085497268139327664) (lf 139651802185806)) (node (node (lf 335909) (lf 118759604551736) (lf 335909) (lf 335909)) (lf 135804250415255) (lf 9335178535360133824700) (lf 131956697071716)) (node (lf 1450033) (lf 123709890961617) (lf 3391829) (lf 1044959919126413348))) (node (node (node (lf 783713206245908618) (lf 118756785979406) (lf 783713206245908618) (lf 783713206245908618)) (lf 5436416069) (lf 893029) (lf 9150548917749667250206)) (node (node (lf 3959676955) (lf 96767358402586) (lf 3959676955) (lf 3959676955)) (lf 1712209) (lf 2056371) (lf 131956697071716)) (node (node (lf 3288670247) (lf 14899937368) (lf 3288670247) (lf 3288670247)) (lf 8120901719) (lf 3227913) (lf 1022399588180606988)) (node (lf 102266595197074) (lf 13134568224772871192612) (lf 3424613) (lf 124809469689944))) (node (node (node (lf 9731956877) (lf 118757188632608) (lf 9731956877) (lf 9731956877)) (lf 8560262142083443769540) (lf 8523735143) (lf 112161863598126)) (node (node (lf 18144022454295) (lf 828759092217905184) (lf 18144022454295) (lf 18144022454295)) (lf 132505178595473) (lf 17114800375) (lf 136351925076026)) (node (lf 12416589993) (lf 9150593986187843141784) (lf 3260711) (lf 1022431474152505358)) (node (lf 1126003273486450842) (lf 66527500755045) (lf 3252619) (lf 122055723941900))))) (node (node (node (node (node (lf 286739) (lf 792710503452639244) (lf 286739) (lf 286739)) (lf 16912982202) (lf 66528037642313) (lf 3506553)) (node (node (lf 14027202705) (lf 11141283878) (lf 14027202705) (lf 14027202705)) (lf 13893198019) (lf 16175194343) (lf 131953073193006)) (node (node (lf 34636831121423) (lf 12616974368) (lf 34636831121423) (lf 34636831121423)) (lf 132505178579089) (lf 16577781975) (lf 9150512914241415659596)) (node (lf 3959808043) (lf 16913268957) (lf 3309873) (lf 124806918996024))) (node (node (node (lf 1646761) (lf 81373390422030) (lf 1646761) (lf 1646761)) (lf 1613893) (lf 9150666052578913616040) (lf 95668115193886)) (node (node (lf 1245333) (lf 122060287410264) (lf 1245333) (lf 1245333)) (lf 130306960629901) (lf 132507192074449) (lf 131953878499386)) (node (node (lf 6509830161) (lf 96768163708966) (lf 6509830161) (lf 6509830161)) (lf 1761367) (lf 2072827) (lf 8412724217184495861838)) (node (lf 97318524510375) (lf 1144037465621381278) (lf 3350935) (lf 972862188551864346))) (node (node (node (lf 9664831626) (lf 9529720846) (lf 9664831626) (lf 9664831626)) (lf 127007486173379) (lf 1958059) (lf 102265185058846)) (node (node (lf 3825475609) (lf 103364159848470) (lf 3825475609) (lf 3825475609)) (lf 122609439695047) (lf 811059) (lf 1835104)) (node (node (lf 15302197413) (lf 14496235582) (lf 15302197413) (lf 15302197413)) (lf 122609976533143) (lf 140204511772910) (lf 139653412798566)) (node (lf 11879702697) (lf 827491) (lf 3408215) (lf 1044959920468590648))) (node (node (node (lf 1187857) (lf 828744804740825110) (lf 1187857) (lf 1187857)) (lf 7047159881) (lf 16980517101) (lf 138549069316126)) (node (node (lf 837756402512576650) (lf 122056125956122) (lf 837756402512576650) (lf 837756402512576650)) (lf 62128917192721) (lf 16980582645) (lf 112162668904506)) (node (lf 7046766629) (lf 123709622509769) (lf 3326223) (lf 1022418279878557708)) (node (lf 1405189058262794264) (lf 9003074083391570215076) (lf 3457387) (lf 16846094424)))) (node (node (node (node (lf 1597579) (lf 101164465455116) (lf 1597579) (lf 1597579)) (lf 69823216607263) (lf 132506789404873) (lf 3391869)) (node (node (lf 10134659219) (lf 972878684514615352) (lf 10134659219) (lf 10134659219)) (lf 12249124497688531386380) (lf 17114718439) (lf 112161863598126)) (node (node (lf 34636696838159) (lf 14898675744) (lf 34636696838159) (lf 34636696838159)) (lf 8265082710607389065360) (lf 136905641238745) (lf 131955086458956)) (node (lf 12550758563) (lf 123710025162959) (lf 3506485) (lf 124809066479704))) (node (node (node (lf 10403029131) (lf 675618011578810382) (lf 10403029131) (lf 10403029131)) (lf 125907840344261) (lf 909411) (lf 8855220868584682405918)) (node (node (lf 118207768879251) (lf 1818772) (lf 118207768879251) (lf 118207768879251)) (lf 8707854109071898132620) (lf 132507057660081) (lf 1671244)) (node (node (lf 12013838499) (lf 118758396592166) (lf 12013838499) (lf 12013838499)) (lf 119311441748167) (lf 25502392442) (lf 131955757547606)) (node (lf 131403384938639) (lf 53332287299617) (lf 3375437) (lf 1044959918455324698))) (node (node (node (lf 9961448981879765196810) (lf 990888684574605326) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 1035941177416278210) (lf 9224444023323630321834) (lf 113260301500446)) (node (node (lf 12416393367) (lf 14765178902) (lf 12416393367) (lf 12416393367)) (lf 131406606491791) (lf 2007267) (lf 2031736)) (node (node (lf 95668787273890) (lf 8560226106682844512324) (lf 95668787273890) (lf 95668787273890)) (lf 8191327264458147414166) (lf 3162371) (lf 138555109113976)) (node (lf 16174686353) (lf 1892579) (lf 3375457) (lf 15235317828))) (node (node (node (lf 5435957263) (lf 84672327712794) (lf 5435957263) (lf 5435957263)) (lf 15638012103) (lf 16980484301) (lf 9298167906335885885470)) (node (node (lf 102264984453258) (lf 14765211674) (lf 102264984453258) (lf 102264984453258)) (lf 123709085573325) (lf 2023543) (lf 9150512904345811009594)) (node (lf 11342766245) (lf 136903762043033) (lf 3293463) (lf 1022435872064864268)) (node (lf 11585104751532957909034) (lf 128108608413863) (lf 3408241) (lf 639588115048153100)))) (node (node (node (node (lf 106663500726410) (lf 114358605185036) (lf 106663500726410) (lf 106663500726410)) (lf 1540280) (lf 132506789388489) (lf 3506557)) (node (node (lf 10403111059) (lf 14899708052) (lf 10403111059) (lf 10403111059)) (lf 121509793849541) (lf 17114718383) (lf 125356003328046)) (node (node (lf 122606218043535) (lf 13959299104) (lf 122606218043535) (lf 122606218043535)) (lf 8855446076609772716176) (lf 1121531563521933496) (lf 8412724216084984234060)) (node (lf 1351139265060618276) (lf 123710025097375) (lf 3309881) (lf 127558583746664))) (node (node (node (lf 11476787339) (lf 693632412101591054) (lf 11476787339) (lf 11476787339)) (lf 125358017388738) (lf 109412288176133264657432618) (lf 112160789856286)) (node (node (lf 963857191877664914) (lf 84672461881366) (lf 963857191877664914) (lf 963857191877664914)) (lf 44535523106831) (lf 8892402629997261095088) (lf 125358150811726)) (node (node (lf 8338730055520019054755) (lf 118759067680816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 122610110881943) (lf 139104127525053) (lf 136354475212896)) (node (lf 1071953480082866318) (lf 123710025212121) (lf 3244369) (lf 1859616))) (node (node (node (lf 113810124955787) (lf 122055320649742) (lf 113810124955787) (lf 113810124955787)) (lf 1646665) (lf 925805) (lf 9150512888952648220702)) (node (node (lf 14564139161) (lf 84666556350490) (lf 14564139161) (lf 14564139161)) (lf 8781650092566125297806) (lf 2023635) (lf 126458870415456)) (node (node (lf 126455515504802) (lf 14765654096) (lf 126455515504802) (lf 126455515504802)) (lf 9076798001593970114710) (lf 3383707) (lf 9150621013826612281444)) (node (lf 417827) (lf 57731139018789) (lf 3514795) (lf 1044959922079203408))) (node (node (node (lf 3288604689) (lf 10335977498) (lf 3288604689) (lf 3288604689)) (lf 14564335817) (lf 8523751535) (lf 9150620975343705309214)) (node (node (lf 19059130380) (lf 828752495148040224) (lf 19059130380) (lf 19059130380)) (lf 132505178595529) (lf 8523800679) (lf 125356808634426)) (node (lf 11879653541) (lf 1008925627905540248) (lf 3490077) (lf 9396051980)) (node (lf 103916399648923) (lf 9076870067985174806694) (lf 3424627) (lf 828743704692326412)))) (node (node (node (node (lf 1384593) (lf 127552744914956) (lf 1384593) (lf 1384593)) (lf 4765294659) (lf 9150666052579048063144) (lf 3408255)) (node (node (lf 14161240211) (lf 13154549828) (lf 14161240211) (lf 14161240211)) (lf 121510062301325) (lf 62129454063665) (lf 8855473078959908634670)) (node (node (lf 122056462254222) (lf 15570108448) (lf 122056462254222) (lf 122056462254222)) (lf 186922882973764) (lf 1121530463204868280) (lf 125358150811726)) (node (lf 34637904994343) (lf 140202699514015) (lf 3473723) (lf 1022418280818081818))) (node (node (node (lf 7453250302387237781643) (lf 103363622731790) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12027736550504451858498) (lf 1941707) (lf 126454441230366)) (node (node (lf 1253401) (lf 103364159602710) (lf 1253401) (lf 1253401)) (lf 114912858267791) (lf 974947) (lf 1753174)) (node (node (lf 827429) (lf 14899707966) (lf 827429) (lf 827429)) (lf 122609976631495) (lf 1720444884832141422) (lf 136354743648356)) (node (lf 7583703087) (lf 123709958095064) (lf 3424597) (lf 15235055652))) (node (node (node (lf 927828394321764490) (lf 14765113358) (lf 927828394321764490) (lf 927828394321764490)) (lf 5973286981) (lf 8389501005) (lf 123155906297886)) (node (node (lf 3959644179) (lf 101165404979226) (lf 3959644179) (lf 3959644179)) (lf 62127843434573) (lf 1859795) (lf 139653278580836)) (node (node (lf 3825541159) (lf 1818844) (lf 3825541159) (lf 3825541159)) (lf 66526963769431) (lf 3260681) (lf 1022401787203895308)) (node (lf 169328549183524) (lf 130307766132933) (lf 3457381) (lf 122060287205464))) (node (node (node (lf 11879456911) (lf 14899380256) (lf 11879456911) (lf 11879456911)) (lf 5302231115) (lf 7449927759) (lf 113261375242286)) (node (node (lf 18144022454287) (lf 936845484885409824) (lf 18144022454287) (lf 18144022454287)) (lf 123709085556937) (lf 16712130791) (lf 139650460008506)) (node (lf 15637815465) (lf 1117015867454455960) (lf 3440941) (lf 15234875406)) (node (lf 1126003273486385306) (lf 66528037642343) (lf 3375481) (lf 9933258764))))) (node (node (node (node (node (lf 1161964990027153418) (lf 936825693675978764) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 34638576082975) (lf 132506789404901) (lf 3187075)) (node (node (lf 936845489248256140) (lf 96766955864112) (lf 936845489248256140) (lf 936845489248256140)) (lf 13893197963) (lf 17114734831) (lf 136351119769646)) (node (node (lf 17044242358287) (lf 14899707936) (lf 17044242358287) (lf 17044242358287)) (lf 132506252353737) (lf 2039929) (lf 9371873843126332932172)) (node (lf 11745452195) (lf 138553499295948) (lf 3375413) (lf 15235252372))) (node (node (node (lf 109962438312080) (lf 122055723958286) (lf 109962438312080) (lf 109962438312080)) (lf 6778626117) (lf 909421) (lf 7600842271570151194654)) (node (node (lf 1252017190694215698) (lf 14496727128) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 8707854109071898132676) (lf 132507192074417) (lf 136351925076026)) (node (node (lf 10625756950164884619280) (lf 120957419634726) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 48934106488855) (lf 2089211) (lf 9371954909019137376334)) (node (lf 97318524510351) (lf 9371954918370892693662) (lf 3547567) (lf 1022435873004388378))) (node (node (node (lf 112159850864778) (lf 990883187016384526) (lf 112159850864778) (lf 112159850864778)) (lf 127008023044291) (lf 1859787) (lf 8855274911780210950174)) (node (node (lf 5972959257) (lf 10066837526) (lf 5972959257) (lf 5972959257)) (lf 113813078204559) (lf 679987) (lf 1867876)) (node (node (lf 1324083581899038754) (lf 1802302) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 135804653068439) (lf 140204511772894) (lf 136355548954736)) (node (lf 11879702673) (lf 843875) (lf 3473751) (lf 15235219512))) (node (node (node (lf 1140973581) (lf 972859992816943126) (lf 1140973581) (lf 1140973581)) (lf 13490512069) (lf 16175177933) (lf 139648580960286)) (node (node (lf 86871821664394) (lf 10335272986) (lf 86871821664394) (lf 86871821664394)) (lf 101553310987325458780586000) (lf 16712114405) (lf 8265060181606887161914)) (node (lf 3825606697) (lf 136904298930391) (lf 3162391) (lf 124803965501452)) (node (lf 16711622825) (lf 57731273252903) (lf 3506539) (lf 1859804)))) (node (node (node (node (lf 1335443) (lf 12617613324) (lf 1335443) (lf 1335443)) (lf 1432213954964602910) (lf 136904835915977) (lf 3416479)) (node (node (lf 10403094675) (lf 12349243448) (lf 10403094675) (lf 10403094675)) (lf 12249124496039062568972) (lf 16040911055) (lf 113261375242286)) (node (node (lf 87421577519247) (lf 507936) (lf 87421577519247) (lf 87421577519247)) (lf 8855378520966094717072) (lf 136905641107641) (lf 136353133035596)) (node (lf 12550758539) (lf 140202833862871) (lf 3522869) (lf 15235514516))) (node (node (node (lf 11476770955) (lf 846759202847375374) (lf 11476770955) (lf 11476770955)) (lf 112163609419970) (lf 909355) (lf 9150368773764572102686)) (node (node (lf 118208171548823) (lf 15570468968) (lf 118208171548823) (lf 118208171548823)) (lf 8707854107422429315212) (lf 132506789224625) (lf 139651667968076)) (node (node (lf 11476983971) (lf 120958090723376) (lf 11476983971) (lf 11476983971)) (lf 119311441748119) (lf 208915598884972) (lf 136353804124246)) (node (lf 792729753094504590) (lf 193520556769360) (lf 3440973) (lf 15234973722))) (node (node (node (lf 9961593097067841052682) (lf 96766553096206) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 1035945575462789314) (lf 7584194661) (lf 8412643126002923978782)) (node (node (lf 14563877015) (lf 14899396630) (lf 14563877015) (lf 14563877015)) (lf 8781650092566125297862) (lf 2007251) (lf 2064508)) (node (node (lf 1035923583082487970) (lf 8560262135479863541828) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 9076798002144061571222) (lf 3416479) (lf 139654620758136)) (node (lf 1080961229026295952) (lf 1859779) (lf 3440993) (lf 124809469542470))) (node (node (node (lf 2214731789) (lf 828747003764080666) (lf 2214731789) (lf 2214731789)) (lf 14027399365) (lf 1135039063399366860) (lf 8486529181489698734110)) (node (node (lf 2214813709) (lf 14899429402) (lf 2214813709) (lf 2214813709)) (lf 132505178595533) (lf 8523817079) (lf 117660227125306)) (node (lf 11879653543) (lf 136904298930377) (lf 3326231) (lf 124809334849548)) (node (lf 11585104751532957909018) (lf 9076870068535266394310) (lf 3457393) (lf 6493893502061884063756)))) (node (node (node (node (lf 598033) (lf 118756651761676) (lf 598033) (lf 598033)) (lf 1540272) (lf 136905372803273) (lf 3539325)) (node (node (lf 12013723795) (lf 1540244) (lf 12013723795) (lf 12013723795)) (lf 121509793849485) (lf 16040714415) (lf 131953073193006)) (node (node (lf 87421510402190) (lf 14496235552) (lf 87421510402190) (lf 87421510402190)) (lf 712787) (lf 1121531563521802424) (lf 9371954907919625748556)) (node (lf 1351139265060618252) (lf 140202833862815) (lf 3359035) (lf 1212515))) (node (node (node (lf 13624270987) (lf 999883789201260558) (lf 13624270987) (lf 13624270987)) (lf 125358017413317) (lf 1958125) (lf 117658348077086)) (node (node (lf 117657945956498) (lf 738672804677025814) (lf 117657945956498) (lf 117657945956498)) (lf 122609573945547) (lf 1085498367919390896) (lf 131955220676686)) (node (node (lf 1351717) (lf 14765391920) (lf 1351717) (lf 1351717)) (lf 135804250415303) (lf 1139548161054703836) (lf 139653010145376)) (node (lf 1071953480082833550) (lf 123710025212113) (lf 3342673) (lf 1022408385884373028))) (node (node (node (lf 113811198697611) (lf 9529966606) (lf 113811198697611) (lf 113811198697611)) (lf 4899528773) (lf 8389501029) (lf 9298086841542593069086)) (node (node (lf 972878684850667668) (lf 122056125710362) (lf 972878684850667668) (lf 972878684850667668)) (lf 8781650092566125265038) (lf 2023603) (lf 138553498501216)) (node (node (lf 1384489) (lf 14899871824) (lf 1384489) (lf 1384489)) (lf 1777753) (lf 3178761) (lf 1022395190134030348)) (node (lf 12550824099) (lf 13134568226422340206660) (lf 3375461) (lf 15235416144))) (node (node (node (lf 5436088337) (lf 101165002326048) (lf 5436088337) (lf 5436088337)) (lf 15638077641) (lf 7584211023) (lf 9372026940224896368670)) (node (node (lf 19059179532) (lf 11006148640) (lf 19059179532) (lf 19059179532)) (lf 132506252353743) (lf 8523800663) (lf 126456320278586)) (node (lf 12416524453) (lf 1117015867454570648) (lf 3244321) (lf 15234859020)) (node (lf 103916399583387) (lf 1908841) (lf 3506547) (lf 81373256204300)))) (node (node (node (node (lf 1646737) (lf 693635716005183502) (lf 1646737) (lf 1646737)) (lf 13356277955) (lf 8855486620552901755048) (lf 3441023)) (node (node (lf 10201768082) (lf 13288767558) (lf 10201768082) (lf 10201768082)) (lf 130306155323533) (lf 13577312605488510992464) (lf 113262180548666)) (node (node (lf 122056462221454) (lf 8560036937906308562980) (lf 122056462221454) (lf 122056462221454)) (lf 22817734738) (lf 1024123) (lf 126457662455886)) (node (lf 26941189316623) (lf 1144037465621446862) (lf 3506491) (lf 1022425977399590938))) (node (node (node (lf 1155085) (lf 78069486583822) (lf 1155085) (lf 1155085)) (lf 118211393167559) (lf 1941675) (lf 136350046027806)) (node (node (lf 2214797335) (lf 82467533094934) (lf 2214797335) (lf 2214797335)) (lf 131406606508239) (lf 974931) (lf 123159664394326)) (node (node (lf 11275640994) (lf 14497054808) (lf 11275640994) (lf 11275640994)) (lf 122609976631447) (lf 14093884496544902529086) (lf 139653278580836)) (node (lf 7583703081) (lf 123709958095056) (lf 3473749) (lf 1044959919260631078))) (node (node (node (lf 927837190414786698) (lf 14899331086) (lf 927837190414786698) (lf 927837190414786698)) (lf 7047028805) (lf 1024109) (lf 125354929586206)) (node (node (lf 3959644171) (lf 103364428283930) (lf 3959644171) (lf 3959644171)) (lf 62128917192783) (lf 1859763) (lf 139654083887216)) (node (node (lf 7046766631) (lf 15571058792) (lf 7046766631) (lf 7046766631)) (lf 8120967257) (lf 3293449) (lf 124803965255692)) (node (lf 20669988914) (lf 9003074085041039229124) (lf 3359079) (lf 1044959922616074328))) (node (node (node (lf 14026940559) (lf 1212448) (lf 14026940559) (lf 14026940559)) (lf 13893214411) (lf 8523735119) (lf 1425454)) (node (node (lf 34636831121435) (lf 11811553312) (lf 34636831121435) (lf 34636831121435)) (lf 132505178579145) (lf 16712130775) (lf 8412724206189379584058)) (node (lf 15637881001) (lf 139103322218701) (lf 3457325) (lf 124804905730074)) (node (lf 9224218816401005428890) (lf 62129454243913) (lf 3408249) (lf 675616912067182604))))))
set_option maxRecDepth 524288 in
private def p15662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3340594a1185f20f02507c17f083d28360bf8422830f06d40db818702a1282e0c481f893c704f44f145858066018a2afc91d122e142448141c38abe16140e1456785da0dfc1df45578ace155a504c4e907bd180e27f802106da146c3018516940f11b429b4a0580660172501c2ed04fe0b3a500c49512cd258e090896293ff0e0c29b49fd8a0610aa4e2c1851389258620d83fb12c1271629589c503e127ee03f806093f311b44b649f786ba256a4fac553075d14c628f81850a6126fe47780fb119d20ce4228103106526e627285148c3705f420f460f849a00440594609812a02ca303c35f0a15180e273841e8c030d7428545fb82ea04fa2fcc17d084517de080891a8be701f403042d188860b422f8c21f049d17be06285928bd30d6c28544298a3e10a2194c3c706510dce28f83728bbf13e44df45d98a4e26e215bc291056d0cbe26a832e83e3148c0f843d7878a0f5a2a0c5210a8116ee30785ba8bab183c2ec45618c3615822d3c61b0bbd15ee2f4857a8af317ec2bc45698bf615a22c7c5a70b1d160e2d385828b8317542e045758baa15d22f2c5f10bc9172e2f885ee8b7b180c30045898c0616222dbc6030b7916962d285b68b5716942d545858b9616122d4c6090b51001e30380068b47181c2d144c98bf213222f3c5f7099115862f984c8886b179c21a40198ac200622afc55f003115662ac80188aaf155c00c41ed8a4607b20f7c52303dd07ce29181f287b30f141ec428f88c20a3a4efc52713bd275629389d493cb0bbc4f249af88ce26ba2dac5250b69152629385488a73149429c49f3810201122f1c3cb0bc5266624b899893e311fc4d3454d805a01122a3c5270a8d151629385448a97149c2a5413587a204d2111c3cf04450fd61e683f487c30f2c1f043e387960f8a1f9c3cd07e50fc61e683f087df0f341f741f98a5207e20fdc52903f507f629481fc83ff14a40ff43e587960f9229bc5250a6d001e2a6800693df016c01a8037806e113218dc3190636005215bc2b7076e0c324f6c07f057227ae01b805c93d3116c09e81948c3313fc24483cd08161862494c857033e24a228ec4ff069e133c28b451b8a36132c28e45c786de171a4f3c37107812796244827f05a926be24482ef096d0bee24482fb096d0bd6244841705ea12c22d0c5a10b4e26ba4c9c51f13250cbe267832f0a2d278e1e285d70b0e0f640ee83f703c614524f0c4570a57147c29549d3879a274a4efc4fb13a927762c5857f8be215fa296c51f0a59274e20584fd13a5276e24482f7096d276620584850965264e29585979326165a4d7c623135d17762ee85f10b15176e2ed86030af9275e1c683c082b305643df49d5890e15124e9c48507e1274627f83670a251f2624581c9096517d62f885dc8ab7156c00c45678c0e159a2e3c371004d0fa61f4856886130c2401345778c0617d426443e98bf615da194c4f90652171c1f445b58b6a1f224e7c5b9063d16d629482048ab7156c2fd85b481d7072410c40e981d6002407449cd839a072c013442b8a4e10aa4e5c5270a0212342a249b9937215124e4c5a70b4117862f885e0938f0e5c4b3461984920fba2cbc6190b2e14fe290853f098207b24e2c9790c15270e27a847b0a79270603e805c937f08e41f449bd822600cc073453988ca14e22aec55d003116562e585949377119c25849b989ae07e24dbc4750a7926d624584b68bcb179421a460d8086206a2a7c54f0c1926ce294818903f926c60c4844c8ba7016416a45438a42150a29dc5290a75152624385488aa7154c2e9452f812a039a1bbc09501750dce22f852e86a70dcc0118376840314a4100434d86a613541a64287850e0a1400a49af8a4213d423d853e935b0f3424782490a0a0fd22f1c17302da0f820a7c3cd07a2053a2aac5550bc610d22d9c391078114c629884350c16186c2f145818b6617542c0428385060a0400a49ab8022039a4d4c3cf07a200524d3c4f70a7916c62f885b0934b115416e828d84fa010c14649a389422686306860f0bd9267e290853e933b0f2c274846907c114be297899b8c16155430c853c933301644cbc189036926564c986188b8f17842f885c68a7b148429e49938c36182a4c8c06300c2002400d80b4931f053424881508b27079400c85930abb17a42ae498d843e0932049c0930122138a4c5c32b0666138a110c22104fe092a20ec46b08ce107a162c2c5083a094412782bb043e0a9a20ec26704d20a9a162c2c508392626247827f0899027e047809e930f023c4c2c0d1013d260e13482bb06252606136802692df247424e89148aa305bc0a944338a4e13ec215c4950a890a3e09e828e83cf079c0f48026885310a4298860b0aaa165c2f981ed08621322214c429085613240f685f50c06166a1edc08d01450c46290820b062225d2147c22700860f141ed85db0aa215f42d7896f08660a3a4bfc01b06e925f62d984350aa6179a4bdc31706b20ca216cc49705b125e630d8596862325c429f430b8616007c188496f88c225ba4b5c3c508b625aa1efc3cb07bd14ee0fd81fd09a210fc29d49778ad217ec2b149758a42082c06d818303e125ce4b285cc92e318742ccc60f0b3125be021819892db149429c496b827a0f6a4b4c2730845259e293854892cb186c30c4963808603ca20ec22104a5106e20d80250839) (ReplayFast.packedGroup 6 0xf8c133821f08d608ba123c24700292cb602780e6938306c44e081b8963f075c58f82009657108c1f04abd957a108c1ef4b29964a0094139813f07c125a61f0896907c92c9e1ca805902392c961f28abd027d2c8e233848904fe27941678a9d06920aaa2e9c4970ba52c860168048811b023405a4b1f8016003c0734b1d89961512571ca731591160e0c081bd0a5a27a42c18616861328b44cf4307860e0c22551c1d31545106620b841894d30f3453441b7820e06da553c4ef0975292e0468a4a950710b454146038046180a014c06d0051288e1c88aa694230e5450843e989fa288a0bfc17f07d108ae140822a87af113c1eb45df88fa177a554c463155123f603688fc94ef01e453b434984ce0d2203dc07b15c52c6e1388ad2931b099c4c64415892e01640dc422d882a08b258cc29d096d2c5e0be8424962b020c0254b1384ea0de21f9c50507e52c4627383e0835b062c0d68036961f01fc1608b0d82262812585c49705a52c2654580a0960f02042a64b0580fa286a581c07f00bd2c0601d803908992bfe244827f15fb119c2264afb8a06275257cc1a7151b01f44f74a7984fa0a2a4bbc4e5140d0d2e26784d50a2d0cbe1a684ff065e0d2a2e4c269049906de53c808b12ed06be0db8445035d169e27c835b0b4d157611c83fb06510d8e2ae85c906c5092e1258af1049d013e04e8a8c805300a402747b781061eda57bc2c100fe01724bbc977014d2a2e004804487d30354545412787d2049a2cac2730465011e15180468adb16542b64af5812a02da579c49312cd2bc624783f0958300bc018844c82db05b4560404f856a013a53cc10714f106ae0678a5c834f069c0d5844c84a70944129801f001a017a577c0d3014125fe00f897e94fb00cc4d447bb80d229f23bdc7a7075a1e8a0afc0690ef505660af81590f752bb603d802b00b505d61e583d102e92bae13882328f6f0a74023415f82ca057c3db4ae980de01dc3b54ae7854608d2572cad701412b8e015805e95a309ac5684ae18f1a0eb43c54adf81e22b762ba859e95b7023c0514ad992f2161a56bc009008d2b5605f80a8869f134c26e83cd079e0d441a782bb04992b4e1e583cf04652b461e683cf0662093a3f1c7e30fae0eb43da4231853209bc11847db81a202920f7c61d0b3207ba3e7c151036107761ea81dc8f371f3c3ed83270f352b3e1e583cd0046008420f4acd84ee12bc565c08506252b2623a84ef133d2b1e21b843f03690ce6067833904d60de21a4c21f04650d061a0834909c52b160b881509587023406580b6958304a409f4abf83ae06340fc4a1f87ea287c1f74abd87ca05e41ef4abb81a6027a55cc4fb0a8908ae23382ff04560aaa4b9c35f09de25cc1d84ab7895a12a42264ab5890a102c25844bb945a14f225cc4bb086e12e2559c467060212c22efc3c70bbd2ac62728538907b043441e4a178a56285c28545a788ee0f1c1fe85a6955f006c0594aad8802142a4c4c3cd13112a7e54f850a885f267c21781ec955714141f74aa9880e12142584aa786d20f02552c1e306ae145a551c18303d92a861ca83be8bab17542f643d788020f5a54fc5d50bfd25ce4b9853c94eb114429544198832009a056c00f001202b453a40998132025c2714a9d805601ec02245658b561592158c43708860aaa154c2b1087a0aa254dc2a5052e113254cc00f001603b2255c4ab094a11322b7c46308410b5e2d5856e85a30b4416b4a97875a256a54ac085062900160538005028d2a4e21b84430559268e012801d062508a61fc8228853f11444d1429385260a7c2264a91857a017a547c09b005a07d40764a8d8136138a545c51103d52a260168046950f00ac03d805c950b148c541853f8bca1674310853e950712f42628a81933e25c40f64a7f8106011a0bac1750281268e4d1852a94d30a1c5344a7d820202fc53c808b0ac615a40544427884e267a53dc5210e9d23f6035806911f929e6014804e94ef01dc036883a8fab09843ea4a7586360d3a2f8c2670be129ce2de861e94e308cc1534a6f81a602920eac04301ed04e60ea813903c129b60ec81fe94d70d6418b831e94d3123c2264a6780f6012a532c481133d20fe083883e94c714d42264a61831210ac26b820094bf0624100454189de150252ec0950169296e222820094b3006c0504a57891e141412483ee87b304f41ec4a55841a15022a1c20d0902150a2ecc203147617644b64a5383ea138a528c287089916ee2dd861c9473151c4b384d71471178e27385e28b8b16ec2e24a4f89f6151a34ec4810d3929361ad831c9497032c0594a4985421132523c5610c1529160128a4380420df2520c0cf017128fe2c784c8947b05c40a945d9886e10fc2ec4a3b899613442a28a39888a07e251bc01b062928d600d837c9467060c0f8455b892e1132174c55b05d1018e01a8062946300bc02245e389fa178a517c61501e715d4079454b8a0212342a54a258016076a2f1c40907de0fcc21b84910bc628940a64a2d932a14aa515c49107dd28a6096813e944f0c8429585c10c29289609483e0938b036c4e24a0786fe281a511c36f081e144a510c0fb118d287e0b9814c943b11a427485368b4f177c28585a70bf908b6235822d07bd28262348a08943700cc02d4a1989ca26e413c8516942f153c2ff453184fa14c250ac0951427)) (q (ReplayFast.packedGroup 6 0xf2c1a44bed88820f2c21c83cd08362fb425b4c0994960d42603c08f15a6028601180a0980b10e426685369807020c14e804a829f05bc0d4814e9803016c00480b297ff00ac4f94bfb83722fec0da43fb87f60fe43a34bfd934229d25f7c4d307960f342668bef0a292fee1e683d102de05423efc0db0ccd1f560b981508fa71f5413282630fa51f563ea87de84630f2c1e7823097f30f341e88ac49353038407189a88baf0f642eb8aa28f031e045fbc0ef0efd2fb60be8bec97eb134c266851697e70f2c1e6841f803e007420f4bf1893a1f025f7c51704f2186a53ec09514f92f3613a8312889f060422748f791ee20240c988fe976324644ac83ad12a9220609e888093eb27d440c4b9d87222dc24fac91901de22ac04f88ec92a3255c4a882b510bd18164fa860496af11fc5e645e58816179230bc52d0c2e07824f7c1a713dd28ce1cc811a81e7010c0798a32932712044c94add83062ec242ac0fd10a9267e13f8b56880f074c56e81f287c3101c1f044c589ee267a217c31709ee10ba261caa312e22e72214c4c3097a13142144bed879a0f2c2104435878a116413e843497d7075c0c68200945f28bc2964a6d81462b6c5364a578416267a31bc11b0066047a2aeca570c6d11f623e855c977709fc5dd49bb890e26ea300c4f30c012fa606d81f297cf0e144ae4b19888a119c01789f316312f9601f82b0938b081c4e24be395820112571c40108f206f414f436186c20c8a556c4ef15c62ab2167c489059d2f861af86c494e713bc5c68a7315592f7e21084b88a7f148423f827d0a7d19d61fc867497bb073c10c45978902061410485970a59285e278845107fa285a5edc3970a8d1a4623b84790d212f66305896514a92f5e082885c97ab09ac1274bd390be04044674bd18926271a5e7c487138d2f36277853c979725944db45798a9e14aa2b4c2cf05a601641d1412f82de04bc0d2814c800b15a42bc80049793139429b4bc783b208025c5cb8b0b192f162828b5097870124590818f03fd29660048a588ab706242ad4bbd88ce2ef22edc3cb0bb52c7e0c68b1e973b13dc5ce4b6388ce2d8a1ecc45b07b12f065b8807d023d017e004805e963b121c58e8a0695670c0415682a915260a042ca8ab2977f26bc1d04bbd860212da5ddc2ef059d0c3e011830e977304bc0aa4bb781b623aa5dac495138d2ece1c28958976306ec5a24baf862e1cc251ac01f14690c3e00d830e975b140c1c78546975708941fb8a0896cf140c5b34ba985be128a5a1c475093d17fe23f8b42884f17fc2fe854f12ca109a528c48914a115ae22e856a8e070b7c170870295430bdc5504ba7815e0c1a5d2c2f713692e661808b98974711944ed4b9189122e425d0c2df075d1f2623287c8973f05fc10c4b9d88fe267a2cfcb9b043503ce079859e87e3141424883f09737007400d81ea9733119c4da4b97877a2c4c1df4a23860212e21f7c39114460f041b289cc84831034282848504820fba5c9c1c9042d2d2600d8b92955716ec5a446ff830206f45a246e789222aaa1ebc6e70dfd025e04b80ba855f089c1eb426f886e2a4c157826f06252e5600d81ce8487090c1114b93815e2dc2028c01d00a2061a5c8c2ef13752a7e3e481af02e6061a1ebc401153e0f5a5c7cadb014607640fd4b4384fa2d0a5c6c4ef136d2e2e2e0831e934f11d44d34b23960203b24f4c2ef1645176e1e6841b0fd5113e22781bd07b2176c4f443df862e0f7a5c4c7db04292e1e0e985dd827a0f642ee81e08dcf0a3c37341ef88fe07ba56ccad903c126d60e489b4970b036c4ba8add95ba03d24e7c4f3139d2a061048481030a2a025c1cb0101c907be06d820b03de267a4e7c31706b615844e74b8183e6175e4bc85d696ff15142a3849307412df602c811e96f7117c2408aa696f3117c5534427884e14aa595c20914c91d4e2008752965304fc5948b2a96ef05bc0e743e189d20f82542cb15167a12da065c47f04fa2a12046c0cb01192dd61478732950701640d744b589120bbc25a442f8a4210ba218c05913c90c2623a8451061110be21884c90aee272430f842e886310c45414b7388ea2a9a5b8c11f023600cc02f4b6f899e0d525b6c07b023126c6293849513612dae27483e496d31f6c4554b678736151a5b2c1f708992d1e23382ef168d2d8e1778b6184fe0aaa263c4c7063d02a62ab80a8969b2c045a64a1f848e287a11bc271046d17462e585d096bf13a423483e496930c5c5a443df86b617a41ef831c8c2f163c30b45d3872a174a5aec51f062e2d2a0f6c431098a07b25adc023061d2d662738b2494f3089c53c4b57892e0b521efc3f7044a0f7a2e9c2ed0ba5179627e83ee8af7134426b85188ad709f42f2453188ba120c2984147828e15ec2b54b55940a06d25a9c46b07bd07460e8820096970f1c5a54ad780362b5a5a8c0930145179e2e085e6949b0c5c5264b4f844e0f5a2f4c4f30bd12d3602780ec884b008c01084248bab11dc200844f044e0b741eb85d5093d2d2e27c857696930d6c18f4b41892609fc5a04b4784fe0ab25a2c04308c2065a5a1c4610bc92d0617682d4967f15842eb45d384fe174a59ec08100952cee21b8443054d2ce623c84a0966f102427e83f0966b2c94594822e935700344d54b33958227ca598c0190b4a0b9a597c137043f139c20485e307c2) (ReplayFast.packedGroup 6 0x3de3ed85168007014436587c50f7213fc27284550006144c28b88a707ee078c3be887f0b160eb42d040038c361f143dc835706d603dc0f1821102fe1df444d888b10fe22bc2c681e70412070409180030aa6228c5d082f10d6503de1ab87c50f7211540e984ff0a0e26e444783f70b7e12fc5e5847508aa15c42c385b90bd6078419184a1168604ec0c9825b038217bc07b45bf88ea0c7c2df85cb0942200e0dd82188f8b1f143dcc7b90c351f4e27289b90a26078c1ab8b8b03bd1f160e981830f8a18e43e6c12101b62b7c5f447c596ce1b423e1ca3f03c11f0627e89b88bcf0c5c2f38c0c828704b40a147bf83a61a8a027c04f09c628940764739952e255a30dcb89112d175e0a881b88b3b007c01281ce8b37236c474849d11e10bee1c18a1c8477124c55c41dd85ea084417d81e680a3186c11d87bf00a2074c2eb8aa307ee16742cd851b0bea16240f181dc8c3729bc028889a88170bfc182802684771efc028823b0c3604dc0e98ad9154508ee11d89df0e7d08ee205873900a208ec3df441784061bf2028c41700a21efe55887b984061a8a20bc9df0da10146104820b081619fc31c848b0f92072420b80510f5b079c10c47a7915629bc4ac469d824225ca0f8c185041207c21fcc3f907b1158e2ec86d0885f074c2174349938200cc0dc4159804628da053c1d30691013623d84750d3900161e584e709c5000e0b481588003056c0028563009a000400180a68157040c05547a389fa1024273851488172ac423284fd0816276410889b88f3f16e42c3877d154a0c7a3cec48908ca12c23cac465096d0c5613b83148ba30ebc2e8849e8f2706f459c42238502088a3c6c04914b2012a3c4c78914d51e2e2288a2d134d1e2618b85e68f0b13ec28b43279006205c19388128f07076414344138102073a049c09315dd08b62738413144608b44e683710f0506660f089dd03311e0e0f4851a8d4f14a407446878d0e0824353410d9066043408288c088b3116453c455b8a52156a11ac47f14ad050612b8140835306a411a431989f62f6a121c31904851a4623a86908eff119c559426f888609ba2b5c51f0ad517fe29085fe8efb074c0ef477b811e26f23bcc91b1292041442f4773919a217408089188ee303ec46645f790be17dc467476d8be22d8a3b5c095155e286a2f2c335148110365f0873506b2196a04cc0cd016602e41a38098844317cc1668a8c825f119c2f289d3079a16d44ec8ab5081a04bc1108ab6861b27b4030805d06260c3401a848b15f91da600f801d08451d9e27784f50e8515b60f2856d01551d960d0819f124d1d8e4268847033a214a0cac455030206f40ca4761801a0044076475d80fe2a423adc18903611d5e2488b3702da087a30dc46308262c42206c467090a0bfc20684b0889f100422745ed83a62a022eec2090bb9179624285e48bbb06144c945c9936e16964ca8a748b43172c5a1457988b62e1a2bbc45b0bb9105623a84a087cf15e42f643d181de1ff21e7c18908290d8e0e4899883bb07744b5434f88c60f921a4c3c50aed0bae46a883f117d0b5e062888c84771684551423580fa2dda118c0e103b2297a0acc49d04c6070a0a7c01d00422c2208acb331779019626984dd06a209a41a74017802e011c037806900ca05645748757028e053c3b9876302d61da410e83e7022a1d6c118875d011603ec11a823b047a0b5c56a423b82d61da419283270ee21db41dc827501a60dd211ac15900de1d62118cb0f0ee10456037815900d21d5c53e806f02b21d74032817502b201bc03280690eae053c3b18761008e2ba40a3877307aa05ac3b483e707960f343b380ff0cde04543b8415980d205643be416b857a057e1e683cf0b9105665ff8064828f09dc30d4141843a08ea053c147014d019603a87c0808f1f3458d87cd07960f3c2ca804702ae05ac1e583d102822fe40ac404782d61f343f387b507960f3c023806515ce03443d3876c80cb1e34023c7b5008e0eb40b587cd0fce08c41e583cf15c22b9c0688064808f1f341e583cf181e1f343f382310f6a011c3f387cd04621f4c0b583491816057c3da80c7046a1ddc00c85a501de0bac3c489870f3d0bae11882eb01a2027c3d742eb85661e2c3bf82eb056a12743bc87930f060b9e03e8b0c846b2fc43e6415f8f6a031c3e6823107960f3c569823500460a8c57480190b4a0b9c032c76b01de1e8a023c06502be2ba4015804686930d243c2877286931f345f887e682d71f343f383cb079e05ac3bd834915ce1dca1a4c7cd0fce05ac3bd87b50f8608c43e983cb079e08d41a482a30eda1dac3b28509075a01dc1b183db0eb10d8e3b4876d0eb60c9c1b1416b87960f440ab879502d605940a087b88f2b055c1e683d10f8a05740a887be8ef71dec3c2c7b50f9a03bc3ca8c070f591dee3da87cd0ef603bc3c28c070f391dee3bd87b509a6133428c87c30f9a1f9c11887d318221e3456980230f4f027c07787a698231ed403787cd0a1203bc11883cb079e2b4c11a802305121e8c1e583cd00321694175874307f21cf23d1c78b013e1e8a3bdc7b50f9a1f9c118877b15c1302e60587cc8ef71ed43e687e704622b4c011809f01de1dea3e1c0c7018a1f0a0afc07702bd303e14482348c370f2c1e684af0c35303618b832097e30f2c1e78ae68fd71fac5f887d69817))) (q (q (ReplayFast.packedGroup 6 0x2cea3a9c35309f61a8400185450e6f0e145494075817a086a038c07500e1092e54e811680f3092c03c4733926624ac49c88c910b2170e03585c289cb29bc455410790b223a408388c8893b00345ea43dd8cde166c07d83dd09ca127446846a194de1a8238cc71911b22304084890e8e4b202c40e849d10291c6638c88e7020622d238cc0ff14411a8645586a1076a0d4a381c70311151c5659e858a8e0b0b244f7437b81aa08620acc15906f51c0e457849d11451bce07e88568d4329bc35046d592aa24dc24e895e8d431a84369c3b511551a862b883970cf70e0c4554675840208120bcc179145119ce339891889cb139446d46738ee223b22c5c58b123116be20880268aef15dc3b185af125d19be4b788fe8bcf040c082882e8bc328c454d45c3818200022dccb1b14910a9e58d82a689db134c560405d89da0172153c439088e0a9a2d9c44917f516be0d189228b1f00942c745a3803e006c1bc459184f2108c2c7c02106f1162e43980ef0ff1161e06a81ea8afb1e043af8bf70eb115de3b287628ae72b4406e44c58e061c9438182dd0e290b4626282d08acb09ac128456195ea047a276c00b006a1f3a145c28b0e6913260678af488df28a427142d190c6030443b424f85a209ac127440388de19cc1fe866e87ff100c20283ff0ea901ee576839d00f507960f284c888df100433a43c98212234a127c49305aa0b44142824e849701d42374187892a061a03cc07908dd04a60b0816711e901e603c83c8802704fc00981290495139647f80fb118504060868857121e040446342d781be0b5a20bc07300ee20220f9c4170e6907960f281f3020a040c41542d9850e0b621fcc3f91076019c402406d89ca13b4039806d0fd913b6403806710811396037807700d21fc2264c8d9108a041c46044c5818a02fc432446f91fa29dc425441787fa1d4a1fcc06f00d21fba1eec8e9122a03ec46441b387ba11ba01bc18b006e06ca1e4c06b1081099e133802680e301ac03887ec86470404434431f817e031c43342b5868a02ea0a0c439088e0aaa014c2b5005215940a042f1876e0a6c0ac414d82de0532175c20d0cf50a2e3a382e105be1c12129c50506a1083e505855b157e1e0a0f9c8b311aa040441a41e583ca042c07f81091059079617580fd01f620c2000c19f0001075641482b5113d07061c38940816f02dc08b419b86ce16ca09dc39315e504e6310813388a6172c2d8828b1756127a095c12b027d037e06380c910ed0376223844105a500e60198039036902f60108b9480a3074c5c581e0800f04cc226400384a6001c27d8a1909ca145c219800300a22ae42a3843717920ed44bf837500422f72003c0dd017a001c2c5861b0406037c2dd82f10b16037c23a80dd017a001c30d82030dca010c09c85730afa16bc30f81d501ea1bfc4d280d90d161bac593864501fe131209cc521017a0c5c00382530c36080c27285b7063e0d5c28b84fd0dee1efc5a540df800e105a06ec0070c36080c37e8977017a001c2c5861b040616ec37940bd800e000c30d82030ddd001e2728007140e1ab42728253017a1a8406e84fd062e060c0e981c10a4615f45a586c881bb145c53784c8817b13940038a070b16094c05e80dd0e7e11a43d1871303a6148c191874503c20f1c27c85e681bb0c5c0e9828f0aee0fe41fb87c10e3102f60018730800f000c2c387310b0e1cdc0c183170b0e074c2918253000629ac3e685b90b8625e42c78aa303e61df40f0813901be037409d819b0ac20f1c1e480070b2202f427e8744817b1394283851714320dd405e81e48337094c001805109ca141c2768517143225fc1ba8021017a079410c8591039e168c0cd820e8b0f162c35085870b77269c2dd8a6a8b0f162c350845509ee0c5c12984e50b0e13f43d185e10e65161e272858b0d421b5427b831703a6148c1e383f90ac2161c36981e108d2179e09b83e5044a179a350c0030d790fe61e281d30a4613e459f83f88bc3074c29186a08ad3125c2b445df89ee0c422c5c0510d9513260e98523062e13dc3fe879e84a7094c0f1800309922ae424989cb0efa074c2c585e10d7a13ec18b87d307ee1b242ef86b28993094c3ed81e300061df42c786d103a6148c35e831709ee1e5c26446a1878a1f12129c61b0fb60844001820300a2204c2198ab9139628f424986a50d4219e40de86f7110e220c0d188230d3e094c11c88889027105c001861b0406204c37747bf84061efa409c61b0fb6078c10187bf09ee0c5c29081df0b0e1ff63cb85608f8b15844f141db8016076a3dcc13102a115c627d85710a8d1b0627a84f70d811c2e1d688e88bdf082433f45bf81de21e22d0c53711dd163603e802687a321fc1e888748ae30e8c11d83a08a6f197406d86f2897f240c49d83ad1271105e20b861a81e7036c09080f2894301f410c43d784fe123c1694133826606440edc00903b50c8e0c1858b0afe07064018b44800707041d5800309fe139429283830a6e10e45a888aa85f71ff458a88a2838307043dc42f185f60f5a0e0c4ff09ca07044e883670a2e0c8c1e0827703a6078c0c1877d0b0e25e40f980d905e2047403f81e685e3060c0e982f08647074c27f83670a2e078c0c183910efa161c4bc82f197d218e20e0c003070628745ba870a8007000c4bb86c48007139427f800314de) (ReplayFast.packedGroup 6 0x137c4d4820082d71224177816b135d05a615482b11699021e182808682c312243ca415b82d205840ad891e833f20a40cf8884834312140d0421d88d62c920d0c1a117bd07ce220843917da12c20d3c07f061906962458a9e834309e413a84b882eb0e143f3416b95f20b4a0acc2b1096100660ac801906da0dac4e6416388ce12d20acc0170d95006600c80030715006600c851109720c141b587ac80330d5c00c852d0c2216242db821903c6131c0ef401980061d2400bc21d02b205d41e583cd093608445f785db07fe058c02383cb079a126c19287bd0f8e1ed42ed87d702ca031400b81f305c2006439287e882c7126c5f7827509a613741be80cf0ab216cc0b5837b06a905660d0843b02b2087424d80030406156451a8a6f092e06944ae839901d21c54292846d17c6058a0d2c497000628d42928535034a0cc41cc870506ea0e0a0d2c38304fe069c4cf41a18876139419981a1043a126c001842b0ab1068621d84e514de069419a8159043a000c0d08b07153a045c1d241a1943a0d5c0b188a109360a2c0d08a730989069624d821d0876000c2ac82030a4a139419985330126262c29a833502b20e0c1d281a50a2a08cc1278b07049508ce13882950466069c3b0850e849f0ac45a683d0834b0cc4199832b04f2093c1f2849107ea0a540d285b887cb05f41278b170a0a11bc1f2459189222d322b2c9eb034d139653788ac8343068434382df0e0d100e201822887170e2c27245598b3a02f41be444b870a22aa114c8d1123a1c5c47841598936087413a8acb02b208a421d800304060df4010844b073203a2225c0e9010a047c02c81ce88770e14272422984ea033c2b2833517cd05660ac822901a622aa114c159014a22aa0acc49b043a09d45658a9504fe0a6c14c83850a4a14cc0018a6f06fa008405e80cf034e125c28781e5089a069409589ad07ca056411441a185c21a1a0cec929033a068442443d78a660e12154c43b08960aaa11ec24907ad056620d846b02b108765cf821c805324440148912843b087413a8591055108a620188ae843b29bc38140198ab200642d485ab043a08a411e45918b2219e6001838489b719e43d9400789b6001a392c3310fa1111e52588aa86f70b0422342a986f60df20b1c16305511c5e3dd88608a23144410c423789a208da1c0c39707011aa60e986a8815702fc055457388aa1e4a16ac57305a916ce22085b287c311941f046e189122eea36ac177027d0a16087876a84870a1412146d38a0a287a343c72705ba1c5a33cc7cb01fe1eaa328c20d041619e22fcc0ef0edd166e14080e88b232da410c458f973615322b8c11f012a00522b2c00306f91456504899d04e2290c514450f822e0cd408e450d89962dba223c07f17990b56223844105a90cee199833b023d0a062948a52832714a40fa89a909c501ae3ff8193116d000647f884500d6000211bc4db09be024a0b1ca1d04e20a0411b4129825223cc0b188fa89431a1c37041b1886e10fc0d8449d958604621fcc45116e50f76518820083fb13dc2f64061946207f2002c00515e60182153c9bf123501ee48c881901de23b2030c00500c2126c03d850e80c301ec002854b0aca0184069835709360d4c2c88b13093a0a9c04f8b9706fe0f6c1ee84a1150e0fe2250ca0116d9127603d85a300c2034c57282a780f601840698b13093600142a585910e4a19bc55d80ef0b35056613c8abd0835018603d849b000a01840ac8a010102163c0e7424f84f217e20acc07b00c200142a5849b11560a9c54e824f053a0562153c8ab00f60184002854b09360a9c2c8870287f325441fc42a7853a0a9a083c1070e6501860308a4100c2033c03d84a106a62c4c1bc82710562271a030c4a100f600142a5851514020d4c2d1850d00c2016c249849d1405143645584a100f60d4c1bf83bb000a14542a5835716821594286451580f600145008af30b462dc2250c00515e601ec250849b000a143e500858f0b46073a286c54b12a204041fc44a1800a152c03d849b06a6168c2c884a102b21c0a250cb9716b60efa1fcc6570caa285c328437186e2151a0acc275077605621dcc4c916e2047c00e858709410e065ed837192ce135c52d42ad82c60574490407180e20fe2153c3bb061508ee0018388813b21bc07787f480f7293c002c005157601ea002c6d306a601ec11d839701d201ec156802d04760ed41dc839709f6149c002850f013a0a9c596409d800a14441b8400580f608ec1cb83b9076a0ab41c0802d09f60a9c29380050a1a2cb2002c07b04760e5c1dc83b5055a0e0400284fb14761452002c02d09f6149c54789ab01ce2ae404e8b3b000a2baa1c0c2ad164201ea1b8c07b04760ee41da82ad1512020436a42ad84760ed41b889f484770ab424d897f047501be034806f0fe50ab615683810a221a8403d42ad89f6151400185710559000647f88451182000447c41d783ae0052350cb0704310e0603d84fb0a8a0e042b88003160e1d622b8c0030e6d0e0600182ad870222aa03dca6f00f5061e4e5818680f71b4c03d4281855211b450e82ad050208ca03dc49b06a625fc03d823b84762f3203dc35300f615c21bac27f161501ee1a984fb12fe1a84215875300f6000c2a2837503ce09c43aa4759870a1b521bac35309f6151408b80cf06ea09c450c8755870a)) (q (ReplayFast.packedGroup 6 0x3d41128be4809b01343b3837280b30e541188059079e2c9c0a580e30ae2091416c40418d8a033436684510a56182c4b28041171a1a6a020c47908a214ac30885b70c26172c2bf82b30b061bfc0de81df032a15cc36386ad094600fc0208165080a0bb42358b61016e2cc2066c1330d8a2ed4362801302660e5c18c837102720e5c1b880e3063203341dc83c0819b0e5c2a4830316062dc423780bd019a086209cc397077204e20f6cb9b043104e61c483bc826704cc367405196420142099c6d10d661af41f489f0816f08941b040518092012c54e8009003602da009c1330dde1b14009805102660e542b3800303da012c001860d0dd20d6c4568a6f12b504ce028839d00a2004c36281330a460e5400181390e621d2c3a782f70782087c537879682730e5436582f708ca26d41e0867f14de082444d41338d7a000c0f683950ace04cc1de804b025d04ce00183950ace126c0f88a990ec207f409985350a661d3c3898b35027107c61ca8567000607b40258525164e0f4453783db014602943ed849d0782003c00480bd05860af415c819104361e6c531413389ee000c1ca85670a4a036454c876103fa14d42998b3503e204cc02c84970ae216cc58041338d321a340998694827304e439f41fd95b6225a0f6c5a31421078e1de812f9156045655d807a80a31b140288115025e0e5c2a486f8825f0c641cb854b0dee1bac37785a70df5045602886fd025e014400986c500061bbc37581ed0a4a0c5c37c846503c60dfc50e8c050df61dfc37a835b08fa1bdc242811483c70c5c37d86e506b627c430f85b70b7a0c742858225044e0fdc50486f4825f014437e80510d8a004c0f1812f0dde0dfc37d835b14e6287437a412f8d8a004c02881e30dd61bbc23a89f10c4217d4372827d0df62d3c09786f483c71bf437586ef08ea25dc4f886210b621b9413e82dd025e116437a41df88aa06f40c0819680a31b140288319072e152c29186cd0d9207f435e405180260144362413986b613cc15740518da21af402881390006074c18b84f70a46077c50e83c483bf074c18b84f70a461b2c23280eb136a078c3ed83b703be1e4451f413982721b420fec3c7043d04e6001813903fa11d4291872f03060bec50e83090e550bee22a837f0e1209f416e8043134a0bec2d6878d0eea15521e2c3c506b61e9a1e2c73d078a04f43e141fd8d9a2aac5c6413980061c6c2918721043e0d6c3cb8a6f0fc104ce1ad82ae825f0b7409940cb89de1b0a028c67f019604bc028837f143a06143a5873f0efe074c09e845b007e0662028c1850e46120c0018baf0a461d2c39887130e9e0d6c204873f043e01441e3813707c21d12097c12f000607f439740cb819604e434d897706fe1a64349835b14e6287434a4139827225dc1bf874f143a113c39f413992ee0824097872f09861c82065c00301961a6c348868d0d321a3c2ea827d05ba2d5c09c86948197032c35787230dfe16044d240cb841206143568453019610bc38d4309880215e2116c909101e03bc470401380261b3a0a4c4fd0822052457840138d8a004c5e88013045a1b1414fc2f7072a2a841c486e113d227945548a9d0ed908b636880130d8a08b437c8395053e01642e9811f15860e24454429f8b2e1a12116c013053e1b1422885dd0d7a19fc24b822c853f1e2c377422d89ee0e5453a83090c2617bc2bf8b7d164e174c04a80ed0d5a2b7401c41ed89de13dc378412f89de17b2009c6c500262f3c009812f040a2e4a097c6cf025e1b4435983fd0d9904be36280130d461b44116871b0d260a7c09786c103d908b627b86b30cfe07b623f818504122cac310861d0b32153c0f6856b0d5a278411686c68813089c21a85c114990ff65ab83e9932a14b21eac4ef14c90a7e10486b108521aaa10fc1d3139d004e36786c500260c641cb89c708e21234365800508a20f0416d86cd0a56184c2e5849f07fa1b22009c6bd043e1d4410f80130dfa1d1427c83c703a6131a10fc6cf0d961acc2d289f080271af436286cf0026078636881778d96114423a8aa70d99004e18b8012814f25944d34013814e1b3c00981e10dbe1a9436d84f703a60f14263401389fa139c2f18409043e1e8c1f481770025078623b845114ea1844305858912ca27c435486dd144e077c0f083d503c6200c14f40a78d721aec34f86b709ee29d4308858903a6029c0f08b2f0d690e761ce8af28a73027c44841f1841207c2298c4d70a2d147e10181fb09a214e228ac7d50a250f6620083d88a230ff414f44c78a3e0c5c523852c813b027443b4429885214c20d0c1a1096d024e2948092898b1ec42fc87a8896b0e0c38a44b190e216fc3fb41f194ca25c40f8449189ee1afa237c561023910ee21e8443096106de2f0804a80cf019c0db4305922e0c1447543ff863e21ea1fdc3fb10f105060238225028100f60c7803c8627008c00d831287f72084085886c87eb1c2c46c43e590120eb440a438b8e72246a1bdc9ed095a12a457c4355859a2be2191c32301fe2152191c8e5020a20da18ac1c916090c3604284af06290c2e46c88450216243a182c0ef102d0b8655b830a8563252408188ce85270c8c41340c981860322041c0830525032606488ba85272c54518829285532b6c455429581062a22145c3fb0e81093e0f38214814f148c05342338892) (ReplayFast.packedGroup 6 0x3241e884b50a6627cc54e81630546076c08b850f0fc6228c1a0804f005100f607082150432000c292805107320e44003832501f20f6c0528a6f007a2b6c05181f100422ec408b8305001e04fc29981a902e202c2076c3e501de0fd2070c05107220e1415480c9915607c403d40ab815621aa058c3f5097e0f9415680ef1182157c0de404f875a229a01ec313014900a646c80291089000625f8001020e0eb442d89351196170c4964027899e136426a84dd16a1001e01e8007042a014401386a10432072c05789cd009e0324101846507b602c4076803b0d8a19ec20582ab04e20e2a064c3db0895013e0e581fc800f08640e481cb009e009c01e8051042a047c31b8bc104062b6c064800701c20bdc1f740078912000c2328525066e0cb4135875d058e09240f9879d000e108427484e281c3013c0288027043207245e084650a1a1b844ff40c9869a035c064406d88ca1494282848501c1013e013803d00a2013c0368337065a09ac10c81cb039207344e6815f1692085408f8489057a0b1c10281f30382064c23184ea80db009c02882190392073408c8b9d15421b841c4405f833a24c449281a3109d013e013803d00a20d3456d80d7043207245e0823f1399009e028805f004e0e4433d402780a200f4089802706760cac1048adb042a080c2928799009e14cc4554027807a044c08880510d4208640e581cd04122b6c0ac82d1051208541018a990bf607241c8849b01ae009c12a824105fe154436284bf00da228c15681d505d10566233833101ae099c4c0840b02b1082602883910233112c02fcadb007b00f454e83d100a208640e481cd007a0f6c0518a3300bd00f610c81cb00a200f41c8811903fb2e9c1f7403d843200f459e81fd022d00f610c81cb00a2047408b82150a1e02bc1ed833f068e102c01e85250a3e1b145d887e30a66138c0ed89f307a100f610c81cb00a2045c057840b039a009c08e834507b602c42878215040a2fac1198283041208ac01e42098a52119c59984a704f60a8c45541fd87b60f420f8c0a50146006c54540cd89fe03320f1c18f0da5077e54e81ae838314a45b2416982820a040b440c3863e030a0dec0c10ad906561a1833d009d05c605280210046108c5678bc482cb29142c34163853a0e0a061c3ff0186218a06fc0df02c6254c12f894a81bf09840b240c585ae037c06240c9847e1632063c0c70191031648080c510f5059612d8263129d058e12e82651299057e1b6836b004d05261e685908287103c2d7413d86660cac027403d807a0052096c143025a0872099c171131d03d63b0824d04d226340b4815f028103861e68b4c819b02940518a6f0159014e04085e080a31af4066805300a203844e585d900061bec29181d30e8613e409e40e1819a01444e5805301c213cc2ec813301ea1bda099c4f30a46074c09986c880a3033402983ab00a205241018b8f073e22520a4c0cd0006014c1d58051073e0d4c4fb8a7b0df6074c3a784f706b21f643c4413d8e8604ce1e3878881c30334099805300a2272c2ec800301c21c7c37583c70a46087a070c6ed0e52148c0e980e0826704cc066800300a60eac028835306b20e7c39086eb0fba1f6410f4133819a080c5c780530756000c1a98051073e0d6445240cd819a1af207ac23901e9033606686ce81c30f1c27c8788819b014407080cc81eb29ac2e2897a80a30e7402886bc8197032c2e4405180a6014407a813309ee1484366835d027a05240b1816512ca14f42168481043e1a2a0b2c5cd0bfa0ebc28582db07ee1e720b1c46506ba1f244da83f705b61814300414981ea014c2dd86ca827b1b341ae83ab04060d4c49f413380a203d4099805306ba0eac0a4413380a60eac09e82050266070413f81650e8e10c40e482ef08ce058c541856907da0e14162413d82ca1d1c1b184f70e9a04f434c4165934e18742a78a750e9903d6028816500a6158c3a7835d07561bf4291835301e90596029805107561d3c1ae814986a62eca099c4f70df617b434c40f58fc2087a028c05300a203d40998467000608144d782f5039a093a099c3ab0a52119c244827f000608cc4d7844d039a063c022813281eb1af407a800300a605240708748829316ec029413d89020dca028c05300a2000c1d583870e12010c40c81398f1a22aa028c00300a6014407083ab070e2064021871082670e145a340f58006014c3a8873101c314b430885b714d5029e09e86c680b301240258b15167a2a14006800b003e007425c8485166a1082029c053002601561018b8f112d014e36280cd17a20102026c0430e25010636786c5019a0a7c36586c5019a0a7c368805300821b1423a845100260e5453a86130b9601541e082db094606ec4cc804c80ab01341ca8b2709922df2029c6c5019a0a7c02a872d08a22ff402940558d8a004c06680e10d820a7c02a87410a5a11ec4cd405588a2014c05385ea80a711d436280cd00a60b6c17c82f30946079c40140538d8a03341ca82b313ce0f041df846f06de29bc02a80530712079c2e382890432055c0dd89f3114610541e8841704c6043c1688b308083033400986c500b20102070c39501c20bb458a838903c50386247839513ce0f041df80a508de0e2402a8053153a280c2e383d1048a05240708014819713dc06540b78c2218542db85750642)))) (q (q (q (ReplayFast.packedGroup 6 0x20e203cc0ab018e019458c80ab000214a406380651536001c03c40c7870e02aa041c48708ce020c59984b68187012c59e81ec8163135c11b40ab80ca07c4455404f809e19aa04cc7770f6a03bc3d740778c8617243204071854206ca032c02b00ca08b2036c63f09de190a032c00104060e14015807a807700ec073406189be112400081f9040605d2015c02b01560854015cadb0055013e39a862b0cda2b8c33440498c4e195c329865515c6193a015c0010406112a014c02900560f2445e4031804600940f5402f8c6218cc5bc862e8057040c07f88b08053241446280fb11bd009e25c856f096d000600380e90002009c108822d000202040138211008a00244c28896802f005c0024027804e001c07483d1042a009c014800113e62cf40068031040a1494236802b005e28746028b33092a124c2ce8acb14e100be0008029042a009c0158081009200bc3624049948a0d4c4fe81ce805f300c058402b800e03a41d283a311562cf4102852508da27cc01789890566002c144802b0102001c2998c0305462c940248335068a0dd40e781570836037c06288a310fe01dc0278b3080930c94030402783e2012410a82050a6a29bc1ed80270a4a00040f88029000e03a4182806d085627f424a81c709a60e8438281e50819009e0f8800701d201ec00383a3074a08541028001005203a42998535013207141c1802707b629bc03883250566149413f80a3001e2ca4362806506aa01860f2806081330004014806d817a0292033c81d123a03bc4784029800e03a401483d1000207340258467153a01140038079042a08142928ac109a630144ea8c03074a1b1416a87e280530004014820508ca149400381f107b6072404c89cb13aa2bec26983a104420acc53780af00ce0c3415d80e903ca00f4182806d0a12030c29b88f080db01b4193865a818714241ae822880cf001c03340af96c609fc2f8816a80cf03a40f283050c76031c07683e500ce0fd204cc001005208142328525000e07c41ed81c901d20e941d182b3064a29bc36280650442026425782ef03ca00f411483050a121284036881081330f6c10284650a4a29bc00383a505660e8c07486c5060a019407680c707ca0fd41108067908a019c460402983e202ba000c0990002001c01440af800e03a411640998fb6086203cc48709120e92036c0430c95018606186ca8093001c074807a805303a41e8400184322e6c10b8219040a07c40008527008a012c236802909da1512014c9cb0016001c0148527088222ac1028a9d000e03a460185330546087404c841b03ca1c0c330402995f62efa000c00707460e9407480af040a2a740f880e1000200a40258049162a002c004802f0daa00742928325056622ac299853500c229a40f2876912d21c0c03682288053001c1d183a501d2081429281f1153a001c45585331806018411e88a30d8a21fc02783310051000600383a5015e081407081f10cf607c400383a3074a03a4455820503e22a742998c03054608f4102800106620cd4014c01706ea07943a3874109e200a2000c88b111e059c451823d00f211b41448525056603140008b6b08360352000c16d025a000419f8347068a0374271400183ca000436240e182c226bc58a40d58e06037c17440c38836100a057c21b112e02a6068814f03d5022606881ea80e30924129406d851619c2030c34501ba0262014c0070cee18b42f68646800f001c01440518fb60f42003c05100da018400389870722112c037c203112d01b6028806d00c2001c4c383910006081433c889280db001c030898700de001c028839100c2261c03680d506fa28d42a6827104ea0ccc1958217040a22ac299853502d20e0a037c211112d01b605782050a4a001c1088051072201840898111130e1b1445580650a6614d4037819500d901be54c81af00de2b12036c0af040a001c030898700a20e6c1c88399022601b445585350a66044436280650422222c44d85251532128403884d5169a11c40998499033a0fcc33e869707ee0b7c22a835f0ba101c6028800707360e441cc80610226163c4c3806d02222a6436a80af042223dc4358205115614d4362806511162e6c292832501f2094c5628499033a2c8c580867d0d2e02240c882df037e02a422688a304aa0ada036c05100c204441c886c500ca02bc10284650936001c1cc81130b1e08440388525130e2a6436a80c31156222c299838300da2b140d2819d0cfa03845a680f5113e07544518299094a22740ad82570385038602883990cfa01840038987072222ac1c18a990daa044c1a181d511460a641a788810d0502be00380610157261c44b406180c202ac1e8406180c2000c070406180a20e4400380e102ca02bc5cd820300c102be07080ab00a20e44003824b015e0cfc1a38b9b03d601140bd81db042e1b144558525180614cc3f184e281571f6c00340a9824a048c054406f8a0a052201ec903007a2372032c0650fc500f6077880c800f001c014c8ad07b62b6c08d400781c20854101821900a20e641c88007064a1b1401e80290222044c3508a9905a2226c2fd8107010a2b2c5668983134609542ce86e702a221fc037888f055a155c055410780a20e4410c821501c2080c362803d00521a8445583830a6614940a0813d0163228c027887e80531494028832501f2) (ReplayFast.packedGroup 6 0xbc02086490e1e1c3437284ef00c9010601783c10d96010402984ef0c72019623a831080a711d422980030cc6082c2ef872f071a0c440c18721097a14fa020c0030df62e34310861f0bea16c42db85bd169e1bd423484e907be1bbc4d2838d0dd500be35786df0782010422986fd0a461f7c017838d01561c8c0c187a1051a11dc13e897c8083000c3a7402f8a461cc41ad87a5043d00860178041009200841d58b67002500865da83b70a9628e418c8b6707022f6c0fa81f715e6152407184cb09aa2c0c237802300420c3c128842302a60a641118b5300ca051409a4049809200bc02083b7140227ec5d6805301d2020431c405386e20ddc2fb8638809300bc1db8af30083001c020802f07120edc1768303053a199448d881b01de014a020c02f00820c041c44041805e0edc020838905220a6c14e81e106060bf400380cd05da0f4402480e880db02543048a130c050106017804106060bf403680cb03ce146c1fb86cb05b6114408e406d81be1d2a020c6d10756010403680830cc101b6017807f07560104036811f0172198208fc06d005e0be417986d1075601040f3851b07ee0b6c324866108ba04761f38b4280db00bc1d58041076e01b41bb85f7016b00cc073808f115901b603682a680ff0c3c1d58041076e01fc1538a4b016a0f440048a7e80ff01fc52e85f680ff01fc502402d805a12aa08dc02d0381024e0168092823300b41704117805a0dea089c02d1705041e016859a820700b438240f7805a083a01bc02d006d03d6016822081db00b42ad40e1805a069a068c02d166502be0168a50815b00b458040a9805a06b2053c02d15fd0186016844c80a723bc48d88ad140a292c5e94049805a14a40f384ff0a361474197804907d6050c22680ad031206340f140498c06183a017c02f00920e2436783c100a60e5c074838f0d7a18e435180af0d99014e1e083970866018431c86a30d96014c33f4061805a0f041cb80e90a4e121c5de820500c208b2017c04901521b3c024838913962c7c1e0838f0726029c01786b301a226ec1fb86bd0d9a19fc364831704720d6c241832881a31b2c35e80b78d9a169c36440a793962ae44ef84450d96114435e86c9062e14ac05b861101b207445ae405388a22712017ca6101a200ba024c6cf00a61b440538049078201dc33183fd0c9902ee00386388093275c02440a780a61b441c4817717321b3433f820d07d20f52029c6d100920e240cd863900a61b2c2338b99156a14b43058965017613d4364405394ea182c4b289b70a86270c33f86c90982185c3ab80a680930e2402980488197032c3654049875601041e086d10d9e0ea406580e1009219843318b9916f618a2070c72f0e5a2e645bd8692809300b427b86cb08ce2e445cc83f701c20d6c2f487e5122e109c024810510b5038634c8bd90a5902be1ad8bb680a700b41d5804107120f041d480e108ce16d44d78489156a014c05740e18d9e1b2c06fc0830da100be4e58495031200bc4cb4077875601da063c0a3014a004406340dd80f20802068c2e703da2812063c023045d030e1bb81008123261404881fa8177295433f406d811a01b205cc66307f2199a055c71305ba1c8a054c39707810266149887c811317cc016807d0ac9020e53a860b12ca269c35e408181020c8c46b810b10850206191890c80db0f44533806c80f31344298406d83ca02e456b80ba80cb15c408e402d805a1f9a023c043170900b63f48047005a0002023c047076e1fa2023c065008e01e40368adb013101b60238439099a25b41e080790afa080c036407986fe00b4061404780f207c43c3804700f305041c44047805a11041e58439079a011c58384b708361fac36540778722010200cc367003101961da87e8808f112426f8674805b00b45378bf50fb600b63c78003070a1fa40168047076a0194262404789a6133428b804701a2027c03b404789a613340168047044a137421c87870f1e15f41db8169047500b601683b50fcd00b60168077889201dc26f8200805b01e401687b7099a134c289844108722c1c25b8bf30a9901de26687e709a60ed428b87db099a1f9c26983b50a2e1e1c108878709a613343f383b50a260edc03b8441087212dc1028bf312ee012a03cc4d308820f2c1e684cd0a260f0c28b8277028e0a545de8a0e80ef01b426283b50afa133426980f680db03a41d58391002501963c784d3099a2aec4c3851680c30204029804a809f2b1c0d24027890e009a024c2c909120b0457c84b68063250c1d68944805f07142eb402b801202ea000c061000201940158049005e14ec02784d113f200c2027c529178607fc2228a3100a6167a024c02f04060002018c04b167a167a017c02f01560194000852900621e340a78297054a26c4041841301120862018c0010a52019401780c3010602ac4e58c03009208640188a0d0e061b2a024c0010a520194017802b0186020c05582a314c22fac6018007153a02044f980530bf6073c05e83dd0012124c0be80b309a20f8c0f286cb0092013c16f88a2805f01e400080ab00ca031c1528297000e00bc040806d029e0e942ad81ce80db001c365806500562a7444d80d500da01da017c065043202a410c802b00022fac03280ab0a52001c54e889b111603545cd81b708e204cc0ef819f005d0356185810501fe)) (q (ReplayFast.packedGroup 6 0x12540c48bb501422c7c0544021815a00845e780af0d950086056813b0a060ddc2c28101015a140427d80210432015431f863d0376002402886ca8043261c01088aa807702b409d850109ae149c52f838104020dc4031843f088a2ee4017803d00f6034401d40ad813213ec000406380c6161410040a982a20d22050c01d038a2d52031c18900c5000e00180d28133000c5f34071800601c2048c00301fd01de00180768117000c36b408380061a2203fc0030dc501a6001820480cb033c32e4061892212ea02ac0030cc9012600880c712b901064fd83c28023000c024839100220104223804b91561dec0804041872218e2008c003064a01040248011119a23b404580e310ba0eac48c806915aa02fc0934041800600440248672805b23b4071885d0216251a008c00307220124223400380060102006c5850e31000e001801100fe019402a802d00961bd400681150df20d5c539400d80aa0024006828f0dc9012e008802d09de001c032804b0cbe25d410589c90c462b2411a873b0e3a119400489da809700b4003804b041618e2025c07f000e012c041805501d212c2025c07f002200b402580611559012e03f80831132000c03f806506fe003c0258b3d003a1b2c23281a0810702e4081407f81fa001c02a80e9019100de08b89fb006e2bda032c021143901861ab811480bf0fc4373814b048d00561218014809b0ac448d4043870a01060038639002200b4362804108ea1a72020c0550c720044362812117c20ec4016801109de173c2e685bd12ca181c2a083f70d961f24328402d80be00b402182890ac6001c020804c8087010c01685630006001c000806114021a8c31c867f040e03ca021c02d00be041c0178a01000e19fc04181850086101a02fc5630d4500b62b1802d00be1a8c00380030d8e13a450380e90106019202fc6e50c36001c3638a1d0c6a074c06d81830f9a1b1405c80e510e900b62b1805f0dfa1b941e98011000600b403f80010a96258437b407f805a004450384cb08561a2c22786f880bf158c368807f00be02441bf800701d2020c4764091800e0f4c00880030002152c20d80e90d961004478808381b618e202fc07f000e0044365863501b6017a03fc4650012121c25983f70af100b60018b1d0059017e0e983d903062e0201bc48b006d011e20c84b8807b03540504037831600dc05481b48077017c3124035930e0242004c03514de002445540358396019c01a800100120f0c1838007095a0c0458a84a9007a25042c582110d4e035c04a803b010500f60338035000200241e18301162a2b6c03d403592ba0026033811d115a00240038a6f001e1974033811d0716019c08e80351806206c47780ef123500d601a80070d4d00d655d800f00120384033811d15760e2c25684a9011e001c0564009801203e40e48067023a2c143bc400980ce0474040803d01f2019c08e81c9039a016c2f9800b001200d403f838709b6029a01ec0f9001e011c1dd8067023a072401e81ab160a2aec04c403d81f20204153803d0be5047601780008237019c10c4115801e0f0a089c31b06a1041e144813900f6250400380e4820729bc1e140e5840603a2069c2050c35019e0e681cb01ca019c33c80d280370edc00d40fb859a03ea07fc02f070901de0178386809301dc02440fd8776003a07dc07d0205034e45580fb039a034c584811481f7039428d84af176207340e586c500cf171c00780670a350396108861a81c72a7403d40e1800e197206fc0e10006037c1c288e281bf197406f84b11496243c07d80ef1001037e32e8a9d01be292c0f240e180021974040865d01c22a7425840e194960a9a06fc65d01be0fec07f8105103d037e487865d10e203f441240cf8d02083436c40cd95da0f42057cb67000a0e5c05783bc819709fc07640c7915a02e6537800e815f2d9c002800e815b02b40734077872e01da022c9a7008902ae23b8ba88137026c0eb80e48147125c4cb40318062243a050c90f0de6239a049c0931811020e08d811280ff149423280ae80c3176400080e90b4100b60008548803709dc00d82b7005a0c4c17882bf00c101d600480a080a70f5c029406f85820382033c4af0785019600088ee80b3003c1de4049876a0122029c10709f613fc1d1405188e61442022c9c30e810036503837f06022ef4274877f167612e4242859504e60034210801d0089011e1b28369139901063ef86fc807b033c19c8379059e09e421d402f876a003a010c00f076a1392007c0070042003c1bf86ad0c721a8c06d80430081004600186cc801f00842ec8021002200f4007837f0c9211840218645030603a4232800303a60a3c0cc865f026e13a45af8059018e0f42007c37f00a211941bf8003001e011c38781d309de07bc2f68701174a1a32007c00308ca0dfc37286fb0086118414784ef0dea13a402c800f076e26d4554868b0dee29540c083c70c4217fc2bf802f0dd5014637e87df009b0134020c183080d00f602a8020805f065c0dd8ba2801f00bc00780a30ff500be59280c70ff50046010837f005e01040748003007a0044387403d81d2000c36880110df6011c33140118006014c29a853318060f441828051014a028c01e8011001e142459a842500cd014e58a822c808301bc1018adb0fb602944d98074805f000c1bf805501d2) (ReplayFast.packedGroup 5 0x261c10c404b809618e202cc5e7107a22f202ac009042d005e0bf801680a701bc03a8af680a30e9400883a8809f046c3654047808e1b2a004c0090d95011624d80708083021c365403d893602f201bc1dd0d9500d605386ca80571864365402185fe1b2a00bc4b90d95001600b8021000a00042a34027920e2144082893c804b05bc04a811109ae04c40a687b9056a28aa00bc00709f6005c0028b7e803f08540058218802f000c5278017066a0e6c27d8545088a277c4e5806d00f6037200bc0051396277c527839b003e006458f84fb0a8a124c22284370856002c0aa8219004a080426884e10a260d441368016804b00142c280430aee1dcc314401f800a010c10a80351125005e2898351141e26345ac401580d622e2009cb05042d0036087800c8017002c00a80130132084403480170a5203e400f843f004a1c6410085e500f20002012ca9d161e02440978bb10db1005e0218050801701a40048099000200540098099042203e400581890a0e005c0908903004a00641a580790402014c48c402581f20e9c01d82cb058206a454e8913122a23e4404825900e605742c9887f0182023446040178376022c365845f08ea005c030401f81f6022200ac0090029005e22880190a360fdc53a89a1082900560038017002a198c02a801f0cc2114410881bb004a184c30585cb12ca105402289c307ee196400c851a804b29d402a401f802a198c02a82110f46007c22884570ce1007e00b80550cba06ec365852b0c26182c2e58965015610544d3864d07ee157200bc0130c85005600a80988027026400980158a0e0002005c0bd0015004e00980ad0855004e003801300ce2bec31f81cd00760c5402d802b0e31004e00380150026198c3a38017003e02b42a2401f8132001c2938437088a110c24980f5007a2c1c0218bb1010a09bc08c40139396084400f8012802b084439a8015003f005c36540159396004e3c2851b09ce05f420f81ce801f015c00a400d806614ba005c00b007a1824080400b81f202f4582807d18021c62002c013000a28045da89cb0276149c0e4800f009e003401b8af701d606c40058ac48027001424a8ab913962eb409d86cb0d7a02dc359400f800a2ed424a89cb0276007c012805d030d003600284951572272c25b8027097205cc0d8400587562eb400283970a8e00840094005975a04ec00289d50c7201044c8800c800b1b2c5d6800500b20e5c31c8bad000a028409d80f9001e00f41bb8772808303e402040a1827603e4007802f0a8e010601e802101d1003e007804080f728545e38a1280a324645eb89468077030c01e4021807602b409d85010042))) (q (q (ReplayFast.packedGroup 4 0x258c01f8019006a018c020800f005617da007c0110016000400780210f5900a60028011001a004c00380670002007c01281d9040210fc01b83a4804b18e44c28a13019a0792009c055001a004c0fd81d9017603e401480b314260092009c00d005a001c009402d8176004407c810d0057285400f40118022001c31c8067016a1de2012c03d04250046006802f000e004431c803b005a0a14025401985d61aba007c04f03d2011a006c00f00920032007c00d000e003c00c8377004a00bc003804a804b001c02686388033001c0c4800500ce080454e802f0752162c16080b10229003e0038639031201b40038639001a0ddc2fb802f0ee500360038005001e0064006837700c10066006800f0066001400383a301ce023c02188a8801b003c006804315b622a2006c005000e18e400789ab163e0624294800100a2125c0068a0b01ee076404d843d137a00e402c81b9004a02cc15a894100360b4a006c49709fe002c00c80a3007200341658112801f001c0c4800500ce2fac4d98201000201441d1800b09a2135c27081d9092e028c14380ed001e00643ad8a9d00ae0b2c28a809300be00ac022858a80d701ac03f406d8402025c0f2406b841a020a034c02f00cf18e404080691496019a034ca9d07a1019e153863880c318e41d185f680bb) (ReplayFast.packedGroup 3 0x292008c00d0a52003c00680f901be048400f803102fe19ba007c0f900ce300c2588a4b00a60792006c00d000e18e400c800f15da0352007c00f000a00440068013000e019431c806b0242117c29586150aa6006403383b305ca0b8c1d88357000215d4005801d03b2009428386390af605e40108a4b01e2042400a4021825202740628592803b0014008800d0026001c0328639003204840058201031e008402d801d025623da010c0d50c710066002800d000e18e4035801100ca117c29586150aea048406c80f0801f00140068013000e18e4035845f0022019429586150aea04840058529005203640fa81f7145e)) (q (ReplayFast.packedGroup 2 0x1dc00d805100c2032c11e841c80270044005800f01f20034582818914da2242000c011001a00044a44011802200344a34011805e00344a4400f81f2003c034867301f2292c0068898801f03e400680df0242242c07c806700220024000800d01be14a4007804f002e00c2008c00d0022002c4d98891007a) (q (ReplayFast.packedGroup 1 0x440058009001e0034000803d0a710006009801100160004007800d000a282c0e284d109ae062407c85291122009c52589871576027c3b985190046) (ReplayFast.packedGroup 0 0xe18e4001800f00020174006889a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15662 : (runProg 6 (evenMask 217) (s15662,get4 s15662 0) p15662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h26 h27 h45 h46 h47 h64 h78 h80 h86 h90 h91 h95 h96 h106 h109 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4337 u27 27) u45 45) u91 91) u109 109)
  have u66 := (R (R (R (R Z4338 u27 27) u45 45) u91 91) u109 109)
  have u3 := (R (R (R (R Z4339 u27 27) u45 45) u91 91) u109 109)
  have u67 := (R (R (R (R Z4340 u27 27) u45 45) u91 91) u109 109)
  have u14 := (R (R (R (R (R Z4805 u27 27) u45 45) u78 78) u91 91) u109 109)
  have u22 := (R (R (R (R (R Z5094 u27 27) u45 45) u86 86) u91 91) u109 109)
  have u42 := (R (R (R (R (R Z5465 u27 27) u45 45) u91 91) u106 106) u109 109)
  have u10 := (R u42 (R u26 (R u14 Z459 14) 26) 42)
  have u30 := (R u26 (R u22 (R u14 Z1517 14) 22) 26)
  have u58 := (R u57 (R u42 (R u26 Z2956 26) 42) 57)
  have good : Claims4 f s15662 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6755 u95 95),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1499 u95 95),Z2677,Z3860⟩,⟨⟨(R u68 Z372 68),(R (R (R Z7094 u10 10) u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u117 Z1903 117),(R u53 Z2821 53),(R (R Z5215 u27 27) u91 91)⟩,⟨⟨Z710,(R Z7439 u80 80),Z710,Z710⟩,Z2070,(R u121 Z3036 121),(R (R Z5655 u45 45) u109 109)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R (R Z2395 u106 106) u109 109),Z3533,(R (R Z6110 u10 10) u80 80)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z6886 u10 10) u80 80),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u65 Z1698 65),Z2716,Z3884⟩,⟨⟨(R (R (R Z490 u66 66) u90 90) u106 106),(R (R Z7159 u10 10) u46 46),(R (R (R Z490 u66 66) u90 90) u106 106),(R (R (R Z490 u66 66) u90 90) u106 106)⟩,Z1967,(R Z2881 u64 64),(R (R Z5422 u27 27) u91 91)⟩,⟨⟨(R u14 Z762 14),(R (R Z7500 u64 64) u128 128),(R u14 Z762 14),(R u14 Z762 14)⟩,(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58),(R u57 (R u53 Z3116 53) 57),(R (R Z5729 u45 45) u109 109)⟩,⟨Z1137,(R Z2449 u109 109),Z3596,Z6269⟩⟩,⟨⟨⟨(R u22 (R u14 Z242 14) 22),(R Z6940 u80 80),(R u22 (R u14 Z242 14) 22),(R u22 (R u14 Z242 14) 22)⟩,Z1799,(R u117 Z2742 117),(R (R Z4964 u27 27) u91 91)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,Z2012,(R u57 Z2922 57),(R (R Z5476 u27 27) u91 91)⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,Z2230,(R (R Z3234 u47 47) u64 64),(R (R Z5828 u45 45) u109 109)⟩,⟨(R u22 Z1198 22),(R (R Z2505 u80 80) u128 128),Z3713,(R (R Z6490 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z332 u67 67),(R (R Z7036 u64 64) u128 128),(R Z332 u67 67),(R Z332 u67 67)⟩,(R u4 Z1836 4),(R u53 (R u22 Z2763 22) 53),(R (R Z5032 u45 45) u109 109)⟩,⟨⟨Z637,(R (R (R Z7361 u30 30) u64 64) u128 128),Z637,Z637⟩,Z2044,(R u121 Z2944 121),(R (R Z5507 u27 27) u91 91)⟩,⟨⟨(R u4 Z982 4),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,(R u42 Z2258 42),Z3359,Z5974⟩,⟨(R (R (R u26 (R Z1313 u10 10) 26) u30 30) u58 58),Z2608,Z3789,(R (R Z6685 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1568,Z2694,Z3868⟩,⟨⟨Z387,(R Z7111 u10 10),Z387,Z387⟩,Z1924,(R u117 Z2835 117),(R (R Z5220 u27 27) u91 91)⟩,⟨⟨Z717,(R (R (R (R Z7452 u30 30) u64 64) u80 80) u128 128),Z717,Z717⟩,Z2076,Z3072,(R (R Z5672 u45 45) u109 109)⟩,⟨(R u117 Z1064 117),(R (R (R Z2399 u78 78) u106 106) u109 109),Z3566,(R Z6142 u10 10)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z6900 u10 10) u64 64) u128 128),(R u1 Z186 1),(R u1 Z186 1)⟩,(R Z1735 u2 2),(R u53 Z2722 53),(R (R Z4929 u45 45) u109 109)⟩,⟨⟨(R Z515 u3 3),(R (R (R Z7167 u10 10) u46 46) u47 47),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1972,Z2895,(R (R Z5430 u27 27) u91 91)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2210 u47 47),(R u121 (R u117 Z3149 117) 121),Z5744⟩,⟨Z1161,(R Z2453 u109 109),Z3633,(R Z6278 u46 46)⟩⟩,⟨⟨⟨(R (R (R Z279 u66 66) u78 78) u86 86),(R (R Z6970 u64 64) u128 128),(R (R (R Z279 u66 66) u78 78) u86 86),(R (R (R Z279 u66 66) u78 78) u86 86)⟩,Z1808,(R u117 Z2748 117),(R (R Z4994 u45 45) u109 109)⟩,⟨⟨(R u4 Z566 4),(R (R Z7282 u64 64) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,Z2018,(R (R u57 Z2929 57) u58 58),(R (R (R (R Z5483 u27 27) u45 45) u91 91) u109 109)⟩,⟨⟨Z947,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z947,Z947⟩,Z2235,(R (R Z3261 u95 95) u128 128),(R (R Z5833 u45 45) u109 109)⟩,⟨(R u96 Z1217 96),(R u57 (R u53 Z2524 53) 57),Z3729,(R (R (R Z6568 u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z7050 u10 10) u47 47),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u68 Z1851 68),(R u117 Z2784 117),Z5036⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z7387 u64 64) u128 128),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,Z2053,(R u121 Z2977 121),Z5529⟩,⟨(R u4 Z989 4),Z2275,Z3425,Z6002⟩,⟨(R u96 Z1439 96),Z2634,Z3823,(R (R (R Z6706 u47 47) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1643 96),Z2701,Z3876⟩,⟨⟨(R u65 Z421 65),(R (R (R Z7128 u10 10) u30 30) u95 95),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1952,(R u117 Z2845 117),Z5267⟩,⟨⟨Z744,(R (R (R Z7467 u64 64) u80 80) u128 128),Z744,Z744⟩,Z2080,Z3098,(R (R Z5685 u45 45) u109 109)⟩,⟨(R Z1070 u86 86),Z2434,Z3581,(R (R Z6157 u10 10) u47 47)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z6908 u95 95),(R u65 Z208 65),(R u65 Z208 65)⟩,(R Z1761 u66 66),(R u53 Z2732 53),Z4935⟩,⟨⟨Z532,(R Z7178 u30 30),Z532,Z532⟩,Z1976,(R Z2906 u128 128),(R (R Z5455 u27 27) u91 91)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2220,(R (R (R Z3183 u30 30) u46 46) u58 58),(R (R Z5795 u45 45) u109 109)⟩,⟨(R Z1177 u95 95),(R (R (R Z2477 u46 46) u47 47) u64 64),Z3675,(R (R Z6334 u46 46) u80 80)⟩⟩,⟨⟨⟨Z315,(R (R Z6998 u30 30) u47 47),Z315,Z315⟩,(R Z1816 u67 67),(R u53 Z2755 53),Z5007⟩,⟨⟨(R u68 Z586 68),(R (R Z7292 u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,Z2025,(R u121 Z2934 121),(R (R (R (R Z5487 u27 27) u45 45) u91 91) u109 109)⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,Z2239,Z3333,(R (R Z5837 u45 45) u109 109)⟩,⟨Z1235,(R u121 (R u117 Z2551 117) 121),Z3761,(R (R Z6650 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z7059 u10 10) u95 95),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u68 Z1859 68),Z2806,Z5043⟩,⟨⟨(R (R (R u14 (R Z675 u10 10) 14) u30 30) u46 46),(R (R Z7397 u64 64) u128 128),(R (R (R u14 (R Z675 u10 10) 14) u30 30) u46 46),(R (R (R u14 (R Z675 u10 10) 14) u30 30) u46 46)⟩,Z2060,(R u57 Z3001 57),Z5556⟩,⟨(R u68 Z1004 68),Z2287,Z3451,(R Z6018 u47 47)⟩,⟨(R Z1471 u30 30),Z2661,Z3830,Z6725⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2710,Z3880⟩,⟨⟨(R u65 Z428 65),(R (R (R Z7141 u10 10) u46 46) u95 95),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1961,Z2857,(R (R Z5289 u45 45) u109 109)⟩,⟨⟨(R Z753 u80 80),(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),(R Z753 u80 80),(R Z753 u80 80)⟩,(R u121 Z2123 121),Z3102,Z5701⟩,⟨(R (R u22 Z1101 22) u30 30),Z2445,Z3591,(R (R (R Z6166 u10 10) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z6931 u64 64) u128 128),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1782,(R u117 Z2738 117),(R (R (R (R Z4958 u27 27) u45 45) u91 91) u109 109)⟩,⟨⟨(R (R Z544 u67 67) u91 91),(R Z7190 u80 80),(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,Z2007,(R Z2910 u128 128),(R (R Z5462 u27 27) u91 91)⟩,⟨⟨(R u26 (R u22 Z869 22) 26),(R (R Z7722 u64 64) u128 128),(R u26 (R u22 Z869 22) 26),(R u26 (R u22 Z869 22) 26)⟩,Z2224,(R Z3206 u128 128),(R (R Z5823 u45 45) u109 109)⟩,⟨(R Z1181 u95 95),Z2485,Z3707,Z6358⟩⟩,⟨⟨⟨Z327,(R (R Z7026 u64 64) u128 128),Z327,Z327⟩,(R u4 Z1825 4),(R u53 Z2759 53),Z5024⟩,⟨⟨Z599,(R (R (R Z7306 u64 64) u80 80) u128 128),Z599,Z599⟩,Z2029,(R u121 Z2940 121),(R (R Z5493 u27 27) u91 91)⟩,⟨⟨(R u4 Z973 4),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u42 Z2243 42),Z3352,(R Z5958 u10 10)⟩,⟨(R u121 Z1280 121),(R Z2582 u58 58),Z3776,(R Z6677 u47 47)⟩⟩,⟨⟨⟨(R u4 Z353 4),(R (R (R Z7073 u10 10) u80 80) u95 95),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u68 Z1864 68),(R u53 Z2810 53),(R (R Z5208 u27 27) u91 91)⟩,⟨⟨Z705,(R (R (R Z7422 u64 64) u80 80) u128 128),Z705,Z705⟩,Z2065,(R u57 Z3013 57),(R (R Z5562 u45 45) u109 109)⟩,⟨(R u68 Z1012 68),(R Z2292 u106 106),Z3501,(R Z6030 u10 10)⟩,⟨(R Z1495 u95 95),Z2667,Z3841,(R (R Z6744 u10 10) u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z6763 u64 64) u128 128),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u96 Z1530 96),Z2678,Z3861⟩,⟨⟨(R u68 Z373 68),(R Z7095 u10 10),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u117 Z1907 117),(R u53 Z2822 53),(R (R Z5216 u27 27) u91 91)⟩,⟨⟨Z711,(R (R (R Z7443 u64 64) u80 80) u128 128),Z711,Z711⟩,Z2071,(R u121 Z3037 121),Z5657⟩,⟨(R u53 (R u22 Z1032 22) 53),(R (R (R Z2396 u78 78) u106 106) u109 109),Z3534,(R Z6122 u10 10)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z6889 u10 10),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1706,Z2717,Z3886⟩,⟨⟨(R (R (R (R Z491 u66 66) u78 78) u90 90) u106 106),(R (R (R Z7162 u10 10) u64 64) u128 128),(R (R (R (R Z491 u66 66) u78 78) u90 90) u106 106),(R (R (R (R Z491 u66 66) u78 78) u90 90) u106 106)⟩,Z1968,(R Z2883 u64 64),(R (R (R (R Z5423 u27 27) u45 45) u91 91) u109 109)⟩,⟨⟨(R u14 Z771 14),(R Z7574 u46 46),(R u14 Z771 14),(R u14 Z771 14)⟩,(R (R (R u42 (R Z2162 u10 10) 42) u46 46) u58 58),(R u57 (R u53 Z3123 53) 57),(R (R Z5731 u45 45) u109 109)⟩,⟨Z1146,(R Z2450 u109 109),Z3606,Z6270⟩⟩,⟨⟨⟨(R u22 (R u14 Z248 14) 22),(R (R Z6943 u47 47) u80 80),(R u22 (R u14 Z248 14) 22),(R u22 (R u14 Z248 14) 22)⟩,Z1802,(R u117 Z2744 117),(R (R Z4965 u27 27) u91 91)⟩,⟨⟨(R u4 Z555 4),(R (R Z7237 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,Z2013,(R u57 Z2926 57),(R (R Z5478 u27 27) u91 91)⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z7786 u64 64) u95 95) u128 128),(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,Z2232,(R (R Z3235 u47 47) u64 64),(R (R Z5829 u45 45) u109 109)⟩,⟨(R Z1207 u32 32),(R (R Z2506 u80 80) u128 128),Z3715,Z6514⟩⟩,⟨⟨⟨(R Z333 u67 67),(R (R Z7038 u10 10) u80 80),(R Z333 u67 67),(R Z333 u67 67)⟩,(R u4 Z1837 4),(R u117 Z2780 117),(R (R Z5033 u45 45) u109 109)⟩,⟨⟨Z639,(R (R Z7366 u46 46) u95 95),Z639,Z639⟩,Z2047,(R u121 Z2945 121),(R (R Z5508 u27 27) u91 91)⟩,⟨(R u4 Z984 4),Z2267,Z3385,Z5978⟩,⟨Z1394,Z2610,Z3801,(R (R Z6686 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6828 u64 64) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1569,Z2697,Z3873⟩,⟨⟨(R u1 Z398 1),(R (R (R Z7117 u10 10) u64 64) u128 128),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1945 u46 46),(R u117 Z2836 117),(R (R Z5227 u45 45) u109 109)⟩,⟨⟨Z719,(R (R (R Z7457 u46 46) u80 80) u95 95),Z719,Z719⟩,Z2077,(R (R Z3073 u58 58) u64 64),(R (R Z5680 u45 45) u109 109)⟩,⟨(R u117 Z1065 117),(R (R Z2400 u78 78) u106 106),Z3568,(R Z6146 u10 10)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6901,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1739,(R u53 Z2725 53),Z4930⟩,⟨⟨(R (R Z518 u3 3) u27 27),(R (R (R (R Z7169 u10 10) u46 46) u64 64) u128 128),(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,Z1973,Z2897,(R (R Z5445 u27 27) u91 91)⟩,⟨⟨(R u65 Z843 65),(R (R Z7622 u64 64) u128 128),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2216,(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R Z5790 u45 45) u109 109)⟩,⟨Z1165,Z2454,Z3651,(R Z6284 u47 47)⟩⟩,⟨⟨⟨(R (R (R Z280 u66 66) u78 78) u86 86),Z6976,(R (R (R Z280 u66 66) u78 78) u86 86),(R (R (R Z280 u66 66) u78 78) u86 86)⟩,(R Z1813 u67 67),(R u117 Z2749 117),Z4999⟩,⟨⟨(R u68 Z574 68),(R (R Z7286 u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,Z2021,(R u121 Z2930 121),(R (R (R (R Z5484 u27 27) u45 45) u91 91) u109 109)⟩,⟨⟨Z956,Z7803,Z956,Z956⟩,Z2236,(R Z3263 u95 95),(R (R Z5834 u45 45) u109 109)⟩,⟨(R u96 Z1226 96),(R u121 (R u117 Z2538 117) 121),Z3756,(R (R Z6592 u47 47) u95 95)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R (R Z7052 u10 10) u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u68 Z1853 68),(R u117 Z2785 117),Z5038⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z7391 u64 64) u128 128),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,Z2056,(R (R Z2998 u90 90) u106 106),(R (R Z5534 u45 45) u109 109)⟩,⟨(R u4 Z990 4),Z2276,Z3427,Z6006⟩,⟨(R (R Z1444 u90 90) u91 91),Z2645,Z3826,(R (R Z6710 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6868 u64 64) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2703,Z3877⟩,⟨⟨(R u65 Z422 65),(R (R (R Z7133 u10 10) u30 30) u46 46),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1954,(R u117 Z2846 117),(R (R Z5277 u45 45) u109 109)⟩,⟨⟨Z746,(R (R (R Z7473 u64 64) u80 80) u128 128),Z746,Z746⟩,Z2081,(R Z3099 u128 128),(R (R Z5686 u45 45) u109 109)⟩,⟨(R u22 Z1088 22),Z2435,Z3585,(R (R Z6158 u10 10) u47 47)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z6916 u64 64) u128 128),(R u65 Z212 65),(R u65 Z212 65)⟩,(R (R Z1762 u66 66) u106 106),(R u53 Z2735 53),Z4936⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R Z7179 u95 95),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,Z1977,(R Z2907 u128 128),(R (R (R (R Z5456 u27 27) u45 45) u91 91) u109 109)⟩,⟨⟨(R u65 Z854 65),(R (R Z7677 u64 64) u128 128),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2221,Z3203,(R (R Z5817 u45 45) u109 109)⟩,⟨Z1178,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3677,(R (R Z6340 u47 47) u80 80)⟩⟩,⟨⟨⟨Z316,(R (R Z7005 u46 46) u95 95),Z316,Z316⟩,(R Z1817 u67 67),(R u53 Z2756 53),Z5008⟩,⟨⟨(R u68 Z587 68),(R (R Z7297 u30 30) u80 80),(R u68 Z587 68),(R u68 Z587 68)⟩,Z2026,(R u121 Z2936 121),(R (R Z5488 u27 27) u91 91)⟩,⟨⟨(R (R Z968 u67 67) u91 91),Z7835,(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,Z2240,Z3337,Z5838⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2560,Z3762,Z6654⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R Z7064 u10 10) u46 46),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u68 Z1860 68),(R u53 Z2807 53),Z5044⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z7399 u80 80),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,Z2061,(R u57 Z3002 57),(R (R Z5559 u45 45) u109 109)⟩,⟨(R u68 Z1006 68),(R Z2289 u106 106),Z3454,Z6022⟩,⟨(R Z1472 u30 30),Z2663,Z3833,(R (R Z6730 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u68 Z168 68),(R u68 Z168 68)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2713,Z3881⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z7144 u10 10) u64 64) u95 95) u128 128),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1964,Z2859,(R (R Z5291 u45 45) u109 109)⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R (R (R (R Z7487 u47 47) u64 64) u80 80) u128 128),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,(R u121 Z2125 121),(R Z3103 u128 128),(R (R Z5717 u45 45) u109 109)⟩,⟨Z1129,Z2446,Z3593,(R Z6222 u47 47)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z6934 u80 80),(R u65 Z219 65),(R u65 Z219 65)⟩,(R Z1787 u3 3),(R u117 Z2739 117),(R (R Z4959 u27 27) u91 91)⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R Z7191 u80 80),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,Z2008,(R Z2911 u128 128),(R (R Z5463 u27 27) u91 91)⟩,⟨⟨(R u26 (R u22 Z875 22) 26),(R (R Z7726 u64 64) u128 128),(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,Z2225,Z3209,(R (R Z5824 u45 45) u109 109)⟩,⟨Z1182,Z2491,Z3708,Z6394⟩⟩,⟨⟨⟨(R Z328 u67 67),(R (R Z7030 u64 64) u128 128),(R Z328 u67 67),(R Z328 u67 67)⟩,(R u4 Z1831 4),(R u53 (R u22 Z2760 22) 53),Z5026⟩,⟨⟨(R u14 Z602 14),(R (R Z7342 u64 64) u128 128),(R u14 Z602 14),(R u14 Z602 14)⟩,Z2030,(R u121 Z2941 121),(R (R Z5495 u27 27) u91 91)⟩,⟨⟨(R u4 Z976 4),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u42 Z2245 42),Z3353,Z5962⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z2585 u58 58),Z3778,(R Z6678 u47 47)⟩⟩,⟨⟨⟨(R u68 Z361 68),(R (R Z7077 u10 10) u80 80),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1865,(R u53 Z2817 53),(R (R Z5210 u27 27) u91 91)⟩,⟨⟨Z706,(R Z7423 u80 80),Z706,Z706⟩,Z2066,(R u121 Z3026 121),(R (R Z5563 u45 45) u109 109)⟩,⟨(R u68 Z1013 68),Z2293,Z3503,Z6078⟩,⟨(R Z1496 u95 95),Z2668,Z3854,(R (R Z6745 u10 10) u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6781 u80 80),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z1551 u78 78) u86 86) u90 90),Z2683,Z3863⟩,⟨⟨(R u68 Z379 68),(R (R (R Z7106 u10 10) u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u117 Z1909 117),(R u117 Z2833 117),(R (R Z5218 u27 27) u91 91)⟩,⟨⟨Z713,(R (R (R Z7444 u30 30) u80 80) u95 95),Z713,Z713⟩,Z2072,(R u121 Z3039 121),Z5660⟩,⟨(R u53 Z1038 53),(R (R (R Z2397 u78 78) u106 106) u109 109),Z3550,(R Z6126 u10 10)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z6892 u10 10) u95 95),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1712,Z2718,(R (R Z4922 u27 27) u91 91)⟩,⟨⟨(R (R (R (R Z492 u66 66) u78 78) u90 90) u106 106),(R (R Z7164 u10 10) u47 47),(R (R (R (R Z492 u66 66) u78 78) u90 90) u106 106),(R (R (R (R Z492 u66 66) u78 78) u90 90) u106 106)⟩,Z1970,Z2891,(R (R Z5427 u27 27) u91 91)⟩,⟨⟨(R u14 Z773 14),(R (R Z7577 u64 64) u128 128),(R u14 Z773 14),(R u14 Z773 14)⟩,Z2189,(R u121 (R u117 Z3136 117) 121),Z5732⟩,⟨Z1156,(R Z2451 u109 109),Z3613,Z6273⟩⟩,⟨⟨⟨(R (R (R Z275 u66 66) u78 78) u86 86),(R (R (R Z6945 u64 64) u80 80) u128 128),(R (R (R Z275 u66 66) u78 78) u86 86),(R (R (R Z275 u66 66) u78 78) u86 86)⟩,Z1803,(R u117 Z2745 117),(R (R Z4971 u45 45) u109 109)⟩,⟨⟨(R u4 Z563 4),(R (R Z7248 u30 30) u95 95),(R u4 Z563 4),(R u4 Z563 4)⟩,Z2014,(R u57 Z2927 57),(R (R (R (R Z5481 u27 27) u45 45) u91 91) u109 109)⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z7790 u64 64) u95 95) u128 128),(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,Z2233,(R (R Z3259 u95 95) u128 128),(R (R Z5831 u45 45) u109 109)⟩,⟨(R u96 Z1213 96),(R u57 (R u53 Z2512 53) 57),Z3718,Z6526⟩⟩,⟨⟨⟨Z334,(R Z7042 u10 10),Z334,Z334⟩,(R u4 Z1838 4),(R u117 Z2781 117),(R (R Z5034 u45 45) u109 109)⟩,⟨⟨(R Z646 u78 78),(R (R Z7367 u47 47) u95 95),(R Z646 u78 78),(R Z646 u78 78)⟩,Z2050,(R u121 Z2973 121),(R (R Z5524 u45 45) u109 109)⟩,⟨(R u4 Z986 4),Z2273,Z3390,Z5986⟩,⟨(R (R Z1419 u27 27) u32 32),Z2611,Z3806,(R (R Z6688 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6838 u64 64) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1573,Z2698,Z3874⟩,⟨⟨(R u65 Z415 65),(R Z7123 u10 10),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1948 u46 46),(R u117 Z2843 117),(R (R Z5250 u45 45) u109 109)⟩,⟨⟨Z722,(R (R (R Z7458 u47 47) u80 80) u95 95),Z722,Z722⟩,Z2078,Z3092,(R (R Z5683 u45 45) u109 109)⟩,⟨(R u117 Z1067 117),Z2432,Z3569,(R Z6150 u10 10)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z6902 u80 80),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1750,(R u53 Z2726 53),Z4933⟩,⟨⟨Z523,(R (R (R (R Z7171 u10 10) u47 47) u64 64) u128 128),Z523,Z523⟩,Z1974,Z2901,(R (R (R (R Z5446 u27 27) u45 45) u91 91) u109 109)⟩,⟨⟨(R u65 Z845 65),(R (R Z7626 u64 64) u128 128),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2217,(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),(R (R Z5792 u45 45) u109 109)⟩,⟨Z1174,Z2472,Z3671,Z6286⟩⟩,⟨⟨⟨(R Z302 u3 3),(R Z6978 u46 46),(R Z302 u3 3),(R Z302 u3 3)⟩,(R Z1814 u67 67),(R u117 Z2752 117),(R (R Z5004 u45 45) u109 109)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,Z2023,(R u121 Z2932 121),(R (R (R (R Z5485 u27 27) u45 45) u91 91) u109 109)⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z7806,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,Z2237,Z3317,(R (R Z5835 u45 45) u109 109)⟩,⟨(R u96 Z1228 96),(R u121 (R u117 Z2544 117) 121),Z3758,(R (R Z6626 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z7053 u10 10) u80 80),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u68 Z1854 68),(R u117 Z2787 117),Z5040⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z7394 u46 46) u64 64) u128 128),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,Z2058,Z2999,Z5539⟩,⟨(R u68 Z999 68),Z2278,Z3428,Z6010⟩,⟨(R Z1469 u30 30),Z2649,Z3827,(R Z6716 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z6873 u64 64) u128 128),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2704,Z3878⟩,⟨⟨(R u65 Z424 65),(R (R (R Z7134 u10 10) u30 30) u47 47),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1955,(R u117 Z2847 117),(R (R Z5286 u45 45) u109 109)⟩,⟨⟨Z749,(R (R (R Z7478 u64 64) u80 80) u128 128),Z749,Z749⟩,Z2082,(R Z3100 u128 128),Z5687⟩,⟨(R (R u22 Z1098 22) u30 30),Z2436,Z3586,(R Z6162 u10 10)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z6923 u95 95),(R u65 Z213 65),(R u65 Z213 65)⟩,(R (R Z1763 u66 66) u106 106),(R u53 Z2736 53),(R (R Z4954 u27 27) u91 91)⟩,⟨⟨(R Z541 u67 67),(R (R Z7187 u64 64) u128 128),(R Z541 u67 67),(R Z541 u67 67)⟩,Z1984,Z2908,(R (R Z5458 u27 27) u91 91)⟩,⟨⟨Z859,(R (R Z7681 u64 64) u128 128),Z859,Z859⟩,Z2222,Z3204,(R (R Z5820 u45 45) u109 109)⟩,⟨(R Z1179 u95 95),Z2481,Z3691,(R (R (R Z6346 u64 64) u80 80) u128 128)⟩⟩,⟨⟨⟨Z322,(R (R Z7006 u47 47) u95 95),Z322,Z322⟩,Z1818,(R u53 (R u22 Z2757 22) 53),Z5009⟩,⟨⟨(R u68 Z592 68),(R (R Z7298 u80 80) u95 95),(R u68 Z592 68),(R u68 Z592 68)⟩,Z2027,(R u121 Z2937 121),(R (R Z5489 u27 27) u91 91)⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R (R Z7839 u46 46) u64 64) u128 128),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z2241,Z3341,Z5854⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2576,Z3763,Z6666⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R (R Z7067 u10 10) u64 64) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,(R u68 Z1862 68),(R u53 Z2808 53),Z5048⟩,⟨⟨(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46),(R Z7400 u80 80),(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46),(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46)⟩,Z2062,(R u57 Z3010 57),(R (R Z5560 u45 45) u109 109)⟩,⟨(R u68 Z1008 68),(R Z2290 u106 106),Z3456,(R (R Z6025 u64 64) u128 128)⟩,⟨Z1479,Z2665,Z3837,(R Z6737 u10 10)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),(R (R Z6883 u64 64) u128 128),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u1 Z1663 1),Z2714,Z3882⟩,⟨⟨(R u65 Z431 65),(R (R (R Z7151 u10 10) u64 64) u128 128),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1965,Z2878,Z5303⟩,⟨⟨(R (R Z755 u80 80) u95 95),(R (R (R Z7488 u64 64) u80 80) u128 128),(R (R Z755 u80 80) u95 95),(R (R Z755 u80 80) u95 95)⟩,(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z3104 u128 128),(R (R Z5726 u45 45) u109 109)⟩,⟨Z1134,Z2447,Z3594,Z6250⟩⟩,⟨⟨⟨Z225,(R (R Z6936 u30 30) u80 80),Z225,Z225⟩,(R Z1789 u3 3),(R u117 Z2740 117),(R (R Z4961 u27 27) u91 91)⟩,⟨⟨Z546,(R (R Z7192 u30 30) u80 80),Z546,Z546⟩,Z2010,(R u57 Z2920 57),(R (R (R (R Z5473 u27 27) u45 45) u91 91) u109 109)⟩,⟨⟨(R u26 (R u22 Z882 22) 26),(R (R (R Z7738 u30 30) u47 47) u95 95),(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,Z2226,(R (R Z3232 u47 47) u64 64),(R (R Z5825 u45 45) u109 109)⟩,⟨(R u22 Z1186 22),(R (R Z2503 u80 80) u128 128),Z3710,(R (R Z6398 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z329 u67 67),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z329 u67 67),(R Z329 u67 67)⟩,(R u4 Z1833 4),(R u53 Z2761 53),(R (R Z5029 u45 45) u109 109)⟩,⟨⟨(R u14 Z605 14),(R (R Z7352 u64 64) u128 128),(R u14 Z605 14),(R u14 Z605 14)⟩,Z2033,(R u121 Z2942 121),(R (R Z5498 u27 27) u91 91)⟩,⟨⟨(R u4 Z978 4),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2248,Z3355,Z5966⟩,⟨(R (R (R u26 Z1310 26) u30 30) u58 58),Z2598,Z3780,(R Z6679 u47 47)⟩⟩,⟨⟨⟨(R u68 Z366 68),(R (R (R Z7079 u10 10) u47 47) u80 80),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u53 Z1874 53),(R u53 Z2818 53),(R (R Z5211 u27 27) u91 91)⟩,⟨⟨Z707,(R Z7428 u80 80),Z707,Z707⟩,Z2067,(R u121 Z3027 121),(R (R Z5565 u45 45) u109 109)⟩,⟨(R u68 Z1015 68),(R Z2294 u106 106),Z3530,(R (R Z6098 u64 64) u128 128)⟩,⟨(R Z1497 u95 95),Z2671,Z3858,(R (R (R Z6747 u10 10) u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z6787 u80 80),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1567,Z2693,Z3866⟩,⟨⟨(R Z384 u80 80),(R (R Z7109 u10 10) u95 95),(R Z384 u80 80),(R Z384 u80 80)⟩,(R u117 Z1913 117),(R u117 Z2834 117),(R (R Z5219 u27 27) u91 91)⟩,⟨⟨Z716,(R (R (R Z7450 u30 30) u47 47) u80 80),Z716,Z716⟩,Z2073,Z3052,Z5662⟩,⟨(R u117 Z1062 117),(R (R Z2398 u78 78) u109 109),Z3563,(R (R Z6130 u10 10) u30 30)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z6898 u10 10) u47 47),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,(R u42 Z1729 42),(R u53 Z2721 53),Z4926⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R (R (R Z7166 u10 10) u64 64) u128 128),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,Z1971,Z2892,(R (R Z5428 u27 27) u91 91)⟩,⟨⟨(R Z783 u32 32),(R (R Z7601 u46 46) u95 95),(R Z783 u32 32),(R Z783 u32 32)⟩,Z2198,(R u121 (R u117 Z3142 117) 121),Z5737⟩,⟨Z1158,Z2452,Z3620,Z6274⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),(R Z6967 u46 46),(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,Z1805,(R u117 Z2747 117),Z4975⟩,⟨⟨(R u4 Z564 4),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u4 Z564 4),(R u4 Z564 4)⟩,Z2016,(R u57 Z2928 57),(R (R (R (R Z5482 u27 27) u45 45) u91 91) u109 109)⟩,⟨⟨(R (R Z938 u3 3) u27 27),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,Z2234,(R (R Z3260 u95 95) u128 128),(R (R Z5832 u45 45) u109 109)⟩,⟨(R u96 Z1216 96),(R u57 (R u53 Z2518 53) 57),Z3721,(R (R Z6530 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R Z7048 u10 10),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u68 Z1848 68),(R u117 Z2782 117),(R (R Z5035 u45 45) u109 109)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z7369 u64 64) u95 95) u128 128),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,Z2052,(R u121 Z2974 121),Z5525⟩,⟨(R u4 Z987 4),Z2274,Z3422,(R Z5994 u95 95)⟩,⟨(R u96 Z1438 96),Z2623,Z3808,(R (R (R Z6698 u46 46) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1578 u27 27) u32 32),Z2700,Z3875⟩,⟨⟨(R u65 Z418 65),(R (R (R Z7127 u10 10) u64 64) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1949 u46 46),(R u117 Z2844 117),(R (R Z5260 u45 45) u109 109)⟩,⟨⟨Z742,(R (R (R (R Z7460 u64 64) u80 80) u95 95) u128 128),Z742,Z742⟩,Z2079,Z3094,(R (R Z5684 u45 45) u109 109)⟩,⟨(R u117 Z1069 117),Z2433,Z3570,(R (R Z6154 u10 10) u46 46)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z6907 u30 30),(R u65 Z207 65),(R u65 Z207 65)⟩,(R (R Z1760 u66 66) u106 106),(R u53 Z2729 53),Z4934⟩,⟨⟨Z526,(R (R (R Z7172 u10 10) u64 64) u128 128),Z526,Z526⟩,Z1975,Z2904,(R (R Z5453 u27 27) u91 91)⟩,⟨⟨(R u65 Z849 65),(R (R Z7656 u46 46) u95 95),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2219,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z5793 u45 45) u109 109)⟩,⟨(R Z1176 u95 95),(R (R (R Z2475 u46 46) u47 47) u64 64),Z3674,(R (R Z6290 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z303 u3 3),(R (R Z6981 u64 64) u128 128),(R Z303 u3 3),(R Z303 u3 3)⟩,(R Z1815 u67 67),(R u53 Z2754 53),Z5006⟩,⟨⟨(R u68 Z581 68),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,Z2024,(R u121 Z2933 121),(R (R (R (R Z5486 u27 27) u45 45) u91 91) u109 109)⟩,⟨⟨(R Z966 u67 67),Z7810,(R Z966 u67 67),(R Z966 u67 67)⟩,Z2238,Z3331,(R (R Z5836 u45 45) u109 109)⟩,⟨(R Z1231 u86 86),(R u121 (R u117 Z2550 117) 121),Z3760,(R Z6642 u47 47)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R Z7057 u10 10),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u68 Z1857 68),(R Z2805 u86 86),Z5042⟩,⟨⟨(R u14 Z654 14),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u14 Z654 14),(R u14 Z654 14)⟩,Z2059,(R u57 Z3000 57),(R (R Z5551 u45 45) u109 109)⟩,⟨(R u68 Z1002 68),Z2285,Z3430,(R Z6014 u46 46)⟩,⟨(R Z1470 u30 30),Z2660,Z3829,Z6719⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z6877 u64 64) u128 128),(R u4 Z154 4),(R u4 Z154 4)⟩,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2709,Z3879⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z7136 u10 10) u30 30) u64 64) u128 128),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1959,(R u117 Z2848 117),(R (R Z5288 u45 45) u109 109)⟩,⟨⟨(R (R Z752 u80 80) u95 95),(R (R (R Z7482 u64 64) u80 80) u128 128),(R (R Z752 u80 80) u95 95),(R (R Z752 u80 80) u95 95)⟩,(R u57 (R u42 Z2086 42) 57),(R Z3101 u128 128),Z5692⟩,⟨(R (R u22 Z1100 22) u30 30),Z2437,Z3589,(R (R (R Z6165 u10 10) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z6929 u47 47),(R u65 Z214 65),(R u65 Z214 65)⟩,(R (R Z1764 u66 66) u106 106),(R u117 Z2737 117),(R (R Z4957 u27 27) u91 91)⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R Z7188 u80 80),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,Z2005,(R Z2909 u128 128),(R (R Z5460 u27 27) u91 91)⟩,⟨⟨Z864,(R (R (R Z7684 u46 46) u64 64) u128 128),Z864,Z864⟩,Z2223,(R Z3205 u128 128),(R (R Z5822 u45 45) u109 109)⟩,⟨(R Z1180 u95 95),Z2482,Z3696,Z6350⟩⟩,⟨⟨⟨Z323,(R (R (R Z7008 u64 64) u95 95) u128 128),Z323,Z323⟩,(R u4 Z1822 4),(R u53 Z2758 53),Z5010⟩,⟨⟨(R Z595 u80 80),(R (R Z7304 u47 47) u80 80),(R Z595 u80 80),(R Z595 u80 80)⟩,Z2028,(R u121 Z2938 121),(R (R Z5492 u27 27) u91 91)⟩,⟨⟨Z970,(R (R (R Z7841 u47 47) u64 64) u128 128),Z970,Z970⟩,Z2242,Z3351,Z5954⟩,⟨(R u121 Z1279 121),(R Z2581 u58 58),Z3775,(R (R Z6670 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z352 4),(R (R Z7071 u10 10) u80 80),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u68 Z1863 68),(R u53 Z2809 53),Z5053⟩,⟨⟨(R (R (R u14 (R Z678 u10 10) 14) u30 30) u46 46),(R (R (R Z7410 u64 64) u80 80) u128 128),(R (R (R u14 (R Z678 u10 10) 14) u30 30) u46 46),(R (R (R u14 (R Z678 u10 10) 14) u30 30) u46 46)⟩,Z2064,(R u57 Z3011 57),(R (R Z5561 u45 45) u109 109)⟩,⟨(R u68 Z1010 68),(R Z2291 u106 106),Z3471,(R (R Z6026 u64 64) u128 128)⟩,⟨Z1481,Z2666,Z3840,(R (R Z6739 u10 10) u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z170 68),(R Z6885 u10 10),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u65 Z1689 65),Z2715,Z3883⟩,⟨⟨(R (R (R Z487 u66 66) u78 78) u90 90),(R (R (R Z7157 u10 10) u64 64) u128 128),(R (R (R Z487 u66 66) u78 78) u90 90),(R (R (R Z487 u66 66) u78 78) u90 90)⟩,Z1966,(R Z2880 u64 64),(R (R Z5420 u27 27) u91 91)⟩,⟨⟨(R (R Z756 u80 80) u95 95),Z7499,(R (R Z756 u80 80) u95 95),(R (R Z756 u80 80) u95 95)⟩,(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u58 58),(R u57 (R u53 Z3110 53) 57),(R (R Z5727 u45 45) u109 109)⟩,⟨Z1135,(R Z2448 u109 109),Z3595,Z6266⟩⟩,⟨⟨⟨Z228,(R (R Z6937 u80 80) u95 95),Z228,Z228⟩,Z1796,(R u117 Z2741 117),(R (R Z4963 u27 27) u91 91)⟩,⟨⟨(R u4 Z551 4),(R (R Z7193 u80 80) u95 95),(R u4 Z551 4),(R u4 Z551 4)⟩,Z2011,(R u57 Z2921 57),(R (R Z5474 u27 27) u91 91)⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z7762 u30 30) u64 64) u128 128),(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,Z2228,(R Z3233 u64 64),(R (R Z5827 u45 45) u109 109)⟩,⟨(R u22 Z1195 22),(R (R Z2504 u80 80) u128 128),Z3712,Z6442⟩⟩,⟨⟨⟨(R Z330 u67 67),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z330 u67 67),(R Z330 u67 67)⟩,(R u4 Z1834 4),(R u53 (R u22 Z2762 22) 53),(R (R Z5030 u45 45) u109 109)⟩,⟨⟨(R u14 Z607 14),(R (R Z7353 u30 30) u95 95),(R u14 Z607 14),(R u14 Z607 14)⟩,Z2038,(R u121 Z2943 121),(R (R Z5505 u27 27) u91 91)⟩,⟨⟨(R u4 Z980 4),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,(R u42 Z2254 42),Z3357,(R Z5970 u80 80)⟩,⟨(R (R (R u26 (R Z1311 u10 10) 26) u30 30) u58 58),Z2607,Z3784,Z6682⟩⟩,⟨⟨⟨(R u68 Z367 68),(R (R (R (R Z7081 u10 10) u64 64) u80 80) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u117 Z1900 117),(R u53 Z2820 53),(R (R (R (R Z5214 u27 27) u45 45) u91 91) u109 109)⟩,⟨⟨Z708,(R (R (R Z7433 u64 64) u80 80) u128 128),Z708,Z708⟩,Z2068,(R u121 Z3028 121),Z5566⟩,⟨(R u68 Z1016 68),Z2388,Z3531,(R Z6106 u10 10)⟩,⟨Z1498,Z2672,Z3859,(R Z6749 u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15662 ok15662)
