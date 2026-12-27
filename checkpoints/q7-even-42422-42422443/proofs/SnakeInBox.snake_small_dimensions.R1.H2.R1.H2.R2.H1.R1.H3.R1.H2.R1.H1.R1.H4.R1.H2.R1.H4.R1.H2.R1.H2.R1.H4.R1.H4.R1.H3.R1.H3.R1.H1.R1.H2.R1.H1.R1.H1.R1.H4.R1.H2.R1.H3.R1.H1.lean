import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s31889 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391835) (lf 120960775290940) (lf 155653)) (node (lf 3825541157) (lf 1080976068271767580) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082829) (lf 9372081014206750490710) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056431) (lf 990874390923231246) (lf 2056431) (lf 2056431))) (node (node (lf 1138699) (lf 102263641554972) (lf 1138699) (lf 1138699)) (node (lf 7010555477762724118670) (lf 9297996778346138517550) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 1022405085873045518) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 828743699323617300) (lf 811091) (lf 811091))) (node (node (lf 83417800140907063963435012) (lf 9060679734) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 9372026952319524274228) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769417) (lf 1022418281489170468) (lf 66526963769417) (lf 66526963769417)) (node (lf 14020088513050675347516) (lf 990879889286758426) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10477894764999764770828) (lf 1135033558861054054) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 55530505183301) (lf 8855401027962940342330) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132901) (lf 15570108515) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178789) (lf 7010591500505180471332) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3408231) (lf 8560262135479863541828) (lf 1204363)) (node (lf 1400875) (lf 8053800988) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 8486529217773582450784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177957) (lf 90169483231246) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000833945388945089052676) (lf 139646432673799) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686383) (lf 8855464071760653877294) (lf 16174686383) (lf 16174686383)) (node (lf 14832836805) (lf 1130511268542185492) (lf 14832836805) (lf 14832836805)) (node (lf 1728691) (lf 14765162516) (lf 1728691) (lf 1728691))) (node (node (lf 117657878806662) (lf 112159112249420) (lf 117657878806662) (lf 117657878806662)) (node (lf 94905178115550791936065562) (lf 1080976068271767606) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1558312547386998810) (lf 1044959919931719728) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1148555360443547838) (lf 122056125939738) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1288063580033433614) (lf 918829986595848220) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 12027736550504451858438) (lf 1026922977675739194) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 135805324288199) (lf 990874390789013516) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424565) (lf 8560118003799113007142) (lf 3424565) (lf 3424565)))) (node (node (node (lf 122887) (lf 3391859) (lf 127557308317776) (lf 122887)) (node (lf 11879620749) (lf 1135033558256893980) (lf 11879620749) (lf 11879620749)) (node (lf 16040648847) (lf 9298240002412830916708) (lf 16040648847) (lf 16040648847)) (node (lf 8523735087) (lf 114358739402766) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473615) (lf 98964972421172) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 1144013269854765108) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 10067140630) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 990883187553255446) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805780629) (lf 1135024762163740677) (lf 10805780629) (lf 10805780629)) (node (lf 34638576148527) (lf 139646433181750) (lf 34638576148527) (lf 34638576148527)) (node (lf 193520556769312) (lf 127558583386172) (lf 193520556769312) (lf 193520556769312)) (node (lf 3227913) (lf 7674638256163890004000) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 1026919677798285340) (lf 1351717) (lf 1351717)) (node (lf 7047094345) (lf 9298122895628379537484) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642341) (lf 87970325725196) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244349) (lf 990893084902883376) (lf 3244349) (lf 3244349)))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 963865983540707374) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716465226405969936) (lf 1022401787203895308) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 111225344864161882050265136) (lf 6789122476433113088020) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14027071633) (lf 102263507337270) (lf 14027071633) (lf 14027071633)) (node (lf 1098979476296319124) (lf 1080962874132348980) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122609976631447) (lf 1022408385615937568) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872496543863466164312) (lf 999903580947726358) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102264984453258) (lf 123154362990688) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819308705) (lf 1144046255204073526) (lf 12819308705) (lf 12819308705)) (node (lf 1013431976446263456) (lf 124809335406672) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326229) (lf 107762877497376) (lf 3326229) (lf 3326229))) (node (node (lf 56628540137507) (lf 139646432886812) (lf 56628540137507) (lf 56628540137507)) (node (lf 6107521035) (lf 1080981565830021206) (lf 6107521035) (lf 6107521035)) (node (lf 893027) (lf 114358605185036) (lf 893027) (lf 893027)) (node (lf 3440973) (lf 12348522552) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 1802300) (lf 155659)) (node (lf 7046897705) (lf 117653784674332) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323589) (lf 1080989262411497562) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859755) (lf 6125012664882062114830) (lf 1859755) (lf 1859755))) (node (node (lf 10403029131) (lf 123151744991239) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 8855401021365870575662) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107586627) (lf 124809334865934) (lf 6107586627) (lf 6107586627)) (node (lf 2056437) (lf 855765297222090772) (lf 2056437) (lf 2056437))) (node (node (lf 12147925139) (lf 963872580610506757) (lf 12147925139) (lf 12147925139)) (node (lf 11511025036863824265240) (lf 918836583665713206) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691900407449987383320) (lf 1044959919126413348) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1139548161054703836) (lf 7010510430214329516058) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2214813711) (lf 1135039055815114759) (lf 2214813711) (lf 2214813711)) (node (lf 13758931139) (lf 1035930175722438714) (lf 13758931139) (lf 13758931139)) (node (lf 9003074085041039229124) (lf 6124958620587021942796) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309861) (lf 120957285400612) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3260777) (lf 7969930297422576746566) (lf 1597587)) (node (lf 3959775267) (lf 1035951066443415580) (lf 3959775267) (lf 3959775267)) (node (lf 14027415695) (lf 1035951067651424352) (lf 14027415695) (lf 14027415695)) (node (lf 16980484325) (lf 990893082621181966) (lf 16980484325) (lf 16980484325))) (node (node (lf 13758505101) (lf 837765197128482862) (lf 13758505101) (lf 13758505101)) (node (lf 1974449) (lf 1035923579860729902) (lf 1974449) (lf 1974449)) (node (lf 14564237461) (lf 124809469132820) (lf 14564237461) (lf 14564237461)) (node (lf 8121131109) (lf 7010456384819777716246) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410071) (lf 1080976069681348684) (lf 3825410071) (lf 3825410071)) (node (lf 1126004372998078634) (lf 117653784674358) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980386013) (lf 1022421581366280248) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 999903581216161818) (lf 3195139) (lf 3195139))) (node (node (lf 15100813465) (lf 1026916379263352860) (lf 15100813465) (lf 15100813465)) (node (lf 15503777987) (lf 9371981919621785370682) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266394278) (lf 693631312455745548) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522871) (lf 122056931246118) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1171591) (lf 3252619) (lf 1818844) (lf 1171591)) (node (lf 96768433094796) (lf 1144046255204073500) (lf 96768433094796) (lf 96768433094796)) (node (lf 1071971074081079438) (lf 1080990362460094566) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175194287) (lf 1044957168870948878) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957261) (lf 98964972716084) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286613) (lf 8486340042399976734772) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104419557713788950) (lf 1022418280818081818) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800679) (lf 96767089967126) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563942553) (lf 1144031961552699399) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705583) (lf 1135030259721961526) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025212065) (lf 124809469476926) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178765) (lf 999900283083882528) (lf 3178765) (lf 3178765))) (node (node (lf 12148056227) (lf 1135006070465789980) (lf 12148056227) (lf 12148056227)) (node (lf 14564270279) (lf 1144026463994593356) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642281) (lf 7010555458514021908492) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 122057602334768) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646727) (lf 3359103) (lf 1646727) (lf 1646727)) (node (lf 91277957943849737030778894) (lf 1035923578652377134) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948557) (lf 1022418279878557708) (lf 16174948557) (lf 16174948557)) (node (lf 132506789224625) (lf 8560009907512451268628) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812111379) (lf 8926216246) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796967) (lf 8855446060660679245876) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653068439) (lf 1022421579755667488) (lf 135804653068439) (lf 135804653068439)) (node (lf 1024123) (lf 114359276273686) (lf 1024123) (lf 1024123))) (node (node (lf 102264984453258) (lf 125352379449349) (lf 102264984453258) (lf 102264984453258)) (node (lf 12752191664) (lf 7896125300132025040954) (lf 12752191664) (lf 12752191664)) (node (lf 811075) (lf 15235416144) (lf 811075) (lf 811075)) (node (lf 3293463) (lf 114359947362336) (lf 3293463) (lf 3293463))) (node (node (lf 127005338427555) (lf 1008908577555300380) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663171) (lf 1008923972329013334) (lf 1663171) (lf 1663171)) (node (lf 909387) (lf 14765096972) (lf 909387) (lf 909387)) (node (lf 3244369) (lf 118759604551736) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 114361960628286) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 1080981565829988380) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 1135033558256894042) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023323630321834) (lf 84671925010446) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476787339) (lf 131950455947292) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688721) (lf 1026916379263713326) (lf 62125695688721) (lf 62125695688721)) (node (lf 1728659) (lf 1022399588717477908) (lf 1728659) (lf 1728659)) (node (lf 2056439) (lf 9932603412) (lf 2056439) (lf 2056439))) (node (node (lf 3691192343) (lf 1026922978548154426) (lf 3691192343) (lf 3691192343)) (node (lf 12416622745) (lf 1035930175722176566) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509769) (lf 1022424878693253158) (lf 123709622509769) (lf 123709622509769)) (node (lf 1720444884832141374) (lf 96767358402586) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 4228128783) (lf 138546787581957) (lf 4228128783) (lf 4228128783)) (node (lf 125907840344261) (lf 1144016568389943354) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 78074720927756) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440943) (lf 14899511332) (lf 3440943) (lf 3440943)))) (node (node (node (lf 106501) (lf 3285391) (lf 118760544075846) (lf 106501)) (node (lf 1532075) (lf 1144037459110920220) (lf 1532075) (lf 1532075)) (node (lf 16040845521) (lf 9372026976508780085344) (lf 16040845521) (lf 16040845521)) (node (lf 2072813) (lf 120955809005582) (lf 2072813) (lf 2072813))) (node (node (lf 3154239499) (lf 95666437832750) (lf 3154239499) (lf 3154239499)) (node (lf 1466419) (lf 9372026949020989390894) (lf 1466419) (lf 1466419)) (node (lf 16443482261) (lf 1022408384944848918) (lf 16443482261) (lf 16443482261)) (node (lf 7852564533) (lf 7010483406417541988374) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893717) (lf 1135019264605519879) (lf 5972893717) (lf 5972893717)) (node (lf 9224227823600260169882) (lf 117655797940278) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321431) (lf 1044959920468590648) (lf 15101321431) (lf 15101321431)) (node (lf 3326211) (lf 118757591285786) (lf 3326211) (lf 3326211))) (node (node (lf 2617548835) (lf 1135002771930857500) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 1135009369001230394) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 8559982881516640485388) (lf 1908841) (lf 1908841)) (node (lf 3309881) (lf 104464745218086) (lf 3309881) (lf 3309881)))) (node (node (node (lf 204807) (lf 3449251) (lf 204807) (lf 204807)) (node (lf 129753781928076) (lf 810743594062610478) (lf 129753781928076) (lf 129753781928076)) (node (lf 1712209) (lf 9372081023002843512934) (lf 1712209) (lf 1712209)) (node (lf 2089199) (lf 82473304375316) (lf 2089199) (lf 2089199))) (node (node (lf 9731956877) (lf 1035926879402246196) (lf 9731956877) (lf 9731956877)) (node (lf 93091568007182266614972436) (lf 7896125296833490157620) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441748167) (lf 972862188551864346) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798647) (lf 999900282412793878) (lf 7986798647) (lf 7986798647))) (node (node (lf 3959660571) (lf 131948912263175) (lf 3959660571) (lf 3959660571)) (node (lf 8523341879) (lf 1135032458745249846) (lf 8523341879) (lf 8523341879)) (node (lf 123709890961617) (lf 1022425980218163268) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293453) (lf 122056528592928) (lf 3293453) (lf 3293453))) (node (node (lf 15369314469) (lf 117653515976732) (lf 15369314469) (lf 15369314469)) (node (lf 15638012101) (lf 9298194953222417596492) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388489) (lf 990893082486964236) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342661) (lf 108863462883376) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646725) (lf 3473791) (lf 1646725) (lf 1646725)) (node (lf 105015240155303) (lf 1144009971319881774) (lf 105015240155303) (lf 105015240155303)) (node (lf 16175079633) (lf 1022435872064864268) (lf 16175079633) (lf 16175079633)) (node (lf 1085498367919390896) (lf 990882087907393556) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161191059) (lf 126452897726518) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 8855464075059188760628) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 1022435873407041568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072827) (lf 1044957169407819798) (lf 2072827) (lf 2072827))) (node (node (lf 33537319477275) (lf 1135032459349426276) (lf 33537319477275) (lf 33537319477275)) (node (lf 1597507) (lf 8486421110491804434490) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 1044959922616074328) (lf 1859779) (lf 1859779)) (node (lf 3359007) (lf 14765260832) (lf 3359007) (lf 3359007))) (node (node (lf 1035923583082487942) (lf 102262634922012) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 42336231399437) (lf 9371972927815693402198) (lf 42336231399437) (lf 42336231399437)) (node (lf 614443) (lf 7010429358823966933006) (lf 614443) (lf 614443)) (node (lf 3473751) (lf 127555697705016) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 127556100358206) (lf 1597573)) (node (lf 12416589993) (lf 123151745499164) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898132676) (lf 1144046255204073562) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194637) (lf 7674566188674247294990) (lf 7584194637) (lf 7584194637))) (node (node (lf 7453250302387237781643) (lf 138546786828293) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450159) (lf 8855446057362144362542) (lf 1450159) (lf 1450159)) (node (lf 14564352197) (lf 1022408384810631188) (lf 14564352197) (lf 14564352197)) (node (lf 2056403) (lf 999913476418306068) (lf 2056403) (lf 2056403))) (node (node (lf 84023517546404981246148614) (lf 102262634921991) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064422427) (lf 1144016568389681206) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008925627905540248) (lf 1044959919260631078) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140204310257855) (lf 855768595756974106) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 4228046863) (lf 1144052852743716988) (lf 4228046863) (lf 4228046863)) (node (lf 1630279) (lf 9298167921729048674362) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 666609714691473420) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244337) (lf 828753594928267302) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1155205) (lf 3457393) (lf 8560262142076933308496) (lf 1155205)) (node (lf 12550758539) (lf 1135032458745249820) (lf 12550758539) (lf 12550758539)) (node (lf 13624729743) (lf 8855473108646722584676) (lf 13624729743) (lf 13624729743)) (node (lf 8523751535) (lf 999903580410855438) (lf 8523751535) (lf 8523751535))) (node (node (lf 783705509597364358) (lf 95666438078510) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550840499) (lf 837768490630168628) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269854691476) (lf 1022435872735952918) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2007269) (lf 90170020102166) (lf 2007269) (lf 2007269))) (node (node (lf 10268893333) (lf 1026938371710943318) (lf 10268893333) (lf 10268893333)) (node (lf 68723570810909) (lf 126450683035702) (lf 68723570810909) (lf 68723570810909)) (node (lf 139653010940118) (lf 124808529051708) (lf 139653010940118) (lf 139653010940118)) (node (lf 3547567) (lf 127553684439066) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 918833285130780700) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 8412679180088710447180) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243913) (lf 7674566187574735667212) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473723) (lf 122060555993126) (lf 3473723) (lf 3473723)))) (node (node (node (lf 335889) (lf 3219847) (lf 335889) (lf 335889)) (node (lf 34637904994343) (lf 9297969756748374245422) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843418129) (lf 1144052852273938552) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856716849) (lf 990876590349172756) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715085) (lf 98964099989511) (lf 10805715085) (lf 10805715085)) (node (lf 101716973625493) (lf 963869284357554228) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 1044959918455324698) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 122055857504278) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107127819) (lf 138546787336199) (lf 6107127819) (lf 6107127819)) (node (lf 17114325167) (lf 1135033558256894006) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976714764496) (lf 124809469542470) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195157) (lf 104464342564896) (lf 3195157) (lf 3195157))) (node (node (lf 30239321546787) (lf 126450682740764) (lf 30239321546787) (lf 30239321546787)) (node (lf 8560262142083443769540) (lf 9372026965513663807564) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1049465172316979368) (lf 9395732492) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260743) (lf 14899609648) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384601) (lf 8926461959) (lf 1384601) (lf 1384601)) (node (lf 131403519221903) (lf 8264979110216524578862) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353741) (lf 15234859020) (lf 132506252353741) (lf 132506252353741)) (node (lf 958547) (lf 91269397528596) (lf 958547) (lf 958547))) (node (node (lf 12013756563) (lf 131950455947318) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 9298194940028278063156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 1044959918857977888) (lf 1777753) (lf 1777753)) (node (lf 1711436586065756268) (lf 720660606801412122) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 18143888187405) (lf 126451891093509) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 9371864826031473524794) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 1859804) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178785) (lf 91270471270436) (lf 3178785) (lf 3178785))) (node (node (lf 3288670247) (lf 112156226453532) (lf 3288670247) (lf 3288670247)) (node (lf 12249124496039062568972) (lf 9298239994716249522262) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056429) (lf 5682272792713718054926) (lf 2056429) (lf 2056429)) (node (lf 3227993) (lf 120959567183932) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 122060286918716) (lf 548869)) (node (lf 7046766629) (lf 112158239719452) (lf 7046766629) (lf 7046766629)) (node (lf 112713566560397) (lf 1080987063388209242) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958091) (lf 999881590177972238) (lf 1958091) (lf 1958091))) (node (node (lf 1006739467) (lf 112159112134684) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 9371783754641110941742) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 1022413881966198798) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 7010591491709087449108) (lf 679987) (lf 679987))) (node (node (lf 10182728842672787832836) (lf 138547391594550) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136297) (lf 1135006070466347060) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769369) (lf 124805576097828) (lf 66526963769369) (lf 66526963769369)) (node (lf 1139548161054703836) (lf 999887088541499418) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10478020867438799962132) (lf 1135033558995271782) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11953832472922519257092) (lf 963872582892437562) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 134705812644037) (lf 15571116136) (lf 134705812644037) (lf 134705812644037)) (node (lf 3195173) (lf 990893084097576996) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3424615) (lf 14765555780) (lf 1335435)) (node (lf 3154468899) (lf 138546787336220) (lf 3154468899) (lf 3154468899)) (node (lf 8707854109071898083468) (lf 8855464099248444571744) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980517101) (lf 91268994875406) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887797105876965343236) (lf 810743599364210734) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450153) (lf 1026916380605972526) (lf 1450153) (lf 1450153)) (node (lf 16443482329) (lf 1022425976996937748) (lf 16443482329) (lf 16443482329)) (node (lf 9224480056518695862450) (lf 14899380244) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 1026932871938015237) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 112158239719478) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696388194831515674) (lf 15235153968) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1148555359906676926) (lf 10335256602) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1318945) (lf 963865983540641820) (lf 1318945) (lf 1318945)) (node (lf 14430052551) (lf 8855473085556978401338) (lf 14430052551) (lf 14430052551)) (node (lf 128108608413863) (lf 999881590043754508) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408183) (lf 101166210285606) (lf 3408183) (lf 3408183)))) (node (node (node (lf 188423) (lf 3424627) (lf 14765719640) (lf 188423)) (node (lf 15906250917) (lf 1144040757645852700) (lf 15906250917) (lf 15906250917)) (node (lf 16040845455) (lf 9372026978707803340900) (lf 16040845455) (lf 16040845455)) (node (lf 16175194343) (lf 118756785979406) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957263) (lf 837768495663366196) (lf 5435957263) (lf 5435957263)) (node (lf 837768498751226002) (lf 7527109350565335220276) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106587207) (lf 15234940950) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147495) (lf 999890386807996438) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393365) (lf 1135024762768031830) (lf 12416393365) (lf 12416393365)) (node (lf 4228341815) (lf 1026943867054456886) (lf 4228341815) (lf 4228341815)) (node (lf 193520556703776) (lf 1859644) (lf 193520556703776) (lf 193520556703776)) (node (lf 3260681) (lf 8560081971703559094304) (lf 3260681) (lf 3260681))) (node (node (lf 29139809902627) (lf 1035926877187244060) (lf 29139809902627) (lf 29139809902627)) (node (lf 7047159881) (lf 9371909871923351961676) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227529) (lf 90169349013516) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277117) (lf 8560118009296671146032) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1187975) (lf 3473789) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169894) (lf 95663551856686) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716473473078722576) (lf 1022405085738827788) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312605488510795824) (lf 720657308266528788) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027202705) (lf 102263641554998) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 98964100300852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 1022413883174158368) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164280) (lf 104463671476246) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10403070090) (lf 1035953267547095140) (lf 10403070090) (lf 10403070090)) (node (lf 12819243169) (lf 138546787582006) (lf 12819243169) (lf 12819243169)) (node (lf 1013430876934635680) (lf 124809469624400) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162391) (lf 108862389141536) (lf 3162391) (lf 3162391))) (node (node (lf 56628540203047) (lf 918836583665713180) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679563) (lf 117655797973078) (lf 1679563) (lf 1679563)) (node (lf 893003) (lf 990910674673270796) (lf 893003) (lf 893003)) (node (lf 3457357) (lf 104465953177656) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 1818684) (lf 286731)) (node (lf 11342766245) (lf 1008923970718318620) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 125352379449434) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056395) (lf 7010456380421731205134) (lf 2056395) (lf 2056395))) (node (node (lf 11476770955) (lf 125353251864604) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 963865985822670894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107586579) (lf 138003608616974) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 936830091722719252) (lf 2007267) (lf 2007267))) (node (node (lf 12147957909) (lf 963872583764852794) (lf 12147957909) (lf 12147957909)) (node (lf 11511308765289750265880) (lf 102260621656118) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101272279) (lf 15235055652) (lf 15101272279) (lf 15101272279)) (node (lf 2089087) (lf 91269800181786) (lf 2089087) (lf 2089087))) (node (node (lf 4228128795) (lf 1144046255204073477) (lf 4228128795) (lf 4228128795)) (node (lf 125907840311491) (lf 1080966172667232314) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 6493893502061884063756) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162407) (lf 11006345252) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3359083) (lf 8560226107782356140102) (lf 1597603)) (node (lf 3959775243) (lf 1080987063388209180) (lf 3959775243) (lf 3959775243)) (node (lf 14966988999) (lf 9298194964217533874272) (lf 14966988999) (lf 14966988999)) (node (lf 15906676941) (lf 999900281875922958) (lf 15906676941) (lf 15906676941))) (node (node (lf 918813498284261508) (lf 837765197262700590) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686353) (lf 9371981913024715604014) (lf 16174686353) (lf 16174686353)) (node (lf 16443449493) (lf 1044959918052671508) (lf 16443449493) (lf 16443449493)) (node (lf 8121131061) (lf 990876590483390486) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893719) (lf 112159112495180) (lf 5972893719) (lf 5972893719)) (node (lf 1126004372998078618) (lf 1026938369496236086) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218701) (lf 1022425979412856888) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227907) (lf 104463939911706) (lf 3227907) (lf 3227907))) (node (node (lf 15100813457) (lf 1035923578652311580) (lf 15100813457) (lf 15100813457)) (node (lf 15503909063) (lf 1080966173204283450) (lf 15503909063) (lf 15503909063)) (node (lf 8781695141208057757862) (lf 7969687071156861091852) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211577) (lf 1044926379994873894) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1237127) (lf 3375481) (lf 15571058792) (lf 1237127)) (node (lf 129754184630436) (lf 138546787581980) (lf 129754184630436) (lf 129754184630436)) (node (lf 1071978771065159822) (lf 9298240003512342544486) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114718439) (lf 14899331086) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288604689) (lf 1026919680013271092) (lf 3288604689) (lf 3288604689)) (node (lf 31339638464533) (lf 8855274923874838855732) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713690646) (lf 124804905009178) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8523800663) (lf 828744798835245078) (lf 8523800663) (lf 8523800663))) (node (node (lf 14564139161) (lf 125353251864666) (lf 14564139161) (lf 14564139161)) (node (lf 8523341883) (lf 1035953265466703926) (lf 8523341883) (lf 8523341883)) (node (lf 123710025179345) (lf 138003609010238) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195149) (lf 101165807632416) (lf 3195149) (lf 3195149))) (node (node (lf 15369281699) (lf 1144013269854748700) (lf 15369281699) (lf 15369281699)) (node (lf 15638012103) (lf 1008918474770874444) (lf 15638012103) (lf 15638012103)) (node (lf 108807751456828358694338600) (lf 7674638245168773726220) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195205) (lf 11811651632) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1187973) (lf 3383707) (lf 1187973) (lf 1187973)) (node (lf 97318524510375) (lf 1080959575597170734) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432081) (lf 124803965485068) (lf 14027432081) (lf 14027432081)) (node (lf 1085498367919587536) (lf 87970862596116) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10134659219) (lf 123154228576310) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930791) (lf 1008905280631341108) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116066455) (lf 1022424878290599968) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 118757322850326) (lf 1040507) (lf 1040507))) (node (node (lf 102264984453258) (lf 125353252028516) (lf 102264984453258) (lf 102264984453258)) (node (lf 12752191648) (lf 918836584605384762) (lf 12752191648) (lf 12752191648)) (node (lf 811043) (lf 16846028880) (lf 811043) (lf 811043)) (node (lf 3326231) (lf 999917875270189088) (lf 3326231) (lf 3326231))) (node (node (lf 783718705347707014) (lf 1026922976333217820) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1663115) (lf 9298167937122211463254) (lf 1663115) (lf 1663115)) (node (lf 909355) (lf 14899314700) (lf 909355) (lf 909355)) (node (lf 3342673) (lf 122060556140600) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 118760007204926) (lf 1138821)) (node (lf 11879653541) (lf 117655797940252) (lf 11879653541) (lf 11879653541)) (node (lf 121509793800333) (lf 1144040757645852762) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 6125039686479826386958) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 8926461980) (lf 13624270987) (lf 13624270987)) (node (lf 1369121227842846736) (lf 1080959575597465646) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14430134467) (lf 1022401787740766228) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 999903580813508628) (lf 2023651) (lf 2023651))) (node (node (lf 5838675991) (lf 1080966174076698682) (lf 5838675991) (lf 5838675991)) (node (lf 101716906541208) (lf 1080966172666970166) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709622509721) (lf 1022425978204897318) (lf 123709622509721) (lf 123709622509721)) (node (lf 1720444884832075838) (lf 828746997858500634) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1812127759) (lf 138547391594616) (lf 1812127759) (lf 1812127759)) (node (lf 15369576645) (lf 8486511182484352008250) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 5682263784414951669772) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 6789194543922755797030) (lf 3457327) (lf 3457327)))) (node (node (node (lf 172037) (lf 3375473) (lf 14765572166) (lf 172037)) (node (lf 1400971) (lf 1035953265466703900) (lf 1400971) (lf 1400971)) (node (lf 14966988943) (lf 1135030259722158176) (lf 14966988943) (lf 14966988943)) (node (lf 1941709) (lf 122055320633358) (lf 1941709) (lf 1941709))) (node (node (lf 9961448974183116652550) (lf 1008901982968873006) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 1135002771931463726) (lf 3691421747) (lf 3691421747)) (node (lf 16443285653) (lf 1022418280549646358) (lf 16443285653) (lf 16443285653)) (node (lf 16980549861) (lf 990879889018322966) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825475609) (lf 1144026463994478597) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504349) (lf 1135024762163740726) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862871) (lf 15235219512) (lf 140202833862871) (lf 140202833862871)) (node (lf 3416479) (lf 14765211674) (lf 3416479) (lf 3416479))) (node (node (lf 2886000675) (lf 1144009971319816220) (lf 2886000675) (lf 2886000675)) (node (lf 5436416071) (lf 1144016568390189114) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243941) (lf 84671790792716) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359035) (lf 108862791794726) (lf 3359035) (lf 3359035)))) (node (node (node (lf 335879) (lf 3473785) (lf 335879) (lf 335879)) (node (lf 129754184581260) (lf 6862999539014284247086) (lf 129754184581260) (lf 129754184581260)) (node (lf 62127843418185) (lf 1135039055815180400) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718383) (lf 6789095454835348815892) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715087) (lf 1080962875541815348) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740197) (lf 918833288083767348) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 1022435873004388378) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 101165136543766) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 8926462042) (lf 6107144219) (lf 6107144219)) (node (lf 8523341871) (lf 1144039658134208566) (lf 8523341871) (lf 8523341871)) (node (lf 123709890961569) (lf 15235317828) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326221) (lf 1044923081459990560) (lf 3326221) (lf 3326221))) (node (node (lf 15369412773) (lf 6040240156) (lf 15369412773) (lf 15369412773)) (node (lf 14564335817) (lf 9371981929517390020684) (lf 14564335817) (lf 14564335817)) (node (lf 1080992019110461640) (lf 101164465455116) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162439) (lf 114361021104176) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253521) (lf 3506559) (lf 1253521) (lf 1253521)) (node (lf 97318524477583) (lf 7527109347266800336942) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206673) (lf 138003474382860) (lf 15101206673) (lf 15101206673)) (node (lf 1085498367650955440) (lf 90169885884436) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10403111059) (lf 131948911968261) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 1026919679140855860) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 124809335013408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 14899396630) (lf 2089211) (lf 2089211))) (node (node (lf 15944730714125) (lf 1144039658604183652) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 8855355991966666555450) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 15235481688) (lf 1859747) (lf 1859747)) (node (lf 3408159) (lf 1044957170078908448) (lf 3408159) (lf 3408159))) (node (node (lf 1035923583015338118) (lf 1135009369000722460) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 8855473100950141190230) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133264657432618) (lf 990873291411587086) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490135) (lf 122058541875260) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3457381) (lf 7969930296323065118788) (lf 1138823)) (node (lf 15637815465) (lf 125351037190172) (lf 15637815465) (lf 15637815465)) (node (lf 8117504253868195217548) (lf 138546787582042) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501029) (lf 990879888481452046) (lf 8389501029) (lf 8389501029))) (node (node (lf 1155085) (lf 138546786828295) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 1008901982096457774) (lf 16174686383) (lf 16174686383)) (node (lf 14564352149) (lf 1022418280415428628) (lf 14564352149) (lf 14564352149)) (node (lf 2056371) (lf 114359142055956) (lf 2056371) (lf 2056371))) (node (node (lf 83573018345606) (lf 1135009369605242938) (lf 83573018345606) (lf 83573018345606)) (node (lf 94905178124558541550665770) (lf 963882476215304246) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 50033349713947) (lf 15235072038) (lf 50033349713947) (lf 50033349713947)) (node (lf 140203773386943) (lf 936833390257602586) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1288063580436119574) (lf 810743593928343580) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 12027664485213765386246) (lf 9371954898024021098554) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108203214782563297027211302) (lf 990873291277369356) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260721) (lf 7305739406784581795878) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1220741) (lf 3482023) (lf 118761215164496) (lf 1220741)) (node (lf 11879669925) (lf 1144039658134208540) (lf 11879669925) (lf 11879669925)) (node (lf 14966939791) (lf 1035953266674679908) (lf 14966939791) (lf 14966939791)) (node (lf 7584210991) (lf 104463134605326) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 1135002772535476270) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 98962086740020) (lf 12148170915) (lf 12148170915)) (node (lf 1098997070428668052) (lf 124809334931478) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16443547829) (lf 6494001593950499291158) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780631) (lf 1035945571099918422) (lf 10805780631) (lf 10805780631)) (node (lf 1423171021246464028) (lf 131948912263222) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1843297) (lf 124809065988156) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 90170691190816) (lf 3383707) (lf 3383707))) (node (node (lf 11476983971) (lf 963869282075574300) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 8486466156383682871372) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243881) (lf 7969714092754625363980) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506491) (lf 14765309990) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598033) (lf 3375485) (lf 598033) (lf 598033)) (node (lf 26941189316623) (lf 9371756733043346669614) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192777) (lf 1022395190134030348) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129454063665) (lf 999883789603913748) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 98965107179572) (lf 11879456909) (lf 11879456909)) (node (lf 134702322458773) (lf 9371909858729212428340) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 15234973722) (lf 119311441649815) (lf 119311441649815)) (node (lf 139654554501334) (lf 10066821142) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 6107389979) (lf 139646903238746) (lf 6107389979) (lf 6107389979)) (node (lf 140200551866543) (lf 1144040757645852726) (lf 140200551866543) (lf 140200551866543)) (node (lf 8302034753247350751392) (lf 1044959921408114758) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227925) (lf 7674728328156437577760) (lf 3227925) (lf 3227925))) (node (node (lf 30239724216359) (lf 131948911968284) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1135019264605880396) (lf 1663051) (lf 1663051)) (node (lf 1080992019110232232) (lf 999903580276637708) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3293511) (lf 127555160834096) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1646745) (lf 95666571690012) (lf 1646745) (lf 1646745)) (node (lf 96218744414351) (lf 8412553062806469427246) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353737) (lf 1022398488803180558) (lf 132506252353737) (lf 132506252353737)) (node (lf 958515) (lf 7010555462912068419604) (lf 958515) (lf 958515))) (node (node (lf 14161240211) (lf 8053506053) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 9371981916323250487348) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769431) (lf 15235022880) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020088513050675347516) (lf 7010483408616565243930) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537319477269) (lf 126452763656294) (lf 33537319477269) (lf 33537319477269)) (node (lf 13624729795) (lf 963872580879171642) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 2056412) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211553) (lf 6789194542823244169252) (lf 3211553) (lf 3211553))) (node (node (lf 3825541159) (lf 1008918473160097820) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531337228) (lf 9372026971011221946454) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941707) (lf 5903633721598635327502) (lf 1941707) (lf 1941707)) (node (lf 3277145) (lf 13288128572) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155655) (lf 3473755) (lf 14496235580) (lf 155655)) (node (lf 3825606697) (lf 1135019264605519900) (lf 3825606697) (lf 3825606697)) (node (lf 121509793849485) (lf 123153356161114) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958059) (lf 82472901722126) (lf 1958059) (lf 1958059))) (node (node (lf 1812045835) (lf 9060433948) (lf 1812045835) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 7896125293534955274286) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839151171) (lf 1022431474152505358) (lf 5839151171) (lf 5839151171)) (node (lf 111830139851395718072385586) (lf 990893083023835156) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182836929063844724740) (lf 139646903238710) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136281) (lf 1144013269855305780) (lf 66524279136281) (lf 66524279136281)) (node (lf 12691792317210438467608) (lf 1022425978070679588) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 139105000128748) (lf 87971265249306) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10478020867438799962124) (lf 1135039055815114757) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11953940559313576148996) (lf 9298122885732774887482) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 134705812644005) (lf 16846225512) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227941) (lf 8560118002699601379364) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3457383) (lf 14899773508) (lf 1597579)) (node (lf 3959808043) (lf 139646433181724) (lf 3959808043) (lf 3959808043)) (node (lf 14027415751) (lf 1026943868396666976) (lf 14027415751) (lf 14027415751)) (node (lf 16175177933) (lf 8560081961807954444302) (lf 16175177933) (lf 16175177933))) (node (node (lf 9887797112474236461060) (lf 95666437537838) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16174686377) (lf 9371972905825460846638) (lf 16174686377) (lf 16174686377)) (node (lf 14832836757) (lf 1022431474555158548) (lf 14832836757) (lf 14832836757)) (node (lf 2007157) (lf 127553281785876) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 1026932874152804428) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276699) (lf 1135019264605519926) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696388194831515674) (lf 16845766704) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9408965512754617893054) (lf 7969849208440028119066) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6509830173) (lf 95663551791132) (lf 6509830173) (lf 6509830173)) (node (lf 127008023060679) (lf 1035930176930496570) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805189808295) (lf 82472767504396) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424567) (lf 855775192826740774) (lf 3424567) (lf 3424567)))) (node (node (node (lf 319495) (lf 3473779) (lf 14899937368) (lf 319495)) (node (lf 15906250893) (lf 131949449314332) (lf 15906250893) (lf 15906250893)) (node (lf 1071978771065159878) (lf 1135032458745413732) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114734831) (lf 122060555796494) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214731789) (lf 918833288956182580) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 837768492777685044) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 16845553686) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 91269531746326) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563877013) (lf 1135024762163740679) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705591) (lf 1080987063388209206) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212121) (lf 2056252) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293449) (lf 96767761055776) (lf 3293449) (lf 3293449))) (node (node (lf 10773132748219717271556) (lf 1080962874132037660) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13490512069) (lf 1080976068271882316) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 7010510422517748121612) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309885) (lf 101166881374256) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1253511) (lf 3506557) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122169870) (lf 1008901980485500974) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901350691461164236816) (lf 1022407284762116108) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507191877809) (lf 7674566191972782178324) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 117656670355510) (lf 1204243) (lf 1204243)) (node (lf 1098977826827436180) (lf 1135006070466101300) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653068487) (lf 1022418281220735008) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543863466033208) (lf 107762206408726) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12483518610) (lf 1080989263820882020) (lf 12483518610) (lf 12483518610)) (node (lf 12416589985) (lf 139646433427510) (lf 12416589985) (lf 12416589985)) (node (lf 827491) (lf 1044959922079203408) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 7969930276531855818784) (lf 3211543) (lf 3211543))) (node (node (lf 88858040197222780681601030) (lf 963872580610506780) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980291) (lf 1135024762163773526) (lf 13758980291) (lf 13758980291)) (node (lf 892971) (lf 118756651761676) (lf 892971) (lf 892971)) (node (lf 3490125) (lf 108863999754296) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286739) (lf 3375457) (lf 15570108476) (lf 286739)) (node (lf 11879653543) (lf 1026938369496236060) (lf 11879653543) (lf 11879653543)) (node (lf 130306960662733) (lf 1135032458745249882) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056363) (lf 990876589946519566) (lf 2056363) (lf 2056363))) (node (node (lf 13624254603) (lf 125353386082332) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 9298122879135705120814) (lf 1450033) (lf 1450033)) (node (lf 1761491) (lf 15234875406) (lf 1761491) (lf 1761491)) (node (lf 2007251) (lf 120956211658772) (lf 2007251) (lf 2007251))) (node (node (lf 810731505810817156) (lf 963872580610506759) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511308765289616048152) (lf 1008908577555300406) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564384969) (lf 1022413883576811558) (lf 14564384969) (lf 14564384969)) (node (lf 1720444884832141422) (lf 7010555466210603302938) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2214780943) (lf 1144046255673950320) (lf 2214780943) (lf 2214780943)) (node (lf 15369543875) (lf 102262635184186) (lf 15369543875) (lf 15369543875)) (node (lf 8707908163813707907236) (lf 7010402336126691033100) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309863) (lf 104464611000356) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 114362497499206) (lf 7158066364012550996100)) (node (lf 1433771) (lf 123153356161052) (lf 1433771) (lf 1433771)) (node (lf 16040730823) (lf 1080987063925211232) (lf 16040730823) (lf 16040730823)) (node (lf 1941733) (lf 101164599672846) (lf 1941733) (lf 1941733))) (node (node (lf 1171471) (lf 918829990421299246) (lf 1171471) (lf 1171471)) (node (lf 16174686377) (lf 1080959576134516782) (lf 16174686377) (lf 16174686377)) (node (lf 16443482309) (lf 1022401787874983958) (lf 16443482309) (lf 16443482309)) (node (lf 8389566565) (lf 999883789738131478) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797333) (lf 1135019264605519877) (lf 2214797333) (lf 2214797333)) (node (lf 1126004372998013082) (lf 1035945568885194806) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980353229) (lf 1022431476971077688) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 107762474844186) (lf 3260675) (lf 3260675))) (node (node (lf 123156108083344) (lf 1080959575597105180) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486466154191170060422) (lf 9298239979323086733370) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076843046387410583718) (lf 990876589812301836) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227961) (lf 11140562982) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1368199) (lf 3408249) (lf 15571075176) (lf 1368199)) (node (lf 1062946280492531852) (lf 139646433427484) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1071978771065127054) (lf 9372026979807314968678) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1958119) (lf 127552879132686) (lf 1958119) (lf 1958119))) (node (node (lf 5436088337) (lf 1026919677798285319) (lf 5436088337) (lf 5436088337)) (node (lf 33538661720085) (lf 837768494790950964) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419007622332438) (lf 1022425977399590938) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800631) (lf 7969822184643240591382) (lf 8523800631) (lf 8523800631))) (node (node (lf 7969822190145161576596) (lf 131948912263173) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228309039) (lf 1080989262411497526) (lf 4228309039) (lf 4228309039)) (node (lf 123710025179297) (lf 15235268670) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244301) (lf 936836688792485920) (lf 3244301) (lf 3244301))) (node (node (lf 125906229436579) (lf 102258474139676) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 9298185946023162839116) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404901) (lf 96766418878476) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227973) (lf 104465416306736) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1253509) (lf 3408255) (lf 1253509) (lf 1253509)) (node (lf 105015240155307) (lf 95665565122606) (lf 105015240155307) (lf 105015240155307)) (node (lf 15101206729) (lf 1022425976460066828) (lf 15101206729) (lf 15101206729)) (node (lf 1085498367919587504) (lf 7010501419716539875348) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403094675) (lf 125353251864630) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930775) (lf 9298167918430513791028) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571270) (lf 1022425977802244128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007707) (lf 122060555862038) (lf 1007707) (lf 1007707))) (node (node (lf 18143888236565) (lf 125352379449351) (lf 18143888236565) (lf 18143888236565)) (node (lf 12752126112) (lf 8265060181606887161914) (lf 12752126112) (lf 12752126112)) (node (lf 1876195) (lf 124809335472216) (lf 1876195) (lf 1876195)) (node (lf 3391773) (lf 118757993938976) (lf 3391773) (lf 3391773))) (node (node (lf 8486285992611741450374) (lf 1035930175722176540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 8486529212276024311894) (lf 1679437) (lf 1679437)) (node (lf 811083) (lf 127552744914956) (lf 811083) (lf 811083)) (node (lf 3408215) (lf 14765457464) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 14765506622) (lf 1204357)) (node (lf 12416524453) (lf 1135024762163740700) (lf 12416524453) (lf 12416524453)) (node (lf 130305886822541) (lf 131949449314394) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194661) (lf 6493974567954688507918) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476885643) (lf 8053293063) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914795094032) (lf 1135002771931217966) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134419) (lf 1022405086275698708) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 104463537258516) (lf 2023635) (lf 2023635))) (node (node (lf 3691175955) (lf 102262634921989) (lf 3691175955) (lf 3691175955)) (node (lf 1531963) (lf 102262634922038) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 1022431475763118118) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902529086) (lf 990893083426488346) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228079639) (lf 138546787581959) (lf 4228079639) (lf 4228079639)) (node (lf 15369609413) (lf 8855446063959214129210) (lf 15369609413) (lf 15369609413)) (node (lf 57731273252903) (lf 6051198665889813790732) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522863) (lf 8560081975002093977638) (lf 3522863) (lf 3522863)))) (node (node (node (lf 303109) (lf 3408241) (lf 14899789894) (lf 303109)) (node (lf 12550791339) (lf 1080989262411497500) (lf 12550791339) (lf 12550791339)) (node (lf 16040730767) (lf 1144037459111116896) (lf 16040730767) (lf 16040730767)) (node (lf 1957999) (lf 9529950222) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 1026916381478387758) (lf 11745239183) (lf 11745239183)) (node (lf 3959857203) (lf 1144009971320422446) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269854691524) (lf 882787996981035030) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2072821) (lf 999887088273063958) (lf 2072821) (lf 2072821))) (node (node (lf 5972959257) (lf 1144026463994478599) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860085) (lf 1144031961552699446) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114603743) (lf 16845832248) (lf 17114603743) (lf 17114603743)) (node (lf 3449251) (lf 1044957169676255258) (lf 3449251) (lf 3449251))) (node (node (lf 11208532131) (lf 98959670804508) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 9372080998813587701818) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755045) (lf 6493974566855176880140) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391803) (lf 114360350015526) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598023) (lf 3506553) (lf 598023) (lf 598023)) (node (lf 1433647) (lf 8855247898978539700270) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 1144046255204139120) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958063) (lf 693635710502256660) (lf 1958063) (lf 1958063))) (node (node (lf 11879456911) (lf 98964099989509) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740181) (lf 9298077846437966217268) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653084887) (lf 124809469181978) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783975) (lf 855766396733718550) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738724379) (lf 138546787336197) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 1080990361923141686) (lf 12819325103) (lf 12819325103)) (node (lf 123709890896033) (lf 1022431477910601798) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162383) (lf 10737909792) (lf 3162383) (lf 3162383))) (node (node (lf 8412526037914533249156) (lf 123151745204252) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 1080976068808933452) (lf 15638077641) (lf 15638077641)) (node (lf 1080992019110461608) (lf 972854491232043020) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3211591) (lf 118759067680816) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384593) (lf 3539327) (lf 1384593) (lf 1384593)) (node (lf 131403519221927) (lf 7896044228741662457902) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948497) (lf 124809469067276) (lf 16174948497) (lf 16174948497)) (node (lf 1085497268139327664) (lf 7010510426915794632724) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12013723795) (lf 131950321729590) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 8855473082258443518004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 124809469231136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056379) (lf 127553416003606) (lf 2056379) (lf 2056379))) (node (node (lf 33537051025429) (lf 1144039658738401380) (lf 33537051025429) (lf 33537051025429)) (node (lf 5570601027) (lf 918836586618650682) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 16846094424) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 14899478560) (lf 3490079) (lf 3490079))) (node (node (lf 1384489) (lf 1144016568389681180) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386436) (lf 9298194958719975735382) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958125) (lf 999880490666328078) (lf 1958125) (lf 1958125)) (node (lf 3178841) (lf 12751192124) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204359) (lf 3506533) (lf 8560226106682844512324) (lf 1204359)) (node (lf 15637881001) (lf 126450683035676) (lf 15637881001) (lf 15637881001)) (node (lf 8707800064226900869260) (lf 139646433427546) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 999887087736193038) (lf 7315693645) (lf 7315693645))) (node (node (lf 42333143965709) (lf 138547525812252) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702697) (lf 9298167915131978907694) (lf 11879702697) (lf 11879702697)) (node (lf 14832787605) (lf 124804502355988) (lf 14832787605) (lf 14832787605)) (node (lf 1859795) (lf 999917874464882708) (lf 1859795) (lf 1859795))) (node (node (lf 963853893275631750) (lf 1144016568860000314) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665754) (lf 112156226453558) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1558312547387064394) (lf 16845684774) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1148555360443678942) (lf 972862187813437466) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1288063580436119566) (lf 95661135872028) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 12027736542807803314182) (lf 8486529196882861523002) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407277777095) (lf 8559955859918876213260) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309873) (lf 7674674288259443916838) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1351813) (lf 3506545) (lf 14765654096) (lf 1351813)) (node (lf 11879669901) (lf 1080990361923141660) (lf 11879669901) (lf 11879669901)) (node (lf 16040845511) (lf 9298194966416557129828) (lf 16040845511) (lf 16040845511)) (node (lf 8523735143) (lf 107761669537806) (lf 8523735143) (lf 8523735143))) (node (node (lf 1140973581) (lf 1135002772669693998) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 1026919677798301748) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269451923604) (lf 124809469149206) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007221) (lf 6789149499130388987926) (lf 2007221) (lf 2007221))) (node (node (lf 12416393367) (lf 1080981567239487574) (lf 12416393367) (lf 12416393367)) (node (lf 1423205656064065564) (lf 8053801014) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 53332287299617) (lf 16846127164) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178761) (lf 8560036935707285307424) (lf 3178761) (lf 3178761))) (node (node (lf 12013854883) (lf 98962086723612) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 8855401037858544992332) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755017) (lf 999887087601975308) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522875) (lf 14899527718) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335897) (lf 3391869) (lf 335897) (lf 335897)) (node (lf 34637904994319) (lf 837765192095285294) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396716473473078755400) (lf 1022398488668962828) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13577312605488510992464) (lf 8559982885914686996500) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940557) (lf 1135006071070359604) (lf 14026940557) (lf 14026940557)) (node (lf 828761849185206420) (lf 1008905279020679220) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804250415255) (lf 16845586458) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528305946681) (lf 7969849206241004863510) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 50031738707987) (lf 1026943867054456837) (lf 50031738707987) (lf 50031738707987)) (node (lf 139650796044462) (lf 131949449314358) (lf 139650796044462) (lf 139650796044462)) (node (lf 1013431976714764448) (lf 15235334214) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277077) (lf 7969876233336327274528) (lf 3277077) (lf 3277077))) (node (node (lf 56628003282983) (lf 8053506076) (lf 56628003282983) (lf 56628003282983)) (node (lf 6107537483) (lf 1144026463994839116) (lf 6107537483) (lf 6107537483)) (node (lf 1080992018976014504) (lf 104463000387596) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3342663) (lf 855785088431390776) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646761) (lf 98965106622492) (lf 1646761) (lf 1646761)) (node (lf 105015105904783) (lf 8855274920576303972398) (lf 105015105904783) (lf 105015105904783)) (node (lf 132506252353681) (lf 1022399588314824718) (lf 132506252353681) (lf 132506252353681)) (node (lf 974931) (lf 990888684977258516) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 8926462006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1080962874669400116) (lf 1515577) (lf 1515577)) (node (lf 66526426882121) (lf 16845635616) (lf 66526426882121) (lf 66526426882121)) (node (lf 1711436586065756220) (lf 7674566195271317061658) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 33537319477261) (lf 126451891093511) (lf 33537319477261) (lf 33537319477261)) (node (lf 8338874188302428700867) (lf 8265105217603160948794) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 1859806) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244321) (lf 8560081973902582349860) (lf 3244321) (lf 3244321))) (node (node (lf 7046766631) (lf 1026932871938015260) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082885) (lf 1135024762164019286) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941675) (lf 6124994650483552600078) (lf 1941675) (lf 1941675)) (node (lf 3342681) (lf 122059749982268) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 286727) (lf 3490139) (lf 127558113624124) (lf 286727)) (node (lf 7046832169) (lf 1144026463994478620) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301381) (lf 1135030259721961562) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859787) (lf 5903651735997144842254) (lf 1859787) (lf 1859787))) (node (node (lf 9597722763) (lf 123151744991237) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 9371864819434403758126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839151123) (lf 1022435872199081998) (lf 5839151123) (lf 5839151123)) (node (lf 2023669) (lf 101165002326036) (lf 2023669) (lf 2023669))) (node (node (lf 10182836931263069331460) (lf 918836587491065914) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 66524279119913) (lf 9372080995515052818484) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900403601495359512) (lf 1022431475628900388) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 139105000063196) (lf 90170288537626) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 2214813719) (lf 1135039056419192944) (lf 2214813719) (lf 2214813719)) (node (lf 11953940561512800755716) (lf 1008908577555562554) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108474179749) (lf 5903597691702104670220) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260709) (lf 855774093315112996) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3539303) (lf 127556503011396) (lf 1335443)) (node (lf 3154468875) (lf 1026943867054456860) (lf 3154468875) (lf 3154468875)) (node (lf 14966989003) (lf 8855473106447699329120) (lf 14966989003) (lf 14966989003)) (node (lf 1974509) (lf 96766553096206) (lf 1974509) (lf 1974509))) (node (node (lf 13758472331) (lf 95666571755566) (lf 13758472331) (lf 13758472331)) (node (lf 1450129) (lf 8855473078959908634670) (lf 1450129) (lf 1450129)) (node (lf 16443449541) (lf 1022435872601735188) (lf 16443449541) (lf 16443449541)) (node (lf 8389599349) (lf 5903651740395191353366) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797335) (lf 1035940073407561804) (lf 2214797335) (lf 2214797335)) (node (lf 105015911211163) (lf 1144026463994478646) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 124806918275128) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 990896381961420826) (lf 3162371) (lf 3162371))) (node (node (lf 10625756950164750401552) (lf 1008901980485435420) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14430036163) (lf 9298194943326812946490) (lf 14430036163) (lf 14430036163)) (node (lf 9076870068535266394310) (lf 6789095450437302304780) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473719) (lf 120957419618342) (lf 3473719) (lf 3473719)))) (node (node (node (lf 581639) (lf 3506547) (lf 127557845188696) (lf 581639)) (node (lf 15906152589) (lf 1135039055815114780) (lf 15906152589) (lf 15906152589)) (node (lf 999913480043151502) (lf 1144039658134372452) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1974511) (lf 14765113358) (lf 1974511) (lf 1974511))) (node (node (lf 3288473613) (lf 963869285229969460) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286629) (lf 8264979113515059462196) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419557713788998) (lf 1022405086678351898) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147447) (lf 8560081966206000955414) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416458905) (lf 1144031961552699397) (lf 12416458905) (lf 12416458905)) (node (lf 4228341807) (lf 123153356161078) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212113) (lf 1022431477373730878) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326217) (lf 828750296393383968) (lf 3326217) (lf 3326217))) (node (node (lf 10773348927599102173188) (lf 98964099989532) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14027399367) (lf 1135019264605634636) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642313) (lf 91268860657676) (lf 66528037642313) (lf 66528037642313)) (node (lf 3350935) (lf 120958090706992) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384583) (lf 3539325) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122137102) (lf 1026916379263418414) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101206733) (lf 1022408384273760268) (lf 15101206733) (lf 15101206733)) (node (lf 132507057660081) (lf 999887088138846228) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1543675923) (lf 6040240133) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296204436) (lf 1144013269855060020) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122609976533143) (lf 124805307662368) (lf 122609976533143) (lf 122609976533143)) (node (lf 113643491687329514818043960) (lf 108861718052886) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12483518602) (lf 1080989263955099748) (lf 12483518602) (lf 12483518602)) (node (lf 104465954111648) (lf 1144052852273938486) (lf 104465954111648) (lf 104465954111648)) (node (lf 843875) (lf 13959454800) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 999913477223612448) (lf 3227927) (lf 3227927))) (node (node (lf 88859811120682653817520134) (lf 102260621656092) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980235) (lf 1144031961552732246) (lf 13758980235) (lf 13758980235)) (node (lf 909411) (lf 1044956069225103372) (lf 909411) (lf 909411)) (node (lf 3211601) (lf 114361557975096) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3408225) (lf 108864402407486) (lf 548883)) (node (lf 12416524455) (lf 1035945568885194780) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301325) (lf 1080990361923141722) (lf 121510062301325) (lf 121510062301325)) (node (lf 1663147) (lf 999883789201260558) (lf 1663147) (lf 1663147))) (node (node (lf 10403045515) (lf 131950321729564) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688745) (lf 9371909855430677545006) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728707) (lf 16845488142) (lf 1728707) (lf 1728707)) (node (lf 2007219) (lf 1044916484390223892) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 102263507599418) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 1026922976333217846) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 1022418281623388198) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529086) (lf 8560081968405024210970) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228128791) (lf 1144046255204073479) (lf 4228128791) (lf 4228128791)) (node (lf 13758963909) (lf 1135009369000984634) (lf 13758963909) (lf 13758963909)) (node (lf 9003056068993060733092) (lf 7674485122781442850828) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408175) (lf 114360215797796) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1089541) (lf 3457387) (lf 8560262136579375169606) (lf 1089541)) (node (lf 1400995) (lf 1135030259721961500) (lf 1400995) (lf 1400995)) (node (lf 14027382927) (lf 9298240000213807661152) (lf 14027382927) (lf 14027382927)) (node (lf 16980484301) (lf 855761998687207438) (lf 16980484301) (lf 16980484301))) (node (node (lf 3154255887) (lf 963865986695086126) (lf 3154255887) (lf 3154255887)) (node (lf 16174686353) (lf 9298239972726016966702) (lf 16174686353) (lf 16174686353)) (node (lf 14832672917) (lf 1022405086409916438) (lf 14832672917) (lf 14832672917)) (node (lf 8389566517) (lf 84672461881366) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410069) (lf 1135019265209892940) (lf 3825410069) (lf 3825410069)) (node (lf 1126002723126591642) (lf 1080981565829988406) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 138553499295948) (lf 1022435875017654328) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293443) (lf 114359544709146) (lf 3293443) (lf 3293443))) (node (node (lf 1335331) (lf 95665565057052) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 9372026955618059157562) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 999883789067042828) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277113) (lf 990896382766727206) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 129754184630412) (lf 1144052852273938460) (lf 129754184630412) (lf 129754184630412)) (node (lf 1071978770662473870) (lf 1135033558257041510) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040911023) (lf 999881590580625428) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 1035926879268028468) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337380) (lf 9371783757939645825076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110882003) (lf 1022431474957811738) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798679) (lf 990893083158052886) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 131950321729626) (lf 1269787) (lf 1269787)) (node (lf 69823216672815) (lf 125352379449398) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025113761) (lf 16845881406) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260685) (lf 972865486348320800) (lf 3260685) (lf 3260685))) (node (node (lf 12148088997) (lf 112155286749212) (lf 12148088997) (lf 12148088997)) (node (lf 14564270277) (lf 8855473095452583051340) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404841) (lf 828739301277106188) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293509) (lf 107763951239216) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384581) (lf 3441023) (lf 1384581) (lf 1384581)) (node (lf 97318524510351) (lf 1135002771930923054) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948553) (lf 1022431474018287628) (lf 16174948553) (lf 16174948553)) (node (lf 8892402629997261095088) (lf 7231862348601457147924) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013707411) (lf 126452763508790) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 8486529193584326639668) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 1022431475360464928) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007675) (lf 14765178902) (lf 1007675) (lf 1007675))) (node (node (lf 18143888236557) (lf 125353386246244) (lf 18143888236557) (lf 18143888236557)) (node (lf 12349472928) (lf 8412634134196832010298) (lf 12349472928) (lf 12349472928)) (node (lf 1892579) (lf 124809469689944) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 122060555943968) (lf 3490077) (lf 3490077))) (node (node (lf 1035920284480454790) (lf 1080966172666970140) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388921925) (lf 1026938370838528086) (lf 44535388921925) (lf 44535388921925)) (node (lf 811051) (lf 6124985643284297842702) (lf 811051) (lf 811051)) (node (lf 3424599) (lf 14899675192) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 14899724350) (lf 1335429)) (node (lf 15637749925) (lf 1144031961552699420) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629901) (lf 1135039055815114842) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389533805) (lf 7010483402019495477262) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624369291) (lf 9060679708) (lf 13624369291) (lf 13624369291)) (node (lf 1369155862660448272) (lf 1144009971320176686) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14832836819) (lf 1022407285298987028) (lf 14832836819) (lf 14832836819)) (node (lf 2023603) (lf 108861583835156) (lf 2023603) (lf 2023603))) (node (node (lf 5838921751) (lf 102263507845178) (lf 5838921751) (lf 5838921751)) (node (lf 34638710399003) (lf 1135009369000722486) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101272217) (lf 1022435873809694758) (lf 15101272217) (lf 15101272217)) (node (lf 140204310388927) (lf 101165404979226) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228079631) (lf 139646903238776) (lf 4228079631) (lf 4228079631)) (node (lf 8412634141899923931268) (lf 1008908579166224442) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 6789068428839538032652) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211569) (lf 96768163708966) (lf 3211569) (lf 3211569)))) (node (node (node (lf 565253) (lf 3441009) (lf 127556637229126) (lf 565253)) (node (lf 12550758563) (lf 125352379449372) (lf 12550758563) (lf 12550758563)) (node (lf 14966939847) (lf 9372081019704308629600) (lf 14966939847) (lf 14966939847)) (node (lf 7584211047) (lf 990896381156114446) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222795) (lf 1080959577006932014) (lf 11745222795) (lf 11745222795)) (node (lf 3959873587) (lf 9372080992216517935150) (lf 3959873587) (lf 3959873587)) (node (lf 990910679371776148) (lf 1022431474689376278) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16980549813) (lf 87970996813846) (lf 16980549813) (lf 16980549813))) (node (node (lf 5973155865) (lf 117656670388310) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860061) (lf 125351037190198) (lf 68723570860061) (lf 68723570860061)) (node (lf 17114587351) (lf 124807723647036) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 14899429402) (lf 3514795) (lf 3514795))) (node (node (lf 11476967587) (lf 837768490630152220) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 963882476483821644) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 720652910220017676) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440955) (lf 118758396592166) (lf 3440955) (lf 3440955)))) (node (node (node (lf 204817) (lf 3187075) (lf 204817) (lf 204817)) (node (lf 34637904994347) (lf 810743598491795502) (lf 34637904994347) (lf 34637904994347)) (node (lf 53331750395921) (lf 9372081028500401651824) (lf 53331750395921) (lf 53331750395921)) (node (lf 1974385) (lf 7674539170375017906196) (lf 1974385) (lf 1974385))) (node (node (lf 14026940559) (lf 98964972961844) (lf 14026940559) (lf 14026940559)) (node (lf 99517816152213) (lf 963869282344288308) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 138003608715290) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783959) (lf 120956345876502) (lf 17114783959) (lf 17114783959))) (node (node (lf 6107127827) (lf 138547391594586) (lf 6107127827) (lf 6107127827)) (node (lf 17114325179) (lf 126451891093558) (lf 17114325179) (lf 17114325179)) (node (lf 123709622460577) (lf 1022435875957178438) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178773) (lf 999903581618815008) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 125351036895260) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 9298239989218691383372) (lf 15638143177) (lf 15638143177)) (node (lf 8855486620552901755048) (lf 1044912086343712780) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227975) (lf 14765391920) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646737) (lf 8926216199) (lf 1646737) (lf 1646737)) (node (lf 105015240155279) (lf 837765194242801710) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178579145) (lf 1044959917515800588) (lf 132505178579145) (lf 132505178579145)) (node (lf 974965) (lf 990883187419037716) (lf 974965) (lf 974965))) (node (node (lf 14161207443) (lf 131948911968263) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1035926878395613236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 138003608764448) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 6789122479731647971354) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025421) (lf 1080990363466727526) (lf 33537051025421) (lf 33537051025421)) (node (lf 13356277955) (lf 9298077849736501100602) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 15235530972) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522847) (lf 127554087092256) (lf 3522847) (lf 3522847))) (node (node (lf 2751782949) (lf 963882476215304220) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386380) (lf 1080981566367072342) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941731) (lf 81373390077966) (lf 1941731) (lf 1941731)) (node (lf 3211609) (lf 13153894460) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335431) (lf 3359079) (lf 114362363281476) (lf 1335431)) (node (lf 8560118009301034123428) (lf 131948912263196) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854109071898132620) (lf 1144052852273938522) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501005) (lf 87970459942926) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887580933094851559428) (lf 139646903238684) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879702673) (lf 8486529190285791756334) (lf 11879702673) (lf 11879702673)) (node (lf 14161584277) (lf 1022424877485293588) (lf 14161584277) (lf 14161584277)) (node (lf 1859763) (lf 118757188632596) (lf 1859763) (lf 1859763))) (node (node (lf 117657945956486) (lf 963882479369502796) (lf 117657945956486) (lf 117657945956486)) (node (lf 94905178124558541550600218) (lf 1026932871938015286) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1558312547387064346) (lf 1022431476434206768) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1148555360443678910) (lf 120956614311962) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1288063580436086798) (lf 837765192095219740) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 98531217821732469624815622) (lf 8855464078357723643962) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777063) (lf 81373255860236) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391797) (lf 990893084231794726) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1613957) (lf 3359091) (lf 14899871824) (lf 1613957)) (node (lf 11476967565) (lf 126451891093532) (lf 11476967565) (lf 11476967565)) (node (lf 14966907023) (lf 1080989262948466788) (lf 14966907023) (lf 14966907023)) (node (lf 7449927727) (lf 108861181181966) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731791) (lf 1144009971790233646) (lf 2214731791) (lf 2214731791)) (node (lf 12550824099) (lf 98964100005940) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269854576788) (lf 1044959918186889238) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2023543) (lf 747680005542428694) (lf 2023543) (lf 2023543))) (node (node (lf 14563877015) (lf 117656670634070) (lf 14563877015) (lf 14563877015)) (node (lf 1564735) (lf 138546787336246) (lf 1564735) (lf 1564735)) (node (lf 193520556769360) (lf 15235530812) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211529) (lf 91270202834976) (lf 3211529) (lf 3211529))) (node (node (lf 8338730055520019054755) (lf 1008905279020367900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352521) (lf 963882478497087564) (lf 5973352521) (lf 5973352521)) (node (lf 66527500754985) (lf 8560009903114404757516) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195197) (lf 127554489745446) (lf 3195197) (lf 3195197)))) (node (node (node (lf 598057) (lf 3416479) (lf 598057) (lf 598057)) (node (lf 25841409253391) (lf 918829986595913774) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396644407632368042000) (lf 1022399588180606988) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13577312605488510992432) (lf 84672327663636) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879587985) (lf 1144013270325116980) (lf 11879587985) (lf 11879587985)) (node (lf 1098979476296319140) (lf 1035926877187555380) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122609976631495) (lf 1022407286104293408) (lf 122609976631495) (lf 122609976631495)) (node (lf 66527500640313) (lf 990896381692985366) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50031738707979) (lf 123154228772960) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819308721) (lf 1135039055815114806) (lf 12819308721) (lf 12819308721)) (node (lf 1013431976714698912) (lf 1022435876628267088) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293461) (lf 999906880153747488) (lf 3293461) (lf 3293461))) (node (node (lf 30239724199971) (lf 138546787041308) (lf 30239724199971) (lf 30239724199971)) (node (lf 6107521091) (lf 9372081008709192351820) (lf 6107521091) (lf 6107521091)) (node (lf 909421) (lf 990900779068473356) (lf 909421) (lf 909421)) (node (lf 3375437) (lf 120958627577912) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7379454317793767374980) (lf 9060139036) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105872015) (lf 837765196256067630) (lf 105015105872015) (lf 105015105872015)) (node (lf 8855446076609772716176) (lf 1022401787338113038) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974899) (lf 96766955749396) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 8053506055) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 9298239976024551850036) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882073) (lf 1022408385884373028) (lf 66526426882073) (lf 66526426882073)) (node (lf 1711436586065690684) (lf 7969714100451206758426) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 33537050976269) (lf 126452897874022) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 8486466146488078221370) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 2056414) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277089) (lf 96768029491236) (lf 3277089) (lf 3277089))) (node (node (lf 3288670245) (lf 1035940071326973980) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301387) (lf 1144031961552978006) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958115) (lf 7010438366023221690382) (lf 1958115) (lf 1958115)) (node (lf 3359067) (lf 13959299132) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p31889 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ce03b807b035944c68968abea25f1914391512d8d9a1c42408c6e910d221b439d873310b6200489547378e6e20423a1c0610e860c32895c5210a3e178c33c86f8a2530d4455f512781e60482892c6392129448e7de82ef1de513d62478491005913be27a869509dd448632086eb0d9a0d3c387511f90a221ba88ec3eb07d200b288dc6eb0df243bc88cc6eb0d9218f438751178ade19341d586d90b5d44561f19104a2270d6c38f51118422082c2c5510f8ade15cc0f65057a0ae1c32415c73b105617ca886c6272192092c14d81ec900f1cdc403510b90b61be20f4c85f100102de05b82e7036a235c10581e921e608c446d910b03d50f9e1f383e50059442e37a83eb07d200b41608355065142268448800a21300a40b15107a1ae21ba881c67d0e191f8e2b8857300591cd6365870c8b3720ec3f1452b8a5618bc38340b78b3602dc57b82310ade18e437586f503d2075c883910306520ac434b8abf0d9a0d44387886910de1cec39a88330f4a197c17d85b12211440e31c828d157e0d4437a8329157e1b34196814f037a1a5c158856f0dd607a40eb88db0e1e21bc43987350e6e1e943ba82fb05ea440c17e85a706ce08440d181eb050e02b40ce5109a206169a883c6130c3218441f18ad2a2070eac08b8ad8a1d3197c42e885f1069166e874859aa0ab4144419459b816e2bdc2cd8af320aa440a882c6332189440e19f910110d21cec42d856f03d208c430a86eb0dea18443188b030d5a1be282ac59b15e6185419f91010dd60f6c2fd8ae320aa43f458150558d6a1bd4382470982a6271a2cdc6f5067e4404434873b106602dc57b86390dd641541ed85fb07c62b4c57186190b3616c432e845515d61ae487e8b030a521c2287ec86d0e662004434873b10b61be433c851c8b3715bc2cd40b78c72075c2b386c9016e0cfc880886f0e6a208c2cc90fd0b6615b457951018c7243fe375870ea1fb1b242b3863903ae16642d885b315e6166c82ac1e921e5166e2fd86b90b1502de36485930c721bac0f481d711b6235c87d869f0d4241540de82c121ea083455f8235050e0d4405b802d0b361cd4437870e8b370fa42b388230b32166c2d9839915e60e341be50fb8dea08c419450f990b643de39d88690e1943d60de81f2a1e715b431690c4a1e30d3c55f50efa1b621a23cac6050c020ca239cc7390f2907a60f486050bea4322876c59921d71e4486bc85110454196112826283d3075c86b81b521d6295c0f486490ca62c1457e8af70d92159c31a870d10de1cd441185990b662bcc35c9064905b20b42f947f1904a20ec3f850eb84aa236c32681f0a1d31b3455f50e78be6201441d882ea1cb1bb428e86790df9438e15b831aa1c3089415b8322a0cb17fc2fa90648e1b1bac38650658b1641942c850d791b6435a86fc529209d43763ff90db90d6216a86cc6eb0e2a4364133479390761e4a86cc793107621c286bc1eb0c9e07ba86ac04d03d6193c85050d3807203c4086430b861601843a1c7af0b3f20c43a14275809a167c13a81ec85cf00f410581b503a90b7616e868f05cd4346026820d04e207aa078c0f101de1a8a867c2b90651135634b86a109d9133e26784d50d45433601d814300fd432e2d183cb21714326106820b0495431e21b90c7075a10ac1bb8418a18f0f141e38418a18b1bd41188610a18719341f18610a16b08b485a50b9809a42e2860c04d041e01fa85fc0ed021942f61028308a17703b40a1810ca17307bc01583aca16f139426f86a2a16b193c14250b3809e0f2c03f50b19eee196c7b450af807242a2856c35f1e8942ae2b786f30daa1a8a854c0ed05b20432853c0ab214b18cc12550a386c20d947e6478390b21e0a850c20b009a06d40f7509f84e24276026820d03e11f4e42b87d28f6b0c8c0d087b510be1dca380c73b10b61c0284dc6e90f661eec39d873710b6201c28f85210cf2178c38050998ca60d6438f50978de218a43598704a12b1bac36683510e29424e1ea807ea123210c42887b6a11f21ac3d9508d8dd60adc366832320c61c3a845c86b10194226399886ca10f1a3c38250858dea08c419650838dd61ed43dd87330e6e21b4403870d0bd21482840cc4b20ff1bc431886b50e0941f615c82e4a0f715b42c4505982a6416283cc15b064541de828880c8bab175462450738de241ca83ac117033541ce3188704a0e3074c837c56d072a1642836c6f504620cba835c6eb0e221c4c33b85df0df530e6375815118721cec42d86fd0cee19ec388831d20c721b4626c85f0f6930e637587b310d20c7433f8710979f0ad418d4ba38de21c122eacc4d1872313436086eb0e222e8c62586f10d6a418c5e785d5181d2f3e4368733100214b45e79059181d41a637890638c621c225d1cc4d0d821bac5d1885b0e7621a43888c3986a22d525d1c6a7189a1bac37c86fd0c26186c61c906317460cdc51e506587a2176a831c6f504624194831832ea0cb08c48328325147a0ce457a86bb03a6419e125835f05bd419637a832920c70ae451e833915e9418637587ff10021cec399885b10da1be42ef870ca0bf16c4371505b82b6089482d851ea0bb18bc378852d0e0d416e3418322a0b30f7429050578be621b4416c85f1059415615f81eea0a71bb40ad831ea0a321ac434504f8d6a1c222eac1531479174e2e9807d0ba9) (ReplayFast.packedGroup 6 0x348c2db85c116961ae42c484a11fad2cb681d8c2b165a16dc32d8a6904b648047204b2d823e47f453491f9165947f68fe920584b63934900c0d306dd47f6361811f0d4e47f427c85190dc2212c4358869209a453429a8a70a3fb298477a91f5208e063427d90b10356299281dcf0f1e86047c09f91eb0cb63f9c36f903a9e873d0c8f6cf971f8a0bbc7644f439856196c7f382ef1dd13c3e7df8ff105de3bd4893811f027604840398ec7a40a3dda5acc1f10bb647b40398b5918962abc5af91fd03c6449c09d8121004202e4712cf0b1e7e06247114b5996b22acc5b18c4f03c63e5c615cfbf0cb63ed25acc073185647ac0a4813f24022d642db8ec71e86061c0c68f0f1c4a47be04780b8985730ac5378b590b6e3efc12d920716b216dc59991f502920dba615d1ef17ea045c615920782760dba615c36f0352052461551ef80e616dc8f79127027604848589205804202e4901ce4d03123ce28f9c1e30b6e3efa8f6c1f10bb6047c03f91fd23e647b49008b590b6e3f6a900d1ff0b6e2fd408b8ec8a3ff3e547e182ef1d8d47f66258aaf16be47ec5fc51f3823e47cc5598bfd16c6313c8fdc1e3022e3b128f9c11f23e629bc5ac8b330b6e3efc8fcc25b23ea47de28c81ab06dd47d677a90471c9a1314826843f206d47ce8f78bf5022e0dbc0d58519185730ac8f8c4fb1dd547be2db8fbf03c62a3408b8ef4a3db2acc5fe8b63189e3aee08b81e31d7547ae7ed8fd50dbe3f121bdc44d08960dec1d651e98d4603f48f151e78926125401651e59eaa3ffc29e9004a3c7182430380990fc5478631e8598a3bf01240268284a3bb1bb43758c1e8e2b18fc3648714a3b738ec12d8fb0a3b3104c780c48d097536b60b681791b593ace32383e30895007e033801f03a9386e7808eb30326386a8ebc01b003a058a8eac64708d219c2380c6e90e01256e0aa895aa3a70d241a08904a3a3159c31f86d103c61662387c6e90e1d473e8758262a39b1ab430d91cb8dd21bea8e4c2a9046209328e3cf8b1d220b2c7f051c585ea1e9443051c382e6331a37ec6e90df92f3e1128bcea3830a3413150db9cd637040b98f049df3191c23886709b6f120c28f470f8df6436c3874da98f6636dc0b98ef88f6705b40bc8da88e031c043d944d189a21a8a8dfc6ef044a0d0418d51bd8552094a8ddc6050ce142468488684a1db14c42b042678c7e1b440f190ed04cd46e60fb8d18a343468403051b78c8e11c433551b58c8a1c7a8d9c649054219b28d8c2a9007200f4129481b9076206a8d7c63d0b2d46b6424874100c146ae231897592ea01828c4c061231207128d4c81910a221823b1c8570ec5210642f88410d09469e3fb875990b21d628d2c797052d468e030809f23431d2c39f47f98ff221248cfc77d034d467609f811a88fb11f403f519b90de1e9642887a4a3331ac4421c85110861a123cfc85f0f3d465e42487f88eab215c3aa51958d9218f422483990e2a441c2cb5193a2d21ee23f8c6cf098e1fc42cb474b90b21d2a8c8c14901be01fa8c7c345069229ba8c6c0e100fd462e154836ea3131e0c39f5187989a1e8a8c2c5090b3f01842cf87fa92eb25d43a051838ff225d642487e88f0b21243c2497392e625d403f518181ae01fa0b3c14b00fd05960b3802102c90ab615782ad00fd45fe14d8649050d149618f91770a4912fe0ff81c4896f12dc34684bea2fb06942a1517b85820afc1f351138de6194c88951798dda0adc0ad90790a3e45de3de87c9101145d637986d50c961c7a881c6ef068a44b2845c5430fff422c3ff50df8da6440a399c6f121bd02de3998acd016e2c142fe85f90bea0d5c8a7d14f0e3d45ce08b8803099a45c642887ee8e671ccc3188b02a0af18e43659056a2df038c03f51298f921ef2399c63315a61bbc894885b10d61ffc57183dd0e6545b614c8282a2d70a64143516990762092871c6ef068a438a387c8690f661bac387867f063544ae847885aa2531bbc30986f90d5a18b457950878dde1cce0ad85208e131bd484340b7a25202dc400873310da44aa05bc0b70e12451452b5167957e45963758351225944c6364863d0e1944ae3759130a207045c17d40b7829e02dc5818ae30517204488140b78e12295c11a86f506aa0cb4194868f05821c1457e80b7225617d41459163811e058a895c6f50e12295c11a8355210f421c19447058c461c12878c469089141661f18418a09f0f4403f47138a1612d2384cae321e21904375871310da1ccc82787091605413e82c86f50c62413a82cd0f10c821bac389886d0e662004571912b160614b45699059138d44ae87886410dd61c4c436873315c61c26384912aa2c3120c28e515f8b3e01823d6c8490f59457610b85da8f63202c3d8515b890613228acc6f506b61c8a8abc5a30bb14556312866aa2a718e488551518e761c328a7c6970651453631c870c905f192433845f3905e17ca8a5c6490505452608b8ef2a28f1b5c38e50e58e66217239dc6ed10d221b439d873310b6200487285e30dfd43f637683dd0c3e43f28a2c6f5046a0d541965143846a18428a0c3950831442e37688112216440a88fd11f0fdd44fe34786a1097144f627c84b8a2171ffc386873b0cee442a89dc86b0ffd440e37685210a3e17a4881512b8dda200442e912aa273448455f5137834a3dd289ac6eb0e25)) (q (ReplayFast.packedGroup 6 0x1c9e42b87268f17215c3c54685908e1a123a3c8450d091d1641f868480c31d1c030473f8e8a018239ec73f00c11cc639e806080231cc4008472d8e5a0042397c72f00211cae39580108e531ca400847bd8f7a1f2443a90fe90030d2c0ad831d0d061bac18f85f10cfe17ac87f886d10be2004291431b8dde0c6a191c6ef06450c76377831c86431bbc19046f98dd21be237fc6e90dfd148637685208a3b1bb428e451f8dda147a291c6ed0a4515ee2b2857a8afb15942be4d6b8096467268ec6f3236931262348eb297e718948ea4b59845a45fa5a5c6f3225d1c163788704965b194c8ac4b238de6451a534c04d21e909d6106827494cb082c86a48ff8ada4442434c04b224d14ae378852a90bb1bd48674825807642ea411c21121951fbe01d90be8e4b050c85747238de642620f5c04d03d507b602681ec83df01340f741f3809a07ca1d6c04f07591c8637987208e3f1bcc38f471d8de61c8a383c6f30e391c0e379872483e301340f843318dea0cc2055c039015506fe2b981be86fb15c41be410d807604322d7c56f0b5d0476025811c8243012c090411f8096047a05cc0490171046e025811a8b1715b42c5458f8ada163a2d6c56f0b5916ae2b785aa8b5315bc2d445a78ade169a0eac03d03a90e5e01f839686531bd4194432b8dea0caa196c6f506590cbe37a832e8b1b15b42c645918ada164232cc6f10e0d16fe37887028b771ba48ee401f807a007a2c4c04d221d00ae5af802b165e2cec30986e90c5a18cc5a68b210d5a0f7437c90dd22c1087e0ad909b20a500ae5af802b0bfe2d5459786cf14d618fc2b388f711e6047c5ae86a70ca22d841a9911910d221c4435883b1096209410f85970dc21b8c8f08137098a13ec0ee8ee90b7e3b2210fcb5514d62d841a9911910de21443f78b5d11ea162410f81f114ca01fa10fcb5d16aa16d45a685b111fe087a2c4cb5d16aa16c459786cf03ae165432c825b14d21b7c42e421f83a2087a231c61b0d5a446a1bdc35702c900ae2c48b55165e1b3c535863f0ace2d7c37488f5023e2d7423186a700ea07d401585d3042215b41bd85bb0b323474762881f10461bec43588511c46212c43781990dc2446427d8b610e822d121bdcb550ace29ac59788f711e6047c7e98d251d921bec0898e2706f606640578b230a761d0447d8b611fa210dc8ca4b2396ba2cbc28c8b4509f63f522ddcb5d16aa2cbc3678a6b0c7e159c08f825904b616ec5918b610e2a21a4438886b1076212c41286e1098a165a591cb5d165e1bcc3a086fb0a322d1427d8e4280571b3c31f85671b0a360c7ed8ef50df6393412d8fbf0b3207cc40f802b10d60eb44259037098a1b823a0c6f30a6a1c741bd86930df51c9e39380108b7f033c47d45898e8216c45978b5511ea23dc479811f16ba118c2da85bf169a15b459685890d722c8a596cb550b6a2d342b68b2d0dbe23fc7db4b2d8ada3e8c47fc6b9222116262b685190d7214ec2c4911111fe0e347da8ec502520eb406788fb1f652c8e888865891ff15b435c858922220e347ce8ebd075a033c08988fb1f352176263848316751d065aa81d70b6223d45ae84630b6a087c0e88b4c8b7738146618cc50df5118e2ed8b590b7607c408f807f08c621743a08fda90bb31245ae8aad1d762fda3a0c11f03e2176c8f6865996aa16d45a6856d1f2e165447f8fd088c7047c0f8846318922d7455691fb17ed118e42e82070176047c0f8865911e623dc5aa8b2f14d616f45918ec51f6a3e8c08986df00c23edc3a08519109214ec3f4846296472d542de8b2f040e02ec2ca825b14d21b7c5918b2d0266044c75b4b2d91ee23cc14bc0610e8221243cc82969647034c72185190a9a0dea534ce2d1fca10fc7f7465990ba047c0f885db14ca29a455386590b6a16547698cc315423b9c18083ad14aa0ddc35d858894d3078c12d8bf3022e48047024a659f461b7c8fb8fb691ff1ae41d683770b1121760f885db10ba29ac9028fbe91f70ecc8d5485d83e2176c7874659822e2a222ddc1f10cb22994039812310ba29b45ab88fb11fe2c8c7ed85b90b7607c47cb8fd30b2a3f441d68025005202e40908e27018629a2591cc2b05220a3c12d8b230cb616e41858fe6964741047f88e4d061602e41d98025075a40da42ec07310ba449c09d8121005200841d680b916463d1478881891c4d2c8e61590b12406196c8168e410b2a096c5544a658cb207c408f807f017621745368b5711f623fc5328fdb0b7216ec534cfc514d23b22532c11f10ba23fc47d8b57017630ac147825b14ca196c2dc8fe71dd229a6094830a94cb047c59888ff11f602ec8208ff11dea47d472681290a320344185845316460f8c293841e90bb21747a191fe90bb30ac7a18ff105de3bd232cc1f1165a01cc32c91eb029204fc7a28ec9031a061c71391ef1e211966039903b1856217432c912702763b1c090485d8b6e196c5348d6b1ad2096c72086fb8172024404986108cb307e4022812300e6185c6c090411fe23bd432c80cf14ca13e40a481451eee3a9407386fb14d2096c0c38e4d23de3ce237dc0330d4e1ba436186e110a6213441d885f104a21742cb86fb076605ec164806102021d6439f4a6580e6299412d8e4d01720244043824e94cb411c77a8a6123ea13ec0c68a65035242c2596c1f1207601fc59691eb1fb6) (ReplayFast.packedGroup 6 0x46ae59d919da0a620428cac653164545e61ac91618ca61c726bacb450056451c5978b5d0a3213ec8b0811f0a322cbc5a28b5d09f63bac59d8539090635d45af905d16420f7428e913b101a15040c78359202535d659d84fb1ae635d432a910f16420f8c3158611046a2c4c0b2815b1e6145865ae8b55169a174c2da90468fff147c3ff8540a28f00ac32a8b550a6e2d8459d913110da07a45ae914716be456682e8b2107ba414c290514790da439435390fd10221be4590815b0c360f8c58990f3169942fe30f86f894d716c42da8b4d101f18ac81d47158dae1c8a015c02b14d62d544078467164242fc888912f21ea2d841a98715228e453e84b8b5ea28f43f459d512f96ba2cbc59d910f225b2d7c893c6290e6544465ae8b55169a174c2da904ca21f1a9c886c61f2176433e86e86f8a17f14d45b08b3b06a6433c38a480f805611445358b55168a203c87090bf21eb194459150e1968a2d74597851909f64112407c45114d610cc40750d98c5e14b42df50d581c206b2407cb45217e2d145ae8537023e2cbc28c8b3b09f6120c7218eeb0a7e064c40781e90a3d434e2698518a19f43f45af90cb8c621cca863c7370a7d42fe5b083530e2a21cc39b917d13b542ee24190af87ba1472089c6510a6a1c1a015c02b022642b636b853720b53ede79b81871de523ee70f818f1c09214e10d85d6852f0a9c7db41dd81e6046a089ca6b16c20d4c5aa871510e221bc4369169101607a45ae82972132044c5af8631215a1aa42da81dc82272d745358b6106a61c54437880b10e245a435381dd0b6a2d3435c862d11f223d42c58213022507765b086c914d60d4c31f88f31fe241042cc859720321b840ee8363026e3ddc066853d11f50a5e5ae8a6b16c20d4c5aa82970c2618c45af86a722350a5e5ae8a6b16c20d4c5aa871510da07a4437880b10e245a4364863f11e623dc4298b5f215e0a5c856d0ad16990a5e35485b50dc61b8482085971fb608141da8137052d42be2e990ad8d6642a62df852d13b62cec590908d82a636061ee852090a72d745358b6106a62d543538d8108c62d344298b2120771ae4818c39520f53d0e7ec903f052f033c14b4d8196ba1a9c1a98b550ba6176c10b86b90b220e5459088538c3e446a3f8c4ef09da125408d4113854e01fa015cb5514d618fc08f802b1b022d7c7a18b5d2132044c3148b4d0d5216d4429411380563d0c84c8b5d213a2cbc08f8b5514d618fc8188fbf1fe2214c0ee86790dba044c3f84f43805636045af8b55165e047c535863f16c20d4c38a887110de45a44058b5d213218c45d186a50d663d0c8534d81805642645ae86a7023e2d54535863f1b02214c2da8b4d0c5a40c65aa8b5d0b6a2d3484c909d211a42a484c8b5d165e194429a8b450a3213ec81884371f3a40ea854cb5d073216547d186df0a6a14647da508da13a2d5482d8fbd0d0e165483d8f9d2069214e5ae8b2f209a3bd442984c5208e14d428c485396aa2cbc367859722d214d44298b450e8313ec3704113965e047c77a811320821d04262853b0a32411a807c22506451d065a288f911e623ec32880bb0e813606353909d16aa2cbc367811f14d618fc5b083530e2a21c44378d8122d2202c84690a70b6a16545a6900f087a10dc7ce903b0c26446a81dc56d20f61634344823b0c21403e5358b6106a6403c773903b06c638fc0c68f62a14f1b3c2cb86e1098a3bd284cc21b0bb542365358b6106a6405c779903b06c6392c83cc18d1ee9416e32887069b030d4c1468fb11b023b141b1818d1e7d415e2b18b3b21fa149c5904f0f815e3c3a829c15313b5111e3018446a07723e447a80d51f6f0a8c03f4fb59f6e16548184fb39fde1b7c8224f9d86ee0eb2410c82d104100ae47c907f00553e6e35a8ba29e8716d45a64f0f8e4e1cc2763d1d90a5d23ee02388fa8a4b1bbc2924ebd8dd6415a3dac6ef0f693aee1a3905a8df7012437d47f18ace1fc2759c34322f136de026910c9b0b05048694d818c82436261cc039214d099e2b38266979f1bcc8a7486b809e431a42fc33718712166377907890af0d1484648518ace478238ac6eb0e291ece0bd87b2909f1bbc5e748498ace46ba423c6272379211631391c8907f1bac6db483b8dda458225fc035097d20e61a090e090631bac8964829828642a240fc36121590c7e377831e8af315942bc4101806604022cbc5670b2d071601a81c4870700dc1c14385806e0e12051c0310145027e018809e814300c405040a58062029208cc0430231041601981048167010405941e7808a079a0f2c04503c9041e0198106870f00dc1c341c7806a071a081c03302050e76023839c873f011c1cf439b808e0e6a1d0c04707411c4637587108b33159c2cc476d90be1db240bc85f102d1d164358744902721ac40f477190d61dc2396c8310e591e1e41887868e9f20c43a747d9906220a23cdc8310f351f5e41887d88e57212439547cd90921f323b3c8490ecd1d6e424875a8f9321243eb47a98f921ea23bbc7c90eed1fce40987f28fcb204c3f2477590261dd23b7c8130edd17ce41d85f2903320ec41c480b90a2213a3d0c8510f411f4642888188f8f1f1c3e847fd8f8e1ff23f5c7c70fd51f763e387dc8f8b202c3e2479d90161e723c6c80b0f191e2640587888e53216439447cb90b21f2a3dfc8590f7d))) (q (q (ReplayFast.packedGroup 6 0x2eaa924c13f023d491e1a6834314f949164f79243868649060ad8f2aa46f14bc54c816500560d6491b81531e4648fe91f8c2f066e2e5291fd23f155e2eb41128eb3090614dc5fc523f866e2eac29b923d9702120c27d87fea46f14dc91b523b88d6036420e5239a4722bfc1998baca4730ce419b8acaa46f28444d689ef246b120c919c2251d651f9e0d281530d4e1bf442d886522761dbc39b8521030a45f42a083e1077e032423080a38fce1d2c051522f841e07c2916c07500f206b254cc35715d22a64915c5f50bfa2f3a574c6870d1e1e5438f4a9986ae48c4015921115d20d3454c89ad155a2abc52a81a506720c047aa92291fc12ba69088357246245d4015922b210a08c41948a6915d206949174ae9985e309c54c8ae9067248b2915c02b147a26b491581e303463ec484e836ca463194c11a8bcea45f48441ab82311eb20d5c19486a105820afc0b18089049e094415182a703aa06b41ca8149028212ea916c1e31f4948ae01589c5148a0c047f18f592453051c913c1ad00ea0c4a912c077072d488e86e8520a4430e2425a521f80e611fa90ec1510639486e15c82e0a43304ec08d52178eb21cf290ac1d3242718b42c8521186ae480242fc34b10bd483e2f28322a41b0ae4351497592ea1182905c80710e61c4286cc6c121b148264369207a1ca1be2902c61b0d5a1be2900c23110b92d8611b8b45847213d2597c1c90495117636c83ab091a142c276402b8056117442a8b61165e2d1459d51ff8ede0612829c3ab08892d165ae905316892cbe015845d10aa2d8459d8b5d20a6480242ac6d50c961c1a22ec85508ba14d42988b6116762cbc5a284830d961a94854445d90aa11745a2c6b516bd11765a2802b10aa2d7422e8b6120a62cea22ec6a50d0e193429b8b2f1676120c36284fb08ba1fb442691fea0d30d54535485590aa14d42988b6116762cbc9028b5f0a5241a2902cb5d23ab120c36590d98d4e42a6830851d0bc617a4590d0f90df121565a2802b0c9a15bc47c88f5167647545b0853907561b6424685a70b5e16c45ae905316be1bc486c86a316420f7490284f309f2215433c90a8a40b08440de81eb0de203d488e811b00f601cc2ee847f0c52112413d861090ab1b04370884d109621540f490510e6e1484388818b0a81414e36086a720c2414c1455201a0e62d7a8eac537165e120c8ea511fa23e13228ffc6e1098e16c41cc85a6a3fb13e437051f5a1de472a863d0c710c947668e5912b063946ae37c885b22761472342c7f30d09456632586d507920f5c2d3512d8c961b542d785a704221772888c48d09692d560c38ee288bb439437c861b0d722d321c8c21103d50e1e43286f8805700ac8d5846d167614ec8ac903f16aa2cbc5ae9111225a15d41d7910f164211741c887e9204a1f341c34b55a35645640158b5521ea14445b09111226247d489650a7a14e21b28e4c339239546ae5a29159005601ec03b89db035a44da8cec3830f8e01828accb5522b22cbc8ce8535235546768ec9159a33a2d7c5aa853716c22cec898886d03d245628cec02b00f62d548fe919d165e047c5ae853508da2d8459d863d2262443c438886f164245a440583e323920e443158527083147f68ce91d8a3f71bec22451f99026212a8cecb550a6e2d8459d919d226147de7b68f63098a3ada8a7c6f921ca1fb2897c2fd05bd449e04780b8a1c34394426402b96aa2d7436190e1229e00ac17e9111225e43d45b0913110de202c8938b5f0d4e1b9427c91f4a06b10bc81a51f5967643f4590846723db149c2ac51af81e6451e09e811aa1c3453c0158b4516ba451c5b090f5165e438427d814b208946ae5b09131235e2cea8a7d14f16aa14c429a8b6122622cec43681e916c246ac597514f805647b45b0914796aa44c443690e510de202c36482fd16ba47bc5a6914f0d4e42fc8a351ef8d5216d437151ed8a6e47628f5d07f16bd451e8a386e2a14f07a428e5031a2e2200a3cec79d0e7d3ece0a1810c94d708d419448f78c5640c2479c56d072a12ec2dec0f1021900ae535802b024601cc03c8b5511e623dc7f78b5d0bb641347d982090b7a052409f8f751de6061c0c6818f1e6e392c80b808f017209dc12a8fd90196415e39f879d052935d67d9904c94d735d4015807916aa14d42988b61165e18f4898887110de45a44058b5d0bb61b6c5358b5f0de2449c5a691c90b6a04846c180f501ee1ad43514a6b8a6a2d84898886f101621c48b4863d0a622cbc59d86a721fa2c84233851714d6415c09d90a6a3c3149c2b151dda1ba472a6bacd7523b32cbc59d8483168a47565ae84fb2151451e5358b20a153276c3ffc1a502a61ffa81dc1190ec61cc26bacb55005601e45ae85db215a2d84898886d03d22cec6ba8b5f0d6a18c48544d7590da439435386f921fa184c30d8b2120762d32015c02b1aea451c8bc8b6116aa35fc6be913122222cec8938b5f0caa43f459083e30c5646d61168610a32b149c1ca848d0a161ae425a512fa22244bc590914188ce0f8c31585272281451e5aa8b3b232a2d848a391b5165d47265ae8b55169a174c35485b5214d46f63159140a36b44c48d7c86d03d246ae829883ea32b14d46ba429f88ce0f8c222429d853e0a7403f4d7580562d546ba90e1222246545b0913110da07a48d791ab16bd46be35c86292151) (ReplayFast.packedGroup 6 0x4a48af44998932129c3514747a2d21d1a978c0f90d454bbe0738102a5db06e40ea42db842e009c07882db0b0a0752975c20b03d54ba62c385dca5cf0404972c009013d4b8e26d811ca5c303a40b98102a5bf022405552dd812a058a96dc1e70f161e023c4c7890ebd4b6687f92d7a0c60c6a96ac08b01ba02aa969c21303a943a687486f8a56b447495a504f807e413a650c033006e3282968c80b0dc5131e36284fb098d4b3e35e84f509754b362ef90fea5971b1c3628b32a59346a42bc52c78cfe0c6a962c3bf1ac94b0e34b86a109e1099611282649f3b0f147ce52c1901621ba95fc1b1038941de89a90770a854af6839823125771a3c19752b98276047a95bcff506c23f8295ac64d0c214ace0448162a563190487f4e178326385a957c33105820482956c6a70df94aae195832d0d2e181438f52a98e9e1d721fcc3dd07f111968af8464a54f1b0438852a590e64592918c35b246111963fd8506814703240518464a547187c37f52a181e6047294fc2b305ed4a764398865226a1c442ef86770df14a6e360926ca5331af435140afa0fe02ba94bd16500554a560e0857aa527193436c83ab0b4d4a461eb85dca51f0acc421528d86a61c42915c35324554a2e30d86f8a5130cd4427522b8c8244d2574c35715d248ac5d1472f8f8a1cba942c6c310854a0e06f81aca4ff1adc5d15275868e089442c5271866e0cd44e250f5868e0894404912910b1184e2f291ca850f08b412741d9845a0a1a088c15b064102be01580af182e04445d68343056e056c3098c5703b214842f885e910b2418c84a41d9856e0d0c0ec4613815e0444015861321e949be1ee9086a1eb305c5d6834324de0d6455782251d66120c87a8bf8822300ac057861324fa315c60b8a4702a604442938bd707ba14844038873212a18d43208aaf046a0d548a28a6b0582058c14c808f050d0446057811092a34224290494d8ca21c72057c613015e25344a8526b83c6437a7a1d11d0c2125465c58a1f02ca054479b494d805602bc3098a1f24d630641a886cd129a25447a1927f180549b637c90ef0e213d0e0d28711202e3dd4439836106c61cdc7f78fd922fa1504102813708a20efc7a1526b86ae49ac936834d165a2a4a936c3571fe549ae19c920115c1175614c835c81630cdc93640af805602bc058835124e102c601580af06a21b3430980b10a4e49a493a8a0081630d44366870b24d614bc05885d5202d3b0e08b8ec2a4eb43f438840afa4ea315435380af0a4e29245ec815324cb187c1ee9264a0a7193482940afa4ea02ba940c5ed0a393b0e0f18ec2a4eb184c9409282a4df49bc93a5283a4de059479b52818c2649f61ab87958e421c7434b8794a4eb0594794524d810e00b2309c02b249a16ec9408613182e315c5fc848324fa201c43990950bd619047598aaf175a4a1c57f82b324ea1aac629527da4fa20fa309d24d0c2600ac9418c1906a21b3493fcc150d4e1c4443690e524fe1be2941d24d2502184c015928306a21b349349284a50f0d5492e52859422120c86c8a44a5072fec62a86a70a4e44345ec52818a62184a93fc61f0a4e2f128e4c6af2391419e0e99067065149f60a98a46a4f30dfc1fc5277891a13ca926c5350c252a6615b924c9313418414549858272046a309ca990c26044462b41d99012201c894887310b217ac84a411180561b341a88c2f182e26144c4852f148e0fb40a981a518a620c4437886d10e61e940f487750e6e147c290819d0336150c2a08683091612241f080c302220762309ca99005649dc60c8351106221b48728c150d4e42fc37c8bc50c26186c93c8c08a4f7074c2c55279943e1ae41ca925b0b22074c5705277953202ba93ac6cd1006201c42188730bce4252939d10723a1353636c85a891ef159c3688842815f02bc29747e785720caa057c02b015e30c41a886cd016102be47b802b24d602bc0b2926f1e560d4483840af87da02bc1a6835114922ac43f3925d06722c02057c3e31a9a02bc32a9104a4d749ac1a88c54a0e30d0c5d748f787da00ac19f926b0d8e02c42ea926f24ce29245d783370fcd175619f8355015d02c66189269145502be35383e3015e054c52489ad106221c4436916921ca1be430d8a350d7223dc87985b10c9a47442ea40af8d4e1b1c1f692671316263c5248ab1034a41c4430885b10ca1e943b8913b0e6e06740cd85210a3e45f42a080af0162044408a83df0d0607661df84610fd246b4395830303b20bd2838d25b0df22c04309861b0d7a41c462152718d9a499c937c15b02a627ba936c153172949ae62a8a450d9a49a60a9926790221c42930c6c7022e120c27d9261217508e611c832ca4cb488c37c52638b6216a2930d0310991497e35c9070a4bb08d442e525b86721abc37e525990161b9292bd0f322f60ca23a2c74510b5495634085f2a4a70adc86f525183ae16ba927c6a7217d49361598acaa49715ac39352458c1e093a91fc1170da6456a54cc02b1532300c60b8a1f034a1ba491f9245171605941a181511e55491650f9231152648441a68ae106723fd291fc33f06ae0d645c58a9302a220e43dd87750336045c29b8be0a47b0d0c91bc2b706392e5684d831c953314bc54c8165005648dc9228153247a30bc5ca8343066e3c6291ec1531e46054c015923f0e461b5c7958343247a)) (q (ReplayFast.packedGroup 6 0x1b7c46c9381059604346fb48cd808a388c6468c8f008e38fc26d85a5093203dc43c4499808e38fc0228e2309b6168c72685a500a2323c646868f0d721e2c1738e2d1c424b8c7218499095638f44668df689c718b483d44db808a388c0238e3f191e323426d81ef004e06f49c384e3217204729c3c0471c7e011471184db03de009c43c8e432142388402886b90f1638b49718e4d07961762971c6b9271e1b7c71e88d909660b2c6fb4879827e4b8a26dc0451c46428471080471c7e01f403c88791c86136c1d68029023921e60228e23041e38b41088e4d00f2014436f88d9059637dc16ac0eb021901460238e3f271a011471180471c7e014416a813d027e42e47168e430b461b7c7264051858a001402882d5021613ac6fb87f70eb2041216ac2d50d7a011471180471c7e323c646887889d7014402a813b027e387c72193870a110e960238e3f00a2015426084db0a0e390a16ac2d5008e38fc1e483c500f61af425d848d0922047216ac07b0d7a011c71f8c8f191a03ac1d28e2d05aa13aa1d2c0471c7e0f2403e807b00ee1af41d251578422455a9c7c6df0aee25b2466c2cb0aee233243cc11d005203dc2d283ac874b011471180471c7e323c64683a503de009c0de84eb89c604721d2ce43008a388c0238e3f0096323c64685a30b4a393407b86df023a21e41d2807e89c7138c27586a2a71b139c72550b980f601e485c538b841e07ba9c4c0eb027204729c3c0471c7e14f4720842b1c954e0609c813d1bee0b2c7164237857e08dc194537d8b5e0e442d353758b22085c83d53378c66094286ec6a9266d266e06991268ccb199c3328610898f131c4d690dd169626cc4cd937d13454cf62418522a4b349644374b4b86ae2d2a945c50b0ac126ae36690fe93374e044d990dd091a266c430885b1016414489889ab26624a4c9b289af0b6213e436086e093374e044d9938713624cc44d786c10df2266c2ef90f7a1ee212a86ec9af270e26c486e886d21ca21bc40593751366266e99890bf1342131c4d686270d824a2c4d4899b267a1b8a86ed37521ba26ca9c3c4c726fe26b29c2c61b0b6a44ba94cc56f0db24a629c1c4bb082612e29bad37513464e0636b84c7135a4d663229358a533123494c537d898e26b49be89b126ff188c7cd537da66226943e3c6cb090642a2384c2310e1119d615686738cea17d433940118f8e00429bdc62508f219aa9bad37520fe26c499889a5090614d44d986cb21514dd626084c7135a14e49aec3571a3a46ae34b90faa1bb45944ce4b21a1ba148a263d331134a4dd44d1848326ba26c430b91ab26ba26c44d7861726ea268c59089b32662194426386d5135616dc1ab9377134e4de629a871ca6ef1b1427d914f8df2438687086e0898f2c844d989a50ca24d744d889af26ea268c362861709064cc48a789a709f61be443091711016131c37083990b6216dc2d389aaa29f19441ee89a107b6120c998853508ce11141cc899d022e453c2665375964226cc29b8b2113661b5c3908b2106ae26ca9b9c3ab25264d9427b85af1ad6084401381eaa6bb2c849ae537186ae45d29b7c39908a211129b6c13d023d4dae4348ef2a6d3204c42d536790c6206432e536587561b64276519fa35a467a9b1c62d049d2c8683f89b10c2e18e4590536188a216c432e4b21a0fe26c4998899d0d9a2c829afc5c10dc14d7657489b2a18715bc861535b8ca24d661ab871e8af30dfc2bc506f8d7241ba4cdc2a90462092c4ce81d313360c044d753578e9a027a3cbc0c70526027c3a58796a6ab0af407882e4a6a71b8c9a8c80b106d4d3e2e686430cd5144e289856096471914591534d8a6621529a5d2c121fd4d2629a8854a68f0f441cb534586fe0fd29a1c80710ca1bfa9a0c15b022e3aba998d331136226bc354909713514cfe2d8828d0cbd4cf62d8880ea0ab18e436085c120aa43fa99dc24b04a20a9c0554b458d424c4c5a2832ea4bf18cc92f533986a241d2897c87110de206c405857b0dc6070489753358d2e0b7a999c6170dfd4c9e9938870a0cf074c316824a906b185c99993290df21a9435386ad266a29fc55182b9046218b48334817902e20d2968d2d110dd4cbe2e0857b265e1b8a99bc5c10af14cd635386af14ad4cce30b86f926631a9c4d7532f902e213294ac81b25294cb682890fea657094c12781c9046600b2994c3370dfd4c9e40c865ea64b185c37c53238d5e0cd48e553218c2e1abc37c531f8c66106293dc62d24f5415682a865c8f5347440f188270f520bea98ec2cb03894c6e86183ac81ef03dc07a86a2a633021c06880ab01724bee1f1865525f54c5e0738104884717d4301841c8837108c2fd841aa62b105c2028610a6270afc11b832ea6230404184930f8f621d7a97cc3b106e6040c97c83828f1704f4107831283cb1e2c0f28255017115fe2bf8409072d16862d084d907594c3606280310086039c39e8759261705e4081530981d205b408147f980be017402c87f90a091dae31085d8889b1f743b54447888e1132983c53d20891d4e1c187c70ea54c1603c8518a607038c23f504780e614627dacfb5208d4c06207847ea5ff100423f52fd8bea180c20f52fb8c6646d297cc7c70ec1413632d904ca5ef03cc6b550e98c2e43a297ac3b723594bce08b92b91dd5100620084110c21129e10080350086) (q (ReplayFast.packedGroup 6 0x185486e4d038bee340a9e0c16f27814d3e07a8d6a8b430f5c2d052158c424d3a428c6c910a12126364884890731bbc41c4829807620a24cfc4c7133d1106068844080a3010402846bb8d764852532c1b514c91ef61a287bd21c551fe36a937c9c5706347155209a41226aaa2bc2bd28ad495e118865306b6495aa3ec3c3234f04c48d3428785360a1aa3dd12910ce1bf2a3cc8070a412f3e1ab8bcea8ef1484a3ad08921fd51ce2ef85e525b1059e10c8166a8e30f54334946f84361772a0ec3bf019e1cc22c7c6b90b1d12ce1e8941c893f127c25986a2a8db010c09591aca8d717ec22554698b0e0752a33c20928cb04dc8d654638c4e19baa30c1370dbe1422a2fc0d5224d4c0e334930320de1772a2ec0dd081e4b7aa2dc5f50c0a092a849c21b2125025604b80950c215166070847ea84f0374a135457857600b2a2ac6330c214bae0da92eaa8a7191c1f186250c21514630f83dd07e9463609d918ca30f0adc17d91870635513e36b8d1ca41b1bd4906511d85760af488e4c498c4a0f8c624944d84de512e06a86faa89347241598744a88f1bcc32987070d261842a22c2150491411e3118732851301dc823428185121814140482b8ace18dc41544db8c52136a99cd3390eee21d484a544390c6206c2be544182760772a1fc333063950f6312821b0cd2413c20c543b8c2e4c8a04cc233013150e61128856a5df0494977543789ce0472984d30907594bc607d92f0a867020ca1954358ba641be315906ea86702f40505431847e1842a17c401015550b61e4807ea857034c9f95429808e467aa13c40b015550962a4816506ae14e29dbc0dd276d508e3d8830c84a70f5ca0f4249849217f412952cf8042007400a8027259d113608c844d073d50861628104a83f05249f3541d8b0e1762a0dc59303dd50660bc9417834e4b9c3bd541582960c4aa09c5a303dd50460b99406a81f138c0ea540d882602aaa05c0d90155502606483f30141501e04280a0a80b1b5c29b8720a807087403f54018f621da297cc3f325f14ffe1de873ca7fb1dec0d353fb810e034405553f9842e42ca9fbc3d30aae14629fac08918714bd602392f4a7e7005400e807e858706e416152e78e964b9a987d30f020d0de61bc839685a70b4c0ea53f1843a1762984c64d0b51023609693088117022c0468610a7d3135c9f440058066069c3bd877d0eb246b40028102a7df161c1cb53cb80664f2a9f6c03302620efc9e553eb93d6270419a8a388557189c15553e9827e4a829f3c03901b201fa9f2c429086a18429f1c3b106e60e6c1c187cb8f961f529e3c44707c6111497e84418caa4f1a13cc43908821842137c26f04f218429f0c07900f6168c2ed52e987a24ba29efc549035916162c282e6a7bb04fc26b811ca7b71cfc9ecc7b106111e3602283b70b2a1cfc0f3c78d03cd469e08191a70a091f5e3eb915f00060e6a849c0e32125364e01b83bb22bd1ece3d98d9302e23662665c6310d162e8a630cccb02fa05c463053d78c1215b42b98d03015601d406d81d504954f562628cbea7a3023c3f14d2799a614f46674d038c124f42680cd031a02349c1668c9aa7a702fc64253d184a24ef412753b58d3a1a2c1bf84ba814b0fcc06480a4a3730b24097810095e715b42b78aef15e616dc5784d09a76a46e468453cf859a4afa9e6c135025a329a9e5d15f0eba040a9e4c0d1278f021c05c4ccb999605bc63553c5807a00e412853c3a2be1b7c3d7830ca78303149dfc085013d4ef62b6857325a54eee06780c119094e7e296839695ef4e7c57b4d039a0632741638c969a070b241658d02a773035c04393b7881e02aa9dac20303fa33fa8c4c1b123114ece9d9817b02e2324a9d9cc9d02da332a9d6d3ad0e794ec606280cd18dd309e6138a2ca75f46b439e874d25cf1d6497353ad8eb2041a64fc033006e327a9a8d35118d605e464e535182f64d429d5c01b00c602aa9d4c24b274f0b649cd53a59aca14f46b850c9a19207ba9a8c17d18b934869a8865e9a1b343469081f91a31343610381fd1a194e061e493809adf358c29e8d6ea747329c29e8ca4a74333bc0b68cce9923328c2628c90a72b35646c150558c2a41526acc56d0ade35649ca8a338b6e1704519539f8b662bf29cecaf10b6a2bd216ac13905a94e6e2b685730b95309e2b6856f145216d45134c23984630842e08c26984716d42db8c22a73300840554ceb8aee33aa9cbc6930d3a13cc21584f09a67360c6b986df1a654e562b6856f272728f42da8a34a72317c4291538f8ada15cc9c6c21703a94e1e241851e85570aac33853818ade15c426983aca60335cc6b4853d19f54b8e203927b879a0e5a8abc2a5043a19b285cc2ef195d167e01d859e9ab315b42b78cbd946e29142d98a3e919b0f3406e840b08fd21e606e93008fb30b9c14145cb842a07522d2cd591ade131465e459f81da02243f144eb901244a418e44db8d6616fa24cc6390d8243fa1d2c6bb24f501561e5915680a3010c0288e0480a7167c2824051991a323c0228e23008e38fc26d85a5093203dc02888791c850146466857500a20114711878b1c5a323464780471c7e136c2d2849901ee168c726859300aa014c36f85cb0fb21fec1d284eb0239233602880451c461e2c7168c8d191e011c71f84db0b4a126407b85a31c9a0b9c71088cd1c86) (ReplayFast.packedGroup 6 0x4b54a5e453f89f614fa292c80120c61492ab3d12910ea1eec403848321fe17a429154738d8e1a9ca39513d8dca03fc89e556588aa415227bc3ab09ed455632391548b9f52f433685cf08f551ce15b834528e6472cab29566ab0755fc1b75581845a0a1252cc33314b1535e36c864f0b51526e52394d7293555fe03a8073062555f611d82430c2155ee0bb8dc0aaef08b4a6f86270c9220bc8d9824b23be55daabcc35d06d155de10b847aaaeb0dbc868836aaae711e433955718c4e3be23a3c5670e8e4742ab7ca2302ca0544795835d2adb192423894bcaad71924a5e556986de0dac150835ca8731904a1c536384624d8a94fc301253d559ea39847caacb216c2f5908f21c552be14694af0495558e0a98f32aac30894996555fa8e611f42f5932caa870adc3769542aa8303d409055338c4e19b2996c7010635179e32195328bc355042f085e7265a1be2a6dc64b0daa536a8b5c65322d51d162b28745240955761d3837caab7051c0d64421807e00e42105559869e4ac2aabc2992a91555618094d4a96f202ca5b52638532498a8abc21528b6455aaa9c1e30f6e1e9417a5551804e0582aa7c5b70d8e435c405859905d61b8a8aac46922a955362db91939072464c8e85207a40e2132a99c6212a65552e31c9208aa9308b48335391a7220c8aaa3c6f92503218442d884322764a02818c11702a6456c818851ea1d743ac134554583c61662aa1c15b29c6148c848c5f10bda424442c55418dd22104421886d10c24b32a71c343056e056ca71553f8b6e165aa9ec6c12299422641f90890e6954ee31c8734aa730aa45f955378ade174c6c155358112502a417c2a1105d4b661a48641044a4b62a5fc15b0dde52fc93a55338b9a19b2a98c2a906d954be302824ea59b4b3437c552d87160df2a95c5b510a154a6313824e984317046105517866a545aa93c6150be554961a3912aa96308b4a585523a00a403436f8fe0aa431b5c351551f807a00ec172551d87561b64326937caa37190423e47038d2e1c0aa8ccf6d1dd6061c798532da65a216aa8bd47b109d450e3249142a92b1924a4a4c4998922fcaa8ac6f30ca6450aa89ce43031a3baaa88cf711d4205e46f4550f8b9a19baa86c62508d23d22a85c4691da30f8c20e4a6b812a3b421adc35b14d5542632585a6a36b18c466591b4aa0f00fc01e8590aa0b034c37d53458b624d12942c5672509540e0ad815114495406315841ca9ff0f048d654fd809a013c2d754fb8c1e0932a69c63729a50fde1ee83f6a9f306d40f645998c6e16dc3618598a9ef116406286630bd20fdaa7ac0e9020153ce2db86c30dc553c60399398a9df148c2f8831ea9db02240b454eb80f601e42ee54bfa9c61edc29185ed1085498e11694c1297e29941254d218c2a1704690949284c71e4c40c82630cbe075c93154e98b6e30f2a73c64b0daa16a2a72c65129a1538e37788031012210c89485ef064553862fd860f04a153461f194d0a9bf00f401c8248a9bb05440ad8a22a9b7075c2d44f0d804a3c32947c4671e930f8c20f4f0d805205aa768d2f102d539ee363928e9b9339ec78681731b9138ae7a48e2b1da13bde0ba8ef6a9b308c415c832ea9af291c52585b7148153560f191f8a9a716dc32f54d188ce112aa67cc53188331042da8c4aa99b1704627440388061054308532f8c2a4cbaa65c17b02fa3672a64c08b01554cee99d808904a1205e30a85c121ba205c32f54c78bea180c20c5345a68a41ea884c02522111fae03087eb08bd53162d881c10b15439e87385229027204c41954c38caa0a0a8fdc6050c12183c8fd54c1849e4fec14054bf849e4fec0ec44d589aa35ac27b5375a6ea176c83d51f98d8618dc2db859923f21b8a853c7350906429a35bc6b720e54a562e086a90c2a4c9c24c828d10e24a5412554bd855252ee3138670a973089415b81e305ea098c3d3c7930f4d4cd63439334965f08bc59754b785fa1b8aa5ac1891c6952ce9b6811f02720b8291bc2b702b6120c8489236a963192414d86270cda092c2d894af838252b630d86ad0af552ae1ee9223240952a6016804f28fd529e0ad9266a94b054c14554a38c4e5286118824aa93f5244989549d8b82526e9688498a39f078c8e7948aa93308742ee53278c72185424c85c1264d525e2da91d0a92b08b431386108a4b056c89a87110bd617a433e8524a9271ac42e09486a5a718cc99b92d3049d5246011802702c54d4e9a9865ea91f008c117933a8e1318c4384548d8b8247d61a794872582126223ed1f521fd11ee23d847ca513185c35786c109321704438886f10da206c40590e50af61b8c16391caa2574c8c8959288a91716cc8e85489856a0ccc90e548786021b1c3714005825a001297fc0dd25fd4ad62b792b491e71ae447952098c2e4822981c21b26051e360fe878c8faf011c3eb5311825e4c4275dc6ef1d751ef636687bca8cf0f0ca3353d78bee4f5a986c1272619261607589848f531b443d4547f8c9651fa4d5c639135551861e19460a31b012c8c65445843251129e7c1f7279d455e3139156a61704b4985548582564c5a98ec2012639520e10e85daa3df1b0c8f744b3842e12caa34c21728d115fe1ea857ea7ef05249fb52cf82124b3a169c21505a54ba610b92e8a9030874a0a53ef87a24fbaa09c21128254afe0fb92bea1bb))))) (q (q (q (ReplayFast.packedGroup 6 0x162e606908314710fee3638299045a093c9fd8649050a075c17a82fd049642840e793ab165e1af4a6f85b107f6518c348869b01ba169c17083c72b1515f660b9083148d0fee14c822d049e4fec12586c70b620fec2be856f0c9e42d404581d701560bd406c82fd2ae915f6620929529d1060614c822d049e092c04d81c103022f34354857b02a2483a0c0c1a502a206042a0832301fe13e42f285f124f212ea1fdd3fb0c9219bc14280dd214202ac2b7808a86eb1aac180833d0452004483f83450d8e0adc43787a510160bd4a4386e503ae16c427d959b142a28e4a6b91ef14810cf615b86c7068a41fc0088229067a15aca1c8641220621b46268871103245a42cd862d0d720dd425f83a524be16c48e8857d02aa2f1c60883fb0b9a305a2beca23140a29042e69345148d15ae4d8908315290dd635c886f101608a4008853b20fe1b1c15b83010d56521c37285b109f6203c2c5959b0a5e07041ba8a14867b08a483f83450d8e0adcaab833d097f2b9484189c8867b18b41168299049607041278229002241fc36382b706020cf44379102867b1aac29d87a110160b4416786e501fe0ccc27c84fb142a1ae42468ec706790dd6246833d8f42202c89e82d08633190ca874229856e0d1436386a706321784240833d045251cc19b80110a7641fc297856b24be12fc154857906ea5564a1c886d21ca48140ad8a1a86eb0dd44d445798c662cbca6f86bd0c9208b48ef824b049e073c05480a70826103c202866f0b621b8427c92cf097600b408590b306f915ae19a8337068a529c4de43198d4e0d1436395a3063208a4a3983370d4e1b1c2b58345140249b4881861b10e227f48b483a52aae16c42e689a123a227fa2b5c22928e60cdc35383450d8e18cc92f84bf055215ac50d85650c3615f44d2955910e2206c8b4959f292e0f6c50e864308d219bc20c85b10af115f692f8a1b110a18cc1548b2f29be1924116824b049e07040e780a9014e13d42be881520a2440a2bec6bd0af615f42d8837f28c611de25e84772b1515ae1a286c7294d12fe51a83758c3649b218cd473066a0cdc4dc89bd28e60cd419b86a7068a1b1c93690a9067a186c240831913810cf6426884b21ca414496643198d72203c1ca85b123fa12d2115c6471e8508a635383452a95057e022804305f505761d2933f20cd00461a280110e2608ac1a28011093221c483f86c7056e0dd444d88990452057c0ae8319139212fc51c925f2aae28144d8861907ba4b64acf833d0ad215ac39744bf868a1264437880b10e2206c36382b70dde15943549327293a415486e935f1086033c18283030776120c029431982ba057c44c889b068a1264437880b0f4a1e8436382b706021aaca49948705ee1b9451c85b10b8e1ae4316880f0b1628140e0861907ba0b4416791a725de0c6475e87570ad2492a114c345093221b46268871103641fc15b9439063a0c8c4d885e504521ef44e4833d2aae1f0451c87850d524c9c2e084bf0af51ef615b8345093221b462683230bde50e44d8886f10161e9432b86c70dde0c0435594871cf60bd4a4d85b10906075ca6b8a14890f1af425a84b9071e562a1bac3450f7908ae1a280110e2641fc51181510022221c1a2849910da3134437880b10e2206c83f86c7056e1bbca1c83230bde08ac114895912aa2a54aab8c0d0d524c9ca4e905521ba4d7c42180cf060a0c0c1ba83bb00a650742438726910f41fc44383450932288c4368c4d2911221e83f8ae48e271a9caa541c982aa50fa008d47728e60cdc0088a2b002251dca3983370d4e0d1436382b70dde224444792710d7a221c4d6822d0532552451a85650c36287cad18a010a4e18cc125824f0382072405384f5220621c4437881b108615f4241837f0e26284282fc4b9097a14541cb4887868a287cad18a0124be28d42b2861b2ad10046a3b905f24820adc36383450d4e568ca398335066e1bbc4df8889110e27ec154862724be289c2b2861b2ad2269c116824b0382440c438886f10da206c4218c4d0af615f4245848910b217141c1822b04520042ab4c2b70dde5564a1c88712b4a21ba920c6c7068a1a9cad19473066a0cdc38583150552189c920882f2aee11e40d495691371490618a8165068a1c2c1ae9240a0bf51dc82f9473066e2862ab6c1b528d1417eab69473066a0cdc353870b062a0aa4a6f957922ae0bf43638885137a2694188955908f621bc339880b20bd51deab7907f182e0d1436382b728ee291aab7d07f2ade5684acc8a2ea8ef0554881886d189a51daad2c8430a36567aab7d07f180e41fc1a2870b062a55baad1c61f24d956861549570ab3f1bbc32082250be54d1630c83dd08aa4d1432e559d8d56521a83dc1c9291d1ef624c886d189a1b1c15b815528ed0fee31c8345056e186422a865d0b6241ec1bf83fb07ea17c43de81770645566e4368c4d068a5222accc3450d8e5652acbc345093221c440d886f0d8e0adc37785650d524c9ca4e905521ba210c06783050606116c1ba919cab2b0adc841c155210651daac9c1a508aa150aac8d0dd26be0dfc27c84b4a6bf1aa49af558f879e12f2a3bc3230bd617c4a3b558d822e2f92ac5c10b00fd56261bf84bcab0f1aa430e857aaad30c44ab45585862211ea96ac50b0a621562400c62705520924a2d8800a0c708b412548018496) (ReplayFast.packedGroup 6 0x216c1ab913b08c5187630f91c88a5b194c8b6446382a6147c241940517d10e9e31990c286b730145a383a7186a1b341ad8bcb08c60d5454d928d10da07a429690fd186514b63188659145a054c2964463874e30d45a3823121f60cb4347814f08c630cc31885bf0a5a201c952446384620cb40a7835b29562f2a1d3c35b179618741ab8ae918662f2c0ae8aeb145a472442d913b280a2fa485d8c0486b7057457586b1046228b482e8c330c360ce41ad8c35168e1b341d3832920d20cfca8d8a9a874f0d6c61a8b470d9a28b40ae8aeb20ba30cc30d86e90aea1594118896112be1a8415f917b05824b4c053802d071230141be8af109060e9c5f4435b945a0574575905d18660ce45a386330aea25844af835721f61a5c34f917b26b24414a8a8c2d0c962a6c5348c290ba616cc0f18faa82bb05745e5925f184a1adc6028463186605745e58633185a53640a782310dea1ab4902886310b60d6c40d913b0a4617a48618c290b6652bc874415d8d6e118c616861924020cfc1188c33250e0d5c54d8b47186a1904aa591210d5a21c4612881902b90d6e42d905110c645a42318c2d24020cfc15c86bd090219f48808c3506b642ac5a38a9b291630a28abc0890059118e90094f705721bd42318c05179653640a794e907ba455c900520ba4161482231d20108c653de1ab8c3488c7118c6198ccb29ed118e900833f29ee15bc2b68c2908c63092a7bc2310dea514aa74c6c90d9630a494c8be8a9af1b345a3452d8a420f742968bcaa95b0d0c5a345a98b5e49042d450a5846242923ccce2d1da606347a5400783fe0a4c3cc8785235a001c0e252db83624b6c95f512f808a44ba088c15b02221a0c28f48098906056c29147778a4620243bb81a0a94f0704841549b866e472a3a0c6c50e810a1e3138286a91317d422252c98c364b2490254878f264192a41c1eb061e55d26f2d0051eda05f46f25477873221262da8848a3df218c4309169101654ac17591eea8eb414489054738c8e1112a24c201295950fe5c78011167d50e65d6801116bd50760088b24a807218490245cf8c86189ca6f85cea75700444ef5391a1ca48129c2c4fb09954dce94384c6a5831b04a9e92c126bd4da63658a12863f0d1c18f4fc7866e28b27d3cfc71c62096c7d3534582ca4b7c118824ea67f13e42b152d194da0d1453f52cd81b64b7a963c9af2242277294ed1350e2217ac96349ad8c4e0aa44d652958bb219ca33fc62728b619c223ec33702a211f433f91d8a4ff0d145a35279869e552a938c63922691ed608b87b4a4c30ea49be4ebba276423c75d52418796085c2ee520f8c9a4dca8d4c6530e3d433e36186170b6e453a5d4c6170b324da437c4ba782524f6a5d2d475107d2e7636092d12a792e4e2db85b318892e26328844496ff11145b8c3c907590e1e1c38b8896230aa4a944387870e2ea45d286c120fe2e9c353906124812b2682b8205040e1b8a4f6c61f0cfa19dc86790ae931343f494e8711100e19f48574387974a0e1c5b891a9215a2e4c5bf926116210e1e4f68153174a0e1c5d486c120ba2e9c3538988870f27b40a98387100e2194564905d174d2b2692d92051592497c5ce43878a3e120c907428b90220a2c9339135100e19dc2ef8386a497045c7775241a94a27b28d4cb892352477c4f651fd82ca3cca8d4d1a923fa2e9c293854902ca2e244f68b7102a6187c1ee852129563c144038b9d10ca1bfc8e4817b1592397c25786baa43b0f54a01520fa15a2dfa8c4c165231147f629489ed1712477e0b29562a37f0f7485351b5855219ca8d4cb8902ca27b48c4c1531e6d455e290833f2415450e10681bb04d607aa89ed2c10e6944be0fb9188a20705043f7433185820cc2875c75d020942d626c8446a1530f8c2348418904320848e850a18382163a841d4ad235248124acc62512b1418e2d8959ca0ab0f742f94f438b365142292c34b0a490a9615291569d8f15b4a9b4ebd8dea450a22ec53108b90c66310831898831894a854c0d8de246d2311c3d729050b4e311927e837306e41694bcd8d5a4e12591c6a9225d2bc63579448943b0a648314a1b80ea17724ffc12d279527f615b95530ad526b61b78671061e56124d4c35905420da24d0c6d52a11256623c86708bdf200c4048843225217bc1904955822e3b8a448c479110f1914a5e488584260dba425c0cb29ed20ee2db85b515e120560f4883a8f7b0d0c191476d856e0d0c0c383228c5318a4a83473985521cbe35d81d320ce516c4238233284e52f2348c2b706864872327c34114b517862e08a3a8b4f078c87594968b1748149b494968afb1ce413445798686550a2b5c2b7237d13de2998b22897f1b6427b4477845e07aa1fdc377072d0dd662681e927210cf63ad92ee8453191c224418188aa1864331415f8c721972008c22920fe0d1436382b7002215aca6e94388023440c15b86c7068a41fc114833d0b161aa42b28299045a1bbc4378375101612fc4218481002218cc94a857d045a19248ef86330496073c12780a929be1af42bc848709f21b842d89463081611da008c299045a0adc363834520fe0044114833d0b1621bc3d2815f0b4e15f4313824b03821bbc3548565108612041ba84bf10e61cdc436876d189a21c42cd881b0d7a0fecac381811409169e114801120fe0d14ab2892d2b2d)) (q (ReplayFast.packedGroup 6 0x13049b64cdf876e010434e868b09f2519c25c8ce5274e337c101946d130a32baa6bc399015a17fc3038451089151ae34e856d0ae21a2c1cb83cf097132a66a994d71952331c67984af192a05d46734ca9a9ae32a4a35550f9a6617aca85cd831f1235a2a35cd53015a35e48f1946a993b32740ba817318d5327662e81771939478e93f803f0bfe181c34e869f0ade013c7ce91e3089612bc27380fca8d735e405686071aa649fc2ff8448a7e717fc2fb866a9a7f00fc34e856d0ae201ec03c806500e6052469f83969953535c6548d531af21524209946a9a7f121c34e868b071e12e40a093f3021932a66a98cd51a7e05d465484af1aed46062ff856d0bee15bc2e991810ce134462b68571079a3442a6bd4d71af94b2635692c8aa1315b42b8808908264894a065157809603cc8ab54d7a91e354c34e868b29ae49fc25c8cf32a0f152ca7bc0e129d305240d654d7a91e354c34e856d0ae21a2c67d94b1078a4e041cb938302ca182434f85f706520d8c12754b1815a52be2ff8607089152b606c81aca937050486a548f9aa612bc6bc547b8d261a74025804f09e5229e17888a6a49b01249265479828a0f4c28c4c238ada15bc611547581d61f8aa35cccb0a5d25862b7857112c1510e06981aca2af15cc2b8803922ad162610682730b1150b604280c7013d4fe613b9126a73303a49cc53d18d3e1a2c17093bca73304b408053298b6a16cc2f54c7da652061c0c48c7ca7170bc465953678ade15cc10681eea17342e46725329995e064c64052e393ea054c5c84b9582b62e5296bcbb5160e2b3c19b89ca976b4b5c19c833317694b5e527833513e942e685c8ce0a58b499c6aa5263a4c633b2952d2a507860f046af52a5a58a35c293fc56d0ae24b8a933cd650b2a3452931cce10b2a33e2929d2531b05495e30d86ad288648126a8c56f0ae64e2a682cd510aee3412929cd1b0b2a3572901cd831aa615dc68551c39f66149c9cc464f8c9e2b3a8d9cb6715820cd458c51878bfe52f288cd11902f205bc64951818436184a8bdc6090bee0aa41254d3798d634dc1f98d3898ff32b463f818d198d45b610881eca233470c64a5107841a1622878c3b327953446205839699ff33fc2bb8d1086171b7c18550e38a4e0e5a675cceb19bd433e01a8201233d42ae03e83969f8f0ad419a82ce9f5708442c44f898cb6348a62ac0092615314e07993d08baf0f5c2eb4c3f85920b2c7c44c35949a28ec2da8a4298670f4c8c04c2d9ee2410c29e903c985317d4a354c258c3e1a9c2db9367217d305635390ce981b191c027804907c643c2602c64b0daa53f25fbd2031eed2fa61e483d308892f561ac853522c12f3e19c8584979700f49fc4bab841e07aa5cbc62d0396523a26ac69709a92d768568b8084df09bc37d43df87be148a57ec0ab0c4e022a578c04f2859108630785fd08412ab60698a45aafe0d9a516c3e3071255724fec40d0c211ed615b87b48bd7305483f85eb18a627f41ab8aad175527f66298a2d175627f44038865148a496c9008afc945b27f44038865148a0cdc51649fd8bd62bc45d58357168e27f42f54af18bd629140aa89fd155b291419b81550bd60d645ae8aad213615aa2f5cb9718aa29142f5886d03d22f2c629815315e12f2e5cb8c550bd621b40f494a514892e5e62a835116b92d1e0a7908495e314841ee905d17a92bae8cb85088a5b0d6429646b18c821ac22dfc63104624aec2df4a2d8dfe28b437e4a9b8686494a11cc0b9224e08e2534c1891c7128b63578afd0d5a30fc30f925f17a917ae4188b5c8647120cab38375064621b42f590fe93fb147c241940517ed214688c910710a125861e383ac82bb0574602495f822e461a43ac6d113f905760ae8c3320ba21d20e4c5652a4d05760ae8b9712be2bac19a86af056a28b40aa947b02ba2e5c19085f103911c063808320839351e40e4487590ea2f2a4afca2d02ba2e5c0aa83370dee059478f852f24be309430d86ad2396216c8478691168d21d61ee81c9100e05748438b96903b44a443386fe863f089418f46138ade15b42ec43f78c3e0fda292c15d172e30d4309861f1796186c612925f15d60cd42928c048c2705745cb8fc70c251c3ea3a885a8c2730d40ae8b9724fe30d40ae8b970c2617ac5a390e32252219c43a906a8c2730d4309885b20a2535c87f46b18e1e1ac433d92d68d6343fc33b870e8c2728b40ae9329172d0b4e1a289aa839305745cb81c918663f1c3098a9b039230cc1698c2d10ca05745cb91cd28763094aab8aea8c271eec0ae8b970ad62d1a0e4ca2d03921adc57541c98c261eec0ae8b970d62072460246b182ba52b45cb461382ba2e5c15b8b468b0b185c8e542d390ca05745cb895f180a0b4c61290971866555c57582b5066a1abc30987bb02ba2e5c358832085a7257c150864912c217ec307882f2366207461982d320e6092c2c28429050920764af881d296125864af864910ca05745cb8c0d186628b430d86ad2935257e54d8c0502ba2e5c5a387bb10721ac60aa8a2c8a5b08b429644638d7a4bac0f5820f05bd0d6e76d818d1c6905761ad8c2502ba425c619415d968e0d6c612862d12c2257c0ae833f06a20d3461a8a9b24ae498a0aeca2d180a054c5a3815d15d608c42318c2d0ca630d436692668ca719145e744638d5e185caa591c9186a) (ReplayFast.packedGroup 6 0x2866a98d7924fe02cc29e83ed082631bc0bc8c550141225605980031aa635e493f84af2745000e0028d531af249fc95289690a122254059813505fa15b42b8800307da0e5c257896d12fa248c02984c118ba4db46484c5d8a1204d417e892300a601ec61384c119b64a3c0bc8c6d098a4a8462f497d9af2354c93f92a5000a25a42b8856d00060fb4257896d072e01ec03b8509016604d4a8493fb015600844be8033184e014c66684c1098a0474656497d9926062463d496d9aa649fc05990cd27f64ec2001cd791aa649fc9528005112a25a4001495d82de501a491c033006a00c46328c5c8a1335446894003816604d46a9927f0ada25b44be8c5308be1fa48cb85091aba1f2497a8003073a16d44ae85271245314e26080b3026a354c93f8d55008e131465b813d2542333c61384af1949309e0b68c2692fb354c93f80b312f302ec86693b1010e50324b6c1350a0a1fd43e9896d019a032c8668d551a3e0e842c4926692db14143fd91830fae35524b4cd531af249fc059856d0ade15c41e28f9d072e130425783ed0826149c4b693b112d125b66bc8d530ada15c41e28397082612bc93f80b31ade14f49d191e318dd25a609a850523061ff46378ca5006205e44448060912b02cc09a8d531af249fc2b6856f0ae235949d280cd112a0f147ce839709820fb48c14895816604d46a98d7924fe4e9444a8c771aca03349528d5b008e00c439e8759000a12bc0298cab0982360c985813d01ca047244acd5b008e02cc6a98d7924fe359406693a5026a4a942578cab006625b2002cd531af249fc95280b30ada15c49c58895000a25a46b88d6518ee4e9406684af082632ac1cb8033078a356c023896d80a61cf46c1875922ae023466c49699aa635e444a800501664e2c93f92a50ada15c425789691a5e34b46348c9b0a7a03342098033072e0f14695804700a61cf42628759196602348ab8cc892d3354c6bc927f095e25a444a800501664e2c952896d1af2354c257927f016625f46af8ca718e20334a8489790e7a349c3ac808c92fb35e46a984af24fe02cc0d186df12fa14f49d18c6f082654249fd93a11a4e4334613c0e9279525f66bc8d53095e49fc059897902ba0334866852727f631ba4b4c5ff0ada17dc2b78033192e329c9e886df0cde25a24b6cd531af22254002927f0bfe15b42fb856f0082309c36f896d12fa19ac9944c2798e2327464349799af202cc6a9873d00c21d643fe9461194e31c4046950919a5225630485f70ade15cc44a820903fa4324687489583ea15bc2b98d3103f607bc68c400592f202cc0628d531af249fc9528895184e12bc0028caa984f02cc6a98179095e32aa44acd790166354c44a8c2702f212bc64d4c279aa635e493f889512f202cc062803127164a9461394291a5522564bc80b32716354c6bc927f254a225462984af194d314e05980c50062354c2b685710dbe057487184af230a011c651489592f202cc06280312716354c6bc927f254a05e46138c530dbe22548cf4c5398a6355a613c56d0ae20f141cb8527184d25e6059938b1aa635e493f92a50ade35bc9d2948f274625e4697820918a6355c7ce84e7261a32e2629c209016605e40628031008e4bd439e874d0eb24b9498549798166354c6bc927f274a523c9d181791ade0314018938b254a00fc29e8d2d041225e48f18d55008e1cf43ac85ff0c0e4bbc65b804b18a611228f1c0b31aa615bc7ce84e7261a32da4bcc0b302f2354c6bc927f1ade031404d8d2712f2355421f91e292f303a402393ca92d325e4994896898cb31949d38c68a7ab012ca3a5183877e117c8c18504a7a704d40938cb89a27011c0228d12a71704d40998d2ea19b03349e94c97806600d464b4d839ae24f546ad4d299a1e4e2c6944af793a200444f24af38ade2bcc57b93290b822bd264ec41327f502ce0598c9d19f5344610e90cc993b354c68893f32962519c6bc94650d2617fc34e856d0bee15c43358c8d01a612bc6be955b226606b421f8d33072e04ec2f5841309e614e43918fab224e360c64e8ccea96335e47c4c5491af9360e7c48d82a8cb5194a35c55729ed519625084a928d617fc30385f70ade107ca32854d0a163e74222546581b253a2688cd5328ca519c1e887551a2218242fb856f293712cc126546787a24602a32d3f31a7d2bde2b78af715e5308e611815ca1c70f1487153f39aa649fc6bc528fa7e635627d5c6930bfe0d8c38f4cf58bee1824127479783f2096c3cb4ca9936a00444db48538d160b84681433d8a9e526a059cca91aa602cc4298ced19ea15b42b883c5072e15bc7ce80ad0bfe181c22584e7195e0cf42098cf2867b0fb430385f718c6107ca1984af0e9a0cf464a4cf599da10ac67a48539aa615b42fb85711f560f3493f80e11a22214c1cb4fab815a354c2ff86070ada15bc69f83d129623e742258531245a176269fc5ff0bee19ac9ca40b39952354ca6b80b31ad215b42b883cd072e3444070927f0bee214e947885299bf153c0d648539a7e06b23aac56d0ade214a3a4c3b528c902ce2b6856f0ae233bc1e6927f1a220e5c63183ed0062020c05e80a10e9a1d243aa80b304aa337c7d58ce104b6338c429c66910a5337e3ad87c9008233e41db8cdf19e212a464a92ef195e519c672812f041246b2a33cd5119f20edc1cc92630742))) (q (q (ReplayFast.packedGroup 6 0x1b0445c48458d6600e401e8c771252322445688c512fa0d24422497d92fa249430d86b3115a00e401e912b108b21144834c89807200fc620492998ee00f449488d320de18cc4b2861b19121acc45b834f11e9322635988b72256244c643c231278931de6418c768d6308943584c7798ee23d2642c6a70d5e235a641c6272361320601d803d18f71af483e4c778d7a00ec01c803d18ee004483e8847122531de01c803d108e17aa4bcc2b312f131d68a68c6fa1de4c92636c63906a24822634c03b05b9319e847905106964a72632ce671d3214f474e4c5f8a96106a62ec03f007a484a62dc6ad217d315601d803f091a142c25d46298d8200ec01f84b70c5213e448f913d0dc1314e01c803f0a4e24be233841a924f1aa401d803f096e14a4490892f23aa186c37c891f10c612348b484bb08ba14c4343892728ee13b2613c30105660b3a5f6c0432075283e42d90512a79252e4a785c1129525f601e803f0d7218842c849798aca4662342c4830d0a48fa4b0c06d007600fc038868712c125b62d8858e92d313149f149618d2a1b5c28c84ba8223421c2f8811092bb064c75a49238d4212f244ac6870d2a12f2444c6a109751f7677d8e171d6113ae0ad84eb0a3d1f6e6cc8e6302de39523c0c91107f6246a3aac6a726ed1d1e48188dd0602264a359c29929bd18a601d803f0a1612da1fdc6b30c510f161e283fa8527096c14945898cb60f0482b449b893612ac351445fa756292a0f3c1e70b12117c4fa85a593e21b0438883511399162643690e50d72142690289ea89e30b2c747445f88be27bc35e89b70d721ad44f589f113e64814430880b2926273222fc645139a1af44db86b90d6a27ac4f889f3240a218431382a91016418c336444d8da21d1a0f3c6b513e50166ace89cc801b1d5402c8781001902ce00e810c801b1d5405d94e9001a000c1bf869d0d1612d2006cccb00b20034207852e80b3003402c80b2820f0ca40b240b380060dfc30385f708324fec6b080c31911016602c87550176000c1bf869d0d1612ec046c14900b7154c0d640598eaa003402d85f70c0e000c1bf80bb00b2008405584190282149c0d6405982821a7c3458059021a023412082de80b71d54006805b00b20d94046d3bb1906030c68f405ba74e1d5400680bb0c1200841b28c3880b300e42b985712499003663c84f10fba0034063808d19c602ec0f28057a76a000a006c5090fba4e5c4b08c79017a023405d800306fe15b42b78107016600349b38365195e32046788cf919c2498c67682f1098a33a45f6827719d6449c9d39119141d00360598c79017a0234006858906ca3202006c0b30a12041c3ee939712c2023402b805b00b2000c22f836519e233849318ced06e613141cf844d0fb600340f3445f816602341b28cae8167142408387dd272e258404680bb26ce222405985a519c902ce9b38107272e25840598d330ada15bc5a78b571662117c6c145a58ade33c467c92630dbe2d5a059d3d1020e4e5c4b08d33166202cc2d24889a6ce42e44448cc305de346a444d36706c634a2284c50918f11f7627880bb29d21d560468cfa89e331e404684f10a12155c2a88cf28a1303246b444f18d261a74284853109e1142663c808d0a121d5444487dd195e155465d488999e215546b647dd8a76031c05e808d00ae016c00187811902338c67681070b120dcc2629263073e1f4c3fa85048f0315546bc475598f203240468cef1ac215246b1450998f202f40648961190a10fc6b141e5828206b20d8c14127bd02ce0a08cde811b023406280bf18b64ec42198c74811b023406680bb0166433402480870b1234e468a81b103ca333c1cd818b1a8d07961208d070b3e4f3c65241b1819a02cc04682411a0e43342c48d150362012401c80870fc6039402b805901761e043c3875d0eaa32dc0f2850905de351c1af8d2c8eab34e401c915727aa4ecc65282cd0201142602c80bb05e20792059c0bf191a02cca2e84331aed117e001837f1a0a165467f43238d9a0adc19140b3810e10cc059439b84ee02e2059c08d017602cc66a410787aa1d52059c18b017209dc6a440a186e60e6a046c0cb1a45000e6a98003094235e2030c0c5011a4aa44ae405d8766457a002c1070eb24ff2001cd531af249fca338005000601746b881fd1aa2345a02ec003000a117c001806103fa02840028d531af249fc05985091a2a14f402e45099aa2001202ec05d00b2354464c8c671a124e6c162941880c30284001805d00b200146a98d7924fe02cc9d28cab00c24e6c1628d4102f61424a0b8c768f1703549fc4509800a000c22fc0610482354468640a1800600149d380619aa23422001cd531af212bc0018ca701664f3400280610a12354c6bc927f1abe03349528c2719a60284a848c708143000c0598d531af249fc95293cd194e357c066800500c21424019873d0eb24c349858cb901ca451a030c0610166354c6bc927f0006357c066800505fa4a942b68571078a0e5c257852707da104c9e68ca708be31c449181790fd222248d640619aa635e493f80b303464c02001cd531af249fc05989790166000c29e80051aa635e493f92a512d2142409a856d0ae22254019873d00c21d2c3ac87dd01420e5c03b8c53184e349c3c592df18dd1e2e6aa817926164c34083800f196e0b141cf878b2589) (ReplayFast.packedGroup 6 0x4f408d811f09d203da278c443289513b6043940a8933004c90e4421a26614621c2c37307620e121fdd427276e12da1f8c0ab048a022a17ac6f505724a6216fc07700ea176a158c01303520ab20f6c80b0f4a1b1c180959d05ea16c4a6d41d98b6e1664a7986e10cbe057c0b5c1f9077e04dc0678052823b12440b1407188aa42ec89d880d0a7d01be14c81d905022994a2d406b9d2205e46ec403f8d7a0b7a01ec6bd057a0b9201cc7bb2252201c43385230bc61bfa017c631002f092412781b703a9004e009801705621af4a8f4017802e047403586ad0c3600bc3598039117e474c112932d066e227a01cc07100261af4a8f8697007200f4a6f835f0e3e00ee2fa860504a1005e00b811d240a01aa00bc01302d6238448b86c70d6622a4017891d00e20bf4037801703d6047403586ad0aca1ba435e803b007e218c43091691016210ca4b8481070e539c2d886e709f212ea038c013007a31a2035c16b002600fc03586bb122101b635390e880d7004c01786b300da01ac01d8039002e00f401f806f00e207b435d897329be07ac47682dd108e0a341a082fd29322594a73863b07f6258a0f6c0130d6600fc35d88b482d73204009411da9be004c83f803f0d7604741548986823b108483f89710cae01bc03885dd20fe1acc45d863b005e2664009801700de320448d81eb120608941a094e7239e260200cce4d203209847df4013805e1acc00988bf00322474112907f133207b419a82b51906263430b889f07e24c8a00cc421005e320c009898d0d6622fc31d81ed00da01ac0378071132e08c49e289050c5a34844b940138842004a00ac6172a49004e0f68c8302d6004c19f801506ae23d44898a99066a2e544a7401582d607b43578013002a185c19f912b0d5e1ba41ab90ad11c2242c48782b30da6120caa34015867e1acc1ab90ad114a22a445788b10da6120caa140138ca24de44b0865100261acc03580b9280a07b40b586af190600f401f8015127a24fc45788e50c763484874896d127100560368015023a01bc359801703d607b435784990906006464186b3116e13b447a4019803201c430b932510c6216c40c913b0a3a0f6c2f490e90cc616c422893090891126635988b109da23a20b5d07f0e8e41fc641898720fe1acc45d806d002a126429b8943023a05ac48184ed869a25520b5d07f12ae005400983571206246c0b59340893341fc35988bb0c76194438e833f06ae240c48d83fb10aa26021fdc6d1297107b61fd88c703da1acc451802f11be194438f88c906ae120c460923311850fee01790ad11bd07b664188d30d66228c01788df002e01bc03886d503da233c46b85db23e623021f8c85b211e256c190426388562152017c4f1005e149446b8631278a08c448b82630666224a131c49909e200bc31893c50462245c1a483fb12d6320c2f586150c0a0884a6f828d0a4a235c32084ed109e1afc36487b904c625ea017c4f1005e18c4643402f8a4a0fc4210802e87e31b0464184991226234c2768333111d00be27883fb0d82149424c802f07e21e0446584ed0666222a1f8c06f190601c427883fb0bba1b0424c864100761aa430a85c1264e197c9a98349106e230c3e883f10af5149635b84f1805e13c46408903123600444c944f1805e237401789930d56320c4c38499007a00fc27889710c5a16342d891f5120513c6355802f291a240a276c2b525b1126601786b320fe22ea1f8c2c709e107261a486b0805f0724017885b20a22114456914c839300bc42d9051224200bc42d9051108a54f447e402f805e211499292050d4e072212bd3250cee45320e4c03d125641bc4b5402f807e00bc431924f217e316c64286bb12d500be0358071005e211432b83ed08fe00e40e484551bc200fc80f83f1007a3e3c6b3863909da185c37586b3103217cc32e86630b6215dc2c7896b116a095c24c44ed88aa185c43888190cc6108614694de839300bc3858525005e1acc45988450d4e4c9442d9051224223aa017c039007e0724497803b007e072425b84f9005e211431c803d12561a9c31492c10b62163c49241c98392315401788450c2e18e429388831242247c88586cb22a2055419c8907190223120e4c02f0d72072429384a31256249c49241c9805e211401d8039007a00fc25b84f9039224ac210933683931ae49608c53124900be422802f03921a9499241c9805e211431c81c9237e4c9435389528393315485f86a7127d00be422885b20a200bc35286770d5e315488084ed06921cd44858c81118d00be01786b918b900be017885b20a2072462a84ed2242239439ad53b108913b642286390d6622bc8df88b08393216c82888631032206c42286170c721bac35986bd1146232c46b85c121ba126432f865d07de095c0e4402f8a7624a435c84ed10c2202c4318819108a185c31c86570d6600bc458895310ee1cd44a586c10982197c32e86e10dc60a3c1488453026e014a276c9290d7213b442d905110c2202c42286b3224222d4a4988b889db211431c91bf12521ae4346868710c645a4472850b08ba14c4276839911fa23b442488ee9253216c82888450c723154494473590b6414442286390e6924a649487358e6a24da494c85b20a2211431c86b3237e22bc89088e4908b320c2f586a70d821acc45b8641108a43e485f48ad8d66)) (q (ReplayFast.packedGroup 6 0x35567978f69030e3ba248fc6f30c96025448f4d53825e4c3c1864d5188164fba6a4c3b3205d351e18a833a9a8303040638d869a5f039c08c4d2d9dea06347264d2b831a3bc2694c18d1c9d349e13f92ea9a470f0c9e14d2184b209746f74d1f90f223341e984ba9a2f139c0904d158c4a42a2689c037233924ee262893a8cef0c3c33b4d0d87720dcc3a94d078bee181c20e4d059b7605dc77f42d78d7a0b5c3514cff8caa0d72679ccf319fe081c0fc8fa099ff33cc7c981fd1f8533ce0fd8209040a3e52677cfa303f23f12676c1b521a133ae16482cd1f0133a6164833a88bf117c4f94ce58266433a671c13f1249338610494fe99bf151c206896c99ab08340f54cd38f8a0cea667d4010611174636585d0999b13ec91f4cc998aa271226ac2c109a91f6e08b929e8f671f6c0be87b299771b642794305860a0bdc09586e48fb736a43ed4cb99d523bec0c68e0a996f32dc0cb818b032a37ea65bc7dd0312061c6ff495d996625740c38e0299673c0c4ae8e1c995b40f46f483f3204532ae10082051efd329e0088a48994b21541c34ca38d9a186c356926c993721849924c97992e326c1a58c9d8686278264dcc9719320cfc34b91a899330d1c1a1899c992f0ae434b89cd069a0d444cf872313e9324e29a894c99231b4c2bcc4830af132361f391048647056c1914499828e038424c4c89845a321e2b6862d0c2132169399120990703b495940138092004a640c12901ce0b24082400b8016027a63bc68f0d4212d2637c6010c161122634c033275d161e20992de80c30e5c1f6806086f306d413a804d07a2161cabe83e706f13176975821112a9315601583010bd525760c4895c98a70d044f04c49821e386c0c3818d1c1930ce0b68ea291db054c4764bcf8a7a3a6a5e6cbcd13d2054c5c34bcd82a2056c50c4ba99e963fa429e8fe6974b0f8c3268448972b0134108807e96c33a8c5a2c16d1ee925464a8909496470d540b24b218582058a58cc47308da01fa578d307207d2ab61a7899e953315248054a659e223cbc32d8f38945b0d441a98a50935b0d1c1a98b1893332a0c1a88a5c932f09f4214861093270d4c529498d88f247824c3cf871fba0b2c744428b8696056c145498190d23b8a2cbc2b71536056c1ba87a289871b1486b880b250a165c26186e092f711544bd497d8d521f44405857b0dc6070417e803e92f7054c0d2908b0a4125ce18086c70dc925c637690e692db01ec90f496b9dd20fcc6d24965842e087417149638c3e4d0c85d496198de54ea4add58f0971193e3278345069e294a4abc22d08ed255601f82bb03d5254e07391b8929f037411f894b811650ba4a1c031018e457a115c32f26261a7c160822a86370cd418d4753a8120fcc3a94831841251222c4c2070b1119de1b48213007d177e2ef887324e24a9c9bf85ea863b1a0c18e45df90e64a9c4328711226a20c433b85df0df22d8a49fc3dd164242fa105c20b29f124f61ea847e92731bb482a4937871a04240164621806200d401b80331ce236542098e6e8ba3045c88f90948a270d5c1b542b18c4214c423891b71df21744158851305590c7e19b831e925f11e48da492b8c5a08c4a6c81d324be4cea1fcc031006e187c1fc4929818e07e48d0942c924f0b249884013802630ca492c01315e119d600986749243004c4d644878026121a115c0130455247e00994a888f7004c23d491d8026463248dc0132239245e009945682cf004c0b349138026424a488c0132655243e0098b609217004c5a2490780264ad2482c01323cd0a76009829c9207004c8f4429780260a5a47ec01323210ab600982ac87cf004c1f344f5802613d23f1c0130fc523ee00990c091eb004c859402d802600b203fc01300fd23be37a816491db190446548eba5a20d3c1a48b1491d31a74ac4800291cb186c354920523de446a470c6f32a41237e00983d322dd237647d819903223ada3dac3430f69235e06a8aac8b9f0aa42e745a78c7e169a425c61910950176023805c91a70d34935442182921082149c0c105251d26023874889ab1a8426a48cf806a44ba465c6cb17491d163568744913f1b4c44f488f8c1a223a464c6af1f8d231e09d81ac918b04ec9ef48c38d5e2f3a0fbc1f725b523063538ba890eb0d0443a479d8d521e72080c125020114fe074853e81430ec405048bf82da4e6245dc2b9007d0e6e06a839a87bf12241ef4493892628b239ac3590e6922e635e921a916f1af490642e58d7a0b92170c6bd05c122d60218ef291670aa4a5148b18dde48da457c6bd179922b635e8b2291530d1ca5f48a5845a5302451c09502c51d163748744913f120c81848938dda4a02447c5fd23f5222e31b91ce91071af4a59487789824bca427c6d9241d21263579516908b1aac73d48378d524cba3cec6c129391e061ea93028e8f1af49aa4735845a45aa080c0e702011c3e076916280bb033402e46eb9eea405c0c88e4a8637439462682b52646179418d46e78e1e42fa364c3370d210c7e0a8831e8d673bbc0c98e468d63062470046a5830e3bba331c5f50bf6112232fc1f90f3a0a4a314c6870d1a13ca2f9c13502661b922c6ce4b20f23bca14fc467053e111c22092fc8aef45545f9821b08d2191c1f1844518920f2c3094565888610ec308453f82ea46e2171c6bd05c5149626b92488a47) (q (ReplayFast.packedGroup 6 0x17ec5f49099187618b451943c9879e45e44a6905b0d26194437986570792367c74c84731de2265c05c80250d2a1a1c316905e9de30f3c42a917916fe3a9a1e4c3cf10aa45e45bf894d06ae416c3498651079245e442a86f30cae059477f82df0ba618b437d4b7f8ca24fdc1e480d3017200941f58b7e9d4f23741bd84108a974fdc2a54e9d82ca3592695cd2b1ee5265e4cb86fa987730ec7b94e9987a63bc272ec0c701923f4a035c06b1ea925ae4b58ee49c9f3fc432d8fe69b3f0f4c2a88ef09ab7185c30c8a049a8308040fd8f78996735046ad4c5f82fa05ec6cf495d825a04cc743454b8aa6386a20ccf331d4205cc6f4441192ba3a7465943cf88220f3c07692b30a960f3c25284a918be10622a5c6570a9610441e780ed028a14d42e191630ca203b437986631d32058a6fdc8b702c90d6e1ad8f5495d318cc4514917922e0b921e7c411079e02240b2816301f20d5c87d43cf95d210cc7d083ce95d310440b28ae927d237ea696cd2d1eed0f3e20883cf02c92ba62a68420879f14d41e745139d92063c7e643cf8cae152c289814b06ae2ba429783ce8a271084289488f911e34b46c7865b11d139261778fba9bf70d5c46e4dad817e03146c84d6384b63eea63fc62d1c91246e0bc8dcc92070afc01648e99ac63da2208c535082123367a58eb705de3cfa3c0c3d70bb6085ca1a45d78cb6407a030ca331bda3ddc75280611e7112ae0b6817b1e45106e4478a651d4e05b46d64419a8f212a420d44119ea619443798e5d0e323bec208814528f212a425584a50b86246c20c93190835104677d8f5307c6194437986570bae0f4c2158519027e1e0420788cd082223a44918c7f092203f23c0c6f31cba1c6477d85d708660f4c28c813f0f021a2c34f869d12051e062eb83d31ea610cc32b842b08420f8c32886f31bf655f48378781225a1ecc7a04dfb8bae0f4c28c814b08420dba2ebcdfb1cba3f7472786f326324f2413b85d69c9f3f742108f5307c619443798e4f0892170c0a5836f047a51527eecfa11ea531fe97f808b045e0df263ecc7d18fd35060658d409f430f8c7d04fc780924c6404387e29f4318cc6fc84a108393e660b981751bb13976924842116a936c672e817f1b613e56319824e9f27049c0998ed29dd33bd4764865b1dd13e3e17882ef1fc53e1e7718ec505d63b4a7c0c2c91fc53d4e7a98545094641cc2974f7d9c823cbc0c98ee89ea714d47584f4194662fda79ac48311511ace3598f329e373dc480481711e653bfe4478a65030e35546c5865b1de92d565aa8f051d6e06547ac4de19b9a37b432d8de096ab2d54795818f1d5d2d560c58b549df701a403285189d373a6c73f426f887609ba2a5c3d30a963bc64b685189d373a9432d8e9a9d97062471d4eb188423ac270dd03d1fae196c8254d659aca386c74e4eb1a4921a922ebc6570ade15b42eb950a9d3b38440c68eae9c3706240c38e048d4b1a947b84dad9cfe196c75244eb890613aa6c5cd8b1e211a963528f3298933a747a246b19b5a31243588e1a9b37366c7b84ea794ca223c0b68e9a9d3b39fc0b68f10911f42c47a243cf9bf60a2428c8925079e248c1949069111d38c671881711c19246e72784491236126a74cc08f1c9e0252747c3e32379379e6f38177200d375e6fd94149b7f375c6df44198bee181c20c47e38d3e1a743f14e8b922e0b82744cac308aa2b1a72cc2e105ba1a7c6e54b898ca22fa45c442e385760b8a6d6cc491d55366e6d68e5902de366a3d9c7b321b5375ea658dd702f23a3a73dc33306722c5a6fdc07d2609246e48d8dfa9cdf18b49ba4e699f3a22525abcb57161d398e4df8a2f066a27a272aca4b13e20cd44e34e4fa70252ba3a1c1330e85392601181d49c3317dc30482509c2f18241254e15847a09143084e079d1605b478d4dff8bf649126fec5f52a5d36fe7a98e6902fe36fa519c657146532f63798a6a946728cc65e4c21834a30826fdc1450b7937e6319841e9bdf3b2c7ee82f11f31372e123943095df17eca7d483b8cae20ec2e08aee86fb00b427a837c987b503c35c81d497272e4ca668c3c8b0b1abc2c24db9804655426b4c3d722b932de6b48cb69a5734ac7244b89875a2e226b4c0cb1ad132de6b480cf018e36e25abc5b30b822d5a61dcf35030e3bc21e4c447079232da2e3c14b042a0c4a2e1c3c921a516e62e185c70b7230ea474c68b11d132e617682f11f3d1f7665c87dc92471a3c49147e381fa1f8a020c043008132de328844b088e0fa41d647dd8fba32dc70381991d4d36ee0c3818f1e5136d604a802c9b5308041048f7c9aa70b246a94041808a01046fe4d998c76521a6cace271e22064c7644d8f9e8a389c0c68ec89b173d140c38ec89b074bac6c1948291bb237471d8f59031a3b8a6c3c0332759348e1048d22984330840ae4d8385760b9238fc7230e421c7c2fa84f09ac303346b0475387721d4a6bbc75d0e9e504265cccb7197206440c78df894e30d0c5384d6f839e0c3c16e4d6d9ada41041db902c9adb0f041d990369ad335a406280cd1b9535a66da80c91e81356e6ad8e15017a36d26b3cd671ad203240618d869ad336e405e8e189acf031406680bf1b1d35967828e1f03263ada6b1ce41031a3ba26b0c0bf1c8130862db8c20800b04b40024d5b818a02fc6c548b18da622c26abc3d70a31) (ReplayFast.packedGroup 6 0x3f2619b93329f871a9c87092ac9f0b408c3384f6f9d223d540b68f229e4f44a4433933296c32d8479b4ee1a07640226e7c4a520112fa67d692eb1f15180e3238f6f0c062fa433a46038bf6180c335434f869e232a6e4c865013647fa3e3c6ad0f8d36a66e78e8102e63c4a101cda904063e140ff8fc284b309646e4493d9dc224f47ab4bab975655d23cbc0830f2d3b7e01992170a7d3aae0fd82051f2d38de6d680bd1c3d38361549532972b0f2c9f08b948407081c1014d0780060dfc68342d799ea0b5c1244e019c0238dc76f81931e4d38067558e0d032a3802701c8b91e1a3a2a644cfc91c72065470147d9991208b43ec4af195e23dd27a0cf411ee93f260cb8e389dc324f48314e399c723ca40c98ee09f5309dc1ae4e339f9238cc12d8fa894d342a40c58a68a1533ca40c88e0e927b42a449e4dbb8542517a49ecdbb1d5919a60718669127942c67828e1f032e3d62854c18b030e3b82694cd291be9424e1188b109e3f055478f48ad8b8222b2845ca0b23aa2862731c29901712b1e3578c6c8e0f398c3838e63066e0ce456341c9866e0722844c647297941f691292dea0f3082497a50718a72412264bcc9705c140ce008899c9ddf410c77784c52065418e78181951d69417e34a84b4a0af0d441a589cca0ab01ec189503da0123dc67b8817d1bd140ee7b8817b1d4140de64c903695ef2bdc5095037933e0d4c81b4ab9a07640f2528d1b31cf62ae41a48a50959f2ed45678337160d2ae673d8ab8a09b48e44e28a47066a27ba820c0dd25bd286e03b8a1a96af0d441a58b56a07b41c4015503b86a200aa4d6c34d135940a61db902894e3084c03f499994e22662691c1371a4540de1a689e0a06308d41aa917ea05f2ed44e5502d96ee50745ed4c3793e630dc5254f73a31e3dca7bdc6a725353dce1a98a808dc71b0487b86e294b31aa437149b1936229645404f098c72422273ac22f00592bbe5778b989c1717ec30186709c133ca474981731bb537c632384691ee62fca4edc9db0bd5329e305842314d5276e4f78ca713b5363679b8deb02e63a8a6c4c01113a534862008670986f4eac5274aef9ef630da12ec9d5002227a212ccd2115de096412e8d8895df2bbc6c64d219a4205cc6f8825904ba38226f8ce0b04b63c22690cd211cea096c6f850279bee096c73c50238c86408a225d0b50895408e7db9294a03f1914a5d50079dce3bd42ca8ec49d57065c0cc8eaa9b6b36e478680f31b693f9e702825b1d893f7660d943f183d3ede1eb83d30ce53e8636086ab22ca0c0492c4f7b80222d2266cc62519b131f600e801b0092012c0b18c7c9ee751342244f6f8092013c2234cf997162a4c2b58b3a87ff0ffc3384cd9884619c265fccf919b2061c65f4f539ea63dd20e4c61703913d861768e86986730cc86d4f539d4605e46f54f418316405a79cc61722a539167b78eed031a391277fc343069e266277dc56d0ade195c5198ec69de33f64760d1db04b209747114ea79d2a37740b98f2a99ef33dc7538195032e3812753ce1103323aba67bce3b1dc6064c795460b8bf2182c20e4ba587562e92619cc331e6d246e48d8e7e99af0fcc6d94c8b99ee335c0c48c8a99e733740c38cc48407080c1048cf305ce3dea6a5cd4b19ed3a669e4827f222d3a367c882cb1d453a1607992b28f0348bc3c04323868a0c8a149c1f9052539c609293169cd314d4a724d2f824a34ba6d4c2051b5137160a094ac87cb0f94a96465f808a197a003c035000d11f61a5847c915f1b0c4574589819e1622612c6371849352e6a5818b19ad367e79f8ec5031a388a6bbc35306962662610cf6327c63d825bfc6010c16113a303c6cd1369112e22384d10c0e17fc22545d7a04e175c7e74b7185da0bac7604aef84b63712576ceef202a065479948eb819235da447d03f209a3f62126c24d15de52221a0c8eb111e2ecc1a08b64911f23ac55a424d95de09343028444850717d42fe82828f034bac0f982bb007d152e7468e85058e39c2220c023037630e2205cfb71ee90fc606b9126879f3edc7b8426d9ee237a40b78f3280c301842528b7e82d30224076816880c3492403083cf0a96110420583f1082e101413693c91d4d102e030844101b60f3c42a83f10816416a1f8c0610882036c1e786f320b61a4c32883f084db458413694468883152c030865716fe2dc41e788550de6195c3c0844101a24f2482d894d04fa1a4c98a92df1dfe12845764781879e215432b8d65111e02243c082df01552dfe1e7904888172dfc205889496ff39a49e34b71881e367a576cd690ba6128c909454b8a960f3c030842106c61e542a9816522f24f24359454b8cae0f3c42a8aed0f02152a576c3cf22f201849e480d925be10842a986b28a97152c210471d842a30e2383cb9906662bb21e4c0c3019e389a030d249079201841e791790cae21543c086f3101e149c14484210e0e02e482d865107c6009434986fb16e2103422247079a563dd46108a3280c30f3c1e4871d00c2119c2af40618e3a54445bf83c90cae0f3c42a8781101e45e414486510172449c38383e3004a22545f4806096ff1c74a8883c90cae0f3c42a8781101e2dfa38ec3c9079e195c42a878127ee4bf438e83631c352dfe5198d2a879349241e7917910aa1bcc32b905b129a19443498b7f07923bc43c5944b0f66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80e017836302ca080c0db42db9baa34140be81711b55080e017836303e20a64120823d06ba1bcc38d8203055709146d386588407059478d83a30a5d07c6154802e82870d8c3d9404198820f8c7ce8df0805f050c017804102ca48a43d94143805e050c913804102ca06de7828de880ef42dc331402f8082059401780770a5e10640db807300ea01040f8810d0de60da438c82da836f010401780770a5e059420c8041005e01dc297816503ca09b203bc1f1008200bc10183bd00ea01dc319836f1bfa37fc12780e124760aac119841f094206da1dec20300820ef2201c68710850ef6319836f049e48b4a7481ad046608bc00b806506e313d428642038082080c0f2836e83e30104017816503e20dc4297841886e30104319837100ea11ac24f8ed0805f00bc916836e86e307c429c804102ca1ecca7481ad00ca1ecc9168633049e005c119822f120a14320f8c539008207c2101c63308d63d242578ed083e30dbc6fe82491bfe48b40a081ad21aa04340698449004e13940ea82db0c5a18341274041a0fe0102068c6f32632059467b404180820344091c0d92ab5034602081f101a205941b68f1b0e3614bcabf80a7024618249cd8c3882473c6c20b840f0ce210143798dcb20de3d3c7b2404183e205947ad836f01a20da41ac871b03e2059472b80d9035a01940b288c7014e1f8c1f68123279253a4899922d0de6104c2078405262a188420190b90cfe08bc4ab86b9200617741b88203077a01047be83c9233a3fdc2eb923888374f243ee43a3894a103c98a906f260215bc0ae85d31a6507c66e280d10de605941b7836d1f661c6401084912afe02ac3198e171e35034683f80d0837f029c209848d09263c0465d90030d121a3c0df92fb03e1034606880d9035a019446394e92ab6371429c816506d2395c297841300ae029c2498f0119fe400c3448f4681a341fc1b6836f0a7205940688f1b0a5e103c24695391ede48e420d827d1d322e9213ec6230a1a174a068c36d06de3ecc0a18021074603449e4827d0e3a0c4a1d1c36f1f6600840a1853906da059478d852f080a4edc0548cff08920e8c47d958106b9385e252814311e6385a63fcd0304921f6405c8c7f0df5127e1ca8016836f14bc31980170d72203c1ca8e6f180a06da16dc0ef004e340c124849f05b630f27d2cf1b00ae3e92801c4f5005a4e0c34780fc888311040f54da9a47232e40154d979b2e36a265dc3ab1975385e7d984b1004e03bc35185cb1c2d3e9620a852e8dcb511418946318d824d2c372408b999618c4a2d808a9ecb106c91c8f6e9ebb209475f4f5b8a5e395a017d097005d3d3e10e90550bb93a069c1852e94a329447404f1d9fc63c561788fa29e0b3c54abd8f049e2b05c40be8db29def3bdc7f04efda2062e4a77bcf4b02f63a1a6f7d45d1d7d32e665c8def1daa0bbc7d24ecf9d8e340457944ab895605d47824ebf80d6317e62f8dc102fe39aa6d6cdad1c6e3702730c1711cbd14361ca86b909750f6628683a307b1395e7508f3302ea4022729c88f21c1136609484d89ba33b047e68f9704c2389a66ccf8f1f6125664ac84790c8633646d8c5fd237533663398627293633626d3c6f11996328606d8ca09b2f365c0bb817f1ca5365e6cb81751b4d36766d8817502ee367265ccdef05da0bac75f4ca1882a53222d1c5a322d92dc665c8b711d9d20d641a8ab6929703744a54c9f9fbe3c540bb8dd094a339840bd8ef68c9f0d0452883010c9d205640a90028c43327c3108ca11b9513661768bec89a3136426843bd9e3a3bf481c83bd20352e569b181d485bf2e542d182de9c0f395c7034f4d9e9a3d941dd8f5a9e9b0efc1dc8f5c9e3b0efc7a64dd59e9e375478e4f4d87720f048104efd87760f0c80e4e079c0e3d32741cc6119cd39b60338065062537560b78dd49cc3394c0b88e6099d733ac73682c71d0511060da84409ccb332c86e4e579cca05c40bd8e569ccb3bf40ba8e649e8f08bc98a456b8ad62c0a54fc5b70b822a7a789c3bf00a53a067898e8102da3d1a32fc0c10cbd437611886311bfa37fc3084415847a4c52201c403082e105425b50a9a1523c8a201d3830116100a860c1410b79005e3198016880713d411784030c2106de1278249036e13d4a3484ba8807015c2028403096d42a67cc8e909ffb0f1ca2c4e7b964a2cfc8548a6e92e713ec4b948159ffa14f47a847418e821d5442685e3102915ae2f58abf14ae15ac56649b18b624372449c48311250cce19c904d066626c473d8bb121820e1a87cc6ab12e515ae19b8f270ad543de36086ab18e943368668b8a906b20d454049618d4e2582873c80f26c23a3a529c9b106720cdc52950e3a2ee4e1a870cd750bd5430635595548d971b2c86050dd901e243a86dc6a72649434e23c8625083d433e35390ce948b0a9c52250cf960a1abc62c50cd80222cea860c6c10d9a2cc26f4cf551bb205bc7914b939bd240240bf8ea0921f2e4ca6748438d2a12ea41aca6f00222aca409c6c12561130e43690e510690c7640994d283db0acc0f6415582aa0c74a7742e9a9e60ba426147018b6e56722f8c85d121e22da2b4d1cb10b644ec0aa85210a3e17c43418700890b15a42428842a17318cc6e5841ca16b203c51350b3891e4882854c641237d418e0e0906e8bdf1bbc2f7503b8b623212811c86d21ca) (ReplayFast.packedGroup 6 0x7f40b84057812e00dc34f82e510a600dc04b805701c6059a172c00d0d3a1a2c1548d1e812f003401b809707b234fa04bc69f005e025c12082e487a7000c1bf856d1a66480c51b416787a6059a1ecc56f0ada00dc15485d2814710ac25286930d3a14e44c284f2806f00dc0518141001a435401b84a50ce107f6006859f11f5028e01b86090bee4ea41b7403780ae00dc0a48cf501b24f7a01bc0a3001a17fc2fb866d0e1200da051c0570ada15bc1eb93f106dd00de2ff85f70cda4e52006c00d0a8e35f2006c7e31f1200344c28056801b1dac29d87dd00ae03b4314800d0e4a000c01b85ff0c1217dc2b785731c324e9c864849301460f643358d3303fa35648c28d7087b317fc2b6856f297a174a051c4930c5200343928003006e0f640518d3303fa4612051c5730ae200b404087250ada15bc2e98657014633ec0be8c788147000c1bf8d3918d634dc05147dd8ade15b43b5827d0fba461c2e947dd8bfe17dc3358d59197d1dae02b898500ae14ec2ff869f0bee0034314867104821dac01f936709261f7433588fc8fbb460403d810d0a4e00849eb476b80ae167c2ff85f70ed619ac9ca817199f6350c0b88cda8ed7015c33887dd058a15b42b982410c52003430487250ade174c6db876a8ce318242fb93a90ce123f63928003006e15b42b785d31a6634248c28d728ce317fc2b685f70ade19c42e9950e91f7341c29740b380ca02ca0fec8fb041207f468748fb9a6207ec68c4843a40628d23f1c5451af91f769d386090bee470c06d824a8ed7342c4678d1a8c534f4c314472580060ee41dd8d5e8cdf085c01f43d987b233c2314ccf1025632ba249c045008632c21eccc7102fa34ea13ecc611d06318c0bb8cc6848f0d84194411d8552091c80f811c848f047437986450926091c06e8f1a848f00bc322824704fa221a123c6450de605a4a76803d048252ec123894e823b0aa45f9811d005e1af4382852e81bb03742078afc823b3c6c2498165190600bc63d824111721bd498c82b901121af408e862928ba14e432383d905ea42dc331866e8c5312e44ad814b0c5119be259866e8e3b059496e885c89270aa40db849306d9184e1e1946c892740f4249816480cf01a403386128e1333ec76381a518450b8e97582e303d51a26322823c8cb3485411e42299c1608a2274c43b0c8e10cca26867089c313a427088b68c9f0f74905462fa02214f48094629899e1462311c12902663ada1ffc6f30c8a0ffa310d24700550ffe31283ff0c21175e01081208bab13d425c43d9899e3c02017c02f19960f642b6856f1a863b1c5798339121d0f662ff917b05524e3ca99402f805e034495e801781a200bc00b83d91b8a0b5437a93191ac90f66068802f002e0f6419980d929d208c4197868f0d424e0a20dceab19dd104e8028e9f02ea3cc2200c25b1f4506468588191031638421ecc52f01a2005c72b8dc51e3509f637a904104621002068c02f002e034406c8231295a0524a9a922d220602249599491058203ec9c186b921f607541b18c3881a341fc00b802f01a20d5c13e40d1802e00bc068827da1f603e495940d18836005c044802f0dea0c9c2ea945d256614bc209931523ae5244641853901e603ec054864d04fa0d7c12080d120de0a5c2e983d884fb0dbc61c821504fa30f22eac0170ad7320c770450f9ca206346fb441baa6200bc00b849311660aa4770872506dd005e00b802f210a005c017841b245a0d8c25644d99c9a29940c98ee8895b4c4c24fcdfd093d12ae88b8538893f09246ff90f303a9107e1ab91aa8837005c0db4097a6a2318c673817f192901de04b8162802f340c01780170e1200bc20f841b002e48b489991032922475c297922900ee23f411890fb25a61a84286407786d2005e20d922d2266107ca489109005e1bd41b18355284a0c94193899b03d6124c00b9097273e01dc31783e3093e107203bcf9b28b21ad403b4017a266445c91685db0a5e203c00b449f886227f2249c49f0925106e7ae836b005e107c20d949106aa0d5c19385392a3a41fca48852f1d7e1fbc25884af00f601e473781d5266d106ea48910923ae1bd432384930c4a025401682c1093e0ca4307836d1b76106c3129175289e010220dc53908d2310420d8228893f1bd4193945289274dfc297441f9dfa40f220dc4ad216d105e26c8f1d17d910167f690430dbe412a1decfb11f1e3b8a199cf6f0956398473542ab80f601f4189416d9eb23a540b68f2a84072b3c1018a52847b19cc3b58670843338bc76a81931e31080e1a48f730672264a0f8d02d17bd06fe33886730c86176209ec3c1077e3522068c50f029900be0b2802f01a20d940db802f01a208641af8365053206fc09e8312837f059420d40d1855600bc06f88c7037e080c8ba913303e2426406883bd0532427483f8da902ca2e4c854852f1b3a0ccc407883b0ad506fe0b283bd005e03446cb8203053242a4753907f0c9d0346155802f01be231c0df82031f5603420dfc2ab005e037c0d6806529d2231c91683bd03e2059429c8241047a09140df865920e6369c21e8628837f395c76781bf0a5d0ef601782ab0747037c0f242ab86d6080e0b2802f06c6080c78d814303e20a64120824505560e8c379871b1d9e32821d1d3c902ca14e426b8d64855705940a183630baa1bcc38d82ab1f49)) (q (ReplayFast.packedGroup 6 0x16ee75f8333221224ac83e456d981624ac571451d82a653745c7439d873a306a1e9c3d313f113ce5018a212176284a242c9e5066a26ea22cc3511ef5114e36086a720c25292033c6270462019a1fcc521107e0f745e043f7821605320abd08902ad0fbe8668c1887a7281c8ea89f6870b1a9c992885b20a221845858b9107a6552a0f8c6a7264a218440588631032185c60a88c1184a534ca79804503f211640f841e187ba185c3749325127e495443141b38bd629248ea90d921fa284424091310a624d9451e416d8bd61a9c85f885b20a24a5a0abc157015d05660a985eb0d4e49920abc16d03c2097c5118a4b149e18e42b9953d10e218e46ad8a0507ba21b40f4851d0d0224e429084890d0619e40ac8157029e21bc40587a51032166c85386c11132226c29d89df06a2028c29883f71096061c0d382fb0ef206cc39341e183c20ba412f8a2485d328843538c6d13a507860f0825f8a6a15820f0c53b05d2097c353932510b641440f0953d140d078612f86a7264a216c828913b21760e140f0810713c1078612f83ef02b2055c0a786a7264a216c89d90bb10c6166c1fc83dd10c2202c3d2881918da07841fbcf4d0a3a3dac7af8f670912469c3a98e671b7a26149fd841083c3056c4fa88a10d8e05640ab83dd109617cc0c581870a3a069c94f868309121de44e582fb0e4e0bd40f08a4287df0f74353922326490e16a9e8a1685d3097c353932510b64144a9e8a07221e14c450b425f9406041c526425d822e21a475a42278d4e4c94430880b0dd218dc2db82e91181076626086390d8254f4438886f10da45a440c880b03d2147c29086790bc60f74498892d26ca07645e84223a6ca2ce20b5c6a7264a218440588631032130430b893512664d945e986370b6e305446094d329e605ac32e41f1826e3c4a04ec6a7127e122424586830d0219f4992886110161e943d08863013a19b456d8339166a567418094930b620b3c8508bf0813b25244a388190b361a9c30b833f06aa2a3c59a863b014624e411182270e5a1ca43fd81f128a20fdc32e809d0b924ffa0f8c45308b2141439e85c90dc105b62b0825d0a6207c460d85610a6a16ec60f953d10da21cc3ba8fdd0c722f1c30c816d04be053c14393890c11097e5f28bc7067e0d5454a8e7b022e068412f828727123aba12fc0ad292221a45d588e91b3e3304772825f07de20b20f8c5610a62158429a838502ca0a1c9c4868b03e10e160a98485070a05b6338816d10d205b4279849381f243ea1c2c1530dea0cfc1aa92cb070a30043278bc0870b4b2c19f81531e12120c9c38bdf156e2d9c249880507ba045c1cc91690eee55140568c510cc619341c2868b0ad34e24143438580060e1445192cf160d12165fe8f0918b10e765d88bfd16c648d4559438582a630049c388030d561b1424186ed16ce124c4348117113e0acc4228979076a121447b8cb5070a1f2c1ce449398022d9c2419173270d09762b085690a62158429a856d04ba05941439389092509760b28bc91722540c7978f2d07e609746d9456d8bee1a4c34f867102da21a42b688dd27f6317a338d3890ce11a7e30b833f1ef615b419c8ae28d27185c33686cb067e3dec93686ad0d76302a2fbc5f715ce0ce434f828717ce21a4349469f97ce4e24349cb41022e3b6a2fbcbc917ce1a4c0b894d91682320c2fb45698ad21a760a98f388ad3158429885610ad214d40a98693219e4c9442d913b270e42345e14693a59e05c427945698ac214ec29a85688d17054c6b28d551e5a4fec66b467191ba1c3c5aa466da59e1c743f345698ce2054c2b48acf066e19b45bc46718ce22d9459a910f164d19c69c48671219e4c9442d913b211a2f0c342c153270d19c69679287293e2eaca6c814f2566458c3368de500a2359c5ee8bc312662a1c27e88e91b3e13fc0ed87ea8cdb0f7429094ab100e219499286a70d76311a2b4c6172666216c89d85210a3e0f7433c856916f119ae00186f5116e16f2314c35102a6232a304cd6527f606da249c1650ada124c78245ff9576078c56f45f7822e25aa2cfcd291ccd15ce5118571940a46fc50a456fa226131a279c4f325663afa2b6d33310b641448a6953b0d9a2c6c0838b2889e71ecc249d3fb1ac90f6631b953e87a70b4caa7838687471c2c6bb437b8b82420a182c22b186505be7568da302de3ad2172c6c126d106460c88a691e06065c70e419194d23d5a0b6c7b302da4fec0c842878f6609769fd825c84fb32744fa422ba7f608ac208425d9aca08ae08f94f10241064619f819083fb053c6444171aa82220a04dc09b1c6d059e15b87bc820f43f44f6914c81c71b4c34240a38d8e0c1204bc0311251019e37a822a80b70a0c4524057868622c201bc17b19d1003612e815c800735e40018065001a018c02d800328f6019c027804d009615bc6b98cc324a624ec6ae400d98fa000e6be8037012e4ef4006802f00ae0d941ec80030746340204bc03700ae00341b2869f07460b82001d3bd00060dfc2b692031381015e04b803700ae0f6405184a507a609042b78efb1a6628fc2f58287220e26bc68d81e313b9028e04b83d9006e015c9d3800306fe15b477d82a91085025e04b803700ae0034304869f005e038c01f824104fa041c1bd80a281c7015c9d38e190b3e05c204bc3d91a7e17dc3458ba300ae) (ReplayFast.packedGroup 6 0x39d21e9ce671bea062472d43ad88120ff412f434f8d4e453a182c1651e6e0ba6a8192e2850b36c414242d38a8a027214ec2e905a602742a28527094a145428b829d24fa492437b8305029e0d3c2c693fb1ea50a7611a928706aa0a741b783858626083ca61434986d61e2c1b742e9813a15140b2830485a702742a282d31696154428b84970a2a0ab433a836f29021a2c2e786da85a702742a885450a2e14540b282ad2ad6492449e841106ba2154169807505d10c16924840a85d302e40128093171107c60f8840a85a73edc3444287850e26cc62989f4850f13a44e68349133909764d68998845755ac34f842916b107861d590530fe2111c2fd80730c1105be0ad81e082db1b1c94f416b8ac2278a04ec5290139055e6f78332813b055c238816b02da057c04e81570a8e45e4205885508da19442338473215a4db408f812100f200a401085db075a02e40b783db089d05be6ba8a4b0bd628fc4f889af142628842dd863b0ace056c112848312e105b60b2816b82ae02742a3927c82bf02740ab8547215a119c0b7409d82da0274511815708ce05ac115816d013a055c228847108ba306c5e38c17182218642db815f106641442fb416b82ae02740b68be50a8e2cfc08b825d0a4e05aa12ec11728ba21a412e8da302fa3b62115c16d013a307a0f8d1270b1907664c2840a82db055c238852702da0274115416d82ae151c0ec848d05a6027429d828702da13040f88587167a2b1c571428783b211740ab8547091a0b4c04e853b0c7a0fbc24684c1050e0e1400881f183e22c72169c1d9013a055c2288bc918323074612845d1825076629382d303b20f4a169c1d9013a2892115ca1f05d228920ecc1570a8e05be0b7945d10d21634047816301da3d4a0b7c569081505ae1158305271205ba04ec15708e2149c04e816b149e055c2a3853b05a6123452586c1148e28140ec814f1e823dd4a9e840b067e061c438886f130a277c2cd88190f4a3a8c425929f00090b4e52386390ae105ae0ab846702d506ce2b38225104105ae04e815708e211440b5845d0366281c5248a4d184a290a0b5c3d305a50276293809d02d5000e00184e081bb000c06e40d18006034200bc003002d1f86001894a87ff000c1ff4041800601023efc0032a090476001811c89a3000c2684415800610523eec00319411f6e00190c08b7b000c2de45f1800617c23e5c0031c291ef60018ca68ef3000c6da4777800634823b5c00329911d4e0018ae88e8f000c4cb472d800637ea137c00304dd1c7e001871e8e53000c65e47278006247a392c00319190de600183788e23000c4a745238006148a278c00309e1159600185648e13000cabe47018006238224dc00309351bee0018a6a8dc3000c88a46cb80063af204ac00301291a8e00192fa8d3f000ca4a46938006514a345c003116d1a0600193e48ce3000c9784279800609e2332c0030cc903de00180f68cdb000c3a3466180064c62327c0032635187600192fe8c23000c98a460980061bea078c00301e117260018d848b33000c88244cf800642da23dc003099d0fe600190c487eb000c451425f80061842110c0030d45027604e8157044211c41fa848d08ba18f412f815307f22f5c5af83dd12a10fe623d886f10da202c0f4852107ba2f4456a8b250e022f6a1fac47102a60fe440188070f4a21cc1fa86cb08f62d7c57f8bf90bd60d443ed447b8c7254f484a8b6287eb151c304863c8443055c238809d02ae151c2398c5904424feca2e80ab29b210440108b07228e26145b3830114a108862288bdf18b2315c30c83dd0dda11ec246845d0c7a2d9c6288b070c6e16dc18085c90c3a1ae4780837f07ea1f843ef87e521ae20ac41e859923a2088433081d7156e0a341aa94c28c3b316462b8c510b6e174c6df45c9930a13bc2178e2b104a104223dcc0116ce3d4c08b93891de50276293809d02d7055c2a3918882b30c3c188847a813b055c23885c902ae11c404e848d0c7a187442d913b0a8e14ec0b5815917b105ae0a9848d1b0205aa31ec00308e611b445b863d061e0c4458c463d91720dbc99a810b14e102760ab854708e2054c04e84531e7217aa04ec15308e2114429d863d17862fec5ff861f0d4e1be404e886306fe3d0a31ec153270e201c432861d0c7a2c9c8878b648c3b433c9928bd90c3a2c0231ec11726d65362304c49d121651747a941578a4e055a2fbd16522622d8ca9e8c4a87df0fbc2f545f383c6367a2e4c4530d3a17aa12fc6390c7a312a0abc25f02ad16ee30b861f1401055e87681568ae736245104561939e0044501415782ae0b4c844856107a615ca274c345155906ce2dd81b309d116ee50089cf1406161e3538c6c8367041c0d943d385ca15841e9886d229915ce31c85728ac3287c2f58a4723aa2842279c6c10d9a27721e9d0e503d213cc92783d283b3291c51181d914950d3e16982e5098e40dc1698711069e2044274c2e9143d0d3e3208a23142a0d3c4ef42238006191c2fe860f04450b4e50b8a4f140e28948878a4c850f17ac59e8b8d20460b4a111c4e90891055e0ab8561044612bc2988165050d088e2b08223095e0cca111c531095e088c62f85bb259a560c2c34223895e21a475f93fb06b505b60b68bc483e32cf44738b2903e2088a0b5c1531e722f74353932502d6216c5e1913b270d))) (q (q (ReplayFast.packedGroup 6 0x60497591431612184499b426385522c5458990cb162e297431d828d1616098c353829d21d214cc2db8ca484cf018415d4263a3be2732117c4710a6a157a0a6c2a904ce0d641ab828d029a427c1c3822f04c50aee04e855c84c73ef40f18a7f14fa1a9c2db863721d108be1b1835706b20d7c133814d213e1c6415383870de642b4117878b017213c421f80210c5a04842e988cd200e045c0c38a7503c63c2a117c38704c6149408f8869024201ec0149099261208bc7da42639b3e078c53f8a7d044e29d2117ce2517ee16540f18fe50dbe29fa0a6c36306ae0d641af88550c961b542d3814d1342539caba80271a2e08ba0a6c21b06c60d5c1ac86d50c9621542d382a7029a18b4a7588f528fe009c08d822f9b7235920a6c36306ae0d641af82bb0daa192c42a85a70de6098c11782df079651bc0a6841d08da10dc3e5446d8daa2154379846d130a345c07b80f30f66079a236c8550a6a0d6c3cc8d9f11d20bbc75c82c70b7510763798251886e1c220a6c64b0de611b40a683e30e11053610d82a711ea1b54325885505f60d7c1ab83630de65384128841d0b060ddc37d83db01e203dc0a1814d13de1646269806088db1bcc1f187ca845f0d8c1ac8263054e1b5432583570de651fc2d78027045e4bac128846d00f645643b586110ea6158c616810d028627a2236c35925d608bc12886f3054e51bc837876a84c7192c379947104c651fc0e5822f0fc2094215dc6d50c9621542d386f30d7a0834a7385af079651bc2cc82dd0cda00fc4c282bb0c5a16441bb846c8b330834a7386d50c9616bc1e581d328dd11b63938d64841b0834236431d863a5512133c2a906ae166436a8387213e1c641af835906c60cfc2fa8267212e174c2f993290b662e7a2f9cc3b069234aa133c28d17622a045d685f30b6e02b413345f58b321c5c36b868706ae0d8c379898510d241cc2fb4599a0b641fc2cc45b38b6e16cc5d0414386c6050a2ccc5990e360d8c1ab89850de617d42fbc9f302873c6c0a18245848a1f722fad0ad10d116ee7448aca8b330d8c1ab83590b320e1c42a864b1d3a169e06a80b9087e008c9be459986b20d5c1b185930b322a0453f909714f616d41548a7d0ba634b43c590ad022629d40308a790b3713eca8c459983c6164c84f8363051a0cfc2f980ad0f16099c82d85b1087e3cfc80381871e150bee1ac835706c6012c024804d180a0bec1c388ab0be6238a17dc35f06b20d5c1b1833f0b36301417d890111e201240258069231623e484c85b71a590bee6028069051a0bec19a833701c608942cc897f11b6462c2f5909911160e944b7459985520134024804b00d242642cc85f311a11666112804d074a16644bb896703c616d42d38f3d0312464a2ccc01d00360124519816117ed0bee2cc82fb20fe22f22ccd07f13050bee11282b70da2078c31f85990f221e3c3d28c4d05f6403c02680490eda064c709459b80960d8c024835a82bf15242a2815e8b330dac1b7833f2381161e6de8daf0316376a2b8c0f7024115a637a82310d25159e00b856721962f022b3c56916d2159c19b89f68acf15a45b48b1b056e0d0c5df86a70ace27dc8ec8153176d159e2b3861b0c2e2ee439c8bbc8acf15c45de86170ad22da456885671786005ca928bd5150915c65688bbf0ae2159c5e1856916d20cd437986d516362eec1808875150a08ae1ac822a8ae32b442b38bc30ad22da415a8d1d067e2edc05889f68ad3159c5e18409002d10a6818882f08521b2a2b3c0170ace56845de4567963627dc892886d03d252945db43fd813a156a00bc9f720fe2f045db852f002e2da40b283fc802f41fc297904913ee41fc2b383570a5e005c9438b1b150a0d3480a4567a0fe14bc838456186960cd4633831b10b621b48354547844a1b3c0f1895e89c316c470644c7900e1cdc3f993870a82061c8ad447d81c611f44d940e3a15a267c4ce82b709c2269c37793311346045c4d784fb098e492466080e31349131e4d784e1134e268c27d899d133e0adc37784c7266226940b2815b19a2038a294cf310312390a270c9a509c2268c4cf933119222672270c99f134a056c263816508fa26cc2998f3688fb267c81989ae88e714bc799446da5d62552172c2e5142e1b1452641f787c6119c29381f71bf110261ab8c92853f11b49948aa70b822aa20fbc47d0bea1804302852708ce531c1c7838903ee149c233829f0ab2142c32741f78812267c293846708fa531c1bf864d0c6a4f24734905d01b645042988473293e07dc54a8ab7151a29bc0a98483267217440d1933e83ef13840fb8a910d3a2a92270ca9315622a24314802a83ef07cc29381f68987130c89241f78c361ab496486f924ae40247dd85b310b60ce40fb8aab20a2449223ed3c91cd24174204914107c65344298859908e729dc53d8a8115061f1c53a446d95462a7c55040db8a4e0f8c06d90d28813102418a852708ce0f8c82e8a9502b637e40b293c91cd22adc7b9846c81b7149c1f186250c8e303477c937b01b650f428b81a91319102620483150a4e05940ad8f3288db0d7479544098a4e119c1f184091cd24f246fc4409952e450454886ad0c3611b4549864707c6149c86993c929a214c418a840888db18e423e89a4881305942048a9710be2692204c3fd1366268c191899c87fb0cdc78f43db8466) (ReplayFast.packedGroup 6 0x2ca034c04b1c0a013c71f8e4b098a390c260806500d214642a28e46868b07ec1778bec85f70efc09b873e85b7050406c81ad0a4e391a096c661036d02960528f45068a3b2417d812d1b2a3c440ca8fcd06c23f140948fd901a6010c69281e529d219842198fcb1cfe3f546e68fd31cba0b240198d23077e3f6c76f841b195609fc0da8390825b3f647eb80a51e8a0d14764812d1cfe0494a4882fb245a05941cc8fd105b60384a2e95070866556c6e68fd51c4e3f1445c80bd076a0b2c5ca8f7e85b702947a283451d9204b473f812505f605941cc8fd11a4a3f4c1d982db01a6198421d899b2ab637342218355250e3f1472e82cb0fb23dfa16dc3991fa20ecc0528f45068a3b240968e7f024a524417d922d02ca010c71383c903323f348518b231f8a22e47e581eb01a20b6c7cb412d87323f440528f45068a3b2419e84af094a3f4c7e78fd5025a25a21cccfd7014a3d141a28ec9087e389c0cc8fcd05f65094591922d2922130426984e509be3f2c8518fd501d63f140f5812b1cfe3e5c20d82c905de333c6974345a8823c444c28e7f0276068c17d8fcb068a207c7e2812f0a7e1d5c3e9811b2572009c2608fd909ce135c7e88fd5008e0ed491681ad01763b7c1d0941b08350d161b48fcb28823c4409d8d25023603d419583450a463f621a2cfcd062e261473f817503cd0c761248dfd1bfe1f62183c77d060e2baa17dc2fb014a3d1217dcfd90a923f5a096c3ed07e654d46e640eb8e5a440a052c1a31a4a03ac6c58d8f014a1984387891a814b3f5c0d180eb1b1e34941ce80eb0346362c6c7870f1cfe02940d180eb1b1e3b247ec84331fa60c7409680e725de1d643bd81a70a7614f47ea814b0b8612847e892f91f9d029607581a31b1e10541cc8fc5034603ac6c58d8f082a3b247ec84331fa60d14047831d0092010c096853d05f63f546e68fd7094a39fc7018fcb12a61d743a784a722be3dfc20d8209036a3f6ca3480a51f9d10566928031073b19846e6439981d63b247ec81a31b1e0c740968fc508663f4c1a2804319ca3dfc289919f1a4e106a1a2c3b3087e3f42075cfd901d6068c8a3836e81d70d147ea81a30042039407580f318923c440c4818b1c4e3f3418e8433087e3f4c7e8853d008e0e649b6811f1cfe3f5403980b904fe106c9f643999faa0efc0758e7f01ca13048d343458a4a3f6218ec0cd08663f4a096c127025a3b244c28e7e85f7349433042cb81ce129c16590ea85ef058c249816485b70b240fd8d8684cb2f3c74f422f834623a429e951283bf193488b825f11fe11da0edc3450d9a56520dec1ab035201fa0c0c3e30c8e1f2c5f9414380963592071ce2305de381200ad0ad01c6053400a82b706b2194483f8143152a2f9460d958d063a1b4ca6e88390f6e1e94469818118220e649a49385180d060615b8a9b11a6075c60886d50b5d050e0a1907f01c6053400a82b706b20d5c1b1828d067e056c0c081bd151a2fac5fe92750f721eec3c9880724de005c0ed806105522fe20edc651067e41246168719085611a45fc863b2a9a41949288bf4837b056c15b86d3022e120c1ba87a30fda0bdc91f839d09061b7427d88a91539060600a82fb06b20d8c29a822f04ce4d2415d8aaf17f2312c84f92491d85050e83f80e3002a0bec1b1814304ce02740c084f9182e2fe444f8a46828741fc071814d002a0adc1ac8357037a050c1ce41bd980e2a745f5815b21ea4e1a0a1d07f01c6053400a82b706b20a3419f814309f6140c2808a8d128a25045f2822524ea3acc3dc87bb0912122c3c98807210e17a41f0906504ca076c0ef8f0e828741fc32880e3029a005415b835906ae0d8c37981bd151a2f9493a87bb100e49bc00b841502ca28540a184a505b506f600a86c720fe038c0a682b706b20cfc08b81bd152a056c8ad8483083b0dd43f641bd802a045c363907f0ca2038c0a682b706be0d64146833f083a1204241831d09960e640de8c110c7e078c46987a720c906f637986d50b5e4df40de820d004e0884572812109460c04766431d802a41fc071814d056e0cfc18e441d829a005408b86c720fe038c15b833f09920c763f68c4d29ba403a156c02f1e6d087e17b86dd0991060628b85150559038e0a680e303020cdc1548a1f06c60d5c1ac82fb029a00540718181066a0cdc32890ad134a0a3430b826700c2087c5718ad715ba0c7408b84fb23e22b7c8228f6d10d21b542d38528843f05c451081651432166c5044181a15a0d641b18f5503021e2c79181871db603542eb80b883033d54a5a8f2310d20d6a071c14d002a0adc1ac833f0162038c036c2b7044a3acc33c815b1d76403c42d87bb0df2201c2f19086802b05341af8359067e0604154828d0056087c5318b3d0c76005455d820d00da16c42db94e71671087e0ad821f14da1a9c992885b215a44ec9c38a60843f089410f83371d76216c99286a713b90d2607b8d6a83030aa401582fb06c60604133d0ad0a6a099a0c0c18104c741fc5a4418186c60d7c0a6802b215a018483f8b63166613ec7b68b3f02b63cc41a488691c8606348f8414d85f60d7c1ac835706c605340c0907f162d060613182a9161a29741468b130c762c540c0806d1fda16c42db86df070e410c42a859113410606353861714ba18ec379828d00da1be42d885b710c60e1c40c864b29ce)) (q (ReplayFast.packedGroup 6 0xaa427a94bd0e7211cc1b7836d06224fc406b811f0daa1ca46b2447393a212644d4836908fa0cfc0368a0888af11cc22b847c88e72bdc50b89e506b2274450481652485115e83f8a1514261a9c4f28a091d76216c99240cf8c1a033a1d5c55501390a8624882c1044107de83f83ed03ee2e340b289f102a62f5423941f783ee115c294816505420eaa294c457221e07da22bc2a117aa2e1a1d5c4c1162e27cc5cc811702a6227c29a8ead09f24ae415d42a183ee05941f6853b0a5e13ec2608eb1208507de38a89e503ee2e1435a8b7b0e0a0f745ea8b7d12f62e020fbcbd503ee1c545c141f78d4e1c543918b7d0d7e493c430886510161cdc0fb81a513c907de486890904aa15042a185030a02115422b8ac917020a8405241e183c229e41d58a7508fa29fc27d8a5d113e29da0a6c535129a053477c41e183c229dc29a8a83075629d453f81f714e614a48878a808a53411c294863914f914a61d58a7503ee14a20f0c1e108f90eae299907f150107868c48a7683bf192c37986d90a6e0eac009884f0fe2077c0f045338a6642b4541453394fe29dc229847c8a5346fc539451994a611f214bc0a7052d04fe28c83db027d1466326926087d708cc1f5825e8a2720ec05844f59c1a0f54a5e40d781ae1d1a26fc1e720e627ca009c3ab002513761df83c32055134e30285fd01ae1822265c355250e132614c806f0cc20c7225fc6a308f902d635387408003000405a42db80020b6a067c001019d0b4e00082d28577000415d41bd800206f2133c00104cd0ff600083fc82bf00040af43db80020f6a0acc00102b10a76000829c813b000404e40678002019a24cc00109310dc60008370895300042ea44a7800217c2251c0010ef1124e0008e8a890f000448b437d80020df223bc0010e4911b60008b18888f000449b42b180020ac2214c00111bd1056000941e881f000468843e78002173a1ecc0010ce90f4e00089208793000424343a380024f9a129c00104a50a7e0008912852f000448841818002242a0abc001209d04fe000890681f3000414b407f80020f9a032c00109e900b6000802c80c7000403f40418302010200bc53b270e14841ee8016809718dc2db83d926de1972024c5b1074a0a7a00ec6510dc1006e0ab8ee08003475c0328063000206b407c4001827e00042a4801d0036012402581630d65000600d801d02c600021cec1991d590e662a6855320910d1636d868a850b1b04aaf421182520d120b0c25b014900662db80188287192414240018092012c0008ef303263cda09fd1d701f301240a140b581f2240c0b04013a5260f5c88b82110db21934a7e848d097e04fc03f8013088e02d44274013891a12fc09f92930db21934a7e83d7222e084403f847500264a445bf86b9013509ee3638fc283bf1a643469293222e1934a75896d07c618ac227825f04f6077a16dc2db0d750bee3548a38819f1af411983db01e23a2a05bc62b26e902c60588b03016e033c399815c819f033c0b28acd138e054429d82ac81632b8c17d8b05019e2b340588a570e2a0d6455f8ad902b60d0c08b89811e5502c60678acd068e2afc0678acd056e02c44e342fb938e033c56683370739033e1e48a57138e0e8c017927d138e05740d2802f11aa236458283530c820e647ba901720ee20341b083630a823fbc0528137040a033ca1182fa879341fc58189c7074600bc5968b0522ce21b40f494a515c50e8e204907f1606271c05b8b0515c6054c79c85eb0852295c89c886d03d2360406d8ad2873b1cec8b342d38a920b4a1ccd05122cd0e462db8b5716b50d261d1825c85ef18bc7ac42f39eb23b2c79542db871a0f6a0d9c0910ac905f606981e482f30d444ea4127882226141e941019e063c840bd817d1cb636bc4c28661082102ce90c92b90dae03da04dc34909ba4922034c63f0365013e2f6933c809b04ec4c2811b057a0b8200fc68720bd00060008e2d00963814031801d0036007c055809b1c6a013470f812702f637dc7238fb300d2013a026c0011c5a0134711804b1c0a0d941b080a51c760a0476088a6813738d40008e2d1cda007c0008e2d009a388c0258e05003a0b1443f82f11c760d7c1b080a51c3e032c093804f1bee04043af8d650f8a351ca76404f858a0004716804f1c7e013471182d90722233c7104069881e358200fc0691c3e36440008e2d009a388c0258e0500ca007404d810d1bee05e443e8e35059a388400f9097113a0cd4440936310fe0d7c1788e3a8137000471682c5009638140348e1f024e364404d804d1c4638d40be887f112e0bc41798e3b06be02940fc82490382074c16c888d1bee20dc97391a480d336440008e2d003a01a46fb8fb305b20d941244069800238b4026836506c238d4052828102fe3b0443d4001816600046fb804b1c0a01a402680e31a5e04a471181fb199d000617b8069009a012c0718e2303f63814094804f1c7e018c00d805101560e441f683990ed21f3c08c8001001e1cfc1c182db1c7a387ca138d60873302cc026804b01c6388c0fd8e0502524f6217bc0b3009a012c0718e2303f638140278e3f003601446c8803107220e645d380c7014a0d8c71a887f02ee0bdc7084399806202cc026804b01c6388c0fd8e050252014404d93da87230ec41da8e3d0952390a059c0b31bee0b2471a40b3858a) (q (ReplayFast.packedGroup 6 0x11c76d80eb1d220494019804306b6061c0c7806b1e463fd43c580a5019a467c065804709923ffc805835b076612e2066c1f903fe3eb46938f8a8197032c02ed00b06f23ffc0238edb01d63a440928033019a0a5402e8149133638d480493df292248b406f80a509423fdc1dc81eb0cbe3eb202ec295019a0de47ff80471db603ac74880e7024a00cc7aa835b28be01ac052843f02063fec3ae805d03f207fc5f44295808e3b6c79184851e4603341bc8fff008e3b6c0758e9101ce04940218193032a38d47fa93c906c60d846ec8f99087e02947f080c91ff6081487840cd808e3b6c066814908b63c8c0c9829488b703340a49009008e3b6c59193df1fea034c0cc8e34852b510c71a40cd86f23ffc023835b008e3b6c0758e911eaa033412a80e7024a010c03581030eba1d640c7879b0ef63fd40d3827704fe02947d681f913fe116c14a406b81d63514330806a89af00cc9e5915f005e1d74a1044c9a01610cc232c04706b50de68058433008e541c1ad40eb81d611921b9d00d10463eb2075d00906e603b488180eb2016509438e40eb86e60de46e7846522061af48888a9906e6050423283791b9e440c35e9111097e320c24681ad01a6402c075907f09ca14bc3318ed0897f155486a4465a0160dcc2328f2306e6011c76d819303ca034c71a44658a9240221bcc4af20110dce0238edb1eaa0dcc0c38f2286e7011c387835a860f03142648dd8853f16547d64047808e402a065c5532011011e29280cb008e376405e80c90b0903a62198ffe8197032c6ec8047808e0c1c80440cb81d23f84802813706f20dcc79180470276032c7fd84e70a6650dc9c480e51d2210ac7ff846b07e63fdc25f81352795032e1bc8f23006203a47f0900506e6032c3a4874d277d032e1bc8f23010a0dcc0748fe1008e04ec1028209026a3f2c80680cb053e3ffa1bcd441008d0dce02389851d223c8c72b8f99060f036446240e981d238d402383611fea065ca208f2281d3011c06988c52011032e6868ff6808f032c4348f55008e14942c191e4808f032c9b680471ff610fc0238ffb060e40142998f55019616442b28051271203a2183c0471ff64fa47918f55031210fc71a40478a4a032c9c49005076a3d5402380cb0b2215949b680e99d2203a480241359fc208041b940e99eaa00cc09a919f1fc23d5409a81a7060e0012065cf550b22159426084d709ce40147fd8135008e0ed44c28e91006613840748dd901961fe4029437386f23e2a065d005076a011c7aa81350a76479480480cb0866119471a83ed080e50cc7fb874d0f9a0dca065d1e50866032a232cfe11d2200cc8028669201a548c104846481d3261426b84e71ff63d542b280e923ca10cc8048e3528ba062479140e99d2240141da84c1234e039407492b31e45138626b8f5509c247948d785839e4606242c144e18aca135c6a285230d7a402404e84e08b23033405f85859ffe160e2198e348acb26141998e851d7d1516162802e8a670efc2158ffe819738d47aa8fe103120d6c8058f2301e64f748028f55014a020c01882050196345c7fd874926ad132606680bf20123ffc9dc8e3480ff01fca8043799fc235140fd820504123eb47e58379201912fe0238051097310fc7fd4283850628721bcd56d06f20af408482e086ef0ed41dd8ffb06ee3fda242c1871ea911ae47592e087070c3c442803e86e70dcc1d88382884b0f54235806283770ddc216857f282606ec212825e8437086c0ab42d1a45a44cc09d942b2431045620a8e810971003616889e9001a11f41128485022a28ac26489d502ce44a443390db02b90036006871514162864241800d0de60b444f4848502ba2754353910f0d8a0adc45484bf13f50036168800d146113864df8485022a28ac168907f0e0e161442d908f13d2275491e84c9979a0b464ea815d0d8e121408a8a2b0c2e0b4415c928724224804495847d14620cfc513863b115a43fa168c48502ba1a9c08a8a2b13aa26fc18082d108fa535451484c91462192c1ab90fb210a0b0403b834d21e607b4a018a2689930454515815d090a1a9c93c42d18dea0d54264417986ae129a08ac11502f211f208ac115146208ae379822a82f3045451889d502f227a415b848505a228a48ba80150bce289c35684e114161b4c79a8a1889c304548568a3085a305e44f481151462275416890ad14150b4615b83430c8a045c27087a882f304549ae8a30822b05e40ae854513d214cc4df92a7090a1a9c43787a10f4a202c45989d503820acc180816d2b3a43e41688115022e51f2299c15d0a8a27a4242928708fa14cc17a908a8a67275451481e30a65151618a800c8a6712140ae86a71026214443685b10b6a439485f90b513f514a640587d10d7a5644350897c84af218c4388256890b41fc517424588620912239cda51b2206346e0405788ae11cc36286a7090a275415b8a19179a120c02b85ef009d121636286451c1a16c427d8fc288e7115c23986af0d5a02c439c8a3688e71bf44ee82b70da6224c510445793ca2bdc50b907f142a115c5088485142627443228e0d0b6211cc4dd959d06022134872879f249e4734464856720c62832239c6451c1a16c4a5e82a91426274436386a70e72283423991cd06de52dc430448588ae284457b8a170c8a41fc50a86f313ca121435e86271c1a) (ReplayFast.packedGroup 6 0x28b466a834d14b64aaca208ec481d70d0c1a681e0819b0334074c01f01be231a066c363019a3a52065d09705ce032a066ce5106ca3d8205ec0bd1dc5030e7f190130dbe4062035c6b90726503c2c7401f86c6007c03591030352043406f8299004202e416a8cf680d70d8c64982a3037a03ac1c7839300d6432c00f829906c60a3415480e905a6000482680c3172654d406640c381864fac72a9327205d03a60b280e881d701ac15181bd0a2a12dc0b282d306c6100c39090cb003e0a64074c0eb01d101ae15181bd0a2a06a406f836300d6086c87d81578d1e2222035c2a306c606f428a801f06ca43ec34786a1227e12ec169839325da01aa065c0cb016104d619582c1243103ae00080cd840600fa065cceb130d00fe79581751d29007e35e829906ca0d8c06580cd0212261400f82d30a9a31dc25a871d007e1a6407541038e3e33da075ccf7048613c200fc01f06ca032c066810905320d8c38e87e701d3405c061c47d19320d344e6401f86ca032c066810905320d8c00f82d30e3a1f9c80b8c93069102860a981511719007e1b180e9019631dc33b81bd06ca1af425a80cd02121c740c08699007e007c4c28299041a432c00082a90d76090c05084f119ed02862ac8721078e0f5405085ad018503a60d480d78a2a03e2066c6bd05c21a8449185530975032e86582990352037c1b28363051a0dfc10d80f905460aa41d292010a2a032c17082dd05c61a5c15e913f04824864169872102ca03346cb80010826367436f80a08197037c0d4821b06ca03e428a836324020e94154837f21960a6414684af041a261406580cd88fa033401589d70c76205c4ee40cd9f0e0d3466c40cb930a0a641b2820d06c600040658c930141032e1b2840481874054825862116e20e42050c0a106820ef205ec2ef1f6102865b18337162901ae7f78d751d1a02c202ec11b023e125407a8700808f011c6bd8660808f3ccc023826c80a710d406b404781a601741b084190282327c4c2804703ca01ac05e8053018610ec2a78531087e028426280cd007e032c10b8157263e32b42b340cd81a6050408680210172054c0a8835516f5030e02e80d3083205040298985008e0d8464f836303ca1564236842f09de028426280c30197014c6f386df02a62f8a060c15302a22e2a05ec0d3028207942ab854d017a261402383630a2a06f406080c3842e0922060c6031c363924015406b80d60d8c34786970d420b5c3ed40bd81a605040f2827f0172008c010810d08c61a5c15c811306b902867fc81771bbd01ae63981771a79017620c898515d9014e6f181772001011e6d081771dad00ce0b994f4800300046a280331c6a030c05e80c11ffe37647e5900b048a4022019cd450cc200046ec80c91ffe10cc805400180a6402c29d80471db603ac74880e7024a03a402e9005008e3b6c00084c51ff601ac7ff900b077e03ac74881250066010c6a2875d22be02847f082cb03f608141048f8b1f5a3f2c80681b50b4610f4121843704d6097a050c0471db6010c0758e910066049402e900500d63ffc1df875d22be00042628ffb0982014c8f28365014a081c0fc837280030174802805300d63ffc80583bf23ca000471a853b008e3b6c0758e9101ce049402184d701421d5c3b087630ffa34bc283819906064ada050c0471db603ac748812501ce014c29d80e9201501ae000804700ba401476d80cb1ff613140758e91019a0d6c070900b00a614ec07381250086135c0358ff701421f543ac80e98206151408240cd80ba40141da8ffb019710ac80540018002402a035c3cd0199000602e900500020efc074400180a6017421f8ffb08663ffc8f2806b011e266c0b29109000241a2035c0d300ba40140238edb098a03ac74881250066010c6a28f231f8e376403581bb00fa0f44065900d0172008c09a87310fa607ac14f83a0826b063c09a41bb80d603ac74880471db603340738125008605cc9e540cd83ea04d40a38062819709540238edb01d63a4407381250066010c1e8900d0b123f2c1b2827704e604d420b8ff480d7011c76d80eb1d2204947fb83f308d5014e02e9005008e3b6c029900b098a3fec065843f00d5032e02e9005008e3b6c2628ffb0a66402a035c0cb00a6130402e80472016119471a90051db613147fd80eb1d2204946a2806b1fc20b2c7c5819303323c8c7fa9425172654d4319823f218621aa035c047019a3b6a029c0cb008e3b6c029806b1c6a0d6c066c19903fd01ae0758d4500d6198480580d317261524aad40538196033402e9005008e3b6c0758e91024a00cc02180531fc2017480280471db603ac74881250a0a1fd43fb87630eb234bc17f9484819b017480280471db603ac74880e7024a0efc1dd83c3076a0ddc7ff8ff7201a3fec00d84991fc2033408c87650eb206ec8e38e7083774fbc6a88407172503360238edb1a8a0bbc0dd8fac8197032c06641ff86c23fd2066c05d200a011c76d80eb1d22039c0928d45234e040c1df83bb07860ed41bb87571ffe3fdc8068ffb0afe1d8c2168d2f03763eb417882ef1fea3f8406b849906b5032e0238edb00ba40142628ffb2016130406580cd1ea9063e10383651f9503360238edb087e38d40c981991e463fd4a1290088197068c02e9005008e3b6c2628ffb201610fc1ad405d80ba032c7aa83070a76))))) (q (q (q (ReplayFast.packedGroup 6 0x19aa158d28725d509b6345805b093a412202dc24926c637f4118952904c222e417385a90ba6016c7f8826d052b00046e9817f1d0d016e12493630462098445c82e71f2a016c13088b926c605cc1188f952a5209ac12482e71bfa16a413f8295054317ac0158c5516024e7457a8c8514a90a5613088b904924d8c6fe82312a520b9c2d48173052a243c289829f8672000214ac261117209249b18dfd046254a417385a90ba600046f6817f1d4909fe056826d00b609fc664405b86aa016a13fd03708fa09cc4ee8a4d190a28fa139c30113be278494489d684db28cc9c985ea84c308c49b1824903720ca419791af06c241a4130826d2afe07c2130c26b04924d8c6fe8dff02e608c47ca9529288a06e4194832f105209cc36d868720d20d848d786f51d7e16341f8844509a20aec297826084e706e483492eb06c216a413786d91d7e100c0a592910b56249444a8289053a03444478a4684df4ba41e285aa84db1bd435e867122c61632135cdfd06ae1c0c87d4261985a0032093c8251f6603bc1954101991604045a2812684bb0b4c08e416b82d6281a12bc8b9049b0b240564245813a158a106d59d13c1081e43286c509f6131a0cdc15b255a044684d885b22760442032c6bd216618cc35e8b2f00ca08cc1ed8109095101963198b2f0496093c0e780a7015201941e440ad937a01044e580ad136e0a2c10340ad815a01044e5819b20fe2724297820d0cf219f463a85691389083683f89c90082272c4de90d9016107e62468012815b081c0fc89c50082272c058820d138202b44e188e5136908360fc89c5041a0ac44dd420d937a01044e591d5016107e683f89c903f221b487293250d4e02c20fcc04103f2272a103d07f139107e68a680410c0e272a0cdc0411396181c0cd89c50082272c83f89c9137a095c40c81071372185c31c8c750d5a439c4e041a38a1615720cdcd7b0336272482e819b1392136c4de89b907ba01044e5819b139202c436081a32416053c2df8ca8834701044e5833f041a189c34f822d16b20a6c8a58681087610e49fd82e70499066e02089cb137a189c0cd89b9131243f44f6833f22621c344e1864108fa1a7c1168b590536452c340843b08724fec126831905cd066e323846907c6543468a87cb06fe518c2d892c91d1e2702056c45d137626f4058910f01b626e2020c9b500821b548ba833f137a41fc1ab8723139226dc036847c808307e423e89bd008226dc1a182b7215a26ec08b848302b605941ba8773033606840d180ad06b20bca020c041138a1c2c10341f9938601044e2870b03f1086e241859683f30d3405882070b6e07e44db4041937a42b44dd86f3043601044dc907f1392443c05840418c4a010210dc9b50daa42b44dd907f26b2272405889b70d4e3242106c4e91369081e4e5820726e2270a103c9b5139602c483f835713921a9c10394d505fa032a103c357235615ba101c54f005d07fe20080a483f30adc112863f03c647448c987a9104e064c2be41f5855219142d8953281cf039c49341bb869a151a0ccc0471c61025e221809680d701f4035418f8d56309a059c6f3016505ce37a8e64826b0b4c297410381a606c2074c3b509b9038e30684d281bf191470640d58dea0a82009c01326c903462a883aa81970da400c836a818737fc63f40bd88f6112a04bc0d504dd00fe0228096803f038c716401986c600fc8ba80bd003e037c899922d019627640618237246211f40f7823913ba0aa401590990031032e01f801f06c603443ca80cb005d03460b28363007e4aac061801f01be06b40f280d1005e2532068c363007e04ec379836505c21a5c08140c3807e007c1b1836501be06b409d81e5000202f483f80c3025e325c09a403fa0fe03440658363046e00fc0748001017a007c1b28299210a33548819037026b3f8c09a82c91d29034601f80e9017a007c1b2836301a20a641628001041a0d2409ac0df1fc63b8c7d8812903f60c243d5875912a6079474a40d1807e000405e812e807f000400f80df06c6079406882990692059401f40d1a0fe037c00f81e5000202f41b2836311720a6484280d1202e04d45b38339158104d61a98a6f067228b2097c9cd136a0cd44ef40eb9d420b247f640cd8bc22932065c363240102f605e8141003e4a0a061c36322ea0a6484e40bd86ca0d8c07580bd046e030c1de829919a9030ea208134817b0a6407580cd003e037c1b28363017a425c0d694e9027641cc35e82a929d6030c06580b11f0232e205ec0eb06ca0d8c7f1800102e603ac0668363025e063c7d880bd03c64ae488b8386831f4bac66a8f8d004e06bc90c931d1dc61e24640412f819a0b240b980eb06c60adc0c781bb025e075c9758cd51f1a009c0d792191dc606643ae8787263904be164812f1f6202f40fd81e328824ae4795853f0ebe1ec41868011222e2bea0ddd175213a3ec40f18af900da17fa0ccc2c9051a14fc4a9900f066e1ee41548d9915fd063e075836506c6063a0b9c0eb06ca0d8c0b9907f000214640c7c20d009a02f20b9c0eb06ca0d8c7f140eb81be0d941b180eb053205cc000818f2882486401080f501720cac7d18f171c5a0c5c13081e0831f0d8c1b280eb053205cc78a8ed282e7335484e823722ea3bfc12e40eb8532033407582c9000103ae17582ed06ca0d8c07588b9046e) (ReplayFast.packedGroup 6 0x35a14ac56b1ee10a2683f828902be0a4e02386b2851341fc0af89851cad083e35386c509f6083c99242838112012213fd2c305c103c607882c3044109f635790bf24b6280a111c6f322aa1a4c2348bf30aee088c1578015079604ac065426f86ba032a136c431012909860608f36831f202c3d0959d298a063a0f4c15323ba4e1a027c2b30d561bb43638117090605b43d181e9009e2102129c52708ce4b52127d43918ad091ea2092f7057500e637e86ff0cf219ec2f28039064104e62d885c1074a04e211ec1f703c108a6285806083730adc1a181b883fb0c6c3d1816c8373120c84888090906538a0d5c1fd1c720e74707417b930a03cc9599510801300249ab4125902a381c092817b02ea3c0a0a4c35106962c2209cc1b9166e04e45a98229169e08f45a181ab169a05248238b5082932d3c35381ab169a05245a98247163e443459b4247835622445a6420f898e21920d5c1ab16a6083c5a18b4f215a2cac11ecb3709f6120c3ff89d6845342b4595420f841e432c5a8420f83562d4c1148357041e2c3a114c1ab19262d4a107c001066e275a0d5c1ab13ae1adc5a8869d166d06ae0d581b9a0fe2d420d5c9d7157a230c42d913b294a2cda0a4d04716a22cdc09ccb4f08a6275a092c45118c9030e092813902920aa46d880c306220fda0a4c2b9024a0aa4339814902720ae40928db1065e19cc705892b0c4e52ec33f8dfd165e190c25980890bb24b3c1e5837c829301f403a81ab12c904e615c8125055204e46d8832f01da458c1548139057204946d8832f0dea052424d41ab80c6103c33741498ce644242d0822882730aa47db82b9024a19cc70586bd0dea0b844b2814b00c604e4144847b09a251ca09cc2b9024a0aa43398db1065e1af437a81390292157c24b91090b4208820a4c125027210f4a5e4139a50e360c09282a91b62194c28582b90ce625947db82e1029604e434a86470b5e08f209cc3e7068904ae188830f00c5049e0dc82ba824b11d409282b9024e0e0c23890d4824f04942378062824b0c4445c81412315030e15c832f235e04e445c406f81b21daa019c01903560d840199037045a030c1b08019028e08d41c2403380020d840d580191a9e00cc06180ad024e3a541668f8d042a01bc09540c3846e497415c847d0472118c6e84033828e00640d5836101860c3c0de83af058a353c052853b05fa01bc0a48ddd0492276c06382d903a63a5409292e70fee1454809820f048e3b8c0ee8f2b277e4aa40194247822e1412107c9e113ba1e744eb4125826204948098ee30a224922037c66100de11f42208dd08187353c061866100de11f46e8820f0881030e18e82491bfa511423e92eb01863742116d05704f904b60968d6483a31234380408b828e022a0e7c40702ad06e600c806a82ff3a6c6f0817f000105ce2a790d4825708dc24f408b862605cc03a8215245a04ac00c86f10dca14ac04580aa82e70004107922d042a01d41b0944511de0064a9a93f50cc214ac118822d02e504ae107836100321b94842812b279200040b9cdd114a505266fe9533093252f2095c361003208541078282825308b412785f90639045661f8f83059a3f7a046ce7d1cee096c6f940878712149c25e406b810e012406c82310dea0234a6c832f0d1e1a5c3ed812901560094035807d0256074408a412b80fa08c419794a10c5a04561cb815680d7012406c8129015600940438231011a0cbc34b94d90dea1a3c3ed907f065a0d84989806b2942528c3168157268e49ec729406b81b202ac01286a10d1e0754095806b037a0452095d3ef02ad04a60438231011a0cbc34b94d90dea1a3c3ed86a127060122046c04901b208c49fa808d00f2073ca569103009254d4043804901120fec8f6408d8092036411893f5011a54d40438c83117204a401380fb0a1a0752094d2b3009102360a38361042a4804189408780920364118808706c2421490085c727e9021e02480d9046204a461c93f5010e0cbc9a7808d0d6504a60a4804901b208c437a8129228a536419793c925d6023434786970b7a395c056847d0002029481382c91fdd04a606580492a6a0524a56812b2ae60364046946b06aa4baca2081288257085c1294129911e00ac7768fb905de3faa075c1b9048d016e03a849e809309841b7936304623e54a94826b04c2016c34b832f01d622e4095928704920ac44c281731bfa266c052841b00921b6c13791231bd63bcc7de8e4b204a00c4094825b0cbe297c1c08a6680930b1436c85d3009204a489190bd0f5e1e6c13682931f7909b60288d911c9a16e44a14173a24600aa024cef51fce0122095c26101d622e44c28249039e08c402d8697065e3e540b9928705620dbc4cd8fed094a14bc0de83af014a374c7d18ed31c5a3fa4018812b0cbd03ae118805b0d2e0cbc13082cb000208c402d8697065e41a4130836f133654a47ca8dff1bfa09b42278ffd01a22e4c07580ac84db08c402d8697065e09841b7824926c60b9c834899b014a09b4000829504d654a47ca8dfd04fe09bc6a6904905c61084201427f84924d8c17382312a523e540b982a104fe37840bf8e9a85c7154ca4f910903aa42ac20142958492085ca4f849e84db374c7d1829503031e5c716405b84da016c130823126c609240c082cba2060dba0c0d313065e06040ea868f00f2)) (q (ReplayFast.packedGroup 6 0xad416286ab07121bcc05082990252198439a40a189be0c7423e940506321b1479a403d858a00f41628593014200741b386ab23f2075c296847d03c604ba050c6ab0c2e028490394f281430b1401ec301025d007618b85b7007a18e418d801d015a0c04371403d862e16dc35580ad003b1c2c18d8389190a4dca00bc03d014202c423e835313ba1abc00e83ed02da057413e885b0dce44ec5268357210a50140a78017144105b61a9816d08f9007601e8a03014202c401e83532642216c00e832c82db102493c8a4c814300f44ee803d08fa480419f9211149a26ac43690e510e245a449582310dea0d4c51b948b18b628fc1d38a02807b066414f803d053a09ac050819903420a34123853102be05b40b8924a848f012403593c906de53648d7858c8343185c0ae81a50342000419c80b11256311c356920510c6219440d87370a8624ac623828d0cb611542bd8bdd038242920d0c34d0d3a552c35786ad0ad9066614e826b01420d3401e82310dea0bbc4d5887110e645a439b82f112560d14a4582ff03320574ac983a70681066601e82f129b2053c16280a104d60d3414e82ef135621cc3ba886f22e21e94366835b06c60a44147863b051a0bcc1238531033205b43418117267213342e881a1076a096c3a182f8848f536402493c9048e1632178c0a104d60d3414e82ef135621cc3ba886f0f4a00f414680b105660bc4179819900924f240cfc1011d0a16320bdc10102f639120ccc34d0a62057c0b6811721be096c0d0819f029e0662179c06b035214c40af811f249605b2178c15d005e01ac89b429d84d602841a6803d051a1024908835702ba00bc03581a51ead028601e80a108124844134c3570393107c017872081430bcc5b2869d167900f6135803d014209a417981c916c909a60a882250c76059c42b912905de219c7e440a186562ecc34e8b8c807b0a3413482db05e2028442d920500790286134829d02ba069413582db162a0d343b890ad02da028483a431f83be0e1a178c29f04d10a76134829d053f0a7c058429d992609ac13482db162a246448a8291051e195c16290ad02da01840b881171dd60a741b08ed3026e348c1868ef50f561ebc62e87831b263b1495f8ee525d23ae214ec29d23be2e32134c26b0c760cac1798225068e05440b387bb0eea09a40ae81a520ea0bc2134c22502ce1edc3d282b7068e09a412d90df05e109a611281670f721e4c1a3826903c60bfc9a687b502d90bc6856816c84d70bc4146839d063e1024908835702ba00bc058908504d6069492d8339029e37221ceca6d05e2078419b8f270d210b6e19b8000807b2e8431690670d76074c92f907b04660b6c223803c87270d7c052432da0a24b1c526431f956a0bc42618a6c82f31af404d416d942605b42f581790001089e16180a482f30cb419b8339170602c4908839282db05b4ad0815c82db05b41ce8a8a82db0cb40b6885b211e0c7c5c1905124562ffc20f8179083e14ec01783570e4105b6196822717060d1c0b688490161089e196822724b602c2113c22706590e761ce8355073a195419686e12402159c058861f2392216c89d908d17c50e765c1839d17fe1bcc351856716620cb430f8337103a1b221cec85f06590e4e5ff869d17c50b0e00a8c92844f48144958bee82db0cb419b920525462fbc92f8566827b46bc198914681d304f40b680e9207108360578fae831f083452641498aea033452683090c361ab42948c9a81172c240a68b7906a20b0c0458ca316dd022e5ba808b074a05240a68b7905861a9c11383870b9a552c5b94149829a05245bc408b8c5a2b0c35c808b031e21bc1c9408b9586022c1614393829a45945bc4227aaae0e9481d81e083eb1ae40c7414d844e07d45b686270299089e5848b7316ea0b0c0fa8b6d215a159c1139349070d07d61618b75215a159c5b581f5041e2dca0facb75215a159c1618b6b03ea02d2045c33913c5017e79b8ef30326392a019c08b0065001602f82c91aa61404002414b828a10a2031c3d70296018a1c8c9850d610e3e9c18190849f41fc1274273a0fe09ca097d07f025d0bee83f82fa871341fc61b415fa0fe057a1c2d07f0a390e0e83f92d686fb41fc22f4379a0fe356a1bbd07f10690dce83f89b086d741fc5774369a0fe413209ad07f02690d9e83f8bb486cb41fca6e4363a0fe26421add07f13290d4e83f8a4a868b41fc6224341a0fe2f6a196d07f17f90cae83f8bb0865341fc6174321a0fe301a18ed07f14450c6e83f89de863341fc50a4317a0fe2902189d07f14090c4683f8a46861f41fc57f4309a0fe293a183d07f17310c0e83f8bea85ff41fc62742f3a0fe2d8a178d07f15650bbe83f8c5885db41fc5fc42eba0fe2aba173d07f18ad0b8e83f8bac85b341fc60b42cda0fe2f5a161d07f16ed0ac683f8a38832341fc29740c7818e468a0c5c2c1005905b61e083c32051043e0c5893d021e05b4a02817082db352c0c886610b0e062c08787e7058a24f44c287b3045a3d5c7948e93117e1d743a793c0821f064449e82b11a960644330810f05320c72087cd4b0322198449e89850f66043c83f847d206e02b446b823925ae04bc72a816d2336204a0c5cff31e42062c7a842b1a80a05c4090936d148a00847318366855f05046e292832a510a862388886822b04542a540d78a2e) (ReplayFast.packedGroup 6 0x5ae16382010389058614c8149802a0d7206bc01901ae06dc1998167130a359206bc1490002006406b815f0529035e00c814901ae0aea0a4c78b06be00640a48ebf04820b740178e85003216320a4c78b002a00640a48539130a16320a4c16500321e2c641814900023dc407686f5130a163409a8163081a09b20a4c0011ee203b40b286f5064a26142c68077026a12bc2588423099e112209cc35f003204e477b8985029104e61af81391ba600647a581671c5a06240b08f1682cf09dc9e4416186be00640a481391d0a374a09cc35f1a6a00647a5813902923fbc2928ba91fda10cc71681891e2e109c2188161064e07743328cdf04bd058600c835f17523fbc7a58fed1a6a10cc71681891e2e10c40a484a30cce337c0ee41499da63d2c3cc81870f163c5a09cc35f00323d2c06281490272069a0a4c95d130a3e4a09cc77b0e964efc04f8f1701061e2c716412f828a03e2094c50f1cd501b60368e1e821f043ca2f836c8227034c90c8107804202e206dc1951de502367d3808d059238a47cf825b1f8103361648e9b18a902ee6698750816b32dc2198cb2816308744ac84790152018c2b140a3819600cc1b640a184e24344989835c80e322e4056406d9c8614f4720403d807a115a025c6170c2a0ac2003ca4d009628ec00080070c660c24036847d143a07041bd406d93c21b1c01f82b7009628ec000800707da033418486a70c2e228431d81490a4e43a43a2834f25922894006828f0522122428185011a25012e18486a70c2e028401f403d807a012c526806d149201c4000800724be00f402584c105ca29340368a490146003427d83090c2e03341a740a3807a01b40258a49149a01c4000800709820b9492f8527029228ea038c07100db0aa4ab8806c8143555c23e89e1050e0adc92f80072ac101c6025803d14922934184803f015a0e0ca1d886100e2033431681f513c101c601e804b061200fc056943b10c2202c0c7406d807a012c26085390609015e3198f95165e029c02b40658c662cbc14b802c80af00b40848492809700fc025828b0ae5007600e835280970e2401ec0570096019400689dd007a0002032c04b00ae0c6c4ee820f13a5015e01f80710096015c0b2806d056e0d0c08b847d00ca0054510815b014101b601f804b056e0d0c08b805700e211f430b86a703fa5584056803d01620032032c61709820184649800d00ca1a9c27d956100da3b72038c057022e00fc1a182b70982012c0308359192600340b2806503fa13ec05681711db901962608a2102b613ac0368ea880af045c01f83430982012c030805706b20d4c649800d09f63b7443483651e49015e01f847d044a0d0c15b8056809700fc025831106360adc1a1822b08fa089402bc31d06ca438c42c404b898200fc377804b08fa01941a186d3022e015c2f58a1f0d4e06e2032c04b08fa08ac015405786b2324c01f805700da3b8a025c065009601c2050c22502ce1ed43db87a502c22a6a038c065001a00fc1a382250056287c0ad821b0f6a096c1134065807e14ec260816500ca015c19a806d015a088c0c8805920921a9421f84211ddd01b619a8171015901961a38a1f00da00aa02cc1910d6500fe02c89ef00ca27d4038845713ce00fc00684df020e094c045407180b227bc03289f513e2258426f406580b227bc01f800d03ce14d48568267139a115c059914880b3016426f89f1007e00344fa80db13c6187c1168f7a80b300fc025c2a1001900fe4f884df007e012c2d880b513cd012e02c808b009645544f74059807e016426f910d13cd00fe01f811313e9012e4f3806513e200fc4fa84df0c2e016429d932510c6012c1078456809720648b486570ca21c5429b81df070e1b0c025406593e200fc4fa86570a76137c1f189e713c601c422a81f708ae309418f405989be1a9c4f8403f93e2137c01f89e3249e216c82885a4807f27c42d28065015a21b4872886f101600fc02c406590da439426f925f0a1101664f5880f0b62016201fd20509bd00f61618007007a02b4293822900c9001e01f80a10d4e4c9450789e110c2202c3d289f5056e08b405186c710b6423c0b5803d000e11f41748838800f1a9c992886110160de405686bd04aa0a64aab8a3b019a4b243a28a5926be0dec4be852906fe0e04052848105fa13e40e080070d361a5c25d82d706de287405d93fb036237142aa8c28807f00fc05086a706f200f405689cd139e04e4094835908fa18ec112816f13a504a66499405001a1d5422b403f807a02b401f8c93280a003422b806102e2045c27d8edd06860d3411e89e2807f00f4056803f001a02c4089d0ad08ad02c6260811700c205c48f8403f86b211f401e80ad0a6a4d24113822902ca0aec3c090ad2572115c08b88771fce3abc76284fd09fe4f2401f8da481430e2432886f3007a02b405081d30d7618b45cb838d07d6111c24340a1807a0e2418d831309be02b415880a10d2e044c058880324de0c72058c5c106361b1c1bc803d015a064429440a185f61b1c37786bd03a20c640dc831c807b028419a803d070e02c487b836681631aac058808b0daa1bcc32b86a30226077c00684572642081c4f340b18daa195c0fb811303be003422b90bf09f6115486340a1807a0c5c26f80a1067e0df41b38359063611f40f682250f6e0d940b340a189be))) (q (q (ReplayFast.packedGroup 6 0x324c1ac8a93066e06ec9a48c0e80e3003c59d8409183201c48b2801f10da4e446044071801e2f1430f840918322cec22c85ea80a30ea42d74043a15a003c0218ae1143e0ce459d8c1922ca43bc01d404380861234007868b05ea0ae494386bf0dae303c5498c190bd64a34457892b1811010e5c58043008b003c19b8a1e808700ec42d908f143e2e2c00786c9167500ee00791cd2546302400f8bc4806f2b8419c8a1e8017002c1b740358dea132a00fc01f006e497c837880f042e00ec03d85db0c9a1b8401a403ba0de072c8a0880f042e0e543158d57084a0dc40538ed0806f203c8378217006e176c32686e102ca497c407906f042e00dc2ed864d003e45043708369007a00bc0608f20806f497c1ca880f20de18ac03d83d51da208fc08687ef01de0cbc01ac369000100b683781cd072a18ac35c87bd00fe182c15e849101ee03f200fd25f003e1234837880f042e0e5435c802d097600d434b86d90bb601ec3f7906c806b0e5424686b9005a12ec16a86f5101e23cc06a822124ee01ec15f80b70b3a11da016c6f5091a41bc40786b91ad21b6406a8221057e193423b401f901e41bc35c8395232a497c00f84f906d217ac2d8800f04f600aa00fc48d0976007c37986d701e1007e4ed8165005e0982007c01f005a0b9ca02800e805b007c8f58351015e405200fc311000a0cfc00f832905b2003c0a981a5005a0b8c1aa835705d60b9c2ef88070eea36040ce82cd006a02bc01780a505ea1e046b1403585ce47ac00781f921020dcc642402d86220b648f5800f03b642b4173401f801e17ac00f824f0a62049c285800e803f42b4007d1eb003e0b9c0078015883e4d6a007c00f06520b8c00a85ea803f0b64188801f05d60d44176831102a60c8c1719287061e013c2f5401f86a20b6447682ec802b00ac15b82ed05b20d0c2418ccd02b61072007c02b05da324c19f840926920b8c84082d90436078c1ac82ea8017001406540099c560b242cf4005801200d400a80050f160e6c01080911f52048437a832f048606cc13c84d4800b00d400480150032001414c800f00160d7404d92f704764aea005c019000204e406b8009053200541af800b130a0d7412b8e6a8017000409c8299001603fc16480d7002a0d7c038835c8017002400f800b130a3a7a00fc139001200d467681fb130a39e2005c005031202fc09c81330032035c004800f0532002c72f8ea301e605240ee88691a2e130474b83b5003e069c3eb877e803f0c9c1328ea1084e19942188cdf07f1003e67e818911de3372002c1390032387c0998051001200d410980d700020a6415382411b5a36449758e2303f6003c71f8ce31c8626146fb82c9000a31a2007c139006a0a649758e2303f609046c880191b5a0aa470f813301ae00040058df70592014463483b7076239349748e3c80172614004c0350426035c09c800106be006414c82a70482090c01681f1001e063401b8097001236b42398d2d25d6082401880430c46367c00f80e70252002c71f803b1c860f0c185403b828a2492005c03120f21e343a6800a806f323c3c58cf2801300b4007818d00320a9c14c81f1006a090c12081390c46035c000835f012e36b46b2847325d6367c00f81fb01ce04a402280951c8638fc0fd803100860ed42628211235a0022007c019054e0a640f8802d006a090c12081390c46084c06b800106be33f401d8dc1012e00c46d68d651c3e020c04f874d0f921d6c3b389531cd600dc7bb80451eda024c08c800f012a3d8c1da8749073e07ec2c9820b1e7d025621e80ed04860fd2049ccfd23ee10f4128404587ae04ba01bc043041233843098f6902963db2016c0191d6e00d41208da5018a00c4662823b04860aa415382990272188c06b8001002a07c404b80511c0a020c04f874d0ea21d2c3e2877b034e14ec01681b51d8a07ec8d683af01f20d7418a80371ca205141178431008900b6000813901ae006401a8243198a0a9c14c81f1012e35941208da51d6e03147028083013e1d343ad80a1012a024c01683e90e11028607280ed23723942049c0190272188c75b80d7006a09046d280c504863314153829903e2025c7028083013e1d2c3bd81a70ea21f143a680510062000400a8093235a0ebc07c835d062a00dc7288145086208ba04ac0190272188c75b80d7006a09046d280c504863314153829903e2025c7028083013e1d2c3bd81a70a761d346b2805100620aa400a8023012a024c8d683af087a10c46b6827509564262049c20903f63bd413a8ec4808b0ebc662842b08fe3b9c1d683b11dc900ee67688cc806b035c09c800106be006415182a902c20c5445d803b00a201140498133017e00d4050824d1ce502864c2818d1d7100d60008035058e080419d87c10f5a1e148d6830d02d6071c95f83af0b8a06bc2ba85dd2aea3efa049c0011c420b1c19d87c10f0a05ac95f81af2aea388a022c0011e760b1c19d87c10f0a05ac95f81af2aea3cfa01dc16104620d7c45d831505520a9c14c80d70272000400a80190f1602e40b3832f014200ec0108081012643cc02280e9058e02b2074cf3b018a370a022cd4102da05bc79d8f071b863de401880450266061c75c8f910e7a10ccaa08d6b0236139ca7580e882df0b1c19d87c10f861e143a792bf013e371a0b6c74b0f7e027c19d82c71b85) (ReplayFast.packedGroup 6 0x421487d8b21011e007600a80a3019600640364017802a005c01a847c802f095402580ad04621bd400b80570116042406480e700ce0644641934527f64bacabf808c802f08c412a9037001a1bd4000801d0196002c002806b226648b40528017003e01146e280d9118e01dc218807e80ef029402580ad04621bd403b8633218601cc0668e4e80ef54d47be8455139e0c4c3898a06808b002c0658005245a007c0528017226608c481b804b015a09247ca936325d603540208273185606046f0401f80961bd4330899b0959007612a804b0dea55fc00e8661224e08e4a229313000a127a00ec04b2afe556c155823104aa40dc03680050726005c00e80450dc23e54218801f209101b609e88dc803b0bf400680ad0d5601b418d8309003a2e747d085b109f64a4c18c406d815a1aac03689e109e631d2036c0ad0d560bf431d800d0566535403684f91bae52043189293148501b636382fd05ee01b41c9825b238a436a032c0ad011a11f2025d28729b24424118885d000a24ac02588b91176002c0a880ed19060cf44cd807700ca03a46fe81350892031470d404ba9b24424118885d000a0b1418a8361235e0004025816300ca0204141808f011202d409a8473207a02ec04f404b846221741b080c3250e0e4c00b94d9235e0bf400a833f057224ac35e86f501da03ec3388c7b0d7e070441b80b11476012c7bd82b08163000414a8ebf0cc2163416980b1071d01ee064800b0b8e049a034c1ff1c5900a60a2810900ae44cc91680b70052048c16e82e103a61a6c09880690e2100a605b81450212015c597922d03d644cc073807b1bfa183411981d30fbe03dc070891d0256124c17080291e1a1a5c08880df027e1762088c35d0692086412c8377066e078207bc10901af37f406b40b78212050409990d501e5028602b8109016e002c050811101ee09120a8c06b0015053e6fe8249190e4e320a2c1650289053680b81971c9505160a2800080d301a4137414b8d460d720a2c14b028a0534156414b8296051479b814d82a2054c1c283391589052e0a2814982be395c16a8292828b00fc05682b5009e05143578335029215840cd8a4c82932884512834b0509051601e81450a6e0e220a2c03f02ca0d9479b40b188f614e2007c0b1001d033632b80cc82871cbc00741398446003a061c0c3001d04ce157800e826306fc007412f84ba003a094d5a1001d048627a800e81bf037c007411d925e003a08cc143001d04460ac800e82130aa4007406780ce003a083d56b001d037606e800e820b0ffc00740ff8cb2003a07ec65729d503e608e800e81ef3e1400740f39b62003a078c65705bd03be705800e81d7195c50d40e9a126003a073cb11001d0396a99800e8027004c00740d7a976003a06ac65728b10326459800e818b195c92040c187b2003a05fd539001d02f61e9800e816f1ce400740af89ee003a053c801001d0286152800e812f20bc00740958bce003a049c65726e9024634f800e81171a4c0074087a8c6003a041c65725d1007e32b801e80ff195c30e407b908e003a039c6570bb501c6324800e80d3191400740638c86003a02bc627001d011632b847e80870a6c00740418cae177201dc2bf031500e608f812100e6041a01bc6ef00d100ae2478086803f034443c401b843a018a009c6250eed003e009801f003601c442d913b006e29243428bfb001e054c6c0825317b1003e01b801b003e004c038885b2276003c524815310ca1dbc39b88610f42218c40d898f131630c40d2917d1b020f7c290851f030606142a083bf0192118401d83e10cf21a0c24581310fd225d43ad872b106204140e182ce8027004c1ab8b47002600ac00d800f0bd64ab442d913b06ae00dc9c39405142100ae00d800f002617ac956885b22760d5c204841f006e054c28f84810d160722009c01b006e003c021815300f600e4020802b00ae011442d86ad227607a428f8b8109021c54009407b806e010c00d801f00e22ebc42d913b211e2ae40aa402b8082015c42d913b003600dc00781f712c642bc5c08481002714dc009802a80af006c37f800e807300dc0ad801b0072003a021c01b006e003c4f7815b0073044401c4041801e186c30f80430299006e020800f00360cdc18a804fa15a00f2020c00f00360cdc02b401b803601ec02089ee805700ac0f0838716ba17ac01b800f221e162c022404186ae08dc2f586f3006e484402084cb210a00ac23e814f069a01fc0278a3d2a3a284203fc02b069a164c0f181f3041901ee00d8057803e292200dc07b001e0ce400f801b16021024134401b84621bd401b8153003e003c35e92110572536449592012212310c00294ab240a2f6442d806500ae42947ca913b0922042407586610d0a006c9c180bd17f501ee01b801f175e01ec42d913b0d0a2d7203dc00f240a011485f86a70bd5007e03d802b006e003c8b2886d21fa43945009205003e28d203dc02b0d9a0d4401b9269001d01c600791cd254600ea022cb9f003e022a021c01f173d00ee5ec801f188500de59d80711806010c01b8be10bd613ec60c85391f4245240b88ae0806f17ac007807118061a9c0218be1167600dc01d88611016216c847897315c2484467c8b8b0f4a14b40eb8a9a806f003c0228b8b083e0d5c253803680e3287c0388b8b16760fbc0218be1001e)) (q (ReplayFast.packedGroup 6 0x3df432d8010801300040028003002a0514004871b06c20d6400c86f301a605f433087df035a0b740bf858101f900460018001002a0514002802b02ca00941f180090e321c6c00c922d22660d84379844909b2010403980f10c56014406790c28013005400b4005800200540a286bd0006001400a8164800b02cc00440018016005c00180010016051435e922d2266013448e92b905a2139c63785228003000c00581650002051400c800906ba0014aa48026800b002c0b280050006002c0a2836105c21a6c0a540098196007467b40058002000c0058145003226146e2817d03ca33dc070835d0012552407540038066001401786bd0062069401a8cfd0022059409a82b90a720fb42608003091a133c61084af016100d6379801502ca0042002c00b000900ce005903d1e3605a477040318016007a016c0471c01009e00c922d226603540208a651dd200240ba819309da37146fb402583220a4a00fc01f03222f348fe401f804a42b40ae802704c60c1c181801f0641009e85681450d4e0b6c5c38b7d0d0a201c4329325027100960ae836b004a2e6c2298b86804b057416d836a80230ccc4c2812d000d002653281771bc1001e004803d215a009c003801100160a2c01f401193a60044005803e8023001c0088a20800f001c0278015000f001c0128a4300c6042404a8a3b01ca16c484181c1017e029a012c0070212002c0a28143001600fc2c98a4d0d4e28943748a3b186a186ca53800700ae287423e89e1006e464c15b851b0899001e012800b028a00fc85680070ae605148568007007e0a2c856802780160e22012c00b007900160b28004803f056c24186c5056e15e408b834306ea1e8c3f6821e802f0594006400f802a02bc64986f302ca051401e800d0d7a0b4c38c8571052500360028019001a0d840a8800d003e00140158144801b007c6bf8985001a003c3308d8c801f053479b400da02e00346498005003e3cdc00b800f0299005e00b803e803f3cdc06d90170002017c00283611fde001400c80a5003e04dc45a8f37040a0094018808502ee031c1df83b5206a40fa012cd7f0cc237aa00fc005001a0e64822400f822608d4007401786960ba2002cd7f001a0aec0028411001a142c924400583b2005c002800d01a2068a00bc00525160032002c661003e051400b893d000a012200bc017001a49241fe4017803e05142178017004a009c1aa8038804f003406883ce804b4abc49e401f801a007c012855b0cc2366c01e82b9004e24f402985fd065d009e00f86611b3600f49438038804b007c35e809b079d007e205800d02f20272006c00d003e00944c28b60801b002c00f8027004a2614824803d001a051435e8191091a12ec2038af0804f002c0a286bd003e35fc04d4025803e48b400c913302760e8c024801f1afe04ec168922d2266051401283a30032261408f811b004e03d494c81ef00560a04778847d06923822015c3610099009635e805c804306446bd401f9afe102c0058145003e4354a35810b028e0b8489f8157080e064200fc40b0042007c0be805e803f002c0a2840b245a44cc00f83610032223c01582e105ba1a5c01294e901a603ac0168058805710546e282e105ba009604181568043102c00f8361226648b400581450042009420a8dc504fe00f2012c40b0032002c0778023812200a2010c40b0032035a00fc40b0356032c00ec0d32ab5005e302860f046a038c222400fa8820cc490c400b8012012c007802f001608c401a8005054e08e400e400f801600d40028019021e1baa005c04b00121bd4005802f00d60124330819e8017002437a800b00d60124330800f013a05ea007c10125ee1632005c1290012002c0258231001e2094165400f82be3b845c9820301b254d49fa863320b2020c70d400b801614c40af804b04621bd4197868f0d2e55046b287db1cad002e0af804b04621bd4330843301d237fc0059313029e386a005c035011e002a004c035003e001401080090017527c01140098016008400f8005009608c437a800901d237fc1249363293e058c0ea814f01da172c03c803525d6001400740098016008400f8005006a005c0258231001201d403c80ab18721fbc9758215042e0474007c36f000a00d423e804b015a01ac0b98001019a01a2004c01f00160084002804b0462527c641800f0c66092c0ea8009282a0dc2004c035293e07ac0058c831d0a007c002847d009602b4012806b001238ca012c04b003e001400b80350016320c169806c801f02aca9a95828017008400f8005006a005c0258231065e4c4c34782c10076008c012802b001602acabf807680170b04350868f009608c431984770152092c97683e50716138c2ce8bcb0796024c0d4807b00160b4c007402b80ea01e4055810d00550096118832f05824c4c01a804b0092127c12482d300f25114975810d00c9008e02586f50cc2016c05c4021803e001401a8017009608c437a802500460084022832f006619840248f95093e4d8c169807d00f20e5c0868922806700d40228021000a0054025806700ee00cc8a38d6480ef08c4197803500961bd403b82d302a101de34b868f00da17241c8406d815a0194975811480cf37fc04c40458042008c002847d009602b4141808f01120b4c24f824900f25114975810d0119007e00b804b0462) (q (ReplayFast.packedGroup 3 0x51434d8011000a000c00080431f2a048c170401180060cca004c00b0289001600081090c1e181430680030016051400280bd1e361ecc07c801f01ba39640c88125010e02a400d4005828a35bc3028001000a04840de40058c1a183c00080228007000c002815f00190016001800d000204bc0059133000648b40a084bf003200340818985000233dc07980c1000a04140c8400580020d740388119012e03fc02a86628007261414940018002002c0b2400180020a240058016800300140008015028a000c015836102ca00948568061001243540a08e57039e0b82004c001002a00140018165003202940a2802b0012) (ReplayFast.packedGroup 2 0xe002c0b2800100060014050800d000a53640008003001e14c40af854f2572041c1ae802c800b000c0a4800c8007000c0088001001253640144003800600440008057000a01c402180e7002601ba001c0150006008200ac6f50022000401440038dea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31889 : (runProg 6 (evenMask 217) (s31889,get4 s31889 0) p31889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h64 h78 h79 h86 h91 h94 h96 h103 h106 h109 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31889 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R (R Z7759 u46 46) u94 94),(R u1 Z5 1)⟩,⟨(R u4 Z984 4),(R Z4845 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1954,Z5816,Z1954,Z1954⟩,⟨(R u117 Z2743 117),(R Z6913 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z175,(R Z3996 u78 78),Z175,Z175⟩,⟨Z1176,Z5233,Z1176,Z1176⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨(R u57 Z2926 57),(R Z7118 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z461,(R (R Z4360 u91 91) u124 124),Z461,Z461⟩,⟨Z1398,Z5414,Z1398,Z1398⟩,⟨Z2259,Z6358,Z2259,Z2259⟩,⟨(R Z3183 u46 46),(R Z7303 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z674 u46 46),Z4702,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1724,Z5555,Z1724,Z1724⟩,⟨Z2599,(R (R Z6709 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3488,Z7513,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3786,Z7810,(R u65 Z28 65)⟩,⟨Z1023,(R (R (R Z4880 u78 78) u109 109) u124 124),Z1023,Z1023⟩,⟨Z1975,Z5838,Z1975,Z1975⟩,⟨(R u117 Z2780 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z250,(R Z4047 u78 78),Z250,Z250⟩,⟨(R u96 Z1217 96),Z5299,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2173 106),Z6140,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2944 121),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4482 u109 109),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1472,(R Z5450 u91 91),Z1472,Z1472⟩,⟨(R (R Z2319 u46 46) u47 47),Z6486,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R Z3260 u128 128),(R (R Z7359 u47 47) u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4772 u78 78),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R Z1790 u39 39),(R Z5574 u124 124),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2647,(R Z6760 u46 46),Z2647,Z2647⟩,⟨Z3566,Z7586,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3835,(R (R Z7842 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1114 86),(R Z4896 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u103 Z2022 103),Z5858,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2821 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4254 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R Z5326 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,(R (R Z6229 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u57 Z3000 57),(R Z7223 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4613,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1564,(R (R Z5487 u91 91) u109 109),Z1564,Z1564⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6562 u94 94),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3353,Z7428,Z3353,Z3353⟩⟩,⟨⟨Z864,(R Z4793 u78 78),Z864,Z864⟩,⟨(R u4 Z1837 4),Z5678,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2677,(R (R Z6792 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3601,(R Z7639 u46 46),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1146,(R Z5213 u91 91),Z1146,Z1146⟩,⟨(R Z2053 u39 39),Z5966,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2882,Z7071,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z378 68),(R Z4314 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1337 u94 94),(R Z5393 u109 109),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2228,Z6298,Z2228,Z2228⟩,⟨(R Z3073 u64 64),(R Z7262 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4664 u124 124),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1638 96),(R Z5505 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2505 u128 128),(R Z6658 u46 46),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3420,(R (R Z7467 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨Z932,(R (R Z4812 u78 78) u91 91),Z932,Z932⟩,⟨(R u53 Z1891 53),(R Z5792 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2722 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3674,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R (R Z4868 u78 78) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1962,(R Z5824 u109 109),Z1962,Z1962⟩,⟨(R u117 Z2748 117),Z6919,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4023 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1180,Z5281,Z1180,Z1180⟩,⟨(R u57 Z2100 57),(R Z6086 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2931 121),(R Z7128 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4385,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1415 u32 32),(R Z5419 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2268 u42 42),Z6394,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3209 u94 94),Z7323,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u15 Z707 15),Z4715,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u106 Z1743 106),(R Z5561 u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2607,Z6718,Z2607,Z2607⟩,⟨Z3495,(R (R Z7527 u46 46) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3797,Z7818,(R u65 Z32 65)⟩,⟨(R u53 Z1041 53),(R Z4884 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2007 103),(R Z5844 u124 124),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2784 117),(R Z6988 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u86 Z270 86),Z4198,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z5304 u124 124),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R u106 Z2177 106),(R Z6158 u47 47),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2948 57),Z7179,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4498,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1495 u94 94),(R (R Z5473 u91 91) u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u106 Z2386 106),Z6498,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3319,(R Z7367 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R u96 Z803 96),(R Z4778 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u103 Z1803 103),Z5580,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2661,(R Z6769 u94 94),Z2661,Z2661⟩,⟨Z3579,(R (R Z7594 u47 47) u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3854,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z4900 u78 78),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u103 Z2026 103),(R Z5863 u124 124),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2836 117),(R Z7034 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4282 u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1300,Z5335,Z1300,Z1300⟩,⟨(R Z2212 u47 47),Z6250,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3010 57),(R (R Z7237 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4619,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1568,(R Z5492 u91 91),Z1568,Z1568⟩,⟨Z2484,(R Z6590 u47 47),Z2484,Z2484⟩,⟨Z3372,(R Z7441 u47 47),Z3372,Z3372⟩⟩,⟨⟨(R u86 Z895 86),(R Z4797 u78 78),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1853 68),(R Z5686 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2684,Z6820,Z2684,Z2684⟩,⟨Z3620,(R (R Z7649 u47 47) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3880,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1155,(R Z5217 u91 91),Z1155,Z1155⟩,⟨(R u103 Z2059 103),Z5986,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2904,Z7080,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4338 u91 91) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1343,Z5399,Z1343,Z1343⟩,⟨Z2234,Z6314,Z2234,Z2234⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7282 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4681 u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5523,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6670 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3428,(R (R Z7478 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z956,(R Z4819 u78 78),Z956,Z956⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5799 u124 124),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2728 53),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3691,(R (R Z7726 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R (R Z7786 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R Z4872 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1966,(R Z5830 u109 109),Z1966,Z1966⟩,⟨(R u117 Z2752 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4036 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1192,(R Z5286 u109 109),Z1192,Z1192⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6102,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2935 121),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z499 15),Z4398,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u96 Z1432 96),(R Z5426 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2273,Z6418,Z2273,Z2273⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7342 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4721 u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1750,(R Z5565 u109 109),Z1750,Z1750⟩,⟨Z2611,(R (R Z6730 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3539,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3823,(R (R Z7826 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4888 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u103 Z2011 103),Z5849,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z6997 u46 46) u94 94),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4222 u109 109),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1235,Z5309,Z1235,Z1235⟩,⟨(R u106 Z2181 106),Z6182,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2955 57),Z7193,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4507,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1499,(R (R Z5478 u91 91) u124 124),Z1499,Z1499⟩,⟨(R u103 Z2432 103),Z6526,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3327,(R (R Z7391 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z814 1),(R Z4782 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),(R Z5584 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,Z6777,Z2666,Z2666⟩,⟨Z3586,(R (R Z7604 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3861,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5193 u91 91),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2030,Z5868,Z2030,Z2030⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7052 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4296,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1312,Z5354,Z1312,Z1312⟩,⟨Z2217,Z6273,Z2217,Z2217⟩,⟨(R u57 Z3014 57),(R Z7245 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4635 u109 109),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u15 Z1572 15),(R Z5497 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2491,Z6602,Z2491,Z2491⟩,⟨Z3378,(R (R Z7450 u47 47) u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u86 Z903 86),(R (R Z4804 u78 78) u91 91),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1860 68),Z5700,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2704,(R Z6835 u46 46),Z2704,Z2704⟩,⟨Z3641,(R (R Z7672 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3884,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1160,(R Z5221 u91 91),Z1160,Z1160⟩,⟨(R u103 Z2064 103),Z6010,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2909 u128 128),(R Z7091 u46 46),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4352 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5404,Z1358,Z1358⟩,⟨Z2238,Z6330,Z2238,Z2238⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7290 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z655,Z4686,Z655,Z655⟩,⟨Z1659,Z5527,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6682,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3460,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4823 u78 78) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1931,Z5806,Z1931,Z1931⟩,⟨(R u53 Z2735 53),Z6892,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3721,(R (R Z7732 u64 64) u128 128),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R (R Z7796 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),(R (R Z4876 u78 78) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1971,(R Z5834 u109 109),Z1971,Z1971⟩,⟨(R u53 Z2756 53),Z6940,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z225,(R Z4041 u78 78),Z225,Z225⟩,⟨(R u96 (R u86 Z1210 86) 96),Z5294,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u106 Z2164 106),Z6118,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2940 121),(R Z7160 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z517,(R Z4411 u124 124),Z517,Z517⟩,⟨Z1455,(R Z5430 u91 91),Z1455,Z1455⟩,⟨(R Z2293 u124 124),Z6442,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3256,(R Z7353 u94 94),Z3256,Z3256⟩⟩,⟨⟨(R u15 Z722 15),Z4730,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1765,Z5570,Z1765,Z1765⟩,⟨Z2635,(R Z6738 u94 94),Z2635,Z2635⟩,⟨Z3547,(R Z7578 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3829,Z7835,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4892 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2016 103),Z5853,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2808 53),(R Z7006 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4242 u124 124),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1268 121),(R Z5313 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2185 106),Z6214,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7214 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4598,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1519,(R (R Z5483 u91 91) u109 109),Z1519,Z1519⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z6546 u94 94),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3339,(R (R Z7397 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z845 65),(R Z4787 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),Z5674,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2672,Z6787,Z2672,Z2672⟩,⟨Z3594,(R (R Z7627 u46 46) u47 47),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3868,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1134,Z5206,Z1134,Z1134⟩,⟨Z2046,(R Z5872 u124 124),Z2046,Z2046⟩,⟨Z2869,(R Z7064 u46 46),Z2869,Z2869⟩⟩,⟨⟨(R u68 Z371 68),(R Z4303 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1328,(R Z5387 u124 124),Z1328,Z1328⟩,⟨Z2223,Z6286,Z2223,Z2223⟩,⟨(R u121 Z3039 121),(R (R Z7254 u47 47) u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4643 u109 109),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u96 Z1588 96),(R Z5501 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2501 u128 128),(R Z6642 u47 47),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3413,(R (R Z7460 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z919,(R (R Z4808 u78 78) u91 91),Z919,Z919⟩,⟨Z1865,Z5704,Z1865,Z1865⟩,⟨(R Z2716 u124 124),(R (R (R Z6847 u64 64) u94 94) u128 128),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3647,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3963 u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1165,Z5228,Z1165,Z1165⟩,⟨Z2070,(R (R Z6026 u64 64) u128 128),Z2070,Z2070⟩,⟨(R u57 Z2917 57),(R (R Z7106 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4356 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1366,Z5410,Z1366,Z1366⟩,⟨Z2242,Z6342,Z2242,Z2242⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7297 u94 94),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z663,(R Z4697 u124 124),Z663,Z663⟩,⟨(R u65 Z1692 65),Z5531,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2581,Z2581⟩,⟨Z3469,(R (R Z7500 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4841 u78 78) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1949 u46 46),Z5812,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2739 117),Z6901,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3727,(R (R Z7750 u46 46) u94 94),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R (R Z7760 u47 47) u94 94),(R u1 Z7 1)⟩,⟨(R u4 Z986 4),(R (R Z4846 u78 78) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1957,(R Z5819 u109 109),Z1957,Z1957⟩,⟨(R u117 Z2744 117),(R Z6914 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4002 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1177,Z5234,Z1177,Z1177⟩,⟨(R u57 Z2095 57),Z6054,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),Z7119,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4362 u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1403,(R Z5415 u124 124),Z1403,Z1403⟩,⟨Z2261,(R Z6362 u94 94),Z2261,Z2261⟩,⟨(R Z3205 u128 128),(R Z7304 u47 47),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z675 u46 46),Z4704,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1734 u42 42),(R Z5556 u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2600,(R (R Z6710 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3489,(R Z7518 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u53 Z1036 53),(R (R Z4881 u78 78) u109 109),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1976,Z5839,Z1976,Z1976⟩,⟨(R u117 Z2781 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z251 u22 22),Z4190,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z5300 u124 124),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u106 Z2174 106),Z6142,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2945 121),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z546,Z4489,Z546,Z546⟩,⟨Z1473,(R (R Z5451 u91 91) u124 124),Z1473,Z1473⟩,⟨(R Z2320 u46 46),(R (R Z6490 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3261 u128 128),(R (R (R Z7361 u64 64) u94 94) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z758,(R Z4775 u78 78),Z758,Z758⟩,⟨(R u103 Z1796 103),Z5577,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2649,(R Z6761 u47 47),Z2649,Z2649⟩,⟨Z3574,(R (R Z7587 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3837,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1115 86),(R Z4897 u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u103 Z2023 103),Z5859,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2833 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4258,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1282 u91 91),Z5328,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2191,(R (R Z6230 u64 64) u128 128),Z2191,Z2191⟩,⟨(R u57 Z3001 57),(R Z7224 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4614,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u15 Z1565 15),(R Z5488 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z6566 u64 64) u94 94) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3355,Z7432,Z3355,Z3355⟩⟩,⟨⟨Z866,(R Z4794 u78 78),Z866,Z866⟩,⟨(R u4 Z1838 4),Z5679,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2678,(R (R Z6805 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3602,Z7641,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3877,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1151,(R (R Z5214 u91 91) u109 109),Z1151,Z1151⟩,⟨(R Z2055 u39 39),Z5970,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2883 u64 64),(R Z7072 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4316 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,(R (R Z5394 u109 109) u124 124),Z1338,Z1338⟩,⟨Z2230,Z6302,Z2230,Z2230⟩,⟨(R Z3074 u64 64),(R (R Z7264 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4674,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1640 96),(R (R Z5506 u91 91) u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2506 u128 128),(R Z6662 u47 47),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3422,(R (R Z7473 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z935,(R Z4814 u78 78),Z935,Z935⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z5793 u109 109) u124 124),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2724 53),(R Z6874 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3675,(R (R Z7704 u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),(R Z4869 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,(R (R Z5825 u109 109) u124 124),Z1963,Z1963⟩,⟨(R u117 Z2749 117),Z6923,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4026 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1181,(R Z5282 u124 124),Z1181,Z1181⟩,⟨(R u57 Z2102 57),(R Z6092 u47 47),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2932 121),(R Z7131 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4386,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1419 u32 32),(R (R Z5423 u91 91) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2269 106),(R (R Z6398 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3211,(R (R Z7331 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z708 15),Z4717,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1744,(R Z5562 u109 109),Z1744,Z1744⟩,⟨Z2608,Z6719,Z2608,Z2608⟩,⟨Z3498,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,Z7821,(R u65 Z33 65)⟩,⟨(R u53 Z1043 53),(R Z4885 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2008 103),Z5845,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2785 117),(R Z6989 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4200,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u86 Z1224 86),Z5306,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u106 Z2178 106),Z6162,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2950 57),(R Z7184 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4502 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1496 u94 94),(R Z5475 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2388,Z6506,Z2388,Z2388⟩,⟨Z3321,(R (R Z7369 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u96 Z804 96),(R Z4779 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u103 Z1808 103),(R Z5581 u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2662,Z6774,Z2662,Z2662⟩,⟨Z3582,(R Z7595 u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3858,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R Z4901 u78 78) u124 124),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u103 Z2027 103),Z5864,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2843 117),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4290,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1302,Z5336,Z1302,Z1302⟩,⟨(R Z2214 u47 47),(R Z6254 u94 94),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3011 57),(R Z7238 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4626 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u15 Z1569 15),(R Z5494 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2485,(R Z6592 u47 47),Z2485,Z2485⟩,⟨Z3373,(R (R Z7443 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u86 Z897 86),(R Z4798 u78 78),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1854 68),(R Z5690 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2690,Z6823,Z2690,Z2690⟩,⟨Z3633,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1156,(R Z5218 u91 91),Z1156,Z1156⟩,⟨(R u103 Z2060 103),(R Z5990 u94 94),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2906 u128 128),(R (R Z7081 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4342 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1346,(R Z5400 u124 124),Z1346,Z1346⟩,⟨Z2235,Z6318,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7286 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4682 u124 124),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5524 u109 109),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6672 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3430,(R Z7480 u47 47),Z3430,Z3430⟩⟩,⟨⟨(R Z964 u91 91),(R Z4820 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5800,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2729 53),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3696,(R (R Z7727 u46 46) u47 47),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R (R Z7790 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R (R Z4873 u78 78) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1968,(R Z5831 u109 109),Z1968,Z1968⟩,⟨Z2753,Z6933,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4038 u78 78) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5288 u109 109),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u121 Z2123 121),Z6106,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),(R Z7142 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4406,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5427 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2275,Z6422,Z2275,Z2275⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7343 u94 94),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4722 u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u106 Z1752 106),Z5567,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2613,Z6732,Z2613,Z2613⟩,⟨Z3540,Z7567,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3826,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4889 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u103 Z2012 103),(R Z5850 u124 124),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z6998 u47 47) u94 94),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R Z304 u39 39),Z4226,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u57 Z1239 57),(R Z5310 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2182 106),Z6190,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2977 121),(R Z7198 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4509,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1506,(R Z5479 u91 91),Z1506,Z1506⟩,⟨Z2433,(R (R Z6530 u64 64) u128 128),Z2433,Z2433⟩,⟨Z3331,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z823 1),(R Z4783 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1825 4),(R Z5585 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2667,(R (R Z6778 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3589,(R (R Z7617 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3862,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5194,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2042,(R Z5869 u124 124),Z2042,Z2042⟩,⟨(R u117 Z2847 117),Z7057,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4298,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1316,(R Z5360 u124 124),Z1316,Z1316⟩,⟨Z2220,Z6274,Z2220,Z2220⟩,⟨(R u57 Z3015 57),(R (R Z7247 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z603 15),(R (R Z4638 u109 109) u124 124),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u15 Z1573 15),(R Z5498 u91 91),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2493,(R (R Z6626 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3380,(R Z7451 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u86 Z908 86),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1862 68),Z5701,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2713 u124 124),(R (R Z6838 u64 64) u128 128),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3642,(R (R Z7677 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3885,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1161,Z5223,Z1161,Z1161⟩,⟨(R u103 Z2065 103),(R Z6016 u46 46),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2910 u128 128),(R (R Z7094 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4353 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,(R Z5405 u124 124),Z1361,Z1361⟩,⟨Z2239,(R Z6334 u46 46),Z2239,Z2239⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z657,Z4690,Z657,Z657⟩,⟨(R u1 Z1663 1),Z5528,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6686 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3462,(R Z7486 u47 47),Z3462,Z3462⟩⟩,⟨⟨(R Z969 u91 91),(R Z4824 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1937,Z5807,Z1937,Z1937⟩,⟨(R u53 Z2736 53),(R Z6897 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3722,(R (R Z7738 u47 47) u94 94),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3780,Z7803,(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),(R (R Z4877 u78 78) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1972,(R (R Z5835 u109 109) u124 124),Z1972,Z1972⟩,⟨(R u53 Z2758 53),(R Z6942 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z228,(R Z4043 u78 78),Z228,Z228⟩,⟨(R u86 Z1212 86),(R Z5295 u124 124),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u106 Z2166 106),Z6126,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2941 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4414,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1469,(R Z5445 u91 91),Z1469,Z1469⟩,⟨Z2313,(R (R Z6446 u64 64) u128 128),Z2313,Z2313⟩,⟨Z3257,(R Z7356 u94 94),Z3257,Z3257⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4768 u78 78),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R Z1787 u39 39),Z5571,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2639,(R Z6744 u46 46),Z2639,Z2639⟩,⟨Z3548,Z7581,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,(R (R Z7836 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1103 86),(R Z4893 u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u103 Z2018 103),(R Z5854 u124 124),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2810 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z334,Z4246,Z334,Z334⟩,⟨(R u121 Z1270 121),(R (R Z5319 u91 91) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2186 106),(R Z6218 u46 46),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2981 121),Z7215,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4604,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R Z5484 u91 91) u109 109),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2454,(R Z6550 u94 94),Z2454,Z2454⟩,⟨Z3341,(R (R Z7410 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z849 65),(R Z4790 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1833 4),Z5675,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2673,Z6788,Z2673,Z2673⟩,⟨Z3595,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3873,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1135,Z5207,Z1135,Z1135⟩,⟨Z2047,Z5954,Z2047,Z2047⟩,⟨Z2878,(R Z7065 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z372 68),(R Z4304 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1334,Z5389,Z1334,Z1334⟩,⟨Z2224,(R (R Z6290 u64 64) u128 128),Z2224,Z2224⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R (R Z7256 u64 64) u94 94) u128 128),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4646 u109 109),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1594,(R Z5502 u91 91),Z1594,Z1594⟩,⟨Z2502,Z6646,Z2502,Z2502⟩,⟨Z3415,Z7462,Z3415,Z3415⟩⟩,⟨⟨Z922,(R (R Z4809 u78 78) u91 91),Z922,Z922⟩,⟨Z1871,(R Z5705 u124 124),Z1871,Z1871⟩,⟨(R Z2717 u124 124),(R Z6853 u47 47),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3649,(R (R Z7687 u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3984 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1167,Z5229,Z1167,Z1167⟩,⟨Z2073,Z6030,Z2073,Z2073⟩,⟨(R u57 Z2918 57),Z7109,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4357 u91 91) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1367,Z5411,Z1367,Z1367⟩,⟨Z2248,(R (R Z6346 u64 64) u128 128),Z2248,Z2248⟩,⟨(R Z3180 u64 64),Z7298,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z664,(R Z4698 u124 124),Z664,Z664⟩,⟨(R u65 Z1698 65),(R Z5551 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2582,Z2582⟩,⟨Z3470,Z7501,Z3470,Z3470⟩⟩,⟨⟨(R u4 Z978 4),(R Z4842 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1950 u46 46),Z5813,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2740 117),Z6902,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3729,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3738,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z987 4),(R Z4847 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1959,(R (R Z5820 u109 109) u124 124),Z1959,Z1959⟩,⟨(R u117 Z2745 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4020 u78 78) u109 109),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1178,Z5249,Z1178,Z1178⟩,⟨(R u57 Z2097 57),Z6078,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2929 57),(R Z7124 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4366 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1404,(R Z5416 u124 124),Z1404,Z1404⟩,⟨(R Z2264 u42 42),Z6374,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7306 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R Z676 u46 46),Z4713,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1736 u42 42),Z5557,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2601,(R (R Z6712 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3491,Z7520,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R (R Z4882 u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2004 103),(R Z5840 u124 124),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2782 117),Z6980,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4194 u91 91),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u86 Z1221 86),Z5302,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u106 Z2175 106),Z6146,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2946,(R (R Z7172 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z548 4),Z4490,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1485,(R Z5452 u91 91),Z1485,Z1485⟩,⟨(R Z2321 u47 47),(R (R Z6492 u64 64) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3263,Z7365,Z3263,Z3263⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4776 u78 78) u109 109),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1799,(R Z5578 u124 124),Z1799,Z1799⟩,⟨Z2659,(R (R Z6763 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3575,(R Z7588 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3839,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1118 86),(R (R Z4898 u78 78) u124 124),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u103 Z2024 103),(R Z5860 u124 124),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2834 117),(R (R Z7031 u46 46) u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4266,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,(R Z5332 u109 109),Z1288,Z1288⟩,⟨Z2198,(R (R Z6232 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u57 Z3002 57),(R (R Z7226 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4615,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1566,(R Z5490 u91 91),Z1566,Z1566⟩,⟨Z2481,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2481,Z2481⟩,⟨Z3357,(R (R Z7433 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R Z885 u22 22),(R Z4795 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1848 68),(R Z5683 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2680,Z6809,Z2680,Z2680⟩,⟨Z3603,(R (R Z7642 u64 64) u128 128),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3878,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1153,(R Z5215 u91 91),Z1153,Z1153⟩,⟨Z2056,Z5974,Z2056,Z2056⟩,⟨Z2895,Z7076,Z2895,Z2895⟩⟩,⟨⟨Z387,(R Z4334 u91 91),Z387,Z387⟩,⟨(R Z1339 u94 94),(R Z5395 u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2232,Z6306,Z2232,Z2232⟩,⟨(R Z3075 u64 64),(R (R Z7271 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4678,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1649 96),(R (R Z5507 u91 91) u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6666,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,Z7474,Z3424,Z3424⟩⟩,⟨⟨Z938,(R Z4817 u78 78),Z938,Z938⟩,⟨(R u117 Z1903 117),(R Z5794 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2725 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3677,(R (R Z7717 u64 64) u128 128),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R Z4870 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1964,(R Z5826 u109 109),Z1964,Z1964⟩,⟨(R u117 Z2750 117),(R Z6928 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4028 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1182,Z5283,Z1182,Z1182⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6098 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2933 121),(R (R Z7133 u46 46) u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4387,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1420 u32 32),(R Z5424 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2270 106),Z6402,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7334,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4718,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u106 Z1746 106),(R (R Z5563 u109 109) u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2609,Z6722,Z2609,Z2609⟩,⟨Z3505,(R (R Z7538 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R (R Z7822 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4886 u78 78) u124 124),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u103 Z2009 103),(R Z5847 u124 124),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6991 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z281,Z4206,Z281,Z281⟩,⟨(R u96 Z1226 96),(R Z5307 u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2179 106),Z6170,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2951 57),(R Z7185 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4505,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1497 u94 94),(R Z5476 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u106 Z2391 106),Z6510,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3323,(R (R Z7376 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4780 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1815,Z5582,Z1815,Z1815⟩,⟨Z2663,(R Z6775 u46 46),Z2663,Z2663⟩,⟨Z3583,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3859,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1125 86),(R (R Z4902 u78 78) u124 124),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u103 Z2028 103),Z5865,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7036 u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4291,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1305,(R Z5337 u124 124),Z1305,Z1305⟩,⟨(R Z2215 u47 47),Z6266,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3012 57),Z7243,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z595,(R Z4633 u109 109),Z595,Z595⟩,⟨(R u15 Z1570 15),(R Z5495 u91 91),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2487,(R (R Z6598 u64 64) u128 128),Z2487,Z2487⟩,⟨Z3375,(R Z7447 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z899,(R (R Z4799 u78 78) u91 91),Z899,Z899⟩,⟨(R u68 Z1857 68),Z5696,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2693,(R (R Z6828 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3635,(R (R Z7659 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3882,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1157,(R (R Z5219 u91 91) u124 124),Z1157,Z1157⟩,⟨(R u103 Z2061 103),Z6002,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2907 u128 128),Z7086,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4346 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1347,Z5401,Z1347,Z1347⟩,⟨Z2236,Z6322,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7287 u46 46) u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z653,(R Z4683 u124 124),Z653,Z653⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5525,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6674 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3452,(R (R Z7482 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z966,(R Z4821 u78 78),Z966,Z966⟩,⟨Z1924,Z5802,Z1924,Z1924⟩,⟨(R u53 Z2731 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3718,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R Z4874 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1969,(R (R Z5832 u109 109) u124 124),Z1969,Z1969⟩,⟨(R u53 Z2754 53),Z6934,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4039 u78 78) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1207 u32 32),(R Z5290 u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2125 121),Z6110,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4409 u124 124),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1447,(R (R Z5428 u91 91) u124 124),Z1447,Z1447⟩,⟨(R u106 Z2279 106),Z6426,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3237 u47 47),(R Z7349 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4723 u124 124),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u106 Z1755 106),Z5568,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2623,Z6734,Z2623,Z2623⟩,⟨Z3543,Z7576,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3827,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4890 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2013 103),(R Z5851 u124 124),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2806,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u103 Z317 103),Z4230,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u57 Z1242 57),(R Z5311 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2183 106),Z6201,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7199 u47 47),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4511,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1507,(R Z5480 u91 91),Z1507,Z1507⟩,⟨(R u103 Z2435 103),(R (R Z6532 u64 64) u128 128),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3333,(R Z7395 u47 47),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4784 u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),Z5586,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2668,Z6781,Z2668,Z2668⟩,⟨Z3591,(R (R Z7622 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3863,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1129,Z5204,Z1129,Z1129⟩,⟨Z2044,(R Z5870 u124 124),Z2044,Z2044⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7058 u94 94),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4301 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1317,Z5361,Z1317,Z1317⟩,⟨Z2221,(R Z6282 u47 47),Z2221,Z2221⟩,⟨(R u121 Z3036 121),(R Z7248 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z609,(R Z4641 u109 109),Z609,Z609⟩,⟨(R u96 Z1581 96),(R Z5499 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2495,Z6630,Z2495,Z2495⟩,⟨Z3382,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z914,(R (R Z4806 u78 78) u91 91),Z914,Z914⟩,⟨(R u68 Z1863 68),(R Z5702 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2714 u124 124),(R Z6843 u94 94),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3644,(R (R Z7681 u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3886,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1162,Z5226,Z1162,Z1162⟩,⟨(R u103 Z2066 103),(R Z6018 u47 47),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2911 u128 128),Z7098,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4354 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1363,Z5408,Z1363,Z1363⟩,⟨Z2240,(R Z6338 u47 47),Z2240,Z2240⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7292 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z658,Z4692,Z658,Z658⟩,⟨(R u1 Z1668 1),(R Z5529 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,(R (R Z6688 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3465,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z970,(R Z4825 u78 78),Z970,Z970⟩,⟨(R Z1945 u46 46),Z5809,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2737 117),(R Z6898 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3725,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3782,Z7806,(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),(R (R Z4878 u78 78) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1973,(R (R Z5836 u109 109) u124 124),Z1973,Z1973⟩,⟨(R u53 Z2759 53),(R Z6943 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z243,(R Z4044 u78 78),Z243,Z243⟩,⟨(R u96 Z1213 96),Z5296,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2169 106),(R Z6130 u94 94),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2942 121),(R Z7164 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4418,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1470,(R (R Z5446 u91 91) u109 109),Z1470,Z1470⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z6448 u64 64) u128 128),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3258 u128 128),(R Z7357 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z4769 u78 78) u91 91),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R Z1788 u39 39),Z5572,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2645,Z6746,Z2645,Z2645⟩,⟨Z3550,Z7582,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3831,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1105 86),(R Z4894 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u103 Z2020 103),Z5855,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2817 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4248,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R Z5321 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2187 106),(R Z6222 u47 47),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7216,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4606,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R (R Z5485 u91 91) u109 109) u124 124),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2472,(R (R Z6556 u46 46) u94 94),Z2472,Z2472⟩,⟨Z3351,Z7421,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4791 u78 78) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),Z5676,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2674,(R Z6790 u47 47),Z2674,Z2674⟩,⟨Z3596,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3874,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1137,(R Z5208 u91 91),Z1137,Z1137⟩,⟨(R Z2051 u39 39),Z5958,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2880 u64 64),Z7066,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4306,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1335 u94 94),(R Z5390 u109 109),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2225,(R (R Z6292 u64 64) u128 128),Z2225,Z2225⟩,⟨Z3068,Z7260,Z3068,Z3068⟩⟩,⟨⟨Z618,Z4649,Z618,Z618⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5503 u91 91) u124 124),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R Z2503 u128 128),(R (R Z6650 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3417,Z7463,Z3417,Z3417⟩⟩,⟨⟨Z924,(R (R (R Z4810 u78 78) u91 91) u124 124),Z924,Z924⟩,⟨(R u53 Z1879 53),(R Z5706 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2718 u124 124),(R (R Z6855 u64 64) u128 128),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3651,(R Z7688 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3988 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1169,Z5231,Z1169,Z1169⟩,⟨Z2076,Z6034,Z2076,Z2076⟩,⟨(R u57 Z2921 57),(R Z7114 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z436,(R (R Z4358 u91 91) u124 124),Z436,Z436⟩,⟨Z1394,(R Z5412 u124 124),Z1394,Z1394⟩,⟨Z2250,(R (R Z6348 u64 64) u128 128),Z2250,Z2250⟩,⟨(R (R Z3181 u46 46) u64 64),Z7301,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z666,(R Z4699 u124 124),Z666,Z666⟩,⟨Z1706,Z5552,Z1706,Z1706⟩,⟨Z2585,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2585,Z2585⟩,⟨Z3471,Z7510,Z3471,Z3471⟩⟩,⟨⟨(R u4 Z980 4),(R Z4843 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1951,(R Z5814 u124 124),Z1951,Z1951⟩,⟨(R u117 Z2741 117),Z6904,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3732,(R (R Z7756 u47 47) u94 94),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3739,(R (R Z7764 u46 46) u94 94),(R u1 Z10 1)⟩,⟨(R u4 Z989 4),(R Z4848 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1961,(R Z5821 u109 109),Z1961,Z1961⟩,⟨(R u117 Z2747 117),Z6917,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4021 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1179,Z5257,Z1179,Z1179⟩,⟨(R u57 Z2099 57),Z6082,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2930 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4374,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1409,Z5417,Z1409,Z1409⟩,⟨(R Z2266 u42 42),Z6378,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7319 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4714,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1738 u42 42),(R Z5559 u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2602,Z6716,Z2602,Z2602⟩,⟨Z3493,(R Z7522 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3792,(R (R Z7817 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u53 Z1039 53),(R Z4883 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2005 103),Z5843,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z6981 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4196 u91 91),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5303,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u106 Z2176 106),Z6150,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2947 57),Z7173,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4494,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1487,(R Z5453 u91 91),Z1487,Z1487⟩,⟨(R u106 Z2385 106),(R Z6494 u94 94),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3317,(R Z7366 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R Z784 u32 32),(R Z4777 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u103 Z1802 103),Z5579,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2660,Z6768,Z2660,Z2660⟩,⟨Z3577,(R (R Z7593 u46 46) u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3840,(R (R Z7848 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1121 86),(R Z4899 u78 78),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u103 Z2025 103),(R Z5861 u124 124),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4278,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1299,Z5333,Z1299,Z1299⟩,⟨(R Z2210 u47 47),Z6234,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3003 57),Z7236,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4617,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u15 Z1567 15),(R (R Z5491 u91 91) u124 124),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2482,Z6578,Z2482,Z2482⟩,⟨Z3359,(R Z7434 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R Z890 u22 22),(R (R Z4796 u78 78) u124 124),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u68 Z1851 68),(R Z5685 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2683,(R (R Z6817 u64 64) u128 128),Z2683,Z2683⟩,⟨Z3613,(R (R Z7648 u46 46) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3879,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1154,(R Z5216 u91 91),Z1154,Z1154⟩,⟨(R u103 Z2058 103),Z5978,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2901,(R Z7079 u47 47),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4337 u91 91) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1340 u94 94),(R Z5396 u109 109),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2233,(R Z6310 u94 94),Z2233,Z2233⟩,⟨Z3076,(R (R Z7277 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4680,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5508 u91 91),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6669 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,(R Z7476 u47 47),Z3425,Z3425⟩⟩,⟨⟨Z941,(R (R Z4818 u78 78) u109 109),Z941,Z941⟩,⟨(R u117 Z1907 117),(R Z5795 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),(R Z6879 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3690,(R (R Z7722 u64 64) u128 128),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R (R Z7781 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),(R Z4871 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1965,(R Z5828 u109 109),Z1965,Z1965⟩,⟨(R u117 Z2751 117),(R Z6929 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4034 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1189,Z5284,Z1189,Z1189⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6100 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2934 121),(R Z7135 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z493,(R Z4390 u109 109),Z493,Z493⟩,⟨(R u96 Z1431 96),(R Z5425 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2272 106),Z6406,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3233 u64 64),Z7341,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z711 15),Z4719,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u106 Z1749 106),(R Z5564 u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2610,Z6725,Z2610,Z2610⟩,⟨Z3538,(R (R Z7556 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z35,Z3806,Z7825,Z35⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4887 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u103 Z2010 103),Z5848,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2787 117),(R Z6992 u94 94),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4218,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1228 96),Z5308,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2180 106),Z6174,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2953 57),(R (R Z7187 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4506,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1498 u94 94),(R Z5477 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6514,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3325,(R (R Z7387 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z811,(R (R Z4781 u78 78) u124 124),Z811,Z811⟩,⟨Z1818,Z5583,Z1818,Z1818⟩,⟨Z2665,(R Z6776 u47 47),Z2665,Z2665⟩,⟨Z3585,(R Z7601 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3860,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z4903 u78 78),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u103 Z2029 103),(R Z5866 u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2845 117),(R Z7050 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4294,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1310,Z5339,Z1310,Z1310⟩,⟨Z2216,Z6270,Z2216,Z2216⟩,⟨(R u57 Z3013 57),(R Z7244 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z599,(R Z4634 u109 109),Z599,Z599⟩,⟨Z1571,(R (R Z5496 u91 91) u124 124),Z1571,Z1571⟩,⟨Z2489,(R (R Z6600 u64 64) u128 128),Z2489,Z2489⟩,⟨Z3376,(R Z7448 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u86 Z901 86),(R (R Z4801 u78 78) u91 91),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1859 68),Z5698,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2699,(R Z6829 u94 94),Z2699,Z2699⟩,⟨Z3639,(R (R Z7666 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1158,(R Z5220 u91 91),Z1158,Z1158⟩,⟨(R u103 Z2062 103),Z6006,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2908,Z7087,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z421 65),(R Z4350 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1349,Z5403,Z1349,Z1349⟩,⟨Z2237,Z6326,Z2237,Z2237⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z654,(R Z4684 u124 124),Z654,Z654⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5526,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6678 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,(R (R Z7483 u46 46) u47 47),Z3456,Z3456⟩⟩,⟨⟨(R Z967 u91 91),(R Z4822 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1925,(R Z5804 u124 124),Z1925,Z1925⟩,⟨(R u53 Z2732 53),Z6888,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3719,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R (R (R Z7795 u47 47) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R Z4875 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1970,(R Z5833 u109 109),Z1970,Z1970⟩,⟨(R u53 Z2755 53),Z6937,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4040 u78 78) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5291 u109 109),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u106 Z2163 106),Z6114,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2938 121),(R (R Z7157 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4410 u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1450,(R Z5429 u91 91),Z1450,Z1450⟩,⟨(R u106 Z2281 106),Z6430,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3255,(R (R Z7352 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R u15 Z719 15),(R Z4726 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1761,(R Z5569 u124 124),Z1761,Z1761⟩,⟨Z2634,Z6737,Z2634,Z2634⟩,⟨Z3546,(R (R Z7577 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3828,(R (R Z7832 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4891 u78 78) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2014 103),Z5852,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2807 53),(R Z7005 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u103 Z323 103),Z4238,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u57 Z1248 57),Z5312,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2184 106),Z6210,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2979 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4590 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1510,(R (R Z5482 u91 91) u109 109),Z1510,Z1510⟩,⟨(R u103 Z2444 103),(R Z6538 u94 94),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3337,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z843 65),(R Z4785 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),(R Z5672 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2671,(R Z6783 u94 94),Z2671,Z2671⟩,⟨Z3593,(R (R Z7626 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3866,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1131,(R Z5205 u124 124),Z1131,Z1131⟩,⟨Z2045,Z5871,Z2045,Z2045⟩,⟨Z2859,Z7062,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z367 68),(R Z4302 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1322,(R Z5382 u109 109),Z1322,Z1322⟩,⟨Z2222,(R Z6284 u47 47),Z2222,Z2222⟩,⟨(R u121 Z3037 121),(R (R Z7253 u46 46) u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4642 u109 109),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u96 Z1583 96),(R (R Z5500 u91 91) u124 124),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2498,Z6634,Z2498,Z2498⟩,⟨Z3412,(R Z7458 u47 47),Z3412,Z3412⟩⟩,⟨⟨Z917,(R (R Z4807 u78 78) u91 91),Z917,Z917⟩,⟨(R u68 Z1864 68),Z5703,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2715,(R Z6846 u94 94),Z2715,Z2715⟩,⟨Z3645,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3943 u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1163,(R Z5227 u109 109),Z1163,Z1163⟩,⟨Z2068,Z6022,Z2068,Z2068⟩,⟨(R u57 Z2914 57),(R Z7103 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4355 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1364,(R Z5409 u124 124),Z1364,Z1364⟩,⟨Z2241,(R Z6340 u47 47),Z2241,Z2241⟩,⟨Z3158,Z7296,Z3158,Z3158⟩⟩,⟨⟨Z660,Z4696,Z660,Z660⟩,⟨(R u65 Z1689 65),Z5530,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R (R Z6690 u46 46) u47 47),Z2576,Z2576⟩,⟨Z3467,(R (R Z7488 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u4 Z973 4),(R Z4840 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1948 u46 46),(R Z5811 u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2738 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3726,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3784,(R (R Z7807 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1018,(R (R Z4879 u78 78) u109 109),Z1018,Z1018⟩,⟨Z1974,(R Z5837 u109 109),Z1974,Z1974⟩,⟨(R u53 Z2761 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4046 u78 78),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u96 Z1216 96),Z5298,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2171 106),Z6138,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2943 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4478,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1471,(R Z5448 u91 91),Z1471,Z1471⟩,⟨(R (R Z2318 u46 46) u47 47),Z6470,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R Z3259 u128 128),(R (R Z7358 u46 46) u94 94),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4770 u78 78),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1789,Z5573,Z1789,Z1789⟩,⟨Z2646,(R (R Z6747 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3564,(R Z7584 u46 46),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3833,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1108 86),(R (R Z4895 u78 78) u124 124),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u103 Z2021 103),(R Z5857 u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2819 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4250,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R (R Z5324 u91 91) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2188 106),Z6226,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2999,(R Z7217 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z581 68),(R Z4610 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1553,(R (R Z5486 u91 91) u109 109),Z1553,Z1553⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6558 u47 47) u94 94),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3352,(R (R Z7422 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z859,(R Z4792 u78 78),Z859,Z859⟩,⟨(R u4 Z1836 4),(R Z5677 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2675,Z6791,Z2675,Z2675⟩,⟨Z3599,(R (R Z7632 u64 64) u128 128),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1141,(R Z5210 u91 91),Z1141,Z1141⟩,⟨(R Z2052 u39 39),Z5962,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2881 u64 64),(R (R Z7067 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),Z4310,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1336 u94 94),(R Z5392 u109 109),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2226,Z6294,Z2226,Z2226⟩,⟨Z3072,(R Z7261 u46 46),Z3072,Z3072⟩⟩,⟨⟨Z619,(R Z4662 u124 124),Z619,Z619⟩,⟨(R u96 Z1637 96),(R Z5504 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2504 u128 128),Z6654,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3418,(R Z7465 u47 47),Z3418,Z3418⟩⟩,⟨⟨Z928,(R (R Z4811 u78 78) u91 91),Z928,Z928⟩,⟨(R u53 Z1888 53),Z5707,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2721 53),(R Z6865 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3671,(R (R Z7693 u46 46) u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z3992 u78 78) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1172,(R Z5232 u124 124),Z1172,Z1172⟩,⟨Z2082,Z6038,Z2082,Z2082⟩,⟨(R u57 Z2922 57),(R (R Z7117 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z440,(R (R Z4359 u91 91) u124 124),Z440,Z440⟩,⟨Z1396,Z5413,Z1396,Z1396⟩,⟨Z2252,Z6350,Z2252,Z2252⟩,⟨(R (R Z3182 u46 46) u64 64),Z7302,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z669,(R Z4700 u124 124),Z669,Z669⟩,⟨Z1712,Z5554,Z1712,Z1712⟩,⟨Z2598,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2598,Z2598⟩,⟨Z3472,(R (R Z7511 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u4 Z982 4),(R Z4844 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1952,(R Z5815 u124 124),Z1952,Z1952⟩,⟨(R u117 Z2742 117),Z6908,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3733,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31889 ok31889)
