import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s23741 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 837765192095219717) (lf 90119) (lf 90119)) (node (lf 3825541157) (lf 9298086856935755857978) (lf 3825541157) (lf 3825541157)) (node (lf 122609573945487) (lf 91270202834976) (lf 122609573945487) (lf 122609573945487)) (lf 2056437)) (node (node (lf 9597722763) (lf 1135020364117164039) (lf 9597722763) (lf 9597722763)) (node (lf 12550840499) (lf 120955675107340) (lf 12550840499) (lf 12550840499)) (node (lf 122610110882003) (lf 1818686) (lf 122610110882003) (lf 122610110882003)) (lf 1148555360443678942)) (node (node (lf 14161240211) (lf 1026922976333217820) (lf 14161240211) (lf 14161240211)) (node (lf 9224218816401005428890) (lf 1022431477239513148) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 123710025179345) (lf 3309881)) (node (node (lf 10478020865789331144716) (lf 1035953265466703916) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8486466157489772093574) (lf 82472901722126) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1941707) (lf 3375481))) (node (node (node (lf 1335443) (lf 837768495663366196) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 9371873843126332932172) (lf 3154485291) (lf 3154485291)) (node (lf 101553310987325458780586000) (lf 999902482375606308) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 958565)) (node (node (lf 112709673787531) (lf 1026943869269082208) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716973740181) (lf 1130506870495608852) (lf 101716973740181) (lf 101716973740181)) (lf 8191327264458147414166) (lf 3260681)) (node (node (lf 1253527) (lf 1008923970718318620) (lf 1253527) (lf 1253527)) (node (lf 16980091061) (lf 1044959922616074328) (lf 16980091061) (lf 16980091061)) (lf 1859747) (lf 3342661)) (node (node (lf 1318945) (lf 9297996778346138517550) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 14765113358) (lf 15638012103) (lf 15638012103)) (lf 8389501005) (lf 3383707))) (node (node (node (lf 581639) (lf 927843783054671877) (lf 581639) (lf 581639)) (node (lf 90673421238057828838834188) (lf 9298185947122674466894) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 712787) (lf 11811668016) (lf 712787) (lf 712787)) (lf 7986798679)) (node (node (lf 1140973581) (lf 102258474057756) (lf 1140973581) (lf 1140973581)) (node (lf 16577405095) (lf 1022418281220735008) (lf 16577405095) (lf 16577405095)) (lf 123709622509769) (lf 3293461)) (node (node (lf 5972959257) (lf 1008901980485435436) (lf 5972959257) (lf 5972959257)) (node (lf 13356277955) (lf 999880490532110348) (lf 13356277955) (lf 13356277955)) (lf 131407277777063) (lf 3227993)) (node (node (lf 11476967587) (lf 7527109350565335220276) (lf 11476967587) (lf 11476967587)) (node (lf 13893198019) (lf 122055723302932) (lf 13893198019) (lf 13893198019)) (lf 1958119) (lf 102263641554972))) (node (node (node (lf 1253509) (lf 927853682350473292) (lf 1253509) (lf 1253509)) (node (lf 1071953480082833550) (lf 9371981942711529554020) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14564237461) (lf 108864268189756) (lf 14564237461) (lf 14564237461)) (lf 208915598835820)) (node (node (lf 14026940557) (lf 1035923578652311580) (lf 14026940557) (lf 14026940557)) (node (lf 12416622761) (lf 15235055652) (lf 12416622761) (lf 12416622761)) (lf 15101321423) (lf 3162407)) (node (node (lf 3959644179) (lf 1144016568389681196) (lf 3959644179) (lf 3959644179)) (node (lf 8412634141899923931268) (lf 96766418878476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638241481) (lf 3424613)) (node (node (lf 10847144904496058220550) (lf 9298122882434240004148) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121509793800333) (lf 14899396630) (lf 121509793800333) (lf 121509793800333)) (lf 1071986469257216176) (lf 95666437472300)))) (node (node (node (node (lf 286739) (lf 927837189676056622) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 9298122885732774887482) (lf 7046897705) (lf 7046897705)) (node (lf 131406606491791) (lf 103364830920736) (lf 131406606491791) (lf 131406606491791)) (lf 2056439)) (node (node (lf 10403045515) (lf 1144027563506122759) (lf 10403045515) (lf 10403045515)) (node (lf 1466515) (lf 15234859020) (lf 1466515) (lf 1466515)) (node (lf 122610110881943) (lf 14899789894) (lf 122610110881943) (lf 122610110881943)) (lf 1148555360443678942)) (node (node (lf 29139004497941) (lf 927853678659469340) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064504349) (lf 15235252284) (lf 33539064504349) (lf 33539064504349)) (lf 123709890896033) (lf 3473723)) (node (node (lf 10805764239) (lf 1144040757645852716) (lf 10805764239) (lf 10805764239)) (node (lf 5436416071) (lf 91268994875406) (lf 5436416071) (lf 5436416071)) (lf 1958091) (lf 3473785))) (node (node (node (lf 1089541) (lf 927840484519739399) (lf 1089541) (lf 1089541)) (node (lf 11745452195) (lf 9298167931624653324364) (lf 11745452195) (lf 11745452195)) (node (lf 14027448525) (lf 107763145932836) (lf 14027448525) (lf 14027448525)) (lf 7852564533)) (node (node (lf 112159850864772) (lf 1144037459580928096) (lf 112159850864772) (lf 112159850864772)) (node (lf 101716973625493) (lf 1022425977131155478) (lf 101716973625493) (lf 101716973625493)) (lf 9076798001593970114710) (lf 3195149)) (node (node (lf 14429642899) (lf 1144031961552699420) (lf 14429642899) (lf 14429642899)) (node (lf 174830805049402) (lf 1859804) (lf 174830805049402) (lf 174830805049402)) (lf 107598678076773038304280612) (lf 3342663)) (node (node (lf 10625756950164750401552) (lf 8265060175009817395246) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564335817) (lf 5903651739295679725588) (lf 14564335817) (lf 14564335817)) (lf 2072813) (lf 3506559))) (node (node (node (lf 1630343) (lf 963872583899070522) (lf 1630343) (lf 1630343)) (node (lf 34637904994319) (lf 9298167937122211463254) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728707) (lf 114361021104176) (lf 1728707) (lf 1728707)) (lf 16577781975)) (node (node (lf 2214731789) (lf 123151745122332) (lf 2214731789) (lf 2214731789)) (node (lf 101167016493206) (lf 1022425977802244128) (lf 101167016493206) (lf 101167016493206)) (lf 1008925627905540248) (lf 3277079)) (node (node (lf 12416393367) (lf 927840484519739436) (lf 12416393367) (lf 12416393367)) (node (lf 8338874188302428700867) (lf 6936669403027247153164) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076870068535266394310) (lf 3440987)) (node (node (lf 55528357437477) (lf 9297996781644673400884) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336231399437) (lf 14765162516) (lf 42336231399437) (lf 42336231399437)) (lf 17114718439) (lf 117656804573212))) (node (node (node (lf 1384593) (lf 1035940073407561804) (lf 1384593) (lf 1384593)) (node (lf 1369121227842846736) (lf 1022398488668962828) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1098999269854691524) (lf 122060556173372) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 1711436585663037500)) (node (node (lf 7674638256168252850316) (lf 918833285130780700) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638576115739) (lf 1022425978204897318) (lf 34638576115739) (lf 34638576115739)) (lf 17114587351) (lf 3440941)) (node (node (lf 102264984453258) (lf 1144026463994478636) (lf 102264984453258) (lf 102264984453258)) (node (lf 98531217785703672605851654) (lf 999902480764993548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 893003) (lf 3359083)) (node (node (lf 15503532199) (lf 9371954894725486215220) (lf 15503532199) (lf 15503532199)) (node (lf 8707854109071898132620) (lf 90170288537626) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974965) (lf 112159112134700)))) (node (node (node (node (lf 1335429) (lf 963865986829303854) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 9298167921729048674362) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092566125297806) (lf 122060555943968) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2056403)) (node (node (lf 13624369291) (lf 1026938371845161046) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286643) (lf 1022420479036063758) (lf 33538930286643) (lf 33538930286643)) (node (lf 122609976631495) (lf 14765719640) (lf 122609976631495) (lf 122609976631495)) (lf 3260675)) (node (node (lf 12147957909) (lf 1135019264605519900) (lf 12147957909) (lf 12147957909)) (node (lf 68723570860061) (lf 124809469542470) (lf 68723570860061) (lf 68723570860061)) (lf 1013431976714698912) (lf 3244351)) (node (node (lf 14966546583) (lf 8264952088618760306734) (lf 14966546583) (lf 14966546583)) (node (lf 5973286981) (lf 990895281644470286) (lf 5973286981) (lf 5973286981)) (lf 2056395) (lf 3375485))) (node (node (node (lf 565253) (lf 1135006070465789957) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 8265105228598277226574) (lf 12550758539) (lf 12550758539)) (node (lf 14027448465) (lf 999895885439959078) (lf 14027448465) (lf 14027448465)) (lf 2007269)) (node (node (lf 9961593105863934074886) (lf 1144039658604183652) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 9002857885867424759972) (lf 16845553686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 53332287348761) (lf 3211535)) (node (node (lf 1677910037) (lf 1144037459110920220) (lf 1677910037) (lf 1677910037)) (node (lf 12416589985) (lf 2056414) (lf 12416589985) (lf 12416589985)) (lf 9003074085041039229092) (lf 3178833)) (node (node (lf 15100813465) (lf 8412679163596036030510) (lf 15100813465) (lf 15100813465)) (node (lf 5302231115) (lf 990879888884105236) (lf 5302231115) (lf 5302231115)) (lf 16980484301) (lf 9060057116))) (node (node (node (lf 335889) (lf 1035930177802911802) (lf 335889) (lf 335889)) (node (lf 97318524477583) (lf 9298194958719975735382) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832836819) (lf 14899609648) (lf 14832836819) (lf 14832836819)) (lf 1693418338862825560)) (node (node (lf 5436088337) (lf 139646432804892) (lf 5436088337) (lf 5436088337)) (node (lf 135251876954262) (lf 1044959918857977888) (lf 135251876954262) (lf 135251876954262)) (lf 190221015138330) (lf 3244315)) (node (node (lf 14563877013) (lf 1135006070465789996) (lf 14563877013) (lf 14563877013)) (node (lf 11953832472922519257092) (lf 990879888347234316) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1908841) (lf 3318163)) (node (node (lf 125906229469349) (lf 8265060178308352278580) (lf 125906229469349) (lf 125906229469349)) (node (lf 12249124496039062568972) (lf 96767089967126) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 17114718383) (lf 126452897726492))) (node (node (node (lf 1646761) (lf 1144026464464650316) (lf 1646761) (lf 1646761)) (node (lf 1450159) (lf 1022407284762116108) (lf 1450159) (lf 1450159)) (node (lf 1098999269451923604) (lf 120959567183934) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 1139548161054572732)) (node (node (lf 10134659219) (lf 1026919677798285340) (lf 10134659219) (lf 10134659219)) (node (lf 11584825526706189451290) (lf 124809335144496) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 53332287299617) (lf 3244337)) (node (node (lf 15944730714125) (lf 1144027563506122796) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023060679) (lf 999913475881435148) (lf 127008023060679) (lf 127008023060679)) (lf 909355) (lf 3539307)) (node (node (lf 15503581351) (lf 9372080995515052818484) (lf 15503581351) (lf 15503581351)) (node (lf 44535523106831) (lf 103364428267546) (lf 44535523106831) (lf 44535523106831)) (lf 974947) (lf 125353251864620)))) (node (node (node (node (lf 1597575) (lf 1135002771930857477) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 9371981919621785370682) (lf 12416589993) (lf 12416589993)) (node (lf 44535523156041) (lf 91270471270436) (lf 44535523156041) (lf 44535523156041)) (lf 1728691)) (node (node (lf 42334217805837) (lf 1135024762768031830) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538661720085) (lf 15234875406) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 15571075176) (lf 122609976533143) (lf 122609976533143)) (lf 3383707)) (node (node (lf 10256777027746147745798) (lf 1026933971449659420) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 68723570745373) (lf 1044959922079203408) (lf 68723570745373) (lf 68723570745373)) (lf 843875) (lf 3178821)) (node (node (lf 122056529363094) (lf 7896044228741662457902) (lf 122056529363094) (lf 122056529363094)) (node (lf 7047159881) (lf 107761669537806) (lf 7047159881) (lf 7047159881)) (lf 1941613) (lf 3473789))) (node (node (node (lf 1613957) (lf 1144013270325116980) (lf 1613957) (lf 1613957)) (node (lf 33538393350157) (lf 9371909873022863589454) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101206729) (lf 14899527718) (lf 15101206729) (lf 15101206729)) (lf 974951)) (node (node (lf 13892706443) (lf 1144052852743716988) (lf 13892706443) (lf 13892706443)) (node (lf 9002857885867424645268) (lf 16845586458) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 12691792317210438467608) (lf 3326223)) (node (node (lf 2214797333) (lf 1144040757645852700) (lf 2214797333) (lf 2214797333)) (node (lf 12617908384) (lf 5903624713299868942348) (lf 12617908384) (lf 12617908384)) (lf 57731273252903) (lf 3408215)) (node (node (lf 15100813457) (lf 8486511175887282241582) (lf 15100813457) (lf 15100813457)) (node (lf 614411) (lf 101165002326036) (lf 614411) (lf 614411)) (lf 7449927727) (lf 98965106622492))) (node (node (node (lf 1253511) (lf 1135009369000722439) (lf 1253511) (lf 1253511)) (node (lf 792729753094504590) (lf 9371972933313251541088) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14832836805) (lf 14765457464) (lf 14832836805) (lf 14832836805)) (lf 2072827)) (node (node (lf 11879456911) (lf 927837185984806940) (lf 11879456911) (lf 11879456911)) (node (lf 1405154423310975000) (lf 1022420480512458788) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 16980353229) (lf 3211553)) (node (node (lf 7969822190145161576596) (lf 1008908577555300396) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13758963909) (lf 999889286625263628) (lf 13758963909) (lf 13758963909)) (lf 7047258153) (lf 3490145)) (node (node (lf 1026919682161262724) (lf 9298086853637220974644) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 121510062301381) (lf 120956345892886) (lf 121510062301381) (lf 121510062301381)) (lf 15906513073) (lf 138547525812252))) (node (node (node (lf 1812045835) (lf 1026933973664432206) (lf 1812045835) (lf 1812045835)) (node (lf 3959857203) (lf 1130506869958737932) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 13959299134) (lf 47834326425623) (lf 47834326425623)) (lf 1720444884563640382)) (node (node (lf 10403111059) (lf 918836583665713180) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 15235219512) (lf 102816351084699) (lf 102816351084699)) (lf 1585320401054597152) (lf 3178809)) (node (node (lf 33537319477269) (lf 1135024762163740716) (lf 33537319477269) (lf 33537319477269)) (node (lf 127008023109831) (lf 122060555780108) (lf 127008023109831) (lf 127008023109831)) (lf 13355938164704931299370) (lf 3424627)) (node (node (lf 3288670247) (lf 9298077849736501100602) (lf 3288670247) (lf 3288670247)) (node (lf 122609573945547) (lf 122060555894810) (lf 122609573945547) (lf 122609573945547)) (lf 811059) (lf 139646903238700))))) (node (node (node (node (node (lf 548871) (lf 837765197128482862) (lf 548871) (lf 548871)) (node (lf 7046766629) (lf 9371873833230728282170) (lf 7046766629) (lf 7046766629)) (node (lf 113813078204559) (lf 96767761055776) (lf 113813078204559) (lf 113813078204559)) (lf 2007267)) (node (node (lf 10403029131) (lf 1135020364855738446) (lf 10403029131) (lf 10403029131)) (node (lf 12148170915) (lf 124809469067276) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 14765555780) (lf 119311441748167) (lf 119311441748167)) (lf 140204511772910)) (node (node (lf 7748434236364146507923) (lf 1035930175722176540) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126002723126591642) (lf 1022435875286089788) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 123710025113761) (lf 3359035)) (node (node (lf 10805797015) (lf 1135032458745249836) (lf 10805797015) (lf 10805797015)) (node (lf 8486466157489704943750) (lf 87970459942926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1941675) (lf 3408249))) (node (node (node (lf 1597587) (lf 918833288956182580) (lf 1597587) (lf 1597587)) (node (lf 3020251171) (lf 8265105227498765598796) (lf 3020251171) (lf 3020251171)) (node (lf 12396576851988690042896) (lf 103365099356196) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 958517)) (node (node (lf 79174300680324) (lf 1035951068523839584) (lf 79174300680324) (lf 79174300680324)) (node (lf 103915996995733) (lf 1044959918052671508) (lf 103915996995733) (lf 103915996995733)) (lf 9076798002144061571222) (lf 3293449)) (node (node (lf 14429659287) (lf 1026938369496236060) (lf 14429659287) (lf 14429659287)) (node (lf 138551150198964) (lf 14496325720) (lf 138551150198964) (lf 138551150198964)) (lf 1876069) (lf 3162439)) (node (node (lf 53328528777241) (lf 9371783754641110941742) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027399365) (lf 14899331086) (lf 14027399365) (lf 14027399365)) (lf 8389500973) (lf 3408255))) (node (node (node (lf 1171591) (lf 927843786745823290) (lf 1171591) (lf 1171591)) (node (lf 1433647) (lf 9298194954321929224270) (lf 1433647) (lf 1433647)) (node (lf 680003) (lf 7969876242132420296752) (lf 680003) (lf 680003)) (lf 17114783975)) (node (node (lf 2214731791) (lf 112155286667292) (lf 2214731791) (lf 2214731791)) (node (lf 16577405079) (lf 1022420480244023328) (lf 16577405079) (lf 16577405079)) (lf 123709622509721) (lf 3162391)) (node (node (lf 5973155865) (lf 1026916379263352876) (lf 5973155865) (lf 5973155865)) (node (lf 13624713411) (lf 81373255860236) (lf 13624713411) (lf 13624713411)) (lf 128108608413863) (lf 3277145)) (node (node (lf 11476983971) (lf 7600896326860307644468) (lf 11476983971) (lf 11476983971)) (node (lf 13893197963) (lf 9932619796) (lf 13893197963) (lf 13893197963)) (lf 2089199) (lf 112159246352412))) (node (node (node (lf 1384581) (lf 963882479369502796) (lf 1384581) (lf 1384581)) (node (lf 1071952929991475342) (lf 9372081021903331885156) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443449493) (lf 114361826410556) (lf 16443449493) (lf 16443449493)) (lf 1711436585663037500)) (node (node (lf 11879587985) (lf 1135002771930857500) (lf 11879587985) (lf 11879587985)) (node (lf 12416622745) (lf 16845668388) (lf 12416622745) (lf 12416622745)) (lf 17114603743) (lf 3227943)) (node (node (lf 10404224881745549475850) (lf 963882476215304236) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1630279) (lf 999900281741705228) (lf 1630279) (lf 1630279)) (lf 15638241449) (lf 3457381)) (node (node (lf 10847144907794660253702) (lf 9371909858729212428340) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8707854109071898132676) (lf 6936696432321592819738) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130857723101360) (lf 98964972404780)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963865983540641797) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 9371909862027747311674) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092566125297862) (lf 10737926176) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023651)) (node (node (lf 11476787339) (lf 1144027564110495822) (lf 11476787339) (lf 11476787339)) (node (lf 12550824099) (lf 16845471756) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 14765654096) (lf 135804250415303) (lf 135804250415303)) (lf 3162371)) (node (node (lf 83417800140907063963435012) (lf 963882476215304220) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570860085) (lf 16845865020) (lf 68723570860085) (lf 68723570860085)) (lf 123709622460577) (lf 3506491)) (node (node (lf 14966595735) (lf 1144052852273938476) (lf 14966595735) (lf 14966595735)) (node (lf 5973286983) (lf 999895883829346318) (lf 5973286983) (lf 5973286983)) (lf 1958059) (lf 3506553))) (node (node (node (lf 106501) (lf 963869285229969460) (lf 106501) (lf 106501)) (node (lf 12550791339) (lf 9371954907919625748556) (lf 12550791339) (lf 12550791339)) (node (lf 114912858316945) (lf 122060555976740) (lf 114912858316945) (lf 114912858316945)) (lf 16980549861)) (node (node (lf 1171471) (lf 1035953267547095140) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 124809469149206) (lf 103915996881045) (lf 103915996881045)) (lf 1777753) (lf 3244301)) (node (node (lf 14429642899) (lf 1026943867054456860) (lf 14429642899) (lf 14429642899)) (node (lf 12685090993) (lf 2056412) (lf 12685090993) (lf 12685090993)) (lf 107598678076771388835266596) (lf 3375437)) (node (node (lf 1297089471455625232) (lf 7896134300734210031662) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15638077641) (lf 6936669407425293664276) (lf 15638077641) (lf 15638077641)) (lf 1941709) (lf 95666437472263))) (node (node (node (lf 139269) (lf 1008908580172857402) (lf 139269) (lf 139269)) (node (lf 34637770711055) (lf 9371954913417183887446) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728659) (lf 118759067680816) (lf 1728659) (lf 1728659)) (lf 2023655)) (node (node (lf 3288473613) (lf 125351036813340) (lf 3288473613) (lf 3288473613)) (node (lf 135252279705766) (lf 1022431475360464928) (lf 135252279705766) (lf 135252279705766)) (lf 23220338762) (lf 3293463)) (node (node (lf 14563877015) (lf 963869282075574316) (lf 14563877015) (lf 14563877015)) (node (lf 1613893) (lf 990876589812301836) (lf 1613893) (lf 1613893)) (lf 9076870068535266394278) (lf 3473755)) (node (node (lf 55528894341157) (lf 9371783757939645825076) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 14899380244) (lf 44535388872717) (lf 44535388872717)) (lf 16040911055) (lf 123154362794012))) (node (node (node (lf 1646737) (lf 1135019264605519877) (lf 1646737) (lf 1646737)) (node (lf 11879702697) (lf 1022399588180606988) (lf 11879702697) (lf 11879702697)) (node (lf 990910679371776148) (lf 14765490236) (lf 990910679371776148) (lf 990910679371776148)) (lf 139104664395965)) (node (node (lf 1543675923) (lf 927840484519739420) (lf 1543675923) (lf 1543675923)) (node (lf 11584834534455804051498) (lf 1044959919260631078) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 17114587343) (lf 3457325)) (node (node (lf 18143888236565) (lf 963883575726948396) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821732469624815622) (lf 103363488743436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 892971) (lf 3391851)) (node (node (lf 11745419427) (lf 9371972909123995729972) (lf 11745419427) (lf 11745419427)) (node (lf 8707854107422429315212) (lf 96767358402586) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 958563) (lf 113258623778860)))) (node (node (node (node (lf 1597573) (lf 1008901983103090734) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 9371954898024021098554) (lf 11879653541) (lf 11879653541)) (node (lf 8781650092566125265038) (lf 14765260832) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2056371)) (node (node (lf 7453250302387237781643) (lf 1035945570965700694) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286629) (lf 1022425976594284558) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976631447) (lf 14899937368) (lf 122609976631447) (lf 122609976631447)) (lf 3326211)) (node (node (lf 810731505810817156) (lf 1144026463994478620) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661785629) (lf 1044959921408114758) (lf 33538661785629) (lf 33538661785629)) (lf 1013431976446263456) (lf 3309887)) (node (node (lf 14966546575) (lf 9297969756748374245422) (lf 14966546575) (lf 14966546575)) (node (lf 7047028805) (lf 103363622961166) (lf 7047028805) (lf 7047028805)) (lf 2056363) (lf 3391869))) (node (node (node (lf 1155205) (lf 1135006071070359604) (lf 1155205) (lf 1155205)) (node (lf 837765199679471754) (lf 8412679181188222074958) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027432137) (lf 96768163708966) (lf 14027432137) (lf 14027432137)) (lf 16443547829)) (node (node (lf 11745239183) (lf 1144039658738401380) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424759956) (lf 1022405086678351898) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 5973401625) (lf 3244303)) (node (node (lf 2214797335) (lf 1135032458745249820) (lf 2214797335) (lf 2214797335)) (node (lf 103366442483872) (lf 15571116136) (lf 103366442483872) (lf 103366442483872)) (lf 9003056068993060733092) (lf 3244369)) (node (node (lf 1319057) (lf 8486466139891008454702) (lf 1319057) (lf 1319057)) (node (lf 630859) (lf 87970862596116) (lf 630859) (lf 630859)) (lf 1957999) (lf 95666437472284))) (node (node (node (lf 598033) (lf 1035930177937129530) (lf 598033) (lf 598033)) (node (lf 131403519221927) (lf 9371981935014948159574) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564352197) (lf 127555160834096) (lf 14564352197) (lf 14564352197)) (lf 1693418338862825528)) (node (node (lf 5436219409) (lf 810743593928343580) (lf 5436219409) (lf 5436219409)) (node (lf 1515577) (lf 15235022880) (lf 1515577) (lf 1515577)) (lf 190221015138330) (lf 3375389)) (node (node (lf 12416458905) (lf 1144013269854748716) (lf 12416458905) (lf 12416458905)) (node (lf 11953940559313576148996) (lf 87970325725196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7047274597) (lf 3375457)) (node (node (lf 810740302977712260) (lf 9371864822732938641460) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121510062301387) (lf 990895282181341206) (lf 121510062301387) (lf 121510062301387)) (lf 16040714415) (lf 138546786828293))) (node (node (node (lf 7379454317793767374980) (lf 963883578881130574) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450153) (lf 1022408384273760268) (lf 1450153) (lf 1450153)) (node (lf 1098999269854576788) (lf 122059078811710) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 1139548160517701820)) (node (node (lf 10403094675) (lf 1035926877187244060) (lf 10403094675) (lf 10403094675)) (node (lf 11584834533905444192282) (lf 16845766704) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 193520556769360) (lf 3309873)) (node (node (lf 33537051025429) (lf 1008923970718318636) (lf 33537051025429) (lf 33537051025429)) (node (lf 118211393151171) (lf 114358605185036) (lf 118211393151171) (lf 118211393151171)) (lf 811083) (lf 3285391)) (node (node (lf 8486285992611741450374) (lf 7896125300132025040954) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920481182758551622) (lf 120956614328346) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 974931) (lf 125353386082348)))) (node (node (node (node (lf 1204363) (lf 1135002772535476270) (lf 1204363) (lf 1204363)) (node (lf 15637815465) (lf 9372080998813587701818) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412365) (lf 999895885305741348) (lf 53331750412365) (lf 53331750412365)) (lf 9224480056518695862450)) (node (node (lf 80999653353768227677749252) (lf 1135024762163740679) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 93089501971846011145191444) (lf 16845488142) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 135804653068439) (lf 3178761)) (node (node (lf 1252047977019793414) (lf 1035941170838618140) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12685107381) (lf 15235416144) (lf 12685107381) (lf 12685107381)) (lf 1876195) (lf 3195205)) (node (node (lf 122056529363086) (lf 8264979110216524578862) (lf 122056529363086) (lf 122056529363086)) (node (lf 13490512069) (lf 108861181181966) (lf 13490512069) (lf 13490512069)) (lf 8389501029) (lf 3506557))) (node (node (node (lf 122887) (lf 1144013269854748679) (lf 122887) (lf 122887)) (node (lf 33538124849165) (lf 8486511193479468286030) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101206673) (lf 101166881374256) (lf 15101206673) (lf 15101206673)) (lf 974935)) (node (node (lf 13892968591) (lf 1144052852877934716) (lf 13892968591) (lf 13892968591)) (node (lf 12416606375) (lf 1022407286104293408) (lf 12416606375) (lf 12416606375)) (lf 15101272279) (lf 3178773)) (node (node (lf 3825410069) (lf 1144052852273938460) (lf 3825410069) (lf 3825410069)) (node (lf 12349472928) (lf 6051198665889813790732) (lf 12349472928) (lf 12349472928)) (lf 108203214782563847118798918) (lf 3424599)) (node (node (lf 1335331) (lf 9298167915131978907694) (lf 1335331) (lf 1335331)) (node (lf 13893214411) (lf 990895282047123476) (lf 13893214411) (lf 13893214411)) (lf 8523735119) (lf 102258473926661))) (node (node (node (lf 1384583) (lf 1135009369739460666) (lf 1384583) (lf 1384583)) (node (lf 1071953480082866342) (lf 9298194964217533874272) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16443482329) (lf 14899675192) (lf 16443482329) (lf 16443482329)) (lf 2089211)) (node (node (lf 14026940559) (lf 963865983540641820) (lf 14026940559) (lf 14026940559)) (node (lf 1515701) (lf 1022424878559035428) (lf 1515701) (lf 1515701)) (lf 138553499295948) (lf 3244321)) (node (node (lf 1269787) (lf 1026922976333217836) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 8560027917512914272268) (lf 125907840344261) (lf 125907840344261)) (lf 15638257893) (lf 3514795)) (node (node (lf 1026919682362613892) (lf 9371873829932193398836) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 114912724033677) (lf 114359276273686) (lf 114912724033677) (lf 114912724033677)) (lf 15638077617) (lf 139646903238684))) (node (node (node (lf 2885787659) (lf 1035941172919189582) (lf 2885787659) (lf 2885787659)) (node (lf 3959840803) (lf 1022425976460066828) (lf 3959840803) (lf 3959840803)) (node (lf 12618104419557713788998) (lf 120960775290942) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 210015244697662)) (node (node (lf 12013723795) (lf 927843783054671900) (lf 12013723795) (lf 12013723795)) (node (lf 1126003273486450858) (lf 16845832248) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 123710025212121) (lf 3211577)) (node (node (lf 33537319477261) (lf 1144031961552699436) (lf 33537319477261) (lf 33537319477261)) (node (lf 7896134315035445444742) (lf 14765096972) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1958125) (lf 3473779)) (node (node (lf 3825541159) (lf 9371864826031473524794) (lf 3825541159) (lf 3825541159)) (node (lf 122609573945543) (lf 14765211674) (lf 122609573945543) (lf 122609573945543)) (lf 679987) (lf 139647037456428))))) (node (node (node (node (node (lf 155659) (lf 837765192095219719) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 8265105217603160948794) (lf 3825606697) (lf 3825606697)) (node (lf 122609439694991) (lf 101165807632416) (lf 122609439694991) (lf 122609439694991)) (lf 2007251)) (node (node (lf 11476770955) (lf 1144027563506122757) (lf 11476770955) (lf 11476770955)) (node (lf 1532083) (lf 1044959917515800588) (lf 1532083) (lf 1532083)) (node (lf 122610110881991) (lf 14899773508) (lf 122610110881991) (lf 122610110881991)) (lf 140204511772894)) (node (node (lf 1220629) (lf 1135009369000722460) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 124809469460540) (lf 1548349) (lf 1548349)) (lf 123709890961617) (lf 3391803)) (node (node (lf 10805797007) (lf 1144039658134208556) (lf 10805797007) (lf 10805797007)) (node (lf 1646665) (lf 90169483231246) (lf 1646665) (lf 1646665)) (lf 1958115) (lf 3424633))) (node (node (node (lf 1597603) (lf 927840484519739397) (lf 1597603) (lf 1597603)) (node (lf 3959791659) (lf 9298122895628379537484) (lf 3959791659) (lf 3959791659)) (node (lf 12396644407632502259728) (lf 122056797044772) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 8389566565)) (node (node (lf 918813498284261508) (lf 1135030260326170720) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 99517816152213) (lf 1022405086409916438) (lf 99517816152213) (lf 99517816152213)) (lf 9076770979996205891734) (lf 3326217)) (node (node (lf 14429659287) (lf 1035945568885194780) (lf 14429659287) (lf 14429659287)) (node (lf 69823216705583) (lf 15235481688) (lf 69823216705583) (lf 69823216705583)) (lf 57731139018789) (lf 3211591)) (node (node (lf 53328528777233) (lf 7600977388355065577518) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564270277) (lf 127552879132686) (lf 14564270277) (lf 14564270277)) (lf 7315497005) (lf 3441023))) (node (node (node (lf 1237127) (lf 927843783054671879) (lf 1237127) (lf 1237127)) (node (lf 34637904994343) (lf 9372081009808703979598) (lf 34637904994343) (lf 34637904994343)) (node (lf 679955) (lf 107763951239216) (lf 679955) (lf 679955)) (lf 17114783959)) (node (node (lf 3288473615) (lf 113254932512796) (lf 3288473615) (lf 3288473615)) (node (lf 12013854871) (lf 1130506871300915232) (lf 12013854871) (lf 12013854871)) (lf 15101272265) (lf 3211543)) (node (node (lf 10268893333) (lf 1135002771930857516) (lf 10268893333) (lf 10268893333)) (node (lf 13624729795) (lf 82472767504396) (lf 13624729795) (lf 13624729795)) (lf 131407143297191) (lf 3359067)) (node (node (lf 1351717) (lf 7896044232040197341236) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 999913476418306068) (lf 927853687049044106) (lf 927853687049044106)) (lf 1958095) (lf 113258623778844))) (node (node (node (lf 1646725) (lf 1008918475643289676) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 9372081023002843512934) (lf 1450033) (lf 1450033)) (node (lf 14832672917) (lf 990910677894496316) (lf 14832672917) (lf 14832672917)) (lf 208915598835772)) (node (node (lf 14027071633) (lf 1144009971319816220) (lf 14027071633) (lf 14027071633)) (node (lf 1531963) (lf 1022418281623388198) (lf 1531963) (lf 1531963)) (lf 140202699579599) (lf 3309863)) (node (node (lf 12550627475) (lf 1008918473160097836) (lf 12550627475) (lf 12550627475)) (node (lf 56630687948871) (lf 101164465455116) (lf 56630687948871) (lf 56630687948871)) (lf 1049465172316979368) (lf 3424615)) (node (node (lf 11342766243) (lf 8486511179185817124916) (lf 11342766243) (lf 11342766243)) (node (lf 8117504253868195217548) (lf 990879889286758426) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 130857454665904) (lf 102263507337260)))) (node (node (node (node (lf 1138821) (lf 963865986695086126) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 8412724206189379584058) (lf 11879653543) (lf 11879653543)) (node (lf 8191291231262545068174) (lf 999913477223612448) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2023635)) (node (node (lf 13624270987) (lf 1008923973201428566) (lf 13624270987) (lf 13624270987)) (node (lf 12550824083) (lf 1022405085873045518) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 14899871824) (lf 119311441649815) (lf 119311441649815)) (lf 3195139)) (node (node (lf 10182728842672787832836) (lf 1008918473160097820) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064438813) (lf 15235317828) (lf 33539064438813) (lf 33539064438813)) (lf 8302034753247350751392) (lf 3522875)) (node (node (lf 14966595727) (lf 7600869301964008489006) (lf 14966595727) (lf 14966595727)) (node (lf 7047028807) (lf 96766553096206) (lf 7047028807) (lf 7047028807)) (lf 1859787) (lf 3187075))) (node (node (node (lf 172037) (lf 1026919680013271092) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 9298194953222417596492) (lf 11745452171) (lf 11745452171)) (node (lf 15101206735) (lf 14765293604) (lf 15101206735) (lf 15101206735)) (lf 2072821)) (node (node (lf 9961448974183116652550) (lf 1035953267681312868) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702322458773) (lf 1044959918186889238) (lf 134702322458773) (lf 134702322458773)) (lf 53332287348809) (lf 3260685)) (node (node (lf 1761431) (lf 1035951066443415580) (lf 1761431) (lf 1761431)) (node (lf 12685090977) (lf 127558584352872) (lf 12685090977) (lf 12685090977)) (lf 134705812644005) (lf 3457357)) (node (node (lf 10625756950164750401552) (lf 9298086850338686091310) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15638143177) (lf 84672327663636) (lf 15638143177) (lf 15638143177)) (lf 16980484325) (lf 138547391594503))) (node (node (node (lf 335877) (lf 1026922978548154426) (lf 335877) (lf 335877)) (node (lf 97318524510375) (lf 9298185951520720978006) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134467) (lf 122060556075056) (lf 14430134467) (lf 14430134467)) (lf 2023639)) (node (node (lf 5435957261) (lf 126450682658844) (lf 5435957261) (lf 5435957261)) (node (lf 135252279705750) (lf 1022435873407041568) (lf 135252279705750) (lf 135252279705750)) (lf 23220338714) (lf 3326231)) (node (node (lf 10805780629) (lf 1008905279020367916) (lf 10805780629) (lf 10805780629)) (node (lf 55530505150531) (lf 84671790792716) (lf 55530505150531) (lf 55530505150531)) (lf 8781695141208057757862) (lf 3490139)) (node (node (lf 88253503491431971867082756) (lf 7600977391653600460852) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124497688531386436) (lf 87970996813846) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16040911023) (lf 125353251864604))) (node (node (node (lf 1384601) (lf 1135019265209892940) (lf 1384601) (lf 1384601)) (node (lf 11879702697) (lf 1022401787203895308) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269854691476) (lf 14899707964) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 1139548161054703836)) (node (node (lf 1812111379) (lf 963869282075574300) (lf 1812111379) (lf 1812111379)) (node (lf 11584834534455804051482) (lf 15235072038) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1144037465621446862) (lf 3522861)) (node (node (lf 18143888236557) (lf 1026933971449659436) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768159698950) (lf 9395748876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 909411) (lf 3441003)) (node (node (lf 127005338427555) (lf 9298194940028278063156) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854109071898083468) (lf 101165404979226) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 958547) (lf 117656670355500)))) (node (node (node (node (lf 1138823) (lf 1026916381478387758) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 9298185936127558189114) (lf 12416524453) (lf 12416524453)) (node (lf 8781650092016033906830) (lf 14899478560) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1859795)) (node (node (lf 1155085) (lf 1035945571099918422) (lf 1155085) (lf 1155085)) (node (lf 33538930286613) (lf 1022431474152505358) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 1818844) (lf 118211661586583) (lf 118211661586583)) (lf 3416479)) (node (node (lf 1237015) (lf 963883575726948380) (lf 1237015) (lf 1237015)) (node (lf 68723570810925) (lf 15235334214) (lf 68723570810925) (lf 68723570810925)) (lf 1013430876934635680) (lf 3350935)) (node (node (lf 14966513807) (lf 9371756733043346669614) (lf 14966513807) (lf 14966513807)) (node (lf 5973352521) (lf 122055320649742) (lf 5973352521) (lf 5973352521)) (lf 1663147) (lf 3416479))) (node (node (node (lf 1220741) (lf 1135006070465789959) (lf 1220741) (lf 1220741)) (node (lf 33538393350181) (lf 8486466157483194499150) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101206733) (lf 103365233573926) (lf 15101206733) (lf 15101206733)) (lf 2007221)) (node (node (lf 13892722831) (lf 1135033558861054054) (lf 13892722831) (lf 13892722831)) (node (lf 9002839869819446395028) (lf 1022420479841370138) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510288969) (lf 3260687)) (node (node (lf 3825410071) (lf 1144039658134208540) (lf 3825410071) (lf 3825410071)) (node (lf 12617973936) (lf 78074720927756) (lf 12617973936) (lf 12617973936)) (lf 9003074083391570215076) (lf 3260753)) (node (node (lf 1843361) (lf 9298122879135705120814) (lf 1843361) (lf 1843361)) (node (lf 647243) (lf 90169885884436) (lf 647243) (lf 647243)) (lf 8523735143) (lf 95666571690012))) (node (node (node (lf 79791760605869320014184452) (lf 1135009369000722437) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131403519221903) (lf 9372081014206750490710) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564352149) (lf 103366441533496) (lf 14564352149) (lf 14564352149)) (lf 1693418338862694456)) (node (node (lf 9731956877) (lf 837765192095219740) (lf 9731956877) (lf 9731956877)) (node (lf 3825639465) (lf 16845635616) (lf 3825639465) (lf 3825639465)) (lf 15101305037) (lf 3490077)) (node (node (lf 14563942553) (lf 927843783054671916) (lf 14563942553) (lf 14563942553)) (node (lf 13758931139) (lf 6936714439023520940044) (lf 13758931139) (lf 13758931139)) (lf 7047274537) (lf 3408225)) (node (node (lf 1026913085091496068) (lf 7896134304032744914996) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912724082829) (lf 999902481436082198) (lf 114912724082829) (lf 114912724082829)) (lf 16040730801) (lf 138547391594524))) (node (node (node (lf 1138699) (lf 963883579015348302) (lf 1138699) (lf 1138699)) (node (lf 1450129) (lf 1022413881831981068) (lf 1450129) (lf 1450129)) (node (lf 1761367) (lf 120960238354494) (lf 1761367) (lf 1761367)) (lf 2089087)) (node (node (lf 12013707411) (lf 1135006070465789980) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648923) (lf 1022435875017654328) (lf 103916399648923) (lf 103916399648923)) (lf 193520556769312) (lf 3424565)) (node (node (lf 33537051025421) (lf 1026938369496236076) (lf 33537051025421) (lf 33537051025421)) (node (lf 127007486173379) (lf 8560262104693537964044) (lf 127007486173379) (lf 127007486173379)) (lf 811051) (lf 3482023)) (node (node (lf 1384489) (lf 8265060181606887161914) (lf 1384489) (lf 1384489)) (node (lf 12322920481182758551566) (lf 114359544709146) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 974899) (lf 126452763508780)))) (node (node (node (node (lf 1335435) (lf 1135002771930857479) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 7896134317226884448332) (lf 15637881001) (lf 15637881001)) (node (lf 53331750412361) (lf 96768029491236) (lf 53331750412361) (lf 53331750412361)) (lf 2007157)) (node (node (lf 81000833945388945089052676) (lf 1135024762902249558) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93091568025198314593337380) (lf 1022401787740766228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 135804116066455) (lf 3211529)) (node (node (lf 1252047976952643590) (lf 1135020364117164060) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 16980091067) (lf 16846028880) (lf 16980091067) (lf 16980091067)) (lf 1892579) (lf 3227973)) (node (node (lf 122056529330318) (lf 8412553062806469427246) (lf 122056529330318) (lf 122056529330318)) (node (lf 14027399367) (lf 114358739402766) (lf 14027399367) (lf 14027399367)) (lf 7315693645) (lf 3539325))) (node (node (node (lf 188423) (lf 918836587491065914) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651620) (lf 9298167932724164952142) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8265082710607389065360) (lf 999902483180912688) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8523800679)) (node (node (lf 7600842263877932630150) (lf 95660598984732) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416606359) (lf 1022408385615937568) (lf 12416606359) (lf 12416606359)) (lf 14564384969) (lf 3195157)) (node (node (lf 5972893717) (lf 837765192095219756) (lf 5972893717) (lf 5972893717)) (node (lf 1597507) (lf 6936642381429482881036) (lf 1597507) (lf 1597507)) (lf 108203214782563847118798886) (lf 3490135)) (node (node (lf 2617548835) (lf 9298194936729743179822) (lf 2617548835) (lf 2617548835)) (node (lf 13758980291) (lf 999902481301864468) (lf 13758980291) (lf 13758980291)) (lf 8523735087) (lf 102263507337244))) (node (node (node (lf 1646727) (lf 1144016568860000314) (lf 1646727) (lf 1646727)) (node (lf 8781442908838841073806) (lf 9372081019704308629600) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832836757) (lf 12616974396) (lf 14832836757) (lf 14832836757)) (lf 2056379)) (node (node (lf 10805715085) (lf 1008901980485435420) (lf 10805715085) (lf 10805715085)) (node (lf 1515689) (lf 1022431475628900388) (lf 1515689) (lf 1515689)) (lf 123710025162959) (lf 3277089)) (node (node (lf 1946378251) (lf 1035930175722176556) (lf 1946378251) (lf 1946378251)) (node (lf 15369576645) (lf 90169349013516) (lf 15369576645) (lf 15369576645)) (lf 15638257865) (lf 3375461)) (node (node (lf 1368103) (lf 8265105214304626065460) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 118757322850326) (lf 121510062301325) (lf 121510062301325)) (lf 130857723298000) (lf 139646432673799))) (node (node (node (lf 1812062219) (lf 1135020364117164037) (lf 1812062219) (lf 1812062219)) (node (lf 3959840787) (lf 1022431474018287628) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419557713788950) (lf 14496235582) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 210015244632126)) (node (node (lf 14161207443) (lf 963872580610506780) (lf 14161207443) (lf 14161207443)) (node (lf 1126003273486450842) (lf 1022424880169648188) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 123710025212113) (lf 3227961)) (node (node (lf 33537050976269) (lf 1135030259721961516) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486430125394151096454) (lf 14899314700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941731) (lf 3506547)) (node (node (lf 7046766631) (lf 7896134307331279798330) (lf 7046766631) (lf 7046766631)) (node (lf 114912858267791) (lf 14899429402) (lf 114912858267791) (lf 114912858267791)) (lf 13651122103079349665842) (lf 810743599364210734))))) (node (node (node (node (node (lf 548875) (lf 918829990421299246) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 8486466146488078221370) (lf 7046832169) (lf 7046832169)) (node (lf 122609439662223) (lf 990895282852429856) (lf 122609439662223) (lf 122609439662223)) (lf 2007219)) (node (node (lf 13624254603) (lf 1144027563976278094) (lf 13624254603) (lf 13624254603)) (node (lf 1466531) (lf 9396051980) (lf 1466531) (lf 1466531)) (node (lf 135804653084887) (lf 14765572166) (lf 135804653084887) (lf 135804653084887)) (lf 140204511707358)) (node (node (lf 29139004465171) (lf 1144016568389681180) (lf 29139004465171) (lf 29139004465171)) (node (lf 33539064504365) (lf 1044959920737026108) (lf 33539064504365) (lf 33539064504365)) (lf 123709890961569) (lf 3440955)) (node (node (lf 14966595739) (lf 1135033558256893996) (lf 14966595739) (lf 14966595739)) (node (lf 4899528773) (lf 999890386271125518) (lf 4899528773) (lf 4899528773)) (lf 2056431) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 927840488210939956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 9371909871923351961676) (lf 3959808043) (lf 3959808043)) (node (lf 123709085573325) (lf 11006361636) (lf 123709085573325) (lf 123709085573325)) (lf 8389566517)) (node (node (lf 112159649513604) (lf 1135030260460388448) (lf 112159649513604) (lf 112159649513604)) (node (lf 103916265447573) (lf 1022418280549646358) (lf 103916265447573) (lf 103916265447573)) (lf 9076798002144061472918) (lf 3178765)) (node (node (lf 1237139) (lf 1135024762163740700) (lf 1237139) (lf 1237139)) (node (lf 174826577149998) (lf 16846094424) (lf 174826577149998) (lf 174826577149998)) (lf 107598678076773038304280644) (lf 3260743)) (node (node (lf 1297054836503805968) (lf 7896125293534955274286) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 15638012101) (lf 82473304375316) (lf 15638012101) (lf 15638012101)) (lf 1941733) (lf 3473791))) (node (node (node (lf 1368199) (lf 927843786880041018) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 8486511197877514797142) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761491) (lf 108863462883376) (lf 1761491) (lf 1761491)) (lf 2089207)) (node (node (lf 5435957263) (lf 117653515894812) (lf 5435957263) (lf 5435957263)) (node (lf 16577257623) (lf 1022424878290599968) (lf 16577257623) (lf 16577257623)) (lf 15101272217) (lf 3227927)) (node (node (lf 10805780631) (lf 837768490630152236) (lf 10805780631) (lf 10805780631)) (node (lf 14161600707) (lf 5903651734897633214476) (lf 14161600707) (lf 14161600707)) (lf 135805189808295) (lf 3391835)) (node (node (lf 29140078338083) (lf 8264979113515059462196) (lf 29140078338083) (lf 29140078338083)) (node (lf 1679437) (lf 114359142055956) (lf 1679437) (lf 1679437)) (lf 1958063) (lf 113258757996572))) (node (node (node (lf 1253521) (lf 1026932874152804428) (lf 1253521) (lf 1253521)) (node (lf 26941189365801) (lf 1022395190134030348) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443482261) (lf 118759872987196) (lf 16443482261) (lf 16443482261)) (lf 208915598770236)) (node (node (lf 14027202705) (lf 837768490630152220) (lf 14027202705) (lf 14027202705)) (node (lf 34638710399003) (lf 1022420480646676518) (lf 34638710399003) (lf 34638710399003)) (lf 14967038159) (lf 3375405)) (node (node (lf 12550627467) (lf 1135019264605519916) (lf 12550627467) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 990895281510252556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 909421) (lf 3457383)) (node (node (lf 11745435815) (lf 9298167918430513791028) (lf 11745435815) (lf 11745435815)) (node (lf 8707800064226900869260) (lf 87971265249306) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 129757943038128) (lf 102263641554988)))) (node (node (node (node (lf 1204357) (lf 963865983540641799) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 8486511182484352008250) (lf 12416524455) (lf 12416524455)) (node (lf 8781587041621250719886) (lf 118757993938976) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2023603)) (node (node (lf 11476885643) (lf 1026938371710943318) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 1022413881966198798) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 122060556402776) (lf 135804250415255) (lf 135804250415255)) (lf 3227907)) (node (node (lf 10182836929063844724740) (lf 1035940071326973980) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570860077) (lf 16845930564) (lf 68723570860077) (lf 68723570860077)) (lf 1013431976714764448) (lf 3162431)) (node (node (lf 10403111055) (lf 7896017207143898185774) (lf 10403111055) (lf 10403111055)) (node (lf 5436416069) (lf 101164599672846) (lf 5436416069) (lf 5436416069)) (lf 1859755) (lf 3219847))) (node (node (node (lf 303109) (lf 1026919677798285319) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 9372081008709192351820) (lf 12550758563) (lf 12550758563)) (node (lf 123709085573265) (lf 14899511332) (lf 123709085573265) (lf 123709085573265)) (lf 16980549813)) (node (node (lf 9961593089371192508422) (lf 1135032459349426276) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 6936804533563976614036) (lf 15234940950) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6510288983) (lf 3162383)) (node (node (lf 1253401) (lf 1135030259721961500) (lf 1253401) (lf 1253401)) (node (lf 12685025441) (lf 1859806) (lf 12685025441) (lf 12685025441)) (lf 9003074085041039229124) (lf 3457359)) (node (node (lf 1319065) (lf 8265105211006091182126) (lf 1319065) (lf 1319065)) (node (lf 1663051) (lf 6936696429023057936404) (lf 1663051) (lf 1663051)) (lf 15906676941) (lf 8925839388))) (node (node (node (lf 204817) (lf 1026922978682372154) (lf 204817) (lf 204817)) (node (lf 97318524510351) (lf 9371972927815693402198) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134419) (lf 14765391920) (lf 14430134419) (lf 14430134419)) (lf 7047159865)) (node (node (lf 3288604689) (lf 138546786959388) (lf 3288604689) (lf 3288604689)) (node (lf 135252279607446) (lf 124809335013408) (lf 135252279607446) (lf 135252279607446)) (lf 23220273178) (lf 3195163)) (node (node (lf 12416393365) (lf 1026919677798285356) (lf 12416393365) (lf 12416393365)) (node (lf 55530505183301) (lf 6936696424625011425292) (lf 55530505183301) (lf 55530505183301)) (lf 9076870067985174806694) (lf 3539291)) (node (node (lf 125906229436579) (lf 7896125296833490157620) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124497688531386380) (lf 90170020102166) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 17114718415) (lf 125353386082332))) (node (node (node (lf 1646745) (lf 1135019264605519879) (lf 1646745) (lf 1646745)) (node (lf 11879702673) (lf 1022405085738827788) (lf 11879702673) (lf 11879702673)) (node (lf 1098997070428668052) (lf 127555966140476) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 1139548161054703804)) (node (node (lf 1812127763) (lf 1008905279020367900) (lf 1812127763) (lf 1812127763)) (node (lf 11584834534455803985946) (lf 1022431476434206768) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1843297) (lf 3178801)) (node (node (lf 33537319477275) (lf 1135020364117164076) (lf 33537319477275) (lf 33537319477275)) (node (lf 118211393167559) (lf 108861046964236) (lf 118211393167559) (lf 118211393167559)) (lf 909387) (lf 3457387)) (node (node (lf 15503515811) (lf 9371981916323250487348) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 990895282449776666) (lf 1695823) (lf 1695823)) (lf 958515) (lf 123154362794028)))) (node (node (node (node (lf 1204359) (lf 1035923580733145134) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 9298194943326812946490) (lf 15637749925) (lf 15637749925)) (node (lf 1712209) (lf 8560036937906308562980) (lf 1712209) (lf 1712209)) (lf 1859763)) (node (node (lf 24740957921293) (lf 1135024762163740677) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638464533) (lf 1044959917650018318) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 15571058792) (lf 135804653068487) (lf 135804653068487)) (lf 3514795)) (node (node (lf 1252013892092182534) (lf 1008919572671741980) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 68723570810909) (lf 1022435876628267088) (lf 68723570810909) (lf 68723570810909)) (lf 827491) (lf 3547567)) (node (node (lf 87971266216078) (lf 7600896323561772761134) (lf 87971266216078) (lf 87971266216078)) (node (lf 7047094345) (lf 9529966606) (lf 7047094345) (lf 7047094345)) (lf 9224444023323630321834) (lf 3441021))) (node (node (node (lf 1351813) (lf 1144013269854748677) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 9298122896727891165262) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432081) (lf 11140579366) (lf 14027432081) (lf 14027432081)) (lf 1040503)) (node (node (lf 11745222795) (lf 1144040758115811430) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 1130506870898262042) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510288921) (lf 3293455)) (node (node (lf 5972893719) (lf 1135033558256893980) (lf 5972893719) (lf 5972893719)) (node (lf 12617973920) (lf 5682263784414951669772) (lf 12617973920) (lf 12617973920)) (lf 1892455) (lf 3359063)) (node (node (lf 15100813465) (lf 9371909855430677545006) (lf 15100813465) (lf 15100813465)) (node (lf 614467) (lf 96766955749396) (lf 614467) (lf 614467)) (lf 7449927759) (lf 98964972404764))) (node (node (node (lf 1187975) (lf 1135009369605242938) (lf 1187975) (lf 1187975)) (node (lf 131403384938639) (lf 9298185957018279116896) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832787605) (lf 122058139222072) (lf 14832787605) (lf 14832787605)) (lf 13872483031964266987576)) (node (node (lf 10805715087) (lf 918829986595848220) (lf 10805715087) (lf 10805715087)) (node (lf 3825639449) (lf 1022408385884373028) (lf 3825639449) (lf 3825639449)) (lf 16980386013) (lf 3178785)) (node (node (lf 14564139161) (lf 963872580610506796) (lf 14564139161) (lf 14564139161)) (node (lf 15369543875) (lf 7231862344203410636812) (lf 15369543875) (lf 15369543875)) (lf 7047258185) (lf 3440993)) (node (node (lf 8412526037914533249156) (lf 8265069185507607035956) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121509793849485) (lf 103364159832086) (lf 121509793849485) (lf 121509793849485)) (lf 15906709713) (lf 138546786828295))) (node (node (node (lf 1006739467) (lf 1008919575154917454) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 1022420478901846028) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 122059749982270) (lf 48934106488855) (lf 48934106488855)) (lf 210015244697710)) (node (node (lf 14161191059) (lf 1144013269854748700) (lf 14161191059) (lf 14161191059)) (node (lf 103916399583387) (lf 1044959920468590648) (lf 103916399583387) (lf 103916399583387)) (lf 193520556703776) (lf 3473717)) (node (node (lf 18143888187405) (lf 1035945568885194796) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023044291) (lf 118756651761676) (lf 127008023044291) (lf 127008023044291)) (lf 614443) (lf 3359091)) (node (node (lf 2751782949) (lf 8486421110491804434490) (lf 2751782949) (lf 2751782949)) (node (lf 12322920480632667160590) (lf 118757591285786) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 811091) (lf 138547391594540)))) (node (node (node (node (lf 1597579) (lf 1144009971790233646) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 9298086866831360507980) (lf 1400875) (lf 1400875)) (node (lf 53331750395921) (lf 101166076067876) (lf 53331750395921) (lf 53331750395921)) (lf 1024117)) (node (node (lf 81000834017446539126980612) (lf 1144031962022789206) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568025196665124454420) (lf 1022405086275698708) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 9076798002144061571270) (lf 3227913)) (node (node (lf 10268893331) (lf 1144027563506122780) (lf 10268893331) (lf 10268893331)) (node (lf 139100906021045) (lf 124809469689944) (lf 139100906021045) (lf 139100906021045)) (lf 1859779) (lf 3260741)) (node (node (lf 122056126677134) (lf 8486340039101441851438) (lf 122056126677134) (lf 122056126677134)) (node (lf 14564270279) (lf 118756785979406) (lf 14564270279) (lf 14564270279)) (lf 7315693613) (lf 3359103))) (node (node (node (lf 319495) (lf 918836587625283642) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651596) (lf 9371954909019137376334) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 103365904662576) (lf 1728595) (lf 1728595)) (lf 8523800663)) (node (node (lf 1187857) (lf 98959536521244) (lf 1187857) (lf 1187857)) (node (lf 12416508055) (lf 1022413883174158368) (lf 12416508055) (lf 12416508055)) (lf 14564384921) (lf 3277077)) (node (node (lf 3825475609) (lf 963865983540641836) (lf 3825475609) (lf 3825475609)) (node (lf 4765294659) (lf 990873291277369356) (lf 4765294659) (lf 4765294659)) (lf 108203214782563297027211302) (lf 3178841)) (node (node (lf 11208532131) (lf 9372080992216517935150) (lf 11208532131) (lf 11208532131)) (node (lf 13758980235) (lf 103364025614356) (lf 13758980235) (lf 13758980235)) (lf 7449731119) (lf 102258473926663))) (node (node (node (lf 1187973) (lf 1144016568994218042) (lf 1187973) (lf 1187973)) (node (lf 1071953480082866318) (lf 9298194966416557129828) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 16443449541) (lf 107764756545596) (lf 16443449541) (lf 16443449541)) (lf 2072701)) (node (node (lf 11879456909) (lf 1026916379263352860) (lf 11879456909) (lf 11879456909)) (node (lf 1515673) (lf 1044959919126413348) (lf 1515673) (lf 1515673)) (lf 15101321431) (lf 3195173)) (node (node (lf 3959660571) (lf 1135009369000722476) (lf 3959660571) (lf 3959660571)) (node (lf 15369609413) (lf 999895883695128588) (lf 15369609413) (lf 15369609413)) (lf 15638257833) (lf 3391845)) (node (node (lf 10846892702916925472774) (lf 8486466143189543338036) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 130306155323533) (lf 14765178902) (lf 130306155323533) (lf 130306155323533)) (lf 130857723297968) (lf 139647037456412))) (node (node (node (lf 2885902347) (lf 1135020364721520718) (lf 2885902347) (lf 2885902347)) (node (lf 1482931) (lf 1022435872064864268) (lf 1482931) (lf 1482931)) (node (lf 12618104419007622332438) (lf 1802302) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1720444884563640382)) (node (node (lf 12013756563) (lf 1008908577555300380) (lf 12013756563) (lf 12013756563)) (node (lf 1126003273486385306) (lf 1022425979681292348) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 123710025212065) (lf 3277113)) (node (node (lf 10478020867438799962124) (lf 1144037459110920236) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8486466154191170060422) (lf 81373390077966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056429) (lf 3252619)) (node (node (lf 3288670245) (lf 8486430117691059191866) (lf 3288670245) (lf 3288670245)) (node (lf 131406606508239) (lf 90170691190816) (lf 131406606508239) (lf 131406606508239)) (lf 2023669) (lf 810743599498428462))))))
set_option maxRecDepth 524288 in
private def p23741 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7cc1684b95972a31dc1f88c729c0f171421485e29c0b171421885e29c07089c6ffc3251bfd367619183348f2736743c94e01836a0cea6ffc5bd0f3d37f6312859b0cc51bde37b86eb8eea1baa6fdc033007210d41f64df982e22aca6fbc5c5085a104a6facbb316a605c45f34df38396308a6bdc5c5085a178a685c5c10bbd2f8e22084cc8f3f198c685879e8e5f1dd43974b4f96922d3c0b88be2969305ac0bb8b488e0735ec3814df18906186a3b1c29d0ec61dd437b4def8ec21e1c3744ded8b16178a6f5c1f715d537a62e186829bcf17042a54de58b8e09c42ef4de38eea1d8a6f0c6dd03551cd62da853a884b10940d587350ee61b7234fc77f0d3e01526efc4250e671ccc02a4ddd8ec21e1c3cb4ddb829201ca39fc73f0d871e343614dc182a637026ecc1a91b8f371c36346bd8f1e1af26ebc30b12b137564a98dd3861625820d6c6db03591ade13480ad0de61d4435b4dd181d60462681c6fd0de11aa668186a89b9f10ec0394dcd808a011c1684dcb8c521de63c387790bf9372636b86af8f1a1aba3a0c7411b8f1dfc36d4dc58f1e1aa26e1c1551b83038c0394dbf861e0c2c3f14dbd8b6a18f46c147338d3e1dfc3994dbb8086098a459c8b1116601ca6dcc0db00e536de0ab807299a316f431f8cd09b6b09d413980729b67171c12f4473826a050c23e446b88d618142394db1851a0a2c1de4ce98cb633a2386c70d0e2e1d3a6d7c65b0c8617243414d158cb234526c0cd810d051cee3c3873a9b5b039c0394ce782be339a6d5c7170e191d9e3ba87669b5309c412f4da7876a367a3cfc79f0e06369633c8da38bea0baa6d0ccdd0f21367e22084ca9b3b1e543aa4d1f8a32347a6cdc63d0b6a19da6ccc22b1a6d365e1b2853a9a771d6469d4d958c0e0a2c2348355004d19be2d4866e9b27169404c8cd69b2310a42074d8f874e01ca6c6c6dd0d431a8402a46fd8efe1bf2380c7510e01362e220847c9b13150c2b24d87824201ca6c2c5ab0bb9360e34c86769b03183c17d467189ae19c26bfc5c70bc519c618e86708edf1dbc2bc46718cba18b43384d7d81322df2340c6450d011a5634a87929a2f0a1469246998f3e1e8c34c86950f221d1c68b85690ccd34c61d985a11a6135ee34c87910cc535e632e822b05fd35de11585969aeb1d643cd874d1a7535ce05d84109ae30d7c1f147458eb21d1469d4d4b8c0e186423647458e8a19dc34c85e91a9535be3d087449a77133c266856f1a7535b61bc8c9a8eb31e7c3d186990d2a1e443a38d6c8d2f1a5c3ac4cab8cba32aa6b6c4cf099a15a42f686609ad708c40b38d369ad30c7465a4d6799b6133264fc65d193d35962d18d2e9ac7112422580269ac3168c3334d5f825a06626aec64d025a0b42253c12d0943129c30684a087830f0c1e080268a7f146429f4d5b8a3a172c1bc86490a9d3566108820b0a61355e28e852103e535563b586769aa706dc16f83369aa30f3c689872b1a9f17dc3b4c6990ed215e2334c6691a9b15e43c887a10ed11d3634b874c9a971e4433043038cba0c0a6a4c5a11a8f350c3308d458f221a643a2879f1985350e1da85bb0bd217b433b8d4199b6132a69fc7950e8d0ef61df83bd004d336e66d87469a7b056c26747658eca1e9269dc5f30ced34e628f8521004d34de32e8285060534d631f86768e5b1dd43964d338c4a198a698c7a30d2a1d1c3cf86990f2219842f684ca9a5f199c696c7911a4f1a646934d2b817634a6115825e9a4f1e7c33b4d258c9a04b41664d239a161e7a690c61909511d963c387649a3f0d9429f4d1d8af21d2c3ba876e9a37162c2c382fa99a3089c192815f0cff334433f4d1982be334a68bc4cb0bda199268ac4d70c5a19b2689c4cb079e34463a287a10e55134e22083b509a5343e3338d0d8e8a342e3d087908d431dcc3504d098512186c07e82cc9a0f0d041be4541808e150412981f2857300dc10581bf03ad0abe15786070571341635e8d038f1e1b6207bc0c9034d026e07b80f50c350136028804d00f2026a680c27f059933fe01a827f0512044a64dc64b193533f624084870c3533ee01a814f00e533e60df81d499ef18d41594cf581e6044a679c20505b133c6079814f022533be24b84910c3533b602483a100e5028e01980a28dbf1e3c36f47238f1a1c8a675c7030e161a6434b87910e9a133426785ed0ad219a2674c5d10d05339e17885fb09a1339632c85ad0c5619ba671c3ab00e53386659867e99bf12ac27a4cdd8f421c0a66dc6950f453366096819e99af106c1d883ce99ab106c27b47058e0a1c2c34a86970f461d3433b856f099d32be2d28cae99a70c942de82270cfa334665982ee995318b4654452b8a2e18a42cf852a99530a1432e831d195219ba667c12d094514be28d852e999b1b1c3bf86b29997193430d4cc9838a099411e4cc78c7e33162208cc0998716ec1da86770be6132a660c6770ade132a65fcc9d0ea532f614082fa997719643384cb98a360d7c29a4cb78c4e168c18a8662996b197414282fa99671e8c658c7950e0932be04c8240995b19643374cab850a08ac17d4ca98b060bea295c1cb0a55329e20d84f2994b1d143a386990d2a1e443d18ca38cc2159c33b4ca18aa2194a398c6af0f1a1cc264fc28505f91dae2bc87a30f2a1daa343c65b0d0d32763d0879e993714742e681f10a9d) (q (ReplayFast.packedGroup 6 0x3bbe03b80af013a37143584eed8512009a770cee10d65369664e8cdd1b493bae33c8cb399660baa766c3c11d99363e01c8d8e9bbf0e5427880d11bbd3ba631d84af08f53b9e13c89609dcb03bc08b4ee380fa02ba621c395071e310a770c6c7022d3b7e325854e83c306f40f04edd889a128a76dc61909451e361cd878c9db31d443d24aa395460a6456f4ed7803e028a23fc36308fd3b5618c8d609da719741428cca9da303740544ecf8d7a1b12766c5cb0b2d3b2e06a80a89d9316f433c4ec784061a82762c31d193d3b0e1158ce90c1e0c0a760c61f0cc91a0e17e82ff0c1e162c34146ad8d5a1afa75fc22b06053af61d983d09d7718dc33d4e1f9c3e0bea75cc1f105a13ade2e78eb58c8e1a0a759c31f19593ac631a861a9d5f172c32483790a913ab60e586290a513aae2208e789d530b6c753c27f19ed3a9616d831b066d3a8e16d83369d4318bc6564e9f8c8e33a274ec62f064232b274dc28703e53a661408e1f19793a5e1da85bf07ed3a5666d84ce9a371a14343860f1a353a4e2b984ca9d2302040134e8f8b46198272fc6271cbd38fe2d08e3e9d1b189c652cca51a751e562df87949d1708c417f4e89845639ba743c3170c4e19926c6cd8d034d3a1630f8e329d07111c2364e819a1a133a73fc35508d10ace14082b29cfb15a43304e7b8ba6165a399c3970412108e39984229cf318dc30f8d2c9cef1a543304e758b3618943304e73845e08c46b14e71810a028a737c31b197939b62e486889a5b329426585690ade34b43304e6b8eaa1d4c651c695193a328a660cc9d198139a63a684cc9ccf12ac3284e659a46198a731c34106f53986719841b1b021e6a72fc3170cc539761a8871500a9396e2d6862b0cd939662d7835b0a5d17f63a685fc9caf1a543c14e55876219a2729c02306f9394631085530ca5393e3a887489c9b11ec39d87489c9707f434f4e49829e044a723ce3f099d391604d81128de71a7437982688f1f1e3c64c4e438e360d42720c4d50a2938fe68686629c7b1a343584e3b8d861a4a6b8c427077616bc26a8d709c7316bc6b84e379a1a2f8a137c26f04d601ca71ac5d10d0d38ce2d086609c6316bc318835f0a5d38be68686649c5b16b468a4e198c3e385e2d08ce71a1a19826d0cda105dd3746397874a8d03173c3404dc1895e324a6cbc5b109b219b26cac4850991360634b84f299cf1104639c3b3099514ee2a883630a7519a611383110cd130de10981da96930ed426547a1895e1942179c22705e51e561108760881b1624206478f98b6193c649478d86820dfa3c3c5530ca11e161468d948d6f031435b477f851231ca3bec3b319cd1dee3208d968eef196c6c0477587a638623b9c5191c2d1dc63268c368edf05e45a4475f807a374239ac5190e691d6e10c8dc08a4f145c293410b805a042a29dc5190a75073601781cc86a300c41a8435380620d4a04fc02b013d0276015809c823300f408c411d807a047208dc03d0235045e01e8116821f00b408740ad807602b2057c03b015d02c601d80b083c300fc0f041df807e077a0f1c03f03c50436016810c86d301041b4436b80820daa1b3c04106cd0db6020836c8a7b146429e47378f2a1d7a352c7a10d491c9e3d087368d231dcc348471f8ee61c7a356c7730d591ad63b986b48e3b1dcc393468f8efe1a3a38bc77f0e391b8e3bf86e28d8f1dfc36346ed8e2e1bb239ec75b0e791b563ad86d48ec31dd43b747518f0e1e1237ac7870de91c863c387608e2b1c5439047298e2a1ca2389c7510e251bce3a886f28dcb1d44372468d8f1e1a3238dc78f0e351b3e3c786ce8d171e34345470f8f1a1c3a370c78d0dc117f63be85fc8edb1dec2fe46a58eee17f22bcc7710af11a8e3b6857880ab1a9402a469d8d46015234dc69d00a91a4e34d805480171a4c00546918d22002a347c68f00151a36346800a8cff0c942de815f044e19fa3a3c7a30f2a1d1c26845298a2e14a21a2c0490689382628f8e089bd3196c6f44de78a3a379a63bc42918ed381e2d58e069bf716ac6fd466f8cb219ba340c65b0d01150610685409c57037c0514d598a363562683c0491a0d34ae2e98d2a9c5316ec69a4cbd8cba32f267cc20b19f133c601a8cf099eb00d467a4e278106028a0f9c04703e50dfe024837e870701241c1437d80920df21bdc04906f50e0602483808d0b196c34246838cb61a0a344c65b0d11075601b81d4814f00cc05343498a3e0d22089c035022502f602180bc8a9f14742a740a580660292054c033015114c628d85308a67146c299454d8a3a15322a5c51d0a95152628e854883a700dc0e941db806e076a0ebc03703ad076601b81d886c300e41b042fb8cba0bea17ec65d05f90bfe32e82fe8603197418045358a3614d2339c6590ce519b632c866c9aaf011c6ab4e25847208d45ae468b8d16002a046c08d0b2d388e6298c4b0c9e30ea710c37f0a3e0d1c30d4e1f8b1e08c4117861b089b113422780269c3b302463184f118cd386e2c7858d012634e270cc3f909fa10f270bc5b50a790d161a2837c9c2b010c023825c9c27167c0e5823c9c230a146ae4a5f8a2e146452f4ccf8762106c1fa4a518c7a18fc5284c3789be333a5cbcb97048e30da707cbeb02da2d82706c5bd0b6a26f2705c44708dd38261cf83a5069131de2e283bb082131ce6e6802101f2) (ReplayFast.packedGroup 6 0x10419f8e5c9f4708742b24f1182723c427d0c2a719e13e7e04280870b2d3e7612580ac9ecf082c7b34f9b87e202ba123c24701593e060168f80813f01dc1e5809e9f33135c65d4681888e12a2272c387067e0d9c1a8871b0e4909562728680849f093c12a85969f2f11dc08c474183f60b62296c1a90e8212e215cc52d05713e5634e8f938e020b62763c02f026e00f41cc8ec69f23080416c4f8f803e02f2086cecf02193e3621e85ab07d5022e045824f01793e2e1cd84071cc5338e0738ce29f1309440f9801d01793e1e01883910d412cde03e80ac8edf1dbc59b816f16793dfe7bf817b02de29b2556c47715593e1630a8603069611ba7c1c1311c3703ac08b4deb8c16185c1688dcd024e386a56bcad71bd62b7a0e6c00903993e0635086bf02193bde77b81a69eff2ad40b68a76952b034c0628a949efb0f740524ad7840607f456b4f7b806200bc56d4a7d8192034453e4f79802a015c0524f77810202f27bac1190e7f1cfc25c4f7381821a827b8ccf500b2151a684c1451a113db635780ac9ed31aa40d44ef78dae1b0c08b41d78a3614840eb46b7807e091c35b4ac78a4a2b1a710c13302312aa6020803d1551362600d811295f32ccc592864f15f12e7e05a84109733057c5f147b98f6e1ee40394b8f8f661ed40394b81964a2c6c2788ad2963f0f64588c3a306c1151e01a85469557182c30b82cc83af08540eb4a9b96222c7c23b8aaa905f08340f9454781e6020c69c449d876a133a224c3a11b110f0601e83c1170110be2bd858304bd0f0654c8a9b007e2e240208b9b085e151c4178543078212742248b9f058a07a42298f670a65112601f8b89057e2e3c0208b9b089210ba24ec03f17120afc5c78041173610bc2a18ba5093a193c5cf449d807e2e241e082b9170a2a6454d8041173610bc2a3882f0a862e94162861b08a6115424e482f80822e6c01f8b89085e150c5d2854707822a6c54c86070c620afc15c8b8f170a193c5cf845308c612765cc849d16fd10be1e0803f171201045cd804515362a6416382c5057e2e3c417848d092a2e7c3188f69085d20be5c7803f171201045cd878d1732388431882b9170a3da45d2864f0a4a2e7c41784631ded3da61088f689c4301045cd8b8f153638841cf83a1085e2e7a7b4c3a10ac93bde14b8b7e9a1303c408943c1807e2e240208b9b15362a6431a8ef70c6a00fc5c4804117362a6c54c83c10292052c7b48b8f173e11262a1842f8c9e2e921e0cf6d0c6a00fc5c480411736011454d8a99058e0b1415f8d091c42186c5c785430a8a07a40f78449174a0dec3278b9f08aa132415a84e1006e01cc1e0842f08213dbe18d8c9e9edb01045cd83a1174a0e7c5cf803f17120afc3278b8e9b1308446c44f6b8e3e1d0a24ec2970a4a20ba24ac495093a186a77bc495093a3bda7b4c06f06fe0d1c1638ef69ecf06fc0e94d978c5a365a774c4411dd13d96142864b05993d8e145822f05f53d860a681129ebf14d410b852e987b054467a4c2181ca039c19c4b6996d2308411b8c3c9e2b3c5427a4f5d8bb217542cb4f59808a010c0cf4f5782b63ace22084d09a4f349c3c04e99888e3b4a46fc8df0c6a3a6447185a91d653a667ae8f5711b63ad447288df0c6a1ecc3da8d9b11c2192418d8e9891bf234c65488e31eb232a44718eb511ca18dc7ab88db1e52366c33b88e10ace16ec46c8eaf0aa2156c46f86610f32378c29481cb11793d7679487a30d2a3a3c45e4f5b8a3a19247584f598f461a5465b88bc88db11bc1f0846c9d4316a418f8ea09d63111c7584f579eae3ad44724f579e523d5c7aa88e29eaf0c747ab8f4f11c53d5e7948f558c7e11046964e3f9c7e339a7a9ce650ced3d462208d0c9e9f18b433745e79b6a17962f3857b0bc9002e38a800a9e9b16ac21a85dc8ef714643bd4eb58b863ad2686c6611a1a2d227a5c63b095e3d263308e579cae19427a3c3790c92127a0d6c69f03593d161d883f29e8718b46564f4181060bfa79fcc9d1b3532e63188cb8894f139c2534f3d84fe3cee32682cc8ce713643394d158b52345279cc55b0b8217720d8c1b10986144a3b6c7610ed93cde76c86789e6b085c0ed4f3386ca38a43d3872f07e51dc622387709e63343c5a44f2d9a1a1332794cf2d1e513cbe32d864705593cb631188d30642188467288de9e5708941754f298c3e238a793c5b11d393c966cd88e09e47089445e4f218aa238c278fc64b0c3532ee3168cba9e3b13842884f1b888e132239bc7370f053c6618c893c9e2f189c18586629e2b32fc33b4e998cba3a6207ec0c3034d03ee07e80fb0c351ca604080d501451ae639486b883db07b4360c5cd04b5043e075810e87db15ec2c483e687cb0fb42c083e48217042c16c87010d813c4e01580cd0d253c46076816b02191b3628285e288271ca4366440d881a104a787c4f119253c3603684c89e17019c2644f098bfe18342364f078af616241f44f0582aa1322781c38d0d3d3c0632386849a4319340968d211ab93bfe32585cd03e2152a77ec3d507be165a167c201005e00f409a86a085930b3c30782c888a7114c22f861a9df70ff405e40ff81fe186a77cc0eb02190ab613f861a8137085c010809b055a14b40eb45d78c62175c29a42bd85860af430d4ef7858a186a77ac4470c9a128a779c3fb09320dea778c0830149))) (q (ReplayFast.packedGroup 6 0x192486ac55b0a9142ae2e090aaa1a71bd414e50d1843233ea867c23716f543360228043032d42ae2d390aaa1970eac21e5035876240d281fc62b0a6a40fc80c50c98b7a431e5f190c599b634d2861cfed02d13a4e33b87a51d261e8a6f7cdef1c25029604180a4a1830994169833aa17f113425250bd86120c344a64d7f84e235fa5bbd08916ed42ee13c90b98c6e3bae19285bd044e3baa85bc7790e92132a85acd732167165412f476d8a3216d43b650b199f20b22857c27f05b60b2a856c22d04c542ae2ad85dea15316fc1d88768a14f068419d5051876a4142852c27104b1428e6e3811aa143168c84fc5bd1a5d42762d3852ea13716ec33b47738aa61dca820c519208142662a98eaca12f16d429f4dff861e08942d18dfea12b0c94764509399563d8c0f9477f8efe03e416e82cc9a37191c18d8fdf193e064468d50918f363a1a6d0cda10cc9423e11382f09edb08347b64eed850e3bb2846cc6718de422e3278c54a1133e8c843d02d0bc5421601b8035056d18be31782aca107029c80a82311a6d42062ad8eaea0ff02ec12c4e938ef234fc749507d8b8a10a42f0507b8c96379a82cc42920b20fa283cc20b03e541de66d8b48a0eb06740cc8089017941ce2e38d76a0e31814254506f98262f240bb8b7aa0db0bdc2cb50178852405a835c55b0bc10fa62d5842907d141a6214906787760f9a343c4e90d0d40e67f69038968f05f45a346898b9215222e8c6450ba213a43445065807200dc29a50638aa23aba830c5190b6e0ed43b0412b8256113c081505f8c960b2a664c55b1dfd14c66648530a0bb184430a8fe4a0b7182c1428d3702ce37340b28d38a0b31ca420750579f3e029a82ac3970d3d414e1408ebe9cab16842df8e54a0a316fc3b0454f808e01242a7504f8b4241361d983cea09706fc0f9504989561952823cdc903513da603c80c902da3da2319c633200d41163b3877a816702cc0744d87833606640598d86a08714642db8760a08316dc3b44d5f89be357a81fcf67050e3572177c4d10aee0bba81ec57705e140ee0f882caa07303fc0b447138e261b2a2b9c4d10ae61de21f4c3bb07d140de04c85a5047d2eee5dd8b6702ee301a81ac5a50ec140ce0be8c06a0630d0c1e2502f87661342816c0df015140ae2c483e2a0533e7c715502780920ddc0135025850a34947089023841e07ca810c0e11c4d1b060f886c09d73192c75c501f8122020c1f4501d808a010c0ce4d599ab207ca80dc4e10176066a80cc5351ebe074a6b9c5d31ae5405e1dd85ab18ee1ca41f44579876615e43b08dab0e961df26a0cd350882350280ac083014d404e613823b16d940460f8864b1dfe0b2c2a882d30ca514a62cd86250a513a061d98e811ce9403e2d48de90bfe32b2806c59d0a2e072c11083130ed21b9c65750098f2215c48044ffd99363bfc1d0837a9c8f0ecc7234fb1876640127a0c3071f611e7604c831316a9021605380851e811bb6376879c9ccb399433c4dcf8872373a7e5c1b506713cae13c83071e553ec613c822505d61c2438386eb0dea18a40e58e13053a099416983349f5704cc7d54ecd8a3a3b3270fc65d1c3d1e1630c87849aa30ecc6a84fa98a0236527b5c3911ed53e961c38fa4821704ec0854ddf8282377a689c3b31a2537660778dd89f2304cc7c84f1f9aae3c7a697c6371a5d3e6e0778fca848f01f412340fd827e03f2799c5bb1e653e5e09b8ffc9f13031c7cd4f77826e3e5a04fc0c7013d3db606c8f889ddf030477741b189be06c2728c6391ca139b63218e6c9e7305547d8450b8a163ea23bdc5b70ef53bce2d38f3891bf0e7477948d5842607523b9c63d0ee51d7e098875e8e6b18f439a46ef818a09a47b686ee8ce7237c46a408b81b2022a1e0c03b0781035606a8f768b6316c43394e638736398a683c39b1a0d33e601b8cf8a017174c05d8262a013337417550078ac23962802c15f099d400e38682f0a003159c2b58eea9cdb13a47364db7843236da7d1c0e10151175e1d585d71f4514ce31885329fff0e741fd83809ffb11dc07781189ff7036405e808b01193fe627384a084af08b412b808c9fef17142f08ff58b0210427f9c5d3081d3fc60a1869e8e2f00c438b869f00060d42398c0df1c4d108639884209fdf03841ee8ef099c7086c6714fed8122023c2cb4feb8c623f5a7f4c4011fcf036c21e4fe58b8a0eec2d585969ed73dac1a84fe38c8a37a21e6c3b107993c2e1ce837c9dc33b8c0778ee0800b1abc36180af000a045a130c06b1e150966130858b04b13f8618788fe9fbf0b6c6804fdd88ee31827edc60705993f6606e8e26821b03ac0864ef982623be27ebc5a70a610406144810281ff040407f4cb98b5e32e27eac0f51a493f4e0de81de9fa300c41c786a09ed33da404e4fcf873e01ca7cdc07d1f353f2e01580d1026600f47e54f7d81c23df27e6c2971f213f2e3508fc98d92045a7e3c28f05b13f16209836a9f873b8459b4f1f804207cc1448f1e9ed73dac25c4fc187420dfa052c0dd01493efe06e80a29f7b01e404e4dd98266376408c4fbb843a01ca70dc7010d950436098810d1c353ee603b80c1015d3ede2d385de9f6b0e7c1bd4fb388aa118c15e4fb18752142c2644f0380823c0a7d7c00f002e01ca7d6c00d002a01ca7d5c03d1b193ea61d480e508793e9e1a183609f4b) (q (ReplayFast.packedGroup 6 0x45061908f98a27f341c250513d861e089419285e98b7a17a289dcfb10e1544e66b785f7169144de0ad90c6a26b168c18c8662a21f07741644dd1876a369c6e883f69a9b1e8c69f849c9a3f0c5c6c14cb38c4e385a320c6411a3d0f0e1e180b908291e7e28b859b1a9a37f2381c70305e119e628e851b0ac917a63cf85e90bde32ca2f4c6790bd21e7a87bcdaf03e51c2e18785a3044a1c2c3cd815f0cc617bc1784d338b3a34ca1abc3570c62169c80c428b851608bc18150f38c5a3a6286ccc9d1ade11048798d349a3f16dc68f47778b861dda804c5a11cbd3386041802685e717ec2f9832519c20bca082c1c5020a0a7a800d00121b2402433150f1833202240ce50b58c6a00dc01a82b493ef09fc4fb50458776443a6c2c5c31b0940ee2fd84cc8f4318ec3d04dc38a2e370a7fcc5dd0bbe039c21e4fbb8b2a0f8a39ac3630aa61cd2201c1f108053e4e12080cb04793c8679084f7019e032411f4f2181a6033411f4f159f261b2a783c61d0c0e4042660cd6f1981336e66d909a884b050406884249b87167c3ca4da38b7616f44cb4d3b82be34ea33ec3250cf919ee33e867b0ae2368a201c5950806098a6d4c22720a135f62b285e49a431a5c27b4d13a08a1d2a50cc12d21d1283e30385ff20750dce1b984a8940f0b6c19d49ff872e3e524fbc2db1a491bfe37f82d88d0b138c342499f873e0dfa16bc2d712bb1bcc10282070ca507961d58fba816b079405a8d15141d240e1d98d4089d7169404c8d12816b02d450389f71a4227fc2e2890309d6286431f844119ce0ecc6a087491ade16f439d8753133e02ec4ae847b09e60d8c20b91350b2a36a24aec0b5095e281a481cd2113fe17140f285a913ee0f1c4ae8903211235f2690c9f7016a281c20d8ce71ade1d4c87b49f793ee365c0f24a179e4219420f2ca171a421e440f24d219d6a286405a8a0719b318fc662cd6f193a3312667c4e31e01214e09082df059921461da85bb1a811c9631b8676816b02d43b88a0e816b3f8c05a8a1884db154475640b590a2285c05a826d08ea1c946cb89f68e4b18dc33b87a31a7e0ed43d486970f4e1cbc396841b199e31cc65384cf07e6110c22284b500fa0dac39286cf02c6364c4ae48519fc6286413686370cee1e8c34a81e58c3e19842d1895c816b27fc75b8a19025a1934273826d10a2214c05a8d211aba0dcc30c8289050e009c25180b9033a06840f281b5141d079625584a6816b3adc50c812d0c9a139c136885110a602d410781e51a4a186414484a3095212ac1b98027017206740d081b5141e129e31b8f14816b214c42881eb025a193427381f3003a008414386810c9a04b4166885310a2139c1b784a7033a02d416f8072894f193409682cd09ce054c03980d702d2067a0f5c12d0c9a139c2e980bb19b206746e18f0703d6079c7fc8edd094e128c047836f0c32097c3ad82cc9ff30554039839f07521032783c4e71a4235748058373045a3bb26e1c0bb0ba6039407190b4889f113c0b4477189761dc2343cf0708b20fb2136c5b304da267c2de8687143109b6878826d1a230074010816884db09b42e88a190b7627fc05d84e70b662144429864d025a06747fc836f1a2210442ca83c304be370c76e4d118ba228642dd89ff0176139c8788c771a2227da136d0f10ba228642dd89ff0176139c63b89f70b6609b4688c41702b615bc2b3895d120602642678d11209943c62e88a190b7627fc7fbc0bb09ce3362136c26d017610447fb8595042243c27fcc4e71ff210341d48155086201ca89ac0bb081d44ce0a68cf4a2633bcc532512f877610a41f145fd99ce11042fe512d8b563afc30b8db120e5434e65b83150396434c3cb4e7b845639ea895c5291bba39d2894c70b1f631d347d8512782be1272298c5a72156156c29851138b56444a892c3b30ec142662cf9098a0e71974839462f8cb218ba819c1772065091e062824681fb05bc07e4f4789ba3d1a835c5a720d5448e31f90e2a12f18f484b50698b5641a282dc58f20b53ab62cf8eac9d3b16a474e512199da01cc021840c8ec7167c75681cb0ec5447e2d585de9ca3156c71847378b3e154c75687371ca1447683a80d90339446e184830d12a544662d3855b222f19242e08eaf0bbe17742a4827506e210f288ac3a908793c8e1138f228d13190c3445113886a178a888c7290f1a41a22bac7490e9e1de46d5857505e1443e214840aa21b052c83a510b9a7e367a832c5ad20c944263aa84f299f70b8467d50e98c9243a2883cddd0cc144161a08360a20717142074ca199423aba880c0c91b1943fe2dd9034a1fb156c5214f4588363d12835c5c120d5399e3188e3106be154473384689eeb04dc7ba43eb8b120faa87dc5bd044e1d82815c34b095611a278ec42d1e393d362d58435075a0e948158f4ca0ef41dc87150f9808a048c6e750f18ba643c2877c41b21dd43de25784f2a1df43bc66b501b836a406a87ac2711c0143ce2b784d0a1c310d48704f47888e3d1a878c0bb04b93d1e25d8f46a1df05b427b50ed82be40ba2b9c15f0ae543ae34b8ca6a1d30de425450e78b8a16ac21485dca1cb16a46f250e38b7619e286ec5bd21b943862d58d7ea1bf05d45a950dd8b7626b22a6c5c10a9906c626f81b10a2613046da50db8aba19242e083710a913f2e1388fcaa1b3400473250d78b82) (ReplayFast.packedGroup 6 0x2b7c5838cb51b9929866508a6115bf16142be832b0bbd298665086f70b1e185c28d8b071a9e075c56f8db91ee20c046e68a6113e137366ea8315061e272a6dcc6f71942075c56f8b070b1e2a1411d898b12a632d46e94d4f85b63282551c1d7154627c257ec51b0a3a08746a74a7794ee2bf41e58b009a9f0e9c2b24d29842207ca68bcead0e421e5c65b4a9f9bf22a7a650c8b7192d2dfe5bf8a1a992f182c30b82cb0b0a146c2be851d0bc6177c1d582110ac9262628e85211311083e138820e931309cc13881f28e6f09c419d46f78dee1cdc45bc60b0c2e09cc1388d570595217e2a988b68def1bdc39bc5510afa16142ef46f785a6325c28d851d04ca0b6c195873710be1bdc4c2831516111bde2a980b513120c5437b4c978a36298c28e855314c92b1e5638aba96ff29844c5830715b1298653181cb1315042e14b810a8a4f441c293429d84f20c2c14e4a2d8422355a4f7c51b0a42235237bc2790c5208940e58e130dee0a72417c82f059527ae28d8a2c90bf0b742be858f0b0a32d419585df0bc6212e1d586788e6f27ac2a989ee8c7b24d42a9893888bf160c2c585de85ef032409c8177034d083e2e38d28825735ac708820f03de0a140968eb90b9e416c68b864d1b9a19742268ed305ee0bf4181902506560cb42ca81970e5202f406d845f0256118c2338a2d094a11245fd8c91192e2f7c6098b7b19160e647cd8207189d117e0f7844d0c9a3284813802708a60d2217bc5cf20b6384410781ef0c9a0a146e6844d1da627dc0968d1702ca33c46509027004e12a40c3845f08b60d241de901505ed14fe5e18bb704922dfa17bcbc917be304c4258b7a841f384468b820f21260c7431e82f71a2e38441079093050a217c0ad83050b9e416c16981dd0c9a04b44fb8737088e28b47f186650f321e5c3c887670ea235bc29f8a6113de262433287911ade40ec869453f8c72195425584a506c6133c2b7853e8e6f345c7f189f70c7a0bdc2e7905b05a6262c4f88a650e6e298c516c4470c623b4a31ec5cf20b6187474c42f79c22345c16981dd0c9a04b417b863d145a19542558ccb06c6290e22384a4945b0bdc4decf3f0f01261e1d48db885ef0a147088d17041e217c0ad909305ee173c82d82d30c9a3734096865d1cc2214c195832d0c6e261c7368e5b0f061e0469f8c9d2136290c0f58fe5137a38345168221076640bc2d28d4e9cdb139c5218d4d9a9a4542730c2851c22345c107885f02b6424c1828d750cc9396e0ce86550ca612ac2a884a10bca036c1ce80729b0330bc628823716f9332e6cd8765212d328632681ef204e42fa50bcc13192213c4645485f9d7e0a2c0f947598af63fd23a2c7591b35173e3a28cab1a2e0cac09682850e8a3ae400980651a560df42e7864d0b8e34a40c98680909f00d40198037176a2d740bb8bfe8e8b00447088d17041e0b4c6ab81f31cda27dc3a287fd103e1f8442790f31035213e31b86230b4632dc6a3879710121d44650474593ee345c0088e11041e07cc73685cf02b61d143fc87e30c6e213c74687f68e8b27dc68b8e11041e355c030805f00ca1d1442490f30faa0c4c4194849862a0c643dc47459c22345c42787451092004410781f31cda22e44fb8839196e1e646f185a30442018402f80650c6222cc8a181cb0a52418c443484f9a2e38441078d5721e51d1668b80111c22083c0f985cf02b604b432688490c0a18c442784490952139c3a2484f82b63abc3a2c6310b7a1d1443f88af076a12746e1874a909705dc08648499c22345c1078d571d31211e61690cf189d173e68b8285025a3afc17e832d00be00348a380bd032d138e7768cca88f3173c27184791096010c0248df7108e20fe6468c8907e22e8a2e7c4e308f2212c2828c9488f3138c255885f1092173c41f8049008a2f84644847918e635bc3a9884e8b9f173c6cb885a90bf138c3268e60909f012402184f3194e105c20688468b9f396c41f84e30092010c255884f108e10341dd8417082a13cc2e785cb0ea6360442f484f9cb620fc27784e3009212ac1da8f3310be16ec6a08d471a8621242cd884f21ae02d46cd863d0f4a1d4450b4f3380b2017479984c89cb7138c024804309563de420688470836396a7bcc4ab082e396a799c6451cc3111c8a54e5ba212364669f869518e617b47194d819e7e02d22e4c05d1b01138e2e4884709c6016402e84e709912f1e2e2804900860eec6c847e787623cca321c4f30eaa34fc6d345c98c86138c42584ab178e216c30f8e61107e38c42a885c90ca21e0c34a87c1226a1f9a2e4c6370c72217c2e480b4978f01741f7884b00ae005c00a8e5b1b2e117441f843d1ef21f040b4841b16e62fd40b88bc69b03016426447879b021e2a321c84f0956190c42d8625229e1e5c3c88751193a454442f85c9016a18e43c351518b761c928a7ce75109d43ae3d186951ce9190e271864310be17241f7805b00ba15946cb85a90b863fe2321c5bb09c6212c25586371b2e19dc41f90eb0f5117262e486430a9d138e27184e1108d138e27184df10be2144424514d876a3502874c5c50b020fe42ee440b873e0ea42055025825a139c69b828b0462409422690e8a297011402484a8850f1934143861aa29311dc5f0514789ce06627e7c0491f9d45161428d9903223ae28a1cf310bee41423a2c5a30e89)))) (q (q (ReplayFast.packedGroup 6 0xe4330912b0f2e1e443a88c9d0f42454443987eb088e072c2378635104d174631b80350072229445787f710fe18848a887a70f4a378c3a88ead0ca21e8441984ab113218d470544718ba211c431a862d107233a445c44718ba2338445886210ff200cc01c85f310e241a444383b508e222e467487db10723a3c3c88d6f099e449c0ad905310b911c603080350072019468a84d908d63c6c23845f38ba2338445885f31172345445483b30ff20184019806300ca2b4c3a4874f0e7636ac3178447113e13242578ee906c6326c3ed856510be02645ba462f8cb2075c03080350072019423784c921e619343ed885d0c3618bc88d822502be09dc1784ad38ba2133c0ad8d99167a21722f9c5d119c222c41d98621006a00e4674883915a62a1416983051a6638fc3cb8791113e1d446b78447099611bc2f9904899d3174467088b10ff232dc3cc8de31d5a154477f885e99c300dc01c86310a6b169c29a4c1b8a2e372a5d5c1cb0f3908e611c8c1a8ba32eac2e8860d1bd117466708061006a00e4032846f0ba21322670c5ff1bd132862208f30975700d401c8ce91c6a17fc3068bab09f611ba5d7c5a11c8d2eae01a80390bfe18342384b3d82be1f6a578c15f16992bbe59e8baf02da2eaa569c83904fe3282567c84d151e215a565c59b0b461fc2563c61f1e95100e05d85d3085a37dc6b9840306fd2afe2178d7e8ed3145c3b486e71c252a6675683071bdd2a5604c87da951f18ac8324a8d84fe0b6c85a4a858c6a09fc8424a838c9a1a0253fc39b220929f60b2828d1d7d29ee06d839d07fa3e3c1be4a75805600ec7b94a7380d201b46c480a294e3031c7e84a67841a0b224c4c1331ded22b66e381a688ab1154231861a8d0b366c2de80b51ada19ca280c5ff0a021a144834501836a140447d84e1085a3c7422d85128a0318c4480862d120a166c31a88e70b7634bc18a88c080a72aac0298153115a140405f8b0d0696185430180a31f46005400d83dd08e211a408983a919f522b645680530a0200cc586834b0b0a18542be860308de05547b88a7104e617741d68ae6915b014c2808a67017e22b40a686170a3614843018989022629c446a832f0561299e029850114ce26241988a71952a2a3c0638aee94cf140405f88ad8036028a029c0530c16185c53388ad14e2014c280801b1efa2b3a538c5011312065a456c50100a62c341a5851b0a3a14845388acb14e633844c4804700922a340628abf11aa176c5638ac9115929ce58680530a0229c45658fef01e60d2c3018af094e3014c06380d3151a3cfc55f4a6b87f629d2533cacb018e034c5468abf04a20b424c4c0330a42147c70845019512033458d85011e662aaa280c05315a502067c28b0c80a7014c05f8b0d0192030c040898914fa299c2ed8251150a29cc7fa8a7b067e14e454c8a6b205e29b40778a710a020dac2098e208a033fd453d8b0d0696163423b8a8314fe100428083a908ba3e32538c98901922a64535805314fa030c533808104a229cc2ed8a851fea29ec29c8a71161a0cfc02180bf14d23f1423b8a7f0752409a817c19315053f167e2875e94e32c3428d851d006e22ac2928a709533262406480c314ce065454149898186262454c50279b6e2aaa7fac3fd14e92bc630a847094eb147428f8f0a945b0cfc1b3404f809e045a4c4ca2d0103033c068898914ea2bbc0408f7d15e11ab60648f110d5a3fc258fc38d0d412c365868b29163e3fd41d38e60a04b1a6c6e28ff09feb2c345948b1f1cd93fc60b68fbc9f9b05ac7c0c0ed1f013dee10e8d8e81e301140784a75819e032453a4ae9808200fc5744af5827e2bd256bc1f51aae2b5a590d047166d2ab65908aad16253de60778f749e7f094479f4f718a42147c0218081004e185430b8189030a040a58ccb1907e22c4a79fc60b0c2e0b42799c5850afa2b6419885de9da701dc3774e9987163fc2748c30f0cc539b62c2857d0bb939862c2857d14c2178a293c6250b36149a72dc60b0c2a011402484a49c23010c7484e0d82a234e61d484c881e303c469c4dcd8afa37326fcc7651b35377e0ca84a49bab0a3c6844dd387ba3e8a6e6c6030cd936ee4b98099144536e616d8d0899c3148428f803319c1094610682511aad353e09d8fcc945b020471541df83f6077a4c4c0c3019e2a3a425c5850afa26244258a2d0bbd212e2be8de51afe08444254b07960e011c2c2858f1b762c1e30b8b06994342d441c4b7f8dae069a568cad1062e0c2450d4ad192760c2c4834aa395462342564cad115912c7e28d851f163d2b4655e853915a12bb65998aed0a722c52583cb031d7d2c165998b0d0a4a2b82563cac715a12c0e0b281671a712bf6551898b11a20c444b04aa39546286c18c890695470c3c186893a83af180c0eb866f15be328410e884b15452b7e2c2857d0bbe2b7c45b4ae781be2b767d680a295b70eb45304a9f953e2a760bb816d15392b6610e884a94c3086c33c46f795ba29c41e58ada83af328437b821d0c1616142c786170a3615f428e82db0aca212c57e81d707420eb47bd8aa3196a29846e68ad916022c0c57f80411afe178c516833115ce0b4456181f71bbe0fc4548819516092a8e2c2857d0656178a530cca105b627c40eb858f0a3632d45bf46f799421bdc5308d4f05b62b7c5518b069a9f328437b858f05b6) (q (ReplayFast.packedGroup 6 0x11c42d083cd084a0c5431b85bd1ea50f36030805f00c601944248471044216f41d9879e869f11c42d0834f0a021f941e6884c8a0336fc70143cd8a2e16f42d08221079a37fc3cc88211bc61bac3b08315039614ac1e48240869f11c42d0801300521eac3fe87e1102a200c31b8315196e072c11282790f321e5c6f186eb0dea1d44295823d1f260a7414f834f0276257226ec6250c4e1092238c4710fd200cc01c90690fd6338431744b5844e17a2238ca8d08e20c542d18013096a427c40344b5996e1e4464e8033007241a48a883150b46004c84f880888e3168c009806100be018c03287fd0b7a2124697442599c220b2201c12d05910d3611586c0844732dc6ee852a82ff36640ad8be280f7105c275404d862e1eba009c033006e01ec111834d002618d4318804d115222bc0e5817f10ae0c1c201832316a9100e04c87d482ff0d34009804d115218c411188af039601ec019803700c601943ea809916b2451445a85650aa62d6a026c0130c6218d41a6822300f60134019803702fe0c8c2018501109a2eac410440388e20134007817f001a05a41a6807b2036352489d87c4879b32dc331830f104105fe2e780130c3a11c403d8e330f32378c75586310c6a0d34415888f096a3ab2009c2230a462a3441986230446148c5468833009a0f3444c807b076613741a685a509de004c42b844108e20ecc2d2863719563664182815b0faa436404c84eb0da61cac3c08d411d7a0e3c0bf86510b761092009c3cd1132110423886370026019411282790eda22d47fe84e10805148e26e807b0f9a11c226ec04d079a12d601c80370aa214cc111807b096a386441344b5807200dc2a88533111e154c77f8892879b00d401c8447097611ba1a6c47104461fdc138804d19c201ec03180651a921fac755842d0fda17947a3856484473454026407b809a01ec1118ce110cd01ee026807b044713546fd407b8c42145c238863700f612ac25d82230f2234543f4886d0b3e1982111c86308e2327439384411b16366c352811510d209dc75c407b8c4200d401c846b09ae21b4755859b0cc2218c6a38799088e21843b3846f1e8e13742ff88690e6a127a026c471006a00e403180650ba217cc2918621009a219411185510aca1fa41a6886d21d6454443083cd1d1e44ac3cb81cb0ea2208c3d0863500f50f36030806515950d362e8804d00c601942f9852304461fa42b2855110ca1884238863700c200d401c865f0c5a0d34455846f22a213246b68860869b18dc21f84471982218c3c087a08447174402688650be618842388637006a00e477f88690aa6366c3d290eb0ea221b432887a10c5a12ac03dce0b10c501362f9859d0c4211c431b85170ba2003400983b3009a01ec25587f5078a21dc2dd91511a921e9c3d288a50b8e16a43b087510cb2087c32885970aa61474451407b8c4211c403d8877044638cc7558791111a32746b68d9b1145088e238803500720ecc31b88a50c5a11bc21f8619088e22346a08cc10b6a1e0480888a280f700d401c83b30b7635246a088a5141e2232026c3b30be6167428b8471048600a443c87f5108612ac25784b5096e21cc2dd841b22a21e9c3d187a90e5a1cbc3b08d3f0d2e335c1e683f307ea01ec63984cf19aa05b4064834d00822cdc22286b30d621a3c34f8dc504460132439c035007221fc4398a0f8c5a382a421c00d0ba2004c3fa83c508e217cc43c8033001e217c43f87eb0f8a283c0b4809915e2210a507c5a9006e00e4031806520e619e4582485f994e32fc8a847f58fea21e42f9862108e218dc29180350072018c032885f0aa2159456986510ca612ac1698b3d141e11ba59ec4710c6e18648084ad388e218dc2f98061006a00e403287890f02378c6608ead087e22a42378acb9ada132242fc7f508e221e45658c730e9a1ea46cd8eff0be6148c42f4acb88e218dc2f98523087e3bfc56588ab1b36217a455c7a70f4a378c3a888aa959717cc291855310bd22ae310803500723ab432884ab08de22a631a862d106522861388d2a90bf018c032856521ca22d23fac47110be1d343d48d9b0fea21ee0f880bb2149217e3d783b318e6133c21f815b02be217c3f2487988e236443c186371a62366c6a4887910f63bfc78385510f9921e62388d910f0621e473c489f9ada02d243cc5f31d02056c21f84711a62366c3108e170c6e018401a803900ca3fdc26488931e0e11ba42fc0bb00c200d401c806504563afc17f8d2b0c0e11bc19784c909ce066a3f8c1cb16b917ce2f98ce1114117ce67085f28f9b18dc01a80390c3e3a143cb87910ea235bc32884ab08de10fc63945f390be1744031806510ce17cc2b287f10066003c0068879115e18b433787cd063a0264426816915e121e6238861f1d0a1e5c3c88751193a1e848a8888f1ada21e242fc5510be700e401b85330ba2219c2f990e5115d17ce7428791193a11c46cd8eff115517466cb8037197217442a885f3104f22bc2a98eff116917ce2e88037197217cc413485d8b763d4a413c4710aa2209c2cd85531a8e3bfc43d482788e221e4317cacb1a8d17ce019803920d117462388033007241a46cb80371972174456585f31a8e21da2f9c0371972365c019803920d21744565861f0c6e18bc32884ab0be6351c43c462f8c3e39dc3c145f3806e32e4565861f006a) (ReplayFast.packedGroup 6 0x1024399456d8ade15b485b488f9cd221fa2e5c27f0561049e2e58edf06ea02ec131822d0452208c01381271d71223619a821305610ff61ce83fd1fcd221e24284ec85db17ec176487f8f523aea39ac15f0e6921e62e285a90bb921de0e78d588417082c82548738cb217042d4859690e343c4411443188622e7a436cccd1f7107a60f4855f20f521a642987fc90cf1ff42f148658c5a11ba1e1c64b0b96153c6ad837903de04b41e1844d09510dde0968c9b03e2173475c8377104602dc85640338b420c640198cae90c706cc0d7807290c3009442bc7f906911dee3bd87651c51213e3138e3e909b17ec1784849826a1fa470d8cf281e303bc0b1404f81de1abc361804f166d003600680f0908700344c3483d801a2c1a41cc00d160520ce0068fce89c7003427145e7801a179a416c00d225920ae0069120904f003487c41b1801a06c2411c00d1dd920860068d86903f00346e7481b801a36da40bc00d19c520560068dea901b00347394809801a3b32403c00d1db9200e0068e1e889b0034226426f801a09ba3adc00d0eb51ff60068db48f0b00343c243bd801a0ef23fcc00d1ac51fde0068cec804f00340134073801a01ca3fac95512de0c4446243c581220f120f5c00d03d51fb674f90f68fd700341d48dac8fd304d408b47e581de26223f1c0411d311f8631390d28ec717143b147db8cba39ea3eac03b14e11f361128a988f8b0cac45b47bd8b463a42143c521050d0bce2de82f28f6f0e1c51647b383ee3f4a3d7c0c3166d1eb63238fde856718d415942b18c6a0ac215bc635056d1eae13581e704b11e7e2d6903e8ec70eec82c46298c521d8a3cec3ab1f5100de0188fa4800f0aac7b3400187961c5c355809d0002001c01b42b98c6a0ae23b6c3cb0a011da618c831511ed1cd61888da08e4f1a5465882791e2e15ac17547138fb23a143e146e98af616042074409828204fc32a4405881210142cb42b58c6a0ad2369c00d1dda3572352c27f0d491ac62af8d0a83cb00340f246a58c9a3ac2347c02b204918be0618b2086cf1ad438e80af000e0d9a2fec33f070e0d4a2f9c1170e260c9a2f4c64b0c9a18342ff878d07020e7c23445d18cba0a047ad45cf8c9a04b4252453386ca3ba2291c2c91d360b32280c0c91fe10a7e70d811a853b0c1c1128279039618a42cf87990f2e1e446f186eb0dea3374295823d1f26090414e829f05e20e4c102817102763e0226ec15f05e112d600686131b6235da238cbbf02ee2daa212c01f004605a206dc0db1df50f361c88350807305b401c4065826e0462031c22b04b5018600680451bb5017e2d585c1086601362ae85dc807300ac0648faa806f00c41e5838f1cb90036546800c80671bac3cc8666802716541f3400d806e0f34182804d001a018402f806300ca3ad400988b90ff21f6c1108ce11166072c019887120121bb46574033801a1fe4110804d1172168c026800d117200cc01c9069110e32dc8a18798802700340098eb5103d00de1e68eb5001a018402f806300ca00dc67088b2806f00dc00687f9009a22e418a8df2879b003475a8838809b3ad4026429582be44a417842938c7617f2026c00d009a365c438404d801a3a7441c8a8f116200cc01b87f903962a545ae40358c6a3cba014c5a90bc500462cf8768801f05c45f5400d809a10940068a8d1066003c006804d0faa00d40198037176a2d74427817117d2061c617400f839611c2006c011084a0f3402680331d3a00a4006823716d60c7414981cb001e2b3a149c3cd00662084007c32516d90036212801100523a741e6803718460c740068821064a309a006c03718460c74149831d006600dc5ae8035176a003c006817102d22fa2149c3cd21761ef2014c033006e3892008c425002200a418383130f7a1094008802906260c141e68033006e0a4c25a8c9f20260a5414c8c1d16ba0cc45ff813901ee1b5c3618f83179e0afc60c824b031e2e1214ac035006600dc5da823b16850a4e01a803705260a545da44b5806a00dc60f8299177100a60088305150a00a44108305079a16f464f815b0b9e431c415402980220c14542842500c2017c0318065061a1ee2008c04d002200a4238cce1115d0f2613c8eea805301340088a8d10661eb41e68425044200d40198029006e072c70986e90e4214ac7568393079230745da8b5d06560cbc60f884f17fe04ec1049100879300dc61140119e9e0f345468a8f009a0c74008882d21762b3a008c3cd0b7a10941108a8d063a00cc01b80390b3e004425a847103961da45ae83c9185111c61e682210b7a1edc4108471206d00460098011001a10941e685bd04422a342d4831d0466196426e87b71a32208226ec59f006600dc01c81cb0ed2307457083af1eba0f9a25ac3cd044216f4411883d1c2611c61928da50dcd109602684251e9e1fda212c04d0fee3a7418283cd0fc60c7485d87e4879b0f34009804d10360c8454283cd80261ff4026881b151e20541e681cb0fc10f36009804d10361f840098033006e0f342d888070f3a1eca1e6c01300c2017c007800d006e018c032831d10062e3c0b4815f17d10d3e19284b4809b338454684dd08e2004c02687fd0fc2205418a8cb70f32378c75685511a9238fc404880d1d5e426440b404d951a13741a78471079a1f8c02685cf1c7e1fb21e6ca8d09ba))) (q (q (ReplayFast.packedGroup 6 0x1792589cb0d07260e1c58941e7825a079c1644db585ba0cea6cac5ab1b2936c60218049081936b61f685dc90e321c41664da18b5641f2218c4310b0238126cac3ed0bc536466fe859b1b521e626a2cd431a8a19926c4ccc10ea5361e1248ed29aef166c3c94d7389b633821dfc3bf0179358e0fb8bde9ab712f425f8fac945b28b46fa4b97852e30725c4cb97048a09245c44b5798762f445ab8bb686d30e241b4400f801e2eda6abc157067528b65168bfc97630cfc1c3836a94cf2ec45db475f8ebe0d9c36446a981de22b408c40f781de3882066c6a901ed00060668000812302440b444318b8a10c20fbc1330235078616e8a66826307dc0f0410f8262043a439c51d10e534ce2e290449a47139c50c468f81921a3a687c18b18a112260cb8489033534362ff907099db2f2c6768c5a9a1710941be486d96f62f245d08bdf10da1d7a247c487091e0672303c6071a49341632e82f51072186a67dc12d033933b614b8c2e968f2d1c5d045d38ba642cc7f94bf99046417a374cb7917f205b460843e387761ba41f14ce991623dbc0894ce39ce20bfa670cc1316f605b45fd445b9632300a229c0c701a62e321f5c58508a6116c1f5451189aa14425aac0cb019a3122238c47118112d3e6fa8b55169e2eb260cc20103f6306266ac17b02f22d0a5d3c13902662e9a5f2ce9f03e52eee06180c916692ec60bb8b6097571cc419d4ba982d605e45f846a98d5214025a8c3bb1fe515ee2bd8c5287cb383423083e482e305c40b98b6a969f05dc5a6457b986614e462343eb8af60faa5a5c97505912d1e7778b7a953f2a7c5a88c0696732f24609816b17f52c665db816b17d5004e2c18012960f097c217801295df0efc0494a9f953e2d9c0b68bee953f05bc5a54283850633da54ec3bd160e215a157cf6311622d3a141c283055d2a5e58c8a968edf1dbc5778b39168e2ea2536c0711e1929a654f8a6f153a29a40b58a6c969705ec5a54b5196a205d45f24b3f967e2eac5d84b3f977605ec0bc8b3e975740cc5a842bb82d60aea59dc1511c8907665d586ba838307040ec485790ae009a15dcbff1a0a3c420e3c2bb0c36163c66a400b838e002a016c02d005e00ac59d4cd7873e365266ac25f1aad33362c18fba997f04cc85181a68dbf011c1068072894b1b7c2524b9d81a22e723b6cbeb16c21db46224c8b808e01ca0efc1bd03bd320e1098219055d2e760618b9c98530eb4264454f8b9a153a046c22d011a097260fc049073601ca5ffc139034d2dfe05786af16fd2c7e0208b1e909303bc42440098012077a38fc64704fe0b2a35fc5ab225d0d466f28271085d000e09c8f111f9a1afc001871f06a12fd63af8ecf1df12fa61cf848d029613225e7c0311cb92ee623b8894976b184c30482cc97571b0c7c14b9f86620ac446a801d1f7d2236170888c971f15f42c683e696eb0fc47c486ab8d721eda04ec0cd0d261a7c35786ab1f72106c04e4b698c6a0a9430d4b63834e37240564b5f81e6430a5add02d014616bc7cf46fb8412415236fc191093d07361008f910df21bec36186df039a045a5acc9c513c60c944c74b5782623c547c14b4f9d16009a3b7caef02f61dba3e6ce950e4918a613c83070f9a43043144b3982e605d459c4aef969e2bba5aac16d02d62d0a5a0c1371dc10f2e6458b7b0796320a59ecb8d07e2311a590c201040a3072000c38f0001003e0078b608c8712bc3214b0786aa009a582c5a304420ed42df8b050ec21d2c3cc8b490bda3a3a582c5f70bd63432581cd231d1d2bc62208e4d1b4d226644c91508fb720f43ed4ad38c6a147432582ac959f054c07281e4896b185c25a429d8f32378c14e8eac9597168c89e4a99888e12f423748438086210a54ac1c103a52a3e1ca8f788b23161c2c8840e951b16342c2840e86d30fc47c486b906d11ab61ed8fa28a5b0504296436186c20f1c3564a8589e61ccc27a470d82be0bc43868be2945b05ac5e54a0f844a0ecc22084cb0e96283c28c85f9145a24b2538c4f117e928b60af900321d9283e11285a5224926260d78158930f43c40b4498596822d8c14b8b589307011402382c893031d4c27a4975808e0844039496d979605ac60a423b909a1e8c6cd4239830a0ce211acb69047208d411d8b5e847308e45ac495d9e1e32324adc17516f925562da85788a4b08ec29287928af30c342bc494f806200bc0158b5684d7057c86341db9ece076c135825a9287141488a48cb82be223a45ccfad1f5e05a22bcc2250b4a15e2426ccb11a7e057c80284cd0aee213245bc4351c8122663d4869719a91fce18483c88f273ad44c287f3113216d42dd85bd0f25226675a89850c6e22dc4ad88cb02be1c9486387a312ea34fc4fb8899129d22de45b861f0c46260c45c894e916f3ad44c288b7130635a4762858f0456056c4a185bd12aa43cc4ba49559d6a431c4c248b99d6a26146b4822b128616f4762815b0b1e197435290c712e922de75a88b713090a0e14181d48f2726044b68127128513de27b87930ccd22de0958f5512e922d61898960916706947ca48b1851a059417e48af842e087415a48ab8b42343c67348a999821e42452c55b2139049e0f8812682170fec27640ed81da042a451c03d1f2e0e2c71d489982be09e418490050e0a40f2449c4f702da4132393c30b0e4d1cce06886550ca2) (ReplayFast.packedGroup 6 0x11442a7861f0cc61e4464e856b0622187c3318791193a38a46cd82710c3e0c4451d80bb1b66087c0af87028ad7366c52344058c3e0c44202856b0e69153e30f80870c96332477f8c9b0a9e15740938e6306f60d1c29e87970ea2137229ecdfd0cc6168c3c944dd9dfe1544783865308de0b4c6848df2880b400473282790b6a27921f2c3e5064a375a1f2c61f1bae089c39a40f9862236e205cc6770f4632c43d387670ef614f451e81dd2016087c26e40879d6a021c05c862d126211442c48ca91d3a19bc47f88ef060a0f246ab827111b902e66f78087817203e42c480870ede117454f40878b1203e404340b981f216244c28ca90b1203e44a1898513721ba42e285a90c5a1964195866d07ca11740a58a69032e066405c8405046708cc16449b99b2e40b24c2c0870dd228b467049438b12355a043c26101521ca405180870b9229b40cb819b02962fa42768437220521ce72b8ec088a318dc64343e58b9229b461487eb0bb903e607c8f4f01f2098471385c90b120f940b281671ec6009c3fc845104e221cc59f8c3d02a239bc26485951c1121ce13085c909b628b454e84ed17d241d2228c33302ae132461483a9168e382207cca6d0b1231d432c862d0cda16a465484511aae21cc2e2832b04e21f1486180f91e3e0b22439c58918ea32a474e862d0cda13642d48d111aae0cac1388a6d03a6109422e8659060a0984713894309da41d47da83c50296063c07c816918522b7c0478fed10e616cc4eb89851372292c4bf8a0f145526e631b89b90a320c944d48579128126164ac89c7130a27d24ebcb951782275a63ac2611c4e16241f2831b187a41bc6ab827108b2136c51685ab09da31d488e83ed029630a42ee46e989da1ba25b8c56d218d0f961308e2716e216241f282611c4e2dc42c4906f1c1a11840a883cb099228ac4fa8a2912ca36dc565827113512dc61308e2708b2162426d906909da2dc26abcdb71aae132266bc15119ad38467b7886c87cb0f948374db9980e292c52e8e371d81361626c8903121926e605a89b9079227920b5cbbf181205ac5f84cbb9c1e300a606ca0519ce27d25e2c5670ccd2dc66e4845d192925b64b68bfc82ef2dc45e28177181932465338c0298f711746354c75a03a0ea40738271221a1ff2438d01d10e1162679c8588986309241258c308d0706fc3fc440b8b8a36c42c0840b0bcd16260aa8c29036616243418c7502ca059c0aa85e50b020cbc1398f6310663c142e483a510ad31d60aa8f59185205542f285810bce0cbc1578c7505f916263418f051b6e0cbc6368f4f18e116062c085890bb931d630c8e08930b02644c246839e7206340aa868319ae30a487491028d072f640c38155185213b4341900f1b0a31c460ac4db18d530462e984ec980f057c5094bef97be3164627884917f52f661978db71e092f4e1b28af097232eec0608b82971f2c341a58b8e94e308540e9495d94e22f9a2b1c95d182915862b1856100e52d1e2c085890bc109767b3825c962310a42e28fb716210e9e1d389748467070c12682328dbb160c2c585e0821732ec5e98c9f17a62e440858c69168e21b431a8cb5011e203473f86dc968f3044634901516f205ec6f7486d90da31d45a344159f4e10525e9cea31722042c3c28c6c972332ec0858bd3193e2e443948a9f126223fc2768195017636e45ec4b9198e2301c632814117de2e4406181ab0dae1abc63d8ee297a7064c0858191192213b41f78bd31bde31d416d85cb1eca0ccc1648213212537be49789311d562482648cc7103222f4c63dc3ef09d931d6436831706322532638cc9117e72fcc18c831112b12fce4be830d14212f4e6328c070282301c5e98b91018637bc0d54bd98802101c63a8bf318f62f646388477151d37d64818a289baf26bc75589ba9b730c9446e4ccd85b642c42e54c91925e3f844644c878c76292a5a3c8ef062a2322436c97d125e0c4c4f3478590da1e1418a8dd690db279c4e3830f12991e164be83071421038607087851f45042e50b83390216039c19b82191b7201841d1846a82173254276810b032e100450b47859ce23bf21b3c0d10fc9042e08581911929042e64a8a1710da1e14276819302160fbc19b8c21067243441c28e1106cd1e160798083202a05a47b186dd0f0a2a741aa82fb02163332436cc9509da064c1f7886d078e321c59f8b46990f408450b486d942e37d427683ef0326042c6488bdf190e11dc4364df59bea285a36ecf631162009a1b3cc1319222e845ef8c870282030c0d3847706ce1b72234c60d08d1105653f84149c37241447a8307119d38466358c1302f62dea701c5ff1fb537fe56588c69bf724ec3b488d09bef2b444e5831113e137d60708ef09be707c4164425d952a0972156c635055937be00286d696ff030c5bf434987460e741a44d778b4635da6f5c2df05ba01ca6eec319128d376e187831511cd349e31b8d270ca5315e16d8cf0886f10dc2198072984b350c7aa47478e8e438a5e0cbc118ae0a5c6124dcf8b0216242f148398b1e185c41c83029b971ca40538fa3010e10426e4cbcb16fa05dc60a4dc7886e03a2516c4db08b241a2374ca2d08ba1ba2336c5a90cd936fe2e28028982f081c0ff81f9182d35f62e08db71af932662c2857d1cc2177261ccc89193214e461c44158b8a10526dbc3ad0752)) (q (ReplayFast.packedGroup 6 0xd9428c844116923744082874b0156087c3b3840504c504862cd8d2e810b43d42bb8fca80bf01ec0428121143606d486e89a114022824177827f05b60cec4af822100be02d41b28da70e961d3439787670f523a5c320824b2245017e139885b0c96214c434881f00be3bcc4fc8a150b4a145c08242ef941211044d08a0105de0d1c05a8365099e1d2c39787670a9d133e5048da714010d1e42d85c1068e27e402f91130ffa0c8c6a94347876a31cc1a38a151de6105c275895e868f1d2c6e1895e85df110431f90768243021403d82ef137e295452281b502420c141848ea313e104860af84d30e9e36ac31d81b50e961d9c45d847f211e27c42fc82db1b520cec4c585a50b3e28bc53184350c663bcc3fe8a650242443c32042ef80f6057c1778a37136a0ed419282f30c6e1d1a177d0dd0c7e13444d684cf0cfd021603d80850af2282c50182ef068d15e675589fd13322c144ab454f8c82092c74b42ef836a15e2042c3110b62057c2a789b7147216fc1da861f05de293c0428e550ba6289a042c5f70be217e404245d38c3e10d47798a530a3219a42d1897a8a9f153c30f85d30f7a25c22e9c44102be3cb22d8c3111a8a3aac4d5861f044e0c9439a45898c7e19fc4d24579860a0c6418b8ea3128d15de16d83228ae718dc764456b80e61ff4358454f86220d1a268d0c509a5133e1848305036a3a8c4ec44218f2235bc210879688ff11040af84dd09a5114671487a31a7e134a210c4410ae50d1e30f8e2f1b4d0bbe28b8d9080f701ec3238de900f50bb617682ee846f110411b8b48863f16bc1a341c58cc61e446b7815f099e13342bb85fb0e0501ee03d8ca9038901ee0e28e9d00f623fc4778279038a24c4490863f0c4618b4336854f1b09071603d8dee810b15d4268407b80f632a403d81c51ede0214525815b088225fc52e84cd0e9a187c3cd9134838b021452e897f0b460714525807b13d2397c3cc87911bc635bc6d38a3f0cba075c7f2822f0b5627a44bf90e70aa23ab41a38a58846f1d3484841c580f632a40428a5d00f6136c4bf8319038a0c6c63541c5810a292c5158a5d12fe0c6442789e8820b0ed468e8da6817308ac2e382711c2a20b2009c65d0852381c7f28e2b045e004a043c627175d021603d80b9010a021c18f85b0810f02e431b807b1d123dbc0ad8087020a0c6452489bb0b7a0712082c10512e5021e0438421046e2922210cd751ac1021e4be89410b7a360a009c02706aa004a042c0b91d3a01ec05c84db010e0c6c7448f6f010a1084524831912e510860ad8105063232544538450820b43244a0408580f602e418d8f6f02b6021474484db010e2d9c6348dbb030e08dc3f7810a817301ec654807b10da02e42d58105084229242d18d4514620eec3ed909f135d108603d8105084208ac2e3820f04e234ac12d872909da3d9c6c0442180f6041421080b8812b0254834434786be0d1a228c1870215108631f85ab10da197411b815b19b21d743c88d61114e279c4dd88390b7a11046a08d35075e0ed43d28a3d0e7610a47f2823108421ca47df81972206045423f4421a0ce0d2c1af852b14ad08de86c87911ac243244dd410592fa25cc082894c817301ec26d8421017208ac2e3820f04e234ac12d872909da3d9c6268b79046e30aa05cc07b0842136c43680b91492288c4d78dbb0b4635842de82210f3244948418a80817321b405c85bd132226ec65989a8884325f44b9894d1966259205cc63f01710d1e318901885a3031c2108ee284bb408c16841c5a26e3842082c6271ea902e66c18df480f702e403d8a13140a110431685a90cda3a7433784d912b2271c18289f5181a169404c84eb07661d2c20b872d0dd635fc1e8899b069616f4110900d195e28340e2853480f702e4043845100f6292c60384411d3a04144f4407b81723a7405c862d0cda136485e85a908a219fc12e89dd13a225344c8844100f635fa12ec5a904f2188c1a3853d0ace291c511825d12e5159e0af870d0ae2431a1a3c347135e153e220856c8a7b09c46bf8c9b03e20ff412c44dd84f2188c2ba4105861209e4311857521da28ac26c897f044a0bc438386f5183629641af8cb9020a11aa269c15f09a50f9622090ec868f09ac4d7425d8a32255207cc5ab18ee444469940b997e603e405c8a11068e09fc5098a050c7e14f412e434781f202e45088a13140a18fc2a7825c81f302e45f98a110c3e284c4cd85bd142203e412ecdbd016903e65098a050c7e28447a985a10b3627d47288a0c81732fcc07c8a4907ca02e40938a5b14ba16d428c8a4904e2097452b897d044a0d1c05d907f03ba332c1b185790ba610a451443478a3229745248a3d1b361dec3d3855121fe38c4514425d84e2154c3bd8a3d20fe07746fc8772824f192c0f890ae817303e452483e514ba049c52d89e704f2171c13880b90aa2154c52b85a70c6238c47eb85e11452105c3f38a3d01761eac12e40b98b6a18fc05c412793ce188c52e8a490c7e229c0438127193628f47fe8e6322a20d1c76c84dc87cb29745f98cd1137503e61f280f8880b077432043e587ca10142b3831108a209fc29e861f0cc61e4464e8d9b1eaa291a29ec61f199240443c186950a79101620285678b46159c1358972880b0c441f284510a9e101430f86630f2215ac13c82e921b227722b5c3e50622) (ReplayFast.packedGroup 6 0x574042863f07ca3aac4e4867f0476264c43d89ec87cb05fc042815d095e18fc1f788a11d5625444188835132611042de8221198219dc25389031a82431c37387530f4a06940d1856902da13cc39d8241047e3ba40ff838908450b562d8844111510576042817f0c7e12bc311815d088233043a98781052313d432a816f05222dc20aec15d06460214311817f095e18fc1f782d5078e3aac22084191982216442a83978ea61e0454242d58c4612bc31f84ef09b6319413080a916ce3aac20c89f90132257a0aec0850c4605fc257863f07de22840ae844119821e041f2865082bb188c257863f08823aac66086e70ea61e0427a84f30ca219540d281a3072e0b540ae844510d621bc21144458af2240c2d285710b7a08fc40e88190de50576288815c87a30c7c224429786223772042c2971b2e05fc04289f10b1220ec41b89530c3e1e5c3cd863b095e168c39d87510d2e2b1c7748d8b0caa13d41c68135041222ca042c17f0a9e0a5c1e885f10aa236841328271095e15d40428e8712c2268c3cc87910f36168c11086eb1ade1a5c2df823e87a305fc1e8829687cb154487343d18cba153c0eb8fe521ce08bc2a886230f421e243c18de30d2a19944c58ead063e298a14bc17f07ca32a414b89cb12a6274c88d8441099e13ac13284171b7d0a5e65486230daa18ec1e882971e9d0f4620c8961013227ea14bc4ef07a218b413080a914da32a42e2866d08ba2d0c2228b4f1a22074c5ae829716ca0cac6ab4445865e3ce401443d19952188c36a84af0c7617143208b23088211144fd827907a1111631180991dce0a4a20cc27908310f460af83d087cb174c22283e51c3202144fd45d38ba627c2222c17f09de153c84184af09b62dec2228099145e3b043c8879b1ade1a5c2dfc5bf17c51b5688d88b48cd30c4c112827902be1c14178464783223d9c16446418b522dda319c999141216f468f44dd82be13722f8cdf70be227c4760863b095e187c72b45f19bee17c431d84af0c46194442687828be3286c31d84af0c4621ca2f5c9c5131e2d640af82f3111d1336220815f0c76137426643e587ca286a2e9ce1913a516fe0b684f48b6f40dc2b889028b632f146c145798132240c288c5bd1289134e2698510880b15dc20289c88aef0c4c184831712bd15d650d898b04f208943864445888a254a2a7c5770ed20c5c4a944459316213c4b4441982be11041e8c57517c50b465cb8c3a84b70fc4168420f814e0c7402f41ab88963c7a0c0c01d063d05fe03d80a70ce2017a0aec9791206259a084c5c50e5231dc6e541078a3216e48924105804a0dfa053c07b05de002e03d8ccf00be01ec053800b020e291452a85c7076a110445d8a7d04564384138820f131628bc12d80b718e602642d284eb0e96041420b872d14ca17946e783d103da150c1a58856820f002c02f8e89014e017c005807b020e25e44f085c7045620f48708271041e289412d8729016e02647b387f103022932083c44110a209c487089d912de287c63984eb0e96105c6f18d7f0bca169c2a88ead1481002e02f807b0212029c03d800b14aa26fc5228da70e960ed422088bb131608846e18a6302ba041c517415d8b4a13ac83084172261002e053807b21ba05fc51b89b5076a22744f08897113614444bc8221035617dc2218445020e28942d28099201a40d48548d510e961b9c3958419093a32bc1e8835302ba002a0d5c63719b62d220bfc07b014e43748a6844121ba276444189ad12de153c0d584cb0e9605fc37582210b4a40342759037224a290420b82650a3243f42f241ab91060ecc0bfc107143d029e02f81ab1d12017c0d5807b014e05fc2bc89e312f632dc3cc8de30e5a43841388a270132413c20b8d7f0bca169c2a88ead149d15e66d3874d0f36162487085788b133b544a94579996e40244b4417f9472276c4b8817f196d029e05388511a8a134e18b83191295029e0d5805f0af2134c4ea896b196e1e6c36a807b036a017c12190e1143a0264053457982fe3b54743894882ff1e446b7817e8357017c03d8109035513464d5896b09a642820d5c07b09a206ac4f18a39136e25ec29ac5a3196e08843cc8791227241420d5c535132a276c4a983b51b4e168c3a5874d0f3606aa29ac3170c4e14d46d38e3f0e9a1e6c65b89690ff6041a29ac88b12e2041c65b87911ade339c51044d180f63aac29a84d1131e2c144a5453593aa21d44d585bd12d614d40838a1c8a6b32dc3cc872d0442168c1d98099201a44948278a330a32105c7798a34835744d42f58794830318c42d38535206241ca084c1b51d49041e21a81b509aa22dc2638f4d0ffa444c6da8dcf1c7235f2053c2e51ad63664053815b16a62db40c083270212041c38785f30dae2d140d5818f177504162db81048aef27c4189898a8a9f2764189896e8a232784189897889a728dc18c896a89a30c5c6a244cf844a40dc3738d6f19ba1df223fd06f187a3382228cd1500f5017e03d8d1500bd10c621089a6884f18ec510847f13a510862288588881730245b5816d17e11016184830d12a1098e27081b504c50f960af8a55145e27c431d844107ca2b4426e43478c3e194202fc05f00f60bbe21684e1036a144c6d884c5098e1ff420584311b6a20aa131c4270a21021630f863b04f21084743405f9d6a01ec042805e820b))))) (q (q (q (ReplayFast.packedGroup 6 0x201a14bc5ff0c0a128a14acddf093d0a462458df082534074096864d02510a36683822f07ce01ac1a24129a1e204a2135c4050aee0a5a11dc06b06ae0df2114c64d045108de1f68b06845f419c1df83e682533444403812902d108a60968edb1a4901be037819109ce193409582c91556173c81c84250a8a0df2107c2dd05be307c2e741ed9efe2b0a0e3c64d05ba138c3698585038d076600581c582560c8a0bbc12d032d05c62788a8e82cb3c7c369415d9a121174251411f9ec63442087c1d9021d040e0818bf0822b0534722410382e22efa05dc4ed18d9026635080338d921fa2014ccc11301002e00584511d6a00a400580330b523d0c1828d97195202644ea8a3913fa02ec4b540998132278c4e29151109a1e8a04cc4ef09da026420b8fa316fa040c0e2897a82070ed42dd91510f9a1ea40b68d20813335fc27784ed191a106c4f98a271a3210c2042c225208100a600585a9010a026401480330c5a32a46cb8f430cda3ad418284ef09da37041308103222a106c6bf89d308422702081c26108ba02a488a8bd902ed021675a800b1952002c04c8029006612bc081885f010a364c0ae872a820716a47a183051b2e214421389fa816317042d4855b1de618ac7fc83a30a5d00a675a800b013200cc22080b113b618fc2578cc10ea613cc20b8ca91386232c13583250b6626341388028816300cc04c8441001618ec31184af195202c466082910ea61e0420c84f309ea2104422873307ca368c48140b18c76110450180b10612137204cc00b041e3e6403d40958f422b1c3c185692215002e75a800a810f15441b186890169002e0438033001627544f189e109a63512005c087001600cc4ec885113e1002e04380330016025404c8c250066021c04a800b0132254c2a785a3194102661e389db104a20a431f861f095e39ac27984f50e661e0c6518780812b00cc0438099184a274c04c800b12a6153c04a8d60813327344a483191155021e0198115010e28dc52a91510f4634fc04c9127141102660058a37013229548a887a70b7622744bc83b50f9a056c145831f105a29346e189b4813329548a887a70e5a28946c98978810f00cc08a8e870f223274043809922a2040a04cce870f2235bc50591271471021e0058e870f22327418b8087013235146cd8875146a20e431b86770b7a16ac4d59073045629f413881ed077902660058087062e351400580871d0e1e4464e8d9b0f321bac3968317143a28d431b85a10cee25ac26885710ade02641388caf079e072c20b906b1465021e74387911ade28e40438a27023e26dc05c815b0939047e582897a810f3a1c3cd86970f321cb418b85a121de021a08ac033022a047c0b288510c7e28041848623083105960198115023e2144005863f110221f431184af02ca0f1c2208cc1072d059600584ef143e25bc841809909da136c5bc4115823e00cc0058a45095e188c31d84ef09da190c6d38af1082e106c3a48d6f06c60d94517873b0ea21d4c53285ab1b161e8427a85c1022a15440d085e11936447208fc6271eaa00cc0058237023d05766b78da6823f0c5c3138889110a18ec2578ec10f2e1e6c3a8869709ea13cc71f8732820727f474387911ade34ea058cb99140502563cc872d1b2500ce75b8032810b32a436a84cd12c1004e703827504e6439c5e3865d10723f941188e7120d20fa46c78013101a11940b2828d023e040a019c085006602c44a58ca913c617ac4e2830d04760252058c15d1b2e02c205dc6370cd102c62d485c507de422465481c50c6e19a44f98099076616945438b7d0446266405d82711b6635fc59a8b61043e105c1fd80c509d635445b780b1088616d435c836c844716f41108d54838b0c4c5138a0b04f2089414a415d88460574654895682bb25ec0af823b19a625dc43d893e812b21ec4ef4033810a134c0ae80331296278431b861f0b4635940e285bd138a22844c74033810a057426982230c6e00cc2148669012a18cc05d82711b662d446d0907f04520f4204ac17f010a134c0ae82230c6e00cc2d58bc70776171432e88a11072165c10f822f05ae26d42de86770f4e378c375831f149a167c0e580950a550b5e31186371d0e168c6968d651cd61e643cb85fb0b7a16d46f186eb0ea2202c40789b31e4239444d88ead1c26155c16b87e0806705fc269815d0446188c31b84ef00660c8c60a403389de136c4509083006628944da8099076616942de822115023552019ce870b4635947468e6b0f3215c42de85b50e5a1bac4d389b3112600cc81b84170396099483589b0844725e431b8e8d1b06057c2de8957114224fa0aec4d314aa278c74387990f3605744f18e870f321bac313897b0b46075c0e28a0b0cba3f9410f822f063e293c11181cb012b0d2c04a824082bb1cb40bf8a5512f6168c27784db144e026475e8fb1209a0d2c505841721060f2a042c15d010a108e1828f4e852318fc2208cc10f021d4c257862305210216222817f010a05746cb863f088233043a986e7095e108c279861d0bde105c33785671b7e0c744a389c104ca16da224c62d0cd911160bf808502ba18fc2578623198a108e3a9878109e6194420b855110f10f962d484af21ca35fc2a884170f0e1e820aec17f010a18fc0ae83e5095e3aac202844119821d4c27a816f218e16f4450899287cb) (q (ReplayFast.packedGroup 6 0x7ca0d8c29f19e506761308a1682d705ac62c417d9eba0f4c26d4173885210cc1ec84ed117212fc705416b985a2f7c6098133039903862e185ab01c240a42f14167890a440a0b2c4671c8903a670384da81b3097416640c785923d940f940b392ba2fda056c16b02e60c5c5d9408f8046136a044c39b0815009e3fc8308804741a423283e880430ffc070400b804606cc0054013855e059c013400b8026054c010800b025a193416e8083888e1a0441984a2805b18dc79b8654804700b4011847f00420224005402d804611740058013004200b404181570112023c18e866b05ba33ec421812d21e2066480e8659088e12f445c842502d202cc0b2408f801600840be80898e5233ea016c00b00260084011802d0107055c10c812d0c9a04ac0cc819d21e20364419844f095100b6005812d005a002c04181c50471020e0108198805b00840ce4023801600840418023011200b2041c0c70042002c14b8083005b04b4326812b0059008e0058021004500b668882d6804704ac09481768043002c095800b015a12f4009815700420b7445c80bf00ae33c46888a71030e008c0c8819309be139c27488870902109413a833901d20c8c32c862d0b520c340e3866d00ea023c22c8db30bae408c016410383fa2c7a016c02d19222e2460b82690dde06c43788b9b174a2e9c78140ad8026040c191800b09ce008468880ac833f371c45c805d086617947bd8d94815b16a432c8cf1088e067c31680ad0b9e0c3411d4103802600840c3802319e205f2056c44710ca365c53f85ce80471cc480a83391b2e0c8a010c00b0256004c011832d1e9e02b4010802303b2004c196810283b3002c00981b31c92005c25e8dea804700840568b4f015a002c0ec845d06462a7a010c00b02560a5c0058013065a0cc416e80230041067e223820f10c9008e337819f0c0a173a010c013052e008419680ad0205008614b800b09be004c0d9832d066206340a980ad1c92111c67480230042005c00d8deb0b9e083c3698371073a408c21782371e86136c1358c6a852f02b4063cb4f001604ac0058013088e392401180170036031c3168659027b138c42586d2818f02b419183be815b002c05683bd00260cb41d3829701ba3efc00a81531ba612f46ad821d0bcd02b61de8ed11b2e004c1de8fbf003a29c406e832d19c60cc47688075074e09ac14b83c70e52374c1f08b9318ba2efc61f8c671846318c62f8249018e02b409e839503fe1c5c35943bd801604b43948196874f1ca40098d091c92006c7df819687370e6c86f8be6873705bc0bd8b4c872f30145f6816d16c90dbe0688fd082e72ea40b98be682fb11c466a8b5302fa2eca1a2cb9116a50c5e0b78bac86130d7c318846e81231194079809107cd0a5e5e48bfb02e631aa146c4451891076632c846308ba37341e841b197061adc60040a5880a2b52009c00b025a004a037c447097a12942ff8f0915320d6426d401380de002c052801304e609d40d881af065e19bc14b88331a1906c603783ec833f01240d981af0fee218c1ce85e4802702940058e0100de0cec0d781b300260cd418e81852266111c6cb81b1061211341088402814b004c00581d9187a0a34024839f014a08c43fe40a580260cec03781d9051a002c2458483066a3804024839f10c6067c05281f5030a136c6278ba116f6361c63f419f80920e7c43181850b5631dc358837d068a067c00f851f0626197417a8d051f7e0faa146c00b00de2a0a114cb89188230cc1258b8c83b301bc114800a836312840248297088e3a0c23784a306820e6c32487fd03620e5c210828d082901be009800b0322061c19d833704e609d40ec831d00de30f4184c231097a22e2037c013030e0cec005833703b20c7413a827104e606441848013001607642d4865919ea111c316806e8613262418f88b883b3004c0c381d9066d0a562d58049090a262460f87f7086e36b2146c561162106c622383bd0611067e7038d0a8027002c18b827304e209d41d380430e52004c19781af031a0624431819f03623d3c08141b1822612f400d84a106de02f2009c317074e010c139800b0026137c0d888270331004e18b83a704e2002c00986590b52109c425812d228e3db42e08ffa8027002c18b83a7066e1ca41918d73008620e432e872904e216ac0098ffb011617042ea868706060a34307861905290efe135840a874f0c5c13a827104e6002c1d381af084e04b436f831fa1b60c7a081c26b02050e9e0bb800a862f002c1df84430862002c19d83bf066a06d40d981af0cd6111c2138317089a25d41d38a98889b16a42f285df0b8a445421e83a310c911166238b8d188a2dd45f544438c0e19b2218cd97077d109e201800a8847160c6f644218b8a1d642f143bf801604ac6ce4397888e128c32482970942381c1cb846f077e10cc20cc3a10bc90b465ab82d1176d101655c816d15150576223815c87db002c095864d025a0664212887087cb150c69443d1890e2cea184c2971d0508c625f8988833f0bf430782ff046235e47ac819f061202f21e7c5611c610c3628e85c106190f2e3b884da877f342422e8f611ca612821dec397052e11ba1cbc459227d0dce68385ce86db1ca412c431f8c9a148a18bcfd51ec10c4e32e906c861b1934095903886133d8c4588027089a0dca16bc4a10092) (ReplayFast.packedGroup 6 0x376c460830b117d073627780a709be144a009cf63002507264898eab1215070630f89131c2e24a20bac4ef0796029a0a5c9111206249a00cc01f003103b60b68eee81d304b479e409d80760272070c56d1d2502961978b9e812f030c5b140938382076a037c1371145006600c886080a700941ab404593062fe2006c20101d90006594860b0c2a000402e8043002a011c00680450a0e3c148a581871f7e2052006c00100b2015c00a805d001a0294037805309921364051809709ce44540494053800200340528057002a028c04b805280df0004006806f014901160008e5b01d2012402380450a3a2c945578aed17722c52052c0e90092011430586150a3614748a585c91536224444a8553165901be0528001002a01bc7be8096814b000428d851d0fb21f3c3e880530c3e39d431c85530956395a04bc00d0002016402b805b00ba163c30b800502ea0bec45c40539cb603a402480450a3614743e487cf00a61f42049c04300922a34074851b0a3a1f3c3e887c70aa62a5a037c00100ba3262029c55315590006597809300de014c0008dd313de08da040c0e70101014e037832f00de0004029832b012d02061d4881a80a700040498a6b162601bc11889ef001a00145868031065609cc138884b15ae02043f5812f0296014c6c680a4812739b4000c06f0c16185c000833110960b2a000c06f0afa180c0008cad14c20e842ed8adb041e00342c7861717020204049830118e22c0457f8ab501c205d411940e1a05a1ca41e3825b1521000603785db0a362b6c0068b0d0696001419789ef170224ac00089b909b2232448686f703960c84477400180de00341978adb000a176c28d8b8101020cac0e6892b060a15441328b0d012624bc2cd8dfd0f32378c375852911920724070823f00022c6a070c51b1256166c2b88221044a34bc46e88ff1d86075a037c06f192d024e00685470125036605a88cd061e24da049cb8f09b5003600684fd165d0036006809315b639b2049c585001a15f4366400d81b2038411d808103063424006860b0b1a163c30b809305b608e412882ca84770364305861704720cc416640e181b2135476840d981b203840408d09047227bc04840d98a3a182c30b857d0a4235fc06c40e18a2608e419580e103222aaa070c0e1010208e41958513155616342c7800d032a024a070c4d501c108e62c2857d0bc503862c2857d210d02965898239014a038455d4239847208240fe8ae484732bdc0fd8aea846f2c3428d8b0916662a242928ae0846308c41288ae884672c341a5858d0afa0f9c4868c7114ed07360e68af5159908c6020803b1525083e586838f07222c5a0f6c2170561076623b8b74839b050c0a08ac082eb3dfc0f68a6f02ea2aca0e1c4ef09be017a0cfc00b000a3a8a0cec9f7001505f600f8fc082e734042e582c90c9641e20b5c2710263333416d85a70c6a33342e58fdf0592192c43b409185b6172a002c09103160012037c5850afa01bc2ef40e980ba016c33c40e1957a014c586803115521a743728ac9026102960528ac1026a2a92052c133027e2a9a04bc45d15f1001600580050c163f7a048c0050f8a16142be85df067601be56c85e2800b002c147800500de0cbc196818715722bcc57d884903162ac2037c00500160cb4037864d055a124c680406f800a01bc005818b0f5901be0378091000a0cbc005832101d213b2048c00503160cb4197800b051e2fba037c1870009008663c84f118f9001603780050042002c1558b2b08ca11741538091032a02946e98b2715aa2bec5718b0f163a0f040a18b9d04023e1c2788de0812318247ef800a80430244005806f0386008422b803502e5008675a8091000a002c03782a319c21ca40cb8097046e01ec2768021142d025e005863508c2083c67e8cd707c613b2048c00500160c84048902d1ae5024600581cd00dd001600581910f5a01bc005831b054e070c190800503222ed419d8bab012e05f42d58090812f0cec07985ab02d2430c2ea901e800b0644037800b03260aac1538321051e405426d8b7b18b22f7c6098ba1185a05ac04b81331f221be436180051ac60fbc23a84ec80df002c190806f033e196c27480e109b602a47d1819c833f01bc0e1819f04ba1cc4816800b0c6a1ca41f0823107ae1ca40cb8dd3001618d40ec8be9220613b2118c4891c150766276905d08d906760ce807a833f01bc0ec8b3880df002c18d832120de067c005832120de01bc26d81c304621eb4119819515dd08c60378239001501be837800b06360c84037819f86560b841718b4f09b6064c0cf406f80de2d3a0b9c00b1fca08ea037d06f00160c6c190863509b6064c0c8825d04e609d40b9806f09da17141dd8a2d21ce103c0ac87f680df0644118829500de22e2119c27f006a1c7c4c186830569070e0e1858b0b26160c814825c83b3002c16d8baa8387164c005831b064218d40ec825d065608cc5a782a30556115c22e861b0016115c0e190cd051e023c0458197028a126c23287fd00f60e141cb83c1129e30641348f95027e050c6074269834a0d12119c58b0b26160c7f6819104650976503800a847727dc276423983221eb211bc49b1d6107660ec8ce0841f33f470641d9801641bc18d85930b06162c5af41cd854e0cea0e3c20504d2340c16c41c38b26083412681c315a6))) (q (ReplayFast.packedGroup 6 0x2edc533810c83ef03ac5e8813503ea07dc65f86cb00161c047e343ed9a1e0fae07582d3214e300a1f4c461176d0f9e5c6819518a100de01b8c4e837b00246244037988e010407581f5037a2d8401580371806343c5e8813507ce31245aa83890d420b443648beb01de1fa21f3c0eb006e300c6878bd1078e311c1ec8c45070e0cfc1688beb01de1fa472186c485a3061c6284037837a2d841e38c4701d607d409f80c905a231241ec803718890b46623804107121a3c7898beb0d5e0b447dc800f801e2e32168c00f167906f61e38c4701d60f741f08c49188a06f41688c02837b311c0758d0f17a204d40de80db08a50f5e06d8b3c85a304fc06881bd83ea00da089cb611806299c65d817b1f4230fa075c2dd1875006e5f5800f83263142004c00916c23f640048b61001e343c5e88beb01de04d40fa81170d961c0416c828f14e5003e6878bd1176e003c08640098036343c5e8813503ea01b403880e501d6314c10b8975183a30cc0048beb01de045c36587011a9e2edc2328c4e80130b4c6878bd1030a2e3462082d100120a3c89940eb85a607d46878bd101d62edc5ab83d7021903ae230864f1895006e16981f5188a006c629839301d6002c1478113001e313c22e8e22822700ac6878bd1026a00f40c28b8d01823e52075cd0f189e2f44327810d189611745db40db831a314200dc06d00e203944ba8c331a1e2f4400d80ef01d62fac5db818522662e34620828f0011006e6878bd100da01c407289751866085c60e81bd005604d40fa803d022e1b2c36286e50e021ecc6a782d904862edc147913302262fac00d807918821a34125833f171a036c623400f801e0f8e6e98c4e87af0a3c00543d3875625d20c7c18f06750f462328c44877b0ef46258c4f09f631421dec3bd189e12ac09443cb85523d9a1dfcf8b1cc62e3422983ef1dc50ef662784ff18a10e9e1fd8e62831f0afc0c78c4118662e3412c824b06ad0c6618c8bd087370e541c4838f1896311c6228407090a398a1b9c34111bd0c660c88c5085e308743fb41ad824a193425f84a2803f007c71540f185ce03c204ec07700760324015809d035909ae124809683af09ac0eb4287898e13143fe423d8252143a0a9c3fb1e15047e2d1831d0dda08f208ac307079102de26f84e9016e0c6432c82d702a502de0ce84df09ce27dc48b84df11de45442dd8637063218b405b835707920c1433740b789be1f2c18c84e70c5a111c32c864d04d20a1c09680b7031a047c08a87ab10c62a6425e8372816f0a2446487cb04f20ed43d18cb10f4e1cbc112830705e2056c0cb80ab016e0fdc1b18c9b153a24b448685a520c10c6626f84e713ee002c48b84df13ee0c64172839b0f0a35121cdc00b125d0c664fb8318810b0ed42d180850f221ef218cc4df09d2054a188c55b1bce3d9c7eb4153801624c208fc5cd03e2152c76f8df3043a0e843ad81530fee035c12c40a78622047c11580a71ad2289208fc90b023e13bc02f4311934e0c644e780a7144a047c188867113e50c461888a270c6e1fcc4854319814e28948a0811e8623333c08f40a78cbe047c27780a7121505ce094850c823f242c1cd8a25074e047c4f98963062233ac112870b05e21d3481d411f8736136c485800b144a3dbc18d8e89023e258c18c8c69032205ca1d3c90b0016056c0af8f6f13e50e6e19c890a83d307a46bf853d086e06bc16f873686d7207c43343678e9a1a5c39e8be309ea13cc1b38d8a868b17dc892430b9d6a23943398f291eaa236c1b5830b06890dae75a88e51e523d5446d8d450cca23643c884e7193a0f0c79243578ce63c8c45e8eb511ca3ca431b835711c63a7446982791b2e235c1d985a501c210fc2fb844111b60dac1cbc76b0e490dae75a88e50b7616d446c8d2311c10d5e3398eb511ca18dc794830f1a8a168c7aa8f5311b2236c2da84e7078623821a5c4ab0b9d0d164fb88d2801304d43a0824b0df21b0c37080090fd105ce16d817282d705ac16d800a86733a74005416b8466062c005816b066908ce0cf81c38016070c7508232863b168c33143178c6e18ec49441d783ae386a137c4c109861ff211cc61f1e91083e27d8128839309c410741c18b8a10420bac26f0675059687a8d7f087610e46f5414b8a6224e2094c4d7038204a427e8f0082530594094893b038213541e5842d123a16ec0a5412989aa070427e81c9025205940ba81c0839305940e0812b02eb08e421681c882cb13540ba400180020592189c00106250a460008290822b000408a430d80022da2156c00105590c06000905685f700045ad408d80020232170c00121850b5e00086a4857b000415e42cd80021152165c0011f650ad600090f28567000483942578002095a157c0011ff50a9e0008fe4849f000412740ff800203fa14fc0011eb90a5e000849481f7000407d4035800200d204dc00101350a560008efc84db000467742698002186a12ec2e105c6207a0e0c4d50381096e095892684a3234465b88f6825304a46af423b867e0daa11cc9291276386448942378b06162c2ee423389de137c053423186360aca0e6cd131b4d070675a851309be07340e089110766249c22084cb0e9a1ea449d84e122a224720edc26d0bc907060e684e10382072630f81db22a21e8c34a8e330391083e21186c083b7245470c890883af) (q (ReplayFast.packedGroup 6 0x3e1c1e84051826613c41ca807b08ea1cfc08d404f80160a3c0878bb6808311d4354400780a2013c0ad80ab0012300c5798c41032e092c61982c7057e30ec09f8007189e002c020846708ae172c1518268800f002460180c300fa056c055819b032e013c620824b186601b436b86af015e0fbc38783bd1876001c09684ed0cea0ca2003c0091806030c028815b0156065c0278c41049630cc03686db0dfa0b9c61f80071642375416c406d8012300c15f8c3b027e069a028c15b0012300c0618bb708b6014435e86d917fd01465db80091e22300a027c00918061ebc35986c7009e00bc5e8404f809e002460187af0d5e1b5c0ad80c301560ef40cd82bf187604fc07e81a7000a30fa027c0ab04b230cc0048c030f5e1acc37187b3183a0d5c020c15b0012300c0058b1902de0aac61f402f82663b92004cd0f17a231440c3818d17d62e3462080ef005e30cc12c824b00121acc36386e30fd23e0c3d98c3b176e3074154803780160d5a004cd0f17a231440c6818717d63104004802f186600dc6258155171a092c23a83bd166e114c69c8c48806f2e341258475026e11dc7728c470d961b2437286b5166e014422981e3189214dc7ff402f801211d41de8037005e3c14625402f806e00bc00484751a1e2f44628818717d603bc0c6813708ee311c0f8811707021b2435a804e806f00bc12180091a1e2f44628818717d603bc0c68b8d006e312c09b8477188e0e7462484531f8500de628818d005e3a7c0048475077a0ea41cf8c10805f31440c68b8d030e2fac0018037189600bc0f9853700da0ea41d2839f008101b60aa800908ea0ef4264402f806e312c0aa800908ea343c5e88c51030e2fac077818d171a00f41de8025037606fc60e802f03de267c62384c900fa0ea41d28c49188a3e2419f8e3c8083311c6248c45067e0da201bcc51030e2fac6878bd101de04dc7e4800908ea343c5e88477188e00dc6298c51030e2fac0c68003077a1ad40278041073a31242298ec7183a06fc0364041808201b63f684ec809f2e341f783fb1dc6114c6244041804a07bc1bf403787420f942a181048013000c628818717d6343c5e880ef006e312c03286c90d6a06345c6800918923e24623804908a6310403e8f9d18662cdc121804110c60e841b88c5304163b1c60e404198a2061c5f58d0f17a203bc01b8c4b00ca1b140048c49151e06345c686c90d6a01f422980af08360fbc7c48c470e360efc20c8c4518960dec19e83cc80133144620818d171a010402780470011013e027800310c5013e0208d0f17a231440c38beb01de00dc62580650d921c740c68b8d00fa00f400183bd070a0eac1d1839d188a311c018833f0f6e08ec34883ef0a6e15ec0dd8be509d9010601b8041073a111c2e7404198a203946878bd1030e2fac0778037189604dc620818d171a000c0d78863191630cc12c824b0f6a057c2f940379a1e2f44628818717d603bc620818d171a068400183bd15e612ac0aa80370082105c0728073191630cc12c824b10262044027811d09f2121c24086bb1306357409582ad0d961d5c169827708f2002c3ff86e50dea0b9c77c87b3053501066288187031a00dc00180410092218a020cc51031a31242298d0f17a2061c5c68c47051a0f5c1c4875f07d100de1d483a5073e0a32004cc3304b2092c408400380062fac16883ea8007000c6018d0f17a203bc0048c511a1e2f44075813508ea046436586e5006e0b4c036806900e206342428b8d1882388c10b8975183a30cc12581de8013000c6018d0f00da01a407582d300e200245a58e228013000c60183bd00e23c12001c0090082000c019c3dd189d000e0378b8d01860f04075813f001201040ad803703ea0ef4624803318920f1c0fa84f1189e312c1f08c45071e11740018bb6806701ec23a8099189e2c641f0803308ba1d0c6258c430971026623a80c31bb206f2037c729001100ce1ee83e118920dbc622400980820f1c0ad80eb16c200246018cbb027e0332004c0db16c200dc07581f5171a01bc6018d0f17a204d4077800914ea00ca004cd0f17a204d4060800918920e3c1ca8c4518963b841f78e63090a3142037cb8d07822d8402083c7006e03ac0fa806d027e03b47b4868f07de107462485ab0d62341c62283930722314c625879d18a1010601b80eb00d201c41de8041171a0264037843d07f63142037cc03027e056c0fa8069189201bc0548c0316c232ec04e41bd97a21264628409980822e341e08d0f17a203bc04c8ed116c1026607581bd018200ac0758d0f17a204d40fa809900df0e3c1ca8c451896116462740418082036c6014041806e0ef41fe8c491d962d840fa8c51032a2f441cd8f9a806f01a401b804101522d82020cc51005603ac6238041180607dc5f58d0f17a203bc1c386c90d6a00dc0fa818d171a03047718f8900de0fbc624850b18950e1e68787e917a101060fb8c47008203ac0fa813f07da2d84707802b01920e1c62483891b190e1e038806903ea03ac623803703ee2fac1f68b611c1e313c1c38b8d077a3fa46284387819200ac09f83ff070e31221ffc38901390e1e02083bd087a0fbc77186b30d3e1f8c1c343f78fca2f421f6c03700d202a20fbcc4f07da00dc62380691de207dc1688c02870f0e1c6258459188907de5b08bd1019207dc23b8c4b08ba) (ReplayFast.packedGroup 6 0xd7c2d78e310c623d7c05090670302009a050c3ab08560172013cd7100ba028401381678b5e419c39483bb04c2059c08441818b5e18c41af8f5f200e41a40c0816915ce38120c0c0670222060405141e99eee104c23b8bb0809f013c25c406184320e8c0738060810b0b1c166402f825601ea00dc07b005e01ec09581f706ae23fc03d801b02f627dc0f4892d11de189c04288c883ef3c0449888ff064a01ec00d85730f461c9c4fb88ee83df16ec1fa41ab831e0bcc6b340b79ab206ac05b41eb86c6173a0f4c0ed122d006e00d892e83c7187c0f187a10aa203ac31d84af0cc2079e1b3879a83c7187c3c18d3f0d2a39f46cf40eb8b42166c4898e31126902e604c8eb5125102ae2de8356813302e446388fd124e0c3c04c80eb21c202aa075c92711fa029c0f489230a2e18940f38357118e09c4112830f063a1e6487f89150f2e1d4431b81e30b6a2494360822d01d507a60f485bd0b6a0d5c664892483d323f446381e38b420c3c69740b99a2a02ae05c80ab1b2e029a055c1e911fa02e41d980ab122a078c46383570b4a089443d89250a3216d43b58d9a83d332a405c41e383c6231a05cc9270172029c0558d31122a366c39289250b7a079643d8356817318dc30f8ca502b602e447e81e706ae231c2d1830f1a8e34bc0f2891483cf37fc47e40b981723dbc1ab88ed118e16f418a8d6483cb16d443d8924815724841d9867507de16ec6a688990066106c276815b03421cbc1fa80ab0335078e74e863711da045465488fc802722c400941df8a1204a20d2c12d228d047e6d082a704ca087c08f41a3876e0ee4345403786ae00dc0d18e9d1341068e0f381e51336187c01b828f03c62664257863b100a200427a84f3034606940ef87970ea219543d0820913fd079e30f87550d2a44d449e41e589de078c02f835683c7078c4d0833906ad078e0f18eb51345078e31b861f1a5a10fc0f1899d0b3639d46a38791132e32742738d9b143202d20f1c35703c63c6434c41e3a2a2366c4cb90810169077e76a893c82df137c11e404d809a170409f806902dd01362e08439009905b6211816d08bd06f64de87a0835b09fc0968eb8834f3ad4489418f8b7a19f2075cc9b20220dd407540958c3e025200ac015050d05ee00a837682cb00540b24179802a07a20bac01504b905c600a826e82df00541b54013802a004a040c015010105b600a8ace804f00540134169802a0f3a0aac01510c504fe00a856a827b00542b0411b802a4342085c0150215046600a8436822700546f5410f802a12d2082c01503c903f600a813c81db00540f540eb802a208a06dc015103d033600a8816816f005440440af802a200a054c0150eb501ce00a87fc80bb0054039405b97ba2f342788bda80b312bc31d836680af197416b4015802a0b6c4c1401580160052024cd8909e5011e64991491911010e220847a802f08840834015802e005405480b700ae017402c805b015201243ec8eb513060b6c3dc87df0f82011c0218331065a096467283570f9e0c947a087b08153012465487d8809301247ac80a90fa23ad43ef815b0e8901260578eb50fbe16d402487c7178e1f0c27389030f91012675a87df01b61f248a887a90d2e111c26f80cd034201243e58cdf0b9d033606684df09c21f243e380a90fa2036e75a87df1c321dec3e185510aa638c43e740cd9d6a1f7c05487d11b361e8c34a865f0e262f1c2768017002a04ac05bc169219902be3e880a98092011c04ec5c11dbd02662d1834f0615020e4c3819880df111c22c84a280db12c42568692807f13fc107403b8e121e9c33d40218042302a00dc07b0f96196475a89310c6e18b422388c9056a23fc00d860f05ae23bc183803b057a0b7416f83c911ba02dc0f5837709461a0404184bd06fa06cc212882080770ad447f862d1192196475a893105ae23bc183801b0c1e111c31b87cb0792237405b812d03ce06b42518681106612f40d98174805f02dc01740338e961e9c661402f825623fa00dc4470c9a09a2007c447205500262ff8468800f00fc7254003800e2e3400d8007171a003c6248009180600cc5b080c9005e37140018c4b00762f4409983bd01de05b428083c707fa311c028c8ad1eed003e019802f1b8a000c625803b17a2001c5c680091806003c5f5876d02e211d423b8c511f16311a019c0031896002460183e3189213c41de804f000e2e34765800318960024601803b17a2003c5f5817100663122007c007001d00be3628009180600ec5e88007171a00bc00d4003989e11740038b8d001231440c9845b0012300c0038b8d00063124628819317d6034401d83f680070024601803b17a2001c5c68003108605445db8f830d861b5c17b872916c100ee1f380078076001c5f5800900a2063c5e84051989e014422e8bb700760432028c05108ea001c5f58c5103222f440048c030076030c65f4051800e2fac0048c03189e01446248fef16c201dc625814100762dfc62883bd07de3ad427640518012300c625803b01860ef427883950a5a013e23a807a8077001c5f583190012300c62783bd0076312c22e8bb702f230fc0028c508077001c5f580091806313c01d8c3b02263fbc62483bd00a100ee0048c030266002c1478c4f000e2fac061803b077a013c22e8c4b00a231247f78b6102f630fc1558b210dfe)))) (q (q (ReplayFast.packedGroup 6 0x1c754800a800f00045df8007021a2f5a000c023000200ac5f84001800e2f5c07780230082318c072803100020ea404d81168003008c0208c6301ca00040a6800717ae319c7bb8c6d18c2140c1ce8fff07f610f42d5813e806300e40188b93004606346364031800e2f5c07780230082318c03e8031009603040628b6b187e00f462f83db1da100f60208c63004605340668c6f0d8a001c5eb803d186a013c630839d0152422a027c53903d100f6011804118c603940a6800717ae00f458586df041a0e74630833f03d21a3429b81bb03e6094c12682951f4500c603e800717ae04dc36486b50d8a03bc011804118c603940a6803d166e090c0278c3f019a31bc7638c23042601741d1839d18be3184018833f03d2040c3468537186a06ec0f9404f800e2f5c09b86b50046010463180e5029a00f41238c3507a631bc1cc82071f0e29d462f86ad16d501060008023000e2f5c0208bf1009e02fc07180d701ba000c5c98b6b18f6319c09b839500a20fbc1f88c611cc6317c02a86c50d92371435a8a75013e099c59b405580822fc463d8c67000e2f5c09b8ee480a3001c5a08bd6809f31ec6338395000e2f5c01e804f026e01445b58f130d8601047728bf080a3013c6358c67000e2f5c09b804117e203bc2328c5f0e522e4c3ea8fc8809f31ac633804117e2008c0a6800717ae07d42328c5f009e31bc3fb8c6103b201ac636404f8412014462a40418056008a000c023000200ae0c38c6c800331b4011804117e2013c6308c6b092e12440038bd701de00ac62f8c7b18ce0e4423a8023029a2c2c0008635061a01941368c230d920a8462a82cf211a02fc3fb821b0669013e5f8802b18be0cfc0038bd701de31ec633839108ea008c0328f7503d21b14364871b0e3a0f341a987b7078e154c1f7841b18de318c07290ca808313fc6354023804600e663d8c668047008c62f802b88ca31aa011c4ab181231b4027802b000e2f5c0998391004630fc06f8039008231540a7805505e204146308e1d08ee0cfc7bc8f6b17e20f1c778405598de014610181fd18460f2c61a404f81a2030c6318b9308020152020c02b01be2c2c104820103f631bc6118c35037e150417d8cf8804730240678039040a008c62a4039895600ac03080391c3a374c6354039800e2f5c6048133007a3e1c3a18391009d008e10381ff03f2308c61a82a900463922015cc6d000e2f5c604813316d60324635845d08ca319c62f839100ce38740158bf1011203bc020806900720144630403980063ffc01c820703f231bc2a18c348073001c01c8bd680d30104635845d00ce3874633846518be0e446048b6b01920184636800717ae04cc01e80e700d211dc63083fb073a176c1bd811b087a31bc19e8c55078e08245e7406980822dac0158bf100f230240038bd701de022407b86c50d9e058c17280b880832dac0158bf11812001c5eb8089019204cc020402b98d611740338e1d08ca317c633846708ae2dac0308c6d000e2f5c6048133161603cc0c98b9300ee01a405680a318ba09ac61f80e70bb600ac630839d04da1dd421e85ab0baa0a7c17c82e0815b01dc0038bd7026602b405d8c5d1b5e09ac7ff8c3f18c2176c0154069800e2f5c1fd8fdd00d102b605d80350015028e6368061033d01a61f783fb1f721aac630406780c231b40b5801a80c331b41078c6a80ab2c2c06780c9018630fc5b58b931d9603541ea83df049d001e636818b1812019c05180ad01f6319c70e8c6b00aa0cdc0c88bf118ba06540a48141172601f41358c3f00c2033462f8c6f006203e459b86b3000e01a207dc19117e230240518c6b057611745df40ad9812019c585833703222fc462e80ad032a2e4c07d813905962efa07dc62f01f3092c03440ad98120cdc0c88bf118ba028c0338c67028206a436b86af032a2e4c03e8f9d00d1028e06181951725019e19b8b0b032202b46848c6b0586115c156405587220e641c5806718be31bc6308c6d07b229fc0a985db215500ae09b847718be31bc1c6802b007a03e461f80a30bfa1c6438a872317621edc29b85390aaa0fbc61a80fb00a9028e01e8c6f18be11dc09b80f9187e12ac1c6802b01461c8c84685590d2603241988c0881f73db40608b9281f30e3401580cb040e1a6c349871b0e4617f4051c5531761026e097813500ba0b7462a406b831a2e4a034c2bf1869019e1c5839118c20d0462f402398de0b0415c8b0b01fe026c07d844b0201007e00f802700d201ac21485870afe159413a85e0803f007c011872902120eec214910309ce019c873401f803e10a430986110c02009c236846f06b20d54873817d01f2019c2c8818d0326028c0b3417d89ce2cc20b3c65d0cb20c8c0eb8ac5156e29e41b08aa0814722bc2b2401f8852161c2bf80a302ce0e7c033878d06fe178400f906882cf028c21486090afe12342428109202e01bc83340a3885219642c887630e52135451640678f1a3f0476b9068804f0eec318835f1c6235c40c080270c2211bc834842902121ca40b39103014612140be4027804e019c1af90691ce20a9a0e7c5af0c620d7c7af81cf1971009e2d7863106be3d7c65c8027039f2a5415340b784520d5a050c2511275009e1af85af1c6218c47af80a120ce1ca40c08cb90776073c013806b075a0e8473883091fe602dc30690ae804f) (q (ReplayFast.packedGroup 6 0x19e10e81ec80330a0431a865d197a004c2ca806702a21174166846100320a441d484c9085a17a2033c3a9050218d467b82b702ae085402e80db10860394264848f015d017e02f832d1e9d017e033801d00060b7418282db008a075c03c8cb5193e017c6558a95030a0d5c29f824905322e1203cc00105ba0b6c65a805f152a2f0c14c8c2680ef096405b406d80160112035c22d011a095c12f4067865a000202fccf11c9203d417e403f803a08cc64a806700be007401f8dc880d312fc25e807280cf007401f873112da017e0058067003a3dbc03484ef025205c402f40699d3a01a4033801d007e09c40358dd30bb217540cd808f055d01ae033801d007e09c413a806b0336119426d85ab045d01ae00e8729033501a600e803f1661019e00e845d0252019c0ce807a80cf315c00e803f08ba158c2ed878e807f00fc0cf406582521452030c12d1e7a002a01ac0d301962dca011c0231d6a2342011c023003e00d43c9835f0d7e231431b8e51119a38c42a8861f22a21dec3d288c70ea2111c7334035806a2314011801f202e18847aa84e7118d00d62dd87250f461a5473a80239b2e233a00fc023003e00d4030806509aa006c32e82d703c624a2032c01f1a36018601a8045003e008c26a801b09b23ad4468876901421e646f186270cba019449489eb126a072c84c8d171272154408f8eff123e2c141ab403589aa006c26c801f004624ec12d8eb7123a18ec2578bd31b5e24da00fc02309aa006c26c801f127600d405c863b095e3adc48e8da717a62bc43a4893706c61d4472886891266154431087a080b3370c1ab4035888e136400f8023127600d426c801f0046016449d4035806a075a02cc64508ea196c16b832309d204b40ae8bd517ea2ef200fc02309aa006c26c801f00b23ad43ee8afd11a2247c2d182251d820ed40308b050f32410c49483571272394449a829d035a0112032c63b095e079a030c61f012a3d442a88e311aed016600f80231182241c47d85a30c3e3d4401dcfe30171007e011803b003e187c747879b09aa006c0308059017101860118255120d007e26a80230076006c1878eb71d82078c3cc89291bc6111c2738a19003e009c31e89351d5a0b5c022403b9d6e2342011c03b0046018403383570b46351c31b861f1d56019465285b502b6366447d889f0171019e2de80658c3e2c0c392406191823aac09588c680771364011890509aa006c31b803b06ae04ac2de89270e4a12bc028c3670f5100ee26c8023120a197411585ab0b8e0a9c087891d0606056c6a6402389aa006c26c8051119e08943e987d705ca0f1c03080231d7621fc01d87a30e9a1a5c3758cb105da0bac79581610bf617d413d80450996068c2b486a71e423ef411f824103fe27dc04c806d06cd008e26c805100c20b94032891d10a202e44fb802280cb0c941ab84d900a20b94076887b0132009c52f8a51126e110449985b51b36431c3d282e90c421de2030c4d900a20b940eb82db00c20c94173835701d2026442890c7123a16d443d80d880c3136417281d709aa006c43f89f7013218fc02ac4af06cd014602882e509b201540eb89f71d56026202ac2e500aa02e40308791193a063c6cd835701da05ec48d40618cce35846bb88c52102009a02ac63f05a9014626c82e510a2351405c89f703ad0116028804511d2015447a804f11ce3ad447b90e106ae2b2c45f404580aa23d402288eb1d6a352447b40559a2a014600d8eb511ee011447585bb22a21e9c3d187a90e5e34fc34b805111d2339c7a28c73194e23b41b1843f069501466cb804f1d6a23dc02288eb11ea075c6a2404f808a23ac75a88f7195223d41da85bb1a82351c476859b13d623c2022ceb511ee014447680451d5623d2022c04511d2136402740459d6a23dc02888ed076635042de85b500890146273805100363ad447b812d0786015447981a11b361ea434b84f509563bd202ac0550256239a02aceb511ee03b41ab81ab02b60662028c05111da013c25d81b5025101460278eb511ee3aac26b88f4809f2cac75a88f7009e014447a87251d5623b40558eb511ee366c6b688f280a33ad447b804f1b3623cc45f85c50b52365c18087250b7a0d5c87282710ab63cd4423404f809e112447a404f8f461a5473a8d3111e2073c474404b999e006a022c1e511e500ae191802a8083153c6fd403d8c62010201cc50503bd00c6144877e804b0cd419b801d803a0cbc19881e11c0600c4337802480633d8c65580c6804b0074197800104e20cbc09881d6803b00f40c1818b065e0cc400e80911a12003200ec21302aa00f40c4818b065e00040188039028e038c19881d71d52084c02581d70c6a0a9402088d519f2009400e804f073a2cc42c08297038201141c1404f8a9a30e406c404b819a1fdc206883f123a23ec18787f480830d7409e909c80730cbc0c18c9e806300f40c1818b06620cbc018803919ca30dc006cbfd1796316c0068c2e8063342431a8030807b0cbc00081830316002c0208f27205a00f201ccc8300710106005832f06623a9c197800101c606d40a3800b03063dbc63886350312062c048827f007a084c56e8ed1014a32541e38e5906b611746e987f7190a370441f84e5191100f64ad8bfc807333941414031865e19ba015c1d70001008e1918000800f33fc79d40018002) (ReplayFast.packedGroup 6 0x105c04c8760806710d41318076805b3ad4468806b0112009c30f831d0f2e1cec01b40278076006c23a8eb5062e0124026806b004e12bc03e844100660d5c19285bd022a3bac04f887f005a09f43c0873d08e61e8423e811704123c52019c03b00923ad4026806b003611d418b802700fa171c138804300e2332409381f10066024c030836d0469010e75a806b008606f402f85510b4e3792013c4af0bda17bc31186212172011402f8357024e01c46cd87a50f461cec69f847b06ca01bc0138ce700d9013675a801b1d56023a024ceb5010a3aac00d84af01060c1475481111d6a02140488475062e012401e827504c2013403880511b35013631a84751ca2170432588a50ab641ac02983a70a91012602f8cf9008601c404e836300923ba2021c6210aa606f201bc06b0c3e11d418b803709aa38fc4894037836a01ac23a8f1d1c7e244c2d588b70956131c021804d006d021e2dd863f007601f40368225010e16941d887a70e5e40d482183f30a2e01c41b1805f0b82192c86a4099a086145c0388ef300bd021e01d909506ae43d47e582db00c101de8708357064a18fc03e806f22461e9c3d2873b076a370c02f81b51de6019403884ab06ca010a018c42d0b8a11042f191130b32169c036805f0a2e00c43a58c7280630ecc01890fb00e207241ab405380a6323a025c627013100ee01d801b010e10b401d801b036a021c2708173009623e403b861f0076006c25d8e170171028e25d816e810f021c483804b11f201dc6a488fa809700ec051804b120d028e01d80a30035021e025803b8076029475b8906807723ec052890700ee021c01d40a58c6e029c03b80a911f23a143c88c9d014902a603b84ef015224043128e751eaa1e4405c8c9d1b3602d41bc801f0ec502a67288026814f01dc47d85bb0cee1e8c34a8d431d1e2302052c0770c3e3d5439286850171028e31b826311f6426c3d383b521c20d5c46080770b4608846e190431202394405a40a189de06740bf409f844e0c942de8da4813718c418840999c6632dc0114097804e247a043c44116921d2439d80951dd214cc043408f83c601aa046c21303a60a2c030402b875a055c02e4011802200aa044c011154502160088afc810700440eb40418022010203fc0110f0901f600888ce80f70044493407780222412038c011126d01be008891c80db0044488406b802224ea030c0110645017e008893280a7004426d40498e721cec69f87a5198d005e2d280168047008c4614037923e24e41b28928806721ec0bd84ec806314642da912480530b6c012401f803e004674e800b1b2e00a41ab801100c218dc74e8045118632a408a88f8805301840088d971d3a01143118029003616a4872827102f2154448785b5037a029c003833b05a6349a014c5a902c900463168ca900c218dc0188e9d008a188c0198029002100ce2fb85f901c100461d980610062006c1e380110c6e02c401b88c111f602d42d2841b10be22640198d4d0a32017c25b872f044601fc04b81ee806f19bc1828e9d008a188c2d680610c6e196413c83c901c20d5c21f844104e2171c03580b900a603f2018ce2d0023018431b8031195200dc74e85a9008a19b43378039060a35fc1ab801107922402008c5bd0c6e167400888c511f60ecc03640118b3a16f41d8801107922302008c51704421a8c008872104ca076a01bc061006232a431b8e9d0b52011431180370a2e167402488c511f60ecc111806d06ae16d40bc891a80930184654801b0b76454442f87a7095612bc39780b91e8a111c0f5403792021e4c48c82790066169411285bb068a0382018ce9d00c2345431b80450c4632a4018890104f203842fb80288063145c0228d150053006c03080290172139c076812d006e001c1e1864d0062020a014c3b30c4618dc2578441052635040148367009209e42de878b10fe107c3df87bb064e1e8432a84090df61c42036c2250a2e0e5a030ce9d06723ad40308ca90c5a16a468a8f4f120e011446883050c4609e4112806d00e201bc05c40718b4a339c149874b0a321bac0a5406f9952018475a83390b52345474e80450c5a2344336806d078e4464096879f0c9a11640378a4309ce341a036c90704f2188c1e389350a2e0a4c05c80070c52154488b863c80c3365c19c81a680bf41843d38d9a806f0694003c007004a067402f401f803e136a003c06102aa001c0c6832d001a00740d781b3006e0c7a030c007031a139c0308fe3036606bc00e8071036a006c18281a100ee07744ba85e5082e10f42d5911f0d6216cc6cb816900f601b448e8121123101ee49d80eb09ed01b66a28933126e45443b28772800f06bc006832d00f60c840368403000e3d9c676407b93ee0712030c32d00c101e609a81b0806f096403e8350801b00340c4801d04b2062c03c807b06ae002c0c18f6f006e057c5fe407d87a62afa006c0851a12002c03e832d0306062c7b3800c810b062c598807d065a060c0c58079031200741478003174609241628c5b17462ff40628b370d661bf467981430276324c0428bca80fb0afc01240798316320201ec1d1007a017200cc6350cde01f402b80190502009444682e302ea01e400e816d197901e608c807880fb0a046f48777004a2234610860d0b2a0b8c02e8349002501ee6188b87048a2e2a03cc4db0215))) (q (q (ReplayFast.packedGroup 5 0x14dc31e8d17008a187c1da81cd1b8624a43cc87bd00ae00ea00bce890025004600085a7004e00543c88d6f002235ec48f8da70ee224a2008c027002a1e446b78799008200442d3801706ae0acc11583af050a34f41814017803e1d9c46885a30c7200042dc8221002e450c489891f1b4214ec3b1402791a2168c28c85370c3e009c74483570cc216e41108799224a418404b8912806f009c0084035825627dc0084031887200c2019c439087600c60898024805f157c2ae805c805b0b6c019402b86360a04737800100321b740338f6304620ccc158814d036600f40ea40258002380200cc31b0031008610e802a802b09440354013836a028c01140098a6a0d5a000c273003a0004195802f002a01942ec85d501b6004c03280390a1e00240c881588013019401c850f086a044403082f5062600b40048852802700040178273003a005403280db085a17542ec8271002604440a280610cba0abc0cb401384e200fc00e8001005e005403285d504e6036c01c850f0bb60cac0ac846b1e12352c1b985490026008c145882e802704940ac4001802600d4014801d004a00040398123228e022c17f80108003004c138803504ea0094034844708ea00a401f801d21b600dc0189147011602f417f80750b9e29ec00080b31c3a008402d80f101de1b44363811c806f04b401a4025802600d400e81768027009400e8337006e00fc01a802900d233c40088013003e0d042354037806a01a400e816e804b00d40348447003a0cdc01b84df004900de25082c3093d009601b802901e639240124037806a01a422384a5006a01a401f801f1e1100d613a801d1d6a00d401b810b00ca009421c8112806f00fc00e8129003d00d601f8023003a0cdc13982750056020411b8cb48067009419d802f806e00d4138803f00660cac00e8265060a3a94017804f06ae16f431b86770f4e1e943d186eb0ea21a54025807d0c460884709805f025601ec3d085511fd6191c046403584e200fc75a8033006a00dc01788d106ae023c49484e7160a247a01bc03f004e018201ac03f1d6a01aa019cc95007e007a003c1b5000e3c1400e8db68063137c0cc402d87f20d0c1e24023804602e2000c07f0001009e01189f70171008e018802d0076008c565835704e2009c00882db1c01008e0198031005a008c6a488c4806700c40198e19004500ce0138263085a00c4008828f005a18fc01d8acb061e0d5c13880030bca187c2a8831d0f2e1d441a38653095612cc03281c71da200d2018c027005a00ec03e8225006601bc2168031003a0054032403380fa00ec013802d006601b42d282250b7638a404383b10f4e) (ReplayFast.packedGroup 4 0x4403783b5036a3a9402286231d6a01ac3b8807b004a0b4c31b80010aa2004c21d842300ca34dc255815b0cae393c7594013801e06d4012802100620192008c2ef001f0024095807b001e00040048eb500d6454469a806f0b7a34ac1ab400f8012003c0228623025601ec142801b00021e943d187511a7e1e842a8801300da3684718806f0022017a009c0090256339c03d4011801201f42cf85171d6a01ac31f83b51c52088c3d183571a7e3d5c75f4009806a008c00486370022231c30f8013062a01147b7815b1949004e01a80230022231c2d1861f0002002431b885d122a34ac84f8356802300d401180010012004469a8d9b1c5216cc2de83571a56018c0f8891a802300d401187a30d2a012c022800f85b600aa004ceb50002187c0078939002200dc4688e8f0f36004c32485d1008a026c49a8d170aa23abc1a68009123d004e00d8929062e0152008c00f1272170400091132156244c49a83b311a2004c0088045002a345c3cc85510bca10b448f834d00b1004600080191d4a17940db81b9005d003e31c853711a2168c00889350c7a345c0228635002e006c00f80950a4e08e40078928802f234400889350a6e18f468b80450b46187c000801706ae0884013891f085a098c2118913020e1e643de8e6f0075009e4688011126a)) (q (ReplayFast.packedGroup 1 0xe005828f000e0cb400e8005000600340d781b30592316c3c782110fee011c03c8be0800b070c0024001806e003c000800900661792004c009001e) (ReplayFast.packedGroup 0 0x800b0052000c050802d0015))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23741 : (runProg 6 (evenMask 217) (s23741,get4 s23741 0) p23741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h60 h64 h78 h79 h86 h91 h95 h96 h106 h109 h120 h124 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s23741 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4197,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z984 4),Z5540,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2012,(R (R Z7422 u64 64) u128 128),Z2012,Z2012⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z202 65),Z4547,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1268 121),(R Z6013 u46 46),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2216,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z2216,Z2216⟩,(R Z3258 u128 128)⟩,⟨⟨(R u65 Z431 65),(R Z4820 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1498,Z6546,Z1498,Z1498⟩,Z2485,Z3586⟩,⟨⟨(R Z677 u46 46),(R Z5178 u86 86),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1816,(R (R Z6916 u64 64) u128 128),Z1816,Z1816⟩,(R u117 Z2740 117),Z3858⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4258,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),Z5662,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2052,(R Z7528 u47 47),Z2052,Z2052⟩,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z258,Z4650,Z258,Z258⟩,⟨Z1317,Z6132,Z1317,Z1317⟩,Z2237,Z3355⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4869 u78 78),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u96 Z1539 96),Z6682,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3641⟩,⟨⟨Z758,Z5233,Z758,Z758⟩,⟨(R u68 Z1854 68),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2761 53),Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4377,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,Z5741,Z1101,Z1101⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z335 4),(R (R Z4754 u78 78) u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1376 91),Z6306,(R u91 Z1376 91),(R u91 Z1376 91)⟩,Z2273,Z3418⟩,⟨⟨(R u4 Z564 4),(R Z5066 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1689 65),(R Z6745 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2646,Z3727⟩,⟨⟨(R u65 Z843 65),Z5328,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1909 117),(R (R Z7142 u47 47) u95 95),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u120 (R u117 Z2833 117) 120),(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4470,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1180 u95 95),Z5856,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2177 106),(R (R Z7753 u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨(R u68 Z373 68),(R Z4779 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1431 96),(R (R Z6398 u64 64) u128 128),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u79 Z2436 79),Z3498⟩,⟨⟨(R u45 Z618 45),(R Z5114 u86 86),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨Z1761,(R (R Z6828 u64 64) u128 128),Z1761,Z1761⟩,(R u120 Z2704 120),Z3778⟩,⟨⟨(R Z941 u27 27),Z5388,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1968,(R (R (R Z7291 u47 47) u64 64) u128 128),Z1968,Z1968⟩,(R u120 Z2908 120),(R Z4122 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4210,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),Z5557,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2023,(R (R Z7452 u64 64) u128 128),Z2023,Z2023⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z212 65),Z4551,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z6026 u64 64) u128 128),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2222,(R (R (R Z7831 u47 47) u64 64) u128 128),Z2222,Z2222⟩,(R Z3263 u95 95)⟩,⟨⟨Z452,(R Z4838 u78 78),Z452,Z452⟩,⟨Z1506,(R (R Z6566 u64 64) u128 128),Z1506,Z1506⟩,Z2495,Z3594⟩,⟨⟨(R u79 Z736 79),(R Z5186 u86 86),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u4 Z1825 4),(R (R Z6970 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2744 117),Z3862⟩⟩,⟨⟨⟨Z35,Z4271,Z35,Z35⟩,⟨(R u117 Z1062 117),Z5691,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u120 Z2059 120),(R (R Z7545 u64 64) u128 128),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4670,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1328,Z6206,Z1328,Z1328⟩,Z2241,Z3373⟩,⟨⟨(R u79 Z532 79),(R Z4875 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z6698 u46 46) u64 64) u128 128),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,Z2582,Z3651⟩,⟨⟨(R Z780 u15 15),Z5251,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u68 Z1862 68),Z7053,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u120 (R u117 Z2781 117) 120),Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4388,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,Z5800,Z1137,Z1137⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7677 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z345 4),(R (R Z4761 u78 78) u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R u91 Z1388 91) u95 95),Z6322,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,(R Z2293 u124 124),Z3427⟩,⟨⟨(R u68 Z580 68),(R Z5077 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1706,Z6769,Z1706,Z1706⟩,Z2660,Z3737⟩,⟨⟨Z877,Z5338,Z877,Z877⟩,⟨Z1931,(R (R (R Z7169 u46 46) u64 64) u128 128),Z1931,Z1931⟩,(R u117 Z2843 117),(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4494,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5958,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 Z2183 106),(R (R Z7763 u46 46) u47 47),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R (R Z3183 u46 46) u61 61)⟩,⟨⟨Z384,(R Z4787 u78 78),Z384,Z384⟩,⟨Z1459,Z6422,Z1459,Z1459⟩,(R u79 Z2446 79),Z3530⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5137 u86 86),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1788,(R Z6845 u47 47),Z1788,Z1788⟩,(R u53 Z2724 53),Z3801⟩,⟨⟨(R u91 Z952 91),Z5402,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1974,(R (R Z7319 u64 64) u128 128),Z1974,Z1974⟩,(R u57 Z2914 57),(R Z4142 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4220,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),Z5570,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2027,(R (R Z7483 u46 46) u47 47),Z2027,Z2027⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z219 65),Z4600,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1289,Z6062,Z1289,Z1289⟩,⟨Z2226,(R (R (R Z7845 u46 46) u64 64) u128 128),Z2226,Z2226⟩,Z3323⟩,⟨⟨(R u106 Z482 106),(R Z4847 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1510,(R Z6642 u47 47),Z1510,Z1510⟩,(R Z2504 u128 128),Z3609⟩,⟨⟨(R u79 Z744 79),Z5201,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1833 4),(R Z6997 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2749 117),Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4305,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),Z5718,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u120 Z2066 120),(R Z7575 u47 47),(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R Z306 u15 15),Z4690,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1336,(R (R Z6232 u64 64) u128 128),Z1336,Z1336⟩,Z2249,Z3384⟩,⟨⟨(R u4 Z548 4),(R Z4888 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1649 96),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2608,Z3689⟩,⟨⟨(R u79 Z791 79),Z5279,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u53 Z1874 53),(R Z7078 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2787 117),(R (R Z3980 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4402,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1161,Z5809,Z1161,Z1161⟩,⟨(R u106 Z2163 106),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u4 Z352 4),(R (R Z4767 u78 78) u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R u91 Z1393 91) u95 95),Z6342,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,(R (R (R u45 Z2320 45) u46 46) u61 61),Z3445⟩,⟨⟨(R u68 Z587 68),(R Z5086 u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1734 u42 42),(R Z6789 u46 46),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2666,Z3756⟩,⟨⟨Z905,Z5356,Z905,Z905⟩,⟨(R Z1949 u46 46),(R (R Z7237 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u117 Z2847 117),(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4510,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5974,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u106 Z2187 106),(R (R Z7778 u46 46) u95 95),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u65 Z415 65),(R Z4793 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1472 u61 61),(R Z6478 u46 46),(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2472,Z3547⟩,⟨⟨Z657,(R Z5147 u86 86),Z657,Z657⟩,⟨Z1799,(R Z6871 u47 47),Z1799,Z1799⟩,(R u53 Z2729 53),Z3809⟩,⟨⟨(R u91 Z961 91),Z5417,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1984,(R (R Z7361 u64 64) u128 128),Z1984,Z1984⟩,(R u57 Z2920 57),(R Z4166 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4245,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),Z5580,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2031,(R (R Z7500 u64 64) u128 128),Z2031,Z2031⟩,(R u121 Z2944 121)⟩,⟨⟨Z248,Z4614,Z248,Z248⟩,⟨Z1305,(R (R Z6098 u64 64) u128 128),Z1305,Z1305⟩,⟨Z2233,(R (R (R Z7852 u47 47) u64 64) u128 128),Z2233,Z2233⟩,Z3341⟩,⟨⟨(R Z515 u15 15),(R Z4853 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1520,Z6666,Z1520,Z1520⟩,(R u57 (R u53 Z2518 53) 57),Z3632⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z5226,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u4 Z1838 4),(R (R Z7015 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2753,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4310,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,Z5724,Z1090,Z1090⟩,⟨(R u120 Z2073 120),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u79 Z322 79),Z4730,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1340,(R (R Z6292 u64 64) u128 128),Z1340,Z1340⟩,(R Z2264 u42 42),Z3390⟩,⟨⟨(R u4 Z557 4),(R Z4897 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z6733,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,Z2623,Z3718⟩,⟨⟨(R u96 Z804 96),Z5293,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u53 (R u45 Z1891 45) 53),(R (R Z7127 u64 64) u128 128),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,(R u53 Z2819 53),(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4415,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1176 u95 95),Z5842,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2173 106),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z366 68),(R Z4773 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6362,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R u106 Z2391 106),Z3470⟩,⟨⟨Z595,(R Z5108 u86 86),Z595,Z595⟩,⟨(R u106 Z1749 106),(R Z6803 u47 47),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u60 Z2681 60),Z3762⟩,⟨⟨(R Z915 u86 86),Z5371,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1961,(R (R Z7261 u46 46) u95 95),Z1961,Z1961⟩,(R u120 Z2901 120),(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4530,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1242 57),Z5992,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,(R (R (R Z7786 u64 64) u95 95) u128 128),Z2204,Z2204⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4814 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1490,(R (R Z6530 u64 64) u128 128),Z1490,Z1490⟩,(R (R Z2479 u47 47) u64 64),Z3581⟩,⟨⟨Z664,(R Z5163 u86 86),Z664,Z664⟩,⟨Z1808,(R (R Z6878 u46 46) u47 47),Z1808,Z1808⟩,(R (R u53 Z2736 53) u61 61),Z3837⟩,⟨⟨(R u4 Z976 4),Z5530,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2005,(R (R Z7392 u46 46) u47 47),Z2005,Z2005⟩,(R u57 Z2927 57),(R Z4186 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4198,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z986 4),Z5541,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2016,(R (R Z7433 u64 64) u128 128),Z2016,Z2016⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z206 65),Z4548,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1270 121),(R Z6018 u47 47),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,(R (R (R Z7814 u46 46) u64 64) u128 128),Z2217,Z2217⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨Z436,(R Z4821 u78 78),Z436,Z436⟩,⟨(R Z1499 u95 95),Z6550,(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2489,Z3589⟩,⟨⟨(R u79 Z732 79),(R Z5181 u86 86),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1817,(R (R Z6945 u64 64) u128 128),Z1817,Z1817⟩,(R u117 Z2741 117),Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4266,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1030 53),Z5673,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z2053 u56 56),(R (R Z7530 u64 64) u128 128),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4654,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1320,Z6162,Z1320,Z1320⟩,Z2238,Z3357⟩,⟨⟨(R u79 Z526 79),(R Z4870 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z6685 u64 64) u128 128),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,Z2560,Z3642⟩,⟨⟨Z771,Z5234,Z771,Z771⟩,⟨(R u68 Z1857 68),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2762 53),Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4378,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,Z5745,Z1129,Z1129⟩,⟨(R u57 (R u45 Z2100 45) 57),Z7662,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z339 4),(R (R Z4756 u78 78) u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1377 91),Z6310,(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2275,Z3422⟩,⟨⟨(R u4 Z566 4),(R Z5067 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1692 65),(R (R Z6747 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2649,Z3729⟩,⟨⟨(R u65 Z849 65),Z5329,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1913 117),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u120 (R u117 Z2834 117) 120),(R Z4004 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4478,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1181 u95 95),Z5862,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2178 106),(R (R Z7758 u64 64) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u68 Z377 68),(R Z4782 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1432 96),(R (R Z6400 u64 64) u128 128),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u79 Z2437 79),Z3501⟩,⟨⟨(R Z620 u15 15),(R Z5129 u86 86),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1765,(R Z6836 u47 47),Z1765,Z1765⟩,(R u120 Z2705 120),Z3780⟩,⟨⟨(R Z942 u27 27),Z5389,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1971,Z7297,Z1971,Z1971⟩,(R (R u120 Z2909 120) u128 128),(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4217,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z5558,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2024,(R (R (R Z7460 u64 64) u95 95) u128 128),Z2024,Z2024⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z213 65),Z4552,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1279 121),(R (R Z6028 u64 64) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2223,Z2223⟩,Z3317⟩,⟨⟨Z461,(R Z4840 u78 78),Z461,Z461⟩,⟨Z1507,(R (R Z6568 u64 64) u128 128),Z1507,Z1507⟩,Z2498,Z3595⟩,⟨⟨(R u79 Z738 79),(R Z5192 u86 86),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u4 Z1827 4),(R Z6979 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2745 117),Z3863⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4278,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),Z5692,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2060,(R (R Z7561 u46 46) u47 47),Z2060,Z2060⟩,(R u121 Z2977 121)⟩,⟨⟨Z281,Z4674,Z281,Z281⟩,⟨Z1331,(R Z6222 u47 47),Z1331,Z1331⟩,Z2242,Z3375⟩,⟨⟨(R u91 Z535 91),(R Z4883 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 Z1643 96),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2585,Z3671⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5259,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1863 68),Z7058,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u120 (R u117 Z2782 117) 120),Z3907⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4396,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1146,Z5801,Z1146,Z1146⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7681 u64 64) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u4 Z346 4),(R (R Z4762 u78 78) u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R u91 Z1389 91) u95 95),Z6326,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z3428⟩,⟨⟨(R u68 Z581 68),(R Z5079 u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1712,(R Z6775 u46 46),Z1712,Z1712⟩,Z2661,Z3738⟩,⟨⟨Z882,Z5339,Z882,Z882⟩,⟨Z1937,(R (R (R Z7171 u47 47) u64 64) u128 128),Z1937,Z1937⟩,(R u117 Z2844 117),(R Z4024 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4505,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1213 96),Z5962,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2184 106),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3203⟩,⟨⟨(R u1 Z389 1),(R Z4788 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1469 u61 61),Z6442,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u79 Z2447 79),Z3531⟩,⟨⟨Z653,(R Z5139 u86 86),Z653,Z653⟩,⟨Z1789,(R (R Z6847 u64 64) u128 128),Z1789,Z1789⟩,(R u53 Z2725 53),Z3803⟩,⟨⟨(R u91 Z954 91),Z5407,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1975,(R (R Z7342 u64 64) u128 128),Z1975,Z1975⟩,(R u57 Z2916 57),(R Z4146 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4228,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),Z5571,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2028,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2028,Z2028⟩,(R u121 Z2941 121)⟩,⟨⟨Z225,Z4602,Z225,Z225⟩,⟨Z1299,Z6074,Z1299,Z1299⟩,⟨Z2228,(R (R (R Z7847 u47 47) u64 64) u128 128),Z2228,Z2228⟩,Z3327⟩,⟨⟨(R Z487 u78 78),(R Z4848 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1517,Z6646,Z1517,Z1517⟩,(R Z2505 u128 128),Z3611⟩,⟨⟨(R u79 Z746 79),Z5206,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u4 Z1834 4),(R (R Z7000 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2750 117),Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4306,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1070 u86 86),Z5719,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u120 Z2068 120),(R (R Z7577 u64 64) u128 128),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u79 Z315 79),Z4692,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1337,Z6234,Z1337,Z1337⟩,(R u60 Z2252 60),Z3385⟩,⟨⟨(R u4 Z551 4),(R Z4892 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z6710 u64 64) u128 128),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,Z2610,Z3691⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5280,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z7081 u64 64) u128 128),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,Z2806,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4404,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1162,Z5810,Z1162,Z1162⟩,⟨(R u106 Z2164 106),(R (R Z7687 u64 64) u128 128),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u4 Z353 4),(R Z4768 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1394,(R (R Z6346 u64 64) u128 128),Z1394,Z1394⟩,(R (R (R u45 Z2321 45) u47 47) u61 61),Z3451⟩,⟨⟨(R u68 Z589 68),(R Z5087 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1736 u42 42),(R (R Z6792 u64 64) u128 128),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u60 Z2668 60),Z3758⟩,⟨⟨(R Z911 u86 86),Z5362,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1952,(R Z7253 u46 46),Z1952,Z1952⟩,(R u117 Z2848 117),(R Z4041 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4518,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z5978,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R u106 Z2188 106),(R (R Z7779 u47 47) u95 95),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u65 Z418 65),(R Z4794 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1473 u61 61),(R (R Z6492 u64 64) u128 128),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3550⟩,⟨⟨Z658,(R Z5158 u86 86),Z658,Z658⟩,⟨Z1802,(R (R Z6873 u64 64) u128 128),Z1802,Z1802⟩,(R u53 Z2731 53),Z3823⟩,⟨⟨Z966,Z5523,Z966,Z966⟩,⟨(R Z1998 u47 47),(R (R Z7366 u46 46) u95 95),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u57 Z2921 57),(R Z4168 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4246,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),Z5586,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2032,(R Z7509 u47 47),Z2032,Z2032⟩,(R u121 Z2945 121)⟩,⟨⟨Z249,Z4615,Z249,Z249⟩,⟨Z1309,(R (R Z6100 u64 64) u128 128),Z1309,Z1309⟩,Z2234,Z3351⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4854 u78 78),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u96 Z1527 96),(R (R Z6670 u64 64) u128 128),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u121 (R u117 Z2538 117) 121),Z3633⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z5228,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u68 Z1848 68),(R (R Z7021 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2758 53),Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4311,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,Z5733,Z1093,Z1093⟩,⟨(R u120 Z2076 120),(R (R Z7642 u64 64) u128 128),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u79 Z327 79),Z4732,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u91 Z1369 91),Z6294,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u106 Z2269 106),Z3412⟩,⟨⟨(R u4 Z560 4),(R Z4903 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z6734,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,Z2634,Z3719⟩,⟨⟨Z811,Z5296,Z811,Z811⟩,⟨(R u117 Z1900 117),(R Z7133 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2820 53),(R Z3993 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4416,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1177 u95 95),Z5845,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2174 106),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z367 68),(R Z4775 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6370,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,(R (R Z2398 u78 78) u109 109),Z3471⟩,⟨⟨Z599,(R Z5109 u86 86),Z599,Z599⟩,⟨Z1750,Z6804,Z1750,Z1750⟩,(R u120 Z2693 120),Z3763⟩,⟨⟨(R Z916 u86 86),Z5372,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1963,(R (R Z7282 u64 64) u128 128),Z1963,Z1963⟩,(R u120 Z2904 120),(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4534,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1253 57),Z6002,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2210 u47 47),(R (R Z7787 u46 46) u95 95),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z4815 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1495 u95 95),(R (R Z6532 u64 64) u128 128),(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2481,Z3582⟩,⟨⟨Z666,(R Z5164 u86 86),Z666,Z666⟩,⟨Z1813,(R (R (R Z6880 u46 46) u64 64) u128 128),Z1813,Z1813⟩,(R u117 Z2737 117),Z3839⟩,⟨⟨(R u4 Z978 4),Z5531,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2008,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2008,Z2008⟩,(R u57 Z2928 57),(R Z4188 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4199,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),Z5552,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2018,(R (R Z7443 u64 64) u128 128),Z2018,Z2018⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z207 65),Z4549,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6022,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2220,(R (R (R Z7816 u47 47) u64 64) u128 128),Z2220,Z2220⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z440,(R Z4824 u78 78),Z440,Z440⟩,⟨Z1500,(R Z6558 u47 47),Z1500,Z1500⟩,Z2491,Z3591⟩,⟨⟨(R u79 Z733 79),(R Z5182 u86 86),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1818,(R (R Z6958 u64 64) u128 128),Z1818,Z1818⟩,(R u117 Z2742 117),Z3860⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4269,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),Z5678,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2055 u56 56),(R (R Z7536 u47 47) u95 95),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z277 u86 86),Z4666,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1322,Z6174,Z1322,Z1322⟩,Z2239,Z3359⟩,⟨⟨(R u91 Z529 91),(R Z4871 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1568,(R (R Z6686 u64 64) u128 128),Z1568,Z1568⟩,Z2576,Z3644⟩,⟨⟨Z773,Z5247,Z773,Z773⟩,⟨(R u68 Z1859 68),(R (R Z7036 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2763 53),Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4379,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,Z5752,Z1134,Z1134⟩,⟨(R u57 (R u45 Z2102 45) 57),(R (R Z7666 u64 64) u128 128),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z340 4),(R (R Z4757 u78 78) u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1381 91),Z6312,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u106 Z2279 106),Z3424⟩,⟨⟨(R u68 Z574 68),(R Z5071 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1698 65),(R (R Z6763 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2658,Z3733⟩,⟨⟨Z864,Z5331,Z864,Z864⟩,⟨(R Z1919 u109 109),(R Z7160 u47 47),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u120 (R u117 Z2835 117) 120),(R Z4006 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4486,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,Z5868,Z1182,Z1182⟩,⟨(R u106 Z2180 106),(R Z7759 u46 46),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R u68 Z378 68),(R Z4783 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1447,Z6406,Z1447,Z1447⟩,Z2444,Z3505⟩,⟨⟨(R u79 Z637 79),(R Z5131 u86 86),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1782,(R (R Z6838 u64 64) u128 128),Z1782,Z1782⟩,(R Z2716 u124 124),Z3787⟩,⟨⟨(R u91 Z945 91),Z5398,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1972,(R Z7303 u46 46),Z1972,Z1972⟩,(R (R u120 Z2910 120) u128 128),(R Z4134 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4218,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z5566,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2025,(R Z7476 u47 47),Z2025,Z2025⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z214 65),Z4594,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1280 121),Z6042,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R (R (R Z7841 u47 47) u64 64) u128 128),Z2224,Z2224⟩,Z3319⟩,⟨⟨(R Z462 u42 42),(R Z4842 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1508,(R (R Z6626 u64 64) u128 128),Z1508,Z1508⟩,Z2502,Z3596⟩,⟨⟨(R u79 Z740 79),Z5197,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u4 Z1828 4),(R (R Z6981 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2747 117),Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4290,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),Z5700,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u120 Z2064 120),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R Z302 u15 15),Z4676,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1334,Z6226,Z1334,Z1334⟩,Z2247,Z3376⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4884 u78 78),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u96 Z1644 96),(R Z6702 u47 47),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2601,Z3675⟩,⟨⟨(R Z784 u32 32),Z5266,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1864 68),(R (R Z7067 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2784 117),Z3967⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4398,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1156,Z5805,Z1156,Z1156⟩,⟨(R u121 Z2123 121),(R (R Z7682 u46 46) u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u4 Z347 4),(R (R Z4763 u78 78) u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R u91 Z1390 91) u95 95),Z6330,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z3430⟩,⟨⟨(R u68 Z583 68),(R Z5081 u86 86),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1718,(R (R Z6778 u64 64) u128 128),Z1718,Z1718⟩,Z2662,Z3739⟩,⟨⟨Z885,Z5352,Z885,Z885⟩,⟨(R Z1945 u46 46),(R (R Z7201 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 Z2845 117),(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4506,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u120 Z1215 120),Z5966,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u106 Z2185 106),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u1 Z392 1),(R Z4790 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1470 u61 61),(R (R Z6446 u64 64) u128 128),(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R Z2448 u109 109),Z3534⟩,⟨⟨Z654,(R Z5142 u86 86),Z654,Z654⟩,⟨Z1791,(R (R (R Z6855 u64 64) u95 95) u128 128),Z1791,Z1791⟩,(R u53 Z2726 53),Z3805⟩,⟨⟨Z956,Z5410,Z956,Z956⟩,⟨Z1976,(R (R Z7352 u64 64) u128 128),Z1976,Z1976⟩,(R u57 Z2917 57),(R Z4154 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4230,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),Z5575,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2029,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2029,Z2029⟩,(R u121 Z2942 121)⟩,⟨⟨Z228,Z4604,Z228,Z228⟩,⟨Z1300,Z6078,Z1300,Z1300⟩,⟨Z2230,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z2230,Z2230⟩,Z3331⟩,⟨⟨Z493,(R Z4850 u78 78),Z493,Z493⟩,⟨Z1518,(R (R Z6650 u64 64) u128 128),Z1518,Z1518⟩,(R Z2506 u128 128),Z3613⟩,⟨⟨(R u79 Z749 79),Z5207,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u4 Z1836 4),(R (R Z7006 u47 47) u95 95),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2751 117),Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4307,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,Z5720,Z1087,Z1087⟩,⟨(R u120 Z2070 120),(R (R Z7596 u64 64) u128 128),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u79 Z316 79),Z4702,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1338,Z6254,Z1338,Z1338⟩,(R u60 Z2259 60),Z3386⟩,⟨⟨(R u4 Z554 4),(R Z4893 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z6730 u64 64) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,Z2611,Z3692⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5283,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R Z7094 u64 64) u128 128),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R u53 Z2817 53),(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4413,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1165,Z5816,Z1165,Z1165⟩,⟨(R u106 Z2166 106),(R (R Z7696 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u68 Z361 68),(R Z4770 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u60 Z1409 60),(R (R Z6348 u64 64) u128 128),(R u60 Z1409 60),(R u60 Z1409 60)⟩,(R u106 Z2385 106),Z3456⟩,⟨⟨(R u68 Z590 68),(R Z5104 u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u106 Z1743 106),Z6796,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u60 Z2675 60),Z3759⟩,⟨⟨(R Z913 u86 86),Z5364,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1954,(R Z7254 u47 47),Z1954,Z1954⟩,(R u120 Z2895 120),(R Z4042 u78 78)⟩⟩,⟨⟨⟨Z175,Z4520,Z175,Z175⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5982,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2189,(R (R Z7783 u46 46) u95 95),Z2189,Z2189⟩,Z3211⟩,⟨⟨(R u65 Z421 65),(R Z4797 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1479,Z6514,Z1479,Z1479⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3566⟩,⟨⟨Z660,(R Z5159 u86 86),Z660,Z660⟩,⟨Z1803,Z6876,Z1803,Z1803⟩,(R u53 Z2732 53),Z3830⟩,⟨⟨Z970,Z5525,Z970,Z970⟩,⟨(R Z2001 u47 47),(R (R Z7387 u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u57 Z2922 57),(R Z4170 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4247,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),Z5654,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2035,(R (R Z7511 u64 64) u128 128),Z2035,Z2035⟩,Z2946⟩,⟨⟨Z250,Z4616,Z250,Z250⟩,⟨Z1310,Z6106,Z1310,Z1310⟩,Z2235,Z3352⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4857 u78 78),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u96 Z1530 96),(R (R Z6672 u64 64) u128 128),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u121 (R u117 Z2544 117) 121),Z3635⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z5229,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u68 Z1851 68),(R (R Z7026 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2759 53),Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4374,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,Z5736,Z1098,Z1098⟩,⟨Z2078,(R Z7649 u47 47),Z2078,Z2078⟩,(R u57 Z3010 57)⟩,⟨⟨Z330,(R (R Z4751 u78 78) u86 86),Z330,Z330⟩,⟨(R u91 Z1370 91),Z6298,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u106 Z2270 106),Z3413⟩,⟨⟨(R u4 Z561 4),(R Z5059 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1659,Z6738,Z1659,Z1659⟩,Z2635,Z3722⟩,⟨⟨(R u1 Z814 1),Z5305,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1903 117),(R Z7134 u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2821 53),(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4418,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1178,Z5852,Z1178,Z1178⟩,⟨(R u106 Z2175 106),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z371 68),(R Z4777 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6378,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,Z2432,Z3472⟩,⟨⟨(R u45 Z608 45),(R Z5110 u86 86),(R u45 Z608 45),(R u45 Z608 45)⟩,⟨(R u106 Z1752 106),(R (R Z6805 u64 64) u128 128),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u120 Z2698 120),Z3775⟩,⟨⟨Z917,Z5383,Z917,Z917⟩,⟨Z1965,(R (R Z7286 u64 64) u128 128),Z1965,Z1965⟩,(R (R u120 Z2906 120) u128 128),(R Z4047 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4545,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1254 57),Z6006,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2212 u47 47),(R (R (R Z7790 u64 64) u95 95) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4817 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1496 u95 95),Z6538,(R Z1496 u95 95),(R Z1496 u95 95)⟩,Z2482,Z3583⟩,⟨⟨Z669,(R Z5176 u86 86),Z669,Z669⟩,⟨Z1814,(R (R (R Z6882 u47 47) u64 64) u128 128),Z1814,Z1814⟩,(R u117 Z2738 117),Z3840⟩,⟨⟨(R u4 Z980 4),Z5533,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2010,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2010,Z2010⟩,(R (R u57 Z2929 57) u61 61),Z4190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4206,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),Z5554,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2021,(R Z7449 u46 46),Z2021,Z2021⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z208 65),Z4550,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z6025 u64 64) u128 128),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2221,(R (R (R Z7829 u46 46) u64 64) u128 128),Z2221,Z2221⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z446,(R Z4825 u78 78),Z446,Z446⟩,⟨Z1505,Z6562,Z1505,Z1505⟩,Z2493,Z3593⟩,⟨⟨(R u79 Z735 79),(R Z5185 u86 86),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u4 Z1822 4),(R Z6968 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2743 117),Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4270,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),Z5679,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2058,(R (R (R Z7538 u64 64) u95 95) u128 128),Z2058,Z2058⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4668,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1326,Z6190,Z1326,Z1326⟩,Z2240,Z3372⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4874 u78 78),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R Z6688 u64 64) u128 128),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,Z2581,Z3647⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5249,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u68 Z1860 68),(R (R Z7052 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u120 (R u117 Z2780 117) 120),Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4380,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,Z5797,Z1135,Z1135⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z7672 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u4 Z341 4),(R (R Z4759 u78 78) u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1387 91),Z6318,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u106 Z2281 106),Z3425⟩,⟨⟨(R u68 Z577 68),(R Z5074 u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1700 65),Z6764,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2659,Z3735⟩,⟨⟨Z869,Z5333,Z869,Z869⟩,⟨Z1924,(R (R Z7162 u64 64) u128 128),Z1924,Z1924⟩,(R u120 (R u117 Z2836 117) 120),(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4490,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1183,Z5954,Z1183,Z1183⟩,⟨(R u106 Z2181 106),(R (R Z7762 u64 64) u128 128),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u68 Z379 68),(R Z4785 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1450,Z6410,Z1450,Z1450⟩,(R u79 Z2445 79),Z3527⟩,⟨⟨(R u79 Z639 79),(R Z5136 u86 86),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1787,(R Z6844 u46 46),Z1787,Z1787⟩,(R u53 Z2721 53),Z3789⟩,⟨⟨(R u91 Z948 91),Z5401,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1973,(R (R Z7306 u64 64) u128 128),Z1973,Z1973⟩,(R (R u120 Z2911 120) u128 128),(R Z4136 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4219,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),Z5567,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2026,(R (R Z7482 u64 64) u128 128),Z2026,Z2026⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z218 65),Z4598,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1288,Z6054,Z1288,Z1288⟩,⟨Z2225,(R (R Z7843 u46 46) u47 47),Z2225,Z2225⟩,Z3321⟩,⟨⟨(R Z464 u42 42),(R Z4844 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1509,(R (R Z6628 u64 64) u128 128),Z1509,Z1509⟩,(R Z2503 u128 128),Z3606⟩,⟨⟨(R u79 Z742 79),Z5199,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1831 4),(R (R Z6991 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2748 117),Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4291,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),Z5707,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2065,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2065,Z2065⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z303 u15 15),Z4686,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1335,(R (R Z6230 u64 64) u128 128),Z1335,Z1335⟩,(R u60 Z2248 60),Z3382⟩,⟨⟨Z546,(R Z4887 u78 78),Z546,Z546⟩,⟨(R u96 Z1646 96),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2607,Z3684⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5278,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1871,Z7072,Z1871,Z1871⟩,(R u117 Z2785 117),(R (R Z3978 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4400,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1158,Z5806,Z1158,Z1158⟩,⟨(R u121 Z2125 121),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u4 Z351 4),(R (R Z4766 u78 78) u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z6334 u46 46),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z3443⟩,⟨⟨(R u68 Z586 68),(R Z5082 u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1724,Z6783,Z1724,Z1724⟩,Z2665,Z3741⟩,⟨⟨Z899,Z5354,Z899,Z899⟩,⟨(R Z1948 u46 46),(R (R Z7214 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u117 Z2846 117),(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4507,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1216 96),Z5970,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2186 106),(R (R Z7768 u64 64) u128 128),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u1 Z398 1),(R Z4792 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1471 u61 61),Z6470,(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2454,Z3545⟩,⟨⟨Z655,(R Z5146 u86 86),Z655,Z655⟩,⟨Z1796,(R (R Z6868 u64 64) u128 128),Z1796,Z1796⟩,(R u53 Z2728 53),Z3806⟩,⟨⟨(R u91 Z958 91),Z5411,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1977,(R Z7358 u46 46),Z1977,Z1977⟩,(R u57 Z2918 57),(R Z4164 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4234,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),Z5579,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2030,Z7499,Z2030,Z2030⟩,(R u121 Z2943 121)⟩,⟨⟨Z242,Z4613,Z242,Z242⟩,⟨Z1302,Z6094,Z1302,Z1302⟩,⟨Z2232,(R (R (R Z7851 u46 46) u64 64) u128 128),Z2232,Z2232⟩,Z3337⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4852 u78 78),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1519,Z6654,Z1519,Z1519⟩,(R u57 (R u53 Z2512 53) 57),Z3620⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z5224,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u4 Z1837 4),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2752 117),Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4309,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,Z5723,Z1088,Z1088⟩,⟨(R u120 Z2072 120),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u79 Z321 79),Z4706,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1339,Z6256,Z1339,Z1339⟩,(R u60 Z2261 60),Z3388⟩,⟨⟨(R u4 Z555 4),(R Z4896 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6732,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,Z2613,Z3716⟩,⟨⟨(R u96 Z803 96),Z5284,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R (R Z7117 u64 64) u128 128),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,(R u53 Z2818 53),(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4414,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1174,Z5841,Z1174,Z1174⟩,⟨(R u106 Z2169 106),(R (R Z7702 u47 47) u95 95),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u60 Z3076 60)⟩,⟨⟨(R u68 Z365 68),(R Z4772 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u60 Z1410 60),Z6350,(R u60 Z1410 60),(R u60 Z1410 60)⟩,(R u106 Z2386 106),Z3469⟩,⟨⟨(R u68 Z592 68),(R Z5106 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u106 Z1746 106),Z6798,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u60 Z2680 60),Z3760⟩,⟨⟨Z914,Z5366,Z914,Z914⟩,⟨Z1959,(R (R Z7256 u64 64) u128 128),Z1959,Z1959⟩,(R u120 Z2897 120),(R Z4043 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4526,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1235,Z5990,Z1235,Z1235⟩,⟨Z2198,(R (R Z7784 u47 47) u95 95),Z2198,Z2198⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z4798 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1481,Z6526,Z1481,Z1481⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3568⟩,⟨⟨Z663,(R Z5160 u86 86),Z663,Z663⟩,⟨Z1805,(R (R Z6877 u64 64) u128 128),Z1805,Z1805⟩,(R u53 Z2735 53),Z3833⟩,⟨⟨(R u4 Z973 4),Z5527,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2003 u47 47),(R (R Z7391 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z2926 57),(R Z4182 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4250,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5661,Z1023,Z1023⟩,⟨Z2045,(R (R Z7521 u64 64) u128 128),Z2045,Z2045⟩,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z251,Z4618,Z251,Z251⟩,⟨Z1313,Z6110,Z1313,Z1313⟩,Z2236,Z3353⟩,⟨⟨(R u79 Z520 79),(R Z4858 u78 78),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1533,(R Z6678 u47 47),Z1533,Z1533⟩,(R u121 (R u117 Z2550 117) 121),Z3637⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5230,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u68 Z1853 68),(R (R Z7030 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2760 53),Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4376,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1100,Z5737,Z1100,Z1100⟩,⟨Z2083,(R (R Z7651 u64 64) u128 128),Z2083,Z2083⟩,(R u57 Z3011 57)⟩,⟨⟨Z334,(R (R Z4752 u78 78) u86 86),Z334,Z334⟩,⟨(R u91 Z1375 91),Z6302,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u106 Z2272 106),Z3417⟩,⟨⟨(R u4 Z563 4),(R Z5064 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u1 Z1663 1),(R Z6744 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2639,Z3725⟩,⟨⟨(R u65 Z840 65),Z5312,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1907 117),(R (R Z7136 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2822 53),(R Z3995 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4420,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1179 u95 95),Z5855,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2176 106),(R (R Z7747 u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3158⟩,⟨⟨(R u68 Z372 68),(R Z4778 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6394,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,(R u79 Z2434 79),Z3489⟩,⟨⟨(R u45 Z609 45),(R Z5113 u86 86),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u106 Z1755 106),(R Z6826 u47 47),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u120 Z2699 120),Z3776⟩,⟨⟨(R Z938 u27 27),Z5385,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1966,(R (R (R Z7289 u46 46) u64 64) u128 128),Z1966,Z1966⟩,(R (R u120 Z2907 120) u128 128),(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u1 Z192 1),Z4546,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6010,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2215 u47 47),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u65 Z430 65),(R Z4819 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1497 u95 95),Z6542,(R Z1497 u95 95),(R Z1497 u95 95)⟩,Z2484,Z3585⟩,⟨⟨(R Z676 u46 46),(R Z5177 u86 86),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1815,(R (R Z6900 u64 64) u128 128),Z1815,Z1815⟩,(R u117 Z2739 117),Z3854⟩,⟨⟨(R u4 Z982 4),Z5537,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2011,(R (R Z7410 u64 64) u128 128),Z2011,Z2011⟩,(R u121 Z2930 121),Z4192⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23741 ok23741)
