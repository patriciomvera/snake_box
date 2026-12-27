import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s37426 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539301) (lf 90117) (lf 90117)) (node (lf 11879653541) (lf 8486484157588052852788) (lf 11879653541) (lf 11879653541)) (node (lf 14698602707) (lf 1022421580024102948) (lf 14698602707) (lf 14698602707)) (node (lf 1024109) (lf 7969930269934786052116) (lf 1024109) (lf 1024109))) (node (node (lf 10403029131) (lf 1144008872278605868) (lf 10403029131) (lf 10403029131)) (node (lf 3959873587) (lf 138550948364346) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 1022439175163199568) (lf 1794139) (lf 1794139)) (node (lf 8121131061) (lf 8191075029336124031002) (lf 8121131061) (lf 8121131061))) (node (node (lf 118207768879251) (lf 16643981319) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911276699) (lf 8412724221582542372950) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690051161) (lf 675621317495668756) (lf 53332690051161) (lf 53332690051161)) (node (lf 139105000128748) (lf 8117396144929766834212) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 6375858203) (lf 102266124582956) (lf 6375858203) (lf 6375858203)) (node (lf 1035945575395639430) (lf 124807858470982) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266394278) (lf 114358739402812) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424565) (lf 12348522552) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3441009) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 9371981916323250487348) (lf 12550758539) (lf 12550758539)) (node (lf 122610110882003) (lf 15235072038) (lf 122610110882003) (lf 122610110882003)) (node (lf 1657386792527921232) (lf 8559982887014198624278) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 79174434898054) (lf 1035926879268028468) (lf 79174434898054) (lf 79174434898054)) (node (lf 93091568025196665124454420) (lf 9150611983537613340730) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9224371956933029675210) (lf 15571116136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523800679) (lf 118757591285786) (lf 8523800679) (lf 8523800679))) (node (node (lf 5973155865) (lf 1035947770123173978) (lf 5973155865) (lf 5973155865)) (node (lf 4228341815) (lf 9371972930014716657754) (lf 4228341815) (lf 4228341815)) (node (lf 123710025212065) (lf 972859992414289942) (lf 123710025212065) (lf 123710025212065)) (node (lf 9408965512754617893054) (lf 8117360117232259432486) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1335331) (lf 138550008840236) (lf 1335331) (lf 1335331)) (node (lf 14027399365) (lf 124804502355988) (lf 14027399365) (lf 14027399365)) (node (lf 108807751488355205353373736) (lf 999907978457628742) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522875) (lf 1044939574134423612) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 16107044918) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798002144061571270) (lf 1022435875017654328) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085498367650955440) (lf 7010510428015306260502) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11879456909) (lf 136348368306230) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930775) (lf 125358956118106) (lf 34638441930775) (lf 34638441930775)) (node (lf 1826911) (lf 84671790792716) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164312) (lf 855771894291857440) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550627475) (lf 1080990363332509798) (lf 12550627475) (lf 12550627475)) (node (lf 12752191664) (lf 9372081019704308629600) (lf 12752191664) (lf 12752191664)) (node (lf 1876195) (lf 10335928346) (lf 1876195) (lf 1876195)) (node (lf 3195157) (lf 7969930279830390702118) (lf 3195157) (lf 3195157))) (node (node (lf 99517413531813) (lf 837768490630168628) (lf 99517413531813) (lf 99517413531813)) (node (lf 1495245659191148556) (lf 1022425977131155478) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 9150666052579048063176) (lf 82473304375316) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359055) (lf 8560262132181328658494) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1384583) (lf 8925921287) (lf 1384583) (lf 1384583)) (node (lf 3288702993) (lf 1135030259721961526) (lf 3288702993) (lf 3288702993)) (node (lf 12691900403601495359512) (lf 15235268670) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2007251) (lf 108861718052886) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 1144016568860000314) (lf 12013723795) (lf 12013723795)) (node (lf 12416622745) (lf 139653278580836) (lf 12416622745) (lf 12416622745)) (node (lf 8523604059) (lf 7231952416195958210572) (lf 8523604059) (lf 8523604059)) (node (lf 2056315) (lf 8191345248612301635616) (lf 2056315) (lf 2056315))) (node (node (lf 14832377997) (lf 98967589650476) (lf 14832377997) (lf 14832377997)) (node (lf 6778593349) (lf 1022425976460066828) (lf 6778593349) (lf 6778593349)) (node (lf 9003074085041039229124) (lf 11007016996) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260709) (lf 999895880608219184) (lf 3260709) (lf 3260709))) (node (node (lf 126455045701766) (lf 9297996781644673400884) (lf 126455045701766) (lf 126455045701766)) (node (lf 6510223377) (lf 792721501991600160) (lf 6510223377) (lf 6510223377)) (node (lf 2056431) (lf 8191147083631627206676) (lf 2056431) (lf 2056431)) (node (lf 3391835) (lf 8117540284307098763344) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286731) (lf 3457383) (lf 286731) (lf 286731)) (node (lf 15637815465) (lf 8486511179185817124916) (lf 15637815465) (lf 15637815465)) (node (lf 14698569875) (lf 1022438072698765348) (lf 14698569875) (lf 14698569875)) (node (lf 16980517101) (lf 118757188632596) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476787339) (lf 837768495663366196) (lf 11476787339) (lf 11476787339)) (node (lf 12550824099) (lf 9150548933142830039098) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844770185298) (lf 16846028880) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 16980582645) (lf 91269800181786) (lf 16980582645) (lf 16980582645))) (node (node (lf 117657945956486) (lf 16912449543) (lf 117657945956486) (lf 117657945956486)) (node (lf 1126004372998013082) (lf 8855473100950141190230) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690018337) (lf 999880490666934292) (lf 53332690018337) (lf 53332690018337)) (node (lf 1720444884832141406) (lf 882795691481989156) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1288081174635429910) (lf 8412553061706957799468) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 5973286983) (lf 124809334866012) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 882809990099271742) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 8117504242315940200504) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 12482723894) (lf 26941055131661) (lf 26941055131661)) (node (lf 135804653084887) (lf 138000520937520) (lf 135804653084887) (lf 135804653084887)) (node (lf 13577312604388730732592) (lf 720658407778156566) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1187857) (lf 1135006071204577332) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 9372026955618059157562) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956382669815962) (lf 747675612864626700) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7986798647) (lf 122056126218266) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877015) (lf 1135030260326170720) (lf 14563877015) (lf 14563877015)) (node (lf 8523341883) (lf 9371981937213971415130) (lf 8523341883) (lf 8523341883)) (node (lf 123709890961617) (lf 10067492886) (lf 123709890961617) (lf 123709890961617)) (node (lf 3514795) (lf 8560118003799113007142) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 8486484153190006341676) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 1022435872601735188) (lf 15638077641) (lf 15638077641)) (node (lf 128108608659625) (lf 999913476015767632) (lf 128108608659625) (lf 128108608659625)) (node (lf 3350935) (lf 13288128572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 1008923970718318646) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798002144061472918) (lf 104460248924220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958547) (lf 8191147084731138834454) (lf 958547) (lf 958547))) (node (node (lf 14027202705) (lf 139646903238710) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855638) (lf 138553095848026) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338139) (lf 738667308729532428) (lf 6510338139) (lf 6510338139)) (node (lf 136905775456441) (lf 7969849211738563002400) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698373275) (lf 1144040758115811430) (lf 14698373275) (lf 14698373275)) (node (lf 12349472928) (lf 9372081021903331885156) (lf 12349472928) (lf 12349472928)) (node (lf 1876069) (lf 87970460172320) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 8191327237512327004198) (lf 3326229) (lf 3326229))) (node (node (lf 8412490009117514285188) (lf 1008905279020384308) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6376005703) (lf 1044959918186889238) (lf 6376005703) (lf 6376005703)) (node (lf 9150666052579047833768) (lf 7969714097152671875092) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490127) (lf 127556100358206) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384581) (lf 94566925910060) (lf 1384581) (lf 1384581)) (node (lf 11216124826914660876304) (lf 1117019159478976566) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 136904298930391) (lf 1044959921273897028) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023635) (lf 118757322850326) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 14630469639) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 139653412798566) (lf 16711622825) (lf 16711622825)) (node (lf 1040479) (lf 7969849200743446724620) (lf 1040479) (lf 1040479)) (node (lf 1007675) (lf 127554087092256) (lf 1007675) (lf 1007675))) (node (node (lf 120957017735316) (lf 8412526040109193527340) (lf 120957017735316) (lf 120957017735316)) (node (lf 125357547602052) (lf 16845471756) (lf 125357547602052) (lf 125357547602052)) (node (lf 9003074083391570215076) (lf 936839991488282662) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440941) (lf 107763951239216) (lf 3440941) (lf 3440941))) (node (node (lf 3825541159) (lf 123157382692916) (lf 3825541159) (lf 3825541159)) (node (lf 132506252353737) (lf 1022424878290599968) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859755) (lf 7969822183543728963604) (lf 1859755) (lf 1859755)) (node (lf 3539291) (lf 8191345275000580702288) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (node (lf 3959791659) (lf 8486529193584326639668) (lf 3959791659) (lf 3959791659)) (node (lf 52232775721031) (lf 1022413883576811558) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980484269) (lf 5903651740395191353366) (lf 16980484269) (lf 16980484269))) (node (node (lf 7453250302387237781643) (lf 963869285229969460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 8855419042361449857082) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765696389844703002650) (lf 15235481688) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980549813) (lf 855768595756974106) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214797335) (lf 17046683655) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860085) (lf 9372081014206750490710) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555735073) (lf 747680011045355542) (lf 53332555735073) (lf 53332555735073)) (node (lf 14093884496544902398014) (lf 7969849213937586257956) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1297089471455625232) (lf 9371783753541599313964) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047028805) (lf 1163363) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755017) (lf 999903580411117630) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227961) (lf 118759604551736) (lf 3227961) (lf 3227961)))) (node (node (node (lf 303109) (lf 3506547) (lf 303109) (lf 303109)) (node (lf 33538393350157) (lf 1116994970222805046) (lf 33538393350157) (lf 33538393350157)) (node (lf 135804250415255) (lf 1022438073504071728) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057856721) (lf 8117288050842128351254) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288604689) (lf 102263641554998) (lf 3288604689) (lf 3288604689)) (node (lf 828761849185206420) (lf 119861129461846) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8389369947) (lf 999877191997833228) (lf 8389369947) (lf 8389369947)) (node (lf 16712130775) (lf 8191102054232423186464) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416458905) (lf 1080989263955099748) (lf 12416458905) (lf 12416458905)) (node (lf 1040447) (lf 9372063002007264231514) (lf 1040447) (lf 1040447)) (node (lf 8302034753247350751392) (lf 855768601125699610) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211529) (lf 972868784883204134) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 9371927868729675431980) (lf 1351717) (lf 1351717)) (node (lf 14698504331) (lf 15234924564) (lf 14698504331) (lf 14698504331)) (node (lf 136904835915977) (lf 999920073085534300) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260741) (lf 999920069864292412) (lf 3260741) (lf 3260741)))) (node (node (node (lf 335889) (lf 3359103) (lf 335889) (lf 335889)) (node (lf 1062944631225090188) (lf 1135024762163740726) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769431) (lf 127558583386172) (lf 66526963769431) (lf 66526963769431)) (node (lf 974899) (lf 855766396733718550) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 12483354682) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136309) (lf 131956428636256) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523620447) (lf 7010510422517748121612) (lf 8523620447) (lf 8523620447)) (node (lf 136905641107641) (lf 108862389141536) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10805797013) (lf 1135043453861691397) (lf 10805797013) (lf 10805797013)) (node (lf 13624713411) (lf 9372081032898448162936) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 972865489972428832) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408159) (lf 828759092486406192) (lf 3408159) (lf 3408159))) (node (node (lf 1368103) (lf 1135006070465806388) (lf 1368103) (lf 1368103)) (node (lf 183624750727238) (lf 1022413882771505178) (lf 183624750727238) (lf 183624750727238)) (node (lf 811051) (lf 7231862348601457147924) (lf 811051) (lf 811051)) (node (lf 3473751) (lf 114362363281476) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1646737) (lf 11543830572) (lf 1646737) (lf 1646737)) (node (lf 16174686381) (lf 1144052852273938486) (lf 16174686381) (lf 16174686381)) (node (lf 136904298930377) (lf 1022435875957178438) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056371) (lf 122055857782806) (lf 2056371) (lf 2056371))) (node (node (lf 12147925139) (lf 15301640197) (lf 12147925139) (lf 12147925139)) (node (lf 34638710399003) (lf 138555109113976) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699612375) (lf 8191291194421656813580) (lf 140202699612375) (lf 140202699612375)) (node (lf 2056379) (lf 91270471270436) (lf 2056379) (lf 2056379))) (node (node (lf 2214813719) (lf 11543167020) (lf 2214813719) (lf 2214813719)) (node (lf 98531217821732469624815622) (lf 137998776778774) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13208400238713586335782) (lf 855780695753605168) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3408175) (lf 118759067680816) (lf 3408175) (lf 3408175))) (node (node (lf 7046766629) (lf 136351522422836) (lf 7046766629) (lf 7046766629)) (node (lf 131955422724240) (lf 1022438072430329888) (lf 131955422724240) (lf 131955422724240)) (node (lf 1941613) (lf 936830091722719252) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 8191345279398627213400) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3539307) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 9371972909123995729972) (lf 11611234467) (lf 11611234467)) (node (lf 52232641372183) (lf 1022425978204897318) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114718439) (lf 7674539171474529533974) (lf 17114718439) (lf 17114718439))) (node (node (lf 11610988683) (lf 1008905281637974068) (lf 11610988683) (lf 11610988683)) (node (lf 33538661720085) (lf 8855446063959214129210) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733439131) (lf 15235514460) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523817079) (lf 8191210137324945391642) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410069) (lf 1080981567239487574) (lf 3825410069) (lf 3825410069)) (node (lf 1423205656064114740) (lf 9371954915616207143002) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 12986944728738332016672) (lf 855766402102444054) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 1148555360443678942) (lf 120957285662756) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15100813457) (lf 125355869110316) (lf 15100813457) (lf 15100813457)) (node (lf 13490512069) (lf 1022405086275698708) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738601) (lf 936856484162699332) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391803) (lf 882809985133166652) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1351813) (lf 3424633) (lf 1351813) (lf 1351813)) (node (lf 90673421184014633310388236) (lf 14630469686) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 135804653068487) (lf 124806918275128) (lf 135804653068487) (lf 135804653068487)) (node (lf 1085498367919587536) (lf 6125057705276382412822) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10805715087) (lf 123154362794038) (lf 10805715087) (lf 10805715087)) (node (lf 1098977826827436180) (lf 136353804124246) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305051) (lf 666609714691473420) (lf 15101305051) (lf 15101305051)) (node (lf 1144050661371723990) (lf 7674674284960909033504) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1269787) (lf 1135032459349426276) (lf 1269787) (lf 1269787)) (node (lf 12819308705) (lf 9298185957018279116896) (lf 12819308705) (lf 12819308705)) (node (lf 1013430876934635680) (lf 972862191437545498) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195149) (lf 8117423167627042734118) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 9150620983040286703660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7315628113) (lf 1022408384944848918) (lf 7315628113) (lf 7315628113)) (node (lf 136904835899593) (lf 15570419816) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375437) (lf 7969876249829001691198) (lf 3375437) (lf 3375437)))) (node (node (node (lf 79791760605869320014184452) (lf 3473791) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 166030416937002) (lf 1135026961187029046) (lf 166030416937002) (lf 166030416937002)) (node (lf 66526963769369) (lf 936853182742134846) (lf 66526963769369) (lf 66526963769369)) (node (lf 111830139851395718072385586) (lf 7969849206241004863510) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 1035930177937129530) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289750364184) (lf 126459138850916) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 69825364451415) (lf 6789194529629104635916) (lf 69825364451415) (lf 69825364451415)) (node (lf 1121531563521802424) (lf 114359947362336) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14832328853) (lf 1144050653854679160) (lf 14832328853) (lf 14832328853)) (node (lf 14161633475) (lf 1022413881831981068) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132901) (lf 10738581536) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244321) (lf 8560118009296671146032) (lf 3244321) (lf 3244321))) (node (node (lf 92370185240710) (lf 8264979113515059462196) (lf 92370185240710) (lf 92370185240710)) (node (lf 794705) (lf 15234973722) (lf 794705) (lf 794705)) (node (lf 2056429) (lf 90169885884436) (lf 2056429) (lf 2056429)) (node (lf 3277145) (lf 8191345268403510935620) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7379454317793767374980) (lf 1035922481355735084) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1080961228892078224) (lf 125356808634426) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1117015867454570648) (lf 15235334214) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 9224480056518695862450) (lf 7010483408616565243930) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3691192343) (lf 15436128358) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 8855419057754612645974) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139653010940122) (lf 8191345237617185357836) (lf 139653010940122) (lf 139653010940122)) (node (lf 14020088513050675216444) (lf 828752495416639524) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6375612439) (lf 1035922479140749356) (lf 6375612439) (lf 6375612439)) (node (lf 963880284776317062) (lf 124805710987302) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108608413863) (lf 936849887092932664) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522863) (lf 855785088431390776) (lf 3522863) (lf 3522863))) (node (node (lf 11342766245) (lf 8855401024664405458996) (lf 11342766245) (lf 11342766245)) (node (lf 1728595) (lf 1022408385884373028) (lf 1728595) (lf 1728595)) (node (lf 7584194605) (lf 104463537258516) (lf 7584194605) (lf 7584194605)) (node (lf 3375461) (lf 127557845188696) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (node (lf 12416524453) (lf 8855419039062914973748) (lf 12416524453) (lf 12416524453)) (node (lf 14430134467) (lf 1022424878559035428) (lf 14430134467) (lf 14430134467)) (node (lf 8389500973) (lf 8191291198819703324692) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476770955) (lf 1144008872412823596) (lf 11476770955) (lf 11476770955)) (node (lf 12550840499) (lf 139650460008506) (lf 12550840499) (lf 12550840499)) (node (lf 52233044189267) (lf 1044959922079203408) (lf 52233044189267) (lf 52233044189267)) (node (lf 8389566565) (lf 8560009910810986151962) (lf 8389566565) (lf 8389566565))) (node (node (lf 83573018345606) (lf 16644104312) (lf 83573018345606) (lf 83573018345606)) (node (lf 105015911211163) (lf 9298167937122211463254) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690051153) (lf 720657313769455636) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105000128732) (lf 8560118002699601379364) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 6375858199) (lf 7896044227642150830124) (lf 6375858199) (lf 6375858199)) (node (lf 1646665) (lf 138001998004294) (lf 1646665) (lf 1646665)) (node (lf 8781695141208057757862) (lf 120955809267772) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473717) (lf 104465953177656) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 837764100167843978) (lf 9150666023434607001652) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 119311441748167) (lf 16845684774) (lf 119311441748167) (lf 119311441748167)) (node (lf 1657386792527921200) (lf 84672461881366) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 79174434898054) (lf 1035926879402246196) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973740197) (lf 9298185936127558189114) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029675162) (lf 16846225512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523800663) (lf 8191345245313766752282) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268893333) (lf 1080983766262743130) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705591) (lf 8855473103149164445786) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179345) (lf 990874390923804694) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227907) (lf 8191147093527231856678) (lf 3227907) (lf 3227907))) (node (node (lf 2617548835) (lf 139649520484396) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 1022421578950361108) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404901) (lf 13288718406) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195197) (lf 12751192124) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1171591) (lf 3375485) (lf 1171591) (lf 1171591)) (node (lf 97318390243469) (lf 16643981366) (lf 97318390243469) (lf 97318390243469)) (node (lf 8191327264458147414166) (lf 1044959920468590648) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085497268139327664) (lf 91269531746326) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14026940557) (lf 138547391594550) (lf 14026940557) (lf 14026940557)) (node (lf 31339772698647) (lf 126458467762266) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690034775) (lf 8191075021639542636556) (lf 53332690034775) (lf 53332690034775)) (node (lf 13872496543863466164280) (lf 990879885126238240) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698111123) (lf 1080990363466727526) (lf 14698111123) (lf 14698111123)) (node (lf 12752191648) (lf 9298194966416557129828) (lf 12752191648) (lf 12752191648)) (node (lf 1892579) (lf 747685508603494432) (lf 1892579) (lf 1892579)) (node (lf 3227925) (lf 8117504232420335550502) (lf 3227925) (lf 3227925))) (node (node (lf 125905692598437) (lf 12080037940) (lf 125905692598437) (lf 125905692598437)) (node (lf 1495254455284170764) (lf 1022435872735952918) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 9150666052579048063144) (lf 84672327663636) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408207) (lf 118760007204926) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1646727) (lf 1089543) (lf 1646727) (lf 1646727)) (node (lf 7583703085) (lf 1144037459110920246) (lf 7583703085) (lf 7583703085)) (node (lf 103972048137830297584074776) (lf 16845881406) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007219) (lf 8117504223624242528278) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 14362402902) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 131956831289446) (lf 16711622837) (lf 16711622837)) (node (lf 8523604055) (lf 101164465455116) (lf 8523604055) (lf 8523604055)) (node (lf 1024123) (lf 120957017227296) (lf 1024123) (lf 1024123))) (node (node (lf 14832279693) (lf 7896017206044386557996) (lf 14832279693) (lf 14832279693)) (node (lf 11953940559313576148996) (lf 1022431474018287628) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041039229092) (lf 91268995055654) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309861) (lf 1044931877553012784) (lf 3309861) (lf 3309861))) (node (node (lf 1384489) (lf 9371783757939645825076) (lf 1384489) (lf 1384489)) (node (lf 7583965257) (lf 1022413883174158368) (lf 7583965257) (lf 7583965257)) (node (lf 1958091) (lf 96766955749396) (lf 1958091) (lf 1958091)) (node (lf 3440987) (lf 8191327260602071187536) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506535) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 8855446060660679245876) (lf 15637881001) (lf 15637881001)) (node (lf 981902380672499858) (lf 1044959919126413348) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175177901) (lf 120956211920916) (lf 16175177901) (lf 16175177901))) (node (node (lf 13624270987) (lf 12080685108) (lf 13624270987) (lf 13624270987)) (node (lf 12550824083) (lf 9298122885732774887482) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961242) (lf 1022438076188426328) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114405) (lf 8191147086930162090010) (lf 16712114405) (lf 16712114405))) (node (node (lf 117657878806662) (lf 16912539772) (lf 117657878806662) (lf 117657878806662)) (node (lf 1126002723126591642) (lf 9150666042126304673878) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332689952801) (lf 9933275156) (lf 53332689952801) (lf 53332689952801)) (node (lf 1720444884832141374) (lf 936838887815741476) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1318945) (lf 8855274919476792344620) (lf 1318945) (lf 1318945)) (node (lf 7047028807) (lf 122055320952926) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 936853185627815998) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473719) (lf 8191291218610912624696) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (node (lf 33538124898341) (lf 981886979388424246) (lf 33538124898341) (lf 33538124898341)) (node (lf 122610110881943) (lf 1022425978875985968) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192074449) (lf 7010483406417541988374) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214731789) (lf 1144013270325116980) (lf 2214731789) (lf 2214731789)) (node (lf 134702591025317) (lf 9298276008120105762874) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810525) (lf 855762003921715212) (lf 1810525) (lf 1810525)) (node (lf 7986667575) (lf 127553684439066) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780629) (lf 1035953267547095140) (lf 10805780629) (lf 10805780629)) (node (lf 516151) (lf 9298239996915272777818) (lf 516151) (lf 516151)) (node (lf 123709890961569) (lf 720660612304338970) (lf 123709890961569) (lf 123709890961569)) (node (lf 3547567) (lf 101166210285606) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 8855419034664868462636) (lf 11476983971) (lf 11476983971)) (node (lf 15638143177) (lf 1022438071625023508) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803303) (lf 13959807056) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 13959299132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204807) (lf 3473789) (lf 204807) (lf 204807)) (node (lf 1062946280693907620) (lf 1035945568885194806) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076798001593970114710) (lf 124807723647036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958515) (lf 96767089967126) (lf 958515) (lf 958515))) (node (node (lf 7674638256168252850316) (lf 139646432886791) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104703966975552176150) (lf 139652607492186) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510338135) (lf 7231862344203410636812) (lf 6510338135) (lf 6510338135)) (node (lf 136905775325369) (lf 8191210140623480274976) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120409073868947) (lf 1144040758250029158) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 9298240003512342544486) (lf 4765294659) (lf 4765294659)) (node (lf 59930430971941) (lf 855771899660582944) (lf 59930430971941) (lf 59930430971941)) (node (lf 3162391) (lf 118758396592166) (lf 3162391) (lf 3162391))) (node (node (lf 8412526037914533249156) (lf 1035926877187260468) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 183624750727238) (lf 15234940950) (lf 183624750727238) (lf 183624750727238)) (node (lf 9150666052578913616040) (lf 8191075026037589147668) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3539279) (lf 7969930296323065118788) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1646725) (lf 837764097616855084) (lf 1646725) (lf 1646725)) (node (lf 11879686313) (lf 1135033558256894006) (lf 11879686313) (lf 11879686313)) (node (lf 123709622509721) (lf 15235317828) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023603) (lf 8191345243114743496726) (lf 2023603) (lf 2023603))) (node (node (lf 1243006692703223812) (lf 14630838362) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711622809) (lf 136355548954736) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195735) (lf 104463000387596) (lf 123710025195735) (lf 123710025195735)) (node (lf 2072827) (lf 6789149506826970382372) (lf 2072827) (lf 2072827))) (node (node (lf 120957017735308) (lf 9297969755648862617644) (lf 120957017735308) (lf 120957017735308)) (node (lf 125357748953220) (lf 124804503027732) (lf 125357748953220) (lf 125357748953220)) (node (lf 1892455) (lf 972868788507312166) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 108863462883376) (lf 3457325) (lf 3457325))) (node (node (lf 7046766631) (lf 125356405981236) (lf 7046766631) (lf 7046766631)) (node (lf 132506252353681) (lf 1022425977802244128) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056363) (lf 8117396136133673811988) (lf 2056363) (lf 2056363)) (node (lf 3277149) (lf 120960238452816) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 1597573) (lf 1597573)) (node (lf 483371) (lf 8855464075059188760628) (lf 483371) (lf 483371)) (node (lf 52232775720983) (lf 1022418281623388198) (lf 52232775720983) (lf 52232775720983)) (node (lf 1135039063399366828) (lf 6493947550754970746902) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1155085) (lf 963869285364187188) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 9150566947541339553850) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610379350227) (lf 1022439175968505948) (lf 122610379350227) (lf 122610379350227)) (node (lf 16443547829) (lf 999883785980313626) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410071) (lf 17046757502) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860077) (lf 8412724223781565628506) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332287299617) (lf 792716007319142422) (lf 53332287299617) (lf 53332287299617)) (node (lf 140204310388927) (lf 104464611000356) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1319065) (lf 117659287601196) (lf 1319065) (lf 1319065)) (node (lf 5973352521) (lf 1859726) (lf 5973352521) (lf 5973352521)) (node (lf 66527500754985) (lf 1044939576684904510) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277113) (lf 120958627840056) (lf 3277113) (lf 3277113)))) (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (node (lf 33538124849165) (lf 1135009369000722486) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609976631495) (lf 1044959919931719728) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507057856689) (lf 8191075027137100775446) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5436088337) (lf 1089590) (lf 5436088337) (lf 5436088337)) (node (lf 1098979476296319140) (lf 123159664394326) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8389402717) (lf 9530605580) (lf 8389402717) (lf 8389402717)) (node (lf 17114783975) (lf 91270202834976) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563942553) (lf 1117018060839911524) (lf 14563942553) (lf 14563942553)) (node (lf 17114325179) (lf 9372081016405773746266) (lf 17114325179) (lf 17114325179)) (node (lf 1013431976714764448) (lf 882790198889971738) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227913) (lf 11140562982) (lf 3227913) (lf 3227913))) (node (node (lf 55528894275619) (lf 9298167914032467279916) (lf 55528894275619) (lf 55528894275619)) (node (lf 119860392116362) (lf 16845537300) (lf 119860392116362) (lf 119860392116362)) (node (lf 136905372803301) (lf 14765113436) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342661) (lf 14764703804) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598033) (lf 3383707) (lf 598033) (lf 598033)) (node (lf 1062946280693858444) (lf 1008926169741606966) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426882121) (lf 811068) (lf 66526426882121) (lf 66526426882121)) (node (lf 811091) (lf 972859988790181910) (lf 811091) (lf 811091))) (node (node (lf 5570207763) (lf 1026922978548154426) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 136354475212896) (lf 66524279136297) (lf 66524279136297)) (node (lf 794719) (lf 7231871351402665394188) (lf 794719) (lf 794719)) (node (lf 136904835801273) (lf 7969930276531855818784) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805797005) (lf 1135043454465704056) (lf 10805797005) (lf 10805797005)) (node (lf 14161584323) (lf 124804100358156) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 990879888481943584) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490079) (lf 7231952435987167510576) (lf 3490079) (lf 3490079))) (node (node (lf 3691323431) (lf 1144013269854765108) (lf 3691323431) (lf 3691323431)) (node (lf 22415130694) (lf 1022421579353014298) (lf 22415130694) (lf 22415130694)) (node (lf 1630370142565974058) (lf 7674584206371291693076) (lf 1630370142565974058) (lf 1630370142565974058)) (node (lf 3539287) (lf 8117540277710028996676) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1384601) (lf 1026915281966759980) (lf 1384601) (lf 1384601)) (node (lf 132503030833297) (lf 117660227125306) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930329) (lf 1022438074980466758) (lf 136904298930329) (lf 136904298930329)) (node (lf 1859795) (lf 127553416003606) (lf 1859795) (lf 1859795))) (node (node (lf 12147957909) (lf 15301910628) (lf 12147957909) (lf 12147957909)) (node (lf 33539064422427) (lf 139654620758136) (lf 33539064422427) (lf 33539064422427)) (node (lf 1144037465621479638) (lf 114358605185036) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2072701) (lf 6789194542823244169252) (lf 2072701) (lf 2072701))) (node (node (lf 4228128795) (lf 963864884029079596) (lf 4228128795) (lf 4228128795)) (node (lf 118210990497987) (lf 124804905680922) (lf 118210990497987) (lf 118210990497987)) (node (lf 13208400238163494748198) (lf 999895883829723184) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440943) (lf 120958090969136) (lf 3440943) (lf 3440943))) (node (node (lf 3825606697) (lf 138550545711156) (lf 3825606697) (lf 3825606697)) (node (lf 131956429430928) (lf 1022439171941974048) (lf 131956429430928) (lf 131956429430928)) (node (lf 7584194661) (lf 990873288056471572) (lf 7584194661) (lf 7584194661)) (node (lf 3473761) (lf 8560280160873489334360) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 8855473082258443518004) (lf 12550774955) (lf 12550774955)) (node (lf 103367511432038939215151174) (lf 1022435873809694758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139654084813030) (lf 7969687076654419230742) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 11611021453) (lf 1026919680013271092) (lf 11611021453) (lf 11611021453)) (node (lf 93091568025198314593337380) (lf 9298167921729048674362) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610245066955) (lf 16846127196) (lf 122610245066955) (lf 122610245066955)) (node (lf 8121147495) (lf 104463939911706) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893717) (lf 1080981567373705302) (lf 5972893717) (lf 5972893717)) (node (lf 1423205656064114732) (lf 8486529214475047567450) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 12986944727638820388896) (lf 882787999866716182) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 1148555360443678910) (lf 122056797306916) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1843361) (lf 126455380754476) (lf 1843361) (lf 1843361)) (node (lf 14027399367) (lf 1022407285298987028) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642313) (lf 999906878946000964) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440955) (lf 936853181466918972) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651596) (lf 15033172022) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609976533143) (lf 1022421581366280248) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367919587504) (lf 738672806287671318) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879456911) (lf 125353251864630) (lf 11879456911) (lf 11879456911)) (node (lf 1098979476296204436) (lf 138552827412566) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16980353243) (lf 7231790286609372577804) (lf 16980353243) (lf 16980353243)) (node (lf 2039929) (lf 7969822190140798730272) (lf 2039929) (lf 2039929))) (node (node (lf 6107389979) (lf 1135032459483644004) (lf 6107389979) (lf 6107389979)) (node (lf 12819243169) (lf 8855473106447699329120) (lf 12819243169) (lf 12819243169)) (node (lf 827491) (lf 990876589947060250) (lf 827491) (lf 827491)) (node (lf 3244301) (lf 8191210143922015158310) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414891845003001860) (lf 9298276000423524368428) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6241787917) (lf 1022413882503069718) (lf 6241787917) (lf 6241787917)) (node (lf 136904835899561) (lf 5903633724897170210836) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391821) (lf 108864402407486) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 166030416936998) (lf 1144034160575987766) (lf 166030416936998) (lf 166030416936998)) (node (lf 12691900407449987498056) (lf 1022431477373730878) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2023669) (lf 8191210135125922136086) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 1080966174076698682) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289750265880) (lf 131956697071716) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6376087639) (lf 8191147079233580695564) (lf 6376087639) (lf 6376087639)) (node (lf 9187586568371679461560) (lf 8117540257918819696672) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14832328845) (lf 1144052852743716988) (lf 14832328845) (lf 14832328845)) (node (lf 8338874188302428700867) (lf 1022418279878557708) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644037) (lf 747687707626749988) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277089) (lf 101166881374256) (lf 3277089) (lf 3277089))) (node (node (lf 1035920284480454790) (lf 8412553066105004310580) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 925777) (lf 16845586458) (lf 925777) (lf 925777)) (node (lf 1941707) (lf 7010510426915794632724) (lf 1941707) (lf 1941707)) (node (lf 3293529) (lf 120959433146436) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1138699) (lf 1080958477495304236) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (node (lf 1117012018962432152) (lf 16845946950) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2007157) (lf 7674566195271317061658) (lf 2007157) (lf 2007157))) (node (node (lf 3691175955) (lf 15436144742) (lf 3691175955) (lf 3691175955)) (node (lf 94905178115550791936065562) (lf 9150566962934502342742) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139653010940118) (lf 120955675049996) (lf 139653010940118) (lf 139653010940118)) (node (lf 14020088513050138345532) (lf 7010591500505180471332) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6375858209) (lf 1116987273641377836) (lf 6375858209) (lf 6375858209)) (node (lf 1035937878814244998) (lf 124806382075952) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143297191) (lf 999900281876234296) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211569) (lf 936849882932019256) (lf 3211569) (lf 3211569))) (node (node (lf 11879653543) (lf 9371909858729212428340) (lf 11879653543) (lf 11879653543)) (node (lf 6107619411) (lf 1022418281489170468) (lf 6107619411) (lf 6107619411)) (node (lf 8389501029) (lf 7305793440084505690132) (lf 8389501029) (lf 8389501029)) (node (lf 3391845) (lf 122060555403356) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 548871) (lf 3408231) (lf 548871) (lf 548871)) (node (lf 15637749925) (lf 9298140896832749518900) (lf 15637749925) (lf 15637749925)) (node (lf 14430134419) (lf 1022425978070679588) (lf 14430134419) (lf 14430134419)) (node (lf 892973) (lf 114359142055956) (lf 892973) (lf 892973))) (node (node (lf 13624254603) (lf 98964972421172) (lf 13624254603) (lf 13624254603)) (node (lf 12148170915) (lf 8412679170193105797178) (lf 12148170915) (lf 12148170915)) (node (lf 52233044189211) (lf 13959454800) (lf 52233044189211) (lf 52233044189211)) (node (lf 8389566517) (lf 87971265249306) (lf 8389566517) (lf 8389566517))) (node (node (lf 963853893275631750) (lf 16912449541) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126004372998078634) (lf 9371954913417183887446) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690051105) (lf 747678911533727764) (lf 53332690051105) (lf 53332690051105)) (node (lf 139105000063196) (lf 101166076067876) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1288081174635479066) (lf 8043618180232095678508) (lf 1288081174635479066) (lf 1288081174635479066)) (node (lf 4899528773) (lf 124808529559632) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 122055320911932) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359031) (lf 107764488110136) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 9372026952319524274228) (lf 1417261) (lf 1417261)) (node (lf 119311441748119) (lf 96763667513392) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312604388730732592) (lf 6493974572352735019030) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9664848006) (lf 1080962875541815348) (lf 9664848006) (lf 9664848006)) (node (lf 101716973740181) (lf 8855473085556978401338) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029609626) (lf 675618018826567692) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523800631) (lf 120956614574106) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780631) (lf 1135026961791287386) (lf 10805780631) (lf 10805780631)) (node (lf 516155) (lf 9150621008329054142554) (lf 516155) (lf 516155)) (node (lf 123710025179297) (lf 999881590178562070) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260675) (lf 8560081975002093977638) (lf 3260675) (lf 3260675))) (node (node (lf 11208532131) (lf 8265123224305089069100) (lf 11208532131) (lf 11208532131)) (node (lf 15638012101) (lf 1022425976996937748) (lf 15638012101) (lf 15638012101)) (node (lf 136904835916005) (lf 972891878251495504) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244349) (lf 1044942872669356092) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 16912449590) (lf 130304007577765) (lf 130304007577765)) (node (lf 9076798002144061571222) (lf 15235219512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974965) (lf 7674638250666331865110) (lf 974965) (lf 974965))) (node (node (lf 11879587985) (lf 138546787041287) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 131956025983066) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338139) (lf 87970325725196) (lf 6510338139) (lf 6510338139)) (node (lf 13872496543863466033208) (lf 999887084515196960) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12550627467) (lf 1135033558861054054) (lf 12550627467) (lf 12550627467)) (node (lf 12752126112) (lf 9298240002412830916708) (lf 12752126112) (lf 12752126112)) (node (lf 1859779) (lf 792721504877281312) (lf 1859779) (lf 1859779)) (node (lf 3277077) (lf 8191291208715307974694) (lf 3277077) (lf 3277077))) (node (node (lf 125906229502117) (lf 963869282075590708) (lf 125906229502117) (lf 125906229502117)) (node (lf 1495254456089575436) (lf 1022438071759241238) (lf 1495254456089575436) (lf 1495254456089575436)) (node (lf 8855486620552901755048) (lf 6789122476433113088020) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440975) (lf 120959030493246) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1187973) (lf 810742499852582956) (lf 1187973) (lf 1187973)) (node (lf 7583703081) (lf 1117018059967332406) (lf 7583703081) (lf 7583703081)) (node (lf 12691900407449987383320) (lf 1022425980218163268) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2056439) (lf 8191291199919214952470) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 14630469637) (lf 12013756563) (lf 12013756563)) (node (lf 136901614280873) (lf 136354877866086) (lf 136901614280873) (lf 136901614280873)) (node (lf 778327) (lf 855760899175579660) (lf 778327) (lf 778327)) (node (lf 1040507) (lf 8560289137286418513952) (lf 1040507) (lf 1040507))) (node (node (lf 87971266199692) (lf 8043591158634331406380) (lf 87971266199692) (lf 87971266199692)) (node (lf 109964384813188) (lf 1022438071088152588) (lf 109964384813188) (lf 109964384813188)) (node (lf 8707908163813707907236) (lf 855775198195466278) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309863) (lf 11811651632) (lf 3309863) (lf 3309863))) (node (node (lf 2751782949) (lf 117659824472116) (lf 2751782949) (lf 2751782949)) (node (lf 7584096337) (lf 1022418281220735008) (lf 7584096337) (lf 7584096337)) (node (lf 1958059) (lf 7010591491709087449108) (lf 1958059) (lf 1958059)) (node (lf 3473755) (lf 8560262142076933308496) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3539303) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 9298167918430513791028) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 15235055652) (lf 1761367) (lf 1761367)) (node (lf 16980484325) (lf 122055723565076) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476885643) (lf 12080021511) (lf 11476885643) (lf 11476885643)) (node (lf 837768498751226002) (lf 9371909862027747311674) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12765696389844770185242) (lf 1022439175700070488) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 16712114357) (lf 96767358402586) (lf 16712114357) (lf 16712114357))) (node (node (lf 1253401) (lf 17046683653) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 9298239994716249522262) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555800657) (lf 693636815516811286) (lf 53332555800657) (lf 53332555800657)) (node (lf 14093884496544902398014) (lf 990882084149493796) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6509830169) (lf 9150422824656682041388) (lf 6509830169) (lf 6509830169)) (node (lf 5436416069) (lf 138003608617054) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 972881982646845502) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522871) (lf 114361557975096) (lf 3522871) (lf 3522871)))) (node (node (node (lf 106501) (lf 3424627) (lf 106501) (lf 106501)) (node (lf 33538393350181) (lf 1008908577555300406) (lf 33538393350181) (lf 33538393350181)) (node (lf 135804250415303) (lf 1022431476434206768) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192074417) (lf 7674566193072293806102) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288473613) (lf 1144013270459334708) (lf 3288473613) (lf 3288473613)) (node (lf 134702591025301) (lf 9372062984415078187066) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510321755) (lf 891790800940744716) (lf 6510321755) (lf 6510321755)) (node (lf 17114800375) (lf 90170691190816) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416393365) (lf 1035953267681312868) (lf 12416393365) (lf 12416393365)) (node (lf 8523341879) (lf 9372026973210245202010) (lf 8523341879) (lf 8523341879)) (node (lf 123709890896033) (lf 792718206342397978) (lf 123709890896033) (lf 123709890896033)) (node (lf 3383707) (lf 855775192826740774) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 9150566939844758159404) (lf 12013854883) (lf 12013854883)) (node (lf 8560262142083443769540) (lf 1022439171136667668) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404873) (lf 999917874062278744) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359043) (lf 990910671452045372) (lf 3359043) (lf 3359043)))) (node (node (node (lf 598023) (lf 3506557) (lf 598023) (lf 598023)) (node (lf 8707655931444491223180) (lf 1080981565829988406) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1777753) (lf 124808529051708) (lf 1777753) (lf 1777753)) (node (lf 974947) (lf 7969822184643240591382) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 139647037456438) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 125359358771296) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825498701911) (lf 90169349013516) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905641238745) (lf 104464342564896) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120409073868939) (lf 1135039056419192944) (lf 120409073868939) (lf 120409073868939)) (node (lf 11880144581317108465731) (lf 9298276032309361573990) (lf 11880144581317108465731) (lf 11880144581317108465731)) (node (lf 57731139018789) (lf 882793497424855072) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211543) (lf 122056931524646) (lf 3211543) (lf 3211543))) (node (node (lf 8412526040113556504708) (lf 1080962874132054068) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 22415016006) (lf 16845553686) (lf 22415016006) (lf 22415016006)) (node (lf 893027) (lf 87970862596116) (lf 893027) (lf 893027)) (node (lf 3408215) (lf 8191291225207982391364) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1253521) (lf 11543814188) (lf 1253521) (lf 1253521)) (node (lf 132503030833321) (lf 1135043453861691446) (lf 132503030833321) (lf 132503030833321)) (node (lf 136903762043081) (lf 16845930564) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056419) (lf 120956346138646) (lf 2056419) (lf 2056419))) (node (node (lf 10182836929063844724740) (lf 15033475168) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1116994424494424216) (lf 138554572243056) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 140202833862875) (lf 8191237151226128269324) (lf 140202833862875) (lf 140202833862875)) (node (lf 2089211) (lf 747687702123823140) (lf 2089211) (lf 2089211))) (node (node (lf 120956615032972) (lf 9371756731943835041836) (lf 120956615032972) (lf 120956615032972)) (node (lf 1630279) (lf 82472902352918) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 999890386271584294) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522861) (lf 8191291214212866113584) (lf 3522861) (lf 3522861))) (node (node (lf 3288670245) (lf 126455917625396) (lf 3288670245) (lf 3288670245)) (node (lf 131956429430984) (lf 1022431475360464928) (lf 131956429430984) (lf 131956429430984)) (node (lf 1663147) (lf 101165002326036) (lf 1663147) (lf 1663147)) (node (lf 3318163) (lf 122059750096976) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3457387) (lf 1138823) (lf 1138823)) (node (lf 3959775267) (lf 9150611980239078457396) (lf 3959775267) (lf 3959775267)) (node (lf 48934106488855) (lf 124805710315558) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194343) (lf 693636810013884438) (lf 16175194343) (lf 16175194343))) (node (node (lf 3020038157) (lf 981883683739484212) (lf 3020038157) (lf 3020038157)) (node (lf 33538930286613) (lf 9298140900131284402234) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610379350219) (lf 1044959922884509788) (lf 122610379350219) (lf 122610379350219)) (node (lf 1135043461982748852) (lf 10335256602) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5972893719) (lf 981902375571374166) (lf 5972893719) (lf 5972893719)) (node (lf 68723570810925) (lf 8855446081551400173658) (lf 68723570810925) (lf 68723570810925)) (node (lf 12986944728738600517712) (lf 828744804338171926) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310257855) (lf 8117540260117842952228) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15100813465) (lf 119858310889516) (lf 15100813465) (lf 15100813465)) (node (lf 7047094345) (lf 2056334) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642341) (lf 12751847486) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309881) (lf 122058139484216) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1155205) (lf 3375481) (lf 1155205) (lf 1155205)) (node (lf 59927477723173) (lf 1144016568389681206) (lf 59927477723173) (lf 59927477723173)) (node (lf 122609976631447) (lf 11811971120) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507057660081) (lf 8560009908611962896406) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5436219409) (lf 1105974) (lf 5436219409) (lf 5436219409)) (node (lf 1098979476296319124) (lf 125358687682646) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1567320846489067610) (lf 6051198665889813790732) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 17114783959) (lf 8191147090228696973344) (lf 17114783959) (lf 17114783959))) (node (node (lf 14564139161) (lf 1117018059967332359) (lf 14564139161) (lf 14564139161)) (node (lf 17047216314) (lf 8486529217773582450784) (lf 17047216314) (lf 17047216314)) (node (lf 1013431976714698912) (lf 891797398144729114) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260681) (lf 7231979452087373643814) (lf 3260681) (lf 3260681))) (node (node (lf 55528894341157) (lf 9371954890327439704108) (lf 55528894341157) (lf 55528894341157)) (node (lf 6241787973) (lf 1022405086409916438) (lf 6241787973) (lf 6241787973)) (node (lf 132506789388489) (lf 1044957168870948958) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162439) (lf 14898937916) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598041) (lf 3408255) (lf 598041) (lf 598041)) (node (lf 4228259879) (lf 1026940568519524406) (lf 4228259879) (lf 4228259879)) (node (lf 66526426882073) (lf 1859644) (lf 66526426882073) (lf 66526426882073)) (node (lf 811059) (lf 999881586957058070) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 1026922978682372154) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136281) (lf 138553498501216) (lf 66524279136281) (lf 66524279136281)) (node (lf 8523620447) (lf 8191102043237306908684) (lf 8523620447) (lf 8523620447)) (node (lf 1121531563521933528) (lf 8117504229121800667168) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14832378011) (lf 1135043453861691399) (lf 14832378011) (lf 14832378011)) (node (lf 13624729795) (lf 1022405085738827788) (lf 13624729795) (lf 13624729795)) (node (lf 134706081112293) (lf 999887087736700960) (lf 134706081112293) (lf 134706081112293)) (node (lf 3522847) (lf 8117396151526836600880) (lf 3522847) (lf 3522847))) (node (node (lf 6912663591) (lf 102266661453876) (lf 6912663591) (lf 6912663591)) (node (lf 1712209) (lf 1022438072027676698) (lf 1712209) (lf 1712209)) (node (lf 1958125) (lf 8117306064141126238228) (lf 1958125) (lf 1958125)) (node (lf 3211609) (lf 8560262135479863541828) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1646745) (lf 1026915282100977708) (lf 1646745) (lf 1646745)) (node (lf 16174686377) (lf 119859250413626) (lf 16174686377) (lf 16174686377)) (node (lf 1117015867454570696) (lf 1022439174492110918) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1859763) (lf 6493974574551758274586) (lf 1859763) (lf 1859763))) (node (node (lf 810731505810817156) (lf 15301640199) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550665770) (lf 139654889193596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123160269373654) (lf 8117540246923703418892) (lf 123160269373654) (lf 123160269373654)) (node (lf 14020088513050675347548) (lf 8560081973902582349860) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6375612443) (lf 981879282806997036) (lf 6375612443) (lf 6375612443)) (node (lf 127008023060679) (lf 124805308334112) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777095) (lf 11812323376) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457327) (lf 122057602613296) (lf 3457327) (lf 3457327))) (node (node (lf 7046832169) (lf 139650057355316) (lf 7046832169) (lf 7046832169)) (node (lf 1080987069898621072) (lf 1044959918857977888) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8389533805) (lf 1044916484390223892) (lf 8389533805) (lf 8389533805)) (node (lf 3490145) (lf 120960775323736) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 9150620987438333214772) (lf 11611234443) (lf 11611234443)) (node (lf 103367511432038939215151126) (lf 1022438072832983078) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1974385) (lf 8117261029244364079126) (lf 1974385) (lf 1974385))) (node (node (lf 774698310208405636) (lf 1026919677798285319) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93091568025198314593337364) (lf 9371954898024021098554) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610245066907) (lf 15235530846) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121147479) (lf 8191291202118238208026) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825475609) (lf 1135024762768031830) (lf 3825475609) (lf 3825475609)) (node (lf 1564735) (lf 8855464095949909688410) (lf 1564735) (lf 1564735)) (node (lf 123710025212121) (lf 891795199121473558) (lf 123710025212121) (lf 123710025212121)) (node (lf 1148555360443547838) (lf 127554355527716) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 15100813465) (lf 131952938975276) (lf 15100813465) (lf 15100813465)) (node (lf 14564270279) (lf 1022413882368851988) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642281) (lf 13154500676) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473723) (lf 972881979022753852) (lf 3473723) (lf 3473723)))) (node (node (node (lf 188423) (lf 3473785) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 15301640246) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 135804653068439) (lf 1022424879901212728) (lf 135804653068439) (lf 135804653068439)) (node (lf 8892402629997261095088) (lf 90170020102166) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14026940559) (lf 126452897726518) (lf 14026940559) (lf 14026940559)) (node (lf 31339772796967) (lf 139652339056726) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980386013) (lf 81373255860236) (lf 16980386013) (lf 16980386013)) (node (lf 66528305946681) (lf 8191183119025716002848) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 50031738707987) (lf 1144039658604183652) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416589985) (lf 9298194964217533874272) (lf 12416589985) (lf 12416589985)) (node (lf 843875) (lf 999883789201817626) (lf 843875) (lf 843875)) (node (lf 3260685) (lf 104464745218086) (lf 3260685) (lf 3260685))) (node (node (lf 99517413499043) (lf 9372062976718496792620) (lf 99517413499043) (lf 99517413499043)) (node (lf 6241689613) (lf 1022418280549646358) (lf 6241689613) (lf 6241689613)) (node (lf 136905372803273) (lf 6789077440436839301140) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457357) (lf 114361960628286) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1187975) (lf 3539327) (lf 1187975) (lf 1187975)) (node (lf 166030416887846) (lf 1026943867054456886) (lf 166030416887846) (lf 166030416887846)) (node (lf 12691792317210438467608) (lf 1022435875420307518) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056437) (lf 104463671476246) (lf 2056437) (lf 2056437))) (node (node (lf 14161191059) (lf 1116994971095728186) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289616048152) (lf 136354743648356) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8523604059) (lf 8560081960708442816524) (lf 8523604059) (lf 8523604059)) (node (lf 1121531562716496056) (lf 8191327234213792120864) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805747853) (lf 810742494550982700) (lf 10805747853) (lf 10805747853)) (node (lf 1613893) (lf 124803965485068) (lf 1613893) (lf 1613893)) (node (lf 134705812644005) (lf 90169483427876) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195173) (lf 855780690384879664) (lf 3195173) (lf 3195173))) (node (node (lf 1035920284480454790) (lf 8855274923874838855732) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 663569) (lf 1022407286104293408) (lf 663569) (lf 663569)) (node (lf 1941675) (lf 7231871355800711905300) (lf 1941675) (lf 1941675)) (node (lf 3342681) (lf 127556503011396) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1812045835) (lf 1116987274514333740) (lf 1812045835) (lf 1812045835)) (node (lf 3691421747) (lf 131953878499386) (lf 3691421747) (lf 3691421747)) (node (lf 9150593986187843141784) (lf 1022435876628267088) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8389599349) (lf 7969714100451206758426) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838921751) (lf 16107217008) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124557991190806554) (lf 9298140915524447191126) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139652943790294) (lf 122055186694156) (lf 139652943790294) (lf 139652943790294)) (node (lf 114852565098911132447113276) (lf 7231952429390097743908) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4228079639) (lf 1135001672419295276) (lf 4228079639) (lf 4228079639)) (node (lf 8486466154191170060422) (lf 15234875452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805189808295) (lf 12349194296) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309873) (lf 972878680487854136) (lf 3309873) (lf 3309873))) (node (node (lf 12416524455) (lf 8265123228703135580212) (lf 12416524455) (lf 12416524455)) (node (lf 6107586627) (lf 124805576097828) (lf 6107586627) (lf 6107586627)) (node (lf 893029) (lf 8560172037099036901396) (lf 893029) (lf 893029)) (node (lf 3424613) (lf 127558113624156) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 155659) (lf 3424615) (lf 155659) (lf 155659)) (node (lf 12416589993) (lf 9371927873127721943092) (lf 12416589993) (lf 12416589993)) (node (lf 14698569923) (lf 1022431475628900388) (lf 14698569923) (lf 14698569923)) (node (lf 16175177957) (lf 8191327227616722354196) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403045515) (lf 98965106638900) (lf 10403045515) (lf 10403045515)) (node (lf 12148170899) (lf 8855401027962940342330) (lf 12148170899) (lf 12148170899)) (node (lf 52232909905947) (lf 15235416144) (lf 52232909905947) (lf 52232909905947)) (node (lf 7852564533) (lf 90170288537626) (lf 7852564533) (lf 7852564533))) (node (node (lf 963853893275631750) (lf 16912523388) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126004372998078618) (lf 8486529212276024311894) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690018385) (lf 936830095883632660) (lf 53332690018385) (lf 53332690018385)) (node (lf 2089087) (lf 855774093315112996) (lf 2089087) (lf 2089087))) (node (node (lf 1288081174635479062) (lf 8264979109117012951084) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 5436416071) (lf 124809066430552) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 1163324) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408183) (lf 7969930289725995352120) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597603) (lf 3506545) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 9372080995515052818484) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610110881991) (lf 124806381404208) (lf 122610110881991) (lf 122610110881991)) (node (lf 1657386792527724592) (lf 6789122477532624715798) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 9597698182) (lf 1135006071070359604) (lf 9597698182) (lf 9597698182)) (node (lf 99517816152213) (lf 9298239979323086733370) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224362949183415074970) (lf 720654015100354572) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 7986798679) (lf 8560289133987883630618) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393367) (lf 1080987064797626464) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 9298194960918998990938) (lf 8523341883) (lf 8523341883)) (node (lf 123710025113761) (lf 1044917586452348950) (lf 123710025113761) (lf 123710025113761)) (node (lf 3416479) (lf 96768163708966) (lf 3416479) (lf 3416479))) (node (node (lf 11476967587) (lf 8412697176895033917484) (lf 11476967587) (lf 11476967587)) (node (lf 14564335817) (lf 1022431474555158548) (lf 14564335817) (lf 14564335817)) (node (lf 128108608659657) (lf 990906276761010256) (lf 128108608659657) (lf 128108608659657)) (node (lf 3277117) (lf 13153894460) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 17046683702) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076770979996205891734) (lf 16845832248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958563) (lf 8117360108436166410262) (lf 958563) (lf 958563))) (node (node (lf 14027071633) (lf 139646432886789) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407855654) (lf 136354072559706) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825498701915) (lf 6789140486433576091660) (lf 69825498701915) (lf 69825498701915)) (node (lf 136905775456473) (lf 10737909792) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698111115) (lf 1135033558995271782) (lf 14698111115) (lf 14698111115)) (node (lf 104465954111648) (lf 9298276031209849946212) (lf 104465954111648) (lf 104465954111648)) (node (lf 1859747) (lf 828750301896310816) (lf 1859747) (lf 1859747)) (node (lf 3293461) (lf 114360350015526) (lf 3293461) (lf 3293461))) (node (node (lf 6641602578041397330052) (lf 981883680853508148) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1495254456089477132) (lf 1022439171270885398) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 9150634525732254580904) (lf 7674566191972782178324) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457359) (lf 122058542137406) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253509) (lf 810742499986800684) (lf 1253509) (lf 1253509)) (node (lf 7583703057) (lf 1135032458745249846) (lf 7583703057) (lf 7583703057)) (node (lf 123709622509769) (lf 1022431477776384068) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023651) (lf 114359276273686) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 14630821978) (lf 14161240211) (lf 14161240211)) (node (lf 136901614280857) (lf 138553901154406) (lf 136901614280857) (lf 136901614280857)) (node (lf 8523604055) (lf 9395732492) (lf 8523604055) (lf 8523604055)) (node (lf 1007707) (lf 122056528871456) (lf 1007707) (lf 1007707))) (node (node (lf 990879889287708812) (lf 8264952087519248678956) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1026930679425286276) (lf 15234859020) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003056068993060733092) (lf 891803995214495782) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375405) (lf 104465416306736) (lf 3375405) (lf 3375405))) (node (node (lf 3288670247) (lf 119858847760436) (lf 3288670247) (lf 3288670247)) (node (lf 7583965201) (lf 124805307662368) (lf 7583965201) (lf 7583965201)) (node (lf 1859787) (lf 7674674278363839266836) (lf 1859787) (lf 1859787)) (node (lf 3490139) (lf 118761215164496) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 368683) (lf 9371954894725486215220) (lf 368683) (lf 368683)) (node (lf 48934106587207) (lf 16845668388) (lf 48934106587207) (lf 48934106587207)) (node (lf 15906676909) (lf 127553281785876) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624369291) (lf 12080701492) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 8412697184591615311930) (lf 1482805) (lf 1482805)) (node (lf 12765696388745191374874) (lf 1044959922616074328) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16980549861) (lf 101165404979226) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910037) (lf 17046741118) (lf 1677910037) (lf 1677910037)) (node (lf 33539064504365) (lf 9298276023513268551766) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555800609) (lf 720658413281083414) (lf 53332555800609) (lf 53332555800609)) (node (lf 1720444884831944766) (lf 11006345252) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 6509830161) (lf 9297996777246626889772) (lf 6509830161) (lf 6509830161)) (node (lf 5973286981) (lf 127558583697512) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642343) (lf 990896381156360254) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211577) (lf 8191327247407931654200) (lf 3211577) (lf 3211577)))) (node (node (node (lf 172037) (lf 3473779) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 1026922976333217846) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441649815) (lf 1022435874480783408) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507191877809) (lf 7969714098252183502870) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957261) (lf 102263507337270) (lf 5435957261) (lf 5435957261)) (node (lf 134702322458773) (lf 9372080998813587701818) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725987057755) (lf 936826797214531596) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712130791) (lf 7674593220167616217120) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563877013) (lf 1080989263820882020) (lf 14563877013) (lf 14563877013)) (node (lf 8523341879) (lf 9298276025712291807322) (lf 8523341879) (lf 8523341879)) (node (lf 123709622460577) (lf 828747003361427482) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178761) (lf 882796790993616934) (lf 3178761) (lf 3178761))) (node (node (lf 8338730055520019054755) (lf 9298140892434703007788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504387) (lf 1044959918052671508) (lf 14698504387) (lf 14698504387)) (node (lf 132506789404841) (lf 14496677976) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195205) (lf 14496235580) (lf 3195205) (lf 3195205)))) (node (node (node (lf 335877) (lf 3539325) (lf 335877) (lf 335877)) (node (lf 1062946280693907596) (lf 1117010363385823286) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287348809) (lf 124809065988156) (lf 53332287348809) (lf 53332287348809)) (node (lf 974931) (lf 101165136543766) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 12483338298) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 126458870415456) (lf 1515577) (lf 1515577)) (node (lf 6510338135) (lf 747674507984289804) (lf 6510338135) (lf 6510338135)) (node (lf 136905641238713) (lf 107762877497376) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 981886983751221386) (lf 1144046255808168048) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13356277955) (lf 9298276037806919712880) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 936836692953399328) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293463) (lf 127554489745446) (lf 3293463) (lf 3293463))) (node (node (lf 8412526040113757855876) (lf 1116991671687888948) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 22415130704) (lf 1022405086678351898) (lf 22415130704) (lf 22415130704)) (node (lf 892971) (lf 7010501419716539875348) (lf 892971) (lf 892971)) (node (lf 3424599) (lf 8560226106682844512324) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1384593) (lf 11543085063) (lf 1384593) (lf 1384593)) (node (lf 11879686289) (lf 1144050653250650166) (lf 11879686289) (lf 11879686289)) (node (lf 136903762043033) (lf 1022431477910601798) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056403) (lf 8560289131788860375062) (lf 2056403) (lf 2056403))) (node (node (lf 1243022086067363844) (lf 15033491552) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1531963) (lf 139654083887216) (lf 1531963) (lf 1531963)) (node (lf 140202833862871) (lf 107761535320076) (lf 140202833862871) (lf 140202833862871)) (node (lf 2056411) (lf 7010510435711887654948) (lf 2056411) (lf 2056411))) (node (node (lf 120957017686156) (lf 837764092583657516) (lf 120957017686156) (lf 120957017686156)) (node (lf 6912925767) (lf 124804637245462) (lf 6912925767) (lf 6912925767)) (node (lf 13208400238713586335814) (lf 11141234726) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3359023) (lf 114361021104176) (lf 3359023) (lf 3359023))) (node (node (lf 3825541157) (lf 131953475846196) (lf 3825541157) (lf 3825541157)) (node (lf 123159329702032) (lf 1022435873407041568) (lf 123159329702032) (lf 123159329702032)) (node (lf 9224444023323630321834) (lf 855765297222090772) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375457) (lf 127557308317776) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3506539) (lf 1204359) (lf 1204359)) (node (lf 3959775243) (lf 9298185932829023305780) (lf 3959775243) (lf 3959775243)) (node (lf 47834326425623) (lf 1022424878693253158) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114734831) (lf 7010456384819777716246) (lf 17114734831) (lf 17114734831))) (node (node (lf 9887652990688889487364) (lf 1008905281503756340) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339638464533) (lf 8412724206189379584058) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610379350171) (lf 14764761180) (lf 122610379350171) (lf 122610379350171)) (node (lf 2023543) (lf 7969849208440028119066) (lf 2023543) (lf 2023543))) (node (node (lf 2214797333) (lf 1035945571099918422) (lf 2214797333) (lf 2214797333)) (node (lf 1423171021246464044) (lf 9298167939321234718810) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 12986944728738600452128) (lf 82472902033430) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 140203773386943) (lf 118758262374436) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1319057) (lf 123156845821996) (lf 1319057) (lf 1319057)) (node (lf 7047159881) (lf 1022399588717477908) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738633) (lf 891820487888912452) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359035) (lf 127555697705016) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1220741) (lf 3408249) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 14362001462) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 118211661586583) (lf 15235153968) (lf 118211661586583) (lf 118211661586583)) (node (lf 132506789224625) (lf 87970996813846) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9731956877) (lf 119855827861558) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 131955757547606) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103322218715) (lf 6493920523659648335884) (lf 139103322218715) (lf 139103322218715)) (node (lf 16577781975) (lf 96767761055776) (lf 16577781975) (lf 16577781975))) (node (node (lf 7969822190145161576596) (lf 1117018060974129252) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819308721) (lf 8855464099248444571744) (lf 12819308721) (lf 12819308721)) (node (lf 1013431976446263456) (lf 936833394418515994) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293449) (lf 7969849215037097885734) (lf 3293449) (lf 3293449))) (node (node (lf 88253503491431971867082756) (lf 9298185928430976794668) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436383245) (lf 1022407285433204758) (lf 5436383245) (lf 5436383245)) (node (lf 132506789388457) (lf 14899331166) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227975) (lf 15570108476) (lf 3227975) (lf 3227975)))) (node (node (node (lf 598057) (lf 3441023) (lf 598057) (lf 598057)) (node (lf 1360121175547920422) (lf 1117012562409111606) (lf 1360121175547920422) (lf 1360121175547920422)) (node (lf 66526963769417) (lf 2056252) (lf 66526963769417) (lf 66526963769417)) (node (lf 679987) (lf 10066821142) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 1035930177802911802) (lf 10134659219) (lf 10134659219)) (node (lf 11511025036863824265240) (lf 139653010145376) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6376087639) (lf 91268860657676) (lf 6376087639) (lf 6376087639)) (node (lf 1121531563521933496) (lf 8191291205416773091360) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10403094669) (lf 1144050653250650119) (lf 10403094669) (lf 10403094669)) (node (lf 14161600707) (lf 1022407284762116108) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132933) (lf 1044923084010487840) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211553) (lf 8191183127821809025072) (lf 3211553) (lf 3211553))) (node (node (lf 88859811120682653817520134) (lf 8043618184630142189620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 663625) (lf 1044959918455324698) (lf 663625) (lf 663625)) (node (lf 1941731) (lf 8560027921910960783380) (lf 1941731) (lf 1941731)) (node (lf 3227993) (lf 118760409858116) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1646761) (lf 1035922481221517356) (lf 1646761) (lf 1646761)) (node (lf 16174686353) (lf 123157785346106) (lf 16174686353) (lf 16174686353)) (node (lf 1008925627905540248) (lf 1044959921408114758) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1728691) (lf 720660606801412122) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 15301927012) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 8265123247394833252438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465621479638) (lf 118756651761676) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 14020088513050675347516) (lf 96768029491236) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228128791) (lf 1008900880973873196) (lf 4228128791) (lf 4228128791)) (node (lf 127008023044291) (lf 124805576769572) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 101164599705656) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506479) (lf 127555160834096) (lf 3506479) (lf 3506479))) (node (node (lf 7046897705) (lf 8265105214304626065460) (lf 7046897705) (lf 7046897705)) (node (lf 1080987069898621072) (lf 15235022880) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 925805) (lf 9932603412) (lf 925805) (lf 925805)) (node (lf 3514795) (lf 122060286967896) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3408241) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 9298194940028278063156) (lf 12550758563) (lf 12550758563)) (node (lf 103367511432038389123694614) (lf 1044959919260631078) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129454063665) (lf 8191048005539336503318) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 79174434898054) (lf 1026919680147488820) (lf 79174434898054) (lf 79174434898054)) (node (lf 93091568007182266614972436) (lf 8855464078357723643962) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610245001371) (lf 16846143582) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121147447) (lf 114359544709146) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972959257) (lf 1144031962157006934) (lf 5972959257) (lf 5972959257)) (node (lf 4228341815) (lf 9298185953719744233562) (lf 4228341815) (lf 4228341815)) (node (lf 123710025212113) (lf 936831195395260438) (lf 123710025212113) (lf 123710025212113)) (node (lf 1148555359906676926) (lf 6789194543922755797030) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15100813457) (lf 136350985551916) (lf 15100813457) (lf 15100813457)) (node (lf 15638012103) (lf 1022418280415428628) (lf 15638012103) (lf 15638012103)) (node (lf 108807751488355205487591464) (lf 990900779202871366) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3506491) (lf 999903577189630012) (lf 3506491) (lf 3506491)))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 15435874358) (lf 97318390292645) (lf 97318390292645)) (node (lf 135804116066455) (lf 1022431476971077688) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367919390896) (lf 747680005542428694) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805715085) (lf 131950321729590) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930791) (lf 123159932829786) (lf 34638441930791) (lf 34638441930791)) (node (lf 138553499295962) (lf 82472767504396) (lf 138553499295962) (lf 138553499295962)) (node (lf 66527500640313) (lf 101165807632416) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50031738707979) (lf 1144039658738401380) (lf 50031738707979) (lf 50031738707979)) (node (lf 104465954111648) (lf 9298240000213807661152) (lf 104465954111648) (lf 104465954111648)) (node (lf 811075) (lf 1044919785475604506) (lf 811075) (lf 811075)) (node (lf 3178773) (lf 108862791794726) (lf 3178773) (lf 3178773))) (node (node (lf 125906229436579) (lf 9372080991117006307372) (lf 125906229436579) (lf 125906229436579)) (node (lf 1495254456089575492) (lf 124804636573718) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 136905372803241) (lf 7010438369321756573716) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490125) (lf 8117540274411494113342) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1253511) (lf 9060139013) (lf 1253511) (lf 1253511)) (node (lf 1450033) (lf 1117015860944044086) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987498008) (lf 12751495230) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2007267) (lf 107762206408726) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 1135009369605242938) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 138553766936676) (lf 12416622761) (lf 12416622761)) (node (lf 778331) (lf 96766418878476) (lf 778331) (lf 778331)) (node (lf 1121530463204868280) (lf 118757993938976) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14832378005) (lf 6862999537914772619308) (lf 14832378005) (lf 14832378005)) (node (lf 6778560579) (lf 1022421578413490188) (lf 6778560579) (lf 6778560579)) (node (lf 128108474179749) (lf 936838891976654884) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227941) (lf 990888681219260464) (lf 3227941) (lf 3227941))) (node (node (lf 126455112851590) (lf 9150422829054728552500) (lf 126455112851590) (lf 126455112851590)) (node (lf 7584096337) (lf 1022408385615937568) (lf 7584096337) (lf 7584096337)) (node (lf 1958115) (lf 91269397528596) (lf 1958115) (lf 1958115)) (node (lf 3359067) (lf 118760544075846) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9597722763) (lf 1135001673023848492) (lf 9597722763) (lf 9597722763)) (node (lf 3959857203) (lf 136351925076026) (lf 3959857203) (lf 3959857203)) (node (lf 1117015867454455960) (lf 1022438075651555408) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121131109) (lf 8117288053041151606810) (lf 8121131109) (lf 8121131109))) (node (node (lf 84023517546404981246148614) (lf 16644087928) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911276715) (lf 9371927891819419615318) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 127552744914956) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 7674674287159932289060) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6375563287) (lf 1144008871808253996) (lf 6375563287) (lf 6375563287)) (node (lf 1035945575462789254) (lf 104463134908478) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9076870068535266394310) (lf 104463134605372) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375413) (lf 990893079265771576) (lf 3375413) (lf 3375413))) (node (node (lf 15637749927) (lf 8412697181293080428596) (lf 15637749927) (lf 15637749927)) (node (lf 6107586579) (lf 137999715631140) (lf 6107586579) (lf 6107586579)) (node (lf 7315693613) (lf 107762072190996) (lf 7315693613) (lf 7315693613)) (node (lf 3457381) (lf 127558247841886) (lf 3457381) (lf 3457381)))))))
set_option maxRecDepth 524288 in
private def p37426 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5c45e6515f91aa234c8a9515d8eba1cc28add02b0f0d1cd639a80eb10361d1284ec059213a1f62139c27300f11d7e419875ea2b324f449f8078a2af02f403c5155826a01e28a9c27704ea01e28a8c40106ae0de28a7d131094e17bc2048407043a0864014514d8dce0a0409d903909161e863d087ab0fd144be37686b30c321c6a386c6e906461c3286bc6ab225d0c16182871a8f9f20ec3e748118ba6188486b8810a2971fdc3e45149826a081c8a3c0c900f145163d587a0a2870f641e74815904a205410985d2a2831e2c89fc825101142e62e990b90f3942de3748323216d44f6374828110a30c8417a470b90a21e5c372870b0ca20bd289dd0551085130e1fd84c309111236374813b0992123289cc36f18f144de42387f0a26b052480d47c190a61f0285fc53d217d44ce3508708a263179c33984a6a25f03f4166512d86de15ba895c0bb01411c063048700a08f0e9403c430b8de2400c185900505120a2c87647038de21c0c3828663208d44a684e8058a0071bc42f6821f0442400a893c7590f2320cc3c848139026211c3e151258fb61e563f68794a2470fec20e5121833614ca88fc5790b8d0c163358304a23b20542e9511b8c2e1c6288cc4b70e06198425051178d6a1c62875c6f10cee0a2414590eb0951445637884a30cee0c32393c7271089444e1ed8626a1a71b9c30090d28e5b1cb442186f68fbf1b9c3fa87df221d442e88587ce8fbf1f7c384872d0c8a210c37a511190a61f7a887c6e70919427e30b871ea06303f472d470d8d4a1c323fac6e310aa1c9c81847298e521fd2720c059213e0b7223cc0df02150c26378830888eb11d403a847888930cac0ea8e40888711243348442a21b1b94352832d0e15442e41d8856a2131b9437a90cf220f1b94350870aa20b14f42b9510383fe07e42b151018a86151c0ed50ffa0261c22858c3c521621ee432990fd8e5a20442e950fb8ba6095c40988470ee143e637e90f78ba6210c4298810a1eb404c82e47e78e521f9a879c6f1061543c630084b109ba1b9487886f510861cb43ef8851208143c626e86e50c8a192438483f3091143be42387e0a1db0ec4875c3af005143a61ed83c487e70fcc3f0470f8dca0cc438750e78c22092a872d0c910ad438e2a285470051438642587bd904a1ef286fc62321bb2114423881ea1b7402440e50d98bf24314311876f21af214c40e50d58dca434e42a87270fc22144396884309621bd43248488a1a31b9438550878a82183c84350cfa15a21423bcc5d30ef2204a3ccc7990ef31c9c3b8825c8e571cac3bc50cd8ae2432e3b990c99076201a863c21304ad4316107826304ad430e2f285d5049543062f285e10609404680885d2a17f0dbc2b950bd8e22429c12b50bb8ba61f9485cc825102942de14082f4a16b084c14082fca16704a408147098dca1c22858c489078a1f7c42987b8a15f1f7c856c853108542ae3728711214e096a854c8250ee9429e3ba882510b1041605380a5003a01b408250a581ae03d2851c04703b1428616d8059213f1e4c84ec81b0e6915de023857703b50aee01c81f9034a072a158c2b10cc60aea06ec04703f6076206dc4010945014606e80db0cf1013e028804f00fa025a84dc2830609426633586770881425e21084290cf1425601b812d00f110e62bc839f0871424e2a1857b0bdd42460d281c8a1130124844508f86264082846c52307dd422e0fd81f9049542261aa8378a10f1bc410d85ee8873011c21c5085808e07f403c508383e60b5a000c009000207bc0db5081893e17ba83fc8410ef510e60ee802706f910ce21c84330cf141f6024839f00f141ee774861f1db141e619b8eb6a0ef150c37686b30cf141d60a882b8a0e7057415c507186720cf47b3475d90821d72835c04720d541b60fc906ca0df0ce479e506d808e06940ee506b83ba004403c5069808e07ec0ef47b5907e1ed23a8c2fd03121e644238750a0cf1b8c832848d05ee1f7c325872d10861bf2832c6e30f3e1ca43f3848ca0c71bac306868f0e01418637584bd0d121c0a82fc2e905d601e282ec6e50d4a0cbc388505b875201e22e6c5cd0dfa210c396879710520bd42e886588b9b17342e7865905ea20b441d879aa0b301b423b50578d6211b4220505590a61e5a829c6e505021a9417e902d0e15414620a83caa09f40dc28a43f38e4e21521f6c3ed00e20fca826c3d90789400680084a8a0973e6467283b71f35406e378901aa093184412750238a761a1c2ff9022a08f1774182504585060ae2821c5410ac1410637287090c9e122281fc2e3056940f634486eb09761c0a81dc3a30da940e609d82fca06f40243f750358d1240ce3758702a0631f84246502f8d0a180c18a86f6a0531b9438750218dca40a4396884320421e6439388550e1d408617b864b204140b642a902b908e1e62814c6e50f2e214417b86510e19409e13f82f4a04b1bac3805023836a154a810c2f90b9e1bda80fc6f10609407637287e10e4e2154384501b84360c2280cc13b0426122c32b82fca02f1b9438688550e4e1f8430290150ca6122280ac6e5041e1c2c809c5d310aa40464238812a01f19f430086f6a01b0d3c1cc868b06cd402e373813b05f140264298850a00f1ca442d5005894e19dc1855003894e400620384090051170e265836f079517062e080770b85) (ReplayFast.packedGroup 6 0x7648b9833322fa1a9418e86e30bf61a0c0ed8789114207547768809104a212c37b4809841e14ec01a803b0eea202412b8571045e15346694789807206d477681d511f115ce29d87f90efe154414d8589059e1b5a0edc6830bf61a9418e91730dc600e4432887703aa3bb437b827d0a76212c4248825107620243c485730ae20b1c1b685890a9a0a5c0ed51838d0617ec8c0c6e30ded45fe01c803522f2016c0068065013e22ec4428869062a35760da8d5ca2fb016c034801103b200e4455893d119222044a4831522f706d40ea8eeca2e7150c8b9517984e2086c12651778d5a201a71dcef91c760b0c7765175853608dc3c1c7830ed720943b54d359e1e37dc14b8f80912b00dc01c868d208922464508889001e003402d801300d613b42778895029e0df4448813b06de34d237cc6e30df1409e1099026a2e716ac357891ca2e3097c12b516f836a3c3a8b6c5ab215b185431d470b8dee42b43854f999f323e828b5c8250f8d3e662a68f98a2d313643845167806e00d4007800d02de059424b814e8e5b1cb43cb5165884619e249dc037007224ea428c6e9042621428b1c27104a5245601a80391229458601b80392199457e01b803920891ffe14d86e18ffe20943c140a3806e00e437090f9014616ac4a28589007619b449c853b0d0e230c35481d50ae2200c42987f90bfa15428aec1d51de11da63fe883b0ed11b8601b80390dc243e645390cd85c60ac2370c03b0cda24e40da86e110fd42c62b8894b05e941ae2f2863e9bfb42a43ce4dfb8d520754866825a8edf214c3b740a3814600e460680a3007619b449c8c6b1bbb15346504c9f83ca307a48ac21b04a1201e30b871a83b700dc01d8ddd1bf615b46fe40a39186076c32d805b002201a405189151289028e34688a7007619b449c806500d2019c035856b20d6003402d8039193e18ec138887f0146201a64fc06500d2019c035856b20d600d4006805b00721794051880710fe09c41264807836a201a48ec6150b01076e27981db12b61ab430b86d70c760cdc38d41db83b613442718929123a31b635884690da9076e0ed86e184e21b820edc05b002201a443f81db128a1abc48ac61503b216020edc00d00b60194051801100d215ac0ed88c30d42083c372803500720cb40ea8807217a08b41178cce900f07546ad466d8a8219b2370c0350072094a338c80710761f12336c68b0b661582279c4f3006a00e433686710bd6245431b824d0dc124ee17182b68dc3241c2fe853b0dde1b84378868312752da641287fe922b13cc01a803b122924ee467886d11ce0c4c10884b121f124566448c6d076e2da2399c8330e66016243ac05922ba06da332c7fd107621222f0c12700f113ce48a8c9f0bc218fc49d86ef0dda199432e827722a6417c36c846f08e613ca41fc8bd10ea1b623a5c83f0e9541fe2398078923f44fc3f24875826221d2415c8471056196248ac6710cda24ec48f86650cba245436c8c9f20bd1cd639a8058994711940758c9b8faa1d064208740923f24ec33880c307d6247a39cc73920fe09a2614c311130d2e364b68311132111961c78464923f152448f8b689707016404b89470e612dc63ac8190923f1bbc1b584bf18da0ef464d49158a921bbc48a80c307d60dac25f8c9b18da0ef45b449158b7e30a4239852308d22f6c83e804500862dc40218b83171a106437786ed123e137448a4c299852327e0218b9498531bbc376807908de13ce2798c9f0dda30a463dc4c509ba135c5824c298dde1bb46148b1915ef138c57b4c298dde1bb42688c0f89962bfa5ffcac9095a2b525edc47316930fac03c4b1f94660c9c53849db90761e224dbc4bf02dd2626343882d907620b432c47d790661f5a4b4c8d91666135c588494ba27e1e724a3c8410e71236626e84e315f922f60998875818a01e2336c671127619b433285e10cba18ec31c86d717b6081c0648875117a01e484280490b0225a44a3487590ea22f601c803b1946303c2a68c6c90f30c4c188886490eb032432e86650dae081c5ed86ed0cda17843788079210a0064024858105c609c419b887512d223644a588a3117a21e40da831106463c1a4b4cca3184615b463d4671927619b433285e10cba458433885b30c7618e42b086d70ac6081c064803b00f2006443ac20705c609c40e34671927617843388875040e16fc31d493b8cca178432e85bd0c7223561d386d490eb19c48b0893b10ea1bc462b827711a924ee33891610bd61784378863f1276315c46a80c3049e0b8c4b4898913b525a6188896891ab0b8c46a905f11a60c4444d48d591aa0c4444f493b87aa1bbc37686e10bd61bc45a48b1f154624e449d807905c6030c1f58a17049e2ce44db81cf098e12b43028211061e2ffc858822f18512ece06380788ce34584332865d0dae16fc2de867090eb24e449d91528ce3311c62b88750ce20c3c1888295136e458c5d948758bc21bc446a88d322be459403c46718ce217ac2f0865d12d20ad401b8875127601e48a991658c7e031c1a44875862600dc8b1887500f2454c0cb8348a2c717ac138834902ba093a4b4c89f142e226c189807922a625a404d824ea2c319c433286f10cba2f6c2d98c5705d61b646238133025e0ad45d98295142e276c1a4831304e225a25edc6650cba1b5409a86d693130c544c44bcd97b6)) (q (ReplayFast.packedGroup 6 0x211c3fd473790a61cda1a6c85306991ede42988028f0b214c3c2400b9036002a3d8c81b0f611d8640d87608e7b206c39e472390661c8a3a1c8330e851eae41987b68f1b1eac3c6476d8f561db23aac7ab0ea91efe3fb87be8ea71fdc3a9480f904a208a3fec83b10711e0641d87808f6720ec3fe47a98f521eca3eec7a90fb91fb63f6880e8efb1fb43be47658fda1d923b1c7ed0ec51ebe42087ae8f4721043d14659906219623d6c82f0cb11cde41486588ba720642e94731902e174a1a6c7ad0699016639b80588e5f1cc402c47258e5e0162005c72500151c8e391800a8fc3211c3f0849085eb1ba417a42fd8dd20bf217bc6e905ed0bee37482fa8deb1b8c37a46fd8dc61bf237dc6e30df5403e371900e8e231b9438844918dce1242244c6e70911122e373848a891f1b9c24745518a7615422a9c53b0aa5334e0248cd28f2f15143cb50b3808a42ca8bbc6ed22ed201e376880692771a3449d512b808644aa48ec543123913ce37584f2a2a301248a8509f8dda427a380c6eb0e01446e376911aa22f1bb488b457783f615da8bec1f92145440e2a09102a14b00dc85250e78436439a23cc04508f1036e37780daa1371bc484d509183f2424221cc1ff0871077602381dc83c3011c0f0437d80920df21c0c04907010dee024837a86f301241bc437f80920dfa38ec6ed0e391c6e376871a8e3f1bb438f47198dda1c62390c6ed0e41077e02381de839300e40e444a58dde1292251c6ef09450c36378830c89531bbc25444a18dde1282253c6ef094d06be2a381ae86b715141ad40a78086029a2c3c5430b0d041e0228106821701140854109808a0422052c0430149028602180a0813b00d404e40f5806e03d2081c0450205158e2a085628acf15042b345858a8616122c1c5430b0516062a185808aff150c2bf41c78072071a0e7c039039d072e01c81ca839b00e40e6436580760d921b4c03b06d10d9e01d836686d700ec1b543078de20c1a817c6e3205d15962a085648ad315042b447058dd61c1237fc6eb0dfd32a60218ca892931b8c4a448af8dc622ba396c0390e5919b6303866ca2631bbc8985101808e4402806c03b201945e618991789027204c2e951798276419480550bf8d4e42fa8aec231045a33323e3c8250f8e0f4a89bc4511b5d4476412911c813f35d46dc861f1b55022e04f8089011617ba858cf4f0c3e3d1a83fc4511cd140ee2f48221043e19e4803c403080a00a279acec71f56144c7d74ddb8bd2376a651c11b0066328a6edc5e70122438a6adc025003a0eca682c16f02d2020404e47c98dca0f3c38890070f9132a605e8ca899a70d541bd4cd18cbe199c36a4ca9811602824a4c6e70dd22a5249ec4e920ba429c12e48f98d1616cc36a48e1860617ba46bc5ff036a08da457c6e70dca2cca44ac0490885218635087108ac31a2c81d85608dbf134436f48458d62111433086d88dbf137458b46dd8dba196c36f48098f1214e23bac4050ee91e5e1ce83a306b51e26238907e8eff04a409386d88eeb11bc223472d80c200640e5470ba0121fe2015c0370072433401541db90d20c7c43541d98a7a1aa43bf40a390ee21a4435853d0d52075410990b0805713cc05181db007619b4385802b22ee076444d8889115617ec130c683042609820ecc4f3005645dc05181db0e1600ec336868503b2180c39688d3127a083c130c32704c11cb627980a303b61c2c01581d909e645dc396832506622382396c039036a3c4a37bd137108907660ed86f7064a1dd2015c0a309e6076c38586e300b60044034831d005607648b9872d1112228410982810f2e0bd2396c05b00d2004427980a303b61c2c01581d922e60c74371803b0cda1cb43c488d31256083c813879783aa1e623c4c4f30146076c385802b0e5a06d429d80110c061a1402d806903b20c74371820f0f12409c3cb88530ff21d9c4218553047a0ef437e4789836a45cc01c915d11ad1dfe0ea85708eeb00d401c916310d51c2e01a803922c621e4444831510d500ae0ed877500562212130c6e30e1500ae301831d0dc600ec336802b0d761a1445788bb10c2084c13f90270a7606d43cb88530ff21d9c3bf85510aa608dc14d82a103ea0e44130811921411dd601a80390e5a458c432472d863a1bde0ed80350072458c34286e3007619b44358873204e17ec39644258cc2109436c41db912a016c034801103b245cc01c803522f200ec33681db22ee1dd437b8789062a22ac450832d03aa3bbc1198cd08f1300dc01c888110ca21dc19681d51dde0a646ed46f780b601a400881d9006a00e401d880911f21a9437b889b1142083c196853b03aa3cd47778cd10a9a08bc2b890cb04ad1bde02d80690022076437b878912551bde0da832d0ded23e601c88ab127a45ec4a44809910221dc3c4c32d03aa3cb23bac039006a45e445d888510d217ec0da820f062a1dd411b805b00d200440ec80390dee095477847758dc61db43d5884f205d1bde01c8f1283b7016c034801103b245cc01c803522f200ec3368065001a027c8bf81db0dee0c5445081d51ab608cc65446f7801a019402d809f006e00e4432887703aa3bc414c8d0483b700ec33680690022016c01c803522f207648b9831d0dc6076c44d88731256083c0ea902f109620943ba825c83b700ec33680690022016c01c803522f2) (q (ReplayFast.packedGroup 6 0x497c94e9263095649a2931c6e70fd24514931848124be12f4240925f253a1f948b5914315314a761999221a43e4884812529b8d3620b294cc69120494a5e192821310494a5619282130fd2451441252938b9e1bf2948c1c505714a3e141903b21354a360ea8f2aa51748c457643f387e6443a944c72b0ba548c69188ac4a3531a4c8d450cf8dea433c388528785c64a1619a8342a50700e401b82b0a50340ec8795231948248c493fc32f0d4a434c388527d88d249aa93dc69320854946342860324a149e66db91ad1d5148c65778a4124f212ac9185279a4be49de19990c18e3a1c7c33590c0a4eb1ab438e527380fe00a2938c6030de948c63718a7d027648c2937c6af0b0d479634591e4a4db1abc933525fa4be2b12935c6b124cd497e92f8aeca4d3443c09d8a7ca4bf19648788aeea46b0e1c1b8522d84360d0c1a2901f05d6446433191d696170db41e94659897e148428e84ab148213bc32c8b2b161a03f435583fb09121f8c4ed87cf083e0db41b78b4b0d6644bc30c8587063a0ccc0e88aa705020b3232cc65915892a9635692668cb312ac91484890fca1f8c3f490a9228a1f3c4ed92290dc612ac520925f154a2c2c91d8658954b1b8c3569267154a49a407e86ab083e0db4916912f0c32161c18e9234a45b0a049165269950e498e09d8816954b1b8c552868524c5497e3e78a4106660d14897825f24be49a4931909b041a4982934c6e304fa1a1441685d124c30cac12c46598cb229f2585c6ab0d3e2c2a552d25f0cb22a1c9308aa48e9718043a552678d1a0b8c36c52658bca426a931d25f13f2286c930c0fd06de107a92fc6a90d562c2292ec1230205496e14190f2a4b307142b152578fce216c82e52558d6e1602929c6a903aa07648a0d141058d494618a86fca49f14f4354882ca49b1bc4358868d05c60a0c81d82b502b243ca925c283060d1fd63fa8710a49303f4228841ca48f088418452458b121602921c20f21f949061088313227948fe3fe86c48cb304ec14086589cb305c40b98e58a47b042c23c80e1060d48ee33e8aeaa4730a0486b523780ee01cc23f523583a2435a919c1d51e7948c640b922f8f42443a916c27d13b91966429848b0ba2196281fc68d207d48ae2f6824ea4530fec55b512381fa1aac891522782520422912c3fb0426214a911c1fd03bd48862ea85dd0609487e32d866321821c6a90ec21f203d486e03683f6a4330a0c15a5217824a040a90ac7410e5d484e0e292118c1e15a2907c06d08fd483619991fea417086c80f5209850619e2903c7e710b61c4280ec6992039481642a87270de9480e2fd86830de9480604480a6a3ff086c84d51fd837a092a8fdc4b90a6547e61a98364a3ef1acc30c8718a03b407424451f585c61b5a885d10b083947ce37a8843222212228f8c5890da947be2c4836d0afd47b610d91eb829243ca8f1c3dd079d440e2bf85850baa440c8f151e9a19e46028f3c1490615479635785a50daa1b5c22682e908360db42bf85850baa478e85181a50ac50bde13f831105ed47861a78378a3bf12cc8cb83d92312213217bd18122760bda8eec6190d660e748edc3ab0afd47660cc8538a3af11c42d886d4a3ab05c472e51d382b6032a8e3d1c70f8547460ff90a2a39f213437a51cda1de12228e5c19b0a6d4726306868f0dfd20d63db8834a38f1c9c8cb51c585c61b728e1cedf1da2105471b45618b7215828e0c2cf056519663f38658a34f18348d351bf8d12453c1d586d8a37b1c9c41b51bb81be46e60938102a36f082c2e251b58cfe163436151b3843643ca405c80b22960f4a8d8c41b0f9e1f8a8d7c74b221d46b604380a6a3573ba476f86bf1d7d46a60e282b2a00b40147ff50af9cba10547e1474ba15e1bf2392c0ff0e961c928d3c68f208542d6358807308de1b7485a86d8a34b021c89551a3810e02828d0c6ad0e31130e25684c2a33f12b4244519b8d1e18348cd519d84fe0bf28cdc4bb0dfd466633e91978966465630086f48b870f642e151938cfa464630084b1230e42bc37a518f817a02928c6d16b0fc9462e213847ca3131ca428a518787f612c42445185a2d60f3a8bfcd5902ee34a28bcc1f32141458e10081cea29f1a2436b514d84121712896d16b22854466137826b00f144260128102a1b3037c081477d80b21df413450d58c0212cc8844405888611042028102a17b13ac20084a0a16b1a2c2e2508d8bf61bf283cc21305f9414e10485c8a0731f143e7841aa04f02ec0525019841e44727efcf4b0ada3f7a802cf950d7e3fda2b9c34f06f9076e34385728147076c05150018dde453a6fdc6e521791d46374875097b70c9480c45cd8dc6173249ec21122f1022e021808a90c30fa45ed485386424532423c26321b12106377900090770cac49e45618a82158241cc53d1bf520ce353912c90631bbc88c43058dda0c12417c5f521a920a63789004904b1ba481c48238646414a3bac6e510c104060808774884b19a4212481b8dd2409a40cc60b22c5130e37384c2820b01140824817863e42d2401c3a721191fee19c907885f31ba417c454f8a76153a2b7c53d0add06e601881b8837700c40dd41b7806206da1b1c03306c5025e016809681ff00f407f40ed805e03b20ebc03f03ad03be01780ee81d700bc075437180820dc22b8c53d0ae11eee42387ba8fef) (ReplayFast.packedGroup 6 0x13fc28485071ab236ac2bec0c707dd0abe2b980411b4610e42178daf086e00fc6b790a5055e0ab434686931ac235f42bd8d9d0afa36e40ff911e8afb1afc2a689348af70d3c1b345738082368c21c842f1b5e10ec6db840d007e35bc1ba839f07360e648368db91b5636746b085070a9a0016002804b009a11741b187b10fb110e621c8075021110e62b98daf0082368c01f8d6f087236e42bd8107024e35f436e857c8af710dc0208da3004a008c1be857b113a1a4c1b38d9d120223d435f854d1afa0aac6b0489d807e35bc99b8d7d0afb1afc480457b8082368c01f8d6f0af6196c346900d0d164f4c6ce93dd1ac115ce0208da3007e35bc21c8db9086e04a41ce810708f6035c346900d0da21a2c6858d9d1afa0aec6b082970a9a227221bc03f1ade01046d18b95172610dc094842f073a041c012933f0afa0df221fd33f020510de01f8d6f0082368c5ca8b930ae610dc21f8679267e06b49ec81dd00e6040a9ecc0411b4610ec6db8b93172a10fc99f8daf007e35bc2bc93d923ee36e49f086bf237235f29f0c4e912ad15ce01f8d6f0082368c2b9857d17262e549efd33f021515ce01f8d6f0082368c2b98d9d20da10e46b085671b724f762a688f4a7b707f40ee53d98af215f436a50a5824642929ebc1a5038d4f560fd82090b094f4e0e582bb040a160290ec28924394f462c391d10afd4f3e2b48205208505360a69246a6b719fc9ad53a98d5a4ea29e6c0c701920d129e5c0b923454f2631a862f0bdd43ae33b90ea908317b410f8221108148fe91f8856a78f0ccc84f53c58a6e06740cf93c10b7a4f0e320833d0db94f0682f80790b7e1b729dfc2710c754ef635290d0a777080c0e753b98d6e4a3a9dbc0230395498e32081b124c54ed62fd858d23814ece30492988e97461c258874aa7634ec436e847108e6190e8a986418c86175432053b187d6148c1f4905f0db920ce29e8832a75f1a2438053ad85a23e429d5c67709261274801830ca7530ccc38d51bd8dea46f4360518587be17d425786f5230a212a8e7c7e70bea473a9d3c4f10e414e960938108a7471edc42153a190964e7e4078620a73b0ccc93a539b889a1112875c4a9076243aa9ccc401088145a63519168a72f12741854b718e662dc29cac60f049d4e4e2ca86c0a723451442e90d0a71f13ac06d538d850e014415c538b8d864e263fe8820a70f168c30a8638a70b185c88b5383a5ba43429c0c4ed0e314dfe10281cea6fb0e941b5537b874a0d9a9bcc5a50db54dde1ae83bea6eb0fb47f553738c961914324867b13b61f3c164841d059e113436c53718bee4dbe1f28620a6db084417a536b8b124da612f8622a6cf1a642ca934d21a14d9610285c4a383216442b8b690ffa154436181b123814d8e33582b2a6a34d4442c5361838a183c125535f8fee207a973d2e710ad4d762ca855126b21b0a9adc5950a9d4d663fb8836a5572da49555357a01243429aac28701e20ad29a9c253049e06f410e8028a6a3203c311534f8d0a0c448c050dba1b61c2292cc60f24b14a3e378928ea69b436c310480d83b20754406878d05994d1e9a390b2a697265c4ca84af13414d262df802b00f14d1e07080e3268b1b343638678a6870a5c0db5341820e4cfe07180e10cf149be2e2926f0b954cf6144821f21e54cee07682d726731e543a35337824e07f41765335815600b401e80cf0e6918ae318862b0bdd4cce15480f4a663181c2e3532f8a5218fa996c6930ad14cae30c8720a653144c7fb53278b9201cc23e532581920fda991c06d08f93f7e7ef8ff8a643030c1fa531f873e0dfa98ec99f08a2264a3d4c7a90e914c6e099847ca633187c7ff50df8bea437a98bc38b0e654c562ed85ed04954c4e16f833ea6231a4437f530f83de00c401e811322514c361b5836508ee11ec00d85bb0f114bae05b92eaa617157c1b3530981ca19e2983c1a903954c162948476a607157c2e5530181da001c04b52ff885e041a97ec6d305d94bee39d8096a5f3034407552f788760de297ac74101d54bce3b18746a5e301fc05b80a0a5df434481682f4a5db08040e550dfa1be1bd23fac4af098e1fd2823c03b208d4bae03f809ca5d3100422252e78ffa1b0a80ec4d920394b96343867f13e14b8e1fd8ac89ba300bc01980311ba1306e6388c1b0ada323a2d0c0590fda1682970c66b0cee111296fc21304b115ce1cc8572a5bb1ff442b52db834606da918c2430391196691884b90cb22b42896c6a5219d40de81490370a2d196632c8a4120ba44b442c46598cb22bba96cc1d510754b5e10d92af25ab198c87952d3824a042292fc0b901491d3607687410e9948c692f8659246212f427c5231a4622caa14ec78105394b463488283204a17748794659a53a196424b92caa59f1f043dc52cd8cfa1be2965c33325930c1c184866b0bca1c6a963c73d0e894b0e89492c2a58b1a6438852c38fb21182960cab708a22baa95fc6010df54af606f8106a57709f416452b9841e096295bc85b20514ad616792b381fa0b22951c213201549a634c90cea4bf497c9519268a5631f9c42d92a0a55f184481252a3897a4a8a956c20d21e54aae0d88550a5530eac2e552a7836a1a1c2a852a5a0562092951c48109f14a861949028a53f1944388528b8622206a934c4812515497e92f8a40a4c716242a8525f8902)))) (q (q (ReplayFast.packedGroup 6 0xe6c97b5231840248c2350c6a10ae104063588100a99b07ec0ee48178dd2205a2bdc3990af54cae359932aa4271a4c90953918736334a279c5d909e545f60d2917ca12300e484850b786464e4485b54cb84220c8c17a54c98d664f42883c53d2026441aa63c1791af5481690293bca9170a1ca4554c5a3d24ef2853d0a704b1530e26f83ce8df3451442786f8a9831ab488d54bfa87a15faa5ec21b060b0ccc18254b9a972180456a54b98bfa52e456654bb8f420beaa5cc68f0e0217dc56854b78b9e4bbaa5ac3ab08fd52ce0ec8acea2ab081c8aa436786ce008404e54b18402071a22fc3a90c6e116e10485ca80ab116c02a845ea95f0e9c23d54ad87360dfaa55d1530b9152a603b8071048648c400f809ca94f1adc2c254a5807a0454399527b838e49ec0e441b9834606e2a51c68b0ac55286319824504f1527e05e91a2a93b0484399549b852e03baa4cc61d07e1525e01d80c300f2006c1b354958266031c82354938d62112aa48c0c30139416e104905aa91f023c04685eea91b0324104863704f10fde06383f6a9170a140145489818605baa43c027039152160a58028a907180425883be976704945d9515b85020b348ad82f4a9031ad440352098de24822a3fc1450282438aa3ec0bb011551ee86e8626a8f3198433486d8884b110c3588425088151de2a285430ce6199c220947587360deaa39c4e509be2bfaa38c20304914c8e0389322a8df40cc344869113e151b625284a7080213eaa35c283207d51a62d586dca8cf15142a08366a8c7518c0c240e381c64af42535465880213c425054638ea6216aa30c3df1b55517e2fa934ea8bb084c411545b8c2a15faa2cc43b020d515e89487d908c551563038562a613039c984545380660e348945451873a01e259bcb3715c5513e36586d100a1513606f8164a89718741f65445804a5112a24c3a90c1e18c42e55447874a0d92a0ec52b026611fa129c3ab2839092612485dd04a551162178378a83b04cca0e52f58046428a3eac46125ea1f5297ec13525f9510e1cd8378a88304d436983ab08f550fe1cf8378a87b0d3c1cc8364a8770e8c23b5439841601e2a1bc0b9014150d62d986070c7550ce1ce8378a8631d5c0c8542f81ae041aa16c3a70a5e11f298bc041262d50ae007801700f10aae006801500f10a8e15582a30cf14c064a39300a6734ce40775429874e15f2a13c35106cd509615181ca854b03d415282ad0cf1508e08b92f88107020c04285eea84310aca0f530b874a4c2a9ebc1f927ad1cd60178734a83f04a495e541d806a02fc03c541b8cfa46025ffd41b17fe12cc55f541b89622ffaa0cc0c3010a0272a0bc0d1052e03b2a0ac06d00ea0fba981c07300ea15e42e44765874a4c0a02cc0590f2a0b5a0ebc03f071615b402c876503ad504e039807706ce009407a5411804e072a64dc0d1086b046c0758c9b08b9038e21a80e3020d503e06f90b2a81b0dfc1c080710042028282cc07120b1502e0f281a30375502610582030ac547861cc91e0a0b7032482d540783ba501600f80a0a8070ea41f84c3980660e3c8944805882a2f223fbc5510fee20125fdc5e928052e6e5cd8bfb18720a645cf540384a24bb412754019732046c5f753ff8cbe40929fec58f15b14fb614a811901d94f962a193e50b2a320e2c68ae298d315042a18a15942228542c78a1298cf319c634838d1905327e9f68c9f18154fee14c92da9753047c08b8ba8a7f317a42a18547211607729fbc74501d54fd601c803504a14fce89486bf0f260b729f8c0ab27df01f404b52ed8a82151c9764a23816a2e1250eca2314392e6e9f78ba105262e6a9f7c295052e2ff29f6c1f103d62fe2633c3950722319a43ac1a310e92eb65d6872ea7d702ac0598b62a66f1ccc397873b26031d049804bad8e8203ba5d2cba5175930ce1548c3c96f300fc5bc4c11982230cc0f38c1e982307d40f58c10991b0e7499b4bf3991a2fbc5f9850717d932366468c7d0a123202646c5130a1632325d3c135073a11fa5d2cba707922e929f4c0d119454f9e88e879d05f54d9e2f99366a7cb15042a18aeb27c72b742c58ae49447162c5114c3f9426163450d4c3d8a82151c63a4b3b966e2cd42ca8b3a966f16342c78b3696b730fc61e83b716b52fa62a68be8a7c3010401e8bc0a7bb02c43be53d98cce19cc2a1854506f6111a892cca119221afc6224bf1a7b22fc48928beea7b34f64289851119154f6663f850f18f94f4e2a08547040a072a3f6c7ed00b14cde2a18545084e0df297fcc91190e144c5fb426d84da082c31d525985862ed2892c50d17d9447e2a0854300c601842e2509d81860fba46ac6670cbe0ea446a500d873a1b5263ac20303952bde3838c7b15ed2f1e63a8c8d082a2f1a49ac5410a86240603a80730b8922761d486372649218e0a38143005115ce34c90d08ab71a4c92c4005807a00146944439a13a117221bc2db224a1182157c1ad0519013609492fe80970e7423d4005886e01046d18439085e36bc2b980051b3a40342bd86930ab622746dc4005855e342c2b980411b4610e42178daf087636dc2068437007e35bc431804b111a01340028549057635842a682971b7235f43679336809b011428485071ab236ac09280c700f242140fc8d7d052e3582025cdb7081a000c025804d051e03b43a487dd08ba) (q (ReplayFast.packedGroup 6 0x1b860da92a70dc20a82977c32704264bbab02c26326a10a461488550ac0743f43fc56018c121c12affd0550ff157f609d95fbaac21242afcc85520564db2afbc5a30c7557d627a871cabe709c41a255f18bca093aaf7c6072085541ea829507094157b60a383b1095157ae2748708abd3182c12754b7a96e47a2af3c603219d57962228ba70895578e2ca8b348df30c4437c55e181a24ceaaefc313134957760b4816f0102053aaedc32529b157669788164abaf098c12c52a3864a4a8a59fc3db167d5196a3285e3105557567d78fb70d7e3e02ae9c5e32b9d282e1ed8a0aaba313c49c25447aa76511aae6d0330cc2198cae655cf880213c425455cd829212ec87995cb8bda129aae4c039006e0ae29d3c6b5274d571e3358720a97f1854a5f55c58d6e4a0287dc53d03aa43eaa5fc5a3297e410a2e8c6e920561742ae1d0090ae5570676f8e6902e23a82adfc5f523d14d5e9ab8842ab7b13a426f8b188df31be440d55bb874611faadcc39f088556de330844aab6b1114221840306f556ce0a4924aab631ad4278871c905713c488b45d18ba220aaad7c3a106d54f46a9993d0ab5b18642bf55ab87460daa3f9c80f0fe518a612f8628aa7700ec01c8568a88f54eca2355a98172022a9bbc58926ed569e12481630561569609680f4ab471ef41df55a1829205aa94dc53d2535567e143959d8bce19e2a2bc39728ad0a1e1428286ab37522c33c45d18ba2195417a559980ea0fc2acbc3950e6556562ac8612a5671aac95955938d5e15fa12dc03f04b55646331866b0db5563e02380490b0d563630083c4ab170524a7e558983aa4312ac3c13929f915c62c7869b0ae156163078564ab07163c34d86c2ab030f6c1df557f8a7617dc88e557d87620ebca458029037a0acaabdc53d223955e62008678a8131a4c909855b038a4a448d49409074a092404d9094aaef01d403985caaaeb17cc2ca8620aae70f6c310535fa6b64d7c31043cd86da0f32a92c5812a4a161aab8c257219615c2ab7c79d2adb42a440782570c460744922556b8b12156a0d7c285035d55a630c86b30b01559e106911caacb036407a55639bfa0962ab0c6e90fc61fa441691450ba20bf2aafc3a306c9202e1b7880b106506be10c81aeaabb0d4caa9555ba5e205aaa95d52b029d556601c80350491555e0a780d902dd55560e88580a88f4cb4a238562aaa7484ca23855aaaa300940a7554fa612053a948c69325215536060809caa97055c1284e259d6a39d40bf8e24aa93181488e554782ae0aa41244d859a2e05e46c254c79a8e531c68a483583aa20d2875c58f0c452d3e2c788389083210487590f2968b2d3c5a2858d169555162ca8b4caa87203c313535d8be64d72aa0d1b9020603cc15a553f8d5e1602a9ec16f01823412a9dc1bf00514dde9bb9042aa730d441b2553782de54d609780f4aa6701241bb8028aa6301dc23d51db88f6012c8ed47b78f6e2072a97c129020d0d661ac840aa22b44542f684a4aa5b4264859844a906b1a6c2c78571106a1b0a11dc5f9047554ae010840aaa532104875830ca79f15a49e781c6aa4f44fc88244d9a2d20fec26c91cda39a2152955c5950cfe17cc9a8857304be2164955824aaa4b0e7c2e5552384e25486305863eaa3f084c140951d83aa0b1c12b951ba1521e2aa8ccf13046633aa9b1c65b26c547f610c91fcaa2f0c84523551596d2203c2a8822d0c45544e2c48622aa234e94694550fa35a029c044c08921e5048e9d2810902460ad2a86c6990d4a290a876c5fb0d061542143c677050e43b4254550b89725426a828863094612942049507876200a2a82c407075e1282a81c02900925322a80c02706ae53220d7c1bd035d53fe2a188fb21c553f614191b2a9f717cc2ca8b69101e4d6c1da8620a9f353e433b84a0a62b0ac498a824902ae129aa7cc4a50942198420382b3037a218a89ed181227644f2944d28904b153de305821b049553d62ca94f3a5ce15caa78c609100e196c81253e78dd24f9aa77c20b0b954d462f985730b2a4d42a76c6090c222672a75c6ad0e3545060ea914129d316340ec508b8436182c84554e78972479aa72c6870b2a5352a31c4e928c61c428d7c4b1235d538e38290330baa196c38d54e1896e13b4418c7050bb620c29c5d38b0c45535e2ca94de8fef17cc2c587f729ad537e19694d525ba15caa6ec76d109d47a68f490d096930fa45a454db89c22b12a6cd34f22764a2aa6bc58b03b14db613f830f26d94ff62ca93fca9ab0b4434f86c2a9570824a554437824210da9a4c5bd26914c361d1930ca5031bc494051078dca441a902c5f5240953162fa94c48fab046c3ea41d783d6075a152c12d05494fe62eb93f8a677046499d480b89be202a81dc6f120752f6e3748bdaa16f1a9485b533582224cd2993c3ab264d2036354880ca30b134c8c2539789264e5a85ac0752169532e14094caa9931864a6454a184125282a4dc1192935525e1d09496976701145d95471840e51c2a0bc119282d4fee0f293fa84db182c136534383de4d0a32cc4c10cb1534e26a905ca3af1abc8eb525789c2495a8dac69b236953462699142869b14fc1a6542d826650b2a12c203284950be091942e8ecb08143b252fd84164bf2a67c52f28514b6e0f292daa6b717cc9ad4bfb8bae2fea999c12d26654e1e3039386a5ef) (ReplayFast.packedGroup 6 0x268429f89f30bee0f6c9b386212ad62b7a29fc4b9064615cc42b87fd13b621648b589a70d3e0a04168868105921b14a2e8139271e2aec1ed84e320a112d64d38ac90972066c191870d0ae6216437482112a2a208c09c816b012617e440787bd2a920f6c29f8621078a0f0c2cd84b506c61ec43f552b58c024472942c2cf05be0b84b394c5f81fa3462386c9a706461a7c35d8c5f0e1a2bb491d93568e1b317cab39285134e0c8c34f870d254b19f49ab470d86461c1c14082ef13421c3413888572bee276c57381d5058e0b3cb3e528598be0c8c14082110e1a4a9442a4c5faace269c191869f18be2b5456896a524920c444cb89e921a2156c42c85890b4644fca594c5f934e1a7c62f8aed158a5a9492484b9062226744f7855b2426554c1d291f9075e084cb064c5f83361c1c1778c5f2c1e19f4b37966d10ae276c0cd83230e0e1a7c14082ef132a5a5c94292b51325583e0cd89a70e0e0bbcb3789a098bf0c8c38382ef2c1e0cd462f470d89c21c329abc4b126ad559e191869f2ace14ec2fe90d12d6f53d442c566d86461a7c868556785de559c3838adb159a59d44cc5567a492269c56f853b2c1d492618996a4934f269c92483232d7e15ca924d0632491545633f83230ae6215481588590bf25452924c323249215cc42b87fd0d3e17dcab3819b097a40cc382867b0d221844b3685952d6e5b1eafc89eaa493418c4d39249098e1c34b5fc85521de5aa6256848ca9eb1ba440a524986461aec92494f526ee53b438284bd15a2265cb54961ea9eb53d425e8ad12d7b4ecc4f454f5ac0227bca6ac69120654dde33f828105a206d49b6830f2c821e6a924cacd2d722b6a4d3d249134e5354a7a91c90956183434783230ae6216440787bd26ed53d619183e526ce2b02a6ad24929aa1a3c3808ac4a9ab53d4b5e867f24920c8c34f8281158a53b438092990cb6279c168962310ae276c3fe82c729aa46d40e88589123a2b0ab5ed4f5042214ec191869f0dd24344b5dd54910b153d69248ac0934f5aec92483230d3e53d483189a6a9eb19fc9a894f5157e097c167967a934f2c4c25e87052066184434889a72bf227fab5dd249157e2b14b5cc4bd2c014dde2fb83e526ee1882988c68129a949268cd84bb2d720c8cb6385732ace216442b87cf2d9204e498885db0be2184425384a52d7a0fe420084c12d7e5aec34f924915694c4609c857310b245ac25d931101b613048a156c9864615cc42a902b102d5b1eb1096b915a2135438696c590b25b0e8b594d0a62315cc42b87fd0d3e4c4437f96c30cf60b44a7286c508a22ad2ab3c3230ae6215481588590dd22b34a5c95670cfe5456a8a94caaacf15cc42c8acd2972265c29d86112ace4aaa9c9c67f27255b0eb5189eaad83134481456bf842242dab5ed6a313315aee33f9514ad731a7c25b90631062580438290330982176c30886610d221c34b06885704221ff44ce96b7933253944b056b5ad4213748e656b381fa2bf2b58c67f0bfa1542b57c4e124af495c88756ad85c22d22b55c61125315aa638382ef066920c625b8830ad4f0e5c39956a58d3e19f4b4d519f898e467ab51c3e526cd5a8626e8710ad3f138c388569d825e059ab4dc281064652dab4cc06701e654f2b4bc4eb06461c1c34f84b90a664a1422682cf27074e0c362569585da019c096953cad0f5a2c09a8532ad0b066c27584b92d0e5a12b49c5db0bc618eab48c06f00da0bb2b47c19b06855a360cd8344ad1714cca578534ad1308fc12285eead0f032429a568589d612e40cd85330a6a119c1f85683855205bab40c19b2cff0cd41a25673ace61b0ab3ec335068159ee0cd8348acf303741a4567781b254d2b3ac19b2cdd59ce2c48b490c8159c62d686b70c2a0dd42bf566f866a57cab36c57310b2203ca798623059e097c1a4566b81e604da95cc26325714e5610d9394acd313a46c852bb85a24aeaae9d5d31055511e3038693288d211e2c781d5108d599e10996528473083c1318238accb0a0417e566389c21c22ae6c4bb2b9959861688d7cacbf05c47595635802e58d2b2ec13b2ac2123ab2dc0e102155966305863aacaf0ea484e5653aca60bd2b07d60f2219595618992412ca744ec37e55f78c2a57dab28c4bb2c9f1844382564d84220bf43ce964ba152575ab24c6610bb6129ab23c1392c8b558c40b55a78b12161298ad5a72629590e8a28816a6bf16549af55558c321accaaa55158b2a5452b20c781053558fe73481051b5d58f6a998586ac7712ec8f356398bea1bd2b1bc3a107e958d602f80f4ac230cac29e9610ac67052427a5631840e4252b17c06d04f1052e145814b060d58b618a8d86853b0a74424562b88fe111ab14c27129ed589e821943d2205589625d94e2ac470c8c86855f9abf215cab06c3230502128425384c102725834388562189765802b0fc609253209c41a2834102620bb4136c203218609b2b0ec3db0f9147be31091ef0795549e32d87008fa3549c3e8561b865e28b2949d02b0e4e4a4c17a494b902e252c0ec52d9841e4b62afbc6072bed58660cb961787520fbab07d60f10b135960ea8d64ac2b463c6ca5613842643f2b08c1d50ef14d5e30093570de9583e37482112a91583681682fca197432c12e560b83aa15c2ab0c321050204ecab056098d321c22b03c5430b8232823b4c76911ad))) (q (ReplayFast.packedGroup 6 0x107a9b7c4b9033614d2478d36f11e21a34563969b2d6e54343468a7f0b261a4457888ff1206434442a8727240612ac8f356b7ad3623c434685930d222bc42fd853b14865adc9de569b866223c2ad3c5c11ffd423e194908ea9ef1c243528a6ca6df23c4346869121e22bc2855c58b10714146108831322792f6e07e875091e323c4585c6910d1a2bc2478c8f10d1a2c2c563868d15d6164c2fd853b17b613042698ad311fe240c82894e714fd414647f89030dc60c9410990110ef21dc40e892b920a2267a5edc68d17b612ccb688ad2a11703241f84bdb8d1a2bac1ed8593079e5bbc3e14b0b8d1a2bac25883db09be164c2fd86e30a761a3433194c30f8643bc8159011221e2f6c106813921e629fa56cc4db230d23c63468af2905f59ec15190c28b271a34349859315b91a86352969a8b275c1c349936f15c228f4886885921520bcc53c832d0cc613a42c98adb257226648f6882f1581164e349936f15c213a43318a3d05e629e4a87910d10b61d4c42c913f22d61a7c32d85930d4223c40e888f59616161a478c4e9147a0cb46b7883b215645f4107825f29ee2662350ca3d15b2075496c8d6f1332422c0ef45938c3a13a41798a79065a1a7c47888f50bca18548798ad90272075496c86a128c6062485585910b2603e49ee536fae0a4dba1e8d14b07a14dbe3498a79042628f418f971d15b65c1c2fa865b0cf65c7cb688acd09a60f7cb9086f5109642a48b5913f101e09741e8960b26de07441b695a715b15c862598accae3f1a4cb838a790cf628f4b8e8adb0bea0a045609297228a213cb8c571d8cb61a4cb838a3d0d3e1a3433d88070c2e446c18e833314f20a04b8e8ac1105613b455a8475159a03f4228963eae3b130494b95fd0f3e0fec3f38ab509de2b34b8dc4af09195c6625886f4ae2f444482a8bdaaa4b0e7c10285caa3e718048f941c1a2fa0704a9257158c6617bab89c15106915c460ea832b1e791c86199909b0bca1c82b87c61727015c3625491ad1b715b46330865b09da5b449c0570b86521c429d1c69b0bea163c8de45718bea15c49d186f4ae134634a6157078d261a4456f57058666487a973c69925ce58229fec7610f4d320e56d8c8315d54f8e9fe93e2968f163c2c58b468fdb1a2c3f651498b6619023f6c6170d5a45222cfc7ed0b3d5c0e27791170baa269ab80c39d06f95b0eb61884aadff1ac436d56fd84e257a28a4c6070b6650d447c85610c72452436b46f78dee145aaa7d48f2a9d5bee0c9819706724d2436b56f9810e053ab7bc4e920515bd69788d86a8730ea4a1c56f389761c12b78d0592d915bbe3939202addb46b46d5500188d24002b75c1fb0356428a43ac1e510e95ba608481030d624cfab73c6890dfd5b9622891deadc703d40b25641a4a20c540da964110915b8609c925aa323136c8c856df87f6135c24456dda1da199490156db819e1cd2b03c5412c0d5a7e351969ea54f17fc9535425835250929dac6832769470633f91c0acdf0b7cb3756d9895a0f123f5c58d0fd646d23ffc5ff254e06d43ff56d7842642e442856d5869209c468256d3869218fc16f96acada312e42f184a0ad9f5344b66d14b0f3d5b2e35b86150c7618e42bf827706ea0fbab64c3a707dd5afe4d385d52066196c38c56a58e3a1c7c32d85d520495a5e1099563251556b635995acace7084cab18850acdf0814158566d82720592b2fd65f1c8509b6138826caa6354c41765655861e26faa5dc0752975588e30b9522ac1f08041a4560d8b1e16345095575897a472217ec281064205c417e460d8c1a54eaab5c1791cd9559e3019654aaa7168c2b2520f80e2483aaa4c4d323bd4e262f9859527264e249b7551587ca3faaa5dc06d07e1517689d8850a70b0844a5d536b83aa432ca7453678a76084c2fe9361902653429acc8210c414d5e90193a329d110fe37686b50cf2112c84c8129087d469e1ae8589234d21461408850a54b12f4a6a524989de4e12881c21305e941460d7950aa0870f7caba50018a6e1ad4221839b2b69269e25e87048fd74d64b58470d957e114455845a987be189a25ac26307870f942fb862686a70e841b242f38d3e588c42c916b29a20bca1a8c4c7095e433a179c9a706461c342b988550e4e0bcc1a8945f15a90d4617989a715aa0d441799249132d0d464d382f315aa0c8c386867d0ae60bcc1a887eb240a12ac2fa8859101e0d4c09c8abf11de23b44f48acd0c1e440c2f285ed20010d4e191870d050215cc17987eb0bea21548158859101e0bf410689e922062b321a8c69f06464a92179c2f302765172179c19b06461c3425a867d240a12ac1e1905128ba04e40b58169013619f419194c505e6481425585f50d3e410c2ad92132aa603cc00d835106a6411cb0685a9220e2b0a821c67d064604e490284ab0bea15cc42a8727269e1a7c4f3938f20862792881c55b26d64d82828c4b50cfa1c3419192050ae62164a2e94fb0cfa0c8c09c920509561a7c560938f156a410e271961c878712d433e870d0646481425585f50ae62154393934f249253140cd8961132a517409c82f302d64e3c049899309c61fac4cc8693064615cc42c880f22d61ef434f957307b6441c2c483cb0786266c1b6835d2206410c33485db2c191fae33e92050ae614fea7d8858896b269c191870d0ae621644078ac9096a) (q (ReplayFast.packedGroup 6 0x14ec26084ed201e2b14890c53b23b62074ae5500f827620543ce87e516172c2c94b4fd795864dac51c46918d222914348853f15020a0418f87d10d3e084c7eb83d70b2619ec32d936b15ce18648fb9381098213bc5648abb25c657f27ebc6910a7e2a042c98ad509a6204e37482130a7617f440991429617195c248459982924b2a2a7c0fd1a5114feb8283d7ad5a14fc3488af50fa219ec33096b107ae20dc3939195201e12c4565819b250a197454183dd8626268a1ebc5930a9e210c29f83d7157a5ac43488af50bf614ec33083dc8a9f1f4433d8fd70a7e0f5c55e869d0d821134b5896ad1226243c3488af5232a12ac585819b0a7209c4b4c43dda2222b64b0943d7ad6213fc2c9853f0d222bd42fd8fd70fa20a3c33d840d07ae2ba434d91b50d82048422683dd2406212c5b4854f06c211743ed879526ae16621eec4ab09622b2c275912087af5ab4b58853f07ae3f5c3e8867b148e1a7c36182cf0a7e291c489890f1fae1a4c346866306560f7419a950f1b5636e41f483eb08be16bc1a4819d00f10f76b0a8fbc87af14fc20696b109fe24444868fd70fa219ec1eb83dd2e4a1b04361812108720b4c52357258a7e1f4434f8a46ad6314fc56b83d90b2619ec29f869115ea2b5c8cb884b0f7a12cc2fd904d0b2614fc3488af51fae19ec56b919710962da43e896b12e525cb47b28093036208ccb92572d8a7e2b5c3e88fd70b2619ec29f869115ea465c4258b692d625ab4349868d2e5a117c13889a304663edab96c5930a7e1a4457a8fd70cf6465c4258b690fa25ac4b56809303623eac119881913455ca604987d11fae164c33d853f0d222bd456b919710962da4b5881b104be5ca2b56c5930a7e1a4457a85fb1fae19ec57796ad15ae5cae8cb83e527415ca611797258492268ab56c53f0d222bd43e88aef0b2617ec29d867b0cc2572c40f881d0e4e4654258961395964a1454191db8dd2584a85ec2b1034e088a7ebc7d10b26165429f8aef0a7e164cb928fd7096217ec371853b2406212c421911109be443c09c813b150653f4b954fd78b261f442c6853f15d23f5c29f8acb0a7e243c32d86150b1224740e8958f0b265c942fd86e30a7642f431c863b07d2097c138915313460b8410785d30e56095c18e968ea17b14fc48785890d1a196c30585db0c2a563c48e84b9217a476cb3d864103fa5ab27ebc7d12e4a14fc56b919910961a4c32d86150b1215fc2bd891d0b261a34b948abd08ea11447eb854d1e2e42449dfc60b277d5ca630a85fb0dc6162429d83752e52182cb95d01913455ca631c97230c755c9e85182df2cf15c9629f869115e95c8e06483eeae3b02846d9569984ea5a645a456ef866644ba2ccc59905ad5b861969204ad774024886453f89d214fab5bc4e1157d48d691a8a76ab971654ab954e989c2139c5585393847a02b411b45998b3207bc87652dfa9f613628edc19b0c2a09d4b4c8b4923b614e296ec3370c814a1625c81492b96496a87fc44d07aa14e2867c11d0322449c16b482f84be4b7a29fc67b0b261f4434c882f0a7e43fc17985fb0652433c38888590fa2164ca7d8a40a1ff14fc3e892dd05e64e4c87f87d1246b0bcc51d50ff833619744b8453f8fa220bc2c9853f246a43fc53e52358bf658242ca885910aa2da4407872726b618841da9202a1ff14fc41792dd14ee4e4c4c087d10b2617ec34c867b0cba067caf580a510b22da46db852724c52c2e942967a905f14fc3488a810d221f443d5c2f3148914fe87f86910f56164c3e88b0b0a7e2bb496e882f15a914fe29f9608a1ff164c34887ab134217fc3e886990dca14ec87f4b0b8f561f4434c870910aa43bc585869113420cc42c9853b0fa21a642ff901496171a44a7e8139221e052456447ab96161eac33191ed0fa21a643d591ff063a1c4442c87d10b261a445ff84b1033653ec32e8ac48f571f442c985fb05de4b7434c86e50a760a3c33d9393132e1c3c198885910aa47a489f90ef12e253a4b5b8995062e1e943d5916b223a48d410696e0a46b530c24883d307f60ff491a56b790da21c4a7356638dca43fe10790fea727164c372853b0e1e083cb5d52ddad8a1c3a585c7d10d32164c33d85fb0662433a52fc6992c124b749c948f189aa1c3a3e8cb0b0fa223c42c98a5f0e1e2154393929f8966480a52fc8f109aa1f42478c68d2d6e2bca3e8c68d2d6e2bcc34687d12dde443452f47d1adde23c43e8882f833619723e8c68d133e1f44563868d2a1a598a3e8c593161617ec29d868d105e5c7453f8211066213a43e8465d8d261a34330865f0cba196c30582712ab20d2415182df05c24a7c8618b4907d218ecac785c6ae43454cb3d5707841e4042931c27124c64a7ab77c68d15a62c2c2c988550e4e460c90197070d1a2b1c417c8f10d1a23fc4818b0b0cc2197c32e865b29ce066c53f8313133e09c441796eeae3b240c47f94e6ad6f5adc3468ad32e3a164c585971f8bf61b8c29d936184264d82b8ec8f10cb65a6c3468a7eae0f12c458556d38c165b4ab77c60b120623fcb69c2712da55ade478865b2d36196c478861727021a3456388f124921a3455c867b0d1a23c432d911b0982201c18e83fb14fe290c09d82810d5657eab4dc333100d4a7e30590c30c7d3e667cc8f068e9b033c087874c8fa31b9488e879d10b24a7c17a441f8fa2) (ReplayFast.packedGroup 6 0x321a57bcc9318e610645e2441389a22bda208cbc72f7610442098bc0af7731c420c8bc2af73011406f913aaf6f4974223437d873a0df2bdac6670ce65ece0228049088d5ec62eb865f0dfd2cee59d8ad2a4e7010c9394b3b8a82150c59d56d18a861514b68513b8a8e151401a913aaf5f01f40568096af5b082c369974aaf5700fc0f5872e8013002404b57a98cea197c15a92ecaf4f0e0c6038c66aefb08cc96d575d8bbe175cbbe975d0c755e962c6858b15d55e8e5ba817116dd5e8631190dd26d55e7e1628bbca693177c2eb863f018e4d22ba8c6670a82150c32f97510dad496692c8be4acab0844b294b8d971a2abcb2a8a26af3b2ee45e4856d1781496692c8bdea7ff175c9ff579b8a865e2c2a1854703c23082bccc1d5182d5e5e5f58bdf0ada2fd2bcad795194131962a1854727b53016632854d18095e56610856d18f15e4e6508c6b0a9a3032bc8cbb127d22f625e8d3e917a15dbe2f486752edd5e3e18f89e2af1b29c44e9831114695e2e57481d5148d20fe10586670a82150c32f91b7107e5e1211ec76d047957fe95395ff26d95e261d58c06af0f082cba54c078412569a601c5410a8e5d4a5abcc0716ae0edc6014b8d971a0c5418989e2af0b177c2eb863e98972d7462583b718995e0e2a0854506d15e06bb28b40aeff07ec880577d8a86151c13a81dcaef7199c32f86d8aef318dc1a442738a82151c01c820104e607221bec5430a8a10bc1be4c1797f2153460b5777892e13e2bbac6bf21415dce817934f13215dc6574858d15e55dbea3f90f297d32fa45ee576d895a2ccabb5c29726755da633a865f05695d9e01881ef16e15d9625884b316315d5e2a385452ead2d866378c65076e2d82bb1c27f06220a6abb0c5d70cbe058437f575f981a30dc1178b66aebb07fc880575b8a82150cbacc07100de17124dac3e513695d5e4319130a8cf0e8ca3357558c3e30daba9c20103911e0e13f8687042206d446b878305355d4636c83ab22995d3e14a82971e195d361d383f4ae970ea4ad357498bba179431d528f855a5724947574795de2bcc2ca8ae0ae8b13bc38e5743874e2d2423f5157874e455aba0d18315815cfe7718feb0a163feab9ecee31fea144c7f5573b8c1e1694a5157398a22143c7f348338992443a2e1c5c30ce220ca9c0c6ad270140761fd901ca743180433e858f27424652b9bc5bd0b7e01e29d1c67d27455cd6358847eae671ad42009728ae63017c031847eae5f017c031847aae0f1864359958eab2716acac954458c065c1a026c39d288a0132b96c1fd21455ca60228049089554b6335952cae4b0ca4384902d20f1518e1989462a4bb035c92e545180925142b15c1032c55546e26484d51661097686b951b04b92f6e1408bda923f247c85f5643ac861fa20dfc1bd037d441e1088605220d5c861038278a5ab184410d92d50dfd5c7e2589194ae1b13946d05239864248e2b82c4ed2a15491e05091a3248d5b969698346ada30e6c1be56bb84fe1a14b2956b18c964602ae7c0fd22b5566e15686ef0bce0ec4acd559d8dde5674254559f855a1bbc20084f10d6a567cae756ad861e51bab4cc0fd1cad58563019050ac27137c887500b842609646fe900aab9714ec2fd90f72305124632984908b9b194c323864d0caa1732ad3c5430a82171aabcc60109620f12a92c09b0491449e8938190a9975aec42154098626532a9dcc32327794dae2fa9180a6cf192c17d47318a7617f439853578b0e16041aa943ea50b0c7c42881d51bfa095a931c2050391481e144821f0619480e3278710a3b740248b443058c2e0c1289dc0810051403e903910e981f1bbcabc48f5855a0a0cae493b890eb31ec60741bf837e42443bcc5872a4a1602348d13b22051a3630794088b2700fc43a453f8dd24a121ebd6df14e50ab63bc868d055a1a4429f859307ae2b4453e84af2406210c3e8d11109190f5e3bc82ad0b261a442fd86e30a7e0f5c29d867b0cb6446c26087d1201e29da3e8c4c10bf61b8c25792031096210c888910f22d62da429d813b2032530c4c083d524c51de62c983d70a7e1a44346877911ea476c53e861710561f428edc5930d225c7c3bc48f58dc64d9c53a47d18a7e134c3e886910cf65b94539477987ae0ab43468ad10c2e14fc53b85930d2217ec37187d10a76196c10988070e320c7451d84c126d62b3c3bc901103a21f0c47a51b58e4e3f5e5ff92028d1b164c3e886910d1a17ec8904751a40606c44258b6921d91a3634887d10b26165415685fb0a7e19ecb958a768cbb0fec09d8490855b0f5c32d868d22361304403831d24925c3c348853f0fa2164c33d91b514ea23ac4738a391562084c34f828101fa3f5c3a88139033619744ca83132ace456c25581d102d2247415680f30b5a5c828dac3d70cb61a3488d84c12492164c34885fb0dc614fc29d900f14e6066c32e898120321f948c3468d87ae14fc3e885930cb61a3418e83250e3a44bc53e84ef09da29ec2ca869394e6202c53a468d8cb60f5c29f87d10b261a4c3468661236a29f42ca91db14ea13b49c091f70bc61704b8651db8d221f4429f91b514fa164c2ca83d70d261a3426f91db09de464e8c98a72a3b747dcad351b587ae164c34885fb0dc61f4429d8213236a47dc8ed8fd7250b137c80751dbada20f5a8dac3d70b261a442fd86e30fa2))))) (q (q (q (ReplayFast.packedGroup 6 0xe401d860f242615a42b288a70cf61624a6f88c2a4b31a0402d94d711852c1e131955910fd23c601c803b2a76159c2f895128ecf1d9c583803511e249641178ce6a4b32c1c3b38a6991e200e478748f1806a00e48ae47678ece29a447893af276647a6033806921c341141768ce0a08b00dc01c8293052a3762670c03700723c1414c8dec94d323c49d98b07041e2214494d10d065a429a478c05b006e00e447888a711e70ab4158904511860b8c46f82f312a523c602d8b07041e0cc4479819b1252429c4784925895a467c327901691e7016c5838767061e237c198820f006e00d40b28149124a138485390288ecf2c1c107861d00b64384479876719c224e492c8a69128943de13f92ee94d3016c4a98699114e230c534832d04fa54723b3c05b11e643844538b07041e1b942ff876691e7438458380390c1a3c3c47981b5111543869d98b07041e016c8af88c3216e237a60bc67f0072305c779854d0d852c1e01a8039103221b2043c293010d23b634492ae91cf162486f405b80b643c447390e111d9016e02d88f10bea00e401d885910aa203c39383e5232e4a7c310867b160d0986259951480b7016c47e423d862a180429d81b504c2408c11e90f724a108f61de823d0ba50986300960280b7180401d92e900b64d9c130866d111623fc43683150d3247a419688b284c34ba4436805b11e6083c30086e50a76098418a901110aa44344424261841e1b94ae5405ba5d2016c8af886d11e60984467405b80b6003c0068013288d4d9e342888aa5d300d401c8818a5431854ac952598c0e4962866c0370072433443c5273855a411292cc0390076554a8d7c03b0cda45cc495515f855a457a870c037006a066c25c816e9c0f1a2c2b34e03a01213549504dcb9b96380c2898e06a0e70ab48fa4f5390fe18344394efd8c125b9a5c3c03900762e1a6fad2510cca408a6f4c1d122e5338601d89390cda2532618c03d2db530ae35785ab0da921de43d917310ed306e3038564944712f45114c17806a00e401d8efd19c208bc7a94a23806e00d45114c0589621362392c03d0e492fa60da96dc979f163c49549898a76262237dc5f50df52f2613f813b270a12325e1c13b0422180c18984c920ca4d9c8d74bbd8c0246ba5ddcd5502fe343a5ccc51d0e312e1e3459210970300dc01a816496fb04746f44b7b8d6a4ba25bbc23310c92dbe469860d11bd2dae45d860d11852c1e2c4856711e52ad62fd860310e529a646188a705a2254a511c19b02dd235e30196548ecf14ec87e876711ad1da625e90328d1f4a9c18787688c1b1a3c30646db897a593a043c2971be9014e5c986730cea021c0298bb502ba054c0748a6516dd10de35f8436812b0bcc4ea4053810e014c5c9815d17ed014e0438b9300a6054c9788b7480a7021c5c986730cea03a45328a690ce619d40748053010e19cc2f38161094e5d8453285410a8e2dac5c4809524622dec511852f17fd0256532816117122df4bb086750cbe41cc5834053810e179c33986750a82151c32f80532462025436d8ab502c25d8483984a716d62e245be8b0796ee0a644f384b113e52ad65c98a69af462f3a36dcb9302a62dd204ac087015219cc33a8a65234603a2029c6730cbe021c0498b930cea175c0298be317de2e6405a80cf16ea2fb4be28a6527b22fac0748143082a056c37f86da80a7021c2f386730cea05840a99761094e03a45328053170e105404a405380a602565bd8b812f7a288a029c673010e024c029866706da111c04a8b6b019e2e1c05a86da94cb00d42a3854524e51b6e0298541156a10d43ea8abb156212b42fe867f0dea4384ac64095985e2e7461880cf086a2aec2578ab0810f17a42eb8b67015a5f24be393d92da2021c6158bbb185e105412780951325021ebe397c927b25b445c980a918d60d742a085431926021cbbf833d176a2dd45f78bf52f2e2fac20a8b0717d2468c6198164810f5f1c64997c927b25b445c980a90cce150c32f86db2efe021c5348a6517862f245de979d183529a6333865f0db649645f24a65aefe199c649865f0db64f64b688c17224a15042a18a6514d2293c6028804a4b3150c5f78bf52f2e306e35f8a68982f5ea4bbf86671926197c36d93d92da2150c8928a69149e306c20a8411182e2e02043d77f24b2021c5e582c31841021ebbf833b010d4f66333867327b2111abe3d7c716cd5f265b380af190e533cbe457cb8bbe175cb9b863aaf932e4c5fb57c7815e321abded6d127b30e6c9ec53eb873a0dea60bc043006e199c339852702be0fbcbab83a72f792e4e5c980ab16a6463c9f54b93a5e22e4a602cc6b06ba30142b68c16af8b150c2a2947499270ea464957c3870e44a2be0c38b225103be077874128615efe2a08547182248c464f57bd888e13d2bcfcc65183144060688734991f15042a185950b1e24b2634c11f02222f0a60cc041007e30625e2cbc518e5310608e8c409877078c8808c9e900b323c4028c76810f304cbcf8c3a80ff01fc043816c943b150c6348a1d2f4a165450d4a1d8a86287463457bb8bbe15042eb85430b82301c31f535f8be64d7abc1c6670bbe0cec38d42618bfe0c4c1305755819e0b0c99d56db821e5b6a649c5410a86324aa4ec3892939324e31b914c98d75e0c6354bc5991610545e24bc78c3a17125e0cca12eaa) (ReplayFast.packedGroup 6 0x21e243fd41b00550a364368823001a45841464879801a24ec33582e3055a188c2c486d6851b00ac189801100d2428c43c881f10fe220418f8851228a213c8c0867d051a24ca440c8bb0c0e22fa43fc00d055a016c033806500d201ac30e82630c4623c42c49159126655a446e4879805640ac3938851230219f446048238056003401c803b0be24cb455a428d807200ec00682ad0ace162499686070056192c33e910315d61e742d2913f117e07644a041dda2be0032015c28d120d004e146802a801f1a141889666801b208c0ee800f051a21e44a6868510fe0f644938881063a003427784ed12324644491400d80ca01ac00783f1104600340508035002600ec995837b11e60edc65883c91959220643c800f10fe0a344a6860103ba536446d8823001a01940508333006a00ec6c483b7195521fe00781dd00ca01ac1f8800d014200dc43f8d070532360243fc00f00ca01ac1f8800d014200e46af487980ca01ac00783f1001a028401c83db1abe00dc70281dd05323eaa435c6852c711d9e2fa95da87eb1aa4a8f41dd83ba225c00788a500ca003403580a107ea51820eec05b11560194006801100d202843b381dd11422214432c1d51add1d9e008801300d61d9ca6440a3a6da06d482a81da801f0a3402d8065006a00340088039007601a440c800f0cda00ac2ea80a31156229c432889b29824ea434190a3110a22248b980a11122559c259889681470a3401585d5006a00e440c805b014621ac4ad887f27520c3c46f486b80b6433418a886b27522202051c28d007619b401a80391032028c4618869117621de371820f0479028e0348011214645cc01d866d006a00e440c828d014621fc49c917b1289028e13e80690022428c8b9828d0056175401d866d006a00e440c861d00b61b8c43c888110ee21cc9d481d501463bb42a68f2e90f301a400890a3051a00ac2ea803b0cda016c0338065006a00e4035887922b246bc9d481d511a6333c776822f11f921e601c916e801f23fc01a80391032019c034888b05da2214432828d114e016c45580350072003c43c888906660caca8c400f80d200448518067001e3e0479982c30206395a445c06900ce0bb44a9806900ce0bb47c082d1116518361929652851b208c01b8039051a0ab415895c922be4a6433585d50e36183438c428d9116019c01c8069051e0a345118a691e1e0a5c1768f8094d30a3414791e894470a341478067006e01a48708df68c1b0ce48b3428d851e208c3568689204a175438c871b275e288c3068067002201a403590a3051a0ce48a786d924de109c23b428d90464a74007800d0d5a1a2481285d50e3240cc2eb86eb00220a3433c8493029e2e024a9d04519c124562f9912091fb084c94248dd91ba2f3a479cd991b360f246cb48dd8b2a16344a0487b8c12185c31d482380b6243a3b3d1f7010f13bc1bc405b91e6021c476805b11fd021e4368767104621ec46e88f3010e06d453448dd914a098c432487b8ece208c032806904f200d401c887b10ca21f677b92ef19bd21ee032876700d209e401b80391dee378c14c8f64810f019403482790c1a00e449788731136098c77b8b071ec9016e41188f30c1a1d9c0338065006a00e403486bb010e0bb402d827910f624bc439889b04c60b447a88ef30466336243dc7670cfe21f443d826329ae219243dc06900ce1aec17680350072229443d81b505a23be41188cc690fb01943b3806904f2443442b87fd00ce1aec176832d0d324d44452887b05a2305a02dc08705e60cb4479805b0c2255649fa825f043621f49a88b6e810f23cc04388dd0c22245246ec8dd11e601a43b3806b0c1a1aec2e586991046016c032827911fa254c5b54b07806e00d41198299196d254e01a80390cfe17cc2ca8ef5271633747b1829316ed23f63b388be91bb1d9c45f825f2ab2098c434408780d21d9c03588f30c1a1aec2e586991046016c01b803910fa021c12f82632ab23d4c43588650cfe165419390f729e60a4c14a8dd690fb1d9c47e40879046016c5b580690ece01ac479860d0d76172c34c80370cfe17cc2ca93510c464e2c193882111121ecc0438550904723cc3b3805b006e00e4b55915f05620b3c411869910fa22fc5b588690cfe17cc2ca8263271521f63b3805b065a0bcc46d886b2c0a2dba411c039006e23cc158915f0ece5aac8b0803515d621f446088dd041e098c196882320e259b2479c05b006e00e4479805b114e2c1c61a876700ca00e4034895304f23bda4a9c05b170e254c5838767129a00e401d92e924b215cc49c88590c1e203c2b285890bee188a5c3cc35006e00e45c3929f1bb12e1e02d80650ece01a487c8279170e24e4343894d0be62c1c61a80350072230c886885916d2203c2a98627076e3322974c05b25d14a7e87c8c3500b600e414a8ce1066e230c1968f12a1f32c1c61a80391ded2c1e02d8767160e253261ac05b0ece253461a8b0784be2c1a61ad29f00b600dc01c90f900b61d9c4a6929f186a21fc5c389390be600dc01d9367103a188c2a68dff05323e9a9b3c05b201244344614c35a53e016c3b3894d0dca01940348225041e17e40da8279127230d434588f12022207a94fc05b006a254c94f8cdf2ab221fc977c2331ec94a7e02d8767129a4a7c49c935125d30cb4461529f80ca1d9c034827900b6)) (q (ReplayFast.packedGroup 6 0xc444455169a2d24b7c42c50858292421292cc5410d1619e2926c60f294548b6097943aa4330d04904c20100b5169635785a50d161b5a8f7c4c7256d1c662ea8718a3d31bac30a86090bdd479e041809ca3b353f410d82832522183c0e2954aa383098c31151af866645da8c8c33324ca4ea28c1c1970326438211cc5f904710f060168033078145ee358846911f145be2d9855aa2cf030c1f8516187420fc25c3c3eb23b11996356970e8bf717ec3328b86a2ab0dbcb86510b897a3bf2273c4e701fa442c8aa515f818209e28acc0512a69455e16786dc97030cb45c0515589ce41728a9c6d30691448e171967a87830f941e046658cca448a8a3d6c3233145062728db6a24700c401986830aa508e60168031047144869fd82990ec21d14076511983ce0b0c882c295267540e6353836f09ae0fec81c83ca801b0034be55101801a455a87cc00d28fd43de006976e907f003441f50e5801a5d5a871c00d2e8543860069736a19b0034acf50bf801a5c12856c00d2b3542360069450a10b0034a9447ed801a1fb2321c00d0c8541f600696d2a0eb0034b6a5071801a4f4282fc00d2c7921060068840a0b70034b1d5045801a541a81dc00d2b89408e006950aa0170034abe5007801a54ca801c00d2a7940060069508850f00341434fa5801a53fa7b1c00d2a053d4e00694e6969300345a44f51801a53e25d9c00d17653cbe006948a9e1300348aa4ef9801a52aa77ac00d23cd218e00688629de700349e24eed801a416a6edc00d2781376600693aa9baf00349d84d99801a4d4a6cbc00d272d3626006930c9b0300349404d5f801a4932683c00d24593416006900699c3003481d4cdd801a341266cc00d1bb5333e0069118901300344044789801a1e2245ec00d117921860068860999300348014cc7801a454a185c00d061532de00690e2995b00348424c5b801a41f2014c00d005101e60068078986b00343059352970307545c04c17805a08c43be4bdb99ce08bc7874bcf811e0eca5c3c68321192e0685f90e52d3d2dee0ef922303fe1b72337c6730cd219bc33093de96ef00341d3914696df0c845ed48978082225a11ec6e30479003e13f800e96d70104a4e4b0785064a3a55ac3112d7529a6371944494470c94805495b8cee54b22c9c0310b2521d627f887492a713bc80048158dce20524a6c6852c812006046880087eb519c1fa4783861e1e0a4a2c5e326ad250626d91228ae319f42b8493b897a5afa49cc8ed2c3d24ce156907481db043c076492f81a24fb2495c28300b5249e2788b7a92471ad4ba24919855a4862487c2ad2411241e156941291ff0ab49aa42b9855a0ae215ac2ad05691a56156869491e713c4b9948f18dce4a2246fc2ad2769237615691c091b70c94afe48d3855a5502467c68129bd2326354914082470ab409148c38dc64ad2460c3312cd11be634286f8917f1b9c88e48bb8c0e52fa459c67f26b922ae34c94f2914f1a04a6b48a5855a4e32450c5f72b01226e00683ab041222f2076c0cf01d9225e05997c2912335646db817b1b29222e393902b04fe4d3c2e782f49113532c8ca4829829220a2442c1711cd92206958848c8e175824385935a90ff196c330844690f3012402284010d62111a439c11f023a1b12436c049008a1004a49486982ee3492411c50d1dad2006006821f29090ade15682b68fff10ac913476d855a429221ec1270206042421e933e8dc331ac5af83b718b51a3e8a588268b5f16bc856467184625eba306c00d20bd1786006943886c70d2c1c28362882f080c15493b72665100e1c680330166047439743f5825e0e8c23f84770d96513c152840306c90ace038806f0b910a362b786710795077633e8ac683b719f434289f080d7203c8b583db23dd01a63fe89db0d3e0b4498882c70b125552033cae1036a1a1c2ff828f044a244413f8211061e019c953868f0dc21ffc3fc8801023207cc82a876d05f64e4c068873507060d841b58f0926fe3e92033c06715c217fc1128af505de2444bb9830f042209fc0da86870bfe212c424884316d21dac3c09055204608dc9c9976305420bec1c881f302324402033c589061e2b840da828f044a019cba397710c12185431d8275039e3c3a033c30f042209fc3748ae1036a17fc3448a4700ce1a5c35886af157a2ba4428831f2f161e743cd915b227e262420b910480cf09fc03381da80b70ab4159403b8d1216242c586d50d5e29ea01cc00d00f2455410486d6806f0034064905b22aa1b5a01ac6070b66528a015c00d008a1782009c2ad066e0ac415a820103520722008caef276627d2006c00d055a004413d95c8802300ac00886830bf600ec01b82130c1a016c01c88c90076004c0158313006a21a201cc05b121e00ec0158039062601a201cc01310da00d600682ad2b9219ac01a80392ab20cdc032c71b0baa179412840378076004c01584ab00ca0c4c01b803510da05bc19e955880cb00ec008802b2306210c82a806480d300ec008802b28ba460a033d05510a1019642888b2807707744674013a5060032008c1dd119e003402d806700ca00dc01a8011007200ec034806b0026484c8ac9559214622ec158881904be0c7c16782e329de55a41fa892a802700ac00680390076208c146932d10e60c4c45d88510f3a4514407884f10fe24cc009892f04c6) (q (ReplayFast.packedGroup 6 0x2164901848888471a2401d929d002240cc26384bd2b79028e01d86890022257c819906311da266483184bd09c22b348f787e7124900ee83180a314f21cac4af825726da1e7c3f3803b08461a2481285d5206612ac83188ed201a4684260813b221d028e01d872b04ae108c4af8689204a17c483188ed110609fc05186ad2019220e29d872b12be1a2481285f1275e220c53e403b8e56095c4af8689206612ac9d790f5256229f401d84bd14ed4ac639590f520c629e201dc4c707ca40a4827803b10b143d64af825726da1e74108868920c64ebc87a87690dce2b34abf8ad0a1eb4db48a2885d098e40a285cc689204a17c481984ab12e212f435290b9091226744cb89930e120f943588859209e203c22692b0a1731f9c8f789968e5723b44c0825704fe23b483189990a761a2481285f10dce084c85c929684af108c47689610846095c4f345d3a5be534a12bc4230d1240942f890630dce095c00889eb21ea270a12bc423275e27bc12b84230d121da44f4425788462754373842312be418c1088257098e27ac814957f10b1095e211906313d61a241f286e70846257c81285f10a76084413185d321fa1cac40e82570c4a07442c4858b13ea55a44f650f58a76083c27090f4a37f073c9bf82e90db9413e8279028835306a40e6514f84fe028e18780a2a24f0844b32499387f6264a82fc7a120f11bae9948fec88470b8c34490250bba176c2ea906320664ebc25e88ff0846016c9b182b1050a499c8df914f02b203cc0af816308ee0d24b3c8209229a49bc82f8c5b01760242211c2e30d1240cc25e9063275e23b497782b501e6057c1a48423229e1b7435892d508ed171689382dc8847418c476868920660b8c97782b502be172c01383490402424447f903d204a175c2ea93af0dd617149a283ab0816108c93745c585c61a2481988ed20c64bbc15a815f069208049d7926d25aa1712977c66b050a498c8a752e9846615344cc52d580e201dc13c4a9987b60f6454c50219d1a3a7c30f8eaa92bf0c7434490250baa418c81988ed12be4b541718341068608040af81c903520ad2806c9f51346019c541487589aa21d254ec6b11539377e28585091fcd2a76adc86d492bf1bac34488ed2066418c81285d50bae17744af831d153a0c240aa91a506860bacb74917e953b1a2481285d51539332e0198031005a332a54ec31d29d628d2531cddf153a0c7c5314ddf864e586a51ac32b064a0cc451a495f863a0d041a282e905d60b8c0cb815502be0584b7483090b624034974895f064a4084799495f864a40846ef8cd71e4e0a64118895ea04329ec87381d5204206d44b7500d8d5e563c2c38581073e18322d8c1df195a1abc2d8900d0afd4ba6743817d1c794b56a7581cf039a0ba4100921d2cf94b4635282c6807711345b4803b254d31ee2749472882731ec209529b8042009c1114b1980ee01cc23b4413882621d458c52438c0a22fa873c1d5145d16862a683910b41432612f9148a15b275413e8a28a09328d413e89e2a04307544e04f79863a0d12350c68506221a826f7cf071ef20a5c6f74ddb865240820cfc285039106760cf819d1bb64384238852f0c85376e0cf819d1bb643841f493c29e070fac1f4860d0dba18dc1a34d7b85c65a3a3ccc1d50656084c140879910492cb605380a5003e01bc85148cd8ad607549118d6f235a029c0528e89003a01b405c81032cbd22ce2779116915b07cc5b8483d875e42b23d9c1551d6d15be34e90c90ffa4a6c2b7840f0d8100460088b2c8b97072416f960e80231ecc94e8af3107a5354968815912320b3c93981b120c61a7c2e5929d002222cc570483d8b964a744fa47b38d76172ca37929d13ea0a0c9688159207d1b0e33f87b30ffa154436181b1059e016a2e5d0630b9517fe10d90488b97172c94e8acb253a17fc5234629907a428a2ffc8ad0bfe1a2481285f10baa23b49d7929d134606d457786e70d0e14ec466820f0fee1fe48088ae9254e1dc4357862892b3490c3fc493f8d5e2da485492a70c5318a492248ada53a2b82314c629107b07f40ff86d68c53074485190c5063a48722ffd29d15c224fc2ff8611253a269c56b87ad148e2bbc2fe869f05a21654a7288b307ca20f40d8880f0c52439a3d6c21b2c0209c496b815b209117fe2ff929d0b962b2a2ffd29d15c22cb494e8af30d3e25642ff86870a7609f4373820f115a22fc3d648ad92b24a741078b2d15e60b4429d827d115a12ac2e583f907f62af4781878b0fca20f425e8ad71af6539457787010cc643cc09c88329af72b5c579869f098a0cac46482c915d203dc35b84f9240257946bd4f038bfe22fa596d29d148d22b64568959a53a268a456d29d15c222b449fd29d15e522b64569601253a24fc577494f884e11d249fc595254e1fe42ff853b119b1b9c92148adac02172c94e8b2d166216549538b69107a539452d4883841e098c47845cba53a22b4147814920b612ec81a919b2c424b54031806100be220c396893f129e256446685cb05da06d42ca82d11e0522b694e814920b64b4445652df84c6550c42c521b80ea486a95bce67076e32fa15bc20504160ada95ac31f001d4ac68f88620a53f259418989d6a5234b9456e528f865a5e3a944c0d12ed54a1602d828521454a0e06793eca50300b40569128a4cb1a6426387089117) (ReplayFast.packedGroup 6 0x39ae75181711cd554560bb8d16a233033c88c5513810202728d4d0e5093e46a2a85c497097d542602882a7039219e4013840aaa0f161ca6481ad20ed067e15a819f056152ae33a86732955540e79782b49c6b38d4772817f1d05292e34e869f0d36292aa7fc3e513b153e6031805f08ed46a60a3849d235219e268ec03d1a3953ce1d19538a9cb01dca7254ef80e201b423d54e787561724a72c07308f538667108e191c253a2ea828db49c27384c0bc81711d15537e09a82eca997116cab4542b8412108a720c11d1c814f9e0fd9284a457175c2f48250a127090412385ee9ef7175c2f4824e9e17176c9154df18baa57c26ded1dd1be136ee6de8dba9dff0e741bf4df18dda55a4ad690892125379e10893e6855750ac1554dd382762ef2508c61d2c1a16545084a31946229b4aed89ce8fe71fcc3134b47968e379c6f882971e152d1e6f382950526374a5a1cb472a8a2d0a6f3ceff1bce0a647bd4d67808200fc6b35427826a532a65dc02f006600b465d4dc582ee362a68ec0411a3936eea138dbb02263712a6bc61d07ca282a7b6d6f901953a9e278814e9cdf36d41d94cb5805e00c40168cb49b6b0084aa84d279b6a05e46934e219c4205c40ba8e6e9c4338840bc8ea69c5b05fc7164e198c3e3862722cf6d02f23912a65c20305d9462e1ce918aa97f01dc1765211aa9a3ca49085447a88e088aa55c0e9196d39de0be8e769c3338640b881751cc9344601e8d109d3b02cc1ca8b709c333a740bc8e18a90f00cc05994869c27384c0ba8e489d3305c40bb81791d3136f608b8dbca93b347c30f8d26a78308249e05493804e0de2a45d48f0051521e1c68b70a6730a5499c54858ada272a688c03f1a21520e02381fb00f151cea398e8ca8ff40fc3359266a8e73adc0b88e4aa88b45f4a2297269bbf45fc6ca46eb9bbe1baa9b3c11902363e425d6c02f17593a5e0fb936696fb2c745be4e1b9c3605dc74b5385a70a2b4aa28c01f288f008c0a75445850a0ae28fad1f522fe34c2a1dc2452b2950e60598daaa84f046408b810f1c4d0aae155814ea8370edc6ce44238086108aa09c201040e0ac2a01cf6f07763dca9fdc2ab013932be6578d4f015e329a657c0ab016632ba9fac1791ae536f608e81111b794e162c795e283330e849c24195832a066403c53f3875611f29efc5111edd4f462fa867d2f414e160619384a78b044c6e053b59d3e4ed476c534f869204cc9a74f638dda1864a478f628c27155c30953c387ca520a99cc11926720b729e0c5c92e0e01e29dbc61323cd4ed60b88e66a76346ec0b2538b808e4e2a9d7c22f13314eae00e809ca72f033c07f5393816235629c6c23116254e2e7978029034a0ae29c2c2ab29214dfe02097c081df045c0775367872e4fca201c74108054d7621d810aa6b704949abc8ff02054d5620a8916a6a704cca1d534f832e01e290cc2df24314cde37686ef09ed3d6615682a70cf13ca6121954c9e4b00fc6a14f1f9e4a3c7c0fa81e71e513c7e7928f1f03d63d62792c1e903ee07cc79253339e56079c7ad532d834a037277dc29505323bea994c5ef093e553a3d4c7a906c54c3608e9766a5df04a484652df83ee565a273c6a309cd4ac6145895aa4cb1adc22343f3898e0fcc932524585a20754968520385aa0b2408a86c4a3eb47d40b9817d1a1d47d66a581711a3147be5dd817102ea3492409c8131d512eee5dd8d2aa363057c8194cefa36247bc67d83b519dd47be1db83bb1fb546c67e88cf3077a3faa8d4c35b1e5d45760f781f31ded21f643e8bdba2ba2f6a8d3d56914f51f1e0ea84e506de1f1a8a7c66b0cc647d2883c2e3068544061fd91b12dbd43d60609720a1af0c4c10886032d620bd2781c6ab07f612c4b2e4881899212b444048619e060fa41f588610c1a09d41a350d58bee203c3de83bf234e188285cc68521a942de09880c70bc141862a0860f0bdd40f61088313216d1a36909855b23521a341d282e1199d1f1e86b87c70f15118e08a841508c52c860219100963b046c08f81211b892c6e00e80a0962700bc99b4a558abe521c98549a9819218dca014577834a15dc1d2855f2122509cb4449a5826611da0ffd17d03fe4a124afca4105a22baa49fc0732c5d249613189609107354c0b88d3a90273a7c2858e848e5709fc14089d28d1322fc42c46258a263a7a2e9c26311f9108e05d807884af3afc7c885131f19028e2af937e80cf011c0ff8078807740f49d7803b20c6019c58e906116260f94051825712be1a2481285f10baa108c547936d0f3a42a440785d316421ab452a8263218a562431281d1248a2c6a2e9c0a312be095c831803b00ce108c547936d228a217483096c11625108e9d7803b20c6019c58e906116260f940518689204a17c400885d314a9019e051803b04ae257c34490250be2418c9d7806714ea004456281b50d0e175451c87f7221a108c5614067a29e1ab43578067220e2b0a211c93f10b1028e01d868911da028c3b489a48147028c476906313324ebc01d89ab12be1a2481285f1206612ac1f284230022204c4c24423a052413c42c844d101e18842c4858b0daa1abc4d440a3807623b434490250baa13048d089b120c213444d2403b8076004427088ed275e00ec00880a312be42e2051c0a30a761a24812803b0022257c2f890330956108c10788bf0fca)))) (q (q (ReplayFast.packedGroup 6 0x238406c80f51a3b0b8c1a448e182d61b3604f8151029e46842f184a5299e066caaa409fa44e23843668d1d02b6027c0a7914da04e184a712c3ab20a51b360a78d1d0d9a027c30e8e350a6a11d2366cd1d0c3a38d43664dbd82f234a2366c14f23421754b7385e323ee238497892751a3a027c30e8dbd01020ccc19b8e8b1c4a0eac366914d2abe4842712c14f0a6a46842ea96e70bc61ab436b8661094237465ff8db29b7b14d444184a517fd347604f88e11a3a4bc46abc15b2a5134766de83a7029e23846ab809f1a3a52626dec14f11c2355c04f91f70c3a14d499395809aaf238430e8d57074e459a6abc8e125e2389404fc14f013e0cec93a9034813f053c8fb8d57285a2384978861d03364c9c04f4d5791c2053c8d0861d1aae066c0a985e302c21294aaa4d57874e14bc9904d1da646030c29a48e1a44e053c47091f70c3a3bfc6e88d57235211d427f84b929ce059430e8e35204e32bc68e8dab1bbe349c6ac8333066e36f40c88db5298e1d64aaf8cbb25bd46a66ab816ea06b066c23a4dd1829e47dc470861d08ea53bca7380a51aae40d46e8809ea06b5a2cacc85349aaf2384a77847529ca5cbc099942d0a56572403c4d279a4e355a71ac3a7211538867108e349de302b40578f6e9c273e5c30f8f8c9ba30e9c294953a9a8b07bc0f48ef0991b37446a248e191c232348d28e130c3a388cabe4e13829e49d4646833b02dd323630e8e131c4623848d68c8d1c4b0d24369809e9c4714a41f64e13991a05ba6e8d3f51a2536f608b81111b81323664683ab1b13066c4d24c8d829e533c01d88e12342178c93a86ad06721b5c330819b02aa1284a9648e191c205925ddc117023a37b2470c14f2342178c470866109521b3493a833b24be533caaa852b1ffa2eec6d548e182ca053c93a819b11c12eee1dd8cfe91c31ab44d283ab2b71184e5dd91ef06b3388c0bc8ea88483384c712414f9b12053c0ab8d89029e04bc120861d2a7a11ec1d1815919dd09066c4814f02ae053c6c480d9025e03d415686ad02b21bb481a87170482519c6468359270253e48d443598482053c6c4946702b213d42918cee848336240a780d9025e03d4171814f1b121bb435690352636148c27682410e2e036409780f5055a37440ac861d0dae0d6402d86771b7a184c6774359855a036415382050cf254241ac952b0ab22382120c14f0c3a09049158f7b18665d42120cd89206a053c06c812f01ea187417186ed0d5a4c6c23884ed0e2e036409780f5055a1b5c9a2954f2a5636d430786792866090412493e70b0e45329a2c6ad055a1b5c9a291d926ca24aa98dc0d92b2a58cca9582a4a06b053c6c480d9025e03d40a891069ba3056481a4dbd8cf20c04aa74241854e0814983414fabe24bc430e8dbd029e539c359861929ca4aa423a84ed29de3624af880810dda544c6e8824120c20ecc4a2802701b937466de9441029e0eac98d83489b7b3624af8815b2b8a148c6c495f1010236f4aa6809e9b7b57c4ae28523013e09041238dd11b7a3bfa6e8d5f11b120204a1095c509da1494291814f2c9e027c79486ed2b961c5ca7995ab1ba21a54123800529ca1c5427f8333066e5144aa790a31b76014cbdf8c6f17ed53ce120906129e6552aae5d5c50a4a572aae4c3a319dd053e6c495c509da1494291851d2be2580c37686ad08e211cc040814f2b92005c1a48ccf2005572600b86d30da25722b01d5c52be24bc46c4852528420ccc6ef55f1abe25712afed1ad1bbd57c628e852502dd31be6358b71290e0e1463755e5815632caae2d44b2b8954ae24e952aa68b1ab436686ed26120c049a295e3aa02102aae2d5c525e255f2ae5cd892842377aae2d5c51b1213d424b816e8f8f0cac3e355c9a61200e45e055c59b12054c0aa9353a6a633baadcc3390dad567e75f8e3705863acaacdd42f23e93f4630f8fd0ab2f043c08c8e4eab2b11d4097953508ee0ab41d586d6ab275e8c5b9558d8222047472755859ce6392c30f8e66aaa7187c7e45551858a0b0c7c153b79cba390c15f8e4e9b1318746c4953d08ea13fc292851d02d205ac097942f25e2012c23d8d1d23ba0eac1d193b7013d552e1219584a76f47d469b8d33066e41a40198d6f1b7235f46ac81eb2a95453e952964f275603d26c4c6ed0c3a1ab401d958d0a4a148c28e847108e605a40b592f11b12027c8a780c100c2081c135955100725d4438b868b276d362635686d30d9a0d241a1803901821c5c00a8d892aa5453e978861d013e030413c8789048658d48a7958f85c6016a69bcd4f1a6e05c468f4d799a3e35e41618d68ab1b4164052861d2e9a55f2ac4cd6f058634a2ac0d2f1013d41ee69b907b1a3d55f61ed8daaaab31b5c02882a4aaab269401d83ab2a5b12fca96555381820cdca41803924221b5c030804924dd55461a2834301823c22aa5c11d1d394f0606093c0aa8b0fec46d4039818200e2aa1cea3204205c49da94730c3e39ca8ead1d51d0a38dc0be8eccaa83029ca944cff99be33fc30f8cf2a3ab475474d81771c4547560b991d4aa6754cc6f1531b8a4a4c6aa9ec3a70a4654ee90d847caa67383c30f8e04aa5b2ffc7fecfeb1ee6187c7fe4d339a9a34cc0b88d1aaa5335646a081711a51547e6a281711a25547605d8038910b3b8c4428ea49107220c691507b82fa362a751d07b1d6d) (q (ReplayFast.packedGroup 6 0xe940334cab815a32aa6dfc115023636fa749cf111aa1387e69e81731b21386e70d8e991c3e05ec70b4e818d9e1b2433c463d8bba179431e4e599dce141c76c4e2b82fe06047154e558c5e581270dc17302e2396a46ec0c12126479a3fcce591c35128e6c681731a710d667e381771ce10a467f48b0509f639547f4835900762b4c25180110d321b9477a960123922afc5688ab329722b341fd96090a7619fc9b4859523b6215c18092e711ba1fe4416829113d1128e7f4937d06b30d642518ef50825128e27d84a31cab05a40b5942f1d01128e27d84a3235a36c26edc21b2df9128e1ac84099dea2ffa1accfe9160a0d62143c28705690d6627d83591d8a376c749840902d10d661ac8fe92c5d1026a1781711ca90d667f484fb1bb610240b48bff285e0d62204c16b02d2129425184091fe250446b84ff1a14a3a027d8c2711a393d4607985bd198d376e6ed84fb1fd23ec42098bff1fe2407417188ff1ea2577280ecad315ae583480e8ab29f63376c20984fb1fd22ffcb0f8fb09ea30364b7c96029bb73fa409c908f09f63fa47728ddb05c6050c6b88f509bb73fa458281391fd2587c6ed55959532282c1888b3ea11f2c1456b8ad514ee423c4cb4b0589d21394582552d865257e29b4c67f0b2a58249738859059e203c9b4833ea6fb00ec7724d53aa5a354a614c6852dc1283636e86d90d164df24d9c6a32b29259e4b389b3062a30a24b3ca0d13b20c4c4b349b393660c3c54d541185c63b926edcad514ee376c56b436986d60da403b9410ac5f2b5453b8313132d587e56a8a77062227a2b0dc2431bd5389e08a8e26a62f07dc98b560d8e1a2b1a713c1211c4d393608e81111c993a0697886129c673a040be8e32ac0b18d413895b6ac0750bc8a655f184e2182c40c824f28e208640e5534d80de0fba7e0d34d20513ee686b8961111626027bec68513e92aa61988aa89e633df479882c31ca53c460bb8d2099d333a47dc8fc125d23c42ae5c331251f4a3c4e955c989662bd274bc1211d2d57160619512ab7b044c71755bb8d061a144f55599a5aa4c92acac27f2e4949a61d0839b06b5435e189831513a93fd613883489fd313ec2824fe18cfa49a276acc991922143c5fb45038a063b52770cabd08a22bca769ced32e7914162828ff485cf40ac39390d685cb0b9c1724edb8cc219a436a4ed59daa3fa4284850b1fc13b5676d8ee10a0e3b52411d0e10da9140e28188228b4307c42d04fe99fd2144c7f84ff59dc63fd42848ffa9fc713ec2514edd9f86143c7664ed3ae723b7c2868ed890473f8c4118edc8a0b5654acc45038a0214142818ed29fc7143c2888fe2ab6f030c8f355999dce143c7fb55958a02141476f558185e62bbaabdc5db0bc618faab5c4b315d92cee59d9606aaab31ac1ae8c0d18422e6cbc9940aaaa71a646fd4b6398d60ef41da8b62aa9712b4563553d8bbe175cbdd8638aa77185ca904e619cc239cc2b68e42a91751446da80df291554b669181771b1d336e05880ab19b5547609795baaa130eac1d3864098ef31ac1c8838518ed53ce19286f8a47f1a6434094d305a248faa73c68113e521b624b886ca93313c4a60547ba04e377aa33cfc71d9a142c7de543b8d0a27a2172c2e500f150ce4ea898110ee29e2a16c325001d40b6816970a95530c945545421895e2b12496d79512594fd6021951ca7cf5cfc9f38ed90a0a3fb29f3c5030a223b9a9cbc5f50fbd45366a9914d1b614d962fa947b0df54d166ca82551add4c9e6ca8d4102fa34a298dc021014d4c66bd891efa3de3262926c427299139ee8d18e759b7a3562716ce2d1d4536f66de8db69c5b05e4ac24e199ff655ac77142419c3209047108e751cf6187c71651efa1ca2ffa8f4c67d21bd36166c28d489cff488c73f4b7d822e2df28e0c13923dd4336373957aa09318cca1d44638712118a395c72b209141c626f83d2a01717e48e04e6b821e4e5a52ac20514a9341e2a191e8837307940dc48f391e643322ddc5bb1cd507060e281c091bf1abc6834037874e00da12ec32b04b91a6e34d88de9d4b1adc8384d71855a402a696cffb1dc605d47524d139ae2344c0be8d2ca42329ec2c58aa2a29b05e469150dbaaa63ef27eecbff19313f6626995bc9fa31a2c2dd86d69f9b196cadb4ee595a648d456b4e838b764df267ccfdd1fa23da2678cfed26323dd2676cced1fd233e41db8fd899db3a0c67683b519e13a0e1dd83bd1f9939ee7728eb50c3e3b5a73ace751d06187c73d4e7fa2fa0784142805a9be70c0419a4deb84021b326eacdf31bd60a4c6ea4e6b83864932718d0db0c4d38762f985f913311b360cf81ce86b30d64735817502f238721acce7f1c6205fc770414f829e3a1471b817f1dcd053e1ac817102ea39c204fc14f013e1b3423a812f24225a2c0ac942f229a4c6a991d42d19dd4c6e366809f025e11d4a57861d029e47dca7392112d160564a179542a4231b3481a4719a0661c1432d87189c6b055c30946cd829e027ca1786cd1c6a055c0ae914c9c6b053c366809f285e38d481391a982be05643094e358d9a053c93a86ad013e18748d4833702d60364aca8e350a6946a619d92748d9b053c8d086ed013e177c366815d025e0d2468e944f01e923860ab95288d9b053c8d085df0d5a027c37686cd02be0d2468e86d122b11b3604f812f0d9a) (ReplayFast.packedGroup 6 0x2ffa232c0e908ca00ec5ce950b17e52e76171803b02b62d745fd88ef21f2259a232c0e90bbe17a433a8465066e43cc97f94eb14c63172532c43b021124d6635835d0bae151c101927a88cb2994bc28c7d0d76199c32f86d525fe082c49a975b24ce319462d8c3d2f3e2e742324a6597262fb405a8be281d35dec0748a65025a2d66171956494cb29940b78b590cce197c36a8c930bae03a42f495c504960b8c9e94a6596b2199c2a085430cbe2992074c6670cbe1b645ac80e9025a199c2a085430cbe1b5446a820b236e0fac5a4802b02cf010cac940e98cce197c36c8b590cce15042a1865f01d2059c532c51f0daa235410591b707d65f14a3b802b0822569a074cb59018619cc33386750cbe1b5446a820b005603a45329592976b31c46354b598cce197c36c8bd116b2056429c4b5997be2f4427f82e316b1118e5f78bb508c62faa5accc3318fa150c2a390a500a604549ed959718822f745ac8337176e05dc0b88bd2976f2edc0f28bb8988331ac0198b7116ab2fb41db8b5497bf2f440b1853897bb2f740f28bde985b30340f28c2096b331ac0198b7117f22d641db8c2c97cf2f9c08f8c4e97a32f449f44b5d98d631341db8b5c985f328c5d54bd18a72056c35d84ff18d65e44648446597521aec635803322522dc43ec846517dd2e766358bf9185e2f445ce411598d204525f2cbe518822fba63ecc6b071a0e3c63e4ba99752500263fcc6b16cb31fc1db8b64a7d331ac64383b716cd202e5648ae710162aea62ec6bb18d631745d193e917a5393661b8e4d18c157be102805aab7b2f745f38b5525d22fd25f2c121023e2f92ad3c65f0cce1b64471860c822b2fbc08a8bb4ab2f00fc01e8bb897f307b40f38bf8aaa311d414849178ada245aa5fd7932ebe2662792c5df0bae3c9431d53b780c60184ad34f25af0e18fa117cceb1e2608bc7b34d6b9f7a144c7e14d69807e3c946b485131ad50b16316971485834edc16082c4a823044c08e8e36a667185cb2a508186562902750c2770bca1774663908f0c720e84af745af8f562a020d5c5dd035616ba697c11d1a5d39de37790809ca350449994e2f9ab205cc6a04e29818a09e26a3cdf104923c2c84381ca8efb0e4c3be4d2f822604847174d159a5e351c0b88d149c2b394470a8e771c5118963128ea0a78b3cf4aa88e5c8a1b3ecc7d7850d1f553a4603a94be9c2b05dc0b98e149ca33b0472881711d214e0e9608ad0a6631904998863e98e30e141c78c709c9b0cc4b334e279c4e3934ade8ebaa68b13d4a4084f8a2cb185c27c4445a11a11127f3c69927053f967f28fe6a0d707ac9bf4f2bab2e4f126ffc02f006637fa162c2c51e553fe6b038b9b14393f9630f8ff8937325ec4c688fd13713f569a28d748b5f16bc8514fcb8bba41aa77dd57b2c2e5a4a2d7c5af03c136062228d9f0cee3602775c1ed03e6079c7754d9f8cb619842224bd598d62eac5ea93e9191510b6216916496fb369c1e48d9e8af32df477d8fe507223f2a033c0670af20aca7e7d00703c12df61c98fce963b2df458e8fd49c4f047c713541d874e50727eacebb023204746e44fcf871a0e547ea4efb871e0e5c7e74de588de11b403c4dcf9df6373c1498de4ad435094879569f840a071a2bac5750c35282e1ec8a0a987f30fc575567d826a11da3f9c7f30a2d47c635691f0acdb0fb476956699e8e52b479f45d3955626ec5758a6d0ba62d32b33caef2ccb098c4d1565f998e0d0226ec4dd09c62be22b7c58f0add404e10786e72cbe193c32990132d41597e37384892d6a1f943269018acab181c31f56538cfa58e2b20d48d0db958f656382f31471247e5398a29123e0f5a5a2c9e72d562652172c2ad05c92d0e5a18b44ac7719f436042e585ca1b62b19cccf1a3958be0939340ac3f1e2436a560d8cfa29fa3d5c7ab15e11e6e034879a923f075448f56058d161b528ebc1c52e7543a62fb90e8a1d70ab493691d71a3a11cc66747b78f6e43aab01c355179d01a613e80688adf582c3db900a857b560c15e856e859755a40e882caabf319ac36c50bba1765b7aa95c685177901ae2fb806a851b0dbc14655038b1e4f429bcc6af0d164de2816c12f2315206e3068348864f0c9c816881aa88f451442786fa8b43045c2d05435835a18a29c2c5db0bc618e286dc2ad056a3d7633586d69cf3198433486d699cb33947ae4b3795a64e1459b4e33a1b63d9a70dce331c363b2a708ce2b1cf2060c7085421ae5a59e290ac02f242a24baa08c1e903e63c9a702ce051f194c0eaf28d5880cf0e7c98180669bb3376425340e781ce54aa9d7c6cd0546073a7bdcf7b1eb2092265cc02f005a32e29b4c4b3258f2aec2288af0811b0234a234ec994fe11445394e85a8422bb273ec4b315011fe63fc8e7d1d9205f47174d8d923236d4a814d399a7236340be8d209cb339649634d259b2205f469246258c4a3a12702ccf31ede38147d5901d1d3d39663758e58a58f1bac76f4cf799ee3a827ccc2050d9933967cc8f07275e33928edc0ad03e619c2847c5b70b6a01e20d3c1a72ea5128e2518d5080fb01f465947398e723aa2704c6350c5e51f239cc7391ee933de7b88faf1f2233dc80e8e088e7333f47068fb5203a3e52338c2310e7219c280ec92f258e19c2719ce1b1c653fc6259890a9fd337c4a1a95f09e233ef42868fc49d8b))) (q (ReplayFast.packedGroup 6 0x104600685410a86320a126c00d0bbe15042eb85430c7e17045e0912515d50036126846500ba1044006852f2d91119623285d72dce179c4338b6308ca31fa433c465049a010c006815322622ffc5c445e788ca31ac12684110092011400685df0bce19cc234852511c612848d08af718f60ed46404465801a09340af84ab0bd219d42a085d70cbe40940aa816121e6234423282b50e5a2fec5cd889f110e22a44338281063e1a0c41fc31311ad1196006816108ca1044bd6833d0bae093403085e90a82151c12781c9172d11962eb865f204a10442f48675001a0554879883f049a23440b0815f18d60d7444982b52f522fec5cd88a910ce0c4c6254411849a175c23296e708222266bda8049008a238c4778ff117891046006824d2f6a012402284110a4e09ca2a2c3b5190d119612686670cbe1b5488f861d0db201245da804500a6018400685df0bd215042eb854702aa057c0b084111926093c0e483390e365e6c2328c2717fa2e845df81ed1861119603085470a820724022805300860cc46898c0117a62d7c0f68670882300342eb865f049a199c36a911f0db2177c19e863e84e71044471424d8a8a003412686670cbe1194099803704e600342328133049a14b406386670bae197c81286d726925d32232d77b04e7003412680c704e60e9c3064273801a04c412680c70bc23342126c24d04e643942eb846484e7003413986670cbe20fc44d86d711270cf4006483f801a058441f85df0bae18fc0af854702c217a412785410cea0ad40e68b9b02aa14ac5058e04907f17a42eb824f0da624d45cb42738cce197c36c82730a8b175cb73824d23dd09ce006833d0cce197c36a800d107e16f42eb85df0bd2058412783390e363932126c19b0019059e0b381f703d6304a0b3cc4303d2307a006c1670a82151c1268675001a016c91885e92ea25bf4601400d84e6003400b953502ce4bb412682731736151444c81670cce197c12686d719260f64643454584e600342a188a3009211a489c889284e7059c333865f049a1b5c00683ab2ea22eac1398545263109ce33a82b500b604bc139454582ce4bb45d586670cbe093436b8c930bae409400685430a8e15145db846f025e12fcb80886311a92ede0b386670cbe093436b800d0756331cba84bab82ce199c32f824d0dae00341d5975108e6331a496cc6b06ba15042a1979312590936171865f0bae40941268bab176e58d48f74bb7801a1b4c1268c330cbe04d40b3866708d211c49fa942f10da055cac94bab849a00343698b9d9866058c436d22b172d0936171824c8b4300ac19b8dde849b09340b39003049a059c97685d70cbe003481282070da604d435d866724560304846979f10da0e9c01b8b2100562fdc0298b9d264a23bc30e8ff10b412e762918e7490db00340b3820725da48ac06085d70da6177c31c8c65193e2fdc4368b93026a4234bcf8c6b006613fc2388c6f00562eaa5cbcc6b0a8231546508b6725d23032126cbb70bae197c006902502ce081c09a8b97074e0324294967d27f609325cbcbb702ce4bb42eb865f001a409436985df0c72319464f90f5173a2e5c12694f917a92e5e5c9800d0da631ac1ae8c670066150c2a284ff08d25c04bcf8c6f16b204449138b96976f059c00686d30bbe4efc5db83a70a524c925dbc00d0bbe059c36993bf18ca4bb491580c102b62edc436cca1190e284ca6b886c976f00340b38207026a199c32f84710a3a4fd40158612942731545d88299181927365fb8b59176121b6635835d0a82150c5098a1b2f322732126c4bf17aa21b40b24167801a199c2ef85d70cbe2f445db863b0dae30cc5ec8167074e4c841264bd997a2199c32f8bb70dae003463580330a86151427f84692e0231dcbcf8c6518222fdc5c98b71022250bc5e54bd197a200345db85d70bbe18ec0b383a722ce05ba5e8cbb7001a199c32f86d702ce0e9c2eb85df0c7617a4294932117a12f562a38545097e218c0b24bd1849e2ee649a824c82cf2edc333865f0dae059c1718c3c82cf2f042ef85d70c7e15040b38ada976f454c0064bab822e04445cb45a198d600cc6048bab0b4232525accc6b00662d625cfd2271ce92d665c9811716e12d4e08b811d173d2356074840398d62fdc6438c0d17622f6462281ef0806505a126c5e90bae0934635835d0a8252fa0b3cc6b1bba3032074d77f18310036bbd800d025a2d6407488d502d503a600680e902c604b4333865f0daa059c5a985e101ae02f4ac94167808a059a5b2c2e312cd2d4e2f080bd19b103a600680e918d6175c5a98bb717e25b9c0ab88ef21ca2ffc5b24bb7801a05645a94b9da45631ac2a095bc96a731ac46a8b5511aa0034619922b0bae197c81285e90cea43cc97f8c7d01d231ac0198b9305c631944b38c1517ce2ff401f81e516e1235600680e90bae058c8988465adce3f72006c4651daa00340748bb702dd11965fb85410cce197c36a854308ca23548db861d192600340ad8ba918d600cc2f485d70a8e093c9318c3718aa0bac6328c2117f2436401f93d92da22ed49ee8231293e2d4a006c46501d205940068c9319a1003606185e905c630f417482eb0bae092c9fd8063001a0fb2232c0e908ca2fc45ce8bb716c631fa5dbcc6b11de439435d85d722765b9c0668bff185e322a5cec465226203a435d8bd50076) (q (ReplayFast.packedGroup 6 0x35522a1c5431a9605d469845439c3e3b2a2a0c6632bf111fe1cf915088cb376488a417384fa05ca231c19d10c1048eb2d812283575bac0d54441859e3caa20fc1751c551046049930280a711b402944038cfa539a0d3c23f034d0eb625890d30e12191432791f286fb12f48a7427383fa16c2127c03b2df5093634f920282e70cb492241678b96073208ac6a7083d023e0478e6e81d3135c88040539b3e2a7200bc1ef25110036006805300c6017c00b847f01d2175c32f86ff00a603a400b889880a703a4bd8837d01d2439400b8bfe806702b43384017833600cc00b800d00664edc0218b8e806703a498c803300a609cc291811518d60ef45b38053006600349db85d70bbe0174024806307e2093431d41158ce6199cb94800d276e0124023804501d2150c64a8c1d18e62bdc48b4017802e005400685411f4a240c2c688f680a700cc635804306fa0ed45c24033822a014c019837d02ce175c2ef863b0dc20e9c663812f2f525dfc2204167874e31ac1de916716cd04561d6805386fa1514635403381d213fc63580330bbe175c2a185470a6614e4be28bb5049e2e1c1f4840309de1044a178053022a4f840b9863b2c625334892816722521f642f38462882303a429c824f170e177c66e8173277d100e074853921ca14ccbe286670ce6100cbdb84fc880703a429c90e50a665f14333867309fa111c0b497b902dd0df60748c9882e7003423240e9801a03a40b9973101d209cebda800d276e012402380450a8632445e5979526aa31e2126c0470a82151c918892c82e703a40248045001a199c33981732e525cbc1394173801a03a49db8049008a018c2a0851d0a3e54f4bda817311c6201464793e5126d05cebda800d276e012402285410a86246c49889432f4a2012074d3ff0cea197c33980e90cce05cc0ac837c82e7175c32f902502e603a412686670ce619d432f81550bd105ce201824d01d205cc2088867082231ac0198bf7176232845b38b93022e0e4443692ed18060a3c11293012f5631946104867af5221b2220cc6b00662fdc6508c212aaa2e4c5a983910eba5eaa208c00d18d60d7433386730a865e246498c0717e60e7c567844116c20dbc559440382e6093407484110cbe1c0420145e9ab3a12fa208c5410a8e48c420885410a8e48c444344118cea0ae4006978919262fcc50989e8880719d432f867301d2199c0ad837dab3a093425f417381d209342ef85d702e60df41d6c00d0a82150c23285c082e7177c2eb863f001a2cec64e8c870a162fda074c3ad082203a40af8161067a5ea49158c93172d03a61d6841102e603a40b18159192621b497688ff231e3362074c173075a5ea4bb48411192609344338c932f522e6cbb497c518ee03a400685df02b6227c9788a1d277e100caa64173875a10446498b9d0cce0eb42ef83370e3610443708c932f8a31dc074824d02e65ddc0b241738bbe324c2a085472462056c44393bf2eba4bac64f817317ed10461d6841102be43dc19e978306765ea45cd8675056a572c63044118bae197c81290f7075a09342f4841102c6056444992ed180623fc13780a519b1224e12683ad21ee17a42088163112621b2208c8932f525da420848a3803a553244fcc5117ea310c6058baf17ae2e4c5a981ef2429224e00685df0cea15042a197890b824bfca9188931806058c02d896716b9224e33a97a9056a2e6c4f445e9875a0cdc63086670bbe1c6c2f4488799420034635835d0cea15042a197930572284c50a4411801a177c2eb841090cf2fec5cb46e181920e9c7844465af0e5de2201c01d2b2650540814173975231ac0198b930e5e05cc3a08ba328462f4a1d6c5df0bae0df42eb824d001a177c2a085430b8218fcba583a9269905ce5ba817316e50df631d824e849b0934201837d192614a429684ff0a86151c0b183ad17ca53340b38bf72f8a2ed407485e6875b324c1d64403849a0df4294852d09fe15042a3824f2f8a2ed4074827504e25d740e48ba908c90df6126852d001a093c7928348849b4fa40b1824d0bae177c00686750a82151c1be92312f120ae431c8ff9049a0df42a08547246219d415c800d2f1231540608c6b06ba5e9c29584ff040e04d484680e9181a177c2eb8639001a30ec5d8829916b228745fa437d849a175c2ef851d0a5613fc0068c6b06ba15042a18547265e1704633834902b60df497593db2f7e2de44e6437d869200342a185410b8231ac1ae8c67013252ac9fc837d2f7e5e7c5d28b5917ed09360cd824c875b30cc436424d875a093437085df0bae100a370c4ff001a199c2ef85410a861704a918c0310ce0cdc38d86e10bd30cc4bcd44038c72093e00684032c0d093612685e90bae093c5dc800d0bbe15042eb85430c7e1702433cc7d001a31acbdd839f01d22d54635835d17262d5c9868b5a882318e47fc4403801a15042a193e308210eb60b1815b09fe15042a18547075a48c443392eb110e53345bc8402910f13fc97585410a8e48c45d48c7d18ca2de4232cc6b00662fdc616846490cf15042a39231018231f400685df0a860264a918cb70b8230ecbbf8ba916362de45fb85e798d600cc232cb9316e10eb629b90f7001a177c2a085d70a8618fc12683450b820eb49759593274a13bc19a43ad98d60d742f485d70132026c12594ab040600ac1d6843b2749) (ReplayFast.packedGroup 6 0x3c02a84b9158901560078055123e12e425584d9095612e40ee8ac714722ac415e96391586212c359861923ee130403544d98bea2a9451c8ab113ce19d495a8ac32dde29d2007c055001e12f457684bd09561364578891f07af291434f8abb07f6136c07e84890fc6276c3e7894107ae2a0414083212cba1af416444d989b20f6c55d8ba52985003e02a800f1212290448f923b11422adc7818a7c92130154484891f89de1ad48fb853729761016202839b28ea4424ada490980aa003c1eb84ab121247dc260891f0276443c3f28953a2d621b248fd19314fd242626f83db120a04ecb84910e920b247c53d43d786664b2c1a2923d234a377a007c05509562a9426c83d71142420430089ef001e29f2450c3330cb2430226cc6ad09de47dc29b89532976040c202802528e90f5e02a84ab09b249d419984df07ad136625584c109b20f5e2fa886d0f8643bc24483d70ca614fa26cc6ad09560ccc96593a9243e48748978345068604e40a081450bca178c36a8ba9221e00a498f86770fca0d6c3de835d1141015625e84b900aa13645998b2b14b21a9419789050a6e0f544844905897a12e45998a59065e1a94260961c89b3015425c84d90c0224142558bdd15220ca45f28aeb09d23f825f2ca91065218045488335220e003c5014bdd89b2241432c853707aa2904352832f121313a43e444d9920a015425c84ab09b224240ee963910864024274960920520ca4549492d86525bda484d287123513664828055097212ac48481dd095658e42fa892d2dc214dc1ea84d90d32295a484ca3912360cbcb70910d24da192c42c8857158644fc4ed8930920b015425c8aca90db0f6c1e743ad8d3e4aea02ac4bd095601541d690f10ff72a04522813b2d5d0eb602a84ab07591ee6171947f1a3a1b740798eec875b2a0c52384df0276590c8874055897212f4255805517ba2f9427f83ac89b3212c421880f2012189c868825f1ef10eb61d68aed29b629044368aea875b138426c87b92a1a0eb43848a45120a2424578885705a209f4197840313b61ff47f392d111560b24126900f072e07ac2c480f702e204e421c91ab23aa099c3fd4be5aa1a13841d68331202e403cac389a097c753a41d68aba97bb015425584bd17b92f7e0ac944497bb2bd45778903232a2f56425916b07b6530a02ac05509c212f45ea8a410d4a1c2432c8859239645ac1ea94c297ab0eb452288df86621a94b0e47b989c21ee23ebca4515761a9438483fb23991ee61d689f280ab12ac25e84b917aa2f744fa8a4715de2bd42fa88af06562f7c10d8be32396137c488890d081a13fc02a88df231e238c3dc8dad1ae635541c7826504ce047c21c4055948e1aec5bd8ae903aa3d247588055023e1f5c3ac8191015635b49788cd497c71ac437884c107b6530c3e190ef0f76584c24483c502720fe404990f302ca0a2c152854097bf2bbc2fa966713464944107823d062a212c5e988bf15c23094624833726f12f7625e84b9115e2f544c4caf513ea291c55e868515b209f41fd84db0d561f8c92789890f9e2ba48f28ae097b359041a44bd78656274a5eac4b91abe51fc1718d1d01e61b7477684fd23952f4e52390fb15d12f46b1e8a749797177c5754bc197821f8a5e2c89f15b92f0635693729353084c94b8655117d238e4d488e2977f5d248794bb9ab862072146c6a705192ede3418adc976b11e473a4bb181be43648dc90b4975f527c73a4bab9cf6053a5d4c337203d2e968c696de801b003473b462b801a18aa162c00d05892e8e00695a8885b00342164ba1801a58ba46ec00d11b92e7600693ae973700347404b97801a38225c9c00d1eb12e3e0068e54971300348494b85801a56da5bcc00d29152dd6006955896e700349a04b67801a3d8a5b1c00d265115de006857696c300348f34b5f801a456221ec00d08792d76006968896b700346074b59801a5ba25abc00d2a9d10fe006843e96ab0034a474b53801a51f2487c00d121d020e00680829677003498442a3801a0a8a152c00d05492c6e006944e95ef00349e44a9d801a4cfa452c00d114928760069346811700340454051801a0142219c00d0865285600690968bdf00342f74679801a19e2509d60929ed0b9635882e4939b207c313494385be0b845a447f986da41c2251c4a3020a1fe249bc21316dd2266199912f09822ac451c8ac301fa0dbc44c87c68ceb2a9433a89e6926b11e4afe493183b207542c4915725a124b626084ab0cb25b84b1c88432012582452b491b958a279c6148a3886e32b0c51c92d913290d2e1a58370922f07744ca83312bcd240e33e8af28f7322841ed87b90f820f3a471c3370db9235e2ee85e50c71235635986192a0d23460109540915303f40ea8e3e913f14ec29f489983aa045632b811491272bf45938a59152a221e14087c68ce319c4597486d8c020cbc7f0486789c2403a0f6c1e703da3bba430c4db1665201623c8dde8ceb09f43e34571ac5209c410d96a106910af633e963910921ff4371858f057a15c2339c4e1272d19c65558b0f244a29b2333d1cf2c25197e0f48e408bd3271c0ea8a008bcf4e2c0d745df9482560453e45d79b5a35440bc8d208b97409c69b45b183b658e22c6d0272a51107e70d841f1c223a6470b4547a1ba55ca2a2c17b1c21150e2a18545030205ec69545459c3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xccc47786b5160e27a494e8ad50cfa0b4451f884b109245ac3fe93112b06162456795ad26560db426083d2947f2b54a5c902f0dea265c89a8bfe946f0c4c301821115a619f489e8a3a93371ba4b6b49938bee55ca4c4c2712a460d2484e95f09263418c957899891b7194c46d491ba4ba54a2484c00f0a61241626a83291116215481448bbaa124d3a457c16b02d24bc492e88829133084c35381d52b9d204629d85951021221e13f929690ef11b4237965e901703f4b1f47fb850a24223fcd17d25091f5e19e8dde853b1a14817831505391ee630191808f3326ac04f89b08e970ab435882e324ce1b5c23790e08dc7119c2358cc68ceb19f48de40558cae015423584670a52331c3218fcb2d020d2497e820b0506496c03c950f23a5195e02a851d08c653bc9138baa89cf46941a444d98c8251041a4446389b2003c23484b90cae039423984710a3a118c913809f0dc61bcc2738989159519c60bc8cf089cf0b8c1418d1d28d6016c0ac82010846184a231c4d9001e11a425c8657089a1bcc255846309ce2f8c55844e7adc21924273465789721364007851d01ca4e74234844d14822b1455b8aef2452139a26ec9952c66279a231ca39180a28da072c4b909b2003c234851d01ca47dc04f8a4108c629f43cc8ae288c72a4457c88871645039625c84d9001e11cc23884690a3a12ac32b84dd01ca2b2c23184db1579039691384ab1cea053c09c81592df219cc072903f1235137626c8aef09b22aa4520800f08d2489c25c851d09ba0cd48838e5b01fa3e7c543831113f1195e667967e8b6b3f1c76681791cb915163418ada8a6f47e492c441f9c36151420f40e986de03a226cc43308e611c42948cc722a6190a224c21b2366056caf4443380aa070c007802b249212e425e84ab154a195c5644167a8f60d1202ac1c3001e00ac02a912f23ee147c35982ad1176492437684b92c460ccc09181672bc641dc46a8285284255a42d68379004236d4aa041678046059c45240558386003c01580550a3e446c33583e9128659ec33a82b480ab070c156800f00560154199828321365a3c1a285b505c23a8202ac00f005614dc02a84332c46070c26092490956112418e8123120a13643008bc5127a19f4525897113265972224d623055a185c37684b9100e5a3c1a2866b05c210f413b9027089219c2219c4b903ba10ca338d1f502b251440b382b88b6b4b2c84d8159034e0ae226cc6170c0e4ccc31c83370b6a59ac77c44498c0e423c31c4055801e01540e143d782b254a20e1c00f005612e425e84ab0386136422491f709821acc924969b0ce20f5c5644449a49212e425e84ab0892195e1eb8af08893112444944d98386003c01594c122ee147c26c85ab17b91366a60851f097212f4a60917724922f742c4880a8387003c01581c303b6185c92484ab09b21d2c9e391f72396137c482918f0cae04ec13893bf069216249d28d850622270c4a589ec8e97076c92484ab0982147cb11865706664b2c182912f068a04e4106825f0c02443c3f290a9219a498451f465786e21d2c5de813b14e5136625c84ab0c0210cc9e382bc886712e492484ab0a3e588c44c88768387003c01584b90956530428f87ed2b76530426091af2c46180415e83711ba650ca015c4bd00562bd4015800f097212f42558ac9148a1a9427087fb065e1f5c384885910ae21548b5913f13b643bc244910f07f2194c32b813903862bc421989f324b653f41069243134110ce19783ad02e603dc57387f924c9070e40d8ba512622b9a02ac7b917a63bca015c0550056240c00784ab0386136448b91cb08660834107925b1346056c6ed44338956136430084b9097a22bc14186f1055a291c27e84332c222ba430a86b720762f7c2c344d9948e2a0cab396751345070e0158601148e003c0e184b9097a22bc25584d91506266c1388571069257dc4668ae8933727d430089a324a2212c421911109be266c80c491787d2250c48c967b0ceb03cc66341c389722b2c015c055001e19d448b82711bb658a42b8834902b64bc404d81c323b23a440159528922f12e4255950d21e2245a4cdc6530911245e27489168ceb015425c90f117a10dc686b89810622258202ac4b909560dc402a92870ce921de51c8a752ace265233ac6010579118e54195170ce901561b8800f066a0154231853680ab12e425e84ab0a3e015233aca83127a268a02ac33509e657cc33a8c2b28d216ac8b986af0cc20ba432090a3003e008ca28954d00a919d626088af0cea0cc443b893d164e29ea43bcb27133519d63008674824f13cc35895b5080a049c36e8425272218aa1b8c00f0972206c7798ba510ee13f48bd857106e22b2a5eed2dd1bad2f4e171947f1a3a3d446eb4ba5a8d216ac3578641066e2e9240dc46307d60fa4471881a90ef147c260800f097212ac27e917b24fa1ac42b88ba5063a21da5d2c345068609d413b82eb21c2587c33188d7203d21de3008877164e404c4cd4b278a7a1dd442c885710aa44fc4ed90ef14d21224593897090ef2b844fa8877134515c66ed815b0ae12c9e32b8930921306f402d48a18c0253d233aca83148e136418f821324da0b8cb3d825f17a5136652392b513e901561528164801f003c02a84bd09722b22224ca592d660ccc1a1923d225e488c2248b26857b29d4a1689e680ab) (ReplayFast.packedGroup 6 0x20e23c2caa715561a7c12f816902ca003c54d883b04860ac44f083c325761e1440e483b81822a9c55592d5127e263c9e09483108e469a1bad25d04e209dc88d8375107522d623c8168907709dc138925d20ea20ecae884971147042c44ac8a302c920ee4c78605041e497412f894921f629ec3bf81652a9a007c00e935d29911dfe23c9451087653221bac6170dda18245b0962116f20592047c33314fe0cec199833705fa29ec18e808f0efe418c30c91f7107613bc415837528a22a641f685ca86eb5324a108375299520ee8fb883b112a2a641f685cb092e11d4458ced307a1225641d84f523ed214ea7f89dc907712f4b2792d5127e11ec84585388eff47dc30c9027154e20ec54a877f2cc2278241dc82b09da027c5458a9b01fa41fa3bfc6190efe09bc13581c1250a0ac42c3956901e6316a3bfcaa723ee097c96a898f0bf2083c3bf87ad951603f45b688f08eff2a9c2778a9b0d1b4c94a30408f86760ccc19b82fd14f6409c138808f0d1a023604695288d1b57442a78a8a811b09c430c91f70dda514404694212ad2168c319869516c5023e9d99621011e27541688d14811f02340478d0685fb15ac834902710c90b361998043008e5c1c1668a7b10ca22c2166c33706760c7445a970711f6084c14086a903aa14f43b9877113b640ac166804700860bf46a14629a30656e22b8c77f16e515862b0929f062a0c444c24561952a26bc1878a048a6310cc29842378c061ee4a6e82368a7b0d0c1a4831d22e11246022889488a746e4ac84409953a042a1e8c24f15ae0f4453b929d07a710244cb83d114ee114c905866b0cc628ec90e901b049e2b5c19583d3225e18a456791ad1ac90f4e1e88a770812265c51d832b08a6406c2488ad1049e2b5c1e991ad156648f462f449187a229dc20489970436093c1828ad688a7093c56b83d1066629da204cad508a610244f4445387a229dc1278ad70666093c56b912f159e39fcb888a3a88130f4453b840902922afc18a820f297240bc4258c53117d10261e88a77049e4b2c56b424f86620f4453b88ef049e416c01d8abf15a65adc34c871110b210244cb8453159a4724255901688a7083c1e88a7711de416c55f94b90a7622fa204c24f00762b4c1e88a770662086c3089063159a4aac3d68ad0849f0f4453b88ef049e12ac204424f849e2b442298997147611fe1318455841e24a2229c24f15a22b541e88a7711de28ecb70943b0d060a0c3468acc849f2b541e88a77066252e44778455095612fc0a48841147613047f08ad308a6265c89a91ed0c16376c13886630cd6093c04d857106921584306445595aa0f4453b88ef1dea115409c8bff11de0f4453b8ef5157e138451d905d10aa216419894b91fc222bc56990ef07a229dc37294b911de461c2448ab30ca61ac488e8a69041a265c87983090c16198c127445591de0f4453b8ef5157e2ffc27092571475114e107883b25b214f21e8c45315ae0f445688a3b27722164374821308aa55fc566445588a62b5c51d93b910b244fc1778ee500762b5481e8997092227a42ad91d70b1252ca229c45314760c8414083d115a211545598a4b2c99115645d8ad314760f44568832108a6211c56791f709821acc30c82110502103422a8abf25722dbc12e87710272074481585872ad22514920847f094e203625d8ad488ab47dc2608453042222ec51d849113d20fec4298a370956535456a4453917628ec56983d115a212444f48997101a2b3c30c86b30382236c559809f024603f47348e3d08aa114c51d80fd04260a04248825d1a52164c05480a491b7203456791f70982186445d8ad3092227a415692af15aa19f451d869f050252e44158abf11b614fa406c8bb15a628ec190828107a22b442c7894b101a292c07e8ab2949712444f48139027623cc55f48bb8d5a28ec190828107a22b4424889e9055a2a94171809f0dae11b423782130b1207fc45d82f50f3a42a489f95d703b2265c56781af249a47da45dc03b15aa12444f482e311de0c4c4cb9633199e4d3c40ad66f040a0574124479b813e2a921e8c79b15ae28ec1408a4b1176185ca5c832107a2445c41584c1157e14fc09d86530c9a57ea1e8c79b15ae28ec19082811496185c24889e90dd22acc09180fd15d20c4c4cb860b102a09c48fe9521159e0f548fb95f709822b34a64821306da0f443984ae994765a6455948bb91de19f43418ad30fda2b323cdcae9092227a447782e30f3634740cb91830e961b7458c88ba8f372ba451d83231496097c1388997062650246fe879a95d31c1c1778ee494972b5424896bc8f3723f4863853d9bd22b3a248c49105de14f43cd849115ae0ca413f828f28760c44a5b479b89222b5c3528a3a8a7b4df456a4491a9721e6c568861709222b3c29e8a4b10562ba2525ca3b15660c842488acf0f362b4451d827f01fa20544cb830f1131205651d8617277e162440644918f362b4451d8617225e0c742488abf10562acc525878720564a2cb108ad48923084c897831d23ee130413f94b9027620943ce879f0fce124440a4a4b81fa48e41d681d122e62b4a3cdd4b90f3600ec56a8a4b29b11e6e525879b14752ba629f8abe8f372b4c13f82d10f362b3c2c792528f372b4c109827f0f364a2c9b6882515aa265cb288abe94970c8451d4a3f8d622d6a1e9ca3b15a6)) (q (ReplayFast.packedGroup 6 0x5ae452c8a51042604ec26d839f87f609643f08770873b019c10e831d148a4ecc51c83d12d521fa48a28213027646744e1421d843a00ec522425185fa13b409b421d9482019c16683370676097c18e821d04a229b410982590ee243bc815839d14b213b48fb813714d6027c712858f08d6574c86c877e873b04ec26f8b0a84a3418ca708a390bee227c51e421d87a22904033831d0bee290412f85a9103a1dbc41740678666019c51442198fda1ab410c42098db21b7433d88e6810f409c6c34067859a0cdc199833b063a019c0438209043a24fc128839d01ca409c1cf846905fa0424543898b13ba03f418a8d16873f2f6429c439da5aa409c992839d073e51844c3439f873a361c7dc877125710e764c5962d13b90946033803b06660c7419d82cd010e087449f8aa7131e17e4107825115364b54813868c84a3097c8138251026e0bf6234809e84a313b42778a9502121eb210ec08700ce0b3419b8333067609bc135821d0f1210cc4718808843b09ac137803b0d5a09446f286d90dba19ec10e8a7c84a300ec3568a7d013e1b6436e867b043b162412f8a8107a6437c255889d1da5082604380670d5a0b3419b8333055a2a9436b8209043a09bc6f28250843b019c55280870666087493e8251813e29f210ec067066e1ab415686d7154a0eac043893f2856082413c948d0b121bb450e81fb06660cec12f831d043a004c2d2883914f50876552803b20b20f5ca328a9917fe3e247a182c31cc5021e03386ad059a0cdc138827704ea1fb40438219855a2a940cf86d7025e4382046c78908662f64404408784e20b3403387ed22c60ccc19d8337010e29ec834827504ee023403383370dba1624199833b059a021c53d831d04be20e2047c4791145023601d8de5244e27540468981062a2a8c54581d5036a03f471c408d9c7602340da88a9130502368738a8501fa38fa043c27504ee185c2d5953f254251a4b3c839d1bca524a033c2cd066e0ccc19d808f00ce09c417e8a7b010e06fc35986170b0e47dc81386f32ba210ec04640878d6647dc81386ed03a259e4b7581fb004e007c01180870432574475395290876516c1d982c48433008c8fb86b30c2e409c138810b0de613d410c821d0b1a003424b86330c6a3b4c801902d28b508764ec896705a235da10cc98d1512277c107827d04b9021e35991f7204e1bcc2768087011906fe35986170dda55a42c389450b5a0de494d82c4835b114433e9548826f10cc29940678666019c834902710ca29ea043d25d09de195c45a40839afa36e435f8fde80cf0cec199833723ee409c03395ad2ad259e4011935d01060e6c845406786760ccc19b808f037e18648fb902700ce4b5449f948d026e021cb3c96eb0046040ca94800d28a1021e359861923ee1bcc2c38a652a52021c8c58d871afa35bcacf8dab12ce0b0c2898e68826f116c359861923ee1bcc2aa9049026e161c532855d2a52021e2768db5010d04de35991f70dda59e40d680230cf2040ca94849d28a1019e104833b066647dc813826f00ce183ca24957718b653240118103010754a4a2884ed153236aa033c26f04120cec1998337059a023c0df86b30c3247dc81386ed0a7a155c033839f18b6116c2ac81371712020c844835510560eca09bd1f704a2086410e813724ba51349ae4137a3ee04dc2ae84ed0cae0de46da816a8abb361c6be8d6f1b560b0c71e829310a504de8fb84ef084e401c54c813701b2172a2acc39f0dda08fc5ae855d21122d8c277843b153234da2abc33b0a7a1acc30c91f7204e0ccc37694c90b0e008c10c917d0bde09442ac80750206355c47085568ab345f410c82510dda17bc011801f004e0ccc19d95390ab212541d945598aae49740ab8d331a6e0ed44414557abba127c0b4453d8752422a0dfc6b30c32409c37682ad03f655a42c3839f08b606fc15888a500b6497414285570c1e14f22abc1bf00b60a14158925d0dda1acc45281fb2ad218642c3839f08b60824156902722be523429e85571afa35bc16192b71cbd14f62b4834f0d2d06fe0fd95690d6618642c3839f08b6082481381c5037e15648af86b30c3247dc376853d055a1acc3768b9300a24974a80869796ce54a229ec2ad02ca2d5485e8b6283f707ec3fc43758f6e582a047c333011e1acc53d86b50e2a1a5c32d833706760c741ba827104ee1c044c78aab1516083c0ea80fd0a7a1dcc4ed92bb13c2048c5d543758666023c3598a7b0e2a0cdc19d831d06ea1c6483185c10efe5e9446d8a9e8eff38842738d268e33097c41d4375811e1ad432d82cd066e0ccc19d831d01ee497423c9227021224fc9578784811f0b3419b83330676097c18e808f06ea1dfc8fb8a7b0e32418c41dcaab169e2a9a38cc3330efe47dc53d831d06760cdc166808f06ea097c41d871911e2042444a844d1276265c4c283d0932f2a848558aea930b1aa453c938914f922560078405112923c6094800f11df486c44ace5907a120ee53d8b4310711dfe18e833b06660cdc166808f06ea497437687170efe20ec25e84bb108e5aac3088b7902ca2e24121889524362a645a389d491b7163c2c58aa0912b356c0814847a4ba24fc86c8895020520eeb2790028eff023c3ff8717063a0cec1998337059a0dd492e80f70f0a2a9c376825f08f24364415893f16f21dfc3078a7b2422) (q (ReplayFast.packedGroup 6 0x6fc1e894e529de5ae44d3861104f106fe29e9227204e0cec73a853d013e1134043804d00ce020c19984c115da09c455d86ab01fa4b8c20e87cd0fa61e3491c81d1037e224c09d87e08ad30b2435e841c8a7b0c7412f8067009a021c29e84c109ea0b3419d84330a7216c45648569157516c6b5c964f0b4b4b54845453d86760ccc19b806701060134043847d059a04dc1e8447d89fe13d48fb9027050211f4449853d173e137c27f8e59113a401223ec4ff08ea39641f695272235021e19d808708fa13c41e885a508ea588425d966c8b4b020c026808708fa13c41e8847515764b1c405455981fa0eb2246d227281e574a23ec087204e11f4026833b07da1234a3295d309762b542ac8e58891b39d4913848d1cb2203223ec277067611f45d5453d969a1f1c587447daba209c419d925d011d021e026806701060a041668337067613b4a7091f7026e021c0d7840504ee09d423e812f097241d223ec4ed16924dba202cb0d0f8e2d2a0d7d5d12d09021e19d82cd09da04dc30e9685013d013619d8087035e0134a32809f080a13b42994405835e021c026946508fa048c19d90270c3a39d429e83d0809b0cec19b808708fa409c0d7861d009a048c73a84970b190136156840109e210fc73a804d080911f60d7808700ce020c19b833b08fa12ac2d285b128ba1bea2d8c4ab0bea187412f83110b62212c4078a0b0c4d169630e82cd06765a1432b447d8c3a11f424690270aaa13b473a45558622409c1f6854f941636aa23ec47d0b1a139c6c3447da8ca042c084801d00da02846c341af810e0cec23e848d0676019c0418087035e11f42aa831d0956497407b828103b620fc94987870a9e0eb457582712ba2023a2aac3110626153e4b0827113dd123692e9465116911f619d847d204e39d223ec1af010e020c033833b09e2409c23e8d870622153c4fc447d898209c4a9481391b0e11461888313126e258a0d7c33b066e021c81382ad0dda06bc38b86170e2639d422d8405824623fc081968511dd06be19d8337059a021c81381fb0106019c4158123035e09c473a84ed07a211d46c38313263a39a46b782c31af906be41581fb035e4b5449f840509da195cb45440588fa4e0c4ce83131e6106be41581fb035e42fc9c18ab708ea202a043c08300ce0cdc202808706261144562831106262654813825f13ce07ec47f81af0bea2b1c1ba8d7d1ade2b0c16191f729924d74694445184e22652202c06701060c741cf43d789b655121cfc13b0502097c109956320f1087614084af027641e43cf87e70919020e033833704be0c7410e83d7080a020c1cf827108a212bc264893d12f65c5c421919888a3295c4ba82130cfa0c4c30195db0f7208dc4e388430362415402d827b22050e7e5208a39095e1324b8b88432c7219f45214083880a0f5c10e8067059a0cec12f831d010609c42289249204e155426085a50cfa0e7c1ce8974873f084c09d8dd306260e7c4b9445194a625dc1898a2281070f4410e8a41080a019c166833b0dda0c748138083013e11ac35a84ef08ce47dc77c8451055a39d422dca9d216511462fa8a431b72163ca6c89ca81070cec166840507ae0874033833706660c7409b84330e2e1c54277853908a2097c26085a50192409c376845b25aa24fca4694832baa55a41898979295a020a2d2ca57149e15a6109813b073d116e2049027000a09ac064858d1afa361ca288b571a5e0c44a108245048e512484591611a8a332c8d583832bca0162228c33b059a10cc29c83d5148208742fa806704be0c741568627103e222c4e1440587ae087403382cd066e0ccc19d840508a2290422d82fd01ca1576471853888b7097c5298a2306220c4c4e48977154a09bc1358de5013d1146379827104ee09d404683d2880b1ab41eb821d00ce0cdc19d831d09fe10142288a4109ea446a228c4ff0d5a027c22d440589fe1ab410e8067059a0cdc199833b063a409c2028a4108b611bc2368ccf1b0e0c4c4b84405a04e09c413b82750fda1d2c6f28bd908a10f5e10e8067059a0cdc19d831d07ae47dc20286ad29822904813825108b6027cae98557976239d2202c3d7043a0b3419d84050aaa5744b4283d08aab155409b8657013e14d452080c907d209c4663812f19b9155681391411491101627f83d723ee0cec81385550aae39642ae86b52ba2486c202455d8676048c73a455789fe11d481383d7067615722aad02707ae0874033833706660cec18e85550aae1576ae98559a81e39d22abc4ff08e9155681384ff23ee097c2828e5909562274a258a4104e257442aa827f0d0a0c4441f95d5137115562aa89ce87af08743798067066e0ccc19d831d0e2a13b4278902707ae29042fa809f08b60f4429e8a310ece155689b89c48a7b409c278833b024613c404f84ed2a52125cb36445b84be2a9436c86dd0cf6162444e845b2d2e272222dced30956437a228c6f3237e11444b883131e6911464bb8a5d1392259c6ae43d784e2409c276821d00ce0f5c1ce897687af019c260825f063a084c228439d8626361a10ec067059a0cec18e821d073a5884ae8825f04260f5c26084ed14c2114612c87772296450a1ebca510c2e46848fb8a6d14d60f5c5308451099e0dbc8138dad1dfe36821ebd1f714d6294409b90271dfe45521cec21d00ce097c18e839d2492) (ReplayFast.packedGroup 6 0x3d6c0bf8f7505863c9c8c7917d1ede3bc477b83b3261d12966f1839d1d6e10142488d751c963a340be8f6706723d6c7b292830e8a1cf405c804303c639448ae81f7009e01e47bb8225280e169c7cc4491873a3adc0a98cdf09223dcc25283bb1edd1296a4f8d7489230e743d9448d823e5a9a202c125020600740cb840488a30ab41018c750d160bb2202c0a11ae90fe609290d8879f07dc9bf439d873a062c6ba91ad28e50ece1c98387071a3dc47b58f69084e478206fc0df2372139a1cec39d03160e7e8dc8348873b35d406b8de3019a00741ce8f71014201b405e8f6f0a260e4c084840d08690e763ff81291eea05d486c8e8c86f32b042588ade859b506c6d542bda81e1baa157c5131f1d0aae28585091f0d096614581412365094610782632ad9086642c8857101e1ff431090ff0d8106be1ae935e8263147421941278c6e14e2047c4690d6206bc63686612f661b74047864107d20fac306408f824e11a40d786dd040e1ac463686612f660bac2198b49011d049e23481af0dba0cf423481af0dba04c4320974907d20fac2938cad22e6049a104c6012b761bf20d7c5bd035e16fc0ca81af249211a4104802b0a7108260d78469103506be2de85bf08d213cc02280430036005402e805f092221e41d981af0a4e147c3158efd1216082425888ea8413220c6a98303055506be234819b0a7212ac92488790922130448980450d62012422383f90b5606bc18e88eb09121f9c42d877511f506be234819b0a7245ec2c488790922492448980450d620124223867707f2017c02e8019008616f42df85ab23ea056415584bd2416242c80f92630c0208347e582b904be56ec0d788b712420cc40dfc6a900cd06be25584c109121f945b488f70aa221c40da888e821b0114a9440e58d2629ea047c6dd067a14e2046c19d069209d413b808c810f0eacb378078810713bc09b406783aa55c2026c0130076019c0418281059a0cec0268087011e19949c08251035e1864202408f810e004c02690270076020c03383370676097c18e808f23ee46842f180e5091a470408640e58dba51e42c4889d0952396409c894b1679023e00986ad009a0cdc19d86ed0e2e13c4072925d0ae2123408581090d161b74012802300ea01cc1bc942124de09c404740e58106019c12f831d01ca04e4086c2132c89039619d858c810f004c356804d204e0cec37680e504320ab4552845b055e004c10c8aa5009a0394086833b06660b340439027066e574c0df871704110866009804d0676409c12c8218855f125c73a4259a93220acae984f10c32155a10cc01301ca0cec026810d0dda086438b84970b1a49740478b8902c9086619d8333059a004c04390270106019c19b91f7298241a41f681bf08f236141888a0b1af106fe309866f095104362f184952341039619d8333059a004c0268087204e019c072810d093e06fc25988ba837f0cec457410d8676004c026902701ca1c5c260946506660b34043808300ce0cdc376810d037e12344418d83027208242288143171254da104d05916321ab437682ad0dae0eac23b812f05622d7410c893e837f03942609465154a1b74a3c889d094e3b4c09c8d83062224dc4fb410d8676004c026902706660b34043808300ce0cdc6c39465021a163433784a6821b0c4407284c128ca04e40868aa50dba114444e82710a9d0436072946501ce11e409c831109821ab4376810d055a11441388554821b35f435d86d7167619e41d5889d08ee36ac08681bf1ade567c0f494390a2217120dfc1fb055d0396a3291a10bc62ed425240878d5a03949c084ed0bc604dc29a84a108e6198401b404d80ce020c140825f063a17bc18e833b06660cdc16680670106004c026803b010e06fc23188ba837f1ab458b8433173211a430c8892810f019c109831d06760ccc19b82cd0106004c026803b0d5a0a04374825f010e2c5c81382590ee61dc48159079027205a492e91c1098213bc57e96b30d564b8c9b98b6d1059021e18e833b06660cdc16680670106004c026870704be021c0df809f041211cc2388cc7199e1e641899672841313d4a608b14837f0c7419d82cd00ce020c0098333066e01340098aa50106019c19d825f063a15740df408784be021c55281bf09de14ca0dfc9fd062259ca043c25f08d211b42378ccf2bbe59ca026c03b0d5a1bb427f804d073e06fc0438e850ece279c15681fb154a1b5c22d809f08da11bcacf9325285614446d541bf80762cac109825f04b2134c1ef877722960f3a043c04d073e1ab412f8ac50bea1d9c15e8209055a027c236846f0dae50ac1ce84dc809b0a0412f85ef007609c413b82750432158412f96728027019c041828104be0c7404381bf009a418cb8183d1002609c49d985b113ce172c1688ac10f0626522e5d673061e26b2009c1bf0676021c02697030d1a0cdc03383d101060a041f68ed304ae16c41ec869713ce5aac009884702b2172a34bc2d1158d1a3603382130106097c18e964706761a3492e858c8d1b021c0df804d2e06483c19d80672d920f44831833700260594b0d868d0ffe1632346c8130276279c1ec8b46809b013418e80670106021c12f8ac9050217be1099563252d16c694b853d8f3e11f63f396a88027418cb558012883b463ca9441bf810e01340418067066e0ccc19d847d0a7a)))) (q (q (ReplayFast.packedGroup 6 0x14c600a8530826f005409b4629802a18a23f6c0151211020e00a808280ab005402a402b802a00aa3f5c01510ed1d2e00a874a8fcf00544a146e3802a1b8a0e1c015038510ce00a8432801f005400747dd802a245a32bc0150cad118e00a8462850f005414346e1802a1b82172c01505c91f4e00a8ea08f6f005485b47b5802a55423d9c0151bc91ec600a8d808f5f00548754465802a11923d6c0151b191ea600a96308f4300544114291802a0a4201cc0150071065600a81948f3f00549a7419d802a06723ccc01523051e3600a90848f1300544004785802a2dda3c1c01518691dfe00a889a806f005401b45e1802a17823bbc01521c51dd600a90e08ee7005441e4771802a23d2321c0150c851db600a87ec8ecf005483e474f802a21023a6c01520891d2600a90228e7f00546b8472f802a4002396c0151ea51c9600a8b488e3b0054a4a4253802a094a38cc0151de91c4e00a88628df7005477646eb802a3662361c0151b2d1aa600a90468d2f00546af4693802a3412348c01519c11a3600a8cce8c7f0054404460d802a1e222f7c0151179172e00a8cc88b8b0054663430b802a0c2a2dfc015212900a600a802880f3005403c45b1802a1832157c015160d0aae15582af1f15169e7348e370a26399a1f0c28107c109462fc82508b431b0c410459386661c722c6c1791a9515c67218f3f082a3d2a2aec19b09f1155e18f821c8aab055caf4454f896236ca26ec04d290112460898490894b098c1ce4043809a18fa00ac043002911865be8db088bf05acb3b816e88b735340bc8d1a8833391c7aa82c31e411046aae9212880b0ab4797867887c30844189944705e90d8ea6883250f8640ac83c434ba4ba05b216dceff263e1b52166c95d062627420f5c4c703cb1f9442c90408347047405888ac8333353c6e28d1e822f04ecb5487a1224d043675f8e8f02ea3e5207fc1f303ee188a06acd6b1d99018e22d8431244d0186348918080bf162422696fe8093548c9df83a92c2e065c4c4404585c624640a8924a803714e429a8a15288100566c380151ab2006c0a980d51afa0114023c339264d006e00a8d591966011c0af8db300360ef46ce40479a16006c0228d29008e35bc6598061002a356402f828f0091017e0228d29008e35bc0308d6100be1cb2024c0491b4636741c280451a52043c65980d501da1cfc3a287490f6a1ec43ee82cd299e36bc20a846106961fac1b140618466448202fcd9d008a34a408780cf0092368c00cc5490f5203aa00ac0491b46011c6b7818b002a006465996351a1605bc00d8d9d00be07ac0f38db9073a0edc6d58117113a14a46d7405f8092368c6ce8385008a4cd4694405d82b236ca00cc01500ba35840308019038e011c6b780451a52090c1ce81e70162017c0d18d0a80bf011469480491b46006c6ce83851861006e00d806306c901760228d29022201246d180471ade017c030803103ca01746ce80ff021a342c8908405044a1d140cc88971b55068e0ab841881ff011c6b78015008a34a46598233224258d4685405d808e35bc0f28031008a34a408880491b4600141c2805d19665794119872f22420ef44a38d0b1b664fc40ac8d4080bb01740868d0a80bb011c6b780451a52017c02e806100c60b6a00ac0471ade0114694805f00ba018403180ff1a16068caf280b1073a00546b082dba24208949fd4015802a3ca20d1c28f008a34a407f8d0b01da1d143d88741005e04440c580491b46011c6b7801b000a41ac6dc81a31ac20b6c397930b1b3a12940238d6f03ce0e7406a8d7d0092368c00c923119660b3408b845f0da636ba16dc0491b46006c1c2930b1b39068e14780451a5203fc68580ed0e8a1d8401781110092368c0238d6f00be018400281e503465df40dd8897225232cc2a48dab070a525c6ce40ff851e0114694811101aa35f40248da3008e35bc00d80630552358407f810d196608cc2c9838506ca3672086c0450316238207fc18b2bca055c08640d5808e0114694958905b60f8406a84dd1a1503560228d2901aa05740ab84191ab10356659802d05b601246d1801b01aa104407f838b070a36e46ce930b26f635842a4854e81ff0f8402380452b1235bc0f48d290226001402c40d587c20b6c02380452b1234a408981511a82035407f874f0f2a420c2aa43e18aae0f846854557851e58d22aac17d073a0cec6ca441982e2350216dc0451a5201246d1805f00c6103420a84191b5e36dc2aa82da87c30a546c342db808a34a40248da3082a36bc20680472b1235bc0f4811300be018c1f0879308f61aec16d43e18092368c6d58387008e0114ac4885f1a5210646db84151b5e35bc0f48113000a225c8948d590a4a0f8445c45558a4611da2a7c0471ade07940228d29022656242a78d0b2c6a0a3ca05875d0f1e0b5a2a7c29709bb1d34735411783c6045c0f38d7d073a0ea406485a0822f0e240f480050822356408b802d0e5e1ebc4a391290e8a526c39a8bad1ac2001c1478205012e089452a81cf1b3a12962a48362892307a41618724880b0a6407643b38eda05921cecd75231e0e7475b83b302ba337c0af9402876735d41d992f119bd0ece6f1839d1d6e10142488e4b1d1a05f47b383391eb603547b2829525061d141d98193094a4cea1d9c39d1d6e10142488d751c963a340be8f670672) (q (ReplayFast.packedGroup 6 0x27c2271c4c907a111feaab816a8893593c02488ed0db60f44224841088ab084c408444987a20f9425d80130c3a0fb409d96ed1d3d104653f906314f25344347904286eb134c6d4405180a22cec0b2432789aa5b1481440498c220124191c9a707a10aae1558ebb1d72141c75e42fd84fe0d8a14ed3bf0752548a024c29d00921c1c13892af2c0224e433184490669012614e84ff05fa5aac831861700910bf649c801106690a7614e84c900762bacb2784ab05fa29f4008869914820cbc807813925ad0bf6b5487e9228a5aac44389ee85ab014407a42d3a97614e2165cdab24be04148d693b4808b0b8c0228342853b5944009427b833a190429c827704ea18320ffc4ad07ca43520e7c313042208da046c97105e6267a009ca39011a2b240ff8ac5039e0f4400983df09c64dd20ffc1ab159600d40468327039e0f44564801314ea07fc189899517fe084c13d8ac72332325c461884a84f70ab435691770c523ec20ffc1cf011a004c5ff8fb2839f02345648a39039e07fc0ee89950c0600d48288a7483ff06ac565808d159200d453a8327055a073c56381dd03fe2b1411d82cf106a24545618ac10822484ca1e88d4847759ec026968e83ff00d4046832703562b2c30b819b0ecd073e01a808d064e0ab453a828103562b2c356927d154a0b8c36b8ab105fa07fc3e38ac522e62b0a0d5c08d006a29d440d8a3917a20c9c0d5879d158a06747d841ab806a023453a8a3906462b244ca9409228a21749de408d8356023456541ab80265804562803b158e47245608595006a29d4a7194d52c9e0c744f395ff1329023601d803517a101a61388341068a0584af84013806a06ac01d801317a22b2a009c1ab00762b1c01a8a7520c62b0451c806900264ecca7889e7063a4dda009c069147206ac01d8ac7158a004c2b78ac2802700ec8978013094901a60d58995006a29d45a2827f2d56418c560803b158e02341e88a3905a20c7c4648ac30c3201a40248ac480d317f42ca83e500d24d620d5c4bf011b00d425e808d15962f44564819b08c502365648035011a2b1c23186ad0a56499c1938a38811b12ac01a8a750cfa023456292491472195cab3852d2c462652046c4ab0c3a02340cd800e811b113404f93a3101a2b0a01ac08d13ce00d401d801120c62b1c56081cf2d7206ac56241cf806a418c560803b158e004411d81cf158a0cc49a841cf806a00441e8823b011a418c560929d13ce0e7413a8271039e265426a81b509f23c6a11dc03520c62b0429d801100762b1c34c825f04762b1438096010cc611244ca85fd0662405211dc035011a418c560803b158e00444f381ab914e28e2046c035055a28e40468acb065a00ec9d98769158e2b141e896a320c62b02046d29d006b2b2401a808d23b22b043418283105a066c51c81ab158e3ec4ac787af158a06c43fb8ac28357023401a920d159628e4416819b15924764560868323fe0c7414185731112216434d94fb15862b144118766811b00d410d808d15960c1413d8ac4811b279c51c832b04fa0234563857305a2215c4ed87fd075a05cc968931101fa2b0c0e885891562208c92a408d93ce28e401a832b159202343ce8ac4811b182c138916d158642e41e8808f17022ac201acac9132a083c3018035158e023456282630356279c18a902f27a2540c42585890b3a166c561876b101e08ec31380af147240bc42190091092276c34f827d05a2443414e8acb18620b2a0d5ca3908fe15bc5658455158502365648995006a2b1c0ee808d062a279c51c832b03562b2c2b988550e4e49c425588570ffa1a7c14182ad0de22394474882107a2066c3ee85390a6a11340318a151fce58ec55884d9059e0b4c16a80fd03f6567c74e8e66835728e41958333060a11540d59233158508f67e587b72e9102363dc8843201228e4886832b15960ccc7d14035932a2b241ba8813132a20bc4f38035062a1a14301820f1472023413e82cf05d20bac11e91750e4a4324560482f85c60232409c813050646bcac78acb147245f48b992d91585204e4f38ac9205e210c80491af10262b2a01ac1b1036a00d4560437595922b144ca83751472279c1958685062a53145658333243a20ba1bacac506ea28e2417c3332752186496491ad1586078451c81d51ac5208656484ff103629d441089950c060cc426a8bff1fc1208e30a8ac509d2237a22ac283055a1bc419986b320ee492c3b88b3b2bc50dd62fc826306ea11545654375866646448978ac706ea2b0a13dc3330c3a406c9058a39235a09ec1ed832b1b16208c1f6479d89d21c3c4a9885889c71bcc5ff43279592279c3428a7506221e7456586a517a20c8c40d95bf158a023c55884e3064d1e7656489e706220c84945879d228a44fc427945f158a185c4178995277e16240ec8ac30b465d02417d02f159120b690688211595208e2c98333156244bc3e38ac290432b248ec8ac1102646d442a481390260f4240dcac907a2206c701884317fe4afa40dcac907a224144f382ef062626544098859101e2f4440d855b22de16249b88ac490370f44564881310aa1c9c7eb8ac09027534c51c459389de1ad42c9480d89de47da404ccdb1d6a02b466148018bca177405e808a8ff309dc3ba42f585020bd2202c0512b49005600a8404810f0054043408d802a0232098c0150261) (ReplayFast.packedGroup 6 0x3ac02087452dea0efa128cfa304a20d0215fc3f91d2a00647da81a38672068a128cfa9040e1dfca09948304a24f547c08fb71e6634d415f948485f700647da80af085e3ea41e48faa834706047d140af824a041c00e94371b0d00663ff801880ff3e040f481f303de3ccc7b282fb1e1d00660d18c57003201fc67380af015a361c7d58f650a4e085a03fc1a302c205746c3807f286d00667d781a3069a339c0ae83f31d2a37dc06883cf1f0204841918fa900820e2439a81f303de0d7c7b28f0f1f4e0064b0d432387e63a5406881a3017e0f3c7c08121024a4bc419180050e6a078c0fb8c5b1f6d0d361e78f811f5e04840d18125078e3ea421d832328b250bc01280cd1bee4bdc7d583b71f4e0d341af8734878f0f3c7c08faf02420e24016804107ce44a43a283f31d2a068c09292f91bee50bc0af840d078d0f9e1e78f81034604940f981f706be3d947db83e70df63eaa1e3cfb31f5e0e240208093005a3e040908b6b08720ef4961873b0a1a3e9caea93ef018e0f1c354820510f90ff60f181f700f20ea47db41fd83fa4bd48dc43cf879e361a1f9c3f903450f9e1db8fa6879f068ca1b801d2371068e0d18479034650bcaec8d8686bf3e040f7835e83473b1c1e7840d085610ec7d78fa900820e2492e8df7005e0f9c7c096f519ce0fcc0d18f6502ca46946c3435f86be3c3a1f9cfaf07120104763811f09fe3cd41f98ec71f5e3cd47c08df7023e0e746c381f32502527c3a292f91d290fce7c08df7005e3ebc44e8fb72baa07dc96143e7adea49749d843cf81565bd4673432387260c8c97b8faa878f064c37d43bf9f021d84673802d018e315c1ce80ad03e60f3c8948fb7070a0e247d38faf0a5e04cc38e8ec5040a3ccc787887d03724b6c2a4828f1a6a241ca8e922d0d622d7a1b0c00f0a650d7e7c08c5703d207cc0fb8f331eca15dc7db434d808247847d4432387120e3c7d4834f1f4d0bee10092f485430b7cb07805a853704ac03c4251840217ba127c3a70a5e2692058c1f5016230c2113d73508ed08661d39304842f2e5c1f642159a6205fc68c42098d620ab417187eb0db107360058ae0822b1f1c07e84e506de04520dac4010c224e620d9c1092a5104fe306800f0c7d04f636b86d9040a11cc0ca868d0691034e19284df027614fc32986470c9a1954afd400b8902002c541803515ea06d4113858901a62bbc6ed8271012619041ea9579259e530a069c00b150627d42fe868717aa120401a971915e9002e1278227001615344fa81b30a9600c40da82250a92444448880d304a212c418882092a561224425813d027e0ff40e640d3922227d411381b5001641542a681b30a9600c413f82250d0e152429d86e701a61cdc1fe83ff090e120c128827f0622082417d884b042e07363de8723077e0f1c39d80af012d034e48891110902193c0e684b10412123c425813d027e1ef41df83c7015e4fbc39d872307920d32005c24f2222086410a82170b9e27d413f86870a922444486825109620c44104884b10922da43c0855305420a6c1af81190016034c068848e8017002c9fb42518902073210cc219049f27d42a4848110860734104c4b10622082210cc53b0dce17f487e41cd84322bd20dac549201a27d42a484810022093c37584bf134606d457a83151e1a073499e813909c654aa127c9a3002227d457a831513ea06d40cd84ff044e152425885fb1bea24441b0824f08c62bcc2ca805515dd093e7868ec322c64eec7af81a31efd08a626d865c844f089c2f989f50d0e1524240821904522bd2125c169214a2212114c4b10a8e58e2113c9f515de089c57a84b117d2268c114831115061d44b14422989622fa44d182710c1617f4343853b0dce1bf4425884316d243b40d8824b041a43f2113c5490902086601a8049201907fe1f28a0e83cb13fc37581ff03d500d601d801103ca00d410c853b0be608a427f86db254a4b94113899f09c20fcc82e8a42844f138407fd1690b2a17cc29d960914be1c2c9738859071e04845b4880f117e11742a886210c4603fc3ec83e7044e21bc61c4229809200ec00881e507a208642f9853b006a1b9437583e503d644743de880f078a0f0c9b882290b2a267a10cc03503ca0864024801107a21bac1f281eb21aa203c25a89988433004401a81e5007613fcaba86db254a2b7470e89990d321ee4270870910b20c8c3b4819b097a175432d870304320c7412893e283cb004401a81e5049e0c8cb5c95750be253b4a6d8adb0a76290482e83f3841e1a220f2c011006a012401d84ff098e1bac3fb906307e62b744cf853b0bfa083c45f81e487e71c043319063002200d427f86eb00921a6440689992bd614ec2fe83f310b204e495688be901b0044380866320c64eccb008035098e13fc024929d101a0c7490e8307039a056c27c8cfd1f6a08cc78d480d80221a6427f86eb098e405a3fbcaeb133a1a6430284c70e12598c42a865321de467a3dcc6810cfe27aa2d0c5950b424dc23dbc221028a0c223d7c4012bda0052098c52102611d9eaee8b3b02d11bae25683d08d3716242d585c314f5190e3f5846d08de1b4c2d893cd0c851a3e010801d01321baa308c43d088d0af692e81648093112494e84490c22269cb2780490646086c95795cd09f2187433190f307da3f64a8781551dce0af46de456f9422))) (q (ReplayFast.packedGroup 6 0x5c0458845084a0cd4066830316c20eca066ccd30589022e0478335011603160a484f8811709dc13a87b30dba1dd4a3c808b066a04042a086b121e64cf42f68221005228341ad408b84ea09dc3d986dd0c6613cc316808b28d216f4138801708760dec6698021004e0b1411183032a51019e00b8342809f068c0664017867a03141568017236203aa00bc017009e019c0cd8a6114b212b408d4017809e005c19d80672c4a2912027c0c50326035c027801900ce066c08984b30237046c8138db282370cf4062935b067605541284113945a0c4c4bb40c5809e005c00c806703360cf419d811303f6068c90e92c90b3252c40a8815302aa046c25780c483471bcc0d18315062225ba0fdc977062a272208dc9c7062a25d2089c04f002e0064033819b067a0cec089921d259248842cc94b102a2054c0aa8a6114b212b40624113809e005c00c806703360cec12f80cd20c65a94a7183d1022653c45204113895613040c58e1d07ca1fca066c97d14660c3c4e8404f8326005c00c8067067a0cec02481fb022603344e8804f1f060a546fc925d057d044e0c9868d002e066c19d921d2592166408d8141028a482ca5e80290cd619dc2f187972bea0dcc22340cda25e41a45148311064a3e0c0898f3d020649740f480cd267637e20fdc0670676005c89790690326006419e828f01ae4d6c08983251451013e1928a32802f0cf400b816d009e03ac0af94d482db573401a404f802e418c02791630032019c19e833b138628a4806832902d903160928cfb1e3208cc4ae404f8092005e027833b0336031400b901b248e44d40aa8dd0802f013c16b833b243a0064033833d03f652c4160816d12ba54640ae8153002d0b0616b801900ce0b0416642d7867a035c0958918859b019c19889d285830c54198897e83f70cec027921d0032019c19e8a710326035ca5889d1066205b67c182931e25013e0278067067a0cec0b6828f003207ec51a8113818a3e0c72e8f3d022607a416b878f0e824a0c6fc8151014a4c9a0b6c04f067605b415fc15104a3409c993416d80ce0064027819b067a0cec12f816c83470b344e0416daf1a0cc47c18e5d1bf2110414a80cf250627244e0933b0e8e135410981e90f2a554c16c40d7855a0cf419d921d23fe426c141921900b638a43e99752809f013c19e935a809f013c1fc801901ae046c033833d06762e3419890a5002f3a6c7c18df9002e034414a933b27ae07a479e404f83460fe400c80d70236019c19e833b04be09c492e935b009e12ac0b68243002e12cc58f404f844a013c128928f15520c9455785f510d6212c40785a88347066c00c80d70236019c19e81a284a30cc4027cf831f8a3a6c0af81611bf233ac49782952bc21d1439e804e83472984516935b06222722092ce0b052a3e4a08dc33b01bd035e19e806701ae03ac831819b0092458c08d815509763f6427c8124802f37e47c18f13002e3a6a092cea91c1a3e5400b8f1a8237031402483f9242e4eac0b640d7824a035c0af94d501e903aea0980ea80cf019c92e8151018a0cf419d811b264e501406e41878df61e1436e411b85824f12075d0632d56067a033c33d06760cac033921d01be03749e240df87f2046a033c0df0076418c195819b067a0cec12f819300920f446f582b101d627c44b0869f041e09442e281870b1216b403389ec830f037c19d833d03360cac831803b00920f446f582b101d62584128960102c2064c2e2962113e2061c15f83a3283a068a15fd3451fb24012128cdeb018a38a496a9599246e0dac0d192f102a602740b0801d1e22485c69c41a3aa32412a0c3d06303360cf419d94f129c601240b08e2925aa37acacc836b282603ac825951912c1037e195833d06763e0c00c832b0346066c19e833b01be094414a89d9052a061c4f1912f20d248cc53d418783161a94a6984d510b61d4c15f8f3d0586061a15fc25f03a245f406e8dfb1e26008c0d0820f242e4d0c72e92f32505037e0d1829502320cac0cd80c506760afc17d80df22fa03747898023034207bc90b8e5d25061d143a387610f2a4d0c16e822505e62e3206fc0df242e00740508d9485f744bc8348f3d01be07549698a1f141256c410e85e8857f0cac19e833b04a307ec9ad80de83f338f41198cbe83470cec1958df882eb0cc41958a6e81bf037c72e411b860e0a2c90b40eb9b9e37ba070c6770cd611144ad40df85863cf206dc6ab22b5006606d80191cae3a5406f81711d8d037e92f8d8681b746b46c340af82ba48b4677407f803a03d200cc07f1d8e00647da8d8702ea037c74a407fa4ba03ac03f8fab003202bc06d8e9502a6055467383bb1f65036e7d78df7081a3eac1c98fb50a0e326a03fc0db04a23a54057840d01d63ebc09280191f6a057c0b08df719ce046c0689217004a03841a98fa725f2068c1c787d50e8a3e0403f82b503f2575416886fb111a4a041ce41f981d63ebc06d812502be37dc08d81611972339c1288e95018e02bc2068f8107fa005c78781f917660e0c1d484371f6d07e67c08faf03f208041028f33073a3edcaea803f015a0e5c8bc40db84a202bc00c8e951f6a036c7d94251833603ac7d780191f6a05547d9850107a1036e09c80db090a004a075c125015e10bc2188fa905f60e9c0638bb3242e033406b8df7057e3e0408c82510676) (q (ReplayFast.packedGroup 6 0x10bc02585c103b205240a2816f085a537c0de82a30d2612fca77865723462d0c693442d829210c20ecc249272a37c42ff821b2bd20ff4a389425203e43cc02591bb0d7207642bd95ab088507661fe8249272a37c478585ff043657a4a389425203e43cc217804b0d7219a432d83390de2052412c814502de10c4a6f842d037a0762218c137097d012e8be833900961de2217d547025a0bb2025c6b7085e04d4954804b0b0510be09b8291029212fa1fecdf106660ff2212c56f187d106e1fc925d02dd0ffe6818d0102f234221fed5c724150fce096956487cf46946d94163af025d94bb64147812203d62588012812316bc57a4015825e09d43c2809107ce00ac23a85c50756005c9c284dd08ea0f449f3812f0852108427c87970dde51b40a380152ac902461f3812f0b8a0eac13a878504ee423401584750122182492e86392de645947e68700812304bc2e2802b07ce11d41d583a304ea1e1413b908d04e2058c25f84010dde056409788d7270a024416b84a90852005407a8b5f00461a54a588c1a87cf005c371942f07ce056428e861287cf1b8ca178275025e1e1400b83e71bbe005c13882772a2614d402684fd2b420cd21f3c12f0b8a1b8ca1782750f0a09dc1d588d704e20f9c04e801d01ea496c1f9806704760cd21f9c017066e47d21f3c01702d50f3e026909e879300ac1a343c7801e14e21dfc19d06be0fac1f485b0876712ac015819d069209ee0ce808f05d60ba413d872528820d7a1bcd1a502d509ee175872504f50db6885852b08c61474a608af5011e12ac295846306f212e455d844d25c61a8c00984890fc61f3c20d836d254203a4573437986f214ac231808f097223621bcc52b08c61474a60808f162212e4430435f886614e21a9c0b5015a33ca1a6d2cd10864444b8d43418bea034a19dc5290a5a003a196c6ad2c090bee2c3943f0b010b66a9d84fc859b0ca453c408d811a26020ecc35b0051036e0158d1c81af035c3cc80da8227084c0ea90cb03b1036e06b9177067200ac32094cf0db9035e16686ad2236044c27691af005600ec06d853b0bfa00641a480d706462d9216bc40706b5036e16681132ba21ab488d84ed22ee0c743b6802b00760b5c16c80db0c022664305916d05f612cc2e683238dd24d8217dca5d1602068c59a40db85ae0b3437481132ba21ab488d84ed22ee0c743b682110c0a0bec52e8b012c2203f406d8de916690bee166803b0eda1ab488d811309da0b5c16c9177063a12cc2e694d114d21f0a16cca6716725b3c42842d7859a1db4015803b1a3a0d2406b899906260c3c50b42cda35e044cae886ad223613b42609177063a185c3b6802b00762a041668601145e2a5c54284b301fa534434d87c50f861f2c320965926e61eec3938755231e50544cc904d0dfa062408482312a3d0b368d781132ba21ab488d84ed059a16242d58a7b07a2170c53942cda35e00ec54081132ba21ab488d84ed0c2e00ac32096592de21b7493382cf07a242b44c082cd13a9044e015811306910b36259894c8227035c17191af0076044c540876d2865044e015803b022634741a482e905d6035c16682d70e4a12fc45795c52aca05ba16bc113007646bc0158d1d0692035c2b0813b05d61ab488d84f30c821b4c367877505ae259c098853885af3b4c312815b16763db2166c02b0692035c8d7803b09560b3432086d30a723b4c5b242cd805600ec1a482eb05d21c945ff40d785d6185c01580d68227004c16684b102250b36089876d00760de429d85fd13362912089c0130d5a446c260813b245e4a8a06bd53b2cb2044c06185e0805700ac02691768167033c8824041808200fc79f408b8cc63d72015c0d70116005c13b8275016600ac01d84bf059a0cd415fc149057d0b36059806685830c7403342bf89f61d3a10bc51f042d06d637781b48447198ca1a41fb8dde1eba08bc321022d070e19b87d683470cac44c411385c6044a0cfc5eb1001061e30b93be82971ee4948406780ce0d02093c24919c9047e37390ba822709c47f44101ab1235f206bc01704ee09d4059802b0116035c080845f022605a427d84791755046e0a08334822709dc13893ab2a6904060598017068609dc13a80d70056022c279827100760ab4080942f025e48b42e287f9030e19b473c8b7511ae4e149b194a902d6139c19a84fb10522ffc8a64101833e16cc86d40d7802e02cc13b82750056022c148402b8c1a00ac09386dc816709d413b801705c602cc06b860d038618fa075c1450051035e13b82eb066e022c138801701ae03aca89809d25d6007408391f481af0bac17184f301ea2c6c00e80a101ad03ae13b82eb011600ec00b80cd02ca4af45d540b385d60b8c19b808b09e609d4138803b002e1c943c286350c5e0a445a98b850166035c066801911822e3206bc29102b2566a059c4bf02960524b71408b89e609d413882770076005c047874b0d621ecc04585b105d616f43d08edb016618d4317839b170a415c43f90a5019b0594a85816e81671ac413b82750f66022c17587a10cc616c4b3890690b7a0cdc47c82710e9646fc047840d0076005c46b901f0166035479a8b8d065a013a059c6bb14c62d947cd8ec11f3a3c1c7968fa1023e02cc01881f1007e515a045c017068609dc13a87b30dba51a42de86330c5a1ac436c827109e6) (ReplayFast.packedGroup 6 0x27bc96093ac88770d8c024830500220b8421d96212c4a290418e8595145225c4aff89c2887728ac4ba820313cd0c161828363a9aa12ec0094305802200ec2208305239210ec1e887052066176c330801328ca129c23a813906c63b244058a8486c70a041b143058022012425d9063151e0c144ff4441a9c2004a21dd1c914790aee15d902885c300ec2208ad305c2110c024843a888b045c51e444185c2012401d84bd0882267a170c16d05c1110e01d816d14fe12ec8318049088614ec62996ad1331110e25d946f04fe00ecb7985db2066198425381390be201244cf96ad1bcd1106b568018887700ec4cf906304221ba401d8add002611f4398430584062662170c03b14fd014e02985b0857f3c1478b86bf1e390aeea8d8ad285733bec25442b7ae12584a14dc09f026d080e187801881b70f546e5850b0a0e372200dc01b006e4ecc1af80db1da60f4a06dc0370036069c7e5828321e60d7c9d983d12a16396200dc1a72a12036c14180371f9643cc32082ad0de2080c15a8135296a006c15b91ad23a601e2101c12f296a04bc0ac847b142a14d20d3c20301e60ae4101828300b609dc01b82ad034e43cc8d1801505350ae613b8203006e0a0c3d48ba9066e235c92583ab0537056429c88b084070a0c15682b505722ea417081a78fa6069a0dfc20f037d067e056938c806f1f7401b819f04060afa0e4c2e105be01e201bc19f040613f41568701006e0a6c84d8067279a0b842f09749002e072214dd18f033e080c27e812305060aec8798613018e005c19c97491232016c1d4820505350aee3ee819f04060ab4380803705760ce425f829085771f740cf8203006e2464150c1510575080e0cf828306665a6c18293c72496019c90c93cd0cd217b417087e700f249a43c484f4839304dc25f850507a1067e0cf86b52d35067e0cf828321e6072406383eb017a10ec86c820309f239d2101c283033e47aa0e4c283033e43cc0e482030541072621d8283033e43cc86c80370e4a01e41cd80c50885067e21d8283055a17b4110821b043e1a4c0cf80c908721f4c03c81c924d2016c15c8029066e0364925419f850617942ee843b088211140cf80c7067201e4af79748833f086c2208303033e0884a48848392360592222c3a90c75110621d82ad249643640cf821f04421a4c2f684410e4a05240a0802924d201e4063870117fe12fc6a94441a4960a0c989820382a224cc10182b488770b840798918806f0a0c01b903f050600dc15a81350572080c3bb4037850604bc21d80370eee0a0c097843b08825d2410595ee88830a0c8798151054110ee21c8784806f00dc14186c72e9210ec8794037825e0ab401b8283088246cc10d855488831104222843b24b51116141812f055a08841818691049e0864a48816a8883492c21dc15101b510e61039208886f1dd432044319c5e3652217c4ad07ca568c0f54297877e1b7210accbd052e33320c0c215030606046864425a98247dcbac440b8a6e0daa1fed21d1a8d0656a758e90827b5d3c78082991efd02fe05f804b043605b412c819b02a6058490b830921e61d3c199866b07a22ffc3d888751ff503866be81011a160a544e140bf809604f409980bf043609640cd8153216643cc91b80e108e904f6025821b027a054c879413d833619dc1458289027a1d34025939d00764bc47ec8bff1b6104f60b0804b8bfe012c0ca81a5085a0ff409e852b097d04f62ff9395049210bc218840b260e509403b813d097d102e10d86f121e619e459d842508d211c4205813d004e31d2218c6d106910ff60d2819507fa117a217c6cb06910ff69ca8195085a10bc0cb821b2bd25d341fe8fd92b5633b2217c1a5032a066c22f442d82921d3a1b4c52b08c5065610d939504920da4a12842f04364e541248369284a43cc0ca95e90bfe1fb40a48417882e26da1b4c349032a012c10d939504921504879815102aa24641b48cee832b012c0ca86dd04924e5410d842d284a10be19c901e885b086caf4842c832b092410283a9043657a4216819507ed10b609b83ec884b126425f435783aa2b8a15dc159052106960258d1d009651ac0a894fc824b07cc0f48f2280970694025891904360494335971321e5069610d81250cd643cc0259713034907665038a5b05a22cc20d2c21b024a19ac1249395057643cc02583fd06920fe49e58019073a35f40a4819b1fb238340d28e70837b38347388f95034b44647a64125843657a49ca82491be206f415d87790b820694092925d03b23ffc739817f1d550766092804b2e2506f609283fd037a09220d2c21b2bd237c49ca82490de216240ec87790afe0aec0d282ad29fa243c59d835701d5076609283fd043657a49ca824903b210940ded4fd037a243c079815902a20514349968b0f6907662ff821b2bd209249ca804b024a2d0c14782bb0692054499e81cb00ee057c0cd8b3707ee09842164125843657a49ca82491be2012c48c82bb0ef217040ec8259024a485c00c8e73073a3e5c7a791191c1d049612c8249272a37c410d95e90096246415d877903b2062c1fe85ff16861094342819b242e006459b839d085a187c2599197024a21340aa872923661d3c39c851b0cee4e6c209442d9482257c9468ae283b30d24025c3fd043657a42ff8df1272a09243789471284a407c87991bb0672))))) (q (q (q (ReplayFast.packedGroup 6 0x1e22f3c6cf080905f683d8d130c3e179c69f817d2939179e689907b0c3e364a22dc45b1b35177e377843c8bab007c01185e689373eb47e98cf51fe64ba478a447d89361dca008c01108f9024600880908ba700444b441478022051a20bc011082d033600880cc809f004402745af802216ba2e8c0111425173600885d28b9700443d545c580224b1a2e1c0111cf9170600893688b670044ab545ad802257222d0c011167d1666008896682c700440b145878022542a2c2c0111719160e00896b28b0300445ff457f80224d2a2bdc011129115de00886de8adf004446c4561802225422aac01112a9154e00888c48aa30044519454d802229622a5c01114a1152600889ba8a8f0044555454180222c5a29fc011151514ee0088b2e8a6f004457e452f80222bd2296c01114c114ae0088b408a430044538451f80222c0a28dc011169914360088a6c8a1700445a8450780222c42280c011155d139e0088b0c89c700444df44d180222cca266c0111695131e00889d0897f004451344bd8022281225dc01112d512de0088af0896b004452244a780222b7a24cc01115d9123e0088ae68917004455d4487802227ca23fc011134111960088a80888b004434a443b8a123d02056c0ad17050c362e5920708ca0c341d783b1085f0a2c01444078dde0b52201c0112b290f4e0fa859e860b02f459087a0857b150c97882bd083d06b697890271be10256008809513ea06b44ea89f3060a0f4c22a924913ce0d044f74305802227c48a389f2835b00444f989f1012a27d44f28305035a0f42182c0110806270c4ea869f0882004c14084ed23ee1f1c4f6409593e202544e1413d827a3752073c16b02de039c182437d87e605ba170d18f24be14e2169d49f279614e2151c15f02a2129a101c011097d07260058a18830f133c2648afa8297134c58241298cd61b2c15a41179f863f1c2848ecc81ff04a45b9408d89e21112028c0d70c2e548c0c3829d01fe3fd416f81c9013620640e280510d66171a028c2ad0dda446c04684f500a21e0c20382a281ff064c40a83a8811b182c34791fd055a185c37695d10d26585c84e8b57018e3dec0b24049895e04ec26487d1108658e4324864b252a122a01dc5f7085d00d613f85d08023023425e80492aea4a9401d814b00220b4c101848109fe0b8401a819b2d72006429a84c1087603fc08b420380920b4c243957505c2066c95284bd0a7214d422684c1006a0044b5c820313322a3ca9689fe8407297c5488a03040626aa169c4bd2c9e121c01a848f0a4e5354b5c837d2b8a11fc0b7801d05a50df6b5c84bd091e149c0b4816b018652ec1be448f897a5354024819b0a66117cae280c302d204bc1be448997721882243c4b72c02012401d84b729aa066c418848709d6050c169816f19ba571424442d3aaca54d41694489a9de0f1a243d0332c921c121b6c36d08651216290848481d31a9c07444858a3a003a1ebc69d07ad106e121915e821704240858073004a008c85182fa87af1a0413f83d68697106c1a5447d94de26f45a896151559115627584b9271e0fe425c938f033613ac5d7936e86b311541ac8ee688ab060c0bd8e3687f30fe4a07813687530ea4063807882e705cc289850b1b5911262c485950ab628f2222c6b52a0a07ea221c88b0f0e0eb2220c22907f65582208cd251a7905fe0bf8d2287e304bc346439f8f1e0b721b1c24304022e3c8af42cd86760fb2108c6af0b09079609a86d327e5001e00392fa835f055474541739b5214246d2416d81e2059208bc1e5133102360b6811700221c1c01d82e1246a02342ef8609035e215c4ed87fd04220bcc4ea9311247e162476496cb02e629ea108c01114522204b108012835f135482e92c5065228a2046c2e1002205b491a81170bee0f9417080110d3200ec26a870910b2203c3108595089202340d781e594f20b34b6341aba42e0e7a08bc16d00220b8491a801127660b8408b82f314820b84008811705e61a640d5870910b2203c9b88595147a06be8cd81e5002506ae2688010822f004415682e10d3206ac25d919b0dfe176c2f881af022e1304266872f09420a1420085a11509045e34c870914f2045c42c41af80224ecc38385df05c106ae9d98a7d002206ac00882e10dd607940f58a79022f203c8214011835e045c008804920c6403208bc1af27662bbc0d78011022e012495281af00220b841e883e51506268c57086e9042217dc4084117a336004c5418049035e4a941e889a3022e291a0d7c363035e004402483d120c60fc49d994f1063a013443d8589082226642228a7888231b9c29d85fd082227544c08959254d104620895ff022e270a208c9612d5204ec13f905e87e310440d7836320c60f4402486e700220b8422085f707ca0fc400c845513320c3c4f544418dd629f44f7899d179210ee53e89ef061e2672208c1af06c60f4402480110822290453e81171339104694c85f1055a0d8c0d783d105c20f941f884110b2a5aa49cf87e48823418c222893087e300ec1b183d1002210421b1d2a506c612f4a714363809a00ec02484bd03365ae449d834909de3a44b488cdd07e216fca728538835f11040d7430581b20a920d7c30505c200ec1e8843b06c6004c25d96f32c42589481994650bb60fb433084751da6129c0a9833908860f940d78cee8887) (q (ReplayFast.packedGroup 6 0x1804304831118a6266a001d035021e066c020800302c22c641298e791fc617ea001c19b0032005c1ce90350d76043c0578041049e26941c183ab074637fc0018f8d1f2e3a3c67181f50c3e00ca001c39d06a607cc139829502320b743c787930e8244a400193ec84e70e746e19533006632f20ded301073d04966e093391c9d043e0aa819b02a6093c9a940f99632077a05ac19b066602d407c8125267a05540a4810f0be1049658c90a281f3066c19980b525a602bc00b8041021e03e40de8018821f0ccc0cd84fa81f33d5c6f08e491ec23c8c09282952ea902d6260842d0825021e0208133010e436a020c19b285202d423a801901f204cc00b839d016a02bc32e8339059e1aec36882e305d2065c03c908d07060e8c6ff82731faa0104978924706a628d43198fc91c6637e48378fbb021e15b41e94273a2fa428c13990c3243a13ec2c28a350b3213547e340f9867244bc00b8610816b198415680170cba0ce400c80f9016a44bc308d2230d0d02d651a80b481f31dc492592230c2102d600b839d0c82318c7de8fc91c66018c05a839503ea290472e803d002e0e7407c8689182e33aa344c15325e24c9a330c1970cc20ba491b4687a4be3f52330c7b329bd197610581970bd1194e2e283d08c9f5344967904c877f1b4c1df464d8c96015409880be8c5310cc8014227855a00aca848d1d0266089c31446258326065c03c45ff89e2574c8fb8bb08b9b53d442c970a8b6b0b8c03345a981ba4cf419a435986b216d229ec4cf2061146e25884b313f91376a7e892b2a8e49ca21ed71f00250f762578012861f13d426e84f885eb056c31242e59b5e144c6d542bb87ba14ba157c8731d39099e0f490ce82ff36c40bf8d3a84cb1624b95418d80ea01b423782e4831311a40cd891e82eb409c9788248809714f4412403b807612ac38c804b01ea14ea025c03b096212da01dc2af04b2097c01b804b0a1a0994133832b00762b4c2c9872d0872142c29d81390d4a219a01dc5f70aaa158417783e5007614ec89a81490e9e0ccc260850b00323f04324904f063612343d2403b87ca17dc17784c900760ccc80d813910661f9488887bd0fde5b6428b809303160ff419f403b89920f942aa850b00321924827803b0636063461c87a6809706244f8886b109645ac025859305e9012e157817504be06244f8886b109645ac4219009061e21343949111101e1ef413282670576096421c819b00960d246d99691234510e60cd88af026206ac0a742bb8bea2b4c15d951b07820f9459889570c42145c28a8ad9072e17fa187c72d05eb53445694189855e47fc18e91d904be483417a84c115e60624814850d147a2154ac586830e4e03d4b1c418984be0abc17a803723fe0c7490684c115e64ef442a818915a643bca7e81392b16552c887801285eb53f40d280bf25e2055c17a89188313483457984c109fe099c8ff831d29fa04e414782ef277a216c3a9830f03121d5c3d1831700310c3e35294628313064407c818885eb53f48dd8e74855f267c01bc263073a409c30e8225006e05d41ce82f500320cd419b8017127e0abca94810326ae0a2c4f890f3062a083428689290a150abe30e8225006e0abc0ba839d05ea0cd400b893f21b239d40a4813109f10bd600b82f4855f00dc0ba8225055e11441ce82f580ce1874b9080bb2d22318c4488ddf055a10f2157c037066a00640ba839d066e0abc286850b041e4434b258858855f089430e893f25aa0c544f8828300b610e420d8079084632cc0648dab077636ca01bc037055e0c3c17a8263148623f457242f5841e098c2fc861914860c7cab782f4861f00dc18984b6855f00dc326863915a61ad4359809f055e0c3c18989f10a1a146c73f831f03aa171479b42af8d6600dc17782630c9a18e456982250c3a17341ef84b326c900de131864d0c722b4c2fc85a9103e2074393876f14fe0abc01b89f1205e12da01bc0370e4256cc27a42af8d6a0abc4f8902f25720cac286464d809a1292325c0372d35192626a90368c7f013431cc9230c7204148d6925f23a9114600b839c80cb196c22880648c73248c0cd821e801f0b8492f800e87fb47fca3883fc8c13286c08a89f88b27164c19992cb033624d2273c60909cd020e0cd8082806f0ccc01b4623975e053a304ca41022a13322b1c50d022a146a10fc805086100de31c8623033619ac80f866b0c12188c35986ad0d6a19a432d85dd0bca17b4110821f0e3e019c1a28131028200a431f803725aa43d4829837f2d06158c1b5835a8c7f081cb4a46398cd60c1a319cf83274a3972311c6b50cd60ccc183814909ea49da308c34527963f52305c14904051826199920a88d73ce432c8f3a806f0ccc84d80371f96006c19e806688cf026cb7e411583aa0452025c15b1bb6195c242800f08d6119c346804a8bff06349614405a40e0c2418385e504420a2c75240af832e066c05784750bfe1bb4356806705c61b4420245ff88ea057c057812b00ce0b8c36586d105aa1bbc99b84130be117f62d683d0815f057c0a880af06164b2c2fdc41309ee17c2045c0170f32022c5df45f3895e2f0a057c33502be0574916932302be035cba680ae8be316047fd40c381860e9c2d8405780ae0a5499c845701dd0d7e0cd835e8bdf066c0b445eb8f5209c466e40438c2e010a2f4c3ab026a) (ReplayFast.packedGroup 6 0x2e00e801701f2504400083370016409c00b800101f2016c0f4917d1d65016e00b8cc5005a4c0c02d8ed9007a000407c80190166373403a8ee900f60e1c1c68ed11d9e0d3c985407b805a016414783b701463b3a03ac0171db23314981802d000203e419b8589072a428402c91ab051e0edc00a94b11d9e4b54013836480b700f4000820101f2006419b80170192523413c8ee903ee02cc6e680151dbe46ac1cb90a080630e0c1c98395071a01e47348db91cbe04bc2af8f98803b000419b92f1003a45f4080401da5e2000405c801d01f20064018805b02b602040ab949128724e1c83683e71a1636ac6b78511052a099a02dc0172a5100c6ba9801f1e51007600b8001066e38dc00592f111c2000405c80f900320cdc00b8dcd2c36033c88281f703d23ba475985a320d9002e996959e800303e400b8001066e002c08c82ef01fd002e00b80011d5a00641198cc525e23562000c16701f20064026831d023a05d4018829303de06dc02d8001003a04e48d280ff02920bbc03a80050466002c98687331c821e9435d831900f607642578bad197a056c705407b81f200640ba829302ce06dc02d801d01fe0bbc08e81ef234a001418e804d0272052403a800b261a13fc00084d5175a13e47064075897625b44ae831712ca1a943d187f52861002e0ba81b700b6007407f82ef01f20064149814903de0474026831d04be08ac0058319098e12fc25e87a50f46443435284e10f221d7c3ab88571bf60b740c887fd2816115c33f85970d81002e0ba8019046a007400080f90526016c0db81ef023a059c026831d0292021435d809700f61a7c03a80dd03b2068406081910eae1d7400581ba818319f422b84af09921bd433a884d072a462204bc67d13a6271c867869906a10216026811b234a03e408e8019066e27c416e802b0f1e24fc3a081031a164a0c092407b81f200640ba829300b600740a4804d234a00040db831d04be1aec03a81d900f6288404280c1012e0722060c04d04be28948f48d0b095e03ba04bc5a31b7102162c4859b0b2e289450c891d0cb6515203dc591037d007602685a9003901d600c81750456097c494400181f200640ba829300b606dc08e8167066e005c03a801d234a055c0ac8cb307ce08cc25d80010966064203ac0f900320a4c02680dd0b520cd40d091a502ae0bbc6598233062e4ff4083405b866e016c14180fe803b079400b8483003a059caa6401d81f205d4026833505de06dc00b807b012e030407c8175002e06dc026833505de01ec04b8085044243cc331801d03ca001437881672a5205dc08190b300ea24fc162945506ce15e4032930c812f00640b2809724ba08cc08641e5809a0cd417781b701f200640ba801701764bc4050807b012e08cc660816502e249740fc41b7a04e005c981816728722e54026833502ee5714a944177a83249740bb830321b22bdc49f4177802e05a45c7833b25aa4c820bad0271ac1059e07c8337002e089407f82ef02ea00646b08293062e1e943af810725b60684b3c8d6e823300647568293062e1e943af810725b60684b3c8eb2812f0a4c18b87a50f4e1d7c39e92db012e335a000c01905261d5c4a3875d020e000496d81a1012e59e466b410d997e05c46604107852607bc0db40ff809a0cd207cc33701f2338c9788d7c81f30cdc62380171d7e03fc08380f90ffe095c7c8850f1f26085c6be40f981f2043207fc337002e03fc083ce4f1d7e35f40b891a51d1d03fe19b8019002e3afc055810703221d5c4a380ff04663c14112804d24ba0cd448c94b1003e44ac6be410797764974ac640ffa7de3a3c07cd1a51af902e6100841a809f18e4897917703ea013c05c809f1612293407c9710817344bc05c8b7b03ea046434381668173005c0fa9027043d013e027836f017244bc5bd80ff009e094c0fa927509820f7c12785890b160cb451e81d52cd103fe05c912f16f6013c8bb810706de03fa083c0b90d5a44bc5bd825303ea1c6c2f29177295a503498f82db1faa1b74331801714822ea406a831f14f903fe79f81d5148102e60fa86ad00ce1b4437680ff015e059a027c1f50c72013c05c81e500cd02e60fa804f0d5a44bc8bb809f099a11341299275098241cc50d868523bd01961728d58809f0bc40fa86ad225e1bb40278065073a2dec7ea925f068e1b3c05c8ba104aa07f205cc6cf17422dec2b840658d5a094c0fa86390dda227400b80d500ce1b3c5d091c302ee169a027c6dd0d5a1b54897825303ea1c6c8bb82eb05d22dec027839d1faa019403c80b9017a035412a8f4b1e8e144c759406580e20292027c2ad0cc617948978639002e2ea400c8a7b009e01c496a966d020e0a34050801f00c9013e00b868d264a013c18f80d4820f006400b92d5051a0194011810703850a36166828d01a90bc612981f50d5a1c6c2f29177225e52b4a06838106fe4c7c16d802700ea1b7433193db1faa4b5400b8ba901aa3b4c00c806514f60a3617882f484a718e41e8424f87be0a320fed0af1f7507d60fa912f00ce488c0b3925f002e3f520fad25d2b6245dc897863900ce07f41758bb1020600740538fd5002e080c0b44119a74a5b92087c4e50a0d022604480a0816b00647c28f9719c64ba478240af815e010403340af832e02bc05a9035010e000c04f80d71b12477452084e714fa))) (q (ReplayFast.packedGroup 6 0x68c089831106261624bd289ef133a156c56d408180f6126403a938308ea2adc5758a4101fa001c53e8321088627bc0918e6880f701ec003c007002501ee53e8075156e01d4520807b01fa084c14086ad022a09740e88ae30c32042c17d931b1a5101ee520808101fa1aac03d8aa9148229f45778281221a215c4ed82c9059e016a040c075156d01ee5208aa900ea126455b8a7d15de0f4435094d313de215c42a89db0e4e0b9c91c899d00f6475c1ab407b87a2020424c40758026290403a845509320f4457794d310aa1c9c0038a7d179624144f7807b010315148cb407b85c600fa03ac45507a2126403a8a7d00a601ec09c88f313de16cca79407b89322bac03a8a7d08aa0f4440b9145109e466203ac4f106661e3202ec5b50002347201fc6b10d16019c36c8fd1000200fa029c04f0666000435685ff28ca100427895d3124e47dc22591ad27d606bc0ad834907da032c029405b833600c202bc1510061015623c925d02d100c60188348809b0ccc027403f88da1e7a017d123000235ea016c0a7165a008417d402b9b96036c70085091b8d007602c8018802b00ac016801507a20074000801700b60cc42c394668057000400b82bd005a00ac00a83d1003a000400b833101aa01ec23a402d802a0f4400e827104ee000400b86350c5e00bc016830f0dde2d84066925d06623b747e2858704a100b6017801507a2007400080170662045a00ac275002a00bc01640158002019c00e8707005609d400b835f29be069c00a80550121005613880172006015c00a401d803a1304026805d007e134c1e8405d80ba13041e7814a80bb1304000801726de019c3708136809b007426083cf0056000400b804d00ba019cb4380658cae174a02ec2030f69013602e803f84ea005c3718531005b00fc392401d803a01341e88001290201740328075005a00bc9c280810c16161c8d28a351b2102062008001095201ee215825080eb01d401583d100ba01940008067290209c413a8277002e035472c8497146a492c0a68e912a9a16fc066407587a2017403286ef0002520400b8b8f00ea033408b878d146901d60ac800124ba0942032c6ef000252042d68271002e400c02d8b9724ba354a02ec00100ce52041e880170406016c37084f90a09015e138801700ad016e00b827120063b4c00a8057a5d60de2026c001003a520413a80170dc600fc392853900aa14ba00ec01904e200ac0008017009a0f4423a80570dda0f3c325805900b63b4c31b9003171e50bc00e405b8b0e128a00ec017079e0334000806704ea09dc2df801d0552201c32d945507a209c4769816b074246947498ce880b30f4498e865306263b2202bc04d00560f44770847504ee13ec0528dac809b09c401582770002005c31c8067009a029427e96870956195c28384e309a218141078b8b023d0136000806704e209dc00b84b9014a17ac80183e9002a0d7a01fc00100ce09c400b812d0c5100c60008066805f000400b86e1068500b613a8277000217a4033401d8c2e0654033400d92320cd2005c5352b8a117a004cd85298e0a541ff40078e32052432c874e8003409c07c8001000e4cb46b781e9002e356408e8009172a080400c804d066e003492e83350d9a342c48c82952962002c01190b31b5d003698183632871002e01780051d2e36e42af8d9d071e2eb2004c0f9002e356408e8005000e00041008019044a09bc1219303196645f46b781e90012368c9778daf24ba342c14a80571625002607c800122fa35bc0f482431966005c9818271044a356408e80190012342c14a93010f1e001458982dd07160e1435d8db90eca3672004d25d000f000410080f900320cdc00b800b044a09bc121801d007e00348138007260632cc6dc917d03ee00b401e94111ade04040598d0b0012368c0188daf072e5dd2018c12f21190026016931703ae1cec004400d972a46945e64007803a005c005826f175600041218271044a03e4a088019009a0cdc81393032a5232cc8be8d6f020207a40598d0b006200346d78da303d200b401e8389082a12443998006807f005c8138d58801b15d411f824516ba0034b01403187560fc200ed0271a51002e81380f90016016472181e9007e005c71b801d197e02ac016941100622dc427f805b291a5664b918e730c3a0e9c1cd8e691cc21afc2cf405b89fe54a473a8e371b5614442c38e6c8063013419a80170016007465f800104020cdc02e803100b6399c734948d072e39ca02ec0171cea032413b8dab07760f8c32c8e6c80b739d410080311006399a02cd17d0001002e000917d01f2002c0f48d6f01f2002c0f481f71e9e308c0008201017609e4a50862d16a5002e00580f90002016c8488059058605c46b791a51d11016607c800100b6458c14783371bd6002c100805d00b209e202ec017015202ec06490cf2a5201746d5405b801600f400e801701f2504400082010032016c49f92d504f2108c05480c900ca02cc65995291b56342c016807503220176288805c80eb50443ac875b25be514c6dc855f1b390196161917d1add016e07c800104ee0164161917d014a35ba02cc00b007a007400b80f928220064059805b260601d48678cb31a1600b400a80591b5e01941cb948d1b7101d60058019009a0c7412f8971062a14840bc870f041e429a02dc2770149) (q (ReplayFast.packedGroup 6 0x409c076417d8cfa2eda0bdc1db0de9058e1e883dd0b89051625983d0821f13a408740fba31e010a076cca9043d02e60bd80b91a31036e0be8222817f060420840b3882613dc04c402980ae0a2c229810308f2487484c87b70516033c01480db06aa041c84381be81330b6c6c8405784360bbc112825901320a3ca7e909b2b160a0c0a2800111a6006418b87a50e86015caa380b325e2342c0768d288167086c84d833900021374ac591d9034a5a0c098841680af015c3d64099819e086c059829705de089400a819d014a45f405f819b00320e746b7939303ce09a43bd87a301320c6a05fc0bf01f644d418e832707a103ee05f83d109aa02cc10d8297014a080c2c084f91b6102fe29781db013202fc8ca884b0f7a086c059821d0126180482683d0817f12ac38c8162813302cc39680f504360a5c00a821d05720264b8e40b383fe02cc05f872d0e3212ac435884b22d653441e840bf8166076c0ff80cf01f606e405f81d9087a033c52d827d0d3e212c424916b13b61ff498895830b122ca41958559058e2bfc0e894a707b60f3205fc0bf027202cc0ed84b10ccd02fe059901b0002033c12c84b1087206ac27c80bf029d06e60678af281f702cc0ed85f501f606e418e9135203604e41978a5709c212c43ef41b9837244d480d813905b248143398a568373000401d839c81f70cc405981db0ae62154393963909561c6421e40b3896e07ac059872d03fe1a0417882dd05e207ac05981ff01f61cb400940fb8b36165434c868109fe0894270960910ae1e044ed87fd0d8a12d413e832f25664b4412683ad08ba03ec3ed84350ec606e414f42f183fe0b4425a42dd85ba22ac197854c83d7033c29740b385e202cc067852b09a20f94a2584c509f23fb2059c3d105e207ac80d85770272174442a90ef0166004a0f5c2f10b0207fc17881eb0d320c7486888590f7a17dc1f2848900320f0434c90d110ae276c2ce859b05de089418d87a50aee19240c7904f091a52941d6855283d7033c285853b15a612b40f5880f00760f0a178c0cf23da052489a874f0cc619ac18e84c107a20bc4285850d0bee0f94352803b1c610bc6297857310b2203cb519371094e16242c7860f2c4e123a0ffc48713e207fc39682f083ff27c406782ef044a006418b87a70e7a0be418281ff06050c162fa89f1019e052438c874f095613047f089f483ff17d428d96531096210c3de9111201215cc50381ff141e00041e280b32f5e0e72181d1352036146c3058fc485f3033c17a42f1819e0bc417ac33117ad0bc60ed80cf087a210c804857313e90b960008cf085bb138497342d981ea12da0a5c14b09f60b6416dc8691aa90b6627d814b1b210b5ea8a8d48859b497471a42c9957a11541e8425baa6603e2100c0f90402571211ccdf10397092483081ca82f702e40bd8d0e840b08145e341d3901e189c854825b0ed6083c11c90c5006e074c1578be122390b1601b85488587098c271422786ba4f0a104c209044e49aa077ca1509ed001e077800680a7187402942b98c9a001a113c227000d0ace1df8006802b005400342a98c3a5c8214ec61d0b49003e30e800e852f119c00341898c3a0622045c08b000d010e021800680a30144003401b8036001a14ac61d08050a361828006851318741b040a98152001a13dc61d090908f611e800684f30ecc003427784f6001a13ac3c9000d09c630e83c684db0ae40034267886e001a12ec297000d095eb1180068413082400340d781ae001a12ac2d9000d094e30e833a84a30a74003424f8c86001a034c069000d04fe30e813e811f023c00342458c3a52ea03ac075000d090e31580068147028c003423fa662001a11ad165000d08ce84f800684574efc00342238c7a001a10fd57b000d0876b7e8006842f18742d04201acb2001a0fed11b000d07e6a84800683ef18741fb41f58c3a459a0f7c61d1c45079630e974c83c31874b1b41d78c3a43d20e4c61d127d070630e92d4837f187448041bb8f32001a0dbcb87000d069e8a48006834719940034097812e001a0d0d693000d0676b148006832b18741594191ae92001a0c1c775000d05de30e81c082eb4924003417184da001a0b3d523000d0536a6080068283201c003412f8cda001a092c4f3000d047e30e85c8823b16dc003411b8b56001a08cc631000d045e30b800682271854003410d8c0e001a085c5bd000d041e30e861a82030fac00340ff8c76001a07cc641000d03be00a968c81d70cac4b840dd83360af206dc28b0512401c95840d5851210ba067c3332596019c90e91bb235a5cb40e18fd480f704ec03d40cd825a101a064c4af0699030633582228173060c2c640b3895a20ca055c49f179d02a60ce836c814700549994097802a5d22048c20b0bd102161d782d681031bbc2c0407ba0ca0be42e7906680eb005426c404d898204da003c0190932013418880070276120403a8a4113de00bc40b923b228a213c21e40758932013400383d11482420410e404d8932001c258808100ea29f42c9804d0666290490e832b010a2b8c99594c900f619644a793831f7d01ee90e94c9080a0ddc03d408594820cac2b581d503c211aa03ac07515dd020626f800680f7050407540759482001c270927f0931001e24c807b00ea29040098ab70102001c5e58a7d0c7213b418e91f715c6) (ReplayFast.packedGroup 6 0xa419c892b032e02d402b80010cd643cc044819100320e746be803b057e0a4c49240b580aa14943ff8429246e04cc014833912564cf402a805700021bc43cf90a303f20e8c1d380192b0a0e74858808b21e6198c2b382d52a6644646be92f10169022e2ee82ff0d22159422240558336015492f944b2af90156014833900aa022a05cc0cf0ab901560cd93cb02aa36cc0a48580805300a400b80bf000e02e4022814902aa05440a9921d28d6019c17483fd038e08bc02a4029868a001c05c80cf029213e405e801501720264a07813b0052482a05fc0b9017e019c8dd91a5038502fe00380450172015c1a2815319d60e7400c82310292055402ac57f1f89001eb468007033602fc02b826b04de183402a813e817f02e48d28007033604ec6ef40bda34a02e605c80bd0262037205ec0b9017a4c9c0cd955a817b02e492e85ee8173033c3db80c5286e037c05f80b9061a13e205cc7b7018a50dc00b80df1a26065c18485dd060e0a2c33180d52496481c80d8045019e057c0b08cab01720d3c65d93cf035208bc05f84fb1f9e109c1b98d1103da34e41f78dbf20f60f6c3be40b9818a037c3db9437017e064c0cb8017061217b4183828b0cee19ac06a80cf06b602e406d84fb074a02f4b1540b9861217b43db80c5060e19dc06a835b032e078405c40c5861217942ee83070516406c37880c502ca4bc48fa810300da2d82062c30924ba48048fa40b980ce005405c8344808b04f418e819d063a04f4022901b24960c1c14580cf063a047407582f5062a385408191b9023101168d6831d008a46ec0334045819e0c7409e8045018a026209ec2c1002e0c7406f868908a200643db83fd286e03ac1188cb2808b066c09e80450512053418e804506b1053618e8045281e0af209ec31d000d04ee8dd90d90233072419f4045863a001c022827b00ae066c18e968d0062072410381c103ae108c1a5917e808b0c74033819b02620bac18e8119008a5a3401c827100aa0a7201cc4710da21b2c01c845e823b0cc41958520823309dc13a41118c3e0e72076c21519c5038e277809f00410156000920b0062198c33582eb0df61b5201ec19b014213ac25c8055007a1cb46ef8021066900f625c801505c2066c05092f109d600f4a7294ef03f2468cb4e8078807b066c13c8ee3014213ac27f852308e636cc07680e31cda409c08881a701f256ac159839d1dc63fac7c98e6d1fb607cc01e9486822f02842608589132620743e0886c817b3a0c35440a183361154011c4b900461d2400f80a1017a14d2011ce750e92008ca9791fa822b469404c410da85e46a207fc2030b02512c7f540fba9865b3494b40d989b604ec1fd869d0502110407e83210fc21e1c3e685688157012406380d9002602ac31c831d09161a7411487e313b61f3c25a82812566110435e894081cb0f7c2459039091d03661a08012818f004c05584ef0276137c93c40ab80260f442c083df02760ada051ce75235a053a024c0cf0122028c0248ad31166186453f8341164a08ec4668a568093033c53f80910092004a051c09101462b4c00980cf009229fa051c0a31572027c0cd8a57001e00c407e95108147027c048835f001e094c2a74091819e151c29d80598bee034a010c0cf03360164098809102d205d4a178091002a008420e80f88043035c00a8059026205d408b80ab05c2463c59680a5014e07e4051806f004206fc2e340ab82ea50bca9480918c72016438a813102ea1bb4048815701ce00c2048c0590262024405581b7022e08ac66e40ab8c72016438a86ed0086045c09880910a7204645ab8db50156090ca2882ad041a16240ba94430c720c740ba804301ae0254a6480c70c0203d455a80e4818f122c24780130ac60f5c07d409181220164098816f0122016431c87150262010c37680c70ecd032e00a80f8818f0ab4291863f008605d412a81812a250246021815701b25be431f80590a4603e40658091006101660ba8137029a005402c40438086066c02184ed002a068c0ba813700b307e423d81350061011e6538cb102f23292021c01907a2033c00a8043008e125c27881a5022e1bb408e871500b200c476980e72cae080202cc1150086047438a80d7019e00540238497093a13c40d281170dda054419c815302da016405180f91f320ac409e809480b3031cb0b83ef01fe01dc1d08059021a2e7424d416d822e09442be8256822b011c02191ad01ae0f4427881a50229047606b83d10086011c2788015092e06941a293cb1b6604562e08dae81f7122c08a8550808f005402184f1034a045c023816d021a028c07d80ff282a04741d481b2808f011c033416d81ae11141e886ed0e2a10240d585c502fa01c68e394d0808f010c27893a500e2011ca944071a4be010c97880d707a200540d281170dda0294038806f2d2202f411f8ed30d6605940b68493054906aeae0925f1b5d02e619e823c8087045c4158117035602e40dc81d90c2619bc08484a9282a176c02141d981720f440d2918f1cb106fe35982fa83734e9c20f81050a8502e60d581fd002a19a40cb826c813302e404c41ab834a0f440d581bf037107462eb80591b0906fe0aa86231cb106e61e881a503fa005433485050942087cb0c81a0835711e408b882a834b045c41580d708e9067600a83448303035cb48803081db)))) (q (q (ReplayFast.packedGroup 6 0x754514404d80d6003c15680cf0dda1c5438b804d1166066c11d813101c6048c3b380e705c22382026c06b09ea1c54000800f055a1bb4026844d084e108446a806f1a3a0b8c839846d032e497c043803f040a057c0ae8f7b1b6621f42bf406f819e012405583d114f602f41ee93a2809b2a9400fc049017a19f405f400f801e02b400f944b007636aa00fc04d001e1bb497880a5014e409c90081ad00de007c1d881ca80d713c4056944b00760b2a007c707019e0244058804d00d601240278001001e13d4a2591a123ee06b42c082031ffa4c7c230400f813e066c14d8131001e03d46d9406b80d602c404f80cf0dda1aec1e8819b0c720a6c098827100621c540738e9103e901ae1f280930162134c27f84f5009a033c05b8049010212cc9d0884b1086444405d86190d6601aa05bc04f234200046f84093896617d4058809f012603043de87bf1096209c8cb817b0c4219ec8f840b1816213fc05b92f107ca512c6d540c1896643a205ec0cf017902de05884ff07ca02da05dca7b2d520c4450040b7809a512c05b90271b5502de3768f0b1b56029c0529201003e01bc11c40b18162062406780bb032e160410180b7235a092a05dc0b1019e062405280b7a8960a542c082031b4d02c602683d11166066c31f80832186509c01840af8cfa4612026c0cf06e20132040c0cf23320132004d4c7191a07cc6c2861302b60564404804700120ffc11881bc804b00940324039815e00e2032c0af006100e60188027804a04d4a208027004a51040658025007204d402083a7043211dc29182791a5900e60128135008200e403283a7043211dc2918279283e3862032c0252882032a01cc025026a5104013d4af01950096a208025026a086401384750082147425c809f244e01941728358804f04d40128219013e0104a2086cb0da2009c3788ba10052000475195852a8605e4180814919e214740774027826a009410c80412882009c25c83690a3a03140488039000202ec44840398ade33c2013c027026a0ba482c908d0da21b2c012809f0082510410186ef174200e40008081092e0452040c00105c603343778165083e091c249849511ba19e40608211020d00e636586d1004a080c3778ba1026a08640209441010200e46784081808204d401282190d961b4410186ef1742510471640278da21b2c09a802504320104a2082030dde2e840138ea32b0a19c401cc5872a85009e82c82a8804b04d4012847b074652bca208cef004e048c9788db91b56070c0884027826a54c4012c04105c60094061845e804b00e417182e90d96020404f94411ffa0f440628471016233e4ad5955f004a009ca9a80b70bb23224a5183bb038e026c67f40b788165a346f985ee816351041de83b519fe02dc6d5403985c6020409a804100720f42040c09f0082510427f83e508ea4164b3e81e50d961b44171838304c24f9c260808104be3fac1f285f70b5a38c435284b4810301049f383e509fe3a8c7fe93df1fde160404085df16be5614058825a818b11c42d840bf802646141e840b58bea098c17389cc812301641f284ff009a14042fb944b190a0c8a03bc6b10d1600fc36a85b90b610166026852b00ee115426880590a0101de0268501066a1ba410983250bee043c1ed886d0f86404462c918f16fd01360268091007601dca2582ca8123013403b809f0122150429b84cb0a9a160c2a083e5289613d473292d3020a05cc76b4091809a01dc04884d7098a147a048c04d00ee024428f854b0a7e012e140831f0095024602685f70122154429684c30fca1fa48a289a88123119419086ab01fa03642208091178208a2026c46500ee027c00780ad0af617dc05a819b06be01341228109042617dc069886d0b061f0c5b6901080ef01dc05680bd818e119205ac0b50a9902e62c082031fd5012e109804a80ef01dc27884012bda029ca25803b06ea0f4205ac0d30aa101de03b80fe815b13b40504003802a347410481bb0006471204ec18b00ee1462005c00b0a65022e757843b1e890226a25850280fb009c2ea407787ca085a02ad133125a29ea01dc3db008500ce97882cc800b001401993cb1b6e066c0198149019e3f62019c005032e066c3a780cf014a3f646db4005819e00140a4855c800b065c0cd8029000a45f499e805500ae0ce400080cf0032394405c830b02be0584006969f038e01dc1f780f9073a07dc8108cff04e64074709400580aa00a419c892b03364cf400291d100ae0004067803b0112057c0b0839d1dd600645ed896101da00cc74782931d0d00ee02a8029067224ac0cd80050b12015c00080cf073a00ec03e8089861613e203ec39d02c22f6c4b88961119e268a002c005015e00a419c892b00aa015c00080cf00fa0e7400c803b057e08b44b8892505a20a646be8ded286e04ac03f407d81f2149c27d400580520ce402a8001019e02d40cd819707a201f403b81e324be13e418584950d860a8c0b083ef01f254cc1ce902126ce03440028cf700760d4c22b873480fb022401483391256064c99e86f1214601f4879866305160b5490b925f01c2006203ec05500520ce40c9819700f20e0c000933d21463c7c044819b07a202d402b86f10bba1794110819101162e8c34983990742359c1ce844720423f9401d809d24ba01f422c8cb519fe2f6c056408980aa) (q (ReplayFast.packedGroup 6 0x27c00f80070662004442a8727002e1cb421e4011adee001e00b8011000e015c00080c5073900460238011010e020c04482ef003e02bc2fa8017033613fc05b808100a603140608971039e01849e88ec105ce02d40f88651106e0aba029c01101120bbc029801f015e005c012844921be097c04f401185de007c02980af002e066c19080590022027c040802504de3f1413d8bab07f20af202cc281003e014c05796150642005c0cd8049004a594c421905520f24a5c09c8013097222ba029c05d002e016402b8053000e018e00084a480bb016402b801f00320c540244059808e007c2fa95db0099007e042801709fe007c02b8058803f0214048805d002e018c0668065003e001a032c5f9010a034c0324091810a005c27f84b90e320162042c5af008a015c00b80070bee0b142b988570ffa2164407869900021b940cd84ff08fe12d4131900b202a191c0e9401787a2512c1f280b9010a098438c809109aa3fb401680a101463e341608017073a07cc20683d109aa0f942fb96c11f82216442d916b0e52027409083970d7e15842aa91e32585028ea2583d107ca021405c871904c2024405083391f7a0ca423240a199120f447698dab00624bc40b783f519dd02161e883e52896021492f8daa810b0f441f2944b00fa497401891bb02ca4bc46d5407d8146161c9da403b807612ac03e819b02d603dc978819b2a5101f61e88145019601d626a8331096a1a941ec87c8807704e407b91ad004a00ec07a8013090e119413f80d3077203ea01dc0250076066c25584550142130403e804714e60cc435187c907aa0f6c03a407d804a00ec22a80a1098201f4300808513ca013435197250caa1732042c60103361a1418882d705ed01d603a853880fb019c24384651366122a01dc3d1028a170c17e8486804b00ec0178057004a02f201dc581004b02b401e80ad08aa0094255819b04e2115401281170ab6048c0cd95af00764bc40fa95290736055c042807d0e2500ee018816f02d60b4c01d40ad81aa0f44ac580ad0b8612cc2e540d58956035400182e30ff61cbc01680f105c61cfc1e882ad147e100492e8095054e0a8ca25931507ca00048d2819881ab000c25580d500fa1cbc26083d105c640fcac88589015a17dc1f283311f81035603e872f025211f404a802d0e26109c236808500420daa068c4ff002a000c175826701f24bf40cb8ed2801f003c7be4003801e000a059c00f0165033e007814a819b003c16140cb801e17f2064c00f0591031e00789b4818b003cb32400d801e0032060c00f057502fe00782a08023003c00840bd801e051a05dc00f039902de0078a348163003cb3f40af801e240a056c00f0b5902ae007872a814f003c2c2409f801e5a0204cc00f2a2d0256007946c8127003c4c8408d801e291a045c00f122102260078a6e810f003c4654083801e231a040c00f066901ee0078a8c80f3003c4fd4073801e13f2037c00f09ed01ae00784f880cf003c2974065801e1402031c00f09c5017600784d080a7003c4b64051801e26f2027c00f1361013600789f48097003c5704049801e268a023c00f1505010e0078abc808339e40208eda807f1a1403883d08067003c01c8290805b003c27d402b80ca1b72010c2e3038a156c2dd82b10b7203cc03c868d2a49007e000839c803b12cc37b9198801f007c00e800f0086033c00984b50096119200fc00f00420f4200ec00f00420f4400780d7019e451c00e86b514fe003c02183dd003e07740078021008600540a08a57063a559c4d686f900a227c200fca7f0aae290a00ec00f00860f74010801f157200745498ec901d229ec35984f503f900760078043003e061c01084f5001e010c1ee801d13e20c44119831d00f6004a00ec00f004211d400e401f801e008423a8043003e13d4269801d802a3fdc028801c803f003c0108475008613d4269801f1d923fda00fc00f004211d40218ff7012a0c4400f400f801e006200fc3d10ca61c340648ec8801f003c015801f03360a6a007c01f07a2003c92f84d31b6d003e007802b0246007c0168e7525e246b40b2402d806600ac00781230f36027c00f80cf005a184c0e8803b8386551a016c02d001e00ac3cd8123003e00fa019c02b001e048c3cd809f003e033c01d802d006600fe81380a5235a463c0ca82408067074408685d7229a1fec3978162805b003c01581230f36027c00f80cf0c321acc9958001006600b40e88177049100ee007802b0f360f44091809f003e033c15a82b10cd6022401d8619005a05dc0e8403b801e00ac00f879b07a2027c255804d00760a1c8d6944b02e6353a015c01f001e0ab414780cf0dda1ad401f80ad0076100402988f316b607ec1e8808d2bda10fca25943d028646b40ad8285035e0dcc0ac83771f9e32bc0238927005635a404591bb21b22c74155807303d2047c2bc8bac808f2e9c03192371b76026422d8d1107fe011c6a7811f0002391478f8d270722067a01fc00f003e1ad415686ed00922a940c482e3031a41cc02e8b59007e109492f808702be05442c0817e8093003c00f82ad0dda01241e8819b0106018c0514049809202f40578012809b033c0558ec9009229ec9d180e50025007e007806b009a019c00f809f00dd007e31c804f003d01be89782df03be18e402783d1019e02ac7648a7b1e96) (ReplayFast.packedGroup 5 0x1b540618164802700042008015002d002600080150406004c0d08009005a005e25481490161004e00782eb05d2009c10186cf0d9200b4000810907a2396414680cf0c2605240404011a25a029a007c001001e000436e802b049e00c40028080801f06ec018400d80d636da004cedb004e39e2003c3d100ea019a001c001005e000a000c0010f3a019a000c79d0026000405d80110002001c00483d10336118c00680308013008c3ce8001009a0c540078263041e004c25790df26d608dc2c4884b03621ef40044011802612c400f400d800e1a2c0cd86f100221ac42348c6d0bce09c4a4480768013001c00982271c0d00060048013000e00bc1e884af05c6005c3ce802100020204006892b0d2e49748be80c508320232010c013000e00bc1e884af0052007e05b801e8013001c01783d1002612043ce812300de008c2f98009000a023405b80810a7a01ea004c007005e0f44009848109a601bc09182e311fe00240148020801300e400382e30246389c01780330d76000404080090506543a011c0170f3a0122009c0170f3a001c009803908de11a400c80230de200a400280630062013c368871916b2031c0f7807c8047005c3ce8007010216d40534013802e1e7400380130046066c017846304e21c648c780b70102029c6bf4023802e1e740038025000a02042da8022804b005c3ce804900c600a405b83d11d9a512c6b54023814e0062010c06f01665be415e401f802e1e74024808d07c2011a00bc02107a2007c2fa800700460ab41718025002e1a0c26991df00be5caa012c79d0085008e01083d10f3a003c03840218042007c3ce8007033600bc2318031004601e40088027274a01ec442831105a6360a011c007033600c4175802f08d209c412583f3237605bc04d81f50bc20e6c43f8c6c804312cc00f879d019203d200fc79d081a007c01284b307a212c40cd801100260134023808d006202ac007803b00460c4435582cf004e13049d280992566394c1ed878b0f0e45ac01a840f0795007e2068021006e007c2fa8007005e0f4437a884d0e5221244ed884b0f7a0a3c3ce86bb07ca0f0426785150a2e022c023808d089e063c14080992472197c9594037800e00bca3594fd007202fa010c40d000e00841e8819b08c60044018802704e202dc040918f1b1d008600f840d0bea1e7400384ff007200840028033040647b4331866b04ca1b52010c04d008e4ad4046401f8d061e7400780178f3a001c010804a80231cb40cd803900e60a22003c007003e004432286470cfa00dc4cf95eb00ae2164450960c8023007c0038331002217d400b825f10b2203c8894017802e))) (q (ReplayFast.packedGroup 4 0xa003c0010006066c1598030800b0df40b54003800200540028003068a0bbc0404003801e000c53f8001000a000c003801b007e27c2007c007228e0f42006c01b0161002600a834500ae0202002c3d109a6001400383d10032000400a839d0462180c259864e800b000400281970012044c052800f001a32cc0088093064a02046ca4011800200541ce8197014a00140c580550662216c6ca87530672061400c91db1af900360048197014a178c0a98161012a0032007c001032e02941e88007002a12cc6f881611b6500260008197001208acb0b8166801300140c58003000e0f441ec84b3003a145c4c680510fe21fbc19487272012465c32287108007000400782e905d6000c00a800707a200240cb81bb00820ce43128267034200a41d080b7025e56ec25986011f8a05540b0820300d212a49dd84c1045e049c00889708013001c1e880090966004c01480b71f89004e000800f00120f44068800705d612cc0098003002a0204457871907e64364a4f816f229a08d4100401380020bac00181250d92060c2f394888013000400486b1001e0bac09282030802004c085811b0da61b3c5cd8b59036a4b841bd858711a1004e00080090406100400a86b1001e03e40d080130b0e463c2188001002a03e404b8125010243cc1458663054a) (q (ReplayFast.packedGroup 3 0x40018009000a0034008800713e200f48788699138e0bcc4eb804500ae00c44b290152d2202945c840118c02002a006c005009a001e003800100120032005c00700060004004800b0036027a005c005090d00260cd8002800f000400a40058002000c0038005011e00e412e40058002000c003801501f204040cd828f000a04dc294800f29be05c466e800b0006066c0b592eb059900160018001000e005407c81310202066c147803100123374096800500fe5242002c0030262066c018828f0009001e001819b000e003c008806d026a04b42198cdd0013000c000819b00110046007820b051e001c176400f80b6) (ReplayFast.packedGroup 0 0x1e001c002800104ee000a003c005000202a400140058016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37426 : (runProg 6 (evenMask 217) (s37426,get4 s37426 0) p37426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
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
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h38 h39 h42 h64 h78 h87 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u7 := (R u39 (R u23 (R u15 Z301 15) 23) 39)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u55 := (R u53 (R u39 (R u23 Z2822 23) 39) 53)
  have u57 := Z2912
  have u121 := Z2913
  have u37 := (R u53 (R u39 (R u38 Z1874 38) 39) 53)
  have good : Claims4 f s37426 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1008 68),Z5392,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2121 121),Z6366,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 (R u38 Z2761 38) 53),Z7158,(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4186,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1248 57),(R (R Z5549 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z6662,Z2295,Z2295⟩,⟨(R u57 Z2950 57),Z7304,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z523,(R (R Z4579 u42 42) u106 106),Z523,Z523⟩,⟨Z1485,Z5796,Z1485,Z1485⟩,⟨Z2455,(R Z6884 u7 7),Z2455,Z2455⟩,⟨(R (R Z3206 u94 94) u128 128),Z7518,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z5105 u42 42) u106 106),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z1817 u103 103),(R Z6074 u7 7),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2661,(R (R Z6995 u7 7) u94 94),Z2661,Z2661⟩,⟨Z3566,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),Z5411,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2216,(R (R Z6446 u64 64) u128 128),Z2216,Z2216⟩,⟨(R (R Z2880 u55 55) u64 64),Z7186,(R (R Z2880 u55 55) u64 64),(R (R Z2880 u55 55) u64 64)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4294,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1313,Z5574,Z1313,Z1313⟩,⟨Z2342,(R (R Z6710 u64 64) u128 128),Z2342,Z2342⟩,⟨(R u57 Z3010 57),(R (R Z7391 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4632,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u15 Z1565 15),Z5827,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2484,(R Z6912 u7 7),Z2484,Z2484⟩,⟨Z3263,Z7574,Z3263,Z3263⟩⟩,⟨⟨Z811,(R (R Z5155 u42 42) u106 106),Z811,Z811⟩,⟨(R u68 Z1857 68),(R Z6130 u94 94),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2692,(R Z7019 u7 7),Z2692,Z2692⟩,⟨Z3596,(R Z7739 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3868,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1105,(R (R (R Z5469 u42 42) u91 91) u106 106),Z1105,Z1105⟩,⟨Z2236,Z6514,Z2236,Z2236⟩,⟨(R Z2910 u128 128),Z7218,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4358 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1347,(R (R Z5762 u42 42) u106 106),Z1347,Z1347⟩,⟨Z2401,(R (R Z6778 u64 64) u128 128),Z2401,Z2401⟩,⟨(R Z3073 u64 64),(R Z7444 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4694,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5852,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z6931 u7 7) u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3413,Z7618,Z3413,Z3413⟩⟩,⟨⟨Z901,(R Z5313 u91 91),Z901,Z901⟩,⟨(R u38 (R Z1946 u37 37) 38),Z6206,(R u38 (R Z1946 u37 37) 38),(R u38 (R Z1946 u37 37) 38)⟩,⟨Z2713,(R (R Z7052 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3680,Z7789,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3915 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u23 Z1185 23),(R Z5492 u91 91),(R u23 Z1185 23),(R u23 Z1185 23)⟩,⟨(R Z2266 u42 42),(R (R Z6598 u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2933 121),(R (R Z7277 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4418,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1432 96),(R (R Z5778 u42 42) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u15 Z2417 15),Z6831,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3105,Z7483,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z5078 u42 42) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u38 Z1724 38),Z6002,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2607,(R (R (R Z6958 u7 7) u64 64) u128 128),Z2607,Z2607⟩,⟨Z3493,(R Z7649 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z5338,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u39 Z2039 39),Z6301,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u117 Z2743 117),Z7115,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3735,Z7833,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),Z5398,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2128 121),Z6386,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2781 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4258,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1279 121),Z5556,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2316 u37 37),(R (R Z6672 u64 64) u128 128),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R u121 Z2973 121),(R (R Z7331 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4583 u42 42) u106 106),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1497 u94 94),Z5807,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2461,(R Z6898 u7 7),Z2461,Z2461⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z7523 u94 94),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u15 (R Z731 u7 7) 15),Z5109,(R u15 (R Z731 u7 7) 15),(R u15 (R Z731 u7 7) 15)⟩,⟨(R u4 Z1827 4),(R Z6086 u7 7),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,(R Z7001 u7 7),Z2666,Z2666⟩,⟨Z3575,Z7719,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R (R (R Z5421 u42 42) u91 91) u106 106),Z1079,Z1079⟩,⟨Z2221,(R Z6456 u94 94),Z2221,Z2221⟩,⟨(R Z2885 u64 64),(R Z7192 u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z334,Z4308,Z334,Z334⟩,⟨Z1328,Z5583,Z1328,Z1328⟩,⟨Z2347,(R Z6718 u7 7),Z2347,Z2347⟩,⟨(R u57 Z3014 57),(R (R Z7396 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4666,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u15 Z1569 15),Z5831,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2491,(R (R (R Z6916 u7 7) u64 64) u128 128),Z2491,Z2491⟩,⟨Z3337,Z7586,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z845 65),Z5167,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1863 68),Z6150,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2696,(R Z7024 u7 7),Z2696,Z2696⟩,⟨Z3613,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3876,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1123 u94 94),(R Z5474 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2240,(R Z6533 u94 94),Z2240,Z2240⟩,⟨(R u57 Z2917 57),Z7235,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4366 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1364,(R (R Z5766 u42 42) u106 106),Z1364,Z1364⟩,⟨(R u15 Z2405 15),(R Z6796 u94 94),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3087,Z7456,Z3087,Z3087⟩⟩,⟨⟨(R u78 Z635 78),Z4706,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5862,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2560,(R (R Z6936 u7 7) u94 94),Z2560,Z2560⟩,⟨Z3420,Z7624,Z3420,Z3420⟩⟩,⟨⟨Z913,(R Z5320 u91 91),Z913,Z913⟩,⟨(R u39 Z1982 39),Z6226,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2717,Z7077,Z2717,Z2717⟩,⟨Z3686,(R (R Z7796 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4130 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1208 u32 32),(R Z5500 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2274,Z6622,Z2274,Z2274⟩,⟨(R u121 Z2937 121),(R (R Z7286 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z436,(R (R Z4559 u42 42) u106 106),Z436,Z436⟩,⟨(R u96 Z1438 96),(R (R Z5782 u42 42) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u39 (R u15 Z2421 15) 39),Z6851,(R u39 (R u15 Z2421 15) 39),(R u39 (R u15 Z2421 15) 39)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7488 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5082,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z6028 u64 64) u128 128),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2611,(R Z6965 u7 7),Z2611,Z2611⟩,⟨Z3530,(R (R Z7666 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5375 u42 42) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2073,Z6318,Z2073,Z2073⟩,⟨(R u117 Z2748 117),Z7123,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3741,Z7837,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),Z5403,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2194,Z6402,Z2194,Z2194⟩,⟨(R u117 Z2788 117),Z7173,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z225,Z4278,Z225,Z225⟩,⟨Z1290,Z5562,Z1290,Z1290⟩,⟨(R Z2321 u37 37),(R (R Z6686 u64 64) u128 128),(R Z2321 u37 37),(R Z2321 u37 37)⟩,⟨(R u121 Z2979 121),(R Z7353 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4587 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1507,Z5816,Z1507,Z1507⟩,⟨Z2469,(R Z6904 u7 7),Z2469,Z2469⟩,⟨(R Z3237 u55 55),Z7534,(R Z3237 u55 55),(R Z3237 u55 55)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5114,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1834 4),(R (R (R Z6097 u7 7) u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2674,(R Z7006 u7 7),Z2674,Z2674⟩,⟨Z3583,(R (R Z7726 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3840,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,(R Z5428 u91 91),Z1090,Z1090⟩,⟨Z2225,Z6478,Z2225,Z2225⟩,⟨Z2897,Z7198,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z351 4),(R Z4316 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1335 u94 94),(R (R Z5753 u42 42) u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u38 Z2356 38),(R Z6728 u7 7),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u121 Z3028 121),Z7420,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4680,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u23 (R u15 Z1573 15) 23),Z5836,(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨Z2502,(R Z6923 u7 7),Z2502,Z2502⟩,⟨Z3352,(R Z7592 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z864,Z5171,Z864,Z864⟩,⟨(R u117 Z1917 117),(R (R Z6166 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2700,(R Z7031 u7 7),Z2700,Z2700⟩,⟨Z3637,(R Z7763 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3880,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1127 u94 94),(R Z5479 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2248,(R Z6562 u94 94),Z2248,Z2248⟩,⟨(R u57 Z2922 57),(R Z7248 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4384 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1398,(R (R Z5770 u42 42) u106 106),Z1398,Z1398⟩,⟨(R u39 Z2409 39),Z6809,(R u39 Z2409 39),(R u39 Z2409 39)⟩,⟨Z3094,(R (R Z7473 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u78 Z679 78),Z4721,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1692 65),Z5872,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,(R Z6941 u7 7),Z2582,Z2582⟩,⟨Z3462,(R Z7633 u94 94),Z3462,Z3462⟩⟩,⟨⟨Z917,(R Z5325 u91 91),Z917,Z917⟩,⟨(R (R u39 (R Z2002 u7 7) 39) u55 55),Z6246,(R (R u39 (R Z2002 u7 7) 39) u55 55),(R (R u39 (R Z2002 u7 7) 39) u55 55)⟩,⟨(R u53 Z2732 53),Z7087,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3721,(R (R Z7807 u64 64) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4152 u42 42) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1223 96),(R Z5508 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2285,Z6634,Z2285,Z2285⟩,⟨(R u121 Z2941 121),(R (R Z7291 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4565 u42 42) u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1450,(R (R Z5786 u42 42) u106 106),Z1450,Z1450⟩,⟨Z2439,Z6871,Z2439,Z2439⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7500 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R (R Z5092 u42 42) u91 91) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1789,(R Z6036 u7 7),Z1789,Z1789⟩,⟨(R Z2635 u55 55),(R Z6973 u7 7),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3538,(R (R Z7681 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5379 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z2079 u102 102) u103 103),Z6334,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z2753,(R Z7131 u94 94),Z2753,Z2753⟩,⟨Z3759,Z7843,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3809,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),Z5407,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2207,Z6422,Z2207,Z2207⟩,⟨(R u117 Z2843 117),Z7182,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4288,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1305,Z5568,Z1305,Z1305⟩,⟨Z2328,(R (R Z6698 u64 64) u128 128),Z2328,Z2328⟩,⟨(R u57 Z3000 57),Z7367,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4606,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1523 u14 14) u32 32),Z5822,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R Z2479 u64 64),(R Z6908 u7 7),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R Z3258 u128 128),(R (R Z7563 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z5151 u42 42) u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1848 68),Z6110,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2681,(R Z7010 u7 7),Z2681,Z2681⟩,⟨Z3591,(R Z7733 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3860,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1099,(R (R (R Z5465 u42 42) u91 91) u106 106),Z1099,Z1099⟩,⟨Z2232,(R Z6494 u94 94),Z2232,Z2232⟩,⟨(R Z2906 u128 128),Z7202,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4344 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1339 u94 94),(R (R Z5758 u42 42) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u78 Z2378 78),(R Z6738 u94 94),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3050 u91 91),Z7438,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z599,Z4686,Z599,Z599⟩,⟨(R u96 Z1638 96),Z5841,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2506 u128 128),(R Z6927 u7 7),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3373,Z7601,Z3373,Z3373⟩⟩,⟨⟨Z887,Z5184,Z887,Z887⟩,⟨(R u38 Z1938 38),Z6182,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2706,(R (R (R Z7036 u7 7) u64 64) u128 128),Z2706,Z2706⟩,⟨Z3671,Z7771,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3884,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R u23 (R Z1153 u7 7) 23) u55 55),(R Z5486 u91 91),(R (R u23 (R Z1153 u7 7) 23) u55 55),(R (R u23 (R Z1153 u7 7) 23) u55 55)⟩,⟨Z2261,Z6577,Z2261,Z2261⟩,⟨(R u57 Z2929 57),Z7260,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4404,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1417 u32 32),(R (R Z5774 u42 42) u106 106),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2413,Z6818,Z2413,Z2413⟩,⟨(R Z3101 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u78 Z685 78),Z4728,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1703 65),Z5982,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2599,(R (R (R Z6945 u7 7) u64 64) u128 128),Z2599,Z2599⟩,⟨Z3471,Z7641,Z3471,Z3471⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z5333,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u39 (R u38 Z2032 38) 39),(R (R Z6290 u64 64) u128 128),(R u39 (R u38 Z2032 38) 39),(R u39 (R u38 Z2032 38) 39)⟩,⟨(R u117 Z2739 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3729,Z7812,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4172,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1231 u87 87),(R (R Z5545 u42 42) u106 106),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R Z2291 u106 106),(R (R Z6650 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2945 121),Z7298,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4570 u42 42) u106 106),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1471,Z5792,Z1471,Z1471⟩,⟨(R (R Z2451 u79 79) u103 103),Z6878,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R Z3181 u64 64),(R Z7512 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z712 15),(R Z5097 u91 91),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1813 u103 103),(R Z6050 u7 7),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2649,(R Z6986 u7 7),Z2649,Z2649⟩,⟨Z3543,(R Z7688 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u68 Z999 68),Z5386,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2083,Z6350,Z2083,Z2083⟩,⟨(R u53 Z2757 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3775,(R (R Z7848 u64 64) u128 128),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1010 68),Z5393,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2123 121),Z6370,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2762 53),Z7160,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4188,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1268 121),(R (R Z5550 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2296,Z6666,Z2296,Z2296⟩,⟨(R u57 Z2951 57),Z7305,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4580 u42 42) u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1487,Z5800,Z1487,Z1487⟩,⟨Z2456,(R Z6886 u7 7),Z2456,Z2456⟩,⟨(R (R Z3207 u94 94) u128 128),Z7520,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z724 15),Z5106,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1818,(R Z6076 u7 7),Z1818,Z1818⟩,⟨Z2662,(R (R Z6997 u7 7) u94 94),Z2662,Z2662⟩,⟨Z3568,(R (R Z7704 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1070 u87 87),Z5412,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2217,(R (R Z6448 u64 64) u128 128),Z2217,Z2217⟩,⟨(R (R Z2881 u55 55) u64 64),(R (R Z7187 u64 64) u128 128),(R (R Z2881 u55 55) u64 64),(R (R Z2881 u55 55) u64 64)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z4296,(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1316,Z5575,Z1316,Z1316⟩,⟨Z2344,(R (R Z6712 u64 64) u128 128),Z2344,Z2344⟩,⟨(R u57 Z3011 57),Z7392,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4634,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1566,Z5828,Z1566,Z1566⟩,⟨Z2485,(R Z6913 u7 7),Z2485,Z2485⟩,⟨Z3321,Z7575,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5156 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),Z6134,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2693,(R (R (R Z7021 u7 7) u64 64) u128 128),Z2693,Z2693⟩,⟨Z3599,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3873,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1114,(R (R (R Z5470 u42 42) u91 91) u106 106),Z1114,Z1114⟩,⟨Z2237,Z6526,Z2237,Z2237⟩,⟨(R Z2911 u128 128),(R (R Z7226 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4362 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1349,(R (R Z5763 u42 42) u106 106),Z1349,Z1349⟩,⟨Z2402,Z6790,Z2402,Z2402⟩,⟨(R Z3074 u64 64),(R Z7449 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4696,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5855,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6933 u7 7),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3415,Z7619,Z3415,Z3415⟩⟩,⟨⟨Z903,(R (R (R Z5317 u42 42) u91 91) u106 106),Z903,Z903⟩,⟨(R u38 (R Z1947 u37 37) 38),Z6214,(R u38 (R Z1947 u37 37) 38),(R u38 (R Z1947 u37 37) 38)⟩,⟨Z2714,(R (R Z7067 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3682,(R (R Z7790 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z3935 u42 42) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u23 Z1186 23),(R Z5493 u91 91),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2267,(R (R Z6600 u64 64) u128 128),Z2267,Z2267⟩,⟨(R u121 Z2934 121),Z7279,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4556 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1433 96),(R (R Z5779 u42 42) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u39 Z2418 39),(R (R Z6838 u64 64) u128 128),(R u39 Z2418 39),(R u39 Z2418 39)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7485 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z696 78),Z5079,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1736 u42 42),Z6006,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2608,(R (R Z6961 u7 7) u94 94),Z2608,Z2608⟩,⟨Z3495,(R Z7650 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z970,Z5339,Z970,Z970⟩,⟨(R u38 Z2042 38),Z6302,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u117 Z2744 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3737,Z7834,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3791,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),Z5399,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2131 u106 106),Z6394,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2783 117),(R (R Z7169 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4274 u42 42) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1280 121),Z5557,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2318,Z6674,Z2318,Z2318⟩,⟨(R u121 Z2974 121),Z7340,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4584 u42 42) u106 106),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1498 u94 94),Z5811,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2463,(R (R (R Z6900 u7 7) u64 64) u128 128),Z2463,Z2463⟩,⟨(R (R Z3233 u55 55) u64 64),(R Z7525 u94 94),(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨Z758,Z5111,Z758,Z758⟩,⟨(R u4 Z1828 4),(R Z6089 u7 7),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,(R Z7003 u7 7),Z2667,Z2667⟩,⟨Z3577,Z7720,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z35,Z3835,Z35,Z35⟩,⟨Z1081,(R Z5423 u91 91),Z1081,Z1081⟩,⟨Z2222,Z6466,Z2222,Z2222⟩,⟨Z2891,Z7193,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z345 4),Z4310,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1329,Z5584,Z1329,Z1329⟩,⟨Z2348,(R Z6722 u7 7),Z2348,Z2348⟩,⟨(R u57 Z3015 57),(R (R Z7397 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4674,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u23 (R u15 Z1570 15) 23),Z5833,(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨Z2493,(R Z6917 u7 7),Z2493,Z2493⟩,⟨Z3339,(R (R Z7587 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z849 65),Z5168,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1864 68),Z6154,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2697,(R (R (R Z7026 u7 7) u64 64) u128 128),Z2697,Z2697⟩,⟨Z3620,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3877,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1124 u94 94),(R Z5476 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2241,(R Z6538 u94 94),Z2241,Z2241⟩,⟨(R u57 Z2918 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z384,(R Z4367 u91 91),Z384,Z384⟩,⟨Z1365,(R (R Z5767 u42 42) u106 106),Z1365,Z1365⟩,⟨(R u39 Z2406 39),Z6798,(R u39 Z2406 39),(R u39 Z2406 39)⟩,⟨Z3088,Z7458,Z3088,Z3088⟩⟩,⟨⟨Z644,Z4708,Z644,Z644⟩,⟨(R u1 Z1663 1),Z5864,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2573,(R Z6937 u7 7),Z2573,Z2573⟩,⟨Z3422,(R (R Z7626 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z914,(R Z5322 u91 91),Z914,Z914⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u55 55),(R (R Z6230 u64 64) u128 128),(R (R u39 (R Z1998 u37 37) 39) u55 55),(R (R u39 (R Z1998 u37 37) 39) u55 55)⟩,⟨Z2718,Z7079,Z2718,Z2718⟩,⟨Z3688,Z7803,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4134,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1219 96),(R Z5501 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2275,(R (R Z6626 u64 64) u128 128),Z2275,Z2275⟩,⟨(R u121 Z2938 121),Z7287,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4560 u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 Z1439 96),(R (R Z5783 u42 42) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2428,(R (R Z6855 u64 64) u128 128),Z2428,Z2428⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7490,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5086,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z6030 u7 7),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2613,(R Z6966 u7 7),Z2613,Z2613⟩,⟨Z3531,(R (R Z7672 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5376 u42 42) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2076,Z6322,Z2076,Z2076⟩,⟨(R u117 Z2750 117),Z7124,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3746,(R (R Z7839 u64 64) u128 128),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z5404,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z2196,Z6406,Z2196,Z2196⟩,⟨(R Z2805 u102 102),Z7176,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z228,Z4280,Z228,Z228⟩,⟨Z1299,Z5563,Z1299,Z1299⟩,⟨Z2322,Z6690,Z2322,Z2322⟩,⟨(R u121 Z2981 121),(R Z7359 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4588 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1509,Z5817,Z1509,Z1509⟩,⟨Z2472,(R Z6905 u7 7),Z2472,Z2472⟩,⟨Z3255,(R (R Z7538 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z5148 u42 42) u106 106),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u4 Z1836 4),(R (R (R Z6098 u7 7) u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2675,(R Z7007 u7 7),Z2675,Z2675⟩,⟨Z3585,(R (R Z7729 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3854,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,(R Z5429 u91 91),Z1093,Z1093⟩,⟨Z2226,Z6486,Z2226,Z2226⟩,⟨Z2898,Z7199,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4330 u42 42) u91 91) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1336 u94 94),(R (R Z5754 u42 42) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u38 Z2362 38),(R (R (R Z6730 u7 7) u64 64) u128 128),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u121 Z3036 121),(R (R Z7422 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4682,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1583 96),Z5837,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2503 u128 128),(R Z6924 u7 7),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3353,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z873,Z5176,Z873,Z873⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z6168 u64 64) u128 128),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2703,(R (R (R Z7033 u7 7) u64 64) u128 128),Z2703,Z2703⟩,⟨Z3641,(R (R (R Z7765 u64 64) u94 94) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3881,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1128 u94 94),(R Z5481 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2250,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2250,Z2250⟩,⟨(R u57 Z2926 57),(R Z7252 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4398,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1403,(R (R Z5771 u42 42) u106 106),Z1403,Z1403⟩,⟨(R u39 (R u15 Z2410 15) 39),Z6810,(R u39 (R u15 Z2410 15) 39),(R u39 (R u15 Z2410 15) 39)⟩,⟨Z3098,Z7474,Z3098,Z3098⟩⟩,⟨⟨(R u78 Z680 78),Z4722,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1694 65),(R Z5954 u7 7),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R Z6942 u7 7),Z2585,Z2585⟩,⟨Z3465,Z7635,Z3465,Z3465⟩⟩,⟨⟨(R u23 Z922 23),(R Z5326 u91 91),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R (R u39 (R (R Z2003 u7 7) u37 37) 39) u55 55),Z6258,(R (R u39 (R (R Z2003 u7 7) u37 37) 39) u55 55),(R (R u39 (R (R Z2003 u7 7) u37 37) 39) u55 55)⟩,⟨(R (R u53 (R Z2736 u37 37) 53) u55 55),Z7089,(R (R u53 (R Z2736 u37 37) 53) u55 55),(R (R u53 (R Z2736 u37 37) 53) u55 55)⟩,⟨Z3724,Z7808,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4166,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1224,(R (R Z5542 u42 42) u106 106),Z1224,Z1224⟩,⟨Z2287,Z6638,Z2287,Z2287⟩,⟨(R u121 Z2942 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4566 u42 42) u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1455,(R (R Z5787 u42 42) u106 106),Z1455,Z1455⟩,⟨(R Z2448 u103 103),(R (R Z6873 u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3158,Z7501,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z708 15),(R Z5093 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1793,(R Z6038 u7 7),Z1793,Z1793⟩,⟨(R Z2639 u55 55),(R Z6979 u7 7),(R Z2639 u55 55),(R Z2639 u55 55)⟩,⟨Z3539,(R (R Z7684 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5380 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z2080 u102 102) u103 103),Z6338,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u53 Z2754 53),(R Z7133 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3761,Z7844,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),Z5408,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2210,Z6430,Z2210,Z2210⟩,⟨(R (R Z2857 u87 87) u103 103),Z7183,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u78 Z268 78),Z4290,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1310,Z5570,Z1310,Z1310⟩,⟨Z2332,(R (R Z6700 u64 64) u128 128),Z2332,Z2332⟩,⟨(R u57 Z3001 57),(R (R Z7369 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4608,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5823,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R Z2480 u64 64),(R Z6909 u7 7),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R Z3259 u128 128),(R (R Z7565 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z5152 u42 42) u106 106),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u68 Z1851 68),Z6114,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2683,(R Z7013 u7 7),Z2683,Z2683⟩,⟨Z3593,(R Z7735 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3861,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1100,(R (R (R Z5466 u42 42) u91 91) u106 106),Z1100,Z1100⟩,⟨Z2233,Z6498,Z2233,Z2233⟩,⟨(R Z2907 u128 128),(R Z7205 u94 94),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4346 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1340 u94 94),(R (R Z5759 u42 42) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u78 Z2384 78),Z6740,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3052,Z7439,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z615 15),Z4688,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1640 96),Z5843,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6928 u7 7),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3375,Z7602,Z3375,Z3375⟩⟩,⟨⟨Z888,Z5190,Z888,Z888⟩,⟨(R u38 Z1939 38),Z6186,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2707,Z7038,Z2707,Z2707⟩,⟨Z3672,(R (R Z7781 u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3885,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R (R u23 (R Z1154 u7 7) 23) u55 55),(R Z5487 u91 91),(R (R u23 (R Z1154 u7 7) 23) u55 55),(R (R u23 (R Z1154 u7 7) 23) u55 55)⟩,⟨(R Z2263 u42 42),Z6578,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 Z2930 121),Z7262,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4406,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1419 u32 32),(R (R Z5775 u42 42) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u15 Z2414 15),Z6826,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3102,Z7479,Z3102,Z3102⟩⟩,⟨⟨(R u78 Z687 78),Z4730,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1706,Z5986,Z1706,Z1706⟩,⟨Z2600,(R Z6946 u7 7),Z2600,Z2600⟩,⟨Z3472,(R (R Z7642 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R Z966 u87 87),Z5334,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u39 (R u38 Z2033 38) 39),(R (R Z6292 u64 64) u128 128),(R u39 (R u38 Z2033 38) 39),(R u39 (R u38 Z2033 38) 39)⟩,⟨(R u117 Z2740 117),Z7098,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3730,(R (R Z7814 u64 64) u128 128),Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z175,Z4174,Z175,Z175⟩,⟨Z1235,(R (R Z5546 u42 42) u106 106),Z1235,Z1235⟩,⟨(R Z2292 u106 106),(R (R Z6652 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z2946,Z7301,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z505 15),(R (R Z4572 u42 42) u106 106),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1472,Z5793,Z1472,Z1472⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z6880 u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R Z3182 u64 64),Z7513,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z715 15),(R Z5099 u91 91),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1814 u103 103),(R Z6054 u7 7),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2658,(R Z6989 u7 7),Z2658,Z2658⟩,⟨Z3546,(R Z7691 u94 94),Z3546,Z3546⟩⟩,⟨⟨(R u68 Z1002 68),Z5389,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2095 57),Z6358,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2758 53),Z7145,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3776,(R (R Z7850 u64 64) u128 128),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3786,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),Z5395,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2125 121),Z6374,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 (R u38 Z2763 38) 53),(R (R Z7162 u64 64) u128 128),(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4254 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1270 121),Z5553,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2299,(R (R Z6669 u64 64) u128 128),Z2299,Z2299⟩,⟨(R u57 Z2953 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4581 u42 42) u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1495 u94 94),Z5801,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2458,(R Z6888 u7 7),Z2458,Z2458⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7521 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u15 (R Z729 u7 7) 15),Z5107,(R u15 (R Z729 u7 7) 15),(R u15 (R Z729 u7 7) 15)⟩,⟨(R u4 Z1822 4),(R Z6078 u7 7),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2663,(R (R Z6998 u7 7) u94 94),Z2663,Z2663⟩,⟨Z3572,(R (R Z7711 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z5414,Z1076,Z1076⟩,⟨Z2219,(R Z6453 u94 94),Z2219,Z2219⟩,⟨(R Z2882 u55 55),Z7190,(R Z2882 u55 55),(R Z2882 u55 55)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4298,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1317,Z5577,Z1317,Z1317⟩,⟨Z2345,(R Z6714 u7 7),Z2345,Z2345⟩,⟨(R u57 Z3012 57),(R (R Z7394 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4642,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u23 (R u15 Z1567 15) 23),Z5829,(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨Z2487,(R Z6914 u7 7),Z2487,Z2487⟩,⟨Z3323,Z7576,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z840 65),Z5165,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1860 68),Z6142,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2694,(R Z7022 u7 7),Z2694,Z2694⟩,⟨Z3601,(R Z7746 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3874,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1115,(R (R (R Z5471 u42 42) u91 91) u106 106),Z1115,Z1115⟩,⟨Z2238,(R (R Z6530 u64 64) u128 128),Z2238,Z2238⟩,⟨(R u57 Z2914 57),Z7232,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4363 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1358,(R (R Z5764 u42 42) u106 106),Z1358,Z1358⟩,⟨(R u39 Z2403 39),(R (R Z6792 u64 64) u128 128),(R u39 Z2403 39),(R u39 Z2403 39)⟩,⟨(R Z3075 u64 64),(R Z7450 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4702,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5858,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6934 u7 7),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3417,Z7620,Z3417,Z3417⟩⟩,⟨⟨Z908,(R Z5318 u91 91),Z908,Z908⟩,⟨(R u38 (R Z1948 u37 37) 38),Z6218,(R u38 (R Z1948 u37 37) 38),(R u38 (R Z1948 u37 37) 38)⟩,⟨Z2715,Z7071,Z2715,Z2715⟩,⟨Z3683,(R (R Z7793 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4126,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u23 Z1189 23),(R Z5496 u91 91),(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨(R Z2268 u42 42),Z6602,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2935 121),Z7280,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4557 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1435,(R (R Z5780 u42 42) u106 106),Z1435,Z1435⟩,⟨(R u39 (R u15 Z2419 15) 39),(R Z6839 u94 94),(R u39 (R u15 Z2419 15) 39),(R u39 (R u15 Z2419 15) 39)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7486,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5080,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6014,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2609,(R Z6962 u7 7),Z2609,Z2609⟩,⟨Z3505,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5373 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u38 Z2044 38),Z6306,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u117 Z2745 117),Z7119,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3738,Z7835,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3792,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z5401,Z1023,Z1023⟩,⟨Z2189,(R (R Z6398 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u117 Z2784 117),(R (R Z7171 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4275 u42 42) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1282 u91 91),Z5558,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2319 u37 37),Z6678,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R u121 Z2976 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z546,(R (R Z4585 u42 42) u106 106),Z546,Z546⟩,⟨Z1499,Z5812,Z1499,Z1499⟩,⟨Z2465,(R Z6901 u7 7),Z2465,Z2465⟩,⟨(R Z3234 u64 64),(R Z7527 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z765 15),Z5112,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1831 4),(R Z6092 u7 7),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,(R Z7004 u7 7),Z2668,Z2668⟩,⟨Z3579,(R (R Z7722 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3837,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,(R Z5424 u91 91),Z1087,Z1087⟩,⟨Z2223,Z6470,Z2223,Z2223⟩,⟨Z2892,Z7196,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z346 4),Z4312,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1330,Z5585,Z1330,Z1330⟩,⟨(R u38 Z2350 38),(R Z6724 u7 7),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u121 Z3026 121),(R (R Z7410 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4676,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u23 Z1571 23),Z5834,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2495,(R Z6920 u7 7),Z2495,Z2495⟩,⟨Z3341,(R Z7588 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z851 65),Z5169,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1865,Z6158,Z1865,Z1865⟩,⟨Z2698,(R Z7028 u7 7),Z2698,Z2698⟩,⟨Z3621,(R Z7759 u94 94),Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3878,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1125,(R Z5477 u91 91),Z1125,Z1125⟩,⟨Z2242,(R Z6546 u94 94),Z2242,Z2242⟩,⟨(R u57 Z2920 57),Z7243,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z387,(R Z4368 u91 91),Z387,Z387⟩,⟨Z1367,(R (R Z5768 u42 42) u106 106),Z1367,Z1367⟩,⟨Z2407,(R (R Z6805 u64 64) u128 128),Z2407,Z2407⟩,⟨Z3092,(R (R Z7460 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z645,Z4714,Z645,Z645⟩,⟨(R Z1680 u37 37),Z5866,(R Z1680 u37 37),(R Z1680 u37 37)⟩,⟨Z2576,(R Z6938 u7 7),Z2576,Z2576⟩,⟨Z3424,(R (R Z7631 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z915,(R Z5323 u91 91),Z915,Z915⟩,⟨(R (R u39 (R (R Z2000 u7 7) u37 37) 39) u55 55),(R (R Z6232 u64 64) u128 128),(R (R u39 (R (R Z2000 u7 7) u37 37) 39) u55 55),(R (R u39 (R (R Z2000 u7 7) u37 37) 39) u55 55)⟩,⟨(R u53 Z2722 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3718,Z7805,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4150 u42 42) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1221,(R Z5506 u91 91),Z1221,Z1221⟩,⟨Z2276,(R (R Z6628 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u121 Z2939 121),(R (R Z7289 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4562 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1444 u91 91),(R (R Z5784 u42 42) u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2430,Z6860,Z2430,Z2430⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7491 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5087,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1765,(R Z6033 u7 7),Z1765,Z1765⟩,⟨Z2623,(R Z6968 u7 7),Z2623,Z2623⟩,⟨Z3534,Z7675,Z3534,Z3534⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5377 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2077 u102 102) u103 103),Z6326,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u117 Z2751 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3756,(R (R Z7841 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3806,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1041 53),Z5405,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2198,(R Z6410 u94 94),Z2198,Z2198⟩,⟨(R u117 Z2833 117),(R Z7178 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u38 Z244 38),Z4282,(R u38 Z244 38),(R u38 Z244 38)⟩,⟨Z1300,Z5564,Z1300,Z1300⟩,⟨Z2323,Z6694,Z2323,Z2323⟩,⟨(R Z2998 u106 106),(R (R (R Z7361 u64 64) u94 94) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u4 Z555 4),Z4592,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1518,Z5819,Z1518,Z1518⟩,⟨(R Z2475 u64 64),(R Z6906 u7 7),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3256,Z7557,Z3256,Z3256⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z5149 u42 42) u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1837 4),(R (R (R Z6100 u7 7) u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2677,(R (R (R Z7008 u7 7) u64 64) u128 128),Z2677,Z2677⟩,⟨Z3586,(R (R Z7731 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3858,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1094,(R Z5430 u91 91),Z1094,Z1094⟩,⟨Z2228,(R (R Z6489 u64 64) u128 128),Z2228,Z2228⟩,⟨Z2901,Z7200,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4332 u42 42) u91 91) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1337 u94 94),(R (R Z5755 u42 42) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2371 u14 14) u42 42),Z6734,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨(R u121 Z3037 121),Z7431,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4683,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z5838,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R Z2504 u128 128),(R Z6925 u7 7),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3355,Z7597,Z3355,Z3355⟩⟩,⟨⟨Z882,Z5177,Z882,Z882⟩,⟨(R u38 Z1935 38),Z6174,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2704,(R Z7034 u7 7),Z2704,Z2704⟩,⟨Z3642,(R (R (R Z7767 u64 64) u94 94) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3882,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u23 Z1134 23),(R Z5482 u91 91),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2252,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2252,Z2252⟩,⟨(R u57 Z2927 57),(R Z7254 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4400,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1404,(R (R Z5772 u42 42) u106 106),Z1404,Z1404⟩,⟨(R u15 Z2411 15),Z6815,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3099 u128 128),Z7475,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u78 Z682 78),Z4723,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1698 65),Z5970,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2597,(R Z6943 u7 7),Z2597,Z2597⟩,⟨Z3467,Z7639,Z3467,Z3467⟩⟩,⟨⟨(R u23 Z935 23),(R (R Z5330 u42 42) u106 106),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z2030,Z6278,Z2030,Z2030⟩,⟨(R u117 Z2737 117),Z7091,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3726,Z7810,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4168,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1226 96),(R (R Z5543 u42 42) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2289 u106 106),Z6642,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2943 121),Z7295,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4567 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1469,(R (R Z5788 u42 42) u106 106),Z1469,Z1469⟩,⟨(R (R Z2449 u79 79) u103 103),Z6874,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R Z3179 u64 64),Z7510,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z709 15),(R Z5094 u91 91),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1799,(R Z6042 u7 7),Z1799,Z1799⟩,⟨Z2645,(R (R (R Z6981 u7 7) u64 64) u128 128),Z2645,Z2645⟩,⟨Z3540,(R (R Z7686 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5381 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2081 u103 103),Z6342,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2755 53),(R Z7135 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3762,(R (R Z7845 u64 64) u128 128),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),Z5409,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2212,Z6434,Z2212,Z2212⟩,⟨Z2859,Z7184,Z2859,Z2859⟩⟩,⟨⟨(R Z277 u102 102),Z4291,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1311,Z5571,Z1311,Z1311⟩,⟨Z2334,(R (R Z6706 u64 64) u128 128),Z2334,Z2334⟩,⟨(R u57 Z3002 57),Z7385,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4614,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1553,Z5824,Z1553,Z1553⟩,⟨Z2481,(R Z6910 u7 7),Z2481,Z2481⟩,⟨(R Z3260 u128 128),(R (R Z7566 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z5153 u42 42) u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1853 68),Z6122,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2684,(R (R (R Z7015 u7 7) u64 64) u128 128),Z2684,Z2684⟩,⟨Z3594,(R Z7736 u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3862,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,(R (R (R Z5467 u42 42) u91 91) u106 106),Z1101,Z1101⟩,⟨Z2234,Z6502,Z2234,Z2234⟩,⟨Z2908,(R (R Z7214 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z367 68),(R Z4352 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1343,(R (R Z5760 u42 42) u106 106),Z1343,Z1343⟩,⟨(R u78 Z2390 78),(R (R Z6747 u64 64) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3068,Z7441,Z3068,Z3068⟩⟩,⟨⟨Z618,Z4690,Z618,Z618⟩,⟨(R u96 Z1649 96),Z5845,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6929 u7 7),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3376,(R (R Z7604 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z895,Z5191,Z895,Z895⟩,⟨(R u38 Z1942 38),Z6190,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2709,Z7042,Z2709,Z2709⟩,⟨Z3675,(R (R Z7786 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3886,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R u23 (R Z1155 u7 7) 23) u55 55),(R Z5488 u91 91),(R (R u23 (R Z1155 u7 7) 23) u55 55),(R (R u23 (R Z1155 u7 7) 23) u55 55)⟩,⟨(R Z2264 u42 42),Z6582,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2931 121),(R (R Z7264 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4410,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1420 u32 32),(R (R Z5776 u42 42) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u39 Z2415 39),Z6827,(R u39 Z2415 39),(R u39 Z2415 39)⟩,⟨(R Z3103 u128 128),Z7480,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u78 Z689 78),(R Z5073 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1712,(R Z5990 u94 94),Z1712,Z1712⟩,⟨Z2601,(R (R Z6949 u7 7) u94 94),Z2601,Z2601⟩,⟨Z3489,(R Z7643 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R Z967 u91 91),Z5336,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u39 (R u38 Z2034 38) 39),Z6294,(R u39 (R u38 Z2034 38) 39),(R u39 (R u38 Z2034 38) 39)⟩,⟨(R u117 Z2741 117),Z7099,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3732,(R (R Z7817 u64 64) u128 128),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4178,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1239 57),(R (R Z5547 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2293,Z6654,Z2293,Z2293⟩,⟨(R u57 Z2947 57),Z7302,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4574 u42 42) u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1473,Z5794,Z1473,Z1473⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z6882 u64 64) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3183,Z7514,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z717 15),(R Z5100 u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1815,(R (R Z6062 u7 7) u94 94),Z1815,Z1815⟩,⟨Z2659,(R (R (R Z6991 u7 7) u64 64) u128 128),Z2659,Z2659⟩,⟨Z3550,(R Z7692 u94 94),Z3550,Z3550⟩⟩,⟨⟨(R u68 Z1004 68),Z5390,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2100 57),(R Z6362 u94 94),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 (R u38 Z2759 38) 53),Z7150,(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩,⟨Z3778,(R (R Z7851 u64 64) u128 128),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3787,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),Z5396,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2126 121),Z6378,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2780 117),Z7164,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4256 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1271 121),Z5555,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2308,(R (R Z6670 u64 64) u128 128),Z2308,Z2308⟩,⟨(R u57 Z2955 57),(R (R Z7319 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4582 u42 42) u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1496 u94 94),Z5802,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2459,(R Z6895 u7 7),Z2459,Z2459⟩,⟨Z3211,(R Z7522 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u15 (R Z730 u7 7) 15),Z5108,(R u15 (R Z730 u7 7) 15),(R u15 (R Z730 u7 7) 15)⟩,⟨(R u4 Z1825 4),(R Z6082 u7 7),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,(R (R (R (R Z7000 u7 7) u64 64) u94 94) u128 128),Z2665,Z2665⟩,⟨Z3574,Z7718,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3831,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,Z5417,Z1077,Z1077⟩,⟨Z2220,(R Z6454 u94 94),Z2220,Z2220⟩,⟨(R (R Z2883 u55 55) u64 64),Z7191,(R (R Z2883 u55 55) u64 64),(R (R Z2883 u55 55) u64 64)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4306,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1322,Z5582,Z1322,Z1322⟩,⟨Z2346,(R Z6716 u7 7),Z2346,Z2346⟩,⟨(R u57 Z3013 57),Z7395,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4658,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u23 Z1568 23),Z5830,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2489,(R Z6915 u7 7),Z2489,Z2489⟩,⟨Z3331,(R (R Z7577 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z843 65),Z5166,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1862 68),Z6146,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2695,(R Z7023 u7 7),Z2695,Z2695⟩,⟨Z3602,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3875,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1118,(R (R (R Z5472 u42 42) u91 91) u106 106),Z1118,Z1118⟩,⟨Z2239,(R (R Z6532 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u57 Z2916 57),Z7234,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4365 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1363,(R (R Z5765 u42 42) u106 106),Z1363,Z1363⟩,⟨Z2404,Z6795,Z2404,Z2404⟩,⟨Z3086,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u78 Z634 78),Z4704,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5860,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6935 u7 7),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3418,(R (R Z7622 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z911,(R Z5319 u91 91),Z911,Z911⟩,⟨(R u38 (R Z1949 u37 37) 38),Z6222,(R u38 (R Z1949 u37 37) 38),(R u38 (R Z1949 u37 37) 38)⟩,⟨Z2716,Z7076,Z2716,Z2716⟩,⟨Z3684,(R (R Z7795 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4128,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u23 Z1192 23),(R Z5497 u91 91),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨Z2273,Z6606,Z2273,Z2273⟩,⟨(R u121 Z2936 121),(R (R Z7282 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4558 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1436,(R (R Z5781 u42 42) u106 106),Z1436,Z1436⟩,⟨(R u15 Z2420 15),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7487 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z700 78),Z5081,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1762 u106 106),(R (R Z6026 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2610,(R Z6964 u7 7),Z2610,Z2610⟩,⟨Z3527,(R (R Z7659 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5374 u42 42) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u38 Z2046 38),(R Z6310 u94 94),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u117 Z2747 117),Z7122,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3739,(R (R Z7836 u64 64) u128 128),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z5402,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z2191,(R (R Z6400 u64 64) u128 128),Z2191,Z2191⟩,⟨(R u117 Z2786 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4276 u42 42) u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1288,Z5560,Z1288,Z1288⟩,⟨(R Z2320 u37 37),Z6682,(R Z2320 u37 37),(R Z2320 u37 37)⟩,⟨(R u121 Z2977 121),(R (R Z7352 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4586 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1505,Z5814,Z1505,Z1505⟩,⟨Z2467,(R Z6902 u7 7),Z2467,Z2467⟩,⟨(R (R Z3235 u55 55) u64 64),(R (R (R Z7530 u64 64) u94 94) u128 128),(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨(R u15 Z767 15),Z5113,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1833 4),(R Z6094 u7 7),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2671,(R Z7005 u7 7),Z2671,Z2671⟩,⟨Z3582,Z7724,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3839,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,(R Z5425 u91 91),Z1088,Z1088⟩,⟨Z2224,Z6474,Z2224,Z2224⟩,⟨Z2895,Z7197,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z347 4),(R Z4314 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1334,Z5586,Z1334,Z1334⟩,⟨Z2351,(R Z6725 u7 7),Z2351,Z2351⟩,⟨(R u121 Z3027 121),Z7417,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4678,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u15 Z1572 15),Z5835,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2498,(R Z6921 u7 7),Z2498,Z2498⟩,⟨Z3351,(R Z7589 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z859,Z5170,Z859,Z859⟩,⟨(R u117 Z1914 117),Z6162,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2699,(R (R (R Z7030 u7 7) u64 64) u128 128),Z2699,Z2699⟩,⟨Z3633,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3879,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z1126 u94 94),(R Z5478 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2247,(R Z6550 u94 94),Z2247,Z2247⟩,⟨(R u57 Z2921 57),(R (R Z7247 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4382 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,(R (R Z5769 u42 42) u106 106),Z1394,Z1394⟩,⟨(R u15 Z2408 15),(R Z6808 u94 94),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3093,(R (R Z7467 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R Z651 u79 79),Z4720,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1689 65),Z5869,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,(R Z6940 u7 7),Z2581,Z2581⟩,⟨Z3428,(R (R Z7632 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z916,(R Z5324 u91 91),Z916,Z916⟩,⟨(R (R u39 (R (R Z2001 u7 7) u37 37) 39) u55 55),Z6234,(R (R u39 (R (R Z2001 u7 7) u37 37) 39) u55 55),(R (R u39 (R (R Z2001 u7 7) u37 37) 39) u55 55)⟩,⟨(R u53 Z2725 53),Z7086,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3719,Z7806,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4151 u42 42) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1222 96),(R Z5507 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2278,Z6630,Z2278,Z2278⟩,⟨(R u121 Z2940 121),Z7290,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4564 u42 42) u106 106),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1447,(R (R Z5785 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2433,(R (R Z6862 u64 64) u128 128),Z2433,Z2433⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7492,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5088 u91 91),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u39 Z1782 39),(R Z6034 u7 7),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R Z2634 u55 55),(R (R (R Z6970 u7 7) u64 64) u128 128),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3536,(R (R Z7677 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5378 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z2078 u102 102) u103 103),Z6330,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u117 Z2752 117),(R Z7128 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3758,(R (R Z7842 u64 64) u128 128),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3808,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),Z5406,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2204,Z6418,Z2204,Z2204⟩,⟨(R u117 Z2834 117),Z7179,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4286,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1302,Z5566,Z1302,Z1302⟩,⟨Z2325,(R (R Z6697 u64 64) u128 128),Z2325,Z2325⟩,⟨Z2999,Z7365,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z557 4),Z4604,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5821,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2478 u64 64),(R (R Z6907 u7 7) u94 94),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3257,(R (R Z7560 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z5150 u42 42) u106 106),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1838 4),Z6102,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2680,(R Z7009 u7 7),Z2680,Z2680⟩,⟨Z3589,(R (R Z7732 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3859,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1098,(R (R (R Z5464 u42 42) u91 91) u106 106),Z1098,Z1098⟩,⟨Z2230,(R (R Z6490 u64 64) u128 128),Z2230,Z2230⟩,⟨Z2904,(R (R Z7201 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z361 68),(R Z4340 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1338,(R (R Z5757 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2377,Z6736,Z2377,Z2377⟩,⟨(R u121 Z3039 121),(R (R Z7433 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z595,Z4684,Z595,Z595⟩,⟨(R u96 Z1637 96),Z5839,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2505 u128 128),(R Z6926 u7 7),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3357,Z7600,Z3357,Z3357⟩⟩,⟨⟨Z885,Z5181,Z885,Z885⟩,⟨(R u38 Z1937 38),Z6178,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2705,(R (R (R Z7035 u7 7) u64 64) u128 128),Z2705,Z2705⟩,⟨Z3645,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3883,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R u23 Z1151 23) u55 55),(R Z5485 u91 91),(R (R u23 Z1151 23) u55 55),(R (R u23 Z1151 23) u55 55)⟩,⟨Z2259,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2259,Z2259⟩,⟨(R u57 Z2928 57),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4402,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1415 u32 32),(R (R Z5773 u42 42) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u39 Z2412 39),(R (R Z6817 u64 64) u128 128),(R u39 Z2412 39),(R u39 Z2412 39)⟩,⟨(R Z3100 u128 128),Z7476,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4727,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1700 65),Z5974,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2598,(R Z6944 u7 7),Z2598,Z2598⟩,⟨Z3470,Z7640,Z3470,Z3470⟩⟩,⟨⟨Z941,Z5332,Z941,Z941⟩,⟨(R u39 (R u38 Z2031 38) 39),Z6286,(R u39 (R u38 Z2031 38) 39),(R u39 (R u38 Z2031 38) 39)⟩,⟨(R u117 Z2738 117),Z7093,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3727,(R (R Z7811 u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4170,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1228 96),(R (R Z5544 u42 42) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2290 u106 106),Z6646,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2944 121),(R Z7297 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z493,(R (R Z4568 u42 42) u106 106),Z493,Z493⟩,⟨Z1470,Z5789,Z1470,Z1470⟩,⟨(R Z2450 u79 79),(R (R Z6877 u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3180 u64 64),(R (R Z7511 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z711 15),(R Z5095 u91 91),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1805,(R Z6046 u7 7),Z1805,Z1805⟩,⟨Z2646,(R (R Z6982 u7 7) u94 94),Z2646,Z2646⟩,⟨Z3542,(R (R Z7687 u64 64) u128 128),Z3542,Z3542⟩⟩,⟨⟨(R u4 Z990 4),Z5383,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2082 u102 102),(R (R Z6346 u64 64) u128 128),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u53 (R u38 Z2756 38) 53),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩,⟨Z3763,(R (R Z7847 u64 64) u128 128),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3827,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),Z5410,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2215,Z6442,Z2215,Z2215⟩,⟨Z2878,Z7185,Z2878,Z2878⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4292,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1312,Z5573,Z1312,Z1312⟩,⟨Z2336,(R (R Z6708 u64 64) u128 128),Z2336,Z2336⟩,⟨(R u57 Z3003 57),(R (R Z7387 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4620,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u23 Z1564 23),Z5826,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2482,(R Z6911 u7 7),Z2482,Z2482⟩,⟨(R Z3261 u128 128),Z7567,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z5154 u42 42) u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1854 68),Z6126,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2691,(R Z7018 u7 7),Z2691,Z2691⟩,⟨Z3595,(R Z7738 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3866,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,(R (R (R Z5468 u42 42) u91 91) u106 106),Z1103,Z1103⟩,⟨Z2235,Z6510,Z2235,Z2235⟩,⟨(R Z2909 u128 128),(R Z7217 u94 94),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4354 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1346,(R (R Z5761 u42 42) u106 106),Z1346,Z1346⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6763 u64 64) u128 128),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3072,(R (R Z7443 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z619,Z4692,Z619,Z619⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5848,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6930 u7 7),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3412,(R (R Z7617 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z899,Z5192,Z899,Z899⟩,⟨(R u38 (R Z1945 u37 37) 38),(R Z6194 u94 94),(R u38 (R Z1945 u37 37) 38),(R u38 (R Z1945 u37 37) 38)⟩,⟨Z2710,Z7044,Z2710,Z2710⟩,⟨Z3677,Z7787,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3914 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1182,(R Z5491 u91 91),Z1182,Z1182⟩,⟨(R Z2265 u42 42),(R (R Z6597 u64 64) u128 128),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u121 Z2932 121),(R (R Z7271 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4414,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1431 96),(R (R Z5777 u42 42) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u39 (R u15 Z2416 15) 39),(R (R Z6828 u64 64) u128 128),(R u39 (R u15 Z2416 15) 39),(R u39 (R u15 Z2416 15) 39)⟩,⟨(R Z3104 u128 128),(R (R Z7482 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u78 Z691 78),Z5074,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u38 Z1718 38),Z5994,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2602,(R Z6953 u7 7),Z2602,Z2602⟩,⟨Z3491,(R Z7648 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z5337,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u39 Z2038 39),Z6298,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u117 Z2742 117),(R (R Z7106 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3733,(R (R Z7826 u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4182,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),(R (R Z5548 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2294 u106 106),Z6658,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2948 57),Z7303,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z517,(R (R Z4578 u42 42) u106 106),Z517,Z517⟩,⟨Z1484,Z5795,Z1484,Z1484⟩,⟨Z2454,(R (R Z6883 u64 64) u128 128),Z2454,Z2454⟩,⟨(R Z3205 u128 128),Z7516,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z718 15),(R Z5101 u91 91),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1816 u103 103),(R Z6065 u7 7),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2660,(R (R Z6992 u7 7) u94 94),Z2660,Z2660⟩,⟨Z3563,(R Z7693 u94 94),Z3563,Z3563⟩⟩,⟨⟨(R u68 Z1006 68),Z5391,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2102 57),(R Z6364 u94 94),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2760 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3780,(R (R Z7852 u64 64) u128 128),Z3780,Z3780⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37426 ok37426)
