import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s37304 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408215) (lf 855775192826740774) (lf 90117)) (node (lf 8412526037914533249156) (lf 1080958476085461020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 9298276008120105762874) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 693631312455745548) (lf 1958125) (lf 1958125))) (node (node (lf 1384593) (lf 3408255) (lf 127556503011396) (lf 1384593)) (node (lf 130303739076749) (lf 136347495694364) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 9371981942711529554020) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085497268139327664) (lf 7010483402019495477262) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1543675923) (lf 98964972617780) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 9371972904725949218860) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769417) (lf 15234924564) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121531563521933496) (lf 108861583835156) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129237069837) (lf 8926265422) (lf 51129237069837) (lf 51129237069837)) (node (lf 33538661785629) (lf 963882476215304246) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 1044959919931719728) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 101165404979226) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1138823) (lf 3490145) (lf 120958090969136) (lf 1138823)) (node (lf 3288670245) (lf 102258474139676) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 1135019264605683788) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 8191147079233580695564) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476787339) (lf 3624108039) (lf 120960238452816) (lf 11476787339)) (node (lf 12819194023) (lf 1144050653250650140) (lf 12819194023) (lf 12819194023)) (node (lf 1080978823225868432) (lf 1022395190134030348) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389599349) (lf 107761669537806) (lf 8389599349) (lf 8389599349))) (node (node (lf 12147925139) (lf 102263507337270) (lf 12147925139) (lf 12147925139)) (node (lf 34638441930775) (lf 837768491972378676) (lf 34638441930775) (lf 34638441930775)) (node (lf 14899970250) (lf 1022413882771505178) (lf 14899970250) (lf 14899970250)) (node (lf 16980541676) (lf 7010483406417541988374) (lf 16980541676) (lf 16980541676))) (node (node (lf 2214813711) (lf 1135024762902249558) (lf 2214813711) (lf 2214813711)) (node (lf 12416589985) (lf 138546787385398) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563847118798918) (lf 124809334456380) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244337) (lf 96767761055776) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1155205) (lf 3391851) (lf 999903577189630012) (lf 1155205)) (node (lf 1400875) (lf 1035930175722176540) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 131948912312398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007367613317292) (lf 8191291194421656813580) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 774698310208405636) (lf 125353386082332) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450157) (lf 1035922479140749356) (lf 1450157) (lf 1450157)) (node (lf 134154915709076) (lf 1044959917515800588) (lf 134154915709076) (lf 134154915709076)) (node (lf 2007221) (lf 82473304375316) (lf 2007221) (lf 2007221))) (node (node (lf 5972893719) (lf 918836587491065914) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 1116991671688085556) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825498701911) (lf 1022435873407041568) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326211) (lf 999881586957058070) (lf 3326211) (lf 3326211))) (node (node (lf 6375530511) (lf 1035953267547095140) (lf 6375530511) (lf 6375530511)) (node (lf 11953940559313576148996) (lf 918836585008037946) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273498697) (lf 15235416144) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309881) (lf 108862389141536) (lf 3309881) (lf 3309881)))) (node (node (node (lf 204817) (lf 3408249) (lf 14898937916) (lf 204817)) (node (lf 24741897609229) (lf 125351037091868) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 1035953265466703968) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510992464) (lf 5903633721598635327502) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 918828890909671468) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 8412634126500250615852) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 1022439170734014478) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783959) (lf 90169885884436) (lf 17114783959) (lf 17114783959))) (node (node (lf 14564139161) (lf 963882479503720524) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 9371981916323250487348) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332689952801) (lf 1044959919126413348) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293453) (lf 8191327228716233981974) (lf 3293453) (lf 3293453))) (node (node (lf 11476967587) (lf 1144046255673950320) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 9298122885732774887482) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899593) (lf 5682263784414951669772) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227975) (lf 7010555471708161441828) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548871) (lf 3539287) (lf 118758396592166) (lf 548871)) (node (lf 56628540153895) (lf 98959670804508) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490512069) (lf 1117004865827618892) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 6051252709085342334988) (lf 1958115) (lf 1958115))) (node (node (lf 1646761) (lf 3539327) (lf 8560262136579375169606) (lf 1646761)) (node (lf 1062946280693907596) (lf 1080989262411497500) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192781) (lf 9298276031209849946212) (lf 62128917192781) (lf 62128917192781)) (node (lf 958515) (lf 87970459942926) (lf 958515) (lf 958515))) (node (node (lf 10403094675) (lf 1035926879268028468) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 9150666019036560490540) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691900407449987383320) (lf 1022408384944848918) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1121530463204868280) (lf 8191345242015231868948) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 51129505521685) (lf 136348368306254) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564735) (lf 1135019264605519926) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 124806918275128) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211553) (lf 8191210137324945391642) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204363) (lf 3424613) (lf 999900278654730296) (lf 1204363)) (node (lf 7046832169) (lf 6442893340) (lf 7046832169) (lf 7046832169)) (node (lf 1663115) (lf 9298185946023162839116) (lf 1663115) (lf 1663115)) (node (lf 8389500973) (lf 936825693676208140) (lf 8389500973) (lf 8389500973))) (node (node (lf 7453250302387237781643) (lf 112159112134684) (lf 8191345279398627213400) (lf 7453250302387237781643)) (node (lf 855780697633505422) (lf 810742497369554988) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1522263958621798418) (lf 1022405085738827788) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 8389566517) (lf 114358739402766) (lf 8389566517) (lf 8389566517))) (node (node (lf 3691175955) (lf 9060335670) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407855638) (lf 8855274923874838855732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 1022431474957811738) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 87970996813846) (lf 2089087) (lf 2089087))) (node (node (lf 4228128791) (lf 125353386082400) (lf 4228128791) (lf 4228128791)) (node (lf 12752126112) (lf 1117018059967332406) (lf 12752126112) (lf 12752126112)) (node (lf 131407277777063) (lf 15235317828) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391797) (lf 972865486348320800) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3285391) (lf 999907975236206652) (lf 1105927)) (node (lf 1417387) (lf 1144016568389681180) (lf 1417387) (lf 1417387)) (node (lf 121509793849485) (lf 1135032458745249870) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211023) (lf 8191345237617185357836) (lf 7584211023) (lf 7584211023))) (node (node (lf 918828891648401540) (lf 136348502523932) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450129) (lf 1144008871808253996) (lf 1450129) (lf 1450129)) (node (lf 48934106587159) (lf 1022399588314824718) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147479) (lf 8191048004439824875540) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825475609) (lf 963872580610506757) (lf 3825475609) (lf 3825475609)) (node (lf 136901614280873) (lf 1080962874132398132) (lf 136901614280873) (lf 136901614280873)) (node (lf 8523620447) (lf 10738229280) (lf 8523620447) (lf 8523620447)) (node (lf 3514795) (lf 8191210135125922136086) (lf 3514795) (lf 3514795))) (node (node (lf 10551960982613844508686) (lf 1117018059967332357) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 15369543875) (lf 9150503897146556252218) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642341) (lf 15235481688) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473723) (lf 8560226086891635212320) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598041) (lf 3506553) (lf 7969930293024530235454) (lf 598041)) (node (lf 33538393350157) (lf 138546787237916) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898083468) (lf 1144039658134208608) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192074449) (lf 7305586271203111387150) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9731956877) (lf 1026915281966759980) (lf 9731956877) (lf 9731956877)) (node (lf 12148170899) (lf 1135001672419491884) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 1022401787740766228) (lf 122609976533143) (lf 122609976533143)) (node (lf 66527500640313) (lf 7010591491709087449108) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3959644171) (lf 1026932874152804428) (lf 3959644171) (lf 3959644171)) (node (lf 102816351084699) (lf 9298276004821570879540) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287299617) (lf 124805710315558) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178773) (lf 120956346138646) (lf 3178773) (lf 3178773))) (node (node (lf 8338730055520019054755) (lf 1144050653250650119) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 963880284776317062) (lf 1116994970223116346) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9150666052579048063176) (lf 7010429357724455305228) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391821) (lf 101166076067876) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286739) (lf 3277145) (lf 999895880608219184) (lf 286739)) (node (lf 15503532199) (lf 963869282075574300) (lf 15503532199) (lf 15503532199)) (node (lf 14027399365) (lf 8412679180088710447180) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 8117288045344570212364) (lf 1859755) (lf 1859755))) (node (node (lf 1812045835) (lf 126452897726469) (lf 122059079008326) (lf 1812045835)) (node (lf 12819243179) (lf 1080990361923141660) (lf 12819243179) (lf 12819243179)) (node (lf 62128917192721) (lf 9298240003512342544486) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023669) (lf 96766553096206) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 1116991671687872519) (lf 12013756563) (lf 12013756563)) (node (lf 828761849185206420) (lf 9372080991117006307372) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136903762043081) (lf 1022431474689376278) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072701) (lf 5903651740395191353366) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 138547525812302) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341879) (lf 138546787237942) (lf 8523341879) (lf 8523341879)) (node (lf 128108474179749) (lf 1022438074040942648) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195173) (lf 114359544709146) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3359079) (lf 8117459206319666413624) (lf 1597587)) (node (lf 12416524455) (lf 136347495350300) (lf 12416524455) (lf 12416524455)) (node (lf 51132458688525) (lf 9298239989218691383372) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177933) (lf 9395732492) (lf 16175177933) (lf 16175177933))) (node (node (lf 80999653353768227677749252) (lf 9060335644) (lf 127557845188696) (lf 80999653353768227677749252)) (node (lf 1071961176731336846) (lf 9297969755648862617644) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 14564237461) (lf 1022418279878557708) (lf 14564237461) (lf 14564237461)) (node (lf 16712114405) (lf 8191345238716696985614) (lf 16712114405) (lf 16712114405))) (node (node (lf 118207768879251) (lf 125353251864630) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 918833285265195060) (lf 1515577) (lf 1515577)) (node (lf 68725718491165) (lf 15234973722) (lf 68725718491165) (lf 68725718491165)) (node (lf 14093884496544365527102) (lf 91269531746326) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6375858209) (lf 136348368306272) (lf 6375858209) (lf 6375858209)) (node (lf 4765294659) (lf 1144040757645852726) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 1022439174492110918) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408183) (lf 10737909792) (lf 3408183) (lf 3408183)))) (node (node (node (lf 581639) (lf 3457393) (lf 999913472794427452) (lf 581639)) (node (lf 1400995) (lf 1026932871938015260) (lf 1400995) (lf 1400995)) (node (lf 130306960662733) (lf 1144046255204073550) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175194343) (lf 127552744914956) (lf 16175194343) (lf 16175194343))) (node (node (lf 79174434898054) (lf 138547525812252) (lf 79174434898054) (lf 79174434898054)) (node (lf 16174686381) (lf 8412553061706957799468) (lf 16174686381) (lf 16174686381)) (node (lf 47834326425623) (lf 1022408384407977998) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800631) (lf 7010483405318030360596) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780631) (lf 1026922978548154426) (lf 10805780631) (lf 10805780631)) (node (lf 1116994424494424216) (lf 8486529193584326639668) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8523604047) (lf 1022413883442593828) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 8117459187627968741398) (lf 3211529) (lf 3211529))) (node (node (lf 6509830173) (lf 1144039658604183652) (lf 6509830173) (lf 6509830173)) (node (lf 8412634141899923931268) (lf 1035930175722340410) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642313) (lf 1044959923018727518) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 8560262115688654241824) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253511) (lf 3391869) (lf 118760007204926) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 1035945568885194780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232104501263) (lf 1117024657037197408) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057856689) (lf 5903651735997144842254) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805715085) (lf 1116987274514333740) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 1080958476085887020) (lf 1482805) (lf 1482805)) (node (lf 999917878962077846) (lf 1022413882368851988) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 136905775456473) (lf 990873288056471572) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18143888236565) (lf 1080976069815566412) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816283967642) (lf 102259816349750) (lf 102816283967642) (lf 102816283967642)) (node (lf 12986944728738332016672) (lf 1022438072832983078) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293461) (lf 720660606801412122) (lf 3293461) (lf 3293461))) (node (node (lf 88253503491431971867082756) (lf 94561624227868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575395639430) (lf 8855464078357723643962) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150666052579047833768) (lf 5903633720499123699724) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3440975) (lf 108862657576996) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 108863462883376) (lf 1138821)) (node (lf 2751782949) (lf 1080962874132037660) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 9298122895628379537484) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 7010501415318493364236) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403029131) (lf 94560953008135) (lf 8560262142076933308496) (lf 10403029131)) (node (lf 16040468647) (lf 1117024657037197340) (lf 16040468647) (lf 16040468647)) (node (lf 132505178579145) (lf 9372081023002843512934) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023603) (lf 9529950222) (lf 2023603) (lf 2023603))) (node (node (lf 10182728842672787832836) (lf 1135006071204577332) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1098977826827436180) (lf 1116991671687888948) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117012018962432152) (lf 1044959918186889238) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14020088513050675216444) (lf 8191048005539336503318) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 85837127537679366701088780) (lf 117656804655190) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 17114325179) (lf 1135024762163740726) (lf 17114325179) (lf 17114325179)) (node (lf 9003056068993060733092) (lf 124807723647036) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375405) (lf 127553684439066) (lf 3375405) (lf 3375405)))) (node (node (node (lf 106501) (lf 3506535) (lf 122058139484216) (lf 106501)) (node (lf 15637749925) (lf 102259816349724) (lf 15637749925) (lf 15637749925)) (node (lf 51132458639373) (lf 117654187327566) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676909) (lf 107761535320076) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017453136398098436) (lf 8926265372) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 62125695672337) (lf 94563234922540) (lf 62125695672337) (lf 62125695672337)) (node (lf 16443285653) (lf 1022431474018287628) (lf 16443285653) (lf 16443285653)) (node (lf 2072821) (lf 5903633724897170210836) (lf 2072821) (lf 2072821))) (node (node (lf 117657878806662) (lf 138547391594550) (lf 117657878806662) (lf 117657878806662)) (node (lf 66524279136281) (lf 9150503893848021368884) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353229) (lf 124805307662368) (lf 16980353229) (lf 16980353229)) (node (lf 140204243140798) (lf 828744798835245078) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 4228079631) (lf 138546787385351) (lf 4228079631) (lf 4228079631)) (node (lf 1017924579749298371) (lf 1144050653250650166) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 9076870067985174806694) (lf 1022438075651555408) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178809) (lf 8117450185926272122912) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1630343) (lf 3473779) (lf 14496235580) (lf 1630343)) (node (lf 12550758539) (lf 1135019264605519900) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 8855464093750886432854) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958119) (lf 8117234003248553295886) (lf 1958119) (lf 1958119))) (node (node (lf 3288473615) (lf 139647037456412) (lf 3288473615) (lf 3288473615)) (node (lf 3691421747) (lf 9297996777246626889772) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215052822) (lf 1022425976594284558) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114800375) (lf 8191075026037589147668) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416393365) (lf 1135009369605242938) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 9371972909123995729972) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690051153) (lf 1022425978070679588) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326217) (lf 7969930271034297679894) (lf 3326217) (lf 3326217))) (node (node (lf 10625756950164750401552) (lf 1117019159478976519) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 56630687899719) (lf 963872581281824826) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835916005) (lf 5903597691702104670220) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260741) (lf 120957017227296) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1253509) (lf 3506557) (lf 108864805060676) (lf 1253509)) (node (lf 95119232770189) (lf 1144031961552699420) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1144050653250650208) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587504) (lf 8191048001141289992206) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14027071633) (lf 98964972421172) (lf 14027071633) (lf 14027071633)) (node (lf 33538661720085) (lf 8486529189186280128556) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 1022431474555158548) (lf 1777753) (lf 1777753)) (node (lf 136905641238713) (lf 8191210134026410508308) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15944730714125) (lf 1135019265209892940) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860085) (lf 1080966172666970166) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876195) (lf 124806381404208) (lf 1876195) (lf 1876195)) (node (lf 3391773) (lf 87971265249306) (lf 3391773) (lf 3391773))) (node (node (lf 99517413531813) (lf 963864884028997660) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286983) (lf 9298194943326812946490) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 7674521151578461880332) (lf 909387) (lf 909387)) (node (lf 3244369) (lf 127554355527716) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548869) (lf 3424599) (lf 11140562982) (lf 548869)) (node (lf 8412526040113556504708) (lf 1116987273641295900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352521) (lf 9372080998813587701818) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 8117261023746805940236) (lf 1941731) (lf 1941731))) (node (node (lf 1646737) (lf 3441023) (lf 8117504250012521594950) (lf 1646737)) (node (lf 792728653582860428) (lf 138546787385372) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843434513) (lf 9150666049822886068324) (lf 62127843434513) (lf 62127843434513)) (node (lf 974965) (lf 7674566188674247294990) (lf 974965) (lf 974965))) (node (node (lf 1812111379) (lf 98965106835508) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593222676) (lf 8855473077860397006892) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 66526963769369) (lf 1022401787874983958) (lf 66526963769369) (lf 66526963769369)) (node (lf 1121531563521802424) (lf 8191291198819703324692) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 51131384569883) (lf 9060483150) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570810925) (lf 112156629106742) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731139018789) (lf 11811971120) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473695) (lf 990876586591354906) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1204359) (lf 3514795) (lf 122057602613296) (lf 1204359)) (node (lf 3825541157) (lf 112155286749212) (lf 3825541157) (lf 3825541157)) (node (lf 1679563) (lf 1144026463994642508) (lf 1679563) (lf 1679563)) (node (lf 7315693645) (lf 96766418878476) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624270987) (lf 102258473926661) (lf 8560289163674697580624) (lf 13624270987)) (node (lf 12819193999) (lf 1144052852273938460) (lf 12819193999) (lf 12819193999)) (node (lf 131955422757008) (lf 1022398488668962828) (lf 131955422757008) (lf 131955422757008)) (node (lf 8121131109) (lf 108861181181966) (lf 8121131109) (lf 8121131109))) (node (node (lf 12147957909) (lf 112159112134710) (lf 12147957909) (lf 12147957909)) (node (lf 31339772698647) (lf 7896044232040197341236) (lf 31339772698647) (lf 31339772698647)) (node (lf 14899970202) (lf 1022418280818081818) (lf 14899970202) (lf 14899970202)) (node (lf 16980541660) (lf 7305631311597431685142) (lf 16980541660) (lf 16980541660))) (node (node (lf 4228128795) (lf 1144031962022789206) (lf 4228128795) (lf 4228128795)) (node (lf 104465954111648) (lf 139646433230902) (lf 104465954111648) (lf 104465954111648)) (node (lf 108203214782563847118798886) (lf 127558583386172) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260721) (lf 101165807632416) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1220741) (lf 3457387) (lf 12751192124) (lf 1220741)) (node (lf 3959791659) (lf 1080966172666970140) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082885) (lf 136347495694414) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 8560226075896518934540) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 126452897726492) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879686289) (lf 1080958476085542956) (lf 11879686289) (lf 11879686289)) (node (lf 134155184144532) (lf 9396051980) (lf 134155184144532) (lf 134155184144532)) (node (lf 2023543) (lf 5903651739295679725588) (lf 2023543) (lf 2023543))) (node (node (lf 2214797333) (lf 918836587625283642) (lf 2214797333) (lf 2214797333)) (node (lf 12416622761) (lf 1135006070466002996) (lf 12416622761) (lf 12416622761)) (node (lf 6510338135) (lf 1022438072430329888) (lf 6510338135) (lf 6510338135)) (node (lf 3416479) (lf 10066821142) (lf 3416479) (lf 3416479))) (node (node (lf 6375858199) (lf 1035953267681312868) (lf 6375858199) (lf 6375858199)) (node (lf 11953940561512800755716) (lf 8412634134196832010298) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731273498665) (lf 1022438076188426328) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359035) (lf 7969930276531855818784) (lf 3359035) (lf 3359035)))) (node (node (node (lf 335889) (lf 3424633) (lf 15570108476) (lf 335889)) (node (lf 33538124898317) (lf 126450682937372) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707800064226900869260) (lf 1080989262411497568) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992432) (lf 6493929531958414721038) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 94566926106668) (lf 3288604689) (lf 3288604689)) (node (lf 3691405347) (lf 8855355984270085161004) (lf 3691405347) (lf 3691405347)) (node (lf 135804250415303) (lf 1044959917650018318) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 91269397528596) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 112159112298572) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 9150666023434607001652) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332555800657) (lf 15235055652) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326221) (lf 8560262110191096102934) (lf 3326221) (lf 3326221))) (node (node (lf 12013838499) (lf 1135043454465704056) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 1026922976333529146) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835899561) (lf 5903624713299868942348) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260743) (lf 96768029491236) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3178841) (lf 122056931524646) (lf 155659)) (node (lf 10846928731713944436742) (lf 837768490630152220) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14027399367) (lf 1135019264605536332) (lf 14027399367) (lf 14027399367)) (node (lf 1958091) (lf 720652910220017676) (lf 1958091) (lf 1958091))) (node (node (lf 7379454317793767374980) (lf 9060335621) (lf 118760544075846) (lf 7379454317793767374980)) (node (lf 1062944631225090188) (lf 1117018059967332380) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395921) (lf 9372063007504822370404) (lf 53331750395921) (lf 53331750395921)) (node (lf 974947) (lf 90169483231246) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 1080962875541815348) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 9298239971626505338924) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384969) (lf 1022418280549646358) (lf 14564384969) (lf 14564384969)) (node (lf 1024123) (lf 120956211920916) (lf 1024123) (lf 1024123))) (node (node (lf 33537319477261) (lf 136347495546887) (lf 33537319477261) (lf 33537319477261)) (node (lf 4228341815) (lf 6443089974) (lf 4228341815) (lf 4228341815)) (node (lf 130307766132933) (lf 1022425979412856888) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244321) (lf 104463939911706) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335435) (lf 3457381) (lf 12348522552) (lf 1335435)) (node (lf 7046897705) (lf 125351036895260) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 8855473095452583051340) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 990868890009960460) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 112159246352412) (lf 8560280160873489334360) (lf 1155085)) (node (lf 1071961176731369638) (lf 8412526040109193527340) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14832836805) (lf 1022407284762116108) (lf 14832836805) (lf 14832836805)) (node (lf 7852564533) (lf 8117540248023215046670) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838659603) (lf 117656670355510) (lf 5838659603) (lf 5838659603)) (node (lf 93696104703966975552176150) (lf 9150422829054728552500) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 68725987057741) (lf 1022435873004388378) (lf 68725987057741) (lf 68725987057741)) (node (lf 14093884496544902529118) (lf 90170020102166) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375612439) (lf 126452897726560) (lf 6375612439) (lf 6375612439)) (node (lf 104465954111648) (lf 1135032458745249846) (lf 104465954111648) (lf 104465954111648)) (node (lf 135805324288167) (lf 1022431477910601798) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424565) (lf 990879885126238240) (lf 3424565) (lf 3424565)))) (node (node (node (lf 122887) (lf 3375473) (lf 13288128572) (lf 122887)) (node (lf 11611234467) (lf 112155421147164) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 1080990361923141710) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735143) (lf 8560280119092047478796) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171471) (lf 138546786828293) (lf 1171471) (lf 1171471)) (node (lf 1974449) (lf 7527109346167288709164) (lf 1974449) (lf 1974449)) (node (lf 52232775721031) (lf 1022401787338113038) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147447) (lf 84672327663636) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972959257) (lf 963872580610506759) (lf 5972959257) (lf 5972959257)) (node (lf 136901614280857) (lf 1116991671688233012) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825364418639) (lf 15235022880) (lf 69825364418639) (lf 69825364418639)) (node (lf 3547567) (lf 104463671476246) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613844475918) (lf 1117018060839911524) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 13758963909) (lf 9298077849736501100602) (lf 13758963909) (lf 13758963909)) (node (lf 62129454227529) (lf 1022439175968505948) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506491) (lf 114359947362336) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598057) (lf 3187075) (lf 8117504245614475083838) (lf 598057)) (node (lf 59927477755949) (lf 139646433083420) (lf 59927477755949) (lf 59927477755949)) (node (lf 52232238784583) (lf 1080990361923141728) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507192074417) (lf 8117243010447808053262) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805715087) (lf 1026915282100977708) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 8412679162496524402732) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068439) (lf 1022405086275698708) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543863466164312) (lf 8191183112428646236180) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550627475) (lf 1026932874287022156) (lf 12550627475) (lf 12550627475)) (node (lf 104466155454634) (lf 9372062981116543303732) (lf 104466155454634) (lf 104466155454634)) (node (lf 12986944728738600517712) (lf 1022425978204897318) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195157) (lf 8560289131788860375062) (lf 3195157) (lf 3195157))) (node (node (lf 1351717) (lf 1144052852743716988) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 1135009369001033786) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150666052579048063144) (lf 8117234002149041668108) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457357) (lf 855774093315112996) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548883) (lf 3293529) (lf 11811651632) (lf 548883)) (node (lf 15503515811) (lf 98962489376796) (lf 15503515811) (lf 15503515811)) (node (lf 14564270277) (lf 8486466156383682871372) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 8191075021639542636556) (lf 1663147) (lf 1663147))) (node (node (lf 2885787659) (lf 131950455947269) (lf 127556637229126) (lf 2885787659)) (node (lf 11879669903) (lf 1117019159478976540) (lf 11879669903) (lf 11879669903)) (node (lf 101553310987325458780586000) (lf 9372026979807314968678) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007267) (lf 101164599672846) (lf 2007267) (lf 2007267))) (node (node (lf 801725406134829203) (lf 1116991672695062580) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1098979476296319140) (lf 837768490630168628) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136903762043033) (lf 1022435872735952918) (lf 136903762043033) (lf 136903762043033)) (node (lf 68726792364093) (lf 693636810013884438) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237020685) (lf 139646903238734) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 1026938369496236086) (lf 1564859) (lf 1564859)) (node (lf 130307497435301) (lf 1044959920468590648) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260709) (lf 118757591285786) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597603) (lf 3408231) (lf 114361557975096) (lf 1597603)) (node (lf 15637749927) (lf 138546787041308) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140421) (lf 9372026965513663807564) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177901) (lf 8117423153333391573004) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000833945388945089052676) (lf 117653515763717) (lf 122060555403356) (lf 81000833945388945089052676)) (node (lf 1071961176328683662) (lf 9371756731943835041836) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 16443449493) (lf 124803965485068) (lf 16443449493) (lf 16443449493)) (node (lf 2040053) (lf 120955809267726) (lf 2040053) (lf 2040053))) (node (node (lf 83573018345606) (lf 131950321729590) (lf 83573018345606) (lf 83573018345606)) (node (lf 31339772813353) (lf 7896125296833490157620) (lf 31339772813353) (lf 31339772813353)) (node (lf 1567305453124812828) (lf 1022407286104293408) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 115457101795695841518534718) (lf 7674638250666331865110) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1812127759) (lf 136348502524000) (lf 1812127759) (lf 1812127759)) (node (lf 5570601027) (lf 1117024657037197366) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266394310) (lf 1044959921408114758) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424567) (lf 8117423164328507850784) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1171591) (lf 3482023) (lf 1044949469739221052) (lf 1171591)) (node (lf 1532075) (lf 1035940071326973980) (lf 1532075) (lf 1532075)) (node (lf 121510062301325) (lf 1080981565830070358) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114734831) (lf 5682263785514463297550) (lf 17114734831) (lf 17114734831))) (node (node (lf 1187857) (lf 139646432673797) (lf 1187857) (lf 1187857)) (node (lf 16174686377) (lf 8486340038001930223660) (lf 16174686377) (lf 16174686377)) (node (lf 52232641372183) (lf 1022413881966198798) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 7674566191972782178324) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393367) (lf 1035930177802911802) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 8855464075059188760628) (lf 1531963) (lf 1531963)) (node (lf 17114587351) (lf 1022418281489170468) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 8191246163922941165590) (lf 3227913) (lf 3227913))) (node (node (lf 6509830169) (lf 1144039658738401380) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 1080966172667134010) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 15235530846) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 118757993938976) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1384583) (lf 3416479) (lf 120959030493246) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 1080981565829988380) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644900102929465414) (lf 1135039055815114848) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057660081) (lf 693632411967373326) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879456909) (lf 1135001672419213317) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286629) (lf 1116987273641721900) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568621101206) (lf 1022418280415428628) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 136905775456441) (lf 999880487445430292) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143888236557) (lf 1117004866700378188) (lf 18143888236557) (lf 18143888236557)) (node (lf 855786745484361882) (lf 102261024309302) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859683) (lf 1044959919260631078) (lf 1859683) (lf 1859683)) (node (lf 3326229) (lf 7674566195271317061658) (lf 3326229) (lf 3326229))) (node (node (lf 99517413499043) (lf 837764092583575580) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 9298185936127558189114) (lf 1646665) (lf 1646665)) (node (lf 9150666052578913616040) (lf 6051207673089068548108) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457359) (lf 114360215797796) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 8117504237917893689392) (lf 1204357)) (node (lf 3288670247) (lf 1116991671687872540) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 9371909871923351961676) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 7231862344203410636812) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476770955) (lf 94567060045852) (lf 118761215164496) (lf 11476770955)) (node (lf 12819243151) (lf 1135039055815114780) (lf 12819243151) (lf 12819243151)) (node (lf 132505178579089) (lf 9298276037806919712880) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859763) (lf 8117423154432903200782) (lf 1859763) (lf 1859763))) (node (node (lf 10182836929063844724740) (lf 1144013269854748677) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098979476296204436) (lf 1135006070465806388) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14967087307) (lf 15234940950) (lf 14967087307) (lf 14967087307)) (node (lf 14020088513050138345532) (lf 84672461881366) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 85837127663781805736280084) (lf 1026938371845161046) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819308721) (lf 125351037239350) (lf 12819308721) (lf 12819308721)) (node (lf 9003074083391570215076) (lf 124807857881148) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457325) (lf 90170691190816) (lf 3457325) (lf 3457325)))) (node (node (node (lf 172037) (lf 3178857) (lf 127555697705016) (lf 172037)) (node (lf 12416589993) (lf 963872580610506780) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114947140) (lf 1080981565829988430) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484301) (lf 8191246158425383026700) (lf 16980484301) (lf 16980484301))) (node (node (lf 112709673787531) (lf 9060483100) (lf 112709673787531) (lf 112709673787531)) (node (lf 1369121227708629008) (lf 963864884029079596) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 134155184308420) (lf 1022435872064864268) (lf 134155184308420) (lf 134155184308420)) (node (lf 16980549813) (lf 675621311992741908) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910037) (lf 138547525812278) (lf 1677910037) (lf 1677910037)) (node (lf 66524279119913) (lf 9298077846437966217268) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353229) (lf 1022424878290599968) (lf 16980353229) (lf 16980353229)) (node (lf 140203706269886) (lf 101165136543766) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6375563279) (lf 138547525812320) (lf 6375563279) (lf 6375563279)) (node (lf 1613893) (lf 1144052852273938486) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1022439175163199568) (lf 1908841) (lf 1908841)) (node (lf 3211577) (lf 107762877497376) (lf 3211577) (lf 3211577)))) (node (node (node (lf 204807) (lf 3195253) (lf 999920069864292412) (lf 204807)) (node (lf 1417261) (lf 1144026463994478620) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 9150666042126304673878) (lf 130305886822541) (lf 130305886822541)) (node (lf 2089199) (lf 8191020979543525720078) (lf 2089199) (lf 2089199))) (node (node (lf 5435957263) (lf 810742499852582956) (lf 5435957263) (lf 5435957263)) (node (lf 3959857203) (lf 9371783753541599313964) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038389123694614) (lf 1022431474152505358) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130791) (lf 8560009907512451268628) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563877013) (lf 1135009369739460666) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 8855473082258443518004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690051105) (lf 1022431475628900388) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195149) (lf 8117504223624242528278) (lf 3195149) (lf 3195149))) (node (node (lf 10805772432) (lf 1135033558995271782) (lf 10805772432) (lf 10805772432)) (node (lf 56630687948871) (lf 8486466146488078221370) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803303) (lf 7674485122781442850828) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342661) (lf 122056528871456) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384581) (lf 3539325) (lf 8560226106682844512324) (lf 1384581)) (node (lf 97318390243469) (lf 125351037239324) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412365) (lf 1144052852273938528) (lf 53331750412365) (lf 53331750412365)) (node (lf 8892402629997261095088) (lf 84671925010446) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14027202705) (lf 837768495663366196) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337380) (lf 8855464070661142249516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348809) (lf 1022435872601735188) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641107641) (lf 104463537258516) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537051025429) (lf 1144026464464650316) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064438813) (lf 1116994970222805046) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892579) (lf 1022425978875985968) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 90170288537626) (lf 3490077) (lf 3490077))) (node (node (lf 125906229502117) (lf 94564442800156) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 9150666026733141884986) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 8117243009348296425484) (lf 909355) (lf 909355)) (node (lf 3260753) (lf 96768163708966) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 90119) (lf 3473751) (lf 104464745218086) (lf 90119)) (node (lf 8412526040113757855876) (lf 1135001672419213340) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094345) (lf 963882476215320652) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 8191048000041778364428) (lf 1941707) (lf 1941707))) (node (node (lf 1384601) (lf 3473791) (lf 114362497499206) (lf 1384601)) (node (lf 1062946280693907620) (lf 139646433230876) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750395977) (lf 9298240002412830916708) (lf 53331750395977) (lf 53331750395977)) (node (lf 958563) (lf 8117288046444081840142) (lf 958563) (lf 958563))) (node (node (lf 5570224147) (lf 1026919680013271092) (lf 5570224147) (lf 5570224147)) (node (lf 101716973740197) (lf 9298194935630231552044) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792317210438467608) (lf 1022405086409916438) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9187586568371679461560) (lf 114359142055956) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 18143888187405) (lf 125353386082382) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570810909) (lf 1026932871938015286) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598678076773038304280644) (lf 15235153968) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490079) (lf 999883785980313626) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335431) (lf 3375461) (lf 127555160834096) (lf 1335431)) (node (lf 7046766629) (lf 5234933788) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 8486529206778466173004) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 8191183108030599725068) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476885643) (lf 102263507337244) (lf 122059750096976) (lf 11476885643)) (node (lf 12819161231) (lf 810742494550982700) (lf 12819161231) (lf 12819161231)) (node (lf 131955422724240) (lf 1022399588180606988) (lf 131955422724240) (lf 131955422724240)) (node (lf 8121131061) (lf 8117504219226196017166) (lf 8121131061) (lf 8121131061))) (node (node (lf 810731505810817156) (lf 112159246352438) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307581975) (lf 837768493180338228) (lf 34638307581975) (lf 34638307581975)) (node (lf 14765605018) (lf 124804905009178) (lf 14765605018) (lf 14765605018)) (node (lf 16980476124) (lf 8117288050842128351254) (lf 16980476124) (lf 16980476124))) (node (node (lf 6375612443) (lf 125351037239301) (lf 6375612443) (lf 6375612443)) (node (lf 12752191664) (lf 1035953265466703926) (lf 12752191664) (lf 12752191664)) (node (lf 108203214782563297027211302) (lf 1859644) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309873) (lf 855771894291857440) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1351813) (lf 3506539) (lf 999906875724562492) (lf 1351813)) (node (lf 3959775267) (lf 1116994970222805020) (lf 3959775267) (lf 3959775267)) (node (lf 114912724082829) (lf 138546787385422) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 114358605185036) (lf 7584211047) (lf 7584211047))) (node (node (lf 7527046280383705464964) (lf 136347495137285) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686381) (lf 1116987273641377836) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 15234859020) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 693635710502256660) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410069) (lf 102263507501114) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 9150548929844295155764) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701903) (lf 1022439171941974048) (lf 69825498701903) (lf 69825498701903)) (node (lf 3449251) (lf 7674701301061115166742) (lf 3449251) (lf 3449251))) (node (node (lf 6375858191) (lf 1080989263820882020) (lf 6375858191) (lf 6375858191)) (node (lf 13758931139) (lf 8486421110491804434490) (lf 13758931139) (lf 13758931139)) (node (lf 66528037642343) (lf 1022439175700070488) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391803) (lf 8117504229121800667168) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598033) (lf 3449251) (lf 7674737351848366751806) (lf 598033)) (node (lf 33538393350181) (lf 131948912164892) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132620) (lf 1117018059967332448) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510795824) (lf 675618013457858574) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436088337) (lf 963864887183458348) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 9298077842039919706156) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 15234875406) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050661371723990) (lf 8191147083631627206676) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 3959660571) (lf 112156629106695) (lf 3959660571) (lf 3959660571)) (node (lf 105015911276699) (lf 9298239976024551850036) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555800609) (lf 1022413883576811558) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162383) (lf 118757322850326) (lf 3162383) (lf 3162383))) (node (node (lf 11476983971) (lf 1135043454599921784) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 1035930175722487866) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803273) (lf 6051198665889813790732) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342663) (lf 7010591500505180471332) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3211609) (lf 127554489745446) (lf 286731)) (node (lf 10847144904496058220550) (lf 918833285130780700) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270279) (lf 1144026463994495052) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 7010483400919983849484) (lf 1958059) (lf 1958059))) (node (node (lf 1138699) (lf 8926265351) (lf 8191345269503022563398) (lf 1138699)) (node (lf 1062946280693858444) (lf 1135032458745249820) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62127843418129) (lf 9372081021903331885156) (lf 62127843418129) (lf 62127843418129)) (node (lf 974899) (lf 91268994875406) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 1116991671687872517) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025317) (lf 9372026947921477763116) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711885015) (lf 124804636573718) (lf 16711885015) (lf 16711885015)) (node (lf 1040507) (lf 122055723565076) (lf 1040507) (lf 1040507))) (node (node (lf 51129505521677) (lf 136348502523982) (lf 51129505521677) (lf 51129505521677)) (node (lf 69823216705591) (lf 125351037091894) (lf 69823216705591) (lf 69823216705591)) (node (lf 130307766132901) (lf 1022431476971077688) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277089) (lf 8117504225823265783834) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3506533) (lf 104465953177656) (lf 1597579)) (node (lf 11342766245) (lf 126450682740764) (lf 11342766245) (lf 11342766245)) (node (lf 51132458688581) (lf 9150621000632472748108) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177957) (lf 999876089398919180) (lf 16175177957) (lf 16175177957))) (node (node (lf 42334217674763) (lf 5234720773) (lf 120960775323736) (lf 42334217674763)) (node (lf 1071953479747289230) (lf 8855247897879028072492) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14832836757) (lf 1022408384273760268) (lf 14832836757) (lf 14832836757)) (node (lf 13724936103172250566708) (lf 8191327224318187470862) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5838921751) (lf 8926265398) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 9297996781644673400884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555702301) (lf 1022438072027676698) (lf 53332555702301) (lf 53332555702301)) (node (lf 14093884496544902529086) (lf 747680005542428694) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228128783) (lf 131950321729632) (lf 4228128783) (lf 4228128783)) (node (lf 12349472928) (lf 1144039658134208566) (lf 12349472928) (lf 12349472928)) (node (lf 128108608413863) (lf 1022435875957178438) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473717) (lf 999887084515196960) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3408241) (lf 972891874627551292) (lf 188423)) (node (lf 12550774955) (lf 963882476215304220) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323589) (lf 1117024657037197390) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927759) (lf 120955675049996) (lf 7449927759) (lf 7449927759))) (node (node (lf 5301739535) (lf 138547391594524) (lf 5301739535) (lf 5301739535)) (node (lf 11879686313) (lf 837764093925867564) (lf 11879686313) (lf 11879686313)) (node (lf 52232775720983) (lf 1022405085873045518) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800679) (lf 6493974571253223391252) (lf 8523800679) (lf 8523800679))) (node (node (lf 5973155865) (lf 102263507648570) (lf 5973155865) (lf 5973155865)) (node (lf 16711622825) (lf 1135006070466150452) (lf 16711622825) (lf 16711622825)) (node (lf 6376054863) (lf 10738425888) (lf 6376054863) (lf 6376054863)) (node (lf 3383707) (lf 107762206408726) (lf 3383707) (lf 3383707))) (node (node (lf 10551960982613441822734) (lf 1117018059967332359) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 15369576645) (lf 9371864826031473524794) (lf 15369576645) (lf 15369576645)) (node (lf 62129454227497) (lf 1044959922884509788) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522875) (lf 8117540257918819696672) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760605869320014184452) (lf 3219847) (lf 8191291221909447508030) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 117654187327516) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523106831) (lf 1117019159478976608) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507191877809) (lf 8191029986742780477454) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456911) (lf 1035922481221517356) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 9298122878036193493036) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 1022407285298987028) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164280) (lf 101165002326036) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627467) (lf 1035940073541779532) (lf 12550627467) (lf 12550627467)) (node (lf 104466155454618) (lf 9372080995515052818484) (lf 104466155454618) (lf 104466155454618)) (node (lf 12986944728738600517664) (lf 1022431475763118118) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227925) (lf 122055857782806) (lf 3227925) (lf 3227925))) (node (node (lf 55528357437477) (lf 1144052852877934716) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466154191170060422) (lf 1144016568389992506) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855486620552901755048) (lf 8191020978444014092300) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359055) (lf 11006345252) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 548899) (lf 3342681) (lf 104465416306736) (lf 548899)) (node (lf 1035920284480454790) (lf 1026919677798285340) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 8855401037858544992332) (lf 15638012101) (lf 15638012101)) (node (lf 1071986468854513834) (lf 8560009903114404757516) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 5033271307) (lf 136348368306183) (lf 8117540284307098763344) (lf 5033271307)) (node (lf 12819243175) (lf 1135033558256893980) (lf 12819243175) (lf 12819243175)) (node (lf 101553901350691461298454544) (lf 9298276032309361573990) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007219) (lf 855761998687207438) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 1135006070465789957) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 1026919677798301748) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711885001) (lf 1022438071759241238) (lf 16711885001) (lf 16711885001)) (node (lf 14020088513050675347548) (lf 7010456384819777716246) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 51131384569877) (lf 139647037456462) (lf 51131384569877) (lf 51131384569877)) (node (lf 17114325179) (lf 1035945568885194806) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229124) (lf 15235219512) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309861) (lf 120956614574106) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 118759604551736) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 139646432886812) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 9298276018015710412876) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 8191210129628363997196) (lf 16980484325) (lf 16980484325))) (node (node (lf 81000834017446539126980612) (lf 117653515763719) (lf 127558113624156) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 837764092583657516) (lf 1450033) (lf 1450033)) (node (lf 14832672917) (lf 1022421578413490188) (lf 14832672917) (lf 14832672917)) (node (lf 16712114357) (lf 122055320911886) (lf 16712114357) (lf 16712114357))) (node (node (lf 963853893275631750) (lf 131950455947318) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 66524279136309) (lf 918833286473154612) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810637) (lf 1022408385615937568) (lf 1810637) (lf 1810637)) (node (lf 140204243271902) (lf 8191147084731138834454) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 4228079639) (lf 138546787385349) (lf 4228079639) (lf 4228079639)) (node (lf 13356277955) (lf 1135039055815114806) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 15235334214) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473719) (lf 8191210140623480274976) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1237127) (lf 3506545) (lf 13959299132) (lf 1237127)) (node (lf 1400971) (lf 1080976068271767580) (lf 1400971) (lf 1400971)) (node (lf 130306155323533) (lf 1117010363385905238) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974511) (lf 5903624714399380570126) (lf 1974511) (lf 1974511))) (node (node (lf 1140973581) (lf 139646903238684) (lf 1140973581) (lf 1140973581)) (node (lf 16174686353) (lf 8855274919476792344620) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151174) (lf 1022418280012775438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 7969714097152671875092) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877015) (lf 1035930177937129530) (lf 14563877015) (lf 14563877015)) (node (lf 34638710399003) (lf 9150611980239078457396) (lf 34638710399003) (lf 34638710399003)) (node (lf 17047478486) (lf 124805576097828) (lf 17047478486) (lf 17047478486)) (node (lf 3260681) (lf 8560181045397803286550) (lf 3260681) (lf 3260681))) (node (node (lf 6509830161) (lf 1080990363332509798) (lf 6509830161) (lf 6509830161)) (node (lf 47834058006599) (lf 1116994970222968890) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751456828358694338600) (lf 15571116136) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195205) (lf 8191345248612301635616) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646727) (lf 3441021) (lf 122058542137406) (lf 1646727)) (node (lf 97318390292645) (lf 1117010363385823260) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 1144046255204073568) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789224625) (lf 7010456380421731205134) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14026940557) (lf 1135001673023848492) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286613) (lf 1135001672419639340) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108004270018969750) (lf 124804502355988) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905775325369) (lf 9932603412) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 33537319477275) (lf 1117004866834595916) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504365) (lf 1026922976333217846) (lf 33539064504365) (lf 33539064504365)) (node (lf 827491) (lf 15235072038) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 8117288053041151606810) (lf 3162391) (lf 3162391))) (node (node (lf 125905692565667) (lf 918828887084204060) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528773) (lf 9371972912422530613306) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 675616913946230796) (lf 909421) (lf 909421)) (node (lf 3490127) (lf 118758262374436) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 114361021104176) (lf 1335429)) (node (lf 3825541159) (lf 1135006070465789980) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 1080976068271931468) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 7305649320498383061004) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624254603) (lf 98965106622492) (lf 8191345275000580702288) (lf 13624254603)) (node (lf 16040583345) (lf 1144046255204073500) (lf 16040583345) (lf 16040583345)) (node (lf 131955422757064) (lf 9372063014101892137072) (lf 131955422757064) (lf 131955422757064)) (node (lf 135256306630834) (lf 8191210130727875624974) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 10182836931263069331460) (lf 1144013270325116980) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339772796967) (lf 1144013269854765108) (lf 31339772796967) (lf 31339772796967)) (node (lf 14967087259) (lf 1022405086678351898) (lf 14967087259) (lf 14967087259)) (node (lf 114852565098911132447113276) (lf 6493974572352735019030) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663781805736280076) (lf 1035945571099918422) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819308705) (lf 131948912312374) (lf 12819308705) (lf 12819308705)) (node (lf 1892455) (lf 124808529051708) (lf 1892455) (lf 1892455)) (node (lf 3522861) (lf 91270202834976) (lf 3522861) (lf 3522861)))) (node (node (node (lf 303109) (lf 3260777) (lf 972881979022753852) (lf 303109)) (node (lf 15637815465) (lf 102261024309276) (lf 15637815465) (lf 15637815465)) (node (lf 100344827885064449117683724) (lf 1135024762163740750) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484269) (lf 108861046964236) (lf 16980484269) (lf 16980484269))) (node (node (lf 112711552835723) (lf 125353251864604) (lf 112711552835723) (lf 112711552835723)) (node (lf 1369155862660448272) (lf 94564442882092) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 120960776175764) (lf 1022438071088152588) (lf 120960776175764) (lf 120960776175764)) (node (lf 2007269) (lf 8117243013746342936596) (lf 2007269) (lf 2007269))) (node (node (lf 2214797335) (lf 139646903238710) (lf 2214797335) (lf 2214797335)) (node (lf 11511025036863824265240) (lf 98962489589812) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1826911) (lf 1022425977802244128) (lf 1826911) (lf 1826911)) (node (lf 1148553160883421374) (lf 855766396733718550) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6375858203) (lf 139646903238752) (lf 6375858203) (lf 6375858203)) (node (lf 55530505150531) (lf 918836583800078394) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454243941) (lf 1044959922079203408) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227961) (lf 8117459193125526880288) (lf 3227961) (lf 3227961)))) (node (node (node (lf 335879) (lf 3252619) (lf 1044956066809086012) (lf 335879)) (node (lf 33538393350187) (lf 117653516173340) (lf 33538393350187) (lf 33538393350187)) (node (lf 130306960629901) (lf 9298239994716249522262) (lf 130306960629901) (lf 130306960629901)) (node (lf 1974385) (lf 81373390077966) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 94566925910060) (lf 2214731789) (lf 2214731789)) (node (lf 3557187619) (lf 7896125292435443646508) (lf 3557187619) (lf 3557187619)) (node (lf 122610110881991) (lf 1022435872199081998) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130775) (lf 87970862596116) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416458905) (lf 1144016568860000314) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550600218) (lf 9150620987438333214772) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690018385) (lf 1022435873675477028) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244301) (lf 8560226081394077073430) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 1135039056419192944) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 8855401027962940342330) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404873) (lf 8117206980551277395980) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162439) (lf 127554087092256) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646725) (lf 3359103) (lf 114362363281476) (lf 1646725)) (node (lf 130304007577765) (lf 126450683084828) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434573) (lf 8855473108646722584676) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919390896) (lf 6493974567954688507918) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7674638256168252850316) (lf 918833288956182580) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93091568025198314593337364) (lf 9150611975841031946284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769431) (lf 1022438071625023508) (lf 66526963769431) (lf 66526963769431)) (node (lf 136904835801273) (lf 107762072190996) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51129237069845) (lf 1144026464598868044) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860077) (lf 1135009369000722486) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859779) (lf 1022431476434206768) (lf 1859779) (lf 1859779)) (node (lf 3522845) (lf 91269800181786) (lf 3522845) (lf 3522845))) (node (node (lf 6641602578041397330052) (lf 1026915279751708700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 9298239979323086733370) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 8191029985643268849676) (lf 614443) (lf 614443)) (node (lf 3342673) (lf 828753594928267302) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155655) (lf 3490135) (lf 108862791794726) (lf 155655)) (node (lf 1368103) (lf 1144008871808172060) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 112156629123148) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 84671790792716) (lf 1941675) (lf 1941675))) (node (node (lf 1646745) (lf 3506559) (lf 8191327255104513048646) (lf 1646745)) (node (lf 8707655931444491223180) (lf 1035953265466703900) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418185) (lf 9372026978707803340900) (lf 62127843418185) (lf 62127843418185)) (node (lf 958547) (lf 8191075022739054264334) (lf 958547) (lf 958547))) (node (node (lf 10134659219) (lf 1026919677798285319) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 9371981911925203976236) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691900403601495359512) (lf 1022407285433204758) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1121531562716496056) (lf 118757188632596) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 33537319477269) (lf 131950321729614) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570745373) (lf 1080976068271767606) (lf 68723570745373) (lf 68723570745373)) (node (lf 107598678076773038304280612) (lf 11812167728) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522847) (lf 10335256602) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597575) (lf 3391845) (lf 855785088431390776) (lf 1597575)) (node (lf 3825606697) (lf 117653515976732) (lf 3825606697) (lf 3825606697)) (node (lf 1663171) (lf 8855464088253328293964) (lf 1663171) (lf 1663171)) (node (lf 8389501005) (lf 855760899175579660) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624369291) (lf 102263641554972) (lf 127557308317776) (lf 13624369291)) (node (lf 16040386703) (lf 6862999537914772619308) (lf 16040386703) (lf 16040386703)) (node (lf 1080978823225868432) (lf 1022401787203895308) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389566565) (lf 8560226076996030562318) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 8926117942) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 8486340042399976734772) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14899822746) (lf 1022425977399590938) (lf 14899822746) (lf 14899822746)) (node (lf 139104597410012) (lf 8191075027137100775446) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 2214780943) (lf 125353251864672) (lf 2214780943) (lf 2214780943)) (node (lf 12752191648) (lf 1080989262411497526) (lf 12752191648) (lf 12752191648)) (node (lf 131407277777095) (lf 1022431477373730878) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375413) (lf 936836688792485920) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1613957) (lf 3539307) (lf 13153894460) (lf 1613957)) (node (lf 3959775243) (lf 1135009369000722460) (lf 3959775243) (lf 3959775243)) (node (lf 112713566560397) (lf 139646433230926) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523751535) (lf 118756651761676) (lf 8523751535) (lf 8523751535))) (node (node (lf 918828891447050372) (lf 136347495137287) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450153) (lf 1135001672419295276) (lf 1450153) (lf 1450153)) (node (lf 48934106587207) (lf 1022398488803180558) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147495) (lf 7674539170375017906196) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893717) (lf 102263641718842) (lf 5972893717) (lf 5972893717)) (node (lf 16711622837) (lf 1035926877187604532) (lf 16711622837) (lf 16711622837)) (node (lf 6510338127) (lf 1044959918857977888) (lf 6510338127) (lf 6510338127)) (node (lf 3482023) (lf 8117423158830949711894) (lf 3482023) (lf 3482023))) (node (node (lf 10551960982613844508694) (lf 1080989263955099748) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 125907840311491) (lf 8855355991966666555450) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500754985) (lf 1044959922616074328) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440955) (lf 8191291205416773091360) (lf 3440955) (lf 3440955)))) (node (node (node (lf 335897) (lf 3473785) (lf 8117459209618201296958) (lf 335897)) (node (lf 26941055082509) (lf 136347495546908) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 1135032458745249888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312604388730732592) (lf 7010438366023221690382) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5436219409) (lf 94566926254124) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 1026915279751987244) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415255) (lf 1022399588717477908) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 96766955749396) (lf 2039929) (lf 2039929))) (node (node (lf 3959644179) (lf 112159246516300) (lf 3959644179) (lf 3959644179)) (node (lf 105015911211163) (lf 9372026952319524274228) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555735073) (lf 1022418281623388198) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244303) (lf 8191345243114743496726) (lf 3244303) (lf 3244303))) (node (node (lf 12013854883) (lf 1144050653720461432) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 1080966172667281466) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803241) (lf 666609714691473420) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375437) (lf 7674674287159932289060) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548875) (lf 3227993) (lf 101166881374256) (lf 548875)) (node (lf 10847144912192706764806) (lf 98961281417244) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 15638012103) (lf 963882476886474828) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 7674566187574735667212) (lf 1859787) (lf 1859787))) (node (node (lf 1006739467) (lf 125353386082309) (lf 120959567364166) (lf 1006739467)) (node (lf 11879669927) (lf 1144039658134208540) (lf 11879669927) (lf 11879669927)) (node (lf 62128917192777) (lf 9150666050922397696102) (lf 62128917192777) (lf 62128917192777)) (node (lf 111830139851395718072385586) (lf 8191147080333092323342) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013723795) (lf 1116991672560844852) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 9298276000423524368428) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384921) (lf 1022425977131155478) (lf 14564384921) (lf 14564384921)) (node (lf 1007675) (lf 127553281785876) (lf 1007675) (lf 1007675))) (node (node (lf 51131384602653) (lf 138547391594574) (lf 51131384602653) (lf 51131384602653)) (node (lf 8523341883) (lf 131948912164918) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644005) (lf 1022435875017654328) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178789) (lf 8191291202118238208026) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3539301) (lf 7674737348549831868472) (lf 1335443)) (node (lf 11879653543) (lf 131948911968284) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 9150666036628746534988) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980517101) (lf 1044912086343712780) (lf 16980517101) (lf 16980517101))) (node (node (lf 42334217805837) (lf 5234720775) (lf 122060286967896) (lf 42334217805837)) (node (lf 1071961176731369614) (lf 9150395803058917769260) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 16443449541) (lf 1022413881831981068) (lf 16443449541) (lf 16443449541)) (node (lf 16980582645) (lf 118756785979406) (lf 16980582645) (lf 16980582645))) (node (node (lf 84023517546404981246148614) (lf 9060483126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 9371783757939645825076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057693) (lf 1044959918455324698) (lf 68725987057693) (lf 68725987057693)) (node (lf 14093884496544902398014) (lf 8191102048734865047574) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375612431) (lf 131950455947360) (lf 6375612431) (lf 6375612431)) (node (lf 1597507) (lf 1080990361923141686) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 1022438074980466758) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359031) (lf 1044923081459990560) (lf 3359031) (lf 3359031)))) (node (node (node (lf 319495) (lf 3441009) (lf 990906273405468732) (lf 319495)) (node (lf 11611234443) (lf 112156629106716) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 1135039055815114830) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 122055186694156) (lf 8523735119) (lf 8523735119))) (node (node (lf 9961593089371192508422) (lf 138546786828295) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879686289) (lf 837764095133827116) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 1022407284896333838) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 720657308266528788) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268893333) (lf 102263641866298) (lf 10268893333) (lf 10268893333)) (node (lf 16711622809) (lf 1144013269855109172) (lf 16711622809) (lf 16711622809)) (node (lf 8523604055) (lf 1022408385884373028) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 7969885235038023893014) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 1135032459349426276) (lf 1318945) (lf 1318945)) (node (lf 15369609413) (lf 102261024473146) (lf 15369609413) (lf 15369609413)) (node (lf 66527500738601) (lf 15235514460) (lf 66527500738601) (lf 66527500738601)) (node (lf 3350935) (lf 8191327234213792120864) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187975) (lf 3375485) (lf 114361960628286) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 1026938369496236060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784527) (lf 1135033558256894048) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507057856721) (lf 82472901722126) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14026940559) (lf 1080958477495304236) (lf 14026940559) (lf 14026940559)) (node (lf 837768498751226002) (lf 1026915279752134700) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108007568621101254) (lf 1022408384810631188) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 13872496543863466033208) (lf 855765297222090772) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102264984453258) (lf 1080976069681348684) (lf 102264984453258) (lf 102264984453258)) (node (lf 104466155389082) (lf 918836583665713206) (lf 104466155389082) (lf 104466155389082)) (node (lf 12986944728738600452128) (lf 1022435873809694758) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3277077) (lf 127553416003606) (lf 3277077) (lf 3277077))) (node (node (lf 55528894341157) (lf 810742494416699420) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575462789254) (lf 8486529196882861523002) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9150634525732254580904) (lf 81373255860236) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408207) (lf 104464611000356) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277149) (lf 107763951239216) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1035926877187244060) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 9150548943038434689100) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 87970325725196) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 94560953008133) (lf 8191327260602071187536) (lf 9597722763)) (node (lf 11879637135) (lf 1144040757645852700) (lf 11879637135) (lf 11879637135)) (node (lf 101553901350691461164236816) (lf 9372063008604333998182) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023651) (lf 999877188910546958) (lf 2023651) (lf 2023651))) (node (node (lf 83417800140907063963435012) (lf 1135006071070359604) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002839869819446395028) (lf 1080962874132054068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711884953) (lf 1022439171270885398) (lf 16711884953) (lf 16711884953)) (node (lf 14020088513050675347516) (lf 8117261029244364079126) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 51131384569869) (lf 117656670437462) (lf 51131384569869) (lf 51131384569869)) (node (lf 2089151) (lf 1080981565829988406) (lf 2089151) (lf 2089151)) (node (lf 9003074085041039229092) (lf 124807320944700) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162407) (lf 122056126218266) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3457383) (lf 120958627840056) (lf 1089541)) (node (lf 12416524453) (lf 918836583665713180) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140365) (lf 9372081008709192351820) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906676941) (lf 104463000387596) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017453136196747268) (lf 117656804573212) (lf 127558247841886) (lf 81000834017453136196747268)) (node (lf 62125695672361) (lf 918828887084285996) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443482261) (lf 1022425976460066828) (lf 16443482261) (lf 16443482261)) (node (lf 16980549861) (lf 127552879132686) (lf 16980549861) (lf 16980549861))) (node (node (lf 117657945956486) (lf 136348368306230) (lf 117657945956486) (lf 117657945956486)) (node (lf 66524279136297) (lf 8855355988668131672116) (lf 66524279136297) (lf 66524279136297)) (node (lf 2072797) (lf 1022413883174158368) (lf 2072797) (lf 2072797)) (node (lf 140204243271870) (lf 96767089967126) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375563287) (lf 138547391594592) (lf 6375563287) (lf 6375563287)) (node (lf 13624729795) (lf 1144046255204073526) (lf 13624729795) (lf 13624729795)) (node (lf 8781695141208057757862) (lf 1022435876628267088) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522871) (lf 104464342564896) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1368199) (lf 3424627) (lf 990910671452045372) (lf 1368199)) (node (lf 12550758563) (lf 1117004865827602460) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629957) (lf 1144031961552781398) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 666610814203101198) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731791) (lf 139646432673799) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 9150422824656682041388) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 124804099702798) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 8117288049742616723476) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780629) (lf 1080966174076698682) (lf 10805780629) (lf 10805780629)) (node (lf 33539064422427) (lf 9298185932829023305780) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690051161) (lf 1022424878559035428) (lf 53332690051161) (lf 53332690051161)) (node (lf 3293449) (lf 108861718052886) (lf 3293449) (lf 3293449))) (node (node (lf 53328528777241) (lf 1117019159478976517) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630151028807) (lf 1135009369000886330) (lf 56630151028807) (lf 56630151028807)) (node (lf 132506789404901) (lf 5460875833932270125068) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227973) (lf 8560280130087163756576) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1187973) (lf 3473789) (lf 127556100358206) (lf 1187973)) (node (lf 97318390292621) (lf 1135024762163740700) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644899552838074382) (lf 1135043453861691488) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1085498367919587536) (lf 8117261024846317568014) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11879587985) (lf 1144008872278605868) (lf 11879587985) (lf 11879587985)) (node (lf 31339638464533) (lf 1144008871808598060) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 1022425976996937748) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641238745) (lf 8117423157731438084116) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 51129505521691) (lf 1135019264605519877) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064504349) (lf 1035930175722176566) (lf 33539064504349) (lf 33539064504349)) (node (lf 843875) (lf 1022418282294476848) (lf 843875) (lf 843875)) (node (lf 3211543) (lf 8191075029336124031002) (lf 3211543) (lf 3211543))) (node (node (lf 125906229436579) (lf 94563234840604) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416071) (lf 8855473085556978401338) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 7010438364923710062604) (lf 892971) (lf 892971)) (node (lf 3211601) (lf 122056797306916) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 118759067680816) (lf 1597573)) (node (lf 7046766631) (lf 1144013269854748700) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 1117004865827766348) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 90169349013516) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403045515) (lf 3624108037) (lf 8560280156475442823248) (lf 10403045515)) (node (lf 16040468623) (lf 1135043453861691420) (lf 16040468623) (lf 16040468623)) (node (lf 114912656949392) (lf 9372081028500401651824) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007157) (lf 104463134605326) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 1144013269854748679) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638441930791) (lf 7527109350565335220276) (lf 34638441930791) (lf 34638441930791)) (node (lf 14966939803) (lf 1022407285701640218) (lf 14966939803) (lf 14966939803)) (node (lf 139104597410012) (lf 720658407778156566) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 2214813719) (lf 1117010364392734806) (lf 2214813719) (lf 2214813719)) (node (lf 12819243169) (lf 136347495694390) (lf 12819243169) (lf 12819243169)) (node (lf 57731273252903) (lf 124809065988156) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211569) (lf 8191147090228696973344) (lf 3211569) (lf 3211569)))) (node (node (node (lf 565253) (lf 3359083) (lf 990896377800671292) (lf 565253)) (node (lf 15637881001) (lf 1026922976333217820) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947084) (lf 1144031961552699470) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 8117504218126684389388) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 125351036682247) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124826914660876304) (lf 1026915279751790636) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 134155184308372) (lf 1022439170599796748) (lf 134155184308372) (lf 134155184308372)) (node (lf 16443547829) (lf 8191029990041315360788) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410071) (lf 139647037456438) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289750265880) (lf 1080962874132250676) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332690001999) (lf 1022431475360464928) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260675) (lf 936831191234347030) (lf 3260675) (lf 3260675))) (node (node (lf 4228046863) (lf 139647037456480) (lf 4228046863) (lf 4228046863)) (node (lf 11953832472922519257092) (lf 7896125300132025040954) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500755045) (lf 13959454800) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277113) (lf 8191246169420499304480) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598023) (lf 3375481) (lf 14764703804) (lf 598023)) (node (lf 26941055131661) (lf 6443089948) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 9372026971011221946454) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454063665) (lf 5682272792713718054926) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 837764097616855084) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 918828888426643500) (lf 3557187603) (lf 3557187603)) (node (lf 135804653084887) (lf 1022438071222370318) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783975) (lf 7010501419716539875348) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563942553) (lf 112159246368844) (lf 14563942553) (lf 14563942553)) (node (lf 94905178115550791936065562) (lf 9298194940028278063156) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690018337) (lf 1022438072698765348) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260685) (lf 114359276273686) (lf 3260685) (lf 3260685))) (node (node (lf 11208532131) (lf 1135039056553410672) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 9150548933142830039098) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 78074720927756) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211591) (lf 91270471270436) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1253521) (lf 3383707) (lf 120959433146436) (lf 1253521)) (node (lf 130304007577741) (lf 131948912312348) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523155985) (lf 9298194966416557129828) (lf 44535523155985) (lf 44535523155985)) (node (lf 1085498367650955440) (lf 720654009731645454) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1204243) (lf 918833289090400308) (lf 1204243) (lf 1204243)) (node (lf 93091568007182266614972436) (lf 9298185928430976794668) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332287348761) (lf 1044959918052671508) (lf 53332287348761) (lf 53332287348761)) (node (lf 1121531563521933528) (lf 8191246162823429537812) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 33537051025421) (lf 117656804573262) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860061) (lf 112155421147190) (lf 68723570860061) (lf 68723570860061)) (node (lf 1859747) (lf 1022438073504071728) (lf 1859747) (lf 1859747)) (node (lf 3408159) (lf 96767358402586) (lf 3408159) (lf 3408159))) (node (node (lf 8412490009117514285188) (lf 1035922479140667420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286981) (lf 9372026955618059157562) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 82472767504396) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342675) (lf 101166210285606) (lf 3342675) (lf 3342675)))))))
set_option maxRecDepth 524288 in
private def p37304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c442872aa31b187c23e841f015e10fa8c5c6a70e2d4626331918790e221cc4265185a18e212a8c1c63f22754606386872ca2ff094c157516f8af218e489d42118422196c5b5916d87222c628b3c38d16310846300860922ce08cc116821116d245bc310916ca2f7457c43e516f8c0218248b38233045a08445b4916f0cb62dac8b9870b045e190c306872d10fa1d344378717050a2abc1c38a1aa2df1a7c353859716a945b68b78b548423084432d917316d50846108865b16d508461089163a2da2d02108cb1907221c348b3822d0466458c5aa85750c86081c39988830e8a20d4108865516ba2d8c8bd85a2a2fb219441a5161a2c2168a8bdc5bb0b7a458c5aa51798c1a0daa866d0cd0bfd45de1ed85a4a2eb20dc4298804a2e71b4458c5167a2ce19645ae517185c20d628b5c1550265459e8b386d51631459e2ce916703be1824300865522d62d548b885f1082a1af42cd516ba2d62da432a8b630c3615dc8b381df0c86081c2de86a70b4620c43a68825109621bc2c3861b0e16190c30686010e2e198c13282b5050a2aba8b8d16703be1824300916f8d7a165a8b1c6090c02458a8b6c545169545ae30090c0a2d32dac395c70d0e55459e489915ca2c31c348b0516583a2286a8b1c6b70b2d458641a874511061caa8afc87f10dd457632c8214a2b7196488a433f867e01b48acc7bf0eab21243aa5157876a0faa18dc045045a077c100431186221a5418d515590da1e228a9c10b0d394546172836a8183195406480c10c62453e04e82550c29453634c84eea297137c34e51498086056404551478b5a103c895514583be07fc0fe86bf0629450e0ef81fe876f01641db5141845e08b414243b7876e0fa289fd0bb07de44f6204840b08bd44ee1268614a24f0924893512b80ae44aa89cc0570462022a89bc109024900060068001044607c21b3c16f06ce44d628f8614a26704240ac8124a2634464061912f849218fc896c4230c2944ae10a803307d944a620584a4a24f1964156512580b2103c04551239fba197c7e5511d80824472890c39b1f41447e2bd86df0d394476084830b0249446e88c80c30c7e0a1288cc0410181445e1ce83a120291e464368790803b015c00e5115845a015c0ef8214803b085400e808a8fbb21ac3ee51138db244423e2c361039a1f14439877ea223196c1cb8736a21f18d435b8720a21b0d341a7808aa2171c3436883910e65442620c808aa20f149c882c42707d5440e43f87c2a2031c3417086d106c243a439650ff8efa15aa251c87f1035127624e8083094543f629c90eea1f711ec20f843ea1f31a5439050f18c26149a876c47b0add437e126836ea1bb18f414450d98aea1aac31290dea1af181c1b550d58c7a430635c8720a17b15e42ca4c4b8e1a0e3c0b2837b04860d72581c3470629275620986fe8e9742f46478c931896324486a85291522074485e8c8f1926312c64886af0a92275486c874b0e411df6863881a8e9743045fb86af0e1a181c31d863d18562c0c057838116b60d1c172831506e204540b18baf03321b443be872f0e962222860c6af2181275654881d1217a323c6498c4b19221abc3908a9113aa18ec31e8c2b16063ec40578e3101e2032286ac6af0e45431609681c6a1830dec5818c7d8c7a1c82625cc4b17ee0e3c86b90ec9897152438690d918fa21bc3a6887d189531f6860870d21e243748628b0321aa1c6438d869f0d521a9c30b862716b631f461590f783f643ce2bc83cf0b35435638690f721ba431458190f30d4e31f431c90d4a1ef0dc4309824d1606431487ac5290a4943ce38690dd218a1c5458186170c42435463e50f185ca0d945ad86a921e21c641c28a90a1e314a42958c2b21df108c29250d38d5218a486950c184a64302869c3830e2d4306386836b05ca43045ad887d0d521d3443790dd21a61c62876d0eb1521436e38690eca1a31c34868874d10de436c3e28743110243b639787310d0617d438b50db86b61a2486d50eb8a921c340b2852f21a21d3443787190d061a24397835b21d32204872c8730f89434638687c310fa0d6c346872e98971cc43278c4aa17b434464890bd0d4631f431a869f0e4142f664990d9217a2fdc8688c9113aa43945ad82e50d7643a4303863b0c7a0dc46158b0302da2a44063852d015e14dc72650e9a1a23244873c5370e4d439664985490d8a1c34397887d0e9a217c8688c9121ca1bbc19a8baea1cb21f43a6882509f21ae429b87270976185c31a863d077631f458190e38aea437e0f78588a17b437c64985490d8a1c341c7872f11021d0c3e290e3217a0d6a871c1651521438623d856aa1bf4344648853721be2d6c1bb8a90a1bf1aec393863d16060dec54850d1a1a243762978a908ae3073c2b850db86ba17dc38b50d199261b142a4870d21a221bc3a6887d0e5e43661c88baea1a31a84649870d0e2a1c6430b86210c5231f458190d117ee435e1bf8a90a1a3093486a90d106e1435612690d306ca2a441c28b5b0d7e07ec142839b0625434e1b590d185ca2a441c28b5aa19f07442b650cd90e62102865c6a10c4e1c5a864c2e106bd431e43f887ca18b18a438d83871521430e35c8726a1832ebc36883910e5d42fe3a48886833b02bc0ce50bd85c22eba85dc3b707e142e629b85208bd714fc20f83db08e517a62f480890bd5) (ReplayFast.packedGroup 6 0xb2c1d5517185aa0b4c045435d84860df41ae5169858a459e32a82aea2cb14bc8b1c1d10add2d761da84ba968b196c8cf4b418dbe195c39b4aaf8e1e0e34410490f8dae47e2421c243048a07c2401d1e10e6d190e43288028423190c5958607042120fe0578dfa8c87190c5b4863b167220fc20f8b40907f190c5b48605107e14f485c483f8c862da43178b630c6a2d5431d8b39168211f432486170aea18f455782430e1e17fc41f887f109619842de8b5d0b76210c42988850c06180442083d30b661b0c36f91689083192423e85ff108211ca486c8230fe91fae0b0823b01f6022a3a3c7d10f99190e3a387eb155e18fc59c86332342190c43b887110a621cc3f9881d0a7a2ce45b18b4b093a2d0423d856f083e192485084750a3a06847c847478fd62abc4878b6b121a190c437887f10fa45cc3a34b1985820aaa3a3c63316c6191c3a3491385820aba487c601072e1cea41bc853106d243630285290a411fae387861706fa1fac43f886f0c86462c8d08b388fd70df43e187ea8fdb1c3c1c691708fd7090c58c87af8e1e0b841c583588e5b21f43e1870d0e5a1a341ac47478e1a459c3964743a20621ba321c70f0c2e1c5438d86a706fa2d5431c8aae8423190c5b48747042214a48614211921a244c48792010e8e190c5b4821116d62d045a587af16c612043a147af8ca618543a6c6930e411d0e1088b6b121a2d2c3218b69143607448b1856f103a1d0c3f4881b0e9a1fb43a38553168a2d043d78b390a720e5486b47af8c9208445b585eb231a2d74557857b0cae44ea3a3c64316d22d045a591630c7618bc31e920516722d8c5578a1b03a214b48dd918c8e8b21cc40e46439696190c901918f23662d2c5a092050c2e180438591630e8a2d8c3a38b390c6e2d54353871510e21d0c40e87ae8e8f08445b5890d0aa62d145a08b4b22c6107c3f5874d0fda11cc2f583d316ba1b7c3a347eb9696458c40d87afa2ca15ba3a3c70b0b7216cc10385bb0cc2212c42688510e9a1d0c3a387af0fda21c440f84750e2a15bc0d386830d1206b41978b188e8b08445b5890d16962d0490286170c021c2c2a98b4522c618cc318862d155e2ce45aa841f0aea1a9c38a886f10ea21dc3a687450e8e1fb441f88290fd611cc2f585ff087e0f4c5ae82610dbe161c2dd85b2a40b120423d8b630c622ce2901c21116d624342a98b451682244c2bd857d16ba0fc41ed8db4a31f08445b5890d1226243c8c752018a36147c8d2518f8732196c8c7464384222dac5a086430c9a2d741cc86df0e6d463e30a851f0852109c8c78372a37321fc3f651778aee45da8b6c74d10fa45b48dc51ff8d9a192c39551b98e1a46e28fec0ed01a1463e175918ea3f7183c29251f9825a0cba8fbc3db0b41084648691990a3a286c1088b69169614bc1c98b19072241ca87cc69505d612ec1e280348423094c489839306de0dac34a91f516c6084487c860105660aac076809f01a143e6129839321f20daa8fac62f0e4147ce296862b015e43ea8f8c6b90e4547be20a808aa3d7108c29a8524a34b47ac1b8852505d6469286bc7230e4a1a5486b51ed8eaa01b28f5c6130a4947a63c587bd90ba1ef2420c84110e61fba409c8130f8320643e051e787321cea8f2c5ad0bdd478e3188676a3c31a641b551df8c8e1caa8eec6550cf9476e42185fea3b3194c39a51d78c0a1c928eac6550555474e0968f6ca3a31b8439a51cf87b642428c8c2eb05da464429351cd884614828e5c74310e1472623e8664a38f1d344378716a333094c8cc51c584a618528e1c3cf08bd470634a84bea36b13e425f490d921a14dc8da47318e1a1cc28dfc25902da0dc28dec083010e076a8ddc7e90e8620742b751b5a36a458c85951b990422c628dbc64f0e6146d64868b4b143614b459c8423217124365a58b69236646dc5b48b4b236a458c4869074a2b3194c39d490d8e16458c488890d072a2dac58c88211fb621f41cf839d0e9a408c81c881b22b146de8b28b4aa36b0e248da44a389461fb2410c6d10e5d1d263a48820a36b094c1b5869916320e445b5865b0e794566113856f0ada039c201814d00da45641a051b38a5e286a8d8c10d027146be323910aa34f18a48d3872aa2c7458c5a2854d1681458e8b18b6b0a7a1b841ca8738a35b1c3438a91aba2f646a638686cd0c961cb22d2c5770b49469e8bd871aa33f0e6439b45738e9a20fc2ff4211842215cc18d81df121e08b40fe916f049a244c8cf91a585da468e2149190a33f244c4878371233b029c0b59191884e00d28b0c425084200d22b9c253168215448ce8b390c3a458455786470e1a08441038573233e45bc89d8b550c7a2da4353919110fa1d344378715234314c450d519fa33a2ce430e8b4108fa458455786470c0a464443e874d1096199415a8284a33b45845578b410422081c31f85510ae644b28c7c2ed006945868c78b408ae7191c2b985790af62d545ae86cd0b7a45828c9d17d1105463e8c78b390aa2187c323870d0422244c4878423233205ac0b68a1b2336185431d8b69070e462c8c9886ea33715f42bf8034a31718ec31b8b6923162d528ccc39306dd463e108918ea32f1b3c2a5872aa32b214c3f5518f8aa211f430f8647231e199442591938e9a21f48c8d1730e55463e20f847d0c8e0ad41c982af019611d458c87f30da2)) (q (ReplayFast.packedGroup 6 0x1ff23eac7cf0fc91e9640c87a48f2b20643ca46ad90da1ab23cbc86d0fa91d6643587968d5b216c356468f90b21a3a2ffc8470bfd1d5e42285fe89531ffc254406d8eb201b23a8c75700d91d3e3a8806c8e831d3c03640178e82005a39fc73f002d46de38691b686b31c3c1ac43618e1e0d821adc70f06b50d7e387835e8e2b1c2c38a471d8e161c7238dc70b0e35432e38590ca8e671c3439945878aea161a2c4c5750b11441602c91049eeb014c7ba516b80aa45aa8fec05323f945a61249168a3cf196c8f3515d80ae45728abc05922ad46c602a91b0a32f193c8cb5143845a450a899c0432265451e1199146a26f010c89b511d82b2447210ac05704290fb602c83ec87e301641f843eb80b20faa1f4c05907d10fbe02c83eea177016485d41ff808a07fa063c041018d030e02080c283d315fc0f443b98afa0ee2092c043024916e62bd85b8826b015409a413980aa04e209bc055026d034602980d0818b010406240c980820322099c0550265165e2bc85968b3315e42cc45b78af616da2dac57b0b6916ce2bd85b283fb01140fe4205808a0812100c0450401080e022820287a3011c1e850d38e16434a2cdc5790b3546a602991a8914b011445252218c5a488291dc6332475387e13482651c3d487e073921ea4731b64914c6b30e01487e1fb84948147028c30a4f7d9efa3e740d08e8ca40713f47b251c79be23ae40bc8f10a3573ec482a856920b142fe308860f0152466a3fac70d0c9e11d439990bf0fe946a60778f74a1eb092407780f5055a445414350c98d261a5c37f4f758146034277bc05300ae0ab2719c6b10bbe1bfa4eac62503de09ba490c41f08f611d2484c6b30a2e1c0a2cac6b113aa1652384c6dd0d66143438147078e0e1a4438448fb9c663bdc0c28fb291f305540a9870291db144c27a48df8d661a7246ec8dd031206346f648dd9e12061472448a580e60094100487d9c1a3b440c98fb290e33dd479281b31d091f3635985150dfd1e6603e807b008a010c03b8079247e488c2ed92570f3248e4901479980fa01ec03b80792446176c92b9113247648fc02392210f321ad41a3921f05ae21c443e8951126227044e88243071a1fb43e687d1235121f631491130e161a9c43e8243114a23741c7835891bb1a9c46dc70b238d2296385893d114a1c743e1c86f10fe1f0c3d748a58086011c8d6487d8c5201f403d807700f2495c88982cb12ba21f40ed83aa90fb0e244524871808e488447688df11d223dc46e86a723551e6603e807b00ee01e491185db24ae444c91f80472442236c314879912a2241449889c113a2090c354838d249d1e6603b807b00f2488c2ed807d003a0b2c32a92570b76444c47d82ab0482184c43e89210f3223e41c688708f331a9c2ba86290e1607bc16d85870f3220a443f88650f8621d4484835e92431a9c2ba86290e1624f448e81ef0b0e1e64414887f10ca1f0c43a90c912131c740b190f491f71a9c31492230bb616ec32a91130e160e24484887d8d4e15d431488fb12a6257449081ef0c96161c4a288250aa221fc43e910a90e318a438586a710e224261219229123a2424927c64b0e5948a612181ef05b648a43cc4871808a21c447d48db80fa01ec03b80792446176c92b9113247648fc46d88ed11be23dc35488dd23570e348d580472442493c4745257859619541298393003a0aaa8d6c529098521c60f78fee8e8b1d1443848a592a62534452852f2359480e0208045246e480c47d838311bd1cb6385872ca4ab051419f52538d66130a3d3c575104a1e9c2c382fb0b760cc438052518d4e493e31087178e161c5a913c57b244d493636c922a8f3315d441287990b0e09bc2dd82b50cf1492e36c8b448f5b1eb43cdc8530f3549267f68ef505ee40aa923c1791a391c663858718a44f176c36d9226a48b3b7470b81791ef1457e2ed86510cf11cb638b915f0e591fce42987f2a487490470581791ee149060b881851c01471e8e387c2a43f010c022921ea47f01e403b81db247d46a644491a8a47f488c2dd80472442273c2ba923b11ea1894165911313d648fc48b86ab03de161c412887f0f860ea41c9893912b2090c1ba87eca47f010c0229238a47b0bec415c82b10a61eb291dc041008a48da91cc347062148de168828ca46b183433e52338806483a918c1ef1aa948be10c8d72a41f483c036522d80da483c05c522b8ca61cda914c87f0f860d62913c6510b69489602180470982130c27c85290ad5488e32a82cb0cf148862bc9220906b20d443287f0a4431ac42ef8594a43f0d1c18b521d8a1a13ba90dc8531055486632585a08ea721743a9806c892b12548c7d18f00d9478603691e103e1485e414886510e9481690392050e051dd64358774a40b05749025215901a1dae436876aa4270de4567521195660de456d520fa4121d42407c80f10ba45563c581d88eb745543ad47b390ca1eca42bc86510ae1a3a3d4c8730f51483642e880e8ecb21ac3b2520b8d9a192c27a84f30a7a0f4c39991930b4145d636984d522ea16823fbc7f7241321b43ad520782be481607b808aa4070df41bc88daa403105c37f51f9934e26a404551e18f221d428ddc5090eab01b43aa8810a31f463c3a951b38806052c2b48509092e4686407918f90ba1fe24e9c9d113a6022a8c6c0ef0115462e0b0808aa2e7) (q (ReplayFast.packedGroup 6 0x48fc23d8b86a4d724cc957908b24fa49aa92fcb8f173a1abc36c923f170e127423d9085081a103c37f525da43e2ed428792a72545487e9548bb3173a497c5cb84fd0a1e021c09b86a1175e1b1c2bb8b8f0c9a0f6c90f852b170e4974955c8590dd6217e411885ea43f24cc9578baf0c9a2ecc350853d25563d9493590ad079a1af428e90bd1f2606cc90f52ab881a105c84292ab211d4abe04480870106449420d908aa4bf143c28592a917661a845d786c7173a14f40438b8f0c9a154c5db91ff110a220c44088370ffe472c9318b8724be1a44956c3cb0a6a12ea954cbaf173a4aa45cb850f0112021c0418933171e15541ed86d90d6614543e68419224a105484284bb255711ec29a8b86a553143c953c933254116562f08594a5431b742888089010e020c35987cd224a105495052a586620c4a951cb8f17662e74287808701062ebc35c90c1247e18d45c3849d174e17a423d85bf145e076c0e88fc8a4fb102431a927ca543130427a928b820e04ca940d1cb10c1490608691cf82a604ca287d28b0a1e2e7492b91cf17664a045db926f172e490427e8161215d473e5ce92572516473c5ce92572516143c5d7926f176e47fc44091cb126a2ed4357923f253f2e1c5ce8b8f093a11ec852529d88f211ca94cc23f0bd94a2e29e850f175e2e749458bb723fe22048e59281126a2ed4944c6af0a6e1c8a940cbaf23fe22048e588830ffe1b341988bb3252e2e9c94086a124c64a2437652978d4616fc3764935868e2c5c4998935221a434c3548ac324c62e1c2119299017e18fc294929708ce1c5c1e7929b8c422e9a945cb9d0a1e2ebc2a98b9722262ecc27e929b171e0fbc94583db00fe1464845529b847e17c294cc347162e1aa438c871521a6185c5619297926a24cc1a3834f221a2c5c16680bf06f20a241268b78a52b0abc158825104291e963d28750a5270564092529184a60daa947c2db06b5451631b9144a51b454c09252859fba3f4c3748fa2a49f1d443d282bca1f343e485b450f973a495c28791cf0a1e493c03f8085250a17c4945cb97173a2ecc5d78b8f07de12941ed9085212611ec944d25d170d4a1e29a83cf09754a162879283a2261552938c12f0eea1d02287cbaf249e02148988bb30be249645ce9257176e47fc44091cb11061ffc442921b00fe12942879283176a1ae4887853724e24302941c6c70d42498c5c3853524ba42d43758563214d4a068878bb4a4ff1af485e527d8d6e42f2898c6dd010a144c38391310e05470e31b91c2a4f7027c8fe5279813e034293bc10d02dd49d636c8734a4e312ec30b8ba707761a8c2df858489ab1b4c44284d51105496e16482c70115135641b8643108613542dd84f90e0d493e5d78b9d24ae496c9388bb32482493c9378bb723fe22048e5910f176a1a849318b8724e7108c9395271a4b649c45ce52738a6a1482938d2570e12473a937c65b23a1473e5c78baf172e0fbc8e7526d872e196c39d50e78c6a439a935cbb3175e2e9c2f485bf216149a616d8360833b07440ce5267a2021c5292dcb9d175e2e3c326925b176e15543848bb324ce2ed486086350c762e9c2f4849d170e16fc23d90a6a4cf2ecc5ce925723fe22048e588830ffe221441b921b0d9a1a849318b8724ba497c29a869109be12ec1dd83cf174e49963108584a4c714ac930c6270e29497e8f5925d0b421bac1e984f9234e13d292ec5bb0b7e2e9c8bac63722e9496e5c78b9d175e49645cb83ef07b6444c5d9851909fa422a92cc6e1222117ae23d85eaa4af151c5c7524f97662ebc5d385e90b7e42da920cb9d17662e5c28c84fd215d48fe31d853b0e3d48de07c81daa45b1d242b5521f8c2e18dc38a8b8710ee1fcc49052199d1206a4737520b839e0eaa8fbc227067d476e11e85ec859b0b3c166808aa36713cc8d3c10d026545d635e9145879e42f289fc7510f4a0afa898c6b10bd94486310871ca23713f43755107847a17c2880c52f145d43e681c86e9215d43d61da83ec8f4f1aac3d350eb8e1a482a476c2ed21f121fe028921e90e700e49164841883e2102436c70b234d1f1638787c485870b0c87a486b8aee45d2060c04101812196022914490c70104898485d8082446a2cac5790b29216e07291b290b31b4c8fb485380b244fa428c059220d21261bf90ea908f0e3488045eb8c9a17aa098c13111d921160c39240908715dc90c483d8c6648da418c03d10850d76387835c90431c344104829873a44822c2c5750b09045e01d81168b4315dc2d041f1807a07c21dfc03f077d0f0601f83c0816b00e405a40b7807202da058c039016102ce01c80b2817300e405c412f809a04ba08dc03b0235033e02580ce841b013c106420b809e082a08ec03b02390f0e01f83c2841f013c1074119807604621efc05107bd0f8602883e087bb01441ee43e380a20f8a397c70d0e5d168e2bb85a28ef321cc3bc47e990e61fa2413c873104d208e43f88308e7f212439f47d990921f623c9c8490f251d7e424875e8ff7212441e47a390921e8a3f1c8490ff51f8642487e28faf21743eb476d90ba1db23e8c85d0fc11ede3e887b68f3b1f443ce47878fa21e1a403c823100d1e1641187848ef7208c3bd481990a6476a40ac85310a11ffe43288628f5721943d547cf90ca20a2254c7cf09511f6e3e787da8ffb1f3c40a47e58f9e) (ReplayFast.packedGroup 6 0x4629ecc10302e204629ebc06b00ce018c407c80f0a094e9e20a8631274d4f5631685eea7a7103c2d683eaa7a30ec41df473d8cae1cf29e7c569215d1d8e1df87db0ec54f360428518a79701fc28c53c988a6129a9e3c0f509490046008820aa78b103c1f753c38d2212fa9e0c6010c161192997c63f265d4efe3ed8772a77b057c28c50b78cbe42da9ddc6fd0be14ee6086916aa313186c8c453b787f61d4a9dac12d26ce3d929d9c6050c260a129d8c63d275f1aec39353ad888a115430a53ab844600f4026813f23d94ea628c86b30db61a72257c4af0d394e9e2c583d08f2b044434e476182020462187c1e3040107c6184812480d308e40179153061e163c100406580d2019403581f10f2a1dc43b093a5822e002c05853a389ca04d29d0c7950ec14e7e9aa8118a73b040c0bc8118a73713a41f453998132030a9cbc6e10e6d033e04780cea72b025c07480d0a72746049c8d0e906b14e3e04d938d81ea030a9c5c235040146268c48714a3df011c8f753898ffe1bb29c3c6c109814e1690b8584a7071a341ac5381880636f29bfcdad1ade167c6e3537d8f2a1d4287ac40921e94dee3ff8882a6f307740f8537784f607fa9baccff05f235829b9c73126e31df42b7536f870e4db6314871aa6d745ec38d536981e203229b3c151026d4d9628e9198a6c7410c1ce902a85fb1eac17e536188f630529afc22523d94d761cc9356a6b72d1434c8372a6b31a8438c535786da0dbc34c860d0e6d4d563af876ea6a347b49a853538d8a1cba96fc39925bd4d464088506a69f189c38d534d821a04d29a5c2d906514d265e9847b178d4d1e3629328a68b1b0434e534383d6161a9a0c1ef0d56161a99fc39110414cf616c8856a5c70e5497092e30e414cee3638856a67303dc0ed53378d761c8299ac37f06f22862999c24905114cc612482aea65f092430a532d83de0bea571c62715c52cfe59b847b167d4cae3d087bd06814ca638a917b0e5d45e639c873b0d3245e2993c6e30d394c9635f90bca60f1aa43149306a647189c60e53218db21ce2966c65b25994c7e3148714a63b1b6c2dc52fd87264bf298dc39305820ea298cc6dd0d692ebe3548bae88830eec22053178da21b2c64e53158c9e442a989c6d90d694c4636b86cb18b51ad635a83470e054c3e3069150a61b053c099530b85ca0dc2984c1fb0b2d2b8e3148ae2a60f0e0c38e530585ca0db2981c38516cd4c061c58bfea5ff09641b750f78d7a43da97ec25322a14bee1c286a90e314be6121837d0f5d4bde3ff86eea5eb0b8448752f38d42498a581c6b516054bc63098288a5df0e2c976c2e106b54bae0aa8136a5d34ba45b2837717f94ba61c2837f16514b9e040808503b54b962dd8596a5c718043038802a5c31a4434a91790e6d4b7e32d825310052ab6556838507022c2a556cb65070e2ab296ec15d03b602041a852db81060f4296cc6bd07a14b5e1e284baa5ab01fc25352d382ca0d6a968c2e506294b3e0a88132a59b0e5c39e52c18a92193c8db847b25822482965c76b0e9d4b260fd86390b354b1e1ca92a6a58b130c0af84130a3121261c7884891db47ac29a816d11d94b0e126836aa58306b42b752bf8bee0d8295ec2e50d394aee44091cb0e294ace31086a70e294a9e1269150a53f026c88c525783e60a1249ac6db1269143e5ce92570a1e49cc94f52a1971e15b2933d0b90c0a43028a2c6df0cae1cd2873c39325212ede1a38700972f13f42b64b8f903a206c8e590c70e2a17d43954b798b761bfa58bc5bb07a616ca49ac5d916f1143e5c78b17176e143c5cb853d173a1a7c32786b30d7a2ecc5d386c50c421cac44091cb24cd143e5c78b17176e193c29e893517661b1439588850fe6143c5ce85550dc645145da923f170e107c23d847307a619642d985b90466439c2f9841b082a14dc25d51458c9e1b1439588812396220c3ff86a124c62e1c8a28ba70c42499a8a2c6a1228a4a1c92fc5bb220313e437549358a1e1b6c58b857b173a155434e925f126a2ed4953850d220124d65d3850f0db615ec34e89330a1a4a8438486ff0b7624d294dd17b0e2d24d63538621126a0d1c1a78877243616141dd84c10216049292fc6db0bb21bfc26e8b78a203497c3844b798cb216ca320c6410c292c5e5bc8b17172f1ae45da4b178aa62e5c5ce853d0a1e2de43598bb309fa1b2434f8b8f245a2e1c35e86c10a6a2e9c58b91010c421b0435e869f215a1c5425792b3096621d483f851925623c2c3ff808507d21bac37780330b060bd41008fec96f32e742a98b970a1e2e3c8898bb309fa2de45da923f170e127423d909b2566430429b85190c6a056c95884c3223f0ed41f44b798aa62e5c5ce8bb309fa2d0429e86a1223e48b45c38b7925364ae629a9287228a0f3c20d851902b6130a916c52b24c611ec9168878a56f067c26b4b7985ae0e248f5816306ca2de495a837f145d4ad638b874306b54ace32b86df081a106c2d952b18cae1b7c2dc85b3046617ca957c19f1e954aa61e884baa5470e5c5a0525fa4be0f9c91f83d10982056493ed15324d70c1c092525f8d3a13d408791ce975f0e1438e450f973a495c5d7850f010e020c51781db03a23f6a92ec3bf0fb601b290fc6350d6e1c7a5d7cb9d24ba2e5c90f8bb50a1e2ebc5c7855507b6497c5d984fd24d6103420b90850d72)))) (q (q (ReplayFast.packedGroup 6 0x15ec2be84dd07d952866e48dc10ad2352aa4fc44b293b10441e8489580862252a4dc5790af652665458a990b7a2a4aa4bc41101ea113c2535495910243941ad548fa91e32f40c28cfca91f06240c68ca2830306046a18cbd030a05cc67e947d1a5906060c08ca902ee0624653947d194506060c6818103263474a3e8ceaa91b29f42de8a7e920f37340bb8906a79303d49e447a58f4a0aea9f9c31b05554e8e07a849ea70f179433b52018d2e1a4c20c9200a6131d643a04c398aa230e28f2c237040144ae0a1821f27b927a6355858305f524466d88dc5099e345a483cd2f1b9a06240c68cff1982225608487fb8132466a3aac6470d8a46022d8c6bf261116be20791e480b7013402d8e6e89731d54282405f8c02181c157405b99ca01440278ea31d1a22542d685b10972016c37f870109ca4fca02dcce5009e3a340288ea3112a16c425c93ef00b64e8c757405b920e160402d804f1d1a4f847498ce500a23a8c44a85b109724fbc2d68eb70b3a017c02e86e90baa1fec40893870b5e04d2483c05b009e3a349f08e9319ca014475188950b6212e49f785ad1d6e0c6c74589071d5e1ba4488948d05ee049472e4907809e3a3467280511d4622542d884b927de4e8a25cc0511d46013c74688950b5a3adc2d8805b19ca1a5435986bd27c20c6c7498e8b09723abc25784b31d42241c72e498b8c7242f244ac04f1d1a01447518ce5112a085401781e7131627a4895813493170144751804f1d1a225410a802f27463abc88a8e8b00b61acc35e93e11d2612e475b840f0bdd12e635e86b3292e1ba4750891109720bdc72e4895809e3a3488a8e8b00a23a8c0448085112a3abc27283ed006204d244ac04f1d1a08c474982331d6e021402d84f90dd21c1c48882f71cba13b6083812480b701447518ce500b61b0427693ef0266013c7468ce500a23a8c360805b13d2079c27280851316085202dc04f1d1a0144751805b112a054c0aa912b1d263abc2d686e91d6d016e178800700b6225409185af1cba20343b5811a912b2254360804f1d1a01447518ce5292916be02d805f02a205547448eaf0b5e14229c3c0511d46016c02f84c509ca141c7574895912a0144751840d08124e1a44ac0870d8201447518ce5020e22547498307291d22560288ea3081a022404380830d8222528f2c23323c9525e374858313991f663ec8810920f0bdc2c18906a92b04d401893ef0b620fb244ac04f1d1a01447518ce5112a085401781e7291f27a409a48959d5e013c74680511d46015467285ad0b62523c75b93ef0dd204d444a83e5011527a6276869c9317014475184e91d6a339427693ef1d5e013c74685ad291e451475b898b0dd2473c749498b93d215444c5512b810e0214895549384620852a48c107029e04d2a47c5ad0b621bfa2d7c04f1d1a01447518ce50ad2157c7548eb508164e6c27483b707de00c42d685af026a01fc894849f0c6219e41479474a91b053c0a98e5d05ee3a4aa45c1df03f9522635c923ea90f03cc88c548585d6095c1b5548382ae0492a40c59b047242f2476d1eb0a6a23b2a3fc63f05154bfe0b692fe91db007c172869511da0f14261947d82b644daa04c6a32811467e36c919ea8f703e407d83a8a8f318c424d947781e21192a3ac6730cda185297bd2f7110551ce1ca9158a8e31b448c0546f8d824af2a36c50d263151ae2dd9174a8d31884a33c5bf254951962bd86e32689518e2608459097d5186329919ea8bf18bc99b51f5a5361caa340d1710cff1a04300867e90b315dc42c46af8d5e47d2a2ec62f2181516e38a9281a5021baaa2cc12d1e4d4aae32485770b8a4aaaa2bc153026d5156411886ea8a721dc40a8660a6430e5499051918a4e10a48c851558ea64552a28c6390511513e20f8472a89b1724375544b85e6161aa24c6b3247d511e44187ff0dd551163a38889230143ce35e90f2a887501c2c3479f81be0aec05892090f3d5106a0386eaa87f1bac42f85a0a87b46042fd8358a8771ffc42754398bae194433b54378ca64742a1ac1630a4950ce11c8204a86310541e8542f8bb21c12a16c3db232e152c44287f308e550ae1dd843aa85311ec24e90a0a84f13e438154258c8e1874a11c4890cc1508612183588c7718ec99b541f8b760ad4331541d879e4882a0dc6470d8a17249fb9180859f0a1414582cf018543de31f90f6a833108ca0bc42707a143161c890c4a54b2214441921b0ffe161c37681eb2549505634c8312a803500444254138f0a071aa08c1fb0c720a12a07c827109950369c48882a81717242c394070dd950262e48584a80f209c4305343a4364d0a2f1c4b50621178631b845f08ce42f407a85e30bc2022aa02c28d051207cc1278034a80714bc1bf871aa803205433153ffa18e1caa9fec6a906f21c5a9fdd1850e5515c623c8570a7f30f3c26153098c724c229fbd1850cc14fd63a58c6a8f33179c3cc808a8def1bdc378869ca7e7054c37d86f527e304d49f7c10f0d394fb632c82aaa74705549d1531d8202046a234c5ed263a17ca230c4690c0a118222ec45d089218529f5c2eb04ae0dc29f4c7c10ee14f9e1fa83b102324efc1df53e58b3e08329f1c6390b2d4f860a9823106a1082e3ac820aa7bf162c22683d0a7bb037401c804d02021d3c3b593da8cdf061405c46698cde19a430a53db830a) (ReplayFast.packedGroup 6 0x56b2ad3c1452b4d16a611985a8aaeb109caba4445888a4e8aa75c21929d51fee02087faa7b7050c9ed55d982ae48da9e8c3f927a1575e0a0931ca7cb087c9f253bb847e4eeaaeac549267d4a5e3639296ab770554add554d84725532ad8c2392b614f7e20c93deab2f103cacb5087884a421aa8bc2372a2d544620a9510aa8f08ccaa354098c325022a76c60329d921663268858a87318b4a1c539b88164e6a067c0d5019d4dde11a937695c7186c57153158aa24c52943c6bd250d04c636e813090871b34421550b812e542a02dc04b00b51cf636f873ca5931afc9645105881644128abc40922ad450e0229142a88b0e34a2287ecaba7090c1c68358a5774aeca38559585d25652ae8d29b28e1573e0fd92c908b251faae6c4072a05572e1629332ab931d1c43d8718ab8f440c1ac55c58d6e48faae1c24d2b830e5440153938aa650da2fac5f50bee4e4a8c5c23b231556fe11a81fcab7b08f42f947d982820ec426783c10fb2141aaddc4e7026956e607a80c88b331af42cc55b788160fbaaa6c4152a99138e348951b0976138c158532583fa4c940ff55b58d62165a153c255054e028aad9c0ef24f156c62c88200ab5f18cc33d55ad829a1ba428455ab807e1f5c3a9800980120efaad4c0f32ae1569e17b811c8eb71d6c0ec55a581ea114c9cc55a38856127aad0d2b10bd1567e300860d050956763d1878ca21308f4884559b814e029430a55658d7a5592accc0f9094d565e2d383eaaaaf03d4aab40bb817600d2acac2e70069564e01981feab2303bc24f558f8c621852ac6c16b006910ee20f843aab17102c1f553cb897a12ec36091368563020c9e542a9856218341545589a0c20654786558791121cc2ac2c88121ca4bb2ac1d0c50f0e2224885556baad6117aabcc54f2af156061be8a3caaff05448d3557d81d649e2abdc5530a4155e699f90c50f0a221a8b3c2cb22cd55de3488699062955d6016803102de1492ab9c0f12ae3026488c556f8c364ff2ab6c6a123e9421e05e824f01513ab6756909708da421aab5c63f22321182ab4c6510b651d8609d8760aacf13a409a55658c5a165aab1c25b0405558621b81932abf023caaf50f38c6e43caaafc0d50165557613c8614aab74eb406155598cb2185290ac119242a141aaabc44f0185555632e849ca9af03d4a6b555381de0342146c41b2a9d0a0e141860705195546178811aaa9f057ca8445a98b5219542f8554d8b2217baaa5c59d042955260c293a583b24e943c455478b5a0852aa2c40b07d1550e0bc9536aa83103c1f6553f88b2030aa9ec0f1018554ee227849eaa73038421a80b2aa6f0244059553587ee0f72a99c23f011554c62ef862d0cf144e60b09138aa5f10341f4552d8f120762a95c433077d54a604b80e90185549e0838134aa4b105c28c552381322172a90c051276d0c3600d80230115006600c802101150c1618683050d394e9690493a4a7d34fa408e551f887202caa8ec1250d66454aa8dc6dd0db60fb2a8cc05107624972a8bc3050401545611f85eea7b3050c9ec551389c25432003c03b03b21e243c5876b0ea6001c08c48138a12204c1a055118b220f42a45c22d2915539e01d94e6aa1f00ec0a3840329cd54360aa934caa1703a488c5509808203c404553a187ea0ec41ee9379877e1f7e3cb87de85270a4c14f8614816f02dc9d09378aa0f021404385ad0be1163e2c7831aaa0b055427081348ea31d443e0833ca6bf00f40a0804d080e4d7aa81c1470232485428255018a1a1acc26047e18fc247b400183dca9ff129424f863108cd447e204911ea21303ec8844de1807e0ffc8f64845908a37840ba8de6a9fb1aec35b8200a9f718f43a654e3a9c6062c0ba8ca6a9f3133c68c466f81ba19baa7bcdc70abe3742a7ac09f23355236a468a7aa9e734ac2b48d288ff753243fd54ed8c2253b2a78d4d91aa6362417c8cf2a9df035c66d54ed8516536c144522f85ea051408b4b5596a22d542e28b529a9f353c9178d60a9d70be49bc54e98296050c67d54e7a3da53963b78118a9c734940b98cb2a9c30114020828aa9bf47b437487bf068153766cd81751a4d536e2bc857f271514ee29d83d0a9b3536467a82f319d9536617a82f71aa9535e22980c29a9f089410f8d4ea9ab00fc01e8d56a3c307748f054d3a9a6061c0ba8ce8a9a733d40b88d24a997532c3a754d181ba039465c54cfa9662a02a66c7530e9e1d749d2c76b2749532e3b5811c94a7294c2df8a50a947528c659818519e9528e0c394a2a993008403780c2a98f0c2c8f254c59b7a15a46e354c3809e012c6685141a2820852a51c18b194535966b28d81043635ca6b2c229043e35926a2c40d294535066e28d411a8a157469f4dc59b8a36dc2af8dba9b8b15a42b08dc4a98333ec2b48cf8a97f34fc0b88d28a97b33dc2678ce6a977526c6ea541b8c32506aa4dc5790af6526a0cdc35b03361dec3e5549ba93652a4a5cc5c50b922a1a5adcb530b7e2d6aa5bc8110a1152d689b8071112913b60a784eca3cb15e42bf91e4a96715e42bd8a7d0b7e29eaa58d4b118c2172463554b18b7e17146314d3b8b0634eaa57c051009a343aa56c6970af615f41f584f49b2b37546e486e91b2952ae20d85eea95315e42bd8a910b7e2a22a53d4a70ad2159c6e154a79b7215946db54a58af215fc11c8200a947)) (q (ReplayFast.packedGroup 6 0x281430e847d083e4724b7395d2ad8329a462496c12dd62ba2a28c24d28a14d2e19a934aae2317d494d570f90de17ec88187ecae1b059495a53278af64c9ab85c3bb08755c2632886e30bae16cab83c2e106c15c160878138ae0718cc33c5701adfa0d62b7fc37d25f25bf63a1871cad5b1944b5647258c7a1c92b7dc60b05595be61568207064d58fe2e4963eab07191cac156f78f560beab7acacf21a62c92489c65b12255bce30d8714847708ec8a456f185da05ac1b656ef82ba076ab76c0470082119a17ec2fd10e95bae16096ccabf31ffcafc56e98c7a4cdab57d6af0ea95b9e134843eadcb0decae9563d858258f2b62c38d05c21484292853d02c65b1439756e384865112b70c5bb24455b7e017816eadbb1714365917d0ffe0cb418f86ec962f107c3308b1708e55b6e3169222adb3594c18f832cad4721bc1bf96a2adaf488cb6ac2a904664a52b69d3952b661192b56c62d2d595b4620c849ead9f191c95d56cd84925042b65c5bf2be55b262a982e2a8831724a209408ad8f45443039336ac5b107cb1656c5a1d20d829dcd3b909ed5b0e36291dead830e3c62590e90ea95afe2bd85e91ba95af604c953c905707bc9a0882b060152563278165071e1544a4a8732ad770e3ca1056b98596477295bc54f256d5adeacd816ead6b05941c7949523015ace3178724ad63440c4124e95835e3a52b57c88121ca5082b56c5d70cf15aae31c831aad53183414456a78c5a42f2b52c64f0c5255b21e3c3c7077157c6af795f10a415a8e863910328795a8632785510e555a7e3198288ad3b0b04144939526615a6e32585a498c317246305699884655eab4bc2830c720802b4ac61910315a4e07580d0ad231a4c2bc914306252cf66108c4508fa31ca59acb3d166957d612495f4ad1f55ec305966ead1b416483186e920552d2630984270852538401a4b3d969211f459e568b818e581404e8524ad13154c8ec56878dc21a72b25c6e10aa655ec291860f0852592ab42c2430f855a0e29e9328ad03154c293560b849218cc162960aacff431c3aa4c398a9e30e2b3ec6470c364a6ab3dc655225d59e63e38883287959de74c81af1f61471632a91c4816b023c06a80b4abc31954af05675ab36592ab39c6e10aa61ce2b38c65b225d59be2a991d0acdb418474c963583823d0a637c5bf18dd3ece74d8f47034e3eca948d63508cd0e661cc92908caf195c2d9566b8a7a1cf2b34c815103d599e02380450b35599621480c6acc7108c232533b8aee4ceab30d1a30c1e1a728d1c2e72345597eaca869cacbb10143a9565b960216f458356598db616cab2bc6950d321c12984c41f10311fde3fb8492865b19142e286c70b450b8e37084ee841b0ca419682e3009e4c241065655891a037433285f98bf210fab29c5c50d8e1bb2b28d6391785593e3248662ac9b11f421d564b8f2a05bab24c6250b0942261ed9088ac8f1924b205645810e02142f9540b8c3e07bc2e4940b0b0e1a3491e56438c321724330564188fa1982b1fd409281f503c330563d84925834b05915b050958ee2e28c7eac7316ec2d856378cae1b7c2da56358c0a184c1455633808a01041415631805a00c40b7562f8c3a1864614512d8c6244b299ec6cb267909c6057862b04e13bc67788e2b030a3eaab16c62b103158ae73f8f1f03823eb2b14c19103263eaa732d6291e8206bc73256298356069c74b530b849a4c2ab13ca9b153e171454a51c98c924722731c1af1cc55896129836ea1e343c48c88370ac47326c64acc850b7e324222dc5c91929111e223845b0c293d561ed8f54a8171864a055621a29e030ab0fc6cb14690b3e16780990515587607980c891f7176436d85b490fb23ec43e8189031a37a2b0dc5bb03d6165ab0cc0f52ae1585e2de8c98ac2b49e4154561382aa04d2b08c5c51901583e053809908c9583614495290551582e1449529266147f615591fd056545368a6916b09ed582601680d090bf1b1c32285c50b46217c3765607a1e246441b954818b3652040fe56058132031ab01c57310954d0e2e486a30c3250043aa82b5110a4d0c142560185a257fe319867cabfb3fbc1368e36a82b1a44a0a52578496495aafdd21b102a161c1328662abf30cc437655f7a8ae04dc0a78314abeb195416286330cf20a142dd81eb2be718843538586a3470ba48d18526a57b0b948df816b23364af2af8c429006957be2138520a307108c8c155ed8c32172490d8815281210cc33047c38f861c5aaf5d0e506c157a6319824d0509579e2e495e5a81a1d52af1c23f0be5500632386190eaa1724a0055c790de17ecae355e1849218cc30a55df881e0fa2aeec71722f64cfaa3fc6ab0b92573a9c5c63f28fe4e2c14455db8056092c16754078c4a1aac2e495cf280e4d0294dd29b2301574616d837725a5508616d83752841573e19a86cb0dd9001e0a180069027053440947998bca1e622f0c6b10bc14ea62bd93a8a1d715dc87552bb8c364aeaac1c61b2ba1138e04184e2a42b051c90a551987ea546205bc219016d1f8602887e0a5571b4c955419d8a5a0672420c61d1081511636894448d7f1afcae747d987f21f62ab6c6c52ad950b62a79582a18b153c86253dd827a4f72986c10726194ae6327942ca2631af495c4865810e44c2116c22d10c9574e17095d2a8e3191ca3855ad880e) (q (ReplayFast.packedGroup 6 0x46044428887102a1d24254967b225e2d9432c848116be171433085f702ca211a254ca1d167614b423d9162891b18e4b7583b323e20e3436582e109521af424644a9910659e48c083770c9e29a2246c6a5066a0924160828503d60a241d9801723e20e3436582e10f561ecc3ff848d05f60bfc6378329064e573c377853506ee00ec0a08761040e087c28095290ede47b489380d3095257924dac5fd2ec122f616082490766005c8f8838d16ae2cecb958b650c6619541428289063620c69ca82ac8a6711eca27448d8f561ffc8da82fe8767005c1c686cb0d425cc4baf837f076612344fa86270a564ca42a289f6891b1a8436584230a6614d4246453388465cc41bc837f2ebe27bc350838d0d9614a493986c12d8a14f41208aaf11061ffc29989fd0672280432a912d0af61a6ca3489fe891b0e3441843b3ae620de41bf86a1002e0e3436583b30a52123445e8c212dd626d2610c5290a924ca24dac6270c42294245eca0d0c4e4ca42a28a0e891b14d41d9c6a1002e0e3436582e10766189c2959263265221bc29e90c7220646042fd972706c10f36168863f049226d21d9c3b3079a5cc41bf86cb117a29541688c2103f650449d9848c98435cc41bf88bd079a29541d986e7048f18cc1688249050a0a240fc8246917b0ecc1e6973106fe1a8400b87290d961b9c31f842324e643dcb62853d048217dc5578885243622f416889b5850a07e431f82d1048e0a2245ec63f15120b0414281eb0b0e52a42df912f0cb21d2a1d9c3cd2e624cd416883b290635b1429085f72d050eceb98837f06f22834211863f0d421b2c93996c50a7a09045578285110a220c0f5967b24361ffc2bd83b32d96285a299c6bd22ea0f3c2dd91010975123612096c4879b1b2c1c680170d425b3c19c875511061ffc44288150a5614a430d86472e620de41bf83b326121b2c350973106fe0de400b838d2d9e14ac3aa88830ffe0ce41d985290cba1b9c45e88c114a2108c31f96c504820b041448285017e07e462284f90dd61714a4d9559150d0ece50a8a0d250e497c8ba43398eaa220c3ff941b0ac6513200bd1f1071a1b2c170870f002e19743aa888311021eac3d987ff239631bc19c83350d4a51fcb5795cf06521bbc2dd85d30ba205041d9956f15ea319c31c86bd22ea165c85e8c2103d60f3417f810129ce540c069848d0992129c6df933c86730e3400b8755110243948f883390a662bd4b728a828a670ce400b838d0d42560cbaf837f13f50ce68f88533169a2a0c0b283390d465bac6334339a3e214cc5a689b505c21b2c1c680170eaa220c3d98c6f110243943ff888524360d842fb96eb18ce5004af385c928365024a26858706720cdc07383ff26fa20c2299c2e10d960e3400b875511061ecc6378885102a191c35095830c365b3c1bf85290a66284c53d9309902e090430996c498df013c026832e902f16c4a0f94108a671a84b67875511061ffc442921b0c8e1b2ca0095e728365024a2695ed01ce0ce419b8de1102e14ca622c6c1097612fc1e5974c8767220487295d0802f005cb98837f076629fa4dcc3fb22a9215e142828903e600d45a480990a4912a612486550c664e5415691150636175c35e90bd2b5e0f3424f43b3802e5cc41bc837f2ebe1b9c4fd8a1305a218cc32a82492d9a0a141448a7b03d60ecc442921b2be616eca67867b2cf6453c9c643b3a62a297a123c65524465ae420c80f50bde15ecb94424583be56c2082c6272611005e8f88c730d960e348f8973b15ea18cc62288830f560b441708a83002e319c12496cd050a2d340f583350d4a0ddc17d40178d960e348f8973b15ea18cc622888524360b443518017084614d4b6282410bee0a14b3d81eb0af631bc2c340178e1e0b841c68633188a220c2ba88571506220487287b3110a486c16889b9136a3084311865504920a24142952903d60ab42c48165040e0ecc1b0832f121e091c12281050952005a622cc4523015cee8f88a8306f65ceabb1c16323d55d8620e96c4aebf0df4b9846bb8d761c8abaec6a52b9d5d6e44090e5071a57422f1c1fb0bc64b22bacc70f0486187c40c5757871a1d54442921b11061b2c170870f0aea1a8ca0095e72836502442b80e706720cdc24783b324b95d56114924eaea70744244852d0add5d46a04944d077613e425d544d8d465132598c489166147c629b91f0ae9f104c261574d8246022aba5c63305a2184c305842905124e34b0057498776130aba3c6a30c46161a9c7c63305a20a0cacf938eae8b0924142538f850a4e3cb00572d88f65cb2ba1c16514095d068ab84f4ae7f13f42b5572d8a5a5cb487d4889aba61d1c444973d8a922abab9dc243288a31163278c44ae73092432a82c505555cde27986e322ad5cd632a82acae67455c26057318d961a84b87572f8b8a2162b96c1730add46d6377811523695cae244941aae53453c431572782c6148a870c54521c15c963199222ae471514240856a8c5f18bc911571b84865c6ab90c64f0a961ccab87c2e1071a17d438b970f2e215c7eb8a83acae3b0924156571b8c8e5112b8cd5290559589e37186590b6957963738a9b2c4e5792b8bd63107d55c56040807f06a15c4e13a827d0c2917760bf8e168b6f0eb414a83a68b6719442db43e58bba1b8c32883e50b655b9e55883771409472612d96e514b2) (ReplayFast.packedGroup 6 0x5b945fc852f0aa62f6c5bb91b12d895bf65f296f997a2151c593cbe508f65b945fc862714824594593881cadef027c0b756e5a8ba5b92b73c6dd0e095b965fb853717ca29040e89489178a14b42448fd9214246f4acc53f78c8e4fdc8ef56d5877612ea719c2d12d3d1fae927822704521bb22cac62d0bbe54c471985950cee1fac38056cf8e8a15bab65d3550ec15b160968f68ad8315448db5533883254cab5fceb5034e3db2b57c5410d9e477a5f7d17517dd5a6e240861b0ad65a463a28714ad071b1439545978d7a165a8f9c41925312c9e29587e9239610ec8f992fb25660eec59356798a1a13ca593cad317de4b2459351e184324782b2ac13702661b749f756438826011c02980ed231558ee0ab9136ac5f1dbc08d5629a4e615e4898914b250d589e014807f024957b6983838303de5bdc43a45f98bf21982af3c5fd087d5796af992172565573e32a8249058a5c6414455b18202539aac8c5792d7d556634d9690aa2f0614b1448ed804e23b2a54c6cf2e4151a6366969aa68318949a053bb88364eea0f1c1e32a2d519e3539468a54b1a8c952544f85825d12a1dc0810be548f6312934103de48f2a11c5d722e9507e0a194e6a81316fc6434e13adfa31ba46ec8dd1faa3b640c98e12a803194c88883970596488cb5c86df2daa1064ac8538d872e0b2c1d246578dbe195a9bec6292dfd4cf61ba8b10a5ab021c96a5337871641a299ac6532c014c26071965496a717142df8b52a5a715ec328867b257f453c1689486a4bf0e2c1b051d78c6a599a8e4c5c9189146d61689163a59207eca08959f107a093caab9600a24f01fc24f510188f610ea876c547245942e640a8c48990b1724a26943b189131be170838b25a5312632484810cc130a63228660984318d499b4b578b922a3a4c5c207065d25de32484812c8524568eb90b891e7485c38a48bd858a56ba3bcc3b507a10ece35e898a848f16ecb924199891218743324017802e5cf40cc83b323e222f412188f30bee0904123842b0ef21a8c17086cb071a220c3d98c6f1102439400b91eb2eae058c610835b0caa5b9c89686c10af61a6ca338b04917b091c21186cb0a6a5b12123c2e1071a06641d9801723e2091c38782e10ef215d444090e5110a06641d991f1071a0d84ba196e514b21234534477983320ecc8f886cb117a1de432a8915084614d44bb96c4922b06641d9801723e20e341708247117a1de48f8888121ca06641d98885071a0b8438783612e865b945468a592db6175c54a85770c9658b45344779a3e22204872819907661b2c44288151842191c3bc84230a6a5b142fb82430cc22bfc23c91c28ef347c41d98199110243946108647002e221440a87790bee090c5ab48bd910243940cc83b323e2245432a88bd12ee0e34170976306c122f648a81990766005c8f88c29048622f4502852d15c930a6170838d110243941b089150b7606641d991f12e865b94b6d8a8c922b22048728199076647c41c682e118421714614842318920d841208243122a2bfa624d763185347c41d98199002e0e341708779048f17dc1218a0515ca091c574477985c20e3444090e506c247c41d981991842005c4428815232a1b2c3bc85292e865b948e48a6898432c2cb728a9a96af508c57249b58c8e19824bbc241048644b42bc8afe922b15e431b9559160922f616586550b76221c3a488830f6622143f981990766005c8f8838d0d960b8412085fb04862bfc572862d0cf62ba423c8545124215ac06586e92df11de632389b5093a1de46df84890902302a3bcc70f10325d6430e8ae4891b193cb1643cd8a7a15ba123c5450a5a22148ca90fb08f6221c3a4888121ca5cb42b7818b06b5066600b973d0582092424683b323e20e3437382e106a622048728247117a066431f91eb0a6a0a240b18099079a0d6c22087790bd242d40ca816f02123c3a3bccc95268658ea220c57b0cb244ba0ccc8bd0d82091c17086cb071a220c3d98c6f110e1d24440877921ca1ffc4428815232a486c24683b3002e47c448a84410c2e18cc4bb81990c8e508a0ccc52d0582321435197470dda07ac1988283062207440b280ab022a0662220c2c104920a2414280ab03d6110461486a30b0e059495f44418a5a15240e88165033215b41b0811509f217dc2fe84410981245624683b3002e47c448a86170c6625dc8f88017091a0ecc61085c9091214b4624849d0a8a2d5a610d1f1002e0ecc2968c4f093a151423d8b57a1f641540c5856e922b16ec1608249091a0ecc00b91f1071a0a241428b57122a25de61489772eae30c248ac2c104920a24055852d122a4d0cb1790fb2d812d5ea9486550cf60ab407a9115018615ec8a74915990a188c87d8c4e917b0b84365838d11061ecc6378c210582092424683b3002e47c445e8b57122a10ac31f91eb2eae0a241428b65017e0c6c32a92790559091e17086cb071a220c3d98c6f110a486c61082c1049212341d9801723e21b9c50e88cb151a091c876975714b20f3454d50edae565d1c54d81eb0c660a12123ca8d0dce17241238a9a98cf14a421f4c21802e5cf43528335091a0ecc00b91f1071a1b2c17088830f661ffc19395cf0dde081c2dd84fd2eb629dc5469627252e2a525afc481186112a62a290ec891b5bac2bc83b3002e47c41c686cb091a28745a1864f0a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x4d6c1388c790c8e2a041b98be904860dec966427184e2169463b8a8106e62fa41bd837715e65ba45a54271ad2a0dcc5f48a8102ca45cc3e387b30f921e6c32d86230f0a59bc5cf8c5505c21b5c096890f0652081c1988271038e153462142718b4a31dc54081cf072e44444d883ab0d222bcc15a923f04e2307ab4ac5a518ee0dcc5f4824326b74354579517395020dcc9ad8be898cb0e5c8b9482d8b4a517463b47c38d9e153c39945a598ca2bcc314837317d2090c4168a8106fe2e7c2d287c2acc31a2438b49b38da626ca632ca8106e62fa41bf8c652cc2307c298871b10de440c9ad5661905a196c31f882d2cbf09241cb969c98cb189c310861b183e319463884230af25782b24c6c10c1e10a4b2f55c18d82154c37096612d0153fe3668732a87b18a4b7e53918aea5a529c5c86f0e35236e46d835ea6b731bc5cf53158af615e42f752cda88a2e7a416c82d0c4e307c3108c650c522bcc2bc92cd2cf631c2416c37317d25c8463c837317d25c6463c882d0c9e310a416cc7906e62fa4396882d10de431cbaf9180905b0dcc5f4824315e64ff44168b4a8e5b1cb498a868927214c568c086830e594b3663c8b9f0c8e186c1b98be9071a1b448c0888121ca472cab78b4b22ee2bcc416ca8106e62fa41bf882ca2ef0df4ae950e3871a51c2311c37317d24b3463b972121c62bcc9668c770c4631c443c837317d24944ab78c652dd62d2a871c7cb21c60dcc5f4824322ed4b3654090e30f960dcc5f492cd16965ba4579824306f645de8bb8358a59b1f2c1b98be92ba245de1b9975b17d1438e1b98be905c22e7a636c61b0e2d2c66368943c905b494438d8c650a6243dc60f47578d120d7a311c879105a0dcc5f48b1915e6188c60f863108465ae49118499093616ec3ab8c650c4a4d045a5945f18ee0df4353871d2c9214a41dd85252ae253fa3abc623183e18c491185bb1886438c1658655110e20e41b98be92d5a31b442c8c552cde31e436697108c47310c871837317d22c64579824305961c3c315841f0c461d5c63285772d5a31b2871c64f0c9a31e49518c6c96331954b0097250832092431982cb163259ec22085790bde08e41198831050d2c669d182888c4715d4311841f0ead26c61248b1886e70dcc8cc483f847207fa089c12102250dce1c990e329122a041b989b115e6307cb0280af1c4e0e0441f50e3950226c45798c77070e0dcc8214baf9e86069c74c4b458792130a4d9c64d22ed0dce1b9883fa5fa2d2a1b9c9b318864b3463b838913622bcc1298b452456194ca3986990d2e1b845cf8a8106e631548d8851d025a44b460f96050a6220fa5a2c2530712196c5a282b323fa027c9ad4b4585e226c4a458207259a31dc6388b9f0c921aa457983830c522a045a286910d861b8436f8c5518da04b42a683db22ee20cc41c88272396201c38e8baf09b214a460f84f921e612ec63283bb21c54b3697189b398f20e445cf49b1936231944d9910f18ed460e32995c093674bf45a58a81070a2e7c35489b118ca15e48c18c71259a560c4d952cd936231942bc8391136731e4b3889b2a30726c46328579259a31e4329916f23065d2a966c9b118ca15e46218a81173e4bf45a593151102472c5d7967b183d2ebe2988627175d2c6632d8b18936326c486a8c7693632e7c9668c791362307c31192fd16962a042989763175d4b364d889b3872a4b0c34c946125c631dc126836f25fa2d2c5408385183e31dc540853118e2310c24e847d209e147496649b1a1ce4bf42c0824d136626c417582ed271602f44768034aec721bc863931518855d8604c8034aebf1b445cf5711871e154439955c78bea5c44ae387168b4b44443708c55072e2d04636926d0a7a1b0c34c8691173e1c2c34386890d4e1aa46328b4b25fa2fa41be82431886169420f9629183d169632683db0aee433440c880110661f2426d85a5064a0d62badc38b173d5d66360804500860c5ababce931e76069c7d1574d809e47828f1c65323c54a4631f929086bb0df41ae874324a150fe36483db0c9a50fab86c37f2e19446e364911aac831924b2055cb8c66572aba2c1d303aa1d42ba1c16506bd5cf613b9486972f07445cb543f8b7e50fab9dc531256559062e49640ae6309cc06f826eae5b2ff400b8bb49713005c5c451e9829207648f4833cae570dec5635729802e28ca9bdc6c52d864deca2657278d9e29d2b87c37d2e1d5c861bf8a80a70703cc9cc529b883a1492398c7310e5e17ec9c1468d86fe059494d868d25695c661c68b9eadff191c39856fd84860df43e156f98b7a2162b72c12d0f8930a62de8c28ad8b1b44b8754558caa44b2a06c397245519c63388614a4ef18c48e24c898d222fe632d873697ef21245444bef8c6218cc5704be58c360cb4a2a871497b71b14a0696c297a317142de8c88978b1acc38145958d62194c36c859496ef027c93b4b278c8e153c367872a95a710341f6495392a62f42520c4f9250d254e5f296e517f2254c5fb861b148214bc0e8854709022c9c2b78bc5103e207440a91cb18924acc2dd8bee92a72f944a985352df22f124aac3912651254eb7e8bc5084649ccaba8be514825b945fc852f03a2254c4aa8b770aaa2f6c7d58d43070e57845694bdba5ce46f4a3c808b07d6055c0af8151278613d25bbd6fd178a47ac9398be51482) (ReplayFast.packedGroup 6 0x524a6bacd750b3e36d2646c5790af632328f9cdd51b52160c6b149d5990e27545b34ef78af22db460182c12cc912568f983890af23bdc63484950b761844301834707360e4ca528b4f17da0a14b588af6a3e71824308857b0afe08fc10a82ab1dee2e8c2bc8c69092a16ec198869b0c061a4c1a382c1169e1c841b58af705b21aac63d921124793bde24a86fd0af615fc11f82150c1218442bc86030d260d3c8f9839b073a3bdc1568721294203bc20c8799253147ce2bd857f047e085430486110af20aacb1682cb23e5481611f86970af215ec3499299240a5bb2b16c495068e529437e86110d3615e4301869329420e84390836b050a3694b168d62892b15ec2bc85e9047e46342f7808706a2517c20d840f07e61974b74857f042a1824308869b0c06580433e883f07420e6ca50836b092a542ea6a8b11140e0dfc56d54d5aeb6300c1c38a48892b535469c8d9f1b3a35546b48d9b02960394027821900da12543f2846d092e335ca858d98aeb70df41bd8aa2ae971e7413956b1a6825ac4a10573188365c42923d2472e4306140b98ce8ae3308fc8c65711847a4c529cbc5790afe4e5a6abcd5b195610d46ab56f1a3ca0a12b16d2112c5a2db2908d21107060df459756e98af215ec11f96e8a8c7518c1e856ed8c12180c33e4d999966366421a8d9cadd310542f74d37a47623da699cca91a6e099c69956e5851207fab6acd031996069c68e4d219a3e34841338ca6a48f491c67556c988364c52b2dc08301024c526bbcd771aa6099c6584bf58af22fd4601962d2cb52fd62bc90d3070621bc6aa910303de50845fa56ad8d2e1a4c381569d889e0f42b4acdaf0ace36aab41c57b0afa13941f65681870648c2b0bc4f9098134ee69d8d32991b585c6465665ac5a2c44b2dc3751aa958b664681ef162158462bc857b16b216f45b048f391e61612aedc5292da953d616d837905f5520e6b18d8504ce3312a14c5790af6020c04085ec991715ec6454c978af215ecb2d4c8b991617242de8c96991715e42bd961119154ee632f8d84a72f08d40ff49d583de2c323d6c2db0d56090c0f789d50f5a0bea9c4c00b27b54d6e2df9590a62315ec2bc85e90d2e1a4c1d692ff8e06106c8ed52f5821a53d2966c6970af215ec34985e904661c0c95cc41b0bd946ce20b84a4a31b106498a51738a6a47ac211863108be119c24d9570a29b2a8454785bf152d4346303860d0cf142e620b918ca11b4e2443a503f9fb242b42b490a09df340747f982671c893ac646a838713d5389e31c85d92b6932762b385652135326e28686fe991f17ac41a88589907189c35085c528a6498263cc5e50bce022a63bc16f005657c2638d09d1d6211b484644719d5211c48424c5ba14a42442368eb498ab1b845d94c4d883e4ae2625c64f2d05310e31091ff0b7a42e44424c41834e3ef42368fc4985f11b47354c1f8bb659625fdc38518d92d8e01883e883eb18e40fa95da95332a645b14bb380aa016427b4b6396c615242a88c4096c731d4584c54718a12bce34c914c95332a6429e8bd30a9a2f7423bc6e1228a474430596812c6211dc1f58087081a46ca54cc395153214f48bc4a99953215345e94a99ace62f72393c0c3019218cc8a745a5860e51921d1c6130c0e5bb21b9c0eb2e2a0e8a180c37306024b7c5fd4373993a2bcc393830117f62a6458483730e3230bc97e825316c62ecc64d83850b492ece91f869506d52c2638c8c2f04e214bca448c9a8e4f0c041c98bfa8e330c045fd82710e324d943938a988e331c645848c1f176602bc54c4c1f8e3210acb0296650a4d2ece1b98e4e8e4f074438c8b09153202bc138852d0856313424e847b1c7e4da47e2471988560c045fd827106e61c649538bb3153214b496192ff2de21a540e88c1f0e4e4d947da90412a7a520c71a81911df11c9e1808bfb15324a9c5b1903f070a326c31e8726983f0c045fd92c30d320e448888c9c8e3343545d9838906e60c045fd824d085609c464d86270a560e5464e931726521a9c3548c8316c618e498581fb059d0dce138854718990c0660f827115320c04617852d0a6e0c04617827128523132180ca99183e0c0464e84230a72148429e838f06e622048728c4b0e31307e1808c9d04e2326c4248a9896975a0430593968f070b84b7244778dc24ee4b6443018cb659bc62d8bb305c20e2c6268301040e243c3da883713664a8c6474301989a0c040658b4b04e2196cb378c5b0a862ecc096931105c20e2c387839716820acc64782410c0e09242bb83db0c9a0d8458487c90f8e1f2cb1686430f0a30bc26c81c70a6a214c2b2908e86033134138865b2cde316c2a18bb3025a0e2c18085fb0bfa090c5848b4b039a1e0c3f9892108ee30bc1ed8441191d1f1623d852b21410c06138865b2cde316c2a18bb3025a0b841c58b4b0f8909be44090e511061eac442879b2436189412182db06ea1aac0f793410fda09bc17d973106021624200822924a9169664e837322f616925f4d20d0a111c66ae88718973f0e3c540c16515012d2e0b28a9895e70e445d94a8186fe434238ccb0927622d8a2d2c71b0b4a1c62416c38b25e9188e0c28e268b4b1aa45b186a7190618a43138b0921ee30ba1b9c821176509c61b98be92eb609c21d5c37317d25c6413842c38586127a138c271105a31c2138c5a518ee)) (q (ReplayFast.packedGroup 6 0x333abbccda925fe0c3448894a70c1e5de444a8524aef700f48aa57799b6e014c02c8cdd1b5a11b44c1577790b634a40cf8d10ab3b0764ace82baaeeb3284652891f2edd5dce07180dd195d5996b328dad080e36cabb8c14b027a344abb7c19f194d5db6a7c94af19c6337466f8ccf1942332466c84070296159411280dd1af7133c25c4cd38cbe334c2368d7aaed701440278d6aaed310dcaaf5767829605246c754f9807a00e465554ef81ca53ba616c03b007a33b2615cdc729f236ca612c5790af630ac61685c918495d9668c83fb1a1d5d8e513801714755d861bd8b12aeb31164a94430d861a352aa3bc23f22910c366d497590af215f48de830d28ee0f429dcd3b91ba951de307860301f251da66bccd704e15d7e33b94baac7f1864b1f575ba962526abacc5790afa46f429a83d0ad3b36f42368db2ad0b286c504801714155a06a78889cac231d7c05855b1827656c2186c30d03b555662bc857b0cea476aa92c5790afa1a4c1e88413097d1cde3048736a9b337549dc8dc0a96f15ec8ab54b18c12180c33b430d808e15e42be8087010a01c403f815f07a2311434983cb097e055c1868124a8c724446e054098e064f9630485790c0615ec2f497110cf924462bc857d08225a72479c6a70c4223ca265c91127ca132c2668d0ea7cb36b42698d12a6bf05449a652db8af215f404c845925b654fa640c055021a32029adcceb1a86064c654533d81f24c460af81daa5ff15e42be8693082a518a966c0f103b548c698684f4a423065c69c4ef782ae076a6cbc69700aa016427a4d89a6be52da684c15b2a4934164a98bdf07b62f5266bc5790af652c2666c107233532363018c8c94a715e42bd8a529933159c0c68a4e992f0d1c89b4c9388a656e2646c6930e3d247e029891e991703ac0ed4c818afe15f402097609887024406f80b098071e243b595a697eb08a4a904015a7ca167c00a83e0977708fc37e918c9773013c10f874e97631a6c349831529b52c7635586a915fd275634b8693259a1c0249fc5bf0b7a0c02418c9d5033e068466447998a8a310a2e0c663230e31b224ac5c1071212544188dd50c1218442bc857b0f420aac1658b670bd117062e08bb917621a5c34984950e021c0c20d893f0af22eb4308869b0c0615ec39083ad1776057c3cc8b1d0bd91e6630486030cfa03e43cc4bb1977215e42e08bad092a1824308869b0c061a4c3908bbb176219e433e918d163b08e4142831315925a0458e4bb98b8224f449f84950d2e1a6c2bc857f0d262ee4380870316ce08f42f282d105aa022c0ff815b062653c458e4bb98d26180c3908bbb0af2125434d857f1b4a2ec416882d3159207fc1c1831316392ec62bd8bb10af22eb49ad8bb896cf1a5c2bc857b0d264bfc3804b598af615fc117821493ab34140d98ccc923f010c2bf857d013e042401a491b8c3618846434831892a1a5c30186930b76488c3808c928f7b090cb8047a18af615fc11982148b8320c44ea8d970e9a5d7c24a869b0d26300c68685c1261a0c522e0cbf516ce35e42e080d901be335c9ca8cb28b8312546c48bf5180634345b38d79044e2db42bc8b590c421a9c59785c10f425a1415d45c1892a36245b38d79044e4c3467a8145123e246c2bc87bd0eda17043a983411b460fcc37393150236021407f813296cf15e45ac8495073e0b2c988940916cd170648d8b590b821d4a601cbf5092a362434d85790af615fc349804d064604fc6b48215054a0a5488a82170466335c6bc83131b46036448d8b592c2217049274bf5892a15ec2bf82f117ea35a410a82a5222a021466b94f1251634340d991371a492fd624a8d8905e215e42bf83231a1a2fd40998085029e0804a6c4bf585e212546c485790af615fc2be810729b252941008da30112167c1f58d9a93ab275434d874d21ce2c365838b6d165e0dfc50f4b07960e0e141bb8c02960f2a8c1bc8a4895b74844601933d16d9275624a869b0d260c4c4ea86930c062c1c5868adb06fe0dec3908b1095b71a4c34d860321ce2b6c39094d4961b1a6c58690e714912d866848d190b3e343a586cb07161a1a4c301872115452c361be8a06960f15ec34984950d360c4c88a83152eb2182430886030afe15f41608289055a025c090803493ab15ec88a86090c2215e42bf807300a607fc16082ac906315ec3a68c99092a1a6c34989d51b1220c458383152ab24c345864b078af62c1c2bc8c810afe080c9188b60906315ec30486110c060b041428289222a20c24eac57b0d36439c4ea89528e9b180c3a64b0d9a1a0c8c6b449d586fe2a5a3d6d4d5140d125624a8dd517ea125430189d50f5a0d1c9118c928f5b1a6c308839b06d60ad434986030e420cc42bc94db1dee5d6c6438bff16ce0b041bc87ad161927565fa86930c061c8424a86090c2215e42bf867919265d8c1a683472ebe08045b38bff050a0de44ea8d5497eb1a4c3018721247a182430885790afe322c1a6834704025844baf8c8d05560a141c48bf5192d323634986030e42323416092111b495d8e6468c9eaebf1a6c873575b892a180c91154098b7a368a69ed62d1b5534d669a8d3c9927322c2bc857b060250246495381a702101c2028db6a7034e046e3566587f60fe46e3549f8af215f4a4f562d9b7a167c6b64d359a6a167c6a34d759aea375291ec57b0afe) (q (ReplayFast.packedGroup 6 0x1c7e10486970d261c146d480bb0e3e1e8425a8cfa8f431ba4138471f84120c3434b86930e0a0614a674209861a5d9c6d480bb293e4e042bd8dc5298a0824a60871f1b1e08ac3d08dad21ea13a49ee8d128f4308ac186818501ba00e42bc857f00a254843a7875d0ed64f6c08e95a700160bc46ae956301611c7e1868da90176527ca62820929823714bb393810ad2363411585a38a3a0c340c28da90176527c06e857b29e6168c8ab8daa8b47040c02894e6841336a425a80bb84120c3405d818d19a502ee05d8cc48477275c49f89c884131a4c6d48813082212fc2bc857d07a202ec186888f04761e844398209197a159445d85a3262a4524b5645a39b5210441868cbd0aca32b40279559195e086cbb9814b047253e48aa83f9296e32da104c30d0176204c6d4841104765564bb987a1111e00e42dd830d029636a42bc86030af61a4c38f91572ed6224c5148a7b14be2a0c53e86d50c9a18843538585104a208c2d188590b4208241fc84b8912715946e74873893650a211dc88f0af215f46d4881308220f44186857b0afe08ec04080ef291a0854449423b861a223c0a585790afa36a4409841107a210ac34984bf01761a5c2bd857f04765dcc4398215247a085c38294a71b862d84a5690f52cca52bc68f891f19312d8634988730af615fc10a8085251612fa439c23b111e1a4c6d48813082212fc05d830d0d2e21cc6578893294e014c06587052eea45241a484ec90e7359418680bb2ee6223c0a585790afa36a4409841107a210ac34984bf008e15ec2bf8039261a52b487a96652ed61d3c439920904b602ccaaf808d01222d848cd81210212080c6904b618af215fc039805303fe5db211dc88f017615e42bd8b590476015402c8d971186230445b8b611856133c2e192ff196d08ee5ac888f0d2636a44098411097e15e42be83d101760c34023869729664bfca53823b0e094bfe5ac830d111e052c2bc857d1b52204c20883d108561a4c25f80bb0af600e406e930d295a43d4b32976b0e9e21cc904825b0166557c9cb80912eda247c6968d2f0aca4bfa6e1cd811b8635faa46c5790af603ec24d8d811afe1594a4654b38af215fc10b8d4f188a080268fc0390af221cc3a9825b04ce1d748a195371a3d529e6608cbd1b871594a674d898af60144025915719b1326601c85790ea621cc3ae825b04ce557c8a18cce9127184430482b50559223e34984bf061a224c66e81a7111d224e34984bf061a247c695819f111f4c34689481381760c34307860308ca223c4098dc3197610dc64c4813861a223c6d485790afa180c05d860f08ca0f441f994a70296204c282920d0f16224c6c4937f831a063c6594d89997a334e0c58da0912703940ec4813861a223c6d485790afa180c05d860f08ca0f44204841507e602240439525098a204ca488c2a9027180c30784650d2e1a4c409822b044a224444987051b22063421b8a5314ad224e2bd857f298e08546a748919956531c6584813898a224ca5385790afe224401c94f9298e080465882f10dd2204a449d527295d22460a580e5294e47b43a788112412142444894e3294e52ca448c91f112636bc65b889119b1224e26284cf269a329468a8cc911230634bb4488f9b5215e42be86030176183c23283d1081210541f99525061a529c6db8cb91b7a36ac0a5803901ba0144448888f0971224611582251b1a531c6ad488f898a133ca488d1081770c346d48693122202eca7784bf0c1e247c29240bb8d2602ec25f488b911634b40b88cfc911705dc0c48ce890b736e40c48cf8817702ec6d48911061a47ec48f8c81112a01646cb94c90856216c4458ce318565a744bf488b80b23204bb89381294e222c449888f0fca1ff424b8db71b5634442678504911f01242bc88910b7e171c447806c912301242bc857b138622442e7806c912715e42bd85c90b8a270a445c05919025dc49c094a711161f943fe85091b6e33746d6846d0925222e304805900ae012464097712702529c301857b1b1219ec6b2806d1116224c4488cd31a79362664097710af215fc9bb8d4f1b1201b40c7803d1aa9216e6cb805900ae15e42bd88c3118222dc9bf8d3d185616fc2de885aa5ff15ec6958d1f1a0600f4112804d0972131426790f51a4d4686bbb91a0999b015466651a19a5a063c6924d899b86357c6c48d14817736a434b841525fe02ec042815912124c52415c6ab105502ee6d4857b22ae02ea6b5c4030926468428240bb861a5de40a585790afa36a420a83d108564bfc48894a7017636ac6d7840323de01cc10b8233047222546b58d591a4e013c01e817722a902eebbc85790afa36a420a83d108564bfc1868911294e1a5c05d977b23de34a4640889509ea34442678998aef70fe4028814b00e6085c11c88951a3e00f425c84c5099e524468140bbaef20c346d492ff1222529c05d977782ee05d46d051ef8af215ec98a85ed0dce197442d40bb82c60fe4028830d029615e42be8da9082a0f442158911008e15ec2bf977d2ef64c542f686e70cba5ddc02a8107017647babbdc21704725dec6ad577d87f20144186814b0af215f46d4841507a210ac2bd977d0cba125c42d87f90dce48342f7954d0a0a085c26284cf0ea6524401e8d06aefb0fe4028814b0af215ec2f685e9042e08e43738509102247b49ca81a1007a) (ReplayFast.packedGroup 6 0x11b417c890287bf0c340a183df0ec11f063e0830c8ee3016402b804900aa0c34a778da9000612acb4a87710f83336c0d38d108ee336a400184ab061a159c1fb8d5f1a2a35c410c95b08b470c3410481431b52000c258857f0af24ddc61680bb095653c408e876f0ee21f042d187e11022159c2b08d5f1b22372c1118d451b5e01441fb91ec9023518c6d447e587f647b23f0cda912221f8418645a39b52000c10480bb061a050c2bf857926ee12c4a78811d0ee21f0448885a30fc3018c07294ef1b1a0a5c19e8d6d063e0a6c6d345a39b52000c10480bb061a050c2bf857926ee12c4a78853b823a0f7e3b5952c841336a400184b10afe15e49bb8c2d01e6244405d84ab08260c340238cfd19f2159c072820900aa0554b41918b011633dc679821700a20fdc0a4915484130c346d480030962244467c80e5095633f42b3857f0af24ddc67680bb19ce0824a788cf316b2088c677832323d108261868da9000612c4b2181a7198d02ee6d48003095612c418680bb19fa063c67a40bb9b52000c255830d0312061c6d040679b52000c25584b111160c32001c30d1b5215e42be80bb293e000c20a83d1096a10ac22c8067047a0f7c10491ef19f6061465d43df9b5202eca4f8003082a15e418681cf294215f429d85bb0a520f7a033cda90006105405d949f0af215ec03396ed25310f7e53d88f31505019e6d480bb293e000c20a8066841332e40c28cf880cf1a5c34994088007082400180671b8e087c91e8d6e80cf000c10485a300cd08ee2bc857f1aca4ddc6a74067800608ec10f83df041236a405d949f061a1f846b6856900cd1f8691e82088f4318442bc86030afe5b946a8406780ce018c10b85790afe48f46778cad1a9e47940ff82f104b6552211dc3df0006019c0318217041236a405d949f061a15e42bf94c519fe08ec8f281ff05e2096c6d181870f424e9466047a18412000c2d1c23b0af215fc9bb923d1ac90f7e0018209298e08ee91e8d4e800736a405d84b5000633ec18694e904121c7c1ef8da90176527c6db80e52702204c695823b25b632ea11dc003061a36a405d949f270253a467d8db701ca082438f83df00761d3c3b593dd27b6344c07f91ce800736a405d949f061a1f8418680030ad208246d480bb293e4e0438f83df029615e42be823b00761d3c036876b0faa1ff42d183d1010621cc409850729e61b9c3d0939919711e866d5818527b64f7408e80131a220bc41f093e11a79168e6d480bb293e0c342b48dc5029611642d18cb884770c340018da90176527c25a94c0800708246d480bb293e4e0438f83df04760c340a583310af215f4001842b07a212d43f288110f4212e4262888f28ae52f2447c3df02960cc43d091bb0972021c40984c51a62223c0c28cb7099e4d34652488f8dce5d6a408c0bb1b52527c9c082090e3e15f42bc8003085612d43f283d1010e020c1ef830d02964b6ca9480c30052204401d88130972349c26284cf026a340a408cce90342331a3f2cda9293e0c34a77952929a1000e6d480bb293e0c343f080bb1b52527c9c0820904761c7c00183df061a052c1988811111e1e84662874f00da48243f287f9112212d467b4891a93e12d467c8ce9092e11b432f8cc724f633c2447cda9293e12d422c8cf919ee11b4a948cc6902302ec6d4949f2702082411d871f07be0c340a5803b00da1d4c3f2878b1022331422c84b9237621cc37384970cba17146124811861a06140ec47f982e654da3d0c03b007a00e44488ca287bf48f4bb54003861a052c6d4949f0af21e84408887309261fe490685091b6a1f44a90800307be16fc4d24873898a0c340a58da9293e36ac02884cf1a22054c9a68d29102612d467c481382e221ca408cda9293e0c343f0c0d329de534404b953e8f43052c282880b0fba1e8407280e329de36ac6be83e3052e58b23d0c505102235ac3f08daa8e3f52dc6d4423b9b5215ec8ab830d029636a405d949f298a08ec6608dbd01ca4e046d9805100721d3c3b58209096a12e467f84c518564f6c0a980ff026908ee6d98051061a36a405d949f1b7a0394a62814b270212d467f803b0f4108266d480bb293e4e0418685790afa5d9c38f82090476371c6de8cc1298a039425a845919fe0f4401d84091b6601443d0c4b90e9e30ac3b58c8127b234ba11dcda901761c7c104830d2ece527c9c085790afa12d411d8d8f1b1a32c4679856901ca116401d83d10812362c02884b90e9e133c3b58d0b27b23204691423b9b5202eca4f84b504761c7c10486970d261c1418697672702204c05d8da9096a527c186888f1b6e33ec65d80e525b61e843a794f30ed64f62447c0bb1b5212d4a4f830d039e1ba41388569298232e422c92db2a5252fca7994ef10e7040ca73423b8d2e1a4c38286090af2180c2bd803b185a33ec5d886e90cf608ea409cda901761c7c10486970d261c14a4f86090af2180c2bd804b10261ba44e689d90cee24fa409ccbb2eb233723d0c0bb061a36a43a7806d0ed61ff4ad68cfb19764f6496d8d2a8e3f18442bc86030af615fc10b871f0456089410f8d531ace45040ff471f842e15ec2bf8d93043a08546b9420984120c3406e8da90176527c9c0871f0f4212d40038cfe8f430c346d48185096a33fa38fc0bb061a36a438f87a1030a12d467947a184121a5c3498705299d)))) (q (q (ReplayFast.packedGroup 6 0x1c7c4088cbf1a8a32da38fc30d1b52000c25884ab07be180ca92860f08ca222c0d38da90006104c38f8db12d06345a38fcd451a1e544c6934067861a001c2ad8da9000612c425583df291e019ca9285a3028600ec21580510e9e0fec66288110cdf19bc3ae876d0ec2374c68d95131a6119be1868da9000612ac25895250856168c301860f08ca3314408948f017615e42bf955f0cde096c3fc883f29050f7e6d480030956373c6d48911000e0c342b38dc0823b36a400184ab1b9d019e6d480030b460c343b593d9000e12ac25895250856019c3b0811d12220f7c6408d110ace34521efc0071b52000c255830d1a52159c696411d800e36a400184ab061a32f46538ca50ab6544c65f4007861a168c0a1803b017636a400184ab09625494215800712225dcca47811d0e3e0f7c3c4878b00ce32bc5fa8cb687bf0c346d48003096212ac0038911291e02ecbb985a30286076208ec30d1b52000c25884ab000e2444a4780bb2ee6168c0a183df0eb654b41868da9000612c4255948f01765dcc2d181432a4a10ac3b58067023a32c417882f7294a32aa3adc30d1b52000c25884ab000e2444a4780bb2ee6168c0a1952508563304033952c87bf000c0038bbb1ba9019e904876b271202ca003c6090c0602ec003867b041236a400184ab09625494307846500ce0f7c3e08cd70b4636a400184ab061a37343ad818900a20fdc3b847c1817615ec2bf8217042a35923b8c30d0b46050c40995b11a5e320468c475b9b52000c209830d1b663514b4187e087bf019c00186090c0602ec003867b1b5212ac258830d10b6526c6de40679b8215ec6d480030a1a43d430186090176001c33d93b918a631ac4d78a7f061a168c0a1803b017636a400184ab008e06244838d7f1b5e08a41ed887e800f000c6d480070dfa5ba2003c2090c0636a400184ab096254943078465061a168c0a1803b082615e42bd87710bd250a42f6850d13aa085c11c90f52ed60f7c0038067031255c46c88d5f1ae236bc12d82f707ee4782003c30d0b46050c0ec80070f120fdc3b5875a87bf168c6d48003095612c4186885b1b1a356c60183de8ee302ecb76475b8b4636a400184ab061a36bc6ac8d8b0312569a1efc209061a168c0a18da9000612ac258885b03b1082605d830d01ca038c6be40bb9b52000c25584b12a4a104c023860f0c06082423280fb2ab21d6c67f871f19ee02ec115821f19e644e467740bb861a1d6c6d4800309621dc467981490412328c06e80390826180c25595250c1e1194aac8cff07be02ec02889b88ee30c341048da9000612c43ad8ca301ba00e420986030956549430784652ab233fc07d80bb0856011cb21918b198e015402480592abe339c67b875d027a4eda3adc3df1b52000c2098603095612c4a92860f04121194aac830d0d3615ec349875b01ba035c6608ca122ae0a5cb218cb7195a2ec418b8cb10b3e32ac17b8b468eb702ec3b8830d02860f7c3ad47719b5208242bd88730f821dc48ab8cb68ee321cc3e08771061a050c6d480030826180c25584b12a4a183c10484652ab202ec21580471022557c059808d000a002ca73888b0356223c02a968323360434693488f8af6455cbb2488b800636a42bd888b22ae56cc693488b99b2351467048739b52000c2098603095612c4a92860f04121194aac80bb08560c3466088112abe1fe669795b319c51f866e881ab1a311f06028830d028600ec3018da9000612ac25895250c1e082423280fb017610ac209804707f61dc4ad8874f29ce1dac005811d01660bc465294db00aa32ac8c595a719611dc63018da9000612ac25895250c1e082423280fb0826011c1158225043e1dc4658913919591dc66d480030826180c25584b12a4a183c10484652ab202ec215830d2abe19bc12d93971a9e0a5c66743df841236a400184ab09625494215830d0b460f7c65e80dd0e3e36bc3b887f91a591dc61868da9000612ac10483df197a037420986030962549430784652ab237342d18143007602ec21583fb0ee2337caaf875d241254845dc822b1ae248f46c847719b52000c25584130c0612c4a92860f04121194aac83df1b9a32f42d1830d008e014c14b92f51ae244ac68a43df9b52000c30184ab09625494307820908ca1dc4ad98da90006104c30184ab09625494307820908ca55643b882972c862ec46a7857b22ae5dac2d1830d028636a400184130c0612ac25895250c1e082423295591baa33146988db501ba0f7a3b8c30d0b4608246d48003095612c4a92842b0fc235143e087711942332c408c0dd0ff34f649aa87f88ee336a43018003095612c4a92860f0412119405d84132ab20c346c485a3028603ec215804701ae1dc402a8155217e022c07f82170232539c3b7875f2abe33041fd8cb68fc30c342ad8dd28f83168c6d480030826180c25584b12a4a183c10484652ab203ec18680471a8a544c3b88ca119c6336466483fb27ba08ac10f8cd5227233423b8c5a31b52000c2098603095612c4a92860f04121194aac80bb08560c3406b87712abe1d743b687611a351dc6a578cc1196e32941fd95b1043e2d6465645a39b52000c2588d0087bf0fec409420981e615fc2bc93771b52244405d8003082612c418680470d361a4c18c82090b46590c8c594ef00aa01643b887c107be343c6648d071a1a) (q (ReplayFast.packedGroup 6 0x1040238e51210210d485346b783de5792317c6b70ef618bc47a4719806e09843bd89b713021d6c44091cb0e311d6e05786c52d411c66b9d88b88d6f1a8c0218047110622043ff91cb0dd64acc27c85290979199e870877d189518be442888324361ffc3518043008e4d0437584f909821b0435c891689431d6c4ee4487930e48ec47143ab93d24362130c19d12e602bc1d580370ef6278c29592b310de431c2a4933f126d00de317819d015e1c3403b8041008a011c03e80370756272c4b986bd0b3621fc30b86390e32129c13088f0806f18bc0ce80af00ee010401b8045008e01f436284a1111a269c4b186b70d7a166c43f89b70bf218e44d684a70d4214a4473864723124c7c15a82b7057221d44378ef90ffe431c24386eb0dda5b0c0a6854f0971128605786c50c5e067403b8041008a011c03e84a10d6e1af42cd887f0bf2185c31c84a70a52199c4bc88e112de1a8498f8647231221d443782b50ffe431c77c86eb0aba5b0a333c70d0082011402386670ec22774130c647091239147f9907d1b7e198421782612c051d863628043008e1a8497988750ffe2442333c8f511de4bcc323848928a512860ce896909421dec4e7462f833a02bc03c8077008a011c03d807d0b7616644b489a7139618bc4e284a7091224c400b895125fa24141a88335206518be02380450b32269c4e5819d12d2128431789ce89434bcc43790c7015e1524057933f12610e8e2a28c4a833b0e8c2dd819d0c62488a1d1c07b00fa067432a83a3262a37520cec07d00ee01040238535094a1182057c043008a01ec03e88110f82279c0ce89e111ca02bc4bd90f313a217cc35184a1291227ac33386c1123a3c3c7fc82f905ee4234928466793ce522402290f313a21a8c03d807d0be627844f389eb11ca010c0228f0f1ff217e429496f310ea1ffc3b0895c8bf3010c02384c2815f20440ce89e100f61f0403e80af0d6e17cc4f388e50bf20bc44f3807900f624f41a88335207517e603d87c100fa067405786b70be6128440889e713a21a8c4f0861d0856239403b804112ba219c90d88152e8e26f4253875b0912390c47b82670ccd128640887c11312279a057c811033a278430e87c113ce239402389eb0d42224c48e84a111225bcc964887711ee26f446a9195102a122405785f893131b2c49e495d923a1b0402180471223585c37548e580f201dc022804700f601f42dd85c90b32274a449c811033a27843e089e713d61a84022804709425bcc43a87ff112216642dd975d127922464f389eb0d42278425096f310ee205430e89d12c82264a250c42b13c2279c03b80430082011c03d807d0a52130c35e89d10be6264c25085c908fa41ec21c8e42833b204432a8495033a0e8c4bd419d902221fc0ce89d090ff011402386bd0c5a166a1d1c535074644b20cec8110ef606744f5477b8086011c35c887e833b20444de8d370f82279c03c80770082011438892f310f21dec46a81db1d620744057819d1c1205940f7895d25fa24723e0c811137a006c03c80470086540409a89a30d6601dc02084c311aa076c0e887c10a3a471c096893c8f83204402380432a02268c4de801b00f204d43e0893c911f13f436486ee911748ec4e2487f8a6e130a439c6910981216e30b86210c36599c4e24811872e444c03c8043008e01f4b398519191213023fcc61b0e351fde0dd81b31e4d1f8674381b71cc11f062a194588f7b379c76781731d891e8649886b712711e4e4938989066a24023c7c939122e0cd44f147798c521ef23b8c8e511ee1504473476d858258ca3b0c2f70dd91ade35b91d68eb7092431e94e08e3f557c23687f6881310243bc466f8cbe101492745a3a2ba4cc21efc4b30d390c36b948a9e8413291436282090e5d082e1058a3884ef09dc94f420b947a0c3452485450d82282c34f820b12a61acc5228c4b0d7a1ae44428883110228fc523921b0ffe472c31085bf252e512c928420b841628f41868a490a8a193c3608a0b0d3e1b1439588810d72472c52390d324c627cc2208a36861b0c345218a3d0d66291434f86bd0d7228fc52386210b920f7c8e48a3887bf213c42687ff2396446c9318a3b146e0f762a99272861b1a44a06420b8d662912104c3911441018e104806301a6000c1dd869326221302104c06301a63bda0eec00307761a4c260411d8c12180c63c867880c7001c6a5406180060eec34984ba800f037406b806129a232840038ca52b665dba003c0dd00c2001ca6880bb1982035c6508297195a047465b859f03ba014c97a806283bb000c2bc857b008a27042c18caa80c70374030800701ae328465381a3053632d2030c00701ca0824a778053052e36746b6806100c634a414d81a31b4d018e2bf857926ee356c44a8cf929d6096cad4406181ca08242bf80070af24ddc6ad94ef052e35b40ee80530082025c8cd80ff00c2018c3c787930ede0f74688820b061a0c8c6d3839b1b190f766ce804119023334a698cf905f2045a186c063064a082a104c0d719ca56cc04b860f29ae149208ec57b0afa562a05dc4192ab1019e1d883dc800f038c6c240039b520c3405d80032ee624441044003823a0c346d48003096212ac1ef948f2a4a001c2d180bb0856156c38f8067198a20443378217045208943d0471f87be168c6d48003095612c4a92842b061a) (ReplayFast.packedGroup 6 0x256c49d801713ca24d44ed88fd1322016402a8555134204b41ed8f528c6b18d49d7402591ea487c4f286b111d224042bc802500e6242c4ef85df090e19fc16881fc92171514011802500a6015424090a51ebe3aa42aa81bf0dba41bc34e839305dd24160d38fca91eb23d4480d21f132123d647483a311061ffc3d985450d8a1b9c038805900aa01cc90f89190d4a23d448084f50dc624ec1a889db07220cd4bae82d90dde0c9c2cf902f0ac640c2480c6a509f21bbc19a893a91eb1b9c038805900a601d42aa89a10a3213f475648ef8846470a474c98311d2155447788f5135223f413886c52d4222048e588fd04e2259c45d921f13761a84298926091fb016402a850d0dba13d223fc14b02921bba066c41f08fe033423a48f58aa2009c03a858107a223c427c850d04e21a8c9bd89af11ea23de36294472d4123d602c80570b7616fc2d989aa91e3016402a84bb0d2213d2477c9830c9e1544038806f00b2015c010805500e601d421191c323f223bc27a86dd0dc64f0c49782711356005c88586a30b7e221490d88f1129e1804303839323f923c6211807100de008c010966308be0eec0929119276249944dd48ef80e201cc03780750846470c8fc855109f21434477827126f626ba477c4230c62598c22f83bb000659ec0378021223123a62a8805900a6316a473c05900a63f1c743846d1f7d23962b18fc691c701640298c7091c310541e785ee84af006c12b958c8eaf090c1be87570e2d23560bd922e862f1b0418b48cd89c24baa0a9c153026604dc27593ee9173243442a48a984d205fc6214097812e54f2449c01b221922468d480d1094a127c05086552b1d222e00d9532817303740c680b890ff46f428c485b8c32186c5d543c187620fd41e0482f82b249aa3d3c03901aa1d023d0d55729ae12f23cec6dd24391e6e17294648f27020c04085f08f1f1b2432483db0b8a1dee2d0883508e51dc69b896fe8edb419c74d846d20d51d8635984be8e33186436484fd19091aae36484fd2899199e32488150fe611f458b4663883e1924239462f8c5e31ec2968aa28c5f14ac2988a848c2f1b743598c9a8bff0b0499882a922b6567a2cccef5030a38c2189c6c1062515d6244847d179d15ce00d808b231608f438044878c5a177cada4431807e10d41fe925c885f14a438d442d8c26118a1f6c6a92de50adea1081ef22061e9a139ce2304da3f8a130c6ab265904d67f18e2304da404a057c3830c4e15d40f7813521b2098498388770f3602bc40c4261885a10e4ba585fe826b0e0c3138825105e1f3c2b9879d10ea09cc2189306815f10bc139407d8d9e15048fa407b8ca2307a03cc37d0e5901de8ef8047a2f65bca022c64707224aea021d103218e15241c787308083221440a89b4806f1b045db401f8da25c3a00ec6470cc5006e333801d0ef6006a00ec0370d66011c0219501015e011449887a11256166487992210b76248c499885b0c8e18bc44288150cc21224496401b80f2006c02380370086540409a86b30cce02bc03b801f008a01ec03e8261139e1664910859b0b7617644ee86010c0e185c31c801d07da191c47a804112b20e4c15582b5056d010632390e32dc622141bd88150082198a130c0370d66199c24382610e321db44744719815e00dc359804700865404394804521e6166c31c88e10e321dc4473888709121d249124261806e011402382612442166c31c88ee890f199c3b0848711021e4a243c037015e011c87291cb22ee434c3c79221090d1d8631480790036011c01b80432a0204d433380af003e011403e864710fe222c1c3837d090e16642ec85bb07da010415bc7610cc501060218041008a011c15b82b904ca09a470d8df31bca38741fa888d809a56c2445c0af0c8e18a401b86b300f201dc022804700f601f4b7184870b3243cc2ec859b0b76007430086071116198433182b505560e4c4a084891299222e0238037008654043b0c761109521fe05783830d520e44ac148118db61f062ed86fe8ccf199c01b8043008e1acc26187c10a524acc3bd89388f831f04408852925661dec4db4811808e00dc02192528f8302bc01b86b30a921e4c44387490f821dec01b86b30086011c26184c10a5213e486788cc8f83010c02391ad25651e4e02380370086540438c478f92ae277497e90d312151df635392628ccf199c01b8047008654044378761a18e1c6605787190a9e15244cb4719a67e02ba333c037008e010ca80886f218e02bc4959197124d18beb57892c890f241497e895084c3222c474419d855e45741544037833a121c4b18261006e02bc491801712824bf447e877b12f218bc29788a88c5f188416c83350d4657b438a88e110ea48ec3ff947f12dd121e3bd84868bf30cd416c82fa894301349384487806e098431785c90e320674057807700fa127c2fc87610efa121c91d84a08bf3098438c80af0d8217e4294866725e621bc86383a3124e4bf400b89448ccf010c023898f0a8a585c333477d815e01e4022807b0ec2121c47a898f03de11ec1a8878f1fcd121e2e480af25e621dc43a886f24361eac86383a3090e0e0c86c89270f260b644f447619202245c3adc3a322f64bca317c719015e098436280370b0206743ad862f0746238c3bd898f0a561d84af286c103de24023adc07700f601f491d85f3094e))) (q (ReplayFast.packedGroup 6 0x53fa062d14f0189273620c84a6939716ac88a49c98ad659a433049c78792048401a49c59ea215947a749c188420ee24dfc395249926f61ca930f233d26ee30d936b2d5d26e636c8702936f177c2d849b183ee50624d7cdff1c8e133c71e49ad813205ba4d3c039007e107c30e847d0879269642c9193232d268e15a918893431bf41d642cf8c72093498581fb21ee0b3a4cbc393233217fcabe931a823b037c10d920f1885006e00d811c932b006c85c4993803648124c8c01b18f1263e00d95c0931b006cb2449898036581a4c3c01b18ed165600d85948d03006c34049858036311242bc01b10ad260e00d90f09303006caf8497f8036468a4bec01b257925ee00d959492f3006c8c5497380364422483c01b120d25c600d94048bc3006c2f0496f803646424b4c01b24b50b3600d82cc92cf006c8b8495f803646924aec01b2339250e00d9160857f006c8924035803600d2045c01b011509ce0a08d7a814f006c319940480331b041cf839d014e2c0c49383110d320b9c17486b50e02057c11c85e50bbe20fc3198273003205ba139c01b00de03c4b189404814f042405392fd02dd02de134913e814f0e741cf801b013e00ac04c80a70c5a18cc4ae94150d6a576436087010bb600b4384954102ae008463c80d30bce085425884ad0c0651bc046935f28be0bc415f80b712be250c4b18e1f04e5258e5668ae906fe27da4afd0a11ebe40cc83e8e45203a04fc113843911fd250e1fb846d1cde3a4c7488e8b1bbe3a3409f8269128502de84790791c7a40647f89007210a10d40cb8269016d25764ae883f0e0d029e015810912b6029c4ae895f0e0d257625895d9244220fc33f40a78036029405380210e120424a0a83130d6a1a6c17284ad0c2a31dc329855492b70a24127824d02dd0afe809895d2056089c37382f10cba0afc98696bd1e8638c409f80df12b50afe81582270dce1b04178865d1dea2c0c18881450d320b9c1a087010f7e08e42ef87a303fe096c15f96bd01be38c24aec01b2056404c36082f10c6255f474c895d1606249c188869905ce0ba40b796310e02008404c940512bf177c41f495d81b2089c373865d261a3d0c09f895b86821efc3d182bc92b338c41338fec92af5d2400149518d4e44824a7d4fd0e41253690c81bf035a3ca24a3c141099e11b46b5478387161e0a1b9c0ed06e5251630e93088eaf18a43ab487f82be21fa057c70b015d250e01e974c92831864b20493d8d4650fa49dc6bd2c5124e631995ce905718944154257814a095a331c47d0cc524de35494f4926705440ed49318d522fea497c6a117c9045e09d811691ab040c46a406787ea019a496c2e5062524ae1cb89b0925318b45f748f5872e23d2493c6c125a10c663608318924b01347b649238aa6315248ec2d12bd124663609466922f1b04952491384925832488c6192bf50d9eacd836686731b1419c490d8d9e4ada485c6a52815241636095f68e1b13149da43158d820c52082c70b02091236386848c92071a8ca2049018c0a2d2247fc03f2a3123f630e964c91eb0924489423d8036106c11e9206822f040408b4005886a56ac3ae80b3000a003c218458f8d82163a478c27b2b5123a61c38383143d239e8e590e505b64ff42fb835891c70dfc63748d98a5e230a3b6cf691d66069c7ec4635834239aa013c50d0ec1009601289bf132a18d44f6807100de076c46c81d10a5e009a31ac0250c6a52244be4635804a26544df847b11ea14b446c45b38aaa49ca012c63500b2240c47e80250b6611b47e045b380a63a22013c05311e1009647486351206009424080272912108c29288fd0b66151402c80230042014c2b381a7035215a44718cdf1d5646dc3b6855509be22048e588e70c62117c257836502dd239e4ef92b3138d16ce2d9856711cd23f603888f780de076a473c05900a60154730846d1e4516ce02c805300aa30bc7a8402791fe23a431a8903090225c403a8025004e0f444b5854500e201bc0ed88ab03a2239c2d9855491e3240474245b380b2015c47e88f112ea13e435188f70b7616fc2d9896c9207240c038806f00aa076c4828f5e9207014c75448ff91d218d4012802700ea10ac1e8847b11ea10aca648e45087241f247ac053122118d601288e9004e01d44c28635132252241e8895f00e201bc0ed88b1299207442968e111f8a10d47dc463591fe22048e592b30a5e22c2012c8e9004a23d431a89030d5223fc44091cb24c623bc4af48ff8a924cfc4944635804a18d447488ff0a5e23bc45548ff8c6a23a42a288f5004a014c47185551222242c47788fe921712042a2805911de25c4b84896d23fe22048e592fb115523d6012890b11d214ac47a8053121a11ec488c9011d49242e47a88e9004a242c486c947109222c2485c8e90a8a23d402c80531216155462d490b91de250c492801711fa25d2480c059214211b484748f591d20094038806f00b2014c47a890b12be076c455852f03a224047de846d1d09242e17288e9004a15e402a852b0c4e18d42a4890b0aaa25fc7b3812d1251242e360869d12521b0c36e839126521a844c6490180e201bc02980551eb63a940d381db1f8918d601288e90a5601c4037805900a6015423d8f5b1d4a076c6204025804a4bf431a48f580de008431b966321ee446231ac8e9004a18d44c8854500b2) (q (ReplayFast.packedGroup 6 0x10242ec83ea99b74944353938499b30c8c3a840c5818a453c037897a99ab04fc7604cd39f223f2c0cf8f5e868305149f483408147095405182ac85774cac15d4cd1889e5442667cdf904d23cfa666c1e7222a0c62665cccb0ace15a48554ccba13e159484c4cc9809639a2663c101025d32fe88f84c284e7013413947e59ede069c75b47bf80a21f92004c03f06821eec3df8797001247b265ec40729bd32d607a84a699634f24a4b8417098132be2748138995718e435890bc994b055428c4ca1807e49724e9c34313a5326e1fe83b10ec50c2636083090d3932667ff821b201d322617a82f91fc932169df83c09903587488c8637229d0c361868a46908b08acb2e47bd8f7a062c4224c09860212242408c0898ef1b8c27a47bda4861ef23fbc7e10fee067c0d28e6c8fc331dc3fb87e098ef39c478881c11eed31aeb6580b095ff2bfc6358e4d086638e2635c435086e41fa57fd07d1c8a10e4850446d9d2211b480c4a4198b611bc2358ea292b3088c1138fe2800b0ff40024135826a387c4ac48a7802e2a7219cd28914610076172801d148e14dc35d428d8776440200ec2e5147a0b943458a491442315434c86952baa2214440881523962904521801d146e4bcc2959425091229142dd83470e0a13e42868aff0a8228ea00ec2e5067228fc1738a210d162924aea8a411486186c4428815114e0ba434d86990d2a250c8ba863721e60f3c2dd8309060a08e44da801d098211e415a8463051a0eb219cc2e518aa28843458a492baa22048e58a411486191c44187b3110a1a6416b86950d4e4acc3be9251067228dc522834718ee27cc48885bb0b7a1c144a9850d0cb216d451d8207121d290617282e714421a2c52495d51102472c44187ff0da2229c174869b0caa290451f92b30efa31ac51b86312cf645ccacd8c79878a00d2520c62d244616ec2ef8a450d424bcc3758a41146d31de34d967b0882290c51c879912a531ae29591eb146d1a2e34c9110891b1514327862706fa090c436871b0d16123443b48ef8a6a23ba62acc5518d60e3c638c38b146931ae1c4869917f13156172869914420e448888a48988b229c1be88d098873f640cb8e1698833f640be8edc987f0df412186292cc20d6261cc15d01f2222a617c2490af218e430a4079848601e258cd103218e0b841c68b18985b090c1be9444932b014c4ca4c2583c207f260fc6950975300e1d8952a97f700eca664bf58b22564ca884bef832e5da25f2c0eb2c120fa25ddc059081e51da00ac7590fba00525dbc0f5082254ea5d1c1df0532015c20a859122865c4c4a1941691f7196447d47f783421fda3e1d5d121d21f0a177c02b05dd079e0f38214824f049c438819f034e39da5accf6d064240e25a4c537218218142924b478da21b343678b94963b3e8c81a856920650bbe01482ee9603015c119808a95ff43fcb7f42b785b60dd415b4afd84865c1a566d50108121e72311c6231c1a3e940c88ed08c47188c0c38acc87570dd41d54afba79e429257cc48908f62992577ca7f149e11f452f4aab871e2aaa575c39115652b9e13685830d5d2b8636e967895a315d49a48be68aeb15d45e0848117792afe7bf8f910cbe3e62555cba307162fb24fec5610abe426a4e2d48b040a0b1c155498987b641921d5c2db2d6250842dd87c90f8e1c1c90d87ab06620eaa4aac5470a8630fa415c54918710a8e15191a90c291c8e2dd882a8d5f1abc56883930e4524a62449370900b1aa41bc96c48d5f20145808aef12522014580872307122bbc3578afb11d6220487285370d762552494c98915fd1abe4028b0112521abc57f880516022bbc4c4c84913f9255655595d113f924a657e8017157d23ae2a496fe90d73fac81382f71ddd188e3118eee90a7109c214803490730b9c0ff472390a61acc475852910721c8c57f4839957e21ac56882e1100a2c0436889fd06fe20e2475cabf10d62b44170880516020e3436890730a6e2bfc475853515c123ae57788051602189c4fe96a3280521ae577892915fe2d1c4948aff100a2c0455f86d111d621ac4c4930523d614f45558ae1163a189c4aa49298a6e435a435cabf100a2c041c8854920e6147483a485395de2afc4028b0115fa0e44aea888123962b9c4298ae125e611ec57f906f28ba1272429d4890a6a2bfc5a3907290732014580949515cd201692c926d0a7a2bac5778ae7100a2bec324911315fa13f488886df15f20f6c95585c50d0e21aa403cf5f26ce3f2a402cb5915d62afc936812d15ce2bbc36b853d0b3a0f6c40285bb10b2323c41c8ae112521e1440384d909f213f48f5853515fa058c8d88853138a49341c481c6900b2bac5a4926d15ce0f6c55f812d15de1b5c29e84fd09b220143f985eb1252488a5b0c22722a92d669518af89693444c57e498d884e26323a2c56f0e8a1c6a5a3c52f13f92c5eac290e295d31b248be87ff2676168426386ea959b3b440c58de893db0cd436586ee93d70e4cb1e4047808e5aba4f4d74f097d279e286827093cb040491749e381ea09e44f0d14f2ab5277e01c80df23d927762bb83db1081239e1bc88e69393192424089c8889318143058449229e54f24ecca3f06fa2a323b1d539086a1d8a4ebc5790d621a72337c2290cdd275634c893b22ea1bc494349d3874a08d418949d184a60e4c15749cf8c96) (ReplayFast.packedGroup 6 0x3f6c75a81a11f2d30367308c2309023032738c3211dd939a614e82950b713996148829d0c29398e2bc857b0cba347cac84e618912308a728c1c3038a39ba725ce4b1ca206d40dc8e6e9ca339ec0df8f1a9c973a7c7a581b31f15390e5358a671472005c5124e3f87620fd41f04e3d8fba0f8271cc2d7003a31541ad4df9948237e2717ca6b0a92297a520ca412d7d38ae87795549c5341cc7b481bf1d65001607080048e3f0fdc38f4e1f9cca58aa66dc62119b525562a48954905f042c4174cc78c3631225fac13b2639263e09d8cc69247055c966442184722fd21e3c421078d2466491898e8d1b0e3c346477b8d8e2462326c64d0ef510c607084308e3f038438f466f81ce19ba641c645190525f6360897c9847311c23e8c229b7736ec8374e1d8ace3d7a70dca0313e6005c4f841e9847207a270ac0f9094938463508c6c9be337c40c98eb89bb337640c98e549c1f3d4c7b5859f1e5d382e1fb833e99e303846784d8ba14a42dc8114d73a81e161a451c6bd27f1227e469889f002e228a155c6010c0e0aaa622cc451ae6362a704c2351bd5115622a914f2231214e42985249c0700ec92a4b478c8e2d1c700d3fb0cc937ae41c82049bbb437c94f836e9a5b34b47bc8f29036e3f6a696cdeb033e06947b644d3a1423da4859908f20fe11ac26949879a5a261a62dc347075929060d781ab1cdd11c6520847118b5376e6ed8ddd1db9376e0c48dda9bf72fac1bb8b4c988331049364df99e523f6c0e08e889be7037c070901c8b3316647d84ce39ebe42940e08ea88fef1fdc6714ce78316061c6f747f799ce398c79a47e18fc21fdc6f5cf1b03563e5a6f4c1c11ebd2ebe5d78fb0984b309430a4de792f60c623f2c7e51fb937960d38f5c98830e5c6209113056221fca8992791299378e79b81a9202937760c78ef49bb706547d84dd181ae03746ef4dcb85d600d26e3cfa31e520c8c7ce4cff968233fa6d4c171030e3e1a685c13b028a3cea684cd0909621182620d1eb1a1520c641896d482ef31040bb8da8988331047bc4dc582f205ec7184dc38c7e0a226dfcf6f1e6e197c7af4dbb8cbe41da6dac325064640b26d6cf4b1e620c7c79d4d93868e0c4a685cd0b1b6a444c32e8d9315de36b2685cdb51a16444c15884ad0f7a54a406180292c2633a26dad11310fd36c67548f9103663d7a685c65d2226364c158852523f621fc6854dada5d6334a6c5ce0f032e3e9a685cd0b0c0a182cb108d8b1ab335646218fb09b53417c0ba8f948ae703cc2b94da19b423de479481b51f6d369e7118e510cbe39126d0cda11f1606a478d4da183464aba6cec07500e214626c8cd911dcd364e20b92d50a313646787865f1e09362e5778fcb1b163e426c7d0a12042197c85a4d8b83423aa2674cce91b1639ec0d38f1a9b1706840cf8e6e9abf03b42b94afb95f63dfa438cfcb1e0a05c47c846359b163e82093cd5f024e18d44384d8b9dce05c47bf4d89a2463e820bbc189031e05dc7624d85824a5474014911918f135fea378d169afb3c940df8e849af73e340cf8f5a885b181c2164425884a02a26adc6450c92298a6accd591ab638ac0b98f829ab305d40c78d5883cf44540f383169ae7063c0c68e289adf329c6ae4d139a2639626b3c6030c1e117a63cc6030c1e119a41cc83906292f464a18c7917a120e641c8310988b3f14827818b1c7d226e622889a9acb25ec18a4b958d921b2c3638b94999301346644d5f824e3c5a6aec16106a11ef63de9244994f02249e64ca3a48e32a4b908ca302e2329a6adc18d02ee38026acc18b1c05354e6fd81851d7935465098a8306f228f26a7cd431a72060c68e4d3d817a02fcab54d3785060f7c0f84d2f8c061844145459b8d7a15e425881f10b350f7e3018611051107c60ad915303e20f7a696c02102dd34ae6958d2d1c5e063c7254d2d8316063482e4d2b9c2a3ebc0cb8fd69a5355ac0614d278c0a4bc2691c6012d5134866938d211a46378c0cb8ed69a4f349c0c58187031e37aa693cef1031206346f34d23832a545c7084d219c16545c7674d1f8cba347a577c65d15de2be42408a4a9a3f52e4a4c4d1b881a0fba68bc15b2519119631f84649a2706140c48ddc83c3078410146a38c321a8ca21944c968b1af45a280349a23196c1564c7f974212045c84b539e72409c1928ffc85030a04aae4b518cba2d4c2e48b50981330241384bd1877200d222dcbd108b631fa409c1431025343e3548c6c999301446644d0b9eea1492598c65d166a120459846418776000ca0b86409a0f00ec01e80391bc9255e34989569a0736e42ad8dba99ff196c94a4cfd99fa3b4a3a9c0e32b39003e01f87530eba10e4a8f800f24b933f6766865f1db533ee17a83408f4f1e9c3b280ce99f33a447bf81b31e6d33de7d08e91034e3cda57dcfa1033e3cda4a6c94d1d3e3edc0d38f4a93fb27f457d4cf58c0e0944124932499e700eca654cbd845632f2630cc6104e133960728ce48ec70ff43b14cf18ede1d7caa14cef99de429c1fd908499df10141fb909299db33b467780e101b63762677ce0f01aa3a0a676c0dd01ca035c6ed401587f60052674cf791d1206cc7944ce7834e06ac74744d389a64e82672c0d71d5131862e28c608a77050c29d4ce39cfa3c740e08f9e99c3106c28c4cdf8ace40722e0c61b0d42170266ec415076a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c472c4d738c3235ca83cc0c72c4e03221f8cb5d07e141ce316867ca0d71a84b795067a266179a5b6c6592cb12c465b683811621393632c82ae8d4707ac2e486a284a33ec471881731f0d084e12882129563393482f81911e151bae22d96228b830ddc1bd8ab08b431a843754483859a316a1ebcc4b22f64d62196c61b0d4217143638c6d0b8221dc43a8837102a1ffc19685a10cc2594c375821b07ae120c0a684b8a0cb305c00b8b809c4f07ec713505d8b760eca590c38506fe2c82574c6bd2d4d0c76b29831d15d1415e8ba8a7aa09f1a6438144cda0b23d0c266906097172e0c23e8b8aa09b1b6c32c86678c3a199a326c3db0c9940fe0f590f2a07719541659530a063494438b86290d5d209e5ce82708e3b1a9c41391cb0b0a576c38e502f8db61ac4a175027a9a634e2803c6552c013ff677a8fb102e23e1a15dc227057517861e785e09f9f472c3fc4f9f9c623f3c82f4ddb8e8e21ec3fc45e79bb63e7c82f430f8bce0c3a3d3c5170a2a25a204ed2732732030c04e85268097012c3d34ff38d820c547f8c6990e013fae02f91dc9fcf3f942924dbb9b76405260ec53118393f96302860b084658827f1cf71036e3c7a7ecce7f03763dc27ebc03b259623527eac21d044e3fea454c8a920653f466e880d51d113f3616897029f8f103ca838b00840b37ac182820486130f7c184828283fb08dc0fe4f05810e01fc25249fd93fa3f32736cfc71d3a06d47364b4d985e09249f948a99c8a4074782905511523e424fec9fd16993f364fe8fd28ce708e46f540b7844e02da149d1a90ce60a4a7e3c1b91d3922a646a935511513e26302860b0cf53a7674e8f8903663d22743c6311d0d3eceaa9802d2a893b1630d93229d7b03ec33a89cc98af1be4379869c986b181c306867a969b3f6c2ae8fca922b41d40d48f6c80d301840348555122901a6034895f00d215540b6816b2bde30d401a4aa9969a2aa47e34c3585d6439a57bce9d1e92069c7da406980d23c422acc97f062901a62ac855500d22bda3a9c2270ea52bde290927318ae3e2c6239061214a2b4459a8379167901a60b185550ab21484305806918ae30d42908c4724e657bc75e8af704e1315e36084bf0212261a623c82b18ae15346234ebd8c16181479a9417293a4e1a57bcfc315ee3f0c75e8ec480d3148493980689cd7220c3ff888524365d4257ac5c9122d2aa65a68385070e2aa2567cfcd15ea0e1c1bf8ace95eb2bd41bd8bea9afb39ac6be8fb29bf71a9c9944d519aa237ec6a8837f070a2c92034c2d100d13f3e0c68fb09f9b2a0cac089fa95572aac5f6839116e53f1e509838313f52d3657a8a8307022d3257bcaf717d93af61c78ebc9f873f1c7e1838324253f1e5a68b2506fa2aa27e1caf506ea2faa75ec6c51d79236e35482db11b53f0613d8e0888ab03d422a95b89f7f280c27e89f89f7b315418a4fb9868a022a7d7d1eb2d153eae5238a1d06ea28127d4ca4315360df45004ed195de3b427d3c391071e2882621cc430316063c7264f9f9bb63f640c38f0a9f335d8c53a4f5d93e60e344f8435d86ba2a6a665cccb1eb93e5e30d861f14093e3655188e9140d3e2e211849c9f070ddc5eb4f6f960e2cbc1bf8b6c99fb06540c78cfc9ed74ba450c8a9b06f2290a020c0412dfd3d9e041943a9d9b30347664f5da602143a665c3910a1d11a66658fc91fae158c7e841e983d211a265ec14d19793d4e129839322cd3d4635a869916053d3e5838a1e9cfb18a473e421384260ab27a3c67507592a9e1c38aa69e7f0df470d4f2f86fa0e0c5054c358c5a1af4b5b8109097d15662aa855897132f2c5c48c3498f7291c63d8a9e9e471a849a349e38c0e0ab2034c6330c16109c9d98d270e4e278c03f95af2a2212ec25e86910d8201a409245578aae3c8a78bcf171e5d3ce66068c749e3b14b460c48e591ca40fa2acc5591e393cd635984ba869743948e58c3e86930d2c1a44f2fa0ae3eac2b4904e9e473cbc791855f0ac24252797cfcd1faa15747e2455b93221bfa2abc5570ab5126624d849901153c9604391269e2f3c5c2b285672099092e12580349e4742742b490a89e3b3f64856855f21653c462aa8522993b0424b5b48e5993a3f4c2b18fca8ab73c8c4728fce8ab33c4478e45578aae156c2ac8fc29e4715942b390969e3b3f6c2b290ae9e2f3ea42b18fa69e23155c2ad8fd297432e845f54ef997ae11ec5e54ef18c0a182c33e4eef99ae5642453c8a706013b6e7868e4f030a3f6a6a9cd531e49229e52188a7145d05e67cb8e4f02f23c32689cd131d093b5e18d9709222931a69d6867c97c731a45f18017173531eeb948aa297432e8463d4ed195f229525cecc7517ce005c5ce4ecf9452005c51e4ecd986611ec6284e9b800610e42198cb8912303bc4484b4f8caa5b5a57bcc7b169e3a6c57b4ec597d62b3cb528bce9d7b1cbc44090e523963af476288e7187e2aa2762cb4d28422bd275ed6f517d53ae620d84170cf53a6e350862905b6090c46d4e6b9cd606a40d38e9a9cd73d1c0d68e6a9d67106c20b867e8803000c20083f51b653ac636286a52baa0cd497b4ba1802e2e82756c7472b0d3aae29792fa9d4b189c295847b0e893a3e1dd92209d0f4f0433d43498692022a3bcc7792e0239f631086ae9cf700acb6f42b78c4a0ada730cf750525357e0298d5e9847) (ReplayFast.packedGroup 6 0x42a697e8c989fa3424c04c8c990d8214740b79631214e008c1748d65097e27a40b08fd0a127424c12849a984e226a42df89aaa1271474588508fa3e6520c3575081a46e19f283fc6090c0641fc33c407580ea01cc98a507fae3219f283cd3ed01425a4a5a7c05f169d41ce329845c9ffb4b1425f4fe7a87211727f2d30d0f793f56aeb93bf27a119c6350907e8cd719ac3384fd1a2961462169c2d309313e7e09f81491e513e563299072993b18b431893a7293a19fa1f7d5b707de103c61a46078c1a181c64e4d13a72a33a264cc0c91f2922a67ea8c988193147445480c91a264b340af963b2382439a454cf9f1a264e5445483a724822532454cd1301924e541b288a909da44dc899947d175e1474043808500fe1db49cc818f127612942f988e5250a09c27cfc0c91a2614747cf891d05a2179c88e83ac9f3f56a4b8f957082e733146a581731a613e568cc80c89c0f348c1418d2722de08026f7c62d2901344e0648d1323313766a518ca91a7206446754db5a91e4d6a6cdc18100c1344e28e8d129ad703e48944d139bde2c466218f9e89432c4470384a0985f344c6b58dd8966b40146da8f4a8e4b23fc6cd40c98e4a2cd46179079019217741284b35985e1c9489b947d2c76429cb18851d010e2cd42e08f9e9f0712b47f38d58966b522459a4da9a3d65872392c0c91b5221c407b89330e4a4e541cf8e4a9b531c946178b491f0530be16080c88e4b032439282c12b51253e82f90590ac64152438c8a90ee33ff46d4908f1db911167f287bc819311143b89001019244cc8f58fd081931dc422288a92e2a21c48f580c890e31114617971511521dc40bb851b049242049e4887121fa18f40618285005608dc4a7487190e242047ca8ffca103092431996f12bc130be043808906a12cfe59f8e7e915314742f34771888a4b74128844522661c9628e8ab08cbf114c24e4445888a0e5c1d244b79b4e065c6c7445d8cfe4f5433e44458e4a2d243928445075a46f497381cf096e14f41d2817d0712146c3b888a901e224cc988865f27ca17c463b85a7185e4a7c22e9368985f17c463b85a7185e17ca32fd0bf1b222afc0bd865e915342044548f959aa231fe7ca92e88ee305f42948479279242047b78d510ee24ba263bcc770aa91c9622283ad096e147473d90a901e255ccb5e931118fe1c948de92e7114608042f99093217214bc85f8d91032a4924b468b68a17f0c04974968ca173417c6c792e898ff42a41d680f12622026425b87a0888b0eb463f90b9088a42fc9b486312d7142fe63f90b9075a11148034fe7a3f63f9a222d1bd088a149485ec453274542e6a2e95cb18fe12dc7c150b79e4a48da63fc3ad215212dc4d6811101e24c44b5e9573237a4b9c49d90b518fe57fa85ac0990f4130de318966297132e2461b50a98a3a12dc5584c7f8cfe19442f744b7a15a12da59ac6b9243e4aa225bc3ad02ae48dc5a490b5215212dc1d2838921323b1c59a8ad118121b143528377002e0b6cae38c7e896f15541d68157024a042c77b806f246e46f497386811de2149425b93270bde18b4b5c50b5a3d642b6b1d83aca153429c49184ed215254a467450ab898a1552854d0a723d541e68f59078a14f04244d645dd81ee3bda128c5dd04a1427689e83eaa00303c4b7747378dc21cdcb434fd1a52600a47e84ee980524a4c7744fd1ae2a030a7bcc2ab23891e76a808cdd0f39209e4fe88269e1712cc6bf465fa0aa404c32f906299ab342c66a4efd807600fc77e4e07a05a0c947ff45dd9c0e17747bc4e0782ea062c7034eed9dda40aa6f7d63b15632ac47e88197032a37ba0bec17d1e16060c0ca8eca9fa338c40c98ef482fb3e1c77a817d20bd3bb67d181871dd92d4ead28ce6863f0c7c5a98f3d064640026d4cda902f63de2673c59919ce385c0c88edc9ba337447e88e16a1334154722817f1f21424e1388d512d19423e0ba8eca9f2b12045904f0b9e163e540bd905e962304fc58841899dce3e840c490209fcb14746904fc780fe02727c1c5c121013ce630392349e5b157480f4f0981e63c2278fc4f5081212ea18fcb5306420c7c7964f0984ee588268bc4df1a2d392678481911c91375e1d883f526f20f826b5c18d0312375a4f0c0f513c1214621a8d6a89e713c427986e310a13ba60ee914e9dbf13c427986e307d52d0e3078fe496432c847c18b429dab1a442794d3d88c2250c69e4b1186421282553cfc70b5a1e4a2e0c5c116222a9a769c087024906160c28f1e9d7705140a48ed48a27456c8bf45118a2614440454df586ee0e0455a41859d7606146fa4c8999123b7c1798ee89d9b123c3d24ec79d9a3ce2739ce7302ea061c7634e739ee605ec76942e3ae660b8a72bc40309712cfe72b81711ce52cd659f8b3496872c845a14b3f96622cfa5adcb5b060142362088e1484ef03cc13b845ca10342047c3508382ae4a32612d433047218dc61250819b8a3bd278ec6552c1531fe63f8bb4987714bc78e4b7f89022dfa494c54112525aba4d2c9a5180a122461d49a589024d82123c24713493d6e84184cf1eb527b627e89eca0ff1714b799187198d41f627e92aa96bf11ec5af507b8a5e0f5a1f8cd1b07e12cb635289ec80ef1b143508076954f0dfc55345c1962217045964b1187020ddc1c28ad8956713e438248e9962223a41c28ab29cb3)) (q (ReplayFast.packedGroup 6 0x118a159c0bb030209ce28e82b2823b09cc06380bb0d36160c08e8315176253b4231411d818e09cc0ee80fb81f604722c1c69319260b446584273818e09cc05d818084e7006c34d85790afe32646ec9377063105ce00d8003077615e46ca91f31515047620b89788177031c00d9711237a15ec2bc80c70036180c349872101765cc42f486110d36528428e837105a204740b98272823b14d4b0e40c78e9a160c0638157246e22542c180c7095a180c3048679003653641808d95298e248c08e48958b06031c00d81570c1215e4301857b210217a2445c95313fe0df454a40c78b0612b430886030e4e21741d694c7050a031c649811c818f184430182850c1219e42bc94d92942318c6398af1070e031a393c01b0af215ec2f4907f0759160e0ee872702be182430185831d72222c91b867a9117006c97393148b070774393815f003615e42bd85e9112a080c96683de84071a6c2bc857f0b06080a393c88b0e4d225600d86110d36180c18c82851932526c6c08da31ac24dd413289ee8e4f217428e87269117077400d85790af6106ca8a83ac90bb006c30486030cf252ea418d4c70af9183e00d86090af2180c2bd867d0bd1160e5dd83148567352c6d281751a61060600d86090c065d7a00dc83100364cf42c180030776359c159806f004206043078d29117622c4455847b1d3636e22c1c831056612b40c0869b0af2160c58188a52d0120c634986970e06160e1598071004606041a391e5113a049422942b38566006c99e96ad00360acc07c8583082e224a2c1c01b02ba0acc07c888b21910ace159801b0d2e1a4c2c18831047a1c02418c2b30036160c0af86970c12180c34987010cfa50a40ed458380360e8437e86090c0619dc0c08003077615e4a6c8a89068e47948f942b38d261a5c38186970d261bfc00d899301065bba063c0031aaa160c6d1401b818e15e42bf82b30d36006c18993770c222d9c71993968037006c0388023024a031ca6d82b300360604b40401b8036145c06386970d260acc380801b0836259a2becd2f08c50ace063801b02c21a5c34985151abe0aca231c0030af236946ea8cc515ce358a159c0c70c12184491e839b0565114e6d28d0105f2358a063c3ad068e006c0b0846300060eec0638d6718f203d430186970c2247941428d8512ae031e1d686110c06118c06384530512006c37e857c905747cc544446388c6006c34b86930e02031c20b86030c1219e43088cb5051215f65dd811c818f006c286857b0afa006c56984630d2e1a4c063870088c7268400d421980060fd41fe8daa83db22548fd411d8c22180c1438003077615e484740c780361bf430486030cee06042bd94d9152248f46ba401bad5a07740ac8c9723f607740ac80c7240248f4a6386970d261bfc05d818103da04742bc857b2532180c3908d2f0c221a6c1b8889b068e006c27680ef10610476001803f1b3e34944158cb31aaa35e46b483ff04ce013c08e41eda9ae00a41a39292818f0774063891f0af615fca4994c30212531c0c0885d19da528469780030776183c3018463030215e42bf857d149e29ec45d89fb1aae366401a81ed04da02346548cbb0296086242ec89510ba350445d40c78302031ca5086110d360dc430186930e420774a638d2f04e7000c1dd860f0c06118c5278acf1b31031e0ee94a123f61a5c34986ff018e16eca6381590302184434d85790af614a43a68a8314f622ec53e86a70ab629fc322837113461844301828504e52eee00183bb0c0615fc11b9324843308640c086e7000600fc3a791bb241236dca9c8cba905734e40a58d9e818f182430180f3018d086600183fd07fe36da0c0c2190302057c91b82190302057c99c86090c0619f40c082190d2e15e42bd869325ce4c4495c80eb0e020e7494a4181843220ac6518219105612b45dd869b0302316c4788d92977746846a74181843220ac0c080f5296a3e0a2b9c74f0f2e0f020c0c2190d2e1a4c2b9870110562eec1a38180977720ac34b86930ae61c041a38bba90570864286882b0c1249d43fdc7fb092920ae393851d12ad15ce10c86090ae649d424a850d0ff720ac6e94573843215cc3fd8ca3895a2c420c0c4ad03011fee5dd821900060eec30784ad0242359c3fd85249777086430794b5095a14922b9cca30432255c28b85350432106c34b86090c061a4ca6495290ae619f4a149399018600a4a82883084331a5c349870319d61a5c349870303ba08641a3913290bb14740304219ad5a05cc10c91fa84e72b3c6d2421983ba056434b86930dfe3474a50874d298e000c01f86090c221a6c301923d068e13b49498ee900c6008c1b8885d1aa203cca4382cd1a72367c6868d551ad22eec1f994dd043209ca68ec45301ea53244454ceb99d6020c03780f913264322675c6970d265bbc381496792ce2d9a651cdb50a3a328a42ec6090c22180c33e942910b91c9e81394d31a3a05ec67540c78cfa50a2060c10d1359009684980250ca6030407987270c624afa060c025072e0ea2012c0251fa2424c1688da8804b32642aa9093004a3f447d780c101024e5432a91eb018e00ac12a82ad042a0eb42d287709f5f146caf0490181ea114c39340259fa2424c01282d11f5d009664c8fd102ee048484990b9004a3ebc31992571202578285cc65501ea43bc3934fd19fa2) (q (ReplayFast.packedGroup 6 0x23060018d7e840b000c10248bd8006315a149c003052522ee001945488ab000c22a48b780065ada458c0031cc922ae0018c68914b000cb10489d80064fc2140c003050107c600181f09137000cb3a4895800644d2062c003018922460018c808147000c05142a380060a8a431c00317451126001844882a7000c0a944478006111a42ec00324ed20c600197129057000c44847fb80065a1a3e1c0032ca91e9600191c48f2b000cb3d47538006566a3a6c003225d1c9e00196708e4b000c896472180065782153c003054d1bde001946e8dd7000ca8e46c780061e52182c00306091a7600194748d37000c9a2469780064fba349c003265d1a3600186f6895f000c257467b8006237a325c00322951856001913a8c23000c431436780060d9a307c0030c291826001869c8c07186c4da458386fe384a2bfd30d0f3911fe23f915487c30ec41f0457d8c8e192c648457b8c36189c52a45799446005c52b45618d8a1b4451844cb8e561a0cb79449586fe0e1c56b448d8caa22f223ec4270a4d06160e1818488c70dfc34686830d125ad2229c39128e110e63de9529167d10ce79789f306f227ba200ca3b06f228421efc62d0cf50dce600837b161d0c765c38017178d0ace09691b11e4d0a1e35096f310ea1ffc38586450b8a0c74497427fa36225341b9927882b3000c0ac927d18ad09ce001946f251903b600180ed1cc108ee97e8fa684331724af2421384521e92101cfe3034a06ac78941ed883e11f432641e18e7a5c5c5a541dd8d8a5c9a0ebc5510a9e29720c0cc71149105ce323864f14c9047634a904e81f709fcb0e40f386f2236a063c1631cd9030eb82890481770cc466a407985c2497a03ac14d1d7501ce32c821280c707844e2406181b6251a02bc2ab122501260a48752807f14ac246401b8c5201e2007c38f0f85000e063800f267a000a007c01b001e52c200dc0bb191a003c07d801b0af215ec6ea949b19ae14bc375400f818e000c1019310800f3b3c13840038176006c00183bb0af215ec2bf800700e6015c02c8075001e350c69a8d471356270c69d81ff29f623644ed400f800e006c2bc857b007e003c46088c90b7e230a007c00700ae006c03a8003077602ec0308d9d098a003c01f857b0af226a40248c79047610ac0318059031e075c392404980de016402b8021000615ec0b980c30a5a10e46568cb70b3e230a01fc00700aa018c00d807500b2015c05d8003077634646d9813d007e10ac63c823b11fd00fe003801b017601846ce84c5001e01d403780210006030c660937f087222aa007c01b00ea0164200805500c6015c02480bb000600fc68a8d711b5e373409e821f0762167c71e8740800f02ec00183bb000e31e400780bb12ad001e05d80fb000e255c001800f01e632a421c9211030103ce05d80fb000e255c007800326fe060421c8cc4800f001c6ea400f817607b2003c00704065b42003c0c701f6001c6a380c703ba08e42bc801b0af6106ca8a800301f634fc21997310176184434d860301e634cc14389f50626366a003c0bb0006001c4838dbd0866159c527400783ba08e410b8579003615ec20d95150bd2197405d895702b6080c5809731000e000c079811d0ace340c6b68d8d197235140278149031a0864007411d8c22180c1438e9b000e000c01f8965149e2b7c0c68d77197205241fe918f023903ce00d857b0af203cc2f441dd80365b220c0ca530036295a0b9c01b0af215ec4ba896d0b7e25aa08ec433092d03ce05d91fb00060eec6b386092d164e6407982032b5d03ee05d8dce818f018405dc0bb00e223dc29b80bb018e006c03a805900ae015434b85790af62ecc6ce84cb133e26644cd899d0b7e53dc69a40c784e602ec294801b0af215ec46888c91182230c06386a125661b1c2df84f92501031e6cb801b00ea016402a85790af622dc46488c1118616fc61540bb81f6031c2ee818102e6031c05d801b023a0acc41881dc823b1824301811c83bb36542318270830305cc07d80bb00365c44207869709de182439a87fa81f714dc07d4173895a031a07dc0c701f6055c91b8173017606020b9c0c701f6080c77b40fb8e4e031c05d801b0c12180c33c8d4b095a374c6ea8dc90abe335a063c1dd018e03ec0b983a10ac1031e0b985790afe4ddc15981dd0c12180c33b80c683bb03ec0b9801b237a5c420c0c6030c1219ec00d85790af6536442e83011ba637546d28c9506fe2a620b9c0bb02e6006c34b86090c061cd433c84951ba637542a48cd682e703ec00d860f25ce463207dc17308a637641ef818103ba03ec2b0cbb10af9118e6e98d4b0abe3722229c0bb02e60f7c304860308a6324c08ec6770239114e05d817305660b4408e43df80365cc40ee42b381ea0aca101c01b2cb505ce05d86090c061a4c0b984530cf2031c1018cb107bd114e00d85790af617a4b8c8f46856702ec04e41738c12180c33e811d80363bbc6e98dc10ac2352a063cdd50036000c1dd869b0af215ec8f9831908a62d5205dc0c70566536c00d8c99023a0e8405d81730bba53c2159c0c7023a0e8434d85dd062905cea6d8003077615e48f98a14823b09cc063811d095a02ec1598173272e12b40b985790afe4ddc00d8e631b2a572c18042b384e602ec15980c7023a531c23194c70036000c1dd85791cc60b4441544639926) (ReplayFast.packedGroup 6 0x55fc7bf90230376322c7484205874a4054809957f1efe05440999367021e0db410286090e6e054c2738aab1e5a408a102d01506aa4c34773817b0415068e748846f08da408cab384e916c506361418d231a4e2d320c4c0d5007248cc5f741438f160cec5f4413d84561efa044c089042e0fa41d78ca081a3064c9cf95608173408c0e081b71d2255f47bf40b39c36281a04ad5bb0c11024e0e780d11e6e2bec67b81ab2046024c9ca8e23031a0812049c1cf01a22bec67b81891e6e06ac81195b3203a050c04f89c5009a378c09e8d871b060a048108cdf22aa068c0ec821f1c461e243c6843724121f8c05c80b30926125c30f80950126593c32496028503034479b81cf15f606ac28e9022843f087c1528ffa834703440e7939519ed062601c93951c45050e20183f707fa407c80c901709ba447a068c0d1204606947bf810d239e073c1d640d1839e034498681890a3a18d2068c143203e068c7bf80d10aca081628e902081a3050c80f8569098a13a480c930d1dce00ec10283f900a204f406884b8840b037406b89ab1c4503460a1856909d6068c7bf930d01a2085c409900f115208ac4ac90250b1e04cc38180870b52482c15088950c0a1634102964505025a7a409c0d1239d068e0a1856909d2406426280d10342068c7489015239e27344e1901f07f201444ee81d51025277680f83f913b7040ca8149cd854a22a22b4c13901a304347bf81a11d22073c08386351dce03fc0148143203e034403f80ef203a15a42018137098a540a0a1c8cd0285271606980d08287055481181a5234e3dfa09ec13d02863cdc4e1d30d1dcd26ae9ca8e90935304049d582f72c5d268e29a96bc934319648ab499f9d1a0c8c73749898c16146c93a49618dbe16e22e0c12d123d10ce2e08432925f1a5c8b548f98e121b646208bc491b34c3467442779f3a402c0d789791d1903ee46c827701f5227647c889c84c30e0c130457f8d2e13462bf91cf2cad131e26884c71ec9132684584c91ead245e620931290671b7430447a58d421b14b3e46459ea65ae42fad1a90f490e065268c0f070230ec60c864516660e142fa8add125e21bc863910310662efc48b8c1b2baa2e0248bc381183229346078c3b072a444c60b8c9928e61cf460a8c130ce23012419c2db04865d0a2fac3811832293459983850bea306c4198bbf16662934607838118323aac437910311c62e02419ca4d181e0e0461d8c19049a460c60a87f910f230144d287490dab151c8b245f5870230645268c0f0bea3aac43790c7267e2e02322ca4d181e0e0461d8c190daa2b743228c1b0bea21245df92a7059e0e245c08c110da218846fd4645949a303c1c08c3b183219145c092c7177e0dfcae48c6e8c8b0e043228c188dab293460783811876306497e8bbf1092306c5c0937d0c8b1a843538c171822191498945f58a92303a1c0c38121aa2b721c0d45d182a4a2460b8c0f0daa306c30f8381184230442fa87558b921b14b6382e50712245c3aa43818daa306c9448c0f149a2ccc64c83810a92418236ac6d528ba305236aca4d25c62efc9448c170d7231f456e837b181e1974620926d1932308460885c920c63d9cb2289cd03b646aa35dc549071e0de402188e710de220486d45f58bea2efa322c9610b2a310460a45f597024194368838d05c24a2460c8a4d06fe30ec19cc5f516324e2a13fc6dd0cf507b695181ed0aa6499a0f6c1ed14c64a240f68a9328ba2a446208a7114fa120427e871921362a1cae2849c83db51740f68a2f24b207b4512827f0c3e191419c899f048607b42bb870f144e5cbc41990cd083e5224511433983da0ce213fc1ed21aa27c20f6d45d25121b5413f911124da4964348853d18fa280450189f90b8a52244fa81ed13ed09fe4cf9111072e4964348827f28ba4a2435d923f14aa295c527849d15de310427e93368d7748fc526427fa2221a4492c8397133e090ca2e9289131229cc6208537169212fc35d963b04fd2626a2e899f0e1e49b492c89a1085644443488397134614dc1f88a65093a2be41c5898893475174387926d24b22684215853d2512310424489dd14ce127427e909a934314f453f8a6d13ba297a4cfd2e312a64b8c51092e3291228dc51e92e328ba290c1058c7d13e6187c9448a450b8a19142448661109e21543ff874924da4964bae853d1476282cb9f85290d75166e943859b114512560ed8ce883e70b9c0f94373892a0dca483c347120d0bf635490d307060bf238bc6290e2d26760ee8a790d922a82127c883267d092e127824a886710cc7d5444d889a3b6472a81bb1d8511362268e5b03423b22226c1af034a394a221c44d0886183a4cdc6a128b5266679c82ac932708c4b0a4979874e0a6c1d64975a72a37e24b6d0751f6e06ac7a5496b8c4e188461349678e2217042194225844a3fb24b2c8b10cf91856319861492af401c4a3c721235245a20f9c1f3062524be56e93071665247e365934a8af315e451b46d396a61dc2101c2031f091936369864c922758c423e490785a20eb2482c029239d240620f9195285523fe8638453164e289a0c2c623030a3b6a001c0031ef123de00189008cd3000c334466b800619aa46fc00313c1181e0018606804b000c01248db8006309213bc00304ed23660018f0891a3000c78548c98006345a461c0032105)))) (q (q (ReplayFast.packedGroup 6 0x1fac5ee82cb001504e6a4892eb027204dc25f84bd0062021c96c4a1b927a1e3c5f98bfd0c5a500241ac8350bd5277697988790e9221d43ff86a10a5610ac36484fd0dde0cc44ee49e18a7e48b24eec5430ada15ac0e78c6515a1273605291ea938f326493349c58a925b0a4e1cc2f038a23724d5c17b1f5902f605e842c93332d441084991871e23aa4c6cfcd08325802145c0ab0515261679c897321a1260e3d9878093030b042ff9395031925fe1298393058243749ca85fe89e34c3427847e38dba1f8c30b48eda3d605b4476802092fb1b04735435985c20d6212cc2590d2525ee29a84230b2a23bc78285e08fc71acc3848159004d008601087e2892f008424b47a180421e823aac0210ea906260108188811f0084047413d804204f2125c02104951566010855892e7008461c4511804214424b8c0211a79120e01084828f4f00843d345e1804217822adc0210ab50d26010834880d3008403448538042214a4b7c0211ac925a60108de692bf00845a2495d80422f424acc021138d095e0108256814f008405349438042553a11ec021047924be010899091c300844c6468180421a022cac0210b292356010898490af008442b48938042260a401c02113011fee010897e8cf300844be4677804225ea2f7c0212a1112660108972885b00844b84425804225ba1e3c02112d10b3601082cc85ab00844af42d38042257212cc021128500d601080348117008404542398042224a08fc2d305ca1b043fd80210ca618c433c867d083226f41ca8b4126ae200c9e295b3023e54541e38256823f008420c82e50c620c5418982392a9a12642f792c91382047c0fb803508aa1d4c12c842485a70e5c329880326ae2d049268021014a4a9ca4382e50c62274c16a88d5068a0b4c33b88e10859235617283151dee0e9a460c52f0e891b4e36985e691730e4c0b748a9837e3c62264c6530c1d131e3238e00892b18646144071a1fe1caa037c4c70991015632a899880231dd43ac8011025d014e1c796c080470924142828b053a03ea010c8a9072601c403780230042014c02a816f092922a6038806f03b6014c02a894c908b3f946964663998e22e4331457f8aa649cc370850d0d6619ec2bf8ae0905342543b08f352922447c7ad4813a78612fc25e84ef0d7a10223f1c1111b9605ba3e8d67720c11efe2eb9636892f125c96447a18d8225ec304478d84860df46ed83588f17007434d47678ca61c923b1cf5f099e42123aac0692c761d8239bc52b24c61c7e43b886f10f21fcc86386978e924b0229bcaa506fa2c6a108c5370d2e2da410890c28a6f1a5c29b8b688d2f286c138869716563264936884916d51a5e8f88b69143609c42978c990422479c5b5854922da42cc40d91650c8a0c042448535167118d61c985fe8c57196cb2f44f189e23b54b9b84ba8c3f05240718b608ad3150c8e941759f22415484c817526d23f2a24bc3c90495124e0758ef688db3ac4180444d918248c2095d28903da2a1400392892912293c35c8c7d13f618ac0f68a8504e251748878a2914fe29ec0958755142510e61c88a2888431f84986844c86773ddc7c2818703163b24702930d272a1f82101c2031ee23e14986833a87c74b3c9b386e10d2d0b8e8a282e286ab24bc27392ea867706bc21c42058a1a31020dac5531881068e889940d05964e349368c99004a1b7c1a18345237a48dc83941958b7613e4b7341898b2a44c209ec6bd006a0f246f7412ba512501c13840b982a2024e986813305d20c52047c3a528f63ee202ccc850231004e9ca82508017024c7d081a31e6e002c67c8f7f036a40541ce900f027e03ac02691bd1dee4c449ca882b20263b9c80f8e23203a37cc20189cd1fad002e0498fa103463cdc05c80931f42002cabe8e908017147481080931f42404c0058195032e3b9c4918e2280171474810800b2032024c7d080131dce248caec8e23203a0fdc21b97690e3e1d742b187d7203e300c102401381263e840d18f37037e445c807813f0a3a4084009800b2032045408c876f00b25af404780f1262210ac80e901f0ac60182047c099267a1e8202cc75f0076024c7d081a31e6e04fc711808f01aa557c635951f027a10ac12d8135202e10848124013801640640498fa103463cdc009810102563b9c4918ef72bb2388c075901d1d2211b4a9a87d10ece033a005c0931f42068c79b957d1d22147481080590016004c0808ee7124657648098e23203a06240cb8763202d01660498fa103463cdcabe8e91037e405402c90210676388c07889232d7a02641ce931125ce3b9c807901f2026065417a87a1130a40742b18a12867740840498fa103463cdcabe8e91037e023c06a91172026403c0cb813f06763b9c77b95d92c764074360843717de1d740c4901707fa56ac3b18959075e12ec27181f0831300e40498fa103463cdc02681bf222e403c09f901d01aa40845f7875d108a409425883b5203e06249e988a886774084809819701263e840d18f3702760464068876f203a1d7c07c840b2b46557a150c0291da50a060e78c5a843f169c9e242058962405a0d1c151034648dc80e41a3aafe3dfc9868ee702a2073c80982051052403c0a288d50ed21f740999367005e131410f84e909c2406480f805107f24b9c0ed91bd01a603ac0d18fd707c6552c454421f82a2) (q (ReplayFast.packedGroup 6 0x1acc324861d102a2de433044cb87c2045c20f864905ee132c2a59197189a22143f9881508e6180c1e985bb0ae62db453e45738c3a152c36784c7232e221440a86030452107c32487f308ea036423983d500a246544d38881239614ac038877d11fa13fc2b944cb91fe0f843598117083e0bdc21586670a521544324863d10ee2214265463d8dba19243f9881508e6180c1e985bb0c790f8632682f7022e47c4171842b0cba12741f087611e6a1a5c3338a77223e52443b1466784fe1b743b086b30ccd1a5e17b811723e20b8c215865d093a0f843268761154601942a286b3212e42ac53b86dd04fe199e9868f1f105220bc817464d85ee045c8f882e307c22a8c03285450a1a29dcb578c4d110a2a5436d86670c16155429043e18a522a8c03285451196233c373841f0c92187434b94250cca16ec1148a330da246bc1c88071110a4dcc20387f303aa074c239935107a631345b68a9485c70f84102811705ee10ac32e878f093a1acc36c8bc50dfe451485285bb0c9a0564171464d883e193429f8a528f1f14f41f082050d661b6408b841f0c920bdc30e842b0cba12742a986ff0b76591c42591b908ea032c36c86b30dfe2f140ac889d0ec214746d8464d94da29f42a6864c87c30f8446388c523e22a7c456853d022e107c32482f70c3a154c53a878f0fde1fcc8dc87e92396207c42586610cca09c4295856b0ade1c6c21f894509fe13ec13482128f1f196c29e841f0c9211cc23a83d307b62a4c36f86670b721ed440f8877040e28c436b82710a56498c096856f0d1206b419743e1915a47c408b82f707c214f420f92a3152a1e3c2a98a7687c314f408b841f0c920bdc30e86a11166252429592f3245a19c443b8501232a1fcc40a843b08e625dc1f087df078122ce17b81170d42196c29e91f1083e154c6208a6d0f1e29f436f86670f6a219c43b90cb24c214a4459911f0976307c36083991aa122ce36f865b0cae16e42dd820714525d744168a13115f4bf451e48ada4de10ac32e849d022e107c17b8c41115a45144578a5314d922be2a6878f212e13f453e48ad8856197424e811705ee29d4138853f214920a6ba084ba8c7b5b9c268c4ef02a613d208bc4d114d2045c37388291c861344534863d13ee4bf4507910f144a501c530463d89a229a4215863d13d520a626881ed14d11ea627e906889a3134453382f714be4bcc29588790e9220a429e973f0f5120a62688a6705ee297c2958c8314c620a48a28a6a905313445338a5f25e621bc86389c48aff4acc53044d18afe29ac41482f70856197424e8a5f09a229742a090a489a310ac414850d04fe2b8408784d08aff15fc52e882905ee10ac32e849d14be150c8524829915a297c295842b0cba12743d484c518821b6417b86b3105214744dc889d19a605746458db0915b42ac3d4c53d115e22b452e855314be29ac40d90c72baa289217bc42b15dd045e9448a6680cb04ac541400d809a088c17b8bfb022e01943b7800d2c2115c66ff8ddf034e385a200ca5b129229aa168c01f05a2194cb008397128d0b461688a0304e228c4314840110de440c97c4401a4a21c6c545852b0312295a168c6a105a2432c38b9031031227d2168c86f22060b4451492f913f50b4643c874910ea1ffc35086c909fa446c37785bb06620b2c9368c650cfe14f42b8401f9476007c53c88b514ee29c45398a27116629d4350840105a250f44fc42d194da29d451386531f9a16ec1688a112eba0cd443091cb0f524bcc9288937070240fc53742d18ca63f342dd960105a229d451386cb0d4246d45378add24a20eb4afc8874880329c4539801f14f222cc32988b514ee28ec200837d0d8227e43198fcd05a22634b0091b515ba0eb41d483452a2a0a8c09b86df113633a256ec97327192b5e98880f92c012b4e359889a94e329b445a8a771166007c53c8a3b072e297432d8a7515ae19c4569966b14e12b5e32d8a750d4214ac1c0874d226227e4537837d0e2e461c4bb4ad394ea1a8433896f314e221dc36f8667102a0e044bb913114dd22ce00f911314f1007e4598a7714762b4c53786a715ae27e400f8a2695af23fc53982c5049218cc32a96b911be0a22569c8ff14e65b6c2ef8f98916b07b445a48ff94da215642a872911fd25fe1c7801a90ab29dc42a83810e5216ca47fca27116a4a244bf92fd221e29d44fc8a11280e29ba45aca7911675d8c9448a7490ab152445988b511fe206e295807709121874323881b109615ac2b786650cc2101c0a580e304524d4234bc84b10aa431c8dc869694a729cc24085472149293694482108e7f1cfca724a1ba5d64c349e149e185da18224eece4920b5252e78681911c9d1fc6b5d838f1d591e2e24086cd0a8a4fda1efc5df07bd14c63c58a0a8917444c24544a388f617ac251856a891747c43f88531091610ac1cb926d168214f44a98beb17ae3be427e841f14351fc629891f1180114c6298848b17aa2dec36b84c504e214ac29f83971682254c68285eb025a1fc43f786432396136c34392608a6314c424589dd179d14c6245894916e628f429883971682068c4a9828717cd252635084fd13c1122e92c848b0fd747c45f0448b891649645ef448b8d424964888926d17b21b0c29e852b25e621d443c87ff0e92122c0e88a3a8917252c4a4856d0ade140c28084890916) (ReplayFast.packedGroup 6 0x4ae1da959727be551c2d681e5220a183a076c0ed025606ac0d78df7272a399a095caf7272a38d2076cfb51e4238340e093951d0102be149849d08a203b2032ce9d00c7018c0dd81b71ccd018e73a81c11e2901268e783ac808b02bc003825f0d820114032806314fe186c0958049159e07d4437871b0a52592a0fac007015e07d4370825f220638e434d40af80c629fc0038c4104be011451e80650c3601244fd9313015d01260318a7f007e293c31f862b000f097c0228a3d00c629fc0958065150a191c1338a2905c20e3487186d1162e30b44418887159e1ecc3c282c1000e29b4061854f025a50b40e68329039e155406580490fed001e5428a2904ce011451e806314fe191c095884721c6019430d8241071a2c5c567825f110a205440b8a7b1102472c95985290582001c36088330dba0ba401f88e1149e14944d68dc284cf28a40318a7f150a191c12f8045147a019461689fb04ce5bac53d426780c629fc5428045147a438c44091cb110a058c32380650e16494495983570a524a6c9c8425f942601940318a7f008a04ac6a88d0f10de440c51e8a2925de07d60b1806314fe47ac0fa404580c629fc0328a29019a097c97e8a130d5201149258a8484bf265c4fd80cd00c629fc0958529007e293c12f86dd0d6609fc286802713c212ec37b82d7022a4a4c1e78a1315521c143918a7a84bf29b40318a7f007e293c06688ed04be19ec36c8a8484bf265c4fd806314fe019459388812396434c97e8a1284bb1acc4768608825305b401040cda5fa033409489fa83eb00fc527412987262602066ca2904e201940318a7f0256096c97e8a1315520cd4869890b10ea1ffcbae85bb007e0332057c2710d425bf45144063815e28f40318a85025601948899259072e255c56782d0815f4bf40318a85145226fc1388a13066a0b6409586532b862aa4a3086e114da04b403289fb0c521b7c3618691072a4d741298f530596475432295b3040e18b433f832b14f616ec11994ab0e3a1ec2031c063087209c40578a3d03ea284c09496c114bd04a603286a1110622043d587b30ffe472c86989fb123a28a40f582d9066a247cbae8b2d05fe04a409695cc83eb02bc4574063815e018c51e41178d825a9c0fb8958815f0d4c00386e7071e01940578a6d0a9e1b3c39788851102486c87291cb11ce30fc50989fb136e57d453d40af84e21b7435989e70e12185c408834f0b7629f43e190ea80c728a41c880650caa4bf41658f530c8a40ec1c98a13272a18c43198a7b149e27ec03181ef1fc2386412f80af0c9e297a066d057149d00fe8f882e3007e2a8c1f08117083e0bdc30e8a9f061a28cc36286492d4215441c88885098e506c3fa8393102a0ad454680cb0cc21af4154805f0a264b9201fc1f5007e0f8446388c5022e0bdc2b080cd04e104162788812819b19242a2857327fe206a039c52b258100fe08b81f5007e099c324861d00e6259c145407385ee045c0fa80cd00e6107c324861d05f622143f988150cca0ad421f8475019619644e84073822e07d401f82670c92187450b89ff07060a2a01fc26703ea0b8c1f081170c920bdc03984c500364bf401f40cd8d8a18742e289b51096431cb50403f8d42187444f8e1b007e28844a985c5136a213c42596dd2cfd00fe3248017007e0df451688a10659006e36082f10dc64c9c3cd853118aa006c70d407384ce07d436286a123e20b8c1f08117083e192417b861d08560bec4428883110246543f988150ffe472c4d386030cca4bcc86592610b8a174c2e882b50a525a2c1d9810512820b54039816314de22fc5158551019a0bf2082ce1b04d20974661810480e70b9416a91bf02d61544239847507a6032c03982d3006a257c4ac83b887671b9437b888a85f7045c21f8c4a84cf07d408b82f705f6099a17ec47f2af10bee35087370aa2312c44288151282180c2dd85b114f50a2e21f956c84cf045c0fa86a10e6e19741f082f7085612747678a1314520cd481997152dde4c6a0fad1f105c60f8408b82f708562a84350828b0b76172454786bd076621d43d58267099616c49f18529143e07ac0fa85f91469099e55085bb0b922a3c24b83b310de440c43a87ff0f5621dc8ca861d0c92199435e86a1083e281c51a843d143e3e3419a82d9165a0bf417d84f9022a099c63384be887b4bf497c8a4887671a8421590cb24c214a421e81f5876616c40fa83c91e9e0b540b5816d0069125e42691cb25e62a12145c2e307c22a8435091f1022e107c17b861d2c8e213c42687e92396432c9308529051610f65038f8d25fa5352145c7ff0f9e2a8430e8a350d965d742d08a1f09f21b0425f84bb2ea204841dd8a8f092e10f431c81fb0515132e35086490c3a5bcc43b9195102a10ec4a086610776417454744a38aa2153453c443f8aa2045a1f0c2e323e2045c32482f707c2132c27c850d087e128c536854b232e3134442904d14f9128e2a2852b00e21a0c916443f8c3a2a143178a790a7e128c21f89c9152e0f4c2dd8b6c89970f8417191f1022e0bdc2658a850a8e18bc54286b3087e0f4c31e8a790dba13d498c862f0c3a287c27683ed0982240443b443f883e192430e84730cc61fbc8dc85bb0fd2472c42588fd087e1df438d866507762a3c1348cab140d18f654283d307b62a5c31e88770efa24d4547463d8db6))) (q (ReplayFast.packedGroup 6 0x3d0c0048ef51f620394080813b009a06ec08c876f0ed606a43d187892086076414d82a50016400c10d941f091e0af20ddc009033f4e542cc417d8076539c8f68c990ede55420a3c2fb20bd050e20b81431f0e00147a181b305ed01b67c380091dea01b40be4143a67a0014ad98bae80631064169400980620024aec90548283418c05ad14720050026004814280c30894831405185360a94028800a801300c477b8031016a417cb1d86c105e202440028f430106034c07b80eb01e2002c74c8e31086e0184258904710fe0ff43738347205604fc113800880c311e40028f4320b2253c030904b16ba0fa204ec0f1013902d62568005016a147426640b5806212d482389231c6210d404885350701024601881570286024405a963b0d8212ec91b9055134638c40028f4320b2050482384c503b603ac74c81470a3a41820a3c0d50aba11bc428414382863e1a05ac091208e017426e904b076212cc32584df000a3d0c46481f1060e3fb4815813f044600c40028f43009a57644919055086238c202ec031016a017474c40b5a0c20014b1a40918962024471884c520b200147a18147033e3e1c0d980b51d31067e01c80051e860504018804d2c76576482a85dd01c2395c005814b04420c2c7f641478062576425a894e828700c40028f4303663bdc0758e98816b124c0184091924600c605a80051e863ec40a180910a3a00c2048cfb120be2c44048905f1f6200140a3856720aa105c4158bae828f2c440224145ab66050e0cf8f868207447c82340ff800a2eba05ac005272a2eba048d0590aca0112018c0051e863ec40d59060800b00c47d8800520c259dc0d28f87248225e2018d30d0062024477a93950169019e6e28f868063019c82a800520c2016c74c80db0062071482140318062416477a81470076019c82a8403000a41842ae9367098a0e741cf902b0016089c25c40b59b8a050a048c03126ce131482c806720aa100c00290610aba3bd4abf89db1f0d01b685e8dc480cf03e449940518436400a018c151246e001483092eb09ca412c82a846b07ee55fc02884e7098a45ac986810f1dea00ec048839f0016039c257904700ce1f541ce902b006205140364091a0c23e1c0de904280bb03ac9884005919a0012018d02b043a089c11582230296400c80990631fda02d4823400584be00c40028e3101aa038406f8e9920aa404c8d480af0a4900160fa8004806341640188e31261a097c7c38ef502060174815814d048a0244825805107f2539c11382230296404c7f690471f82160402c409184be3e1c081800501e20174815814d048a05449ca81bb00b6539c10b822b057e418a018c05d205641640a6825f048a3e1c00281510122412c27481bb2ace524401880ff1dea4e6c82a8267086a411c15a814b29cd024602e902b20b205341fc803900a202448f6876f04be3e1c9ce930d1de9024612f8f870122091402e902b000a0544113822b0296404c83180e30932415212fd57f00090916002930d1dea3e1c6e281f581e224ca02ec05d1d3200141ce90430372050eabf8f8681c7326c823405d800a2414b49400581c6515c07191b11f62001446691ab20b2159482f8f8703423a6405783ac800b038ca2b81f52096038c7d880dd05c640ac0a4824520b206ec12f911f1f664e54a48904720aa38c40a1805d0009097e0fa904b048a41640dd8fb101c60374171805b2922050a122c1f5209610340718b632a0907d646680e3292241641fc8fb100a2038c06e82e328ae050e77a814320b1052e815822303e9050e7d8803b029645548158fb1029607640a1853a81c73ec406e82e3098a138427490592096052c02883f9261a3bd401d825f05fa38c407193d7097107d61228fec81c741641fc80511f62052c8d5856520be038c05782ff1d3210ac225955f208e1d743eb81f481c73ec482c91ab20563bd40a5800b01c6089c4ef95b30ede4e747c342ffa0563bd401d90591d7a418cb46822b26a10bf6270905909d2412c7d880dd05c60bf48d58565272a417c74c95a503423e1a17ed05907f23ec40a584c5101d0bee28e8f8684bf13847d8825f235649047c381a1239e3a64014955284bf0b8c0a986c104bd037606e80d71c624e5474c42f790563a62171d30d10e106ee201827b27364152071ce991f6240ac00581a1175e1f447c3810d2a0a416401c805b044e3ec40a480e3234e32bc043807f20960fe40dd924f2356197425242d38282133c823906307f600e402682d320260bdc1e087d90fa61f6c3ee8e3f0b3e171c80182e300d90bde0269063208e133c0a082d3202613e41fd803905ee1f7440585072d1a173c3a080dd07423ec217bc2d320260fec01c8e3f0b3e16fc2e1900326a20b8e14b80d51d310b4e1fd803901be08a43a7874126a21e5c3ee83c10b7e38fa122d02b043a089c11590032026091483142b580a2447c825429985d20c4a122c24510c60ba4090831484fb09f4145c58d107d09ee1fc83ff20960ed482340b584f602d41d0902a84f7041c0848297052a392a05ac23d20b2053419883ff005200c40ef8299046a25bca45820104b609ec41885811c620a2c82a80b508563af205ac3c30fae1d7405a91a91d310a2e7188ef50b1e10d41338f8713961b1a133ccf1273907d61d883f5077d07960b083490a3106ee02883f90c3d) (q (ReplayFast.packedGroup 6 0x1b6408c89b881ff001407f83a1020202e40814101858203fc07183a102020be47f480e52b7e3ffc0178325259e3cea08dc11d0d2a1a6408cc23d0e0104061d0810102073cec1928fff052e06fc74940ff81c60e841cf83210582001417a810101fe249ca42919925be56fcab98aeb1e5609b46ff40ff8742038c00282f502020b2c19080ff24b2444c8888699062a08441c58b2516522c8c620920281ff0b0400280e305ea03fc1d0831502020c8408195731bfe064462a41038742038c00282f502020c841d0839f1b5a0a5c7254101aafe4d9c05c919924b203fe1c8838b165d038e07180f712650396160948a81c70e7c77d8ec1074239c2030c0611e95037681690710dd241da068c695098102d6ab98ddc81430224108408d86da0bb49674089991221aa036c4330009019e71b81911df50186191900480b331ec79f87ac80a300fc2bc403180620dfc1bd8b0a80632b541c38bfc800b001400480dd1f610026002805d001200c474c80db01aa036482a8e31202601445db84bc80a303ec336865e80634e540028e3101c241548de882a800b017482c805100b241542ae9061080600147a180091dea040409d804d0062131426784fd2096018408c811b05e23264036902b0e0e019c05a8e0280db014402e8059235600147a180091dea040409d80610232416482a855d20c204bc4a7406780ba0024198821d044e492408e900320260b04116406180ba41640028f430062133c82584c500b2415420180091dea04ec01d804d0ede47b4030902b13520874113822b1fda400c809906303be16b410f827d21760a3c3074061800a3d0c02680091dea00ec09d805d20b2016482a84030ede47b401884cf2096131402891ab0742002c114821b028100c602e905900a2016482a855d20c2100c8d580311d3200147a180091dea040409d804d00ce01843b487730eea1ff44c78507037e0cdc9b14061800a3d0c02680091dea04ec080805d20b2014402c9055080615748308067235600c474c811902360bc464c86e70a0e202c3ba898f037e0ccc9b1405980620014b368031000a2ebc02880592096102c02e9059000a3d0c0048ef5020204ec02680f91ad6127c318842b00c2131427d911f07d256dc1db9047075e19440448ca1077e183c04587db02ba1dcc815811b044e08ac17892492026418c13a88da80c30164825840b01f2127c21580311d3201740028f4300123bd4080813b00c204640d9876f1f0e1d7caaf90b51c61018602c904b1ad603e402e9059000a3d0c0048ef5020204ec02680d100ce5bbc81582270456404c33a906280b300c474c805d20b200147a180091dea040409d804d07f2133c0e0906100ce03fc07c8061208e016485b842b27a23f543cb82f1101a3264373850680b3017482c80051e86133c1fc80091dea040409d921527ce016421585cf2da2418a033c03b26a21b9c0be403180ba4164028803120c2157c7d8800501ca3d0a030c41100d900c602e905900620fcc201882b20a900c6028805d00c2412c01890552356253c28e8f8701d6017482c80051e86133c0048ef52d264e540468e311b8a038c033888d00db085c0a5815d0115019e0028f4300123bd4080813b0076013420a90630cde404c1d0829b052e052c25090428063017482c80051e864e544158e31082200c2030c05100ba00147a180611f6205148d5406180a2019c07593952afa5a4c7ba8e311f0e0284030840b10550186028805d000a3d0c0048ef5020204ec0269055129e01b44d0860f08ae10242c5859300c2539a036c0051e86002477a813b208e10d4133406780ba01b403391aa80a30024028812b0206050c0cf806780123bd49ca957d00cd01b6ad9840b00d9040e02e9059000a3d0c267904b098a0ffc081414380a204ac262805d000a133407f8e9920b23d0c267904b00123bd409d803b009a050c81589a91fda06cc7c3851d15625af4478842b0016089c88f91bb208e5a3465083af2bbd050e00281431e8504ae02880051e8604ac0dd8e99175e050e0df8142837706ec0a3c0eb2ddd04be800851d00cd04ae02880d100ba41640028f4300123bd409d803b009a12e4815805d20b200147a180091dea04ec282880b101a1dd43b5898f0666575a068c05d20b200147a180091dea040409d840307fe101c1fc827b20aa411c831904b0da625cc81580d1025e1ddc3b5812b24922fd2095d51119a2112c55840d1800a3d0c191812b2005014602880d082870e7482140d180ba41640028f4300123bd4080813b2a06046420183ff080e0fe413d876920aa411c831904b27be1dd4acb898f0256400c1928323208640ac1518973175d014602e9059000a3d0c0048ef5020204ec02684c5099e412c08c876f00a237840814051800a3d0c0048ef5020204ec08c87730ffa017482c84cf20961334262806b0a121b9c0288fb101a240acb468227043a103c8099003076e2a9c147866a81a3085c068906304520e8480940d182ba00147a180091dea040409d8973081e41545f285ef1d3238c40d980d1028d01460e780051e862ebc0d48051208503960db957d1f0d02d619180b480bb01740028f4301ca057c0a18f87036607620a1c0e502be4b34718851d20be00147a180091dea040409d814320aa0344abe8e9883b3322c74c40e5828641540028baf000a) (ReplayFast.packedGroup 6 0x1bc00d877b0e9503ce2d9807f8a6a5a64022811f00de03cc11686b9045e01fc6208a731882092c54d407f8a6a5a64022811f00de03cc898822d0d3e1ae4117824523d607940b6807e8497434c43a87ff060213f4596850e848b0eec1e5911f2562091443b824b21b2209441190d314ee2a545348a9f2e5e2a6a125ca6f15162984544907d150d09161dd921b106e43641228a6e80ff47ac21193cb00fe3c14ab541e5845e08b435c85352d3203cc898811f00de01148f58163041610cc00f824305b60d7c3e4921b106e091425e93cb2c760792122c3bb0796447c86c92b114c22a2468f8859150d08be11686b90d3e14d4b4c80f32262047c03791eb02c645cc3b383bb078a090412b820b08660b6c1af87c90e8e486c43d90d90e2e2a32116c535023e47ac116917328ba1d9c1e282570866181c02e84be845b14d408f80f3045a5a648988245097e27a465f8ca5045d09161169699226247aca3e84ed09764ab488f822e845b5a64898804523d6197462084bf09764ab489b963b223e4ac4b228f051a3e11a2079c11f00de011429a969923d6058ca2486b312f61b6412e86c7086605bc052876701e6310425f9137118607967828f1681e72a2454d8a430c4a090c079411fa3d6058c360822903ca51244bd86d90cf61b1c00e8c55023e0d7454441e58d8214d4b4c91eb03ca12ec26182b12ae234220f2c5352d3244c411491eb23620f2c88f822d05624ef40f28c65045f28bc5328a7315124ac4ad0812d152224fc7aa422dad32447c1e5913123d646c43608045097e048408f8a2f14e60c0454492b12b4204b427e8a91127e3d8a08fc6310ca6047c45b4229a3d614d4b4c91b10d82011432e8c41250e12ec95683bb223e08a41168a75256256845338a311526347c0968f54845b14d4b4c89168453310432e86e7256256845ca8d5b1a3e08a45378a61150e13f48444229920658fc27e848114b90896bae8a3484431b84a30421f871a0b84368833883b31b0496b86c103b2092c09084be83b318fc142828903f202fc46a406f80de283401f8a1903b2517450e406f808a076450e8a4d03b2287429c8a0f2d6601bc50f83a3110a205450c8977221e28520ecc1d9043e2844110822508462172112c06f143e5a1436e86b30a6a47ac13f850d04ba4b5c17780208443087c50881d9141e01bc50f8a0d044a08441108045142a14ac38f877c844b28340378a1f141e1d6c02242218c4e01bc50f864f0dba1acc91085df008a143438283bb0a8a14ac268910107a61f9c8dc8532843f0764507806f143e01148cb8885110246548e5821f141a2524313852b0efa44041088e8f1429087e03781ed898a16ca0ecca19007e2834507806f143e01140ec81ed142a1e6450b821704221b6c12e4217874646144bb41ed8a6a47ac943947d114507665078a19008a00fc5068a0b00de287c32781d9142e11044f78c2d141107660378a1f0c361e643c5946b142901be0f68a1d0e16283c92c821714323104508872922221a4436186d90dbe08440ec8a09142e5cbc3508a0b0aee0a1c41b82e10a521a3c50d83f100dd085e022925914222824889821109fa085c10d8d6f18c9086e0968f6528ae319210bd1bd277a1c320fac4230bc2145c94341d9a5be287a0ddc40b0bca19fa0cfca59007e2a6a0bec2cb18b505462a38e2e82971a547f840e581aa03920a2c8e91f19050e1c68b16828300c47d4412f8d4a17e2095c6531f99047630d896a82370e9400483a6816f037c05b41198496215a081c6210e39040683c82a881ff0f7c7f340c9933e3a4a05ac8390bbe3fca030c63108bd0036006871101920e0c1bc8ab4801b2b1c5be83751635002605a800925be0182004c0b507420e7c0049179020642a2004c0ff01ee3bdc05a83a1073e0024188831511e21a64558851d0e710026004800d0582046207fc0b501fe1a4488840ff873e02d49ab8061074203dc0ed81511dee03fc0808c990e760a7c72540ff816a0e84345831480c302d41cf83a101ee076c0a88ef7001200340f6806101c63ef407f40b5a3e20b0405a40ffa05a046c17a8efa816b03fc08e92fd016a0024006812b016a0034504412b870627c208ec0b5001a28ca07fc0b50012003407f411b81ee40b47a59005027e087419e87bb0ed6279477b8efa819314dc58940b5801200348f880b50582035205ac2c1074203dc77b892723e200241cf8aa9016a23a42a490e72332046c064894a823337d4bb08aa481ff0b04072ca2114660df44f840e3944228241bc8a3281bb2d5c55040d581aa0dfcb9540d5956a0e1c5be40a195a2005c763408d8e125242044cb5920e900362ee800c80c308bc1d0839f168207b40f382c10865003607183a1073e03fc0308927011200248168d0b1e962cd4147829701ca0dbc1608e9f1fde55cc71b80672bfa03540064089aafe0232030c2c1059603fc07180f707420e7c0ed91bd02a2022406e80a10dce59148838b410cb20024816889100c20bd403385ab00b214c206ed10f251256f2050c2c10142046403640a1811246f416082cb073e441c5a0800506e60472044c0f703b6054498882c1058e03fc1d0839f0e0e0374050910f01120c54002869906e62fe408ec059148902261d0839f042210cc04480e5063d02867048839014104661d08ff3047a3d42081d2e10203))))) (q (q (q (ReplayFast.packedGroup 6 0x2ad497e8332865b47c45638481065a221a199caa5066e47c4563848106660fb2116c53504590cde29789f0865747c455c8481158e0cac199c879065b1d2436a89f0865747c4563861b06562a944f8852f28061c5455a86a1137a2b12195d1f1158e24c44f84325949600fc53240df827e037a191c04d027e3362190c43507010c7e2a082d28637006c4fa430d89162f02185d11512710bfe019802b0f410bf68ed85ed03f2567a17dc52d09510be64aa8c46857b0af445b8526853f1a6437a83148377046c165834d069e01ec2ed83a90cfe06ec14f42f78f9604b42a1816503a2504a177c91b0c4e30cc0fac53503e90bb68898ac485c714bc38d404189020102169c38d2ba643a441042c78dbe254a15fc4152b410a4e32a896481470a4c0519552825f1ffc3d5975d2c3604ba119c67f081e16b411985a908b90af63638526856b32f426c42afae5a327a152c2a5122a3f6a152c1c303623ca214fc0f90115031e360964a80cb031c03288a91cf1041e0b086fd19c102560838094852f00543a0428f827619ba143c0f92da105d6244817481bf037c13482ba850b3b44022405180a2099c45340a38caa028a110c285174e0884a2e8baa84430a1c1108a2b070a4bf458a4221973604ac5c98285174e0a3c5c2852b269e21dc43788790fe6431c3a4829704422eb214bd2c117190a3e0958b930a6a49cc47696990a7a28ac13f8b8d175a14bc1eb8ba882570a5c5d58b9b02562eb4515852f0a821b3c1478ba90d422e3c5cb428f852e2eac5cd812b175a28ac147884916e90a3e1428ba7052e2eac0958a2b059613140028387070a1abc58a8c5b0503155402b412b853e0a5c5d58b9b050a2e9c8898ba90d9213f41409335025611e42dd85a110d21d241574281852e2eac8898ba90d420a3c2dd82a508f20ad440e91cb050228aa147c297175639f45cd84fd0d920a3c4cd42b59736444c5d484fd053e0abe14b8bab051e15aa152c285174e444c5d4829717562e6c8f18b8512922e3214fc54317350a5e9448a2b050a2e9ca2f89c6851f14bc5154285850a2eb49368285175a06d429e8285175a0e5c5cd8285175a19745a08ba5051e2ea42f485c5216213f492c8b92851f2e6c1428bad25124c4c5d5885b162a2e342408a2b070a0744460428796ea00141bf8a2a850b0a143238a2b050e2eac42d846325fa2dd2143d289175228ac5cd85492d86221c3a4863b2ea62e12142ca2b17362c541428bab2512271a142c54903a2186c1c2852f0e8a12045c642818d5e0e1c818427d8a3a37e213dc3450686022a028c051114d09d607888a484e7006c52d4267807e296a0c0cfa70301097eb0a96248027004c674424b8dba185c359827f0a1a33740ac80d0845f006c502852b13e908a6986817682bb143436e9231004d017e0ae805e84031bdc48987a083cb002400541bd8ac6391a073c22701ce543a051c25501460a9c157406380c6070c0e281bd1cbd064e4ee8ef3032638b20f1c60113c505c66c88da7032200120b5d4851c0d03ce9ca82a880bf4004973816b073a002402f81e302e203cc15441e38102264a02fce7b00120e74b7792e701d65c5402f82a9042a457436d8ad282e300241ce80eb02e258540b5c35100120e740c6816a82e30d44004839d031a4a24079806c80bf00241ce8c8b00bd05ae944919900d9042e8ae89d081e700241ce809da90a085412991992afa393202bc09d00ae1a6487340578dee015c079824d28a20a0c85693eb06e2080434a808504e5015e1419451049a03cc493831b1b860e4c02b40f3850651440f190e681c326645ad4091a2664a4c085836c80ff0cec2108171135501f62bc8a5a8093038470540478212429c4ad401b8092006c50080450a6a08b4357807f140e011c3f189f7042e280a023c04900362804022807f140e191ca448a050a6a08b435786a71cfa47ac0b189f9008e5abc03e88851106486c41b87ff0d56280c048806d04961ad44f887a7050255e2048c0490a6a08b435796af11061ffc3558a03110a20548f5816304ba1b6c4f889ff2af2159c24a407f8092522429a822d0d5e5a6411489f713f201b438c88ed14061b6433d401b8a6a08b402486af291228143538e7d23d6058c318917307760f1400d87670482095c4f989f100f21f2490d96e10b09006e024853513ee45cc1e283bb045a1abca448a050d4e39f4939853d23d6281c2aa864f0fc6280c6258885243616142df89ff0ca2006c392825700d90126079853523d645cc022822f0092113cab988e4809314d461b807f24e61554318842323d65b4c0248109261a57644a683670cda079404840498a6a30dc24d807f24e615541178631084647aca449173078a12fc9e186c100da05ac12b869d0e4a194484e84f512660122117c63124e647ac8b9807f0aaa08bc47681110caa22da117c4df095d07962b88269001503ce079800500fe52248f5816324e614f429a822f023e542c219817303ca03948d788851102486c41b90e5049619ec00e8c5515f9092ea448433068e1b7436d9415003e222c0f585bd10b257cc5344245a5fa01ba117d4890a6a08b408f89d8845b275431b859a83cb29141be8a9e82e71b144be96c2823f23b487340f380fe2a7402292730a7a05cc53280f329122a6c314897f148623b413f83011276312cab68a890706) (ReplayFast.packedGroup 6 0xe8e1d18a3889730f5c003861b00de43dc57a8a3e8967290c3ca801a896331042594431818e0c96393801a818f00fc071813906fa27d432e83250d42001c03780c72de621dc40a804512ee331cb1c8a50818f00fc51186e70cba01442948045093a2bbc003806f018e007c62080c3025a13f47ac40e38cba067a003c4b106f2001c01f8a36800f12c41bc8a3909620de40718953254610c40038217045a28fa259c719250e28fa258c0e3079e0bc4219865d0882067a071c2f101c60bc42ce84b3096210c421986a510be081c49544b38b8a1a941bc80450966594c4338815198e28e2259c2f101c70cd407144b1879e171425984b107ae4bf403783c30aa22f6c19a83e089671b9c352806f0e524bf424d44b1802e0f82257c8e711020de4398874321b505a6437910310ee46540b487af0f3e579a0e3c12d0a86071a191c21d06451236360835488c30dfc00244538a924dca1dac2e905ce19dc1da895c81470b2c5a782ab01465ae21ccd02d1d2606fc79d40cd819a42a48f34395a05a515c7a543859462006c512894914450d5e93190d306350c361ca92c286171a641cc42e3906a26ca14cc6550c66092480388df107908961128aa0840b01141a38a9d076218843538a6b007e331c324848114b6213c4268d730f9e472c0f585852de6364c14c83bb0a520b9c60f8971252214549e3413981ee2dba089c2e9022503de51b813912a62ef41ab8205070e0e145658b1f04362f1c5e083570c3603dc5e687992ca21e2a10dc30b271d081607b8bcd0da22ef409c8953040a2f1c5e080f7179a193c1ab85450a5e0b8c8ff886d1792220456591cb25f6254458f89b717850816102886f218e0c32102c3570c36081209ccbbd01ee2f343688357146e086c5e38bc10a8a46bc29788811f9e0d5c44091cb12622c7c1c3813915965bac5e1430d81ee114c5e6413986ae1a9c1c28b1f1102472cb798529027225f45e4421b946e03dc5e68bbd0c9e1b441ab821b070e0e145658b1f1e3a5bac1c48bc32302221490d95f4843728dc07b8bcd177a0d5c10d85db0619086e07b8bcd146e2ef41ab86d104360c365e48bc105c7151483d421b81ee2f3451b8bbd06ae193c03d83d317821514297872b10da221456587f30e42123420e929c825f1af4097420585c62f0209cc357070e2b2c7138bc1178614bc95940f797822ef48898bc901ee0e0427e854306ae1a845b7812d040a3d9409c93670a52086cb4d8bc6840b03dc1c08b6f025a150c9758f6d01ee31045e39113146e21fc01240f7946e03dc8898bc881ef4e4c5e380f72af614a41ab86a12de621e43a48bc1177a2b4436a41f1840a4c4a07bc65d0846182c2458bbd2cde108c07b848b070103de6208f8b08462b44186848b0a7e444c5e484fd212e146c5b78139025a3d6204acef70106055c28c84ad1dee03c407c84b108c212cc07b809511a22bfc69b81f1000a04d44fa8acb06fe0d2204acef70de21a642598095095a12c436c855501ee03e433f80f108c203acaf784e308e22bfc1b38325180e14bc26944a9877e295453984a592922992035c06b05ea33ec280853a824b3f1c092415182a2011206fd0391c9e037c7b64161883605840454127a61a049a251c36f05c20e92157d1f1055d08be8f8822e80db47c403644a1a3e21eb224fd1f12a1501668f8805881cb47c4072400da3e20032071d1f101c5067e8f8819e806347c4018449ba3e231ea1b9d1f106e510ce8f88432893347c4b964497a3e2222a23fd1f10af905168f8814488eb47c4586446fa3e22e22235d1f1164111a68f88b5e88c747c47b7445fa3e22e8222dd1f1159d115e8f88b3c88a347c47b54141a3e20502227d1f11f2d112e8f88fc2887f47c422d443da3e2190221cd1f11aa110de8f88962886b47c43174431a3e22c1a210d1f115b5107e8f88aac883347c44654417a3e22e6220ad1f117ad10368f88c3c881747c454f4407a3e231ca1f8d1f114090f868f88a3287bf47c453b43d7a3e2291a1e7d1f115290f0e8f88a68878347c452c43bfa3e22a6a1dbd1f1119d0ece8f88b64876347c455143afa3e22e421d3d1f118b90e968f88bb4873f47c46274375a3e2327a1b7d1f117f90db68f88c9086cf47c4605435fa3e230c21aed1f116750d5e8f88bca869347c45724345a3e22bb21a1d1f115b10cee8f88b04867347c45854337a3e22a32074c5ff01d20632199c0ef132a156a196d1f1233210cc160818c865747c463f41d78946075c535409b9e72026cb9e42ed9d0a049c73b930d1cb1035655e805380a60bb437080d52d122b0a06ac32b00a747c45638ac900a62ad442489f080a72b242a491f1158e014c440888723961d2406a8ab713e214bc8b292b308f223bc35740d5a3e2035455d8ac725e6498c56286a90dba1bdc5524053a3e2035455d8ac9158e47fc56082530dc61bdc55c8aa500a627c456181d1070a22ec7528ab681ab131406a89f085db0bb41958ac285db0bb48f88abb158e0cb455b852b25e621e43a48543172e27c2196cab924e60cb431886e70ca61b7c8f5875313e245cc64c83c50f410cb68f88abb158e0bb44a48ab709fa2b0449e81890d5d03568f88ac9158e2aec2978ab9232e22048e58eab065a2a9497e80d4865b4db49599359269e1fe43578ac5156e50745614053a3e22b1c564832d00a6)) (q (ReplayFast.packedGroup 6 0xf848718885106e11041e796f903ea0cda0e5c0d90332010c14c83cf048e0f0a06cc0a303da066406c8a23041600fc51740bd8c7e495c05e8034829b00d4090896e80e3191ca1284890a5616ec559807081b3010c00e880500de0b040cc8347071a0b8437386cf04b61314061854f267e04b444188870f661e144168329043a0d0409684c500160eb476081cf012a072c38680d9029a0aea105c0430532086a0ccc0a309363e9c02182490d9e028c262801d008a150439784af1106220403787b323965bac0618199114e082c2aa85688333011402182490582028c00e86552d3e4e54b8e8207105a28c49798198841728c411087a5268618fc0634199917601f2029caa10d4250f2021c0a3003a014c0cc804307622a8435082a2808706640298043008a0074106837d04261a84180820b13750836051849b03330074029824300860114051820d04ca10641db83b1077e1b3c2a086472d5e22144418881102a1ecc32190e507c20b841c6971b108e50840b1812d105a0ca410391eb04d20f041e794250332167c15c82b484d3196436d88fb0b6a0cdc2dd891084cb0834029804301460074109943d1469084e1be871710de431c02296c52d5e28ba106c053008a028c00e8213041a0df43538264841b084c34486850d061b9c00e80530486010c02280a30e1e10641db83b1077e0cdc2a08647089e5abc1378885110622048ca881510321ecc87283e1071a09a400d83c1091224a4a128071092a25142e585cd025a074c65e820c8427007402982430086028c10983b1077e191c13582c7008a028c10983b100860efc00e805305a210ccb8d83e085a35abc4418643089e15043418687068e0b4426b84db09f240bc1e783db07850b461a382f12d5e221441b85410832160434386e7098a1ab416884f909fe13ec267902f079e51a44218bb9057212445a342d1ad5e221c3a488830c861504486856c858f010c10983bf089e0074387868500a6090c05183b10c8e0114b57888510322204872868904d10ade292816304d7211c1f042698a5210742928163071e0d82109c6890d0a0074029824300860114387837d0c52084c2a082d304d214a4295826b0c8e5abc4428881103243948e5841d286a1d5a135c01b14a909a64dd8a2e842700740298043014609cc54e81810f19014e021804501460fc45008899112e281c323861b2d5e1b3c2a0831b110a08bc2449195102a24a403884c70cc2251427f84fb0425010e021805304d20fc450186a720761aba134c0530d0e010c02280a3098a0074135849f00b203942198541006e0b2c1c68821068e002c62d86990db609a458184970172025426a892307a626ba135c0a3003a09ac81d82650d4e0ec418f83e084d728c418f8aa084cb2a3c18f822080a7010c02280a304ca0fc40298a03140e3d74368903b0a8239f4117932884cb0b2c02280a3003a0adc24f805901ca10cc1be8541006e40ec5578c5b00161a6419b888504d60994581921b0b0e3bdc0ab91bd0b7603e434042b7803a090c021804501460adc1d88273154228d481d82e107161de215bc54105a60f84163917b0e2d010e02280a3003a1b9c24d80b300b21a8438b886f00860a8e139937d1469082e00d820a84e710d413942998db600da051d113008a0a641f08299014600fc511872707090a660519113007e0a641928a568533028c1cb8045003a0e2c2628c4109fa10c481e40a3803a0a641df83e1072e0b2c4ab926d16820fc429e8045079e2d3c12180cb0f06058c8f583c301460f0410382e285330e5c88984c5003a0a6415182d112ae0392151c50f0533011488984c5003a0e2c096829906021a84a1e8a010e4e129452a4299872e444c00e82d11e960de4061806e841714ac52b41898d520d5a095c045043e14ac444831a806f0074165812b0caa00dc00f946d031218cc80387210532457c8828ed72e3a0a8cb9c41898256007401b801f28da01bc81d833722260ec41f0838d05960fc4b5883ab056e16ec37d867f267a0eb201bd11307620f841c680450a82062403780370b76176c1e789cf110a20dc42c83c2831340ec19b911307620f841c682f10cf61acc15b83f12e4a0c3c14c412b8256007ca368655059606242f285db00da401c3908299220a3b5c415971c831319547e6806c8257444c095903b151e011432a8189006e082c3be925114b61d3424f420ba226176c54b85bb10ee20dc42c8a6a8313188400e806f00da4ff490b95f48257011400e854103120b1c44091cb041640ec09542c78d9e0e3c397420b8efa4944511879501c9062602282cb155e2014440806f21ca472c1a386b5006e45dc75985df0caa24240c48ad709050626357877d06350076022801d149206248898a44831300745248189091628da0c4c189147108263388952831300745248209003e06242588a428313082400f84fd003a292410586530c6206248f58a3f113624f416342098846007452485352af500761d18a4507ae007451b92f310de431c2a48209074728e41eb801d146e189c259852b0746193c2a2872b110a22048ca91cb22021df41dd9221147d12ce1d1820b0d861b3c366801f12a614343e043a3948600fc09c801d8036007452292730a6a1ca43f18554832b5c8c0ca8c48803b1b141d184b31102472c1eb86a118da001c25c801d00dd) (q (ReplayFast.packedGroup 6 0x3a44668b1d206a159481b80af1d26068428e8f8081d33e8c81c81af01d103c614d975681d30a6c74940e7a90a046c0dd949281c35bbc08d40d3a72a124c1288493261a037404f81091171031eabb820081771ef400f40b79e8241040d48fac81135bfc9a9830080bb55b4518404d8e121552024cfa31fa632f47ee40338092007c1c98049003e21fc35992eb02be076c07880eb01a646f491b86e7012a0024015804d00660bac34686092472546c6778cc9055207941cc85130176341c8fb81d70aaa0222026c04902be076c075801f25ce002408580090551012643f92830092057c0ed80eb25ce46f4004804d0066109caf7847d09560ee468d93a906d20d940ce404d90fe012499082f902be48dc004805d0d1a362c026405d82521092026d32105f24bac01580090d1a19fc28783930111012643f911305f201349af815f03b603acb1892372a5e3324939816310fe1b9c07880d3012a00ac02e80b701ce40e47868e4f212215d460680bb044e00ec0c88143009102de04a805d1992025401580b71bda37f47208e3b1c4a00ec09d83f7044e493a05bccc90dce02540158039018e027407081911dd63c0c77f83f7016d03860c990492052414425583f7044e067c19f40c79d7e06447a0409d827e04ec775405d80123b9471081912021016683a8eb5037e3db2026c87f02be076c07880950a46149c4c482f902f100ae99e80c7012a057c99c8059073a00ac5a08bf90d321b649de8ca71ade104c67f8ccd01d100ae063887f068e01740af93390016031c04a8059073a0cc404e82a9055603ac1a6808b04be104c77e802b009a513c2108391001902760af9339073a0384118809c809b0e5483790771df6013414740e980560c62070d001031a01b2063c0c702be4ce41ce80e1010203ac07482a900da521408540e1818e496402c815f267219fc1ce84f901e608dc118834d02020aac12f80050b2e513c006842108960e4483b8dbb08da0382079c5111ab9031e0af8c8b018d00ae1558cf501e60a24992802b2d25031e1ce85ff02be4ce492c80590cfe001497e80e50282127c1c88dba80cf04e41bf846e80b308fc0b080eb0836057c2f786fd020e08f41ce81ab27760d440028b410dc61e6c033801d0552016417f85a280cf1e6c0028b410dc60c142d281350506019c06380d4835708fc0b0823d073a03ac7f5419f9e8241448228e2d025a0c820ccc34700bd06568d88f6882d3184cb7d40418a8a01020b3c6f724e6097464c412f84aa1e82095c52f06fe087a073d0a501ce3f2c0d58f5f034a54347c840e7a62203ac75492eb1bd10376152896c81b319fc145867c808711ecaaf401f8086007a063c391093d01c6021801f0dba039c06e807101462a72038c043003e1b7406e80e7003a0d1c063807101b20354121838f07c2143c30d86470e5903661a38043003e1b7406e80e7018e0394038c0450a920074021801f0dba1b0436895d501b222144438141102a1d24227864700e2090c1be88e1056e0f0c294819480e30fc4038831a81b30114aea888121ca574c09583f0818f010c00f80c701b1039e286931281bb4bf401b40d98dba036433c930a81b3011436e86c1006e0efc28795d52dd6220454491cb0efa4acc52a8529004e143409181d9255a0b32063d6eb01ba010c00f8045014600744c888870e9222048e58885102a0d1c36e86c111c2031c0b180d881bb186c30c833681b3028cb7582c10086007c022801d1322221c3a488812396439444288150fe6486c2a4823b068e1b74323865d0d82182447082d705d20d842fb85fd018e58c44d6816f085a02f41418309013e078c0f581f903ce167401f819f14962bbc52884730d4e375c2c440c78a4a14a40ca857f0785028e00e8a3505c2010c00f80a315420ec436080c7152e036450382730f1a315441940d98cba5bac54785bd0409031e021801f01462a843608833003a28d417083b118aa031c50382730f19031e17482e70cb2096413340a387621b04021801f003a1a840518a070942090c38b887710ea21bc41b87ff220628d41ac96d918aa4c9c54b40a3add62a3c00280c70c7e0ec451a86cb0582513c0b381eb09f2086429481d88087028c02180d9098a039c4ce8aa1025e2a7402284fd01ba0014063863f02cf5baca2786a3151d037606e812f8086036405180e71542011412483b11176100206ec0d901462a740738aa10762010c00e806f08ea55bc43a816701ba18e40978a3482cf028c06c83b1003a01bcab788750ffe0894073c0a301b228d406c80430146039c0b38a9d02d20b0462d416981b2028c02283b10c3604b400e838b0dae0b84021825b00de11d435488e72ade1ec495a890f06520b040b191eb043a002c52d8435091205a20b3c0430c660a6412486551176401c4c682c281cf04b400e838b01b2028c262936701ce0d1c1ce84751e79039e0cc92e7237a002406c80a3003a071c07889231686250c29290bd098a4d9c0e7812d11ae002c78d8f3b100e3b04386816701cd071e8de8009039e04b402280d90086028c2628d271a461c843a68a9d14b656642448806833300240e7812d003a0e2c36b82e1008a036402180a302c658c473d81c70f021dfc3d990e5121e0ca41ad8207066211d40a68029013e02640f1842c81b3036400e81cb077e0664021819f0786) (ReplayFast.packedGroup 6 0x149a035d2730dba1acc3ce86fe806310a49398009259e54f4087827f114e0014693803080d3154c23b405b801e14bc60e404f801e1884762822d18c500f61809353071e00f2025c00f173e2fc2021c00f26062a72008c011075900f65e98a99189500e631f8465211a119a011c1f52261003e203800f0a8e0e7a007c00f00960e7c203803d06ea193c287910b110a1fcc01180390722058c44090e506de4bb457e833900f2090424c83010dba010c1af853307a614740ae4043858218fca278289008e58c42288305013225ba01cc03d06ea0e7c327850f2216221c3a48407077e074401c835f077e012c00792fd19321b7412e4039880e0bec1ba40238096008c9b282d4804700f41ba800f073e193c287910b110e1d2444090e5110a1fcc24c830106de0e3c203804315fa4bb403c833904820b0402785ff0046101c1af83bf03a20bea011c6dd21de108c3498441210e18fc6e184510046116405f87a103f2144401c89c0809f0e7c06593951242370c1af404380860dba025c03d06ea0e7c327850f0da20e448858407110a220c3f987b30096149c309860b08463e2c1af84691f1e248483680cb036600041c982ad0946262a025c03d06ea0e7c327850f22162204872839102c6012c1b7849915fa4bb41808339001e1b7448984510d820804363809905825bac05e83091599012e0b1803d06ea0e7c327850f2216221c3c2840707220efc0e881c901964bf431a8393083e410201ed259001f0e941d3800f06ea101c2a192df080e0dbc889803d0601003e00783a725fa0dbc25183bf02ca012c0e8840680970e44862942d0efe17ecaf5400f87220e9c2a783b300960db423f89cf110e1e14027836f001e0efa027c407077e074486281632331012e02586db074e0ecc35982d90722153c09686d70cb2016c2dc83d3009e0ca419880690c86509c26c40698a9e093a027c54f009d016e1d982d90722153c103890f009f1ecc127404b87220e9c2a7830100960ecc2e087b311060222025c30125fa1262024d365112500f62878353074e13f4157803d008705941df403d825a1b5c01e84d907a60e2c32d804306722bf43e387b3105a0e7c10383db12c20db2021c38b025a23d449580cb040e07344c1882c807b150c1c5812d1002202487287870f6e01e457e81cd105a090419c80cb040e0b04688400d807a003474b81ad208100f67d28e7f038a3eb201cc60d0d821afc37f840f05f900561ef812d07c10046000811a801b06c474a400185360004006839b058200440aa916b012600f2008c001046a0e6c160800d261a37ac2c082cb00720a54057800900223b747718f07034206bc10e8ecb1e1a469c8d884e909d6021c2628f011cd20fe443285f11e1e167c374801510761752008c009001a4c34057807500720b2c160829d0522010c0008235073637ac02d829500d200ec0088fd3201206840d7821d1f2642bc8d391b109d213ac04384c5211639a443285f121620fec14b4011800a0bd401d930d00ea016c65e8011009208747be8277201a163444a404985ea01ac6794011807601d47ce8049043a16440088fba8087035c06d8dd108aa3f2a01cc001001a0a5411a8069015e00141cd80091d120b047468149043a4c346f58e5d05ea010c757803901623742021c6bd06a900f601795be807300ec02d8cbd1d6e1644750801187fe33ca006c2c1009e00240578f9f00d200141cd82c905960e4c14e8291052a0a6c6e880430096022c6a48d4d007a385c7ce8e890a1e003406a8039043a0bc40e08263067a0c8c3dc87bb0eca004490480cf2abe0f54420408b9ba23e7c0d38ddf01923a3401c800d043a0bc419e83230f721d640089129041e0f64751404b9ba2016c7cf8e6f1bfe3cc410e804b07e644a42538f5708860fd47a6404b80721d3c904955f08561272021c009009e0a6c6e8805b052a0b240578f9f000208d4034839b01d23ca47378dff1e623d7c01c821d01161d3c8aa804b2412010a045c3f3080610141fe808b1eca1f947a6815b0b2219ca074c009009e0a6c6e8829507260b2c0578f9f00d200141cd80e9007a0392074c05b034e377c0648e8d1d5200e4287800d043a0bc43a8848f23d1013e004829b01d100f614a8dc6800300f41cd800900020c442db804f261a371a027c39b007a0c4c17280050582039201ec0af001200047cd800505e601a4037400180d202bc002804f05e601bc01e839b06260b9418880f1009e01a4057800500120a6c07983c7261a429c1f98000807b0e6c09183108003016c111803d02921d3c000857081e70a6c1cd800911b20c42078c29b0012374416080b181623392074d5a919d102c614e845480031e4490482f304da0004058404f815e00141cd82951fbe013c165829b01d23a2c0d380f31e56021c0a781551dc203c47fa803b05ea04348d881af197a3fdc7fc84eb195e39a4432910681e303c474540f3834e3cac8d380f183423dea074c0d705363a2a034c00900d20a6c46c877080d300240348ce70bce4e0c28e927280d30a6c1cb839b001203a407880f30a3a2c4403488f1125a51f2079d30d1bf103c698681090536001400489ad04fa310a074c009053603a40028c43261a09f2074c39b11e20264084816f125a04943848c98815f0e6c00480af1dda4c3407840af873600247d1804501e2)))) (q (q (ReplayFast.packedGroup 6 0x4ad2073d259003d00de00f86dd006d000e0d481e10726181407380028277072c08b82870275086605e966e84270094973810126222352108c48b0e4e04e2007d735001d00e632e803881cf039c00740d981b2003a0d1c1a3001d0186030800e806f00dc007420fa2c6003a106c65d0655082e199800e8137026c00742058cba0afa100c233001d07e64c2800e83eb1d9c00741ed8992003a0f4c5f5001d014632e8050816b02d4007404f809e003a0f3c615001d07963df800e83c31914007413d827a003a0edc907001d075e149800e80ab0154007417d82fa003a0e6cae9001d072e803800e838f0fbc00741c5993a003a001c003001d06fe47b800e837719a4007404b8096003a0d7c66b001d06b661b800e8357117400740ff81fe003a0d4c2cb001d069e32e865e804b009400741a19e72003a0cfc65d1c29067632e89a4833755a40074193a846003a0c8d159001d06367c4800e83173a1c0074179986a003a0b6c65d03d105ae7a9800e82cf22ec00741659de2003a0b0ce33001d057e32e8456804f009c007415dabfe003a0adc65d2b31056632e8c0882ab121c00740a7814e003a0a7c65d0f25006600c800e82934cd40074143a1a2003a0a0c3e5001d04fe497800e80f701ec007413bae4a003a095c681001d04a62ca800e824b46d4007411fa5a6003a08ed6b9001d045e3ca800e822b1974af1410f8e4a003a086c721001d042eb00800e820b56bc0074103a456003a080d479001d03de32e949681e750dc00740f1a442003a076c83d001d03a6913800e81b7476400740d78cba17c2067c5d7001d03362ef800e8193195400740bd8ca6003a05bc651001d02c6319800e815f18c400740a18c5a003a049c2c5001d022e32e85f2811319fc00740798d421aa410840758dee3262038c22f008901ae4688bc480b70e740198702809f045cab240318df200c2025c2cb1f29012601d873e8087154c0f040318de60562013c6311155003e02d8049009e00c4007927300963264022400f809e010c007803106021a84013850f00e22f9a027c043001e00c418086a1004e143c027806b17ba01c6170838b2e1a007a035c50f025a00c418084fd009214d401391eb23623da47b282b1006646cc70e8f2880b7009c2d98048809f012493980270aaa0124027801b11da0c32027c04924e614f4027830b02cd01260248027003e016c007804300620c04350806b0e2a21e43a4886f2206143c4718a99172e2f72035c049004e007c02d8043001e00c418086a10a1e160c5f3404f8062003c02183010d4214bc38a88790e9221bc86380270a1e57545cb8c5e809300c4007804906a62a640218301004e013c0188301004e12a2027c6a10a5e5a442978b97134a4592024c0310092033463a404986a62a6402180310602143c00783911e46016c0224043801e01ac31380270702013c2878043009203da021c00f0c4e01ac02780270702150c08e8ae300620c04350850f059e2cdc4f68869008615ea035c005004e003c310822d18b2143c09691eb236214d43898f6880970c2c37b40498716012a021c52f0e922e5a018c031004e492c02180491e21010e021869921ce00c2021c03102da01ac359802704ba19ec1b483650042010c0048033237a4b9c46196bd09821bfc0b583c9087a19642f64043806219ec1b2850f004e46c4925806b06a62a640389365016e010c1c88f4901da3ed4096818b14e501c6018867b06ca097428780272362492c035800f0eaa23440388a73008a2954096852b1ed101c602d8d21272a35f2035d2fd0063444c01840578a86155483a4031804e143c007803115322ffc5f3933f1102472c00f852f1d564acc9b78b2900ae5bac56a40318a1e332c013800f0062317c63a804b803e00f617b88e28063332c013800f0062314c2a78a81003d00c62878027001e04ac00f40278a1e00f408f803124b2009c18090a9001e295454e80450eb62992013c03100964d94013404b8d661b7428686ff0062113466e93651e6900f6287804b007a496466580310a7a003c03a8821110e1d24035845100e20dfc5f38ad122c901ae0079259006214f4665807510422204872806b0bee189c3f680f680eb00f436e867b05ae4964665800f18ea30cc6288bff05de2a7429781d106fe0594637819b0f9204548ca828d2a0101ae01e850d0dba1acc37f85bb24b2332c018853d001e208444091cb0206015c2ec93f521d613a4217815c80af003c5f88bf718c5012e287803d0a1a1b7435986ff0b7600c429e9259001e47ac29a822d0d8e1d8479a930d077620a427a85a7116e18fc0a0801b19b6012c643403da4b2332c00783010d4201ac116803d17fe246c02b403da4b200c4665806b045a0c045ce800f0a7a00f400b888117e2472c959852f114d01ae1808b9d001e01ac00b831d0eb62f4a035c00f06021a846198bff0c4e015e170970d114d00c69399259001e127401884f90a1a0c0498b86a100ae0d4c54c90a51d8e0a141c8805b1e462e3c8678ec480af0c0424e8b9d00ae028485240578a922c22018d273093a49640188ae100ae244c41391bd1dbd015e24e8353153242947638391072641d2018d273020a14a424e9259001e4c34035830100620d4c54c90a51d8e0e4479190751d8a2b8c000805713f900c6986806b24e61274413957f0062) (q (ReplayFast.packedGroup 6 0x4b40ca82d480770144022803b10aa007c96f809500ae0f8204ac03b003e0144022885525be025402bc3910726015a04ac045012a14ac01d801f25be16cc51140958076007c028804510aa5abc44091cb07da0912028c03b00a2007a034d57f00b100ee022803b00d20ec4020840b01c60f0c10b822d066d01a61ee80e28077010401d8051000e01a40514051a5be265c00d826680831f8c36e86b30e12143429a824b09a100ee30d80450a920104003806f00f2265c0288a030706577401d40518c8e186c03b956d070601c2020d2fd0476011432387290c3600744bf80b32dd61ca472180510082110468f4087965a28d203fcd8f011101b685389972ae1016602c8e511d3e07047a540658b7616c421f405f96fe2e0a02ec2291a263562025c3a103f1011e0878f24805b0e5c01686df0dc20c2c36c8699017a011c00f804b23d606a40c8802513a646f485b81aa8097012c28e8190809700b4370830b0db21a4405e804b0142275400f88b7021212fc7fe82b1004a22940bb404b805a0c2caba80470d2202f402584bf0242017405788b680bb011c0168691009612fc09084bb0dc20c2c36c83d1237a007c0128986809700b4370830b003e1b6401980250321011e016830b000d00b6081802d0d7a028405e805d000e23840f6804700961e841e488b1057a0ee42a981c6809700b405080bd0252017400388e103da008c35e8609014a24643fd801f004a42dc025405d8d7a182405086f7132e27841758363027a10a4307402387ba008a016c05f0dee00b448c81a3003d00b601686c100ba01940ab80db0aa6147404a93ca80bb0174360860905d2238437b806d0246036c2a9801f2dee26b43038025245204fc0d781bb01f901b601686c100cb0194261405d805a1b0430486f7060e130c260805d00cb147406d405d805602f448c80bb020e06fc07d8088805b1b0430488e10dee01742048065005a149429384b50956007c036807f068e009203fc39d020501b629386c11372009418890b725ce05246f5402d8d82182402e86f7005a58c4a1840658aa613bc255957a805b1b04304805d0dee02f439a966f00ca00b41e8801f237a1f3401240658d82182417486f702dd018e7538de51f9101761da89cd03e9011e36f80bd03ca028406781930d7a073430483c9000e16c406287a111c204bc3a982a7015100d61ce80b8805f149c03f806d085211f49738009237a5a4c44980070cee00d4279946500ca00bc10a8168806b224c00384292d2646f4004806308fa0fa49b386770c16184c02e8113073a00d40b28313008e077c0fb816c80db01b429184ad00fe00ac2ac407f80fe34b4449848d000d01fe696806313fa0114986877080c746a4031406588fa10a401a930d239e04cc8b5808700ca01b6449800680cb10a43608677062e26c4260406380c61814309860b11be108c79292371089018e2118f25246e1f84305813723a20544611405fa5be001a02ec06300c9011e6c58abf036e36fa01dc6470c360172006c099049a09e485380072c6225a2003c007001a04ec0364007801a46f49738009000e4c444a180eb030601b2003c005008e00341cb800700be00ec38385bb237a00241c481cf00fe58c40b18433087211d4124854911d6221444388150f0a50940e480f30196370c22089ad259a11ac1f5819f02621554238403b808e0034004838900fe58ec003805f039e3264002806d001610e412d839708ea55fc2a486471eda2494ac490391e1a02742298227007612447664183a6660a0cb5581e2830336ec044404781ce0036023807f000e060400684330582011c1d4418180fe001c28e90670021003600696f716ee4e540848184808f01fc0038047030211148998010830301fc85380470a3a179c003404780fe011c0608974808f011c03f80072dee02160848ce6808f00040038ce700fe39ec27691371c3e02142199697008d034e9ca80d319cd05de43e88dd02ee070c0d88b771be2354a0bbc9c310f904e641582a12aa5039e02f811a80ff0014219807f016206a408686130c16349c46f816480ff01fc003846b000e04e41c486490872151c8f580f3091214b48de815b039e4dcc84c80e708c504e621c8547000e47ac079861d0a5a5d4c40f919521f602ac19640e788664e5447a407f800e01fc073846b193210e424086d900220d3c375844502ee069c73940e7800e11d432380e71ab214a421c81d10272114c24491eb01e504e61c4832c81cf04e423a864700fe14f4003843903a2039c106818303724dca09cc439272a001c0e880e7041a060c74181a705d903ce09c837f06ee0d72073c00703a208347b981a71c5501fe8f5800700fe4e5406987bc80ff001c03f80e70872151c23540e780fe3f640d28202800f001c00f8219000e01bc00e80e7008a1aec0d4803715421aa400e82db030228d4473943d0d960cd43d88861140e0c9c376810d040e16ec21481692aa60632073c01f01ce03cc01b849a81cf00dc00f8553093500fe2248d26800f007c01f800724b20ec2003c06f0c8e007402285490fe20fc44c8888121ca221440a838f003e0f0c07184810c7e039c0b1928f24d2001c120840b0582110414486dd079e26b424a811113ae0cda073d1eb01c500fe022801d00de0b6c35483790d76039c01f8a5b23d6186c00e81630302) (ReplayFast.packedGroup 6 0x13e06e8da10093147401d401da4da49640118007005a0074aaa80c3009236c49ca90988093001c0169555036a0074360851d2c6212fc25d90a70c0e31148de800907a2504401cc45b0009008e00386c1009249649398423005a008c8f5801f0a6a06d425f84bb214e447c102865718c234ac01c95d908b6414a024c04917da09c4003842324e614d4116853d17c605cc109404984e2118422f4047981a152402340338066142c004802b000612b401796bd2622006c07580072c620c5406382e915e602941f58659055a16b40b88200808f05642448481181a01dc1b340458ee24c340094041800610dc1c3837b082900f61d7837f16e100de057811c8027004c001401f803a47ac96f801f0006147401b803b9622429c2f34037872e4b9c004957d19fd007e939801d805a0074244805f003a007c294802d091212041b3911302b241ac437910325be15d44718002803b00b496f857502be0074598800317160dfc637874710f6384413881f10059007e016968f033a1224240836725be15d4001805f071600f200ed2df05e2001a00dc3930019005655f817f1b4d0036006801707524bf40069199002a0b048738699000656a4311913300d500368cc801b0012046c920800d01b9006e1d4801b003a046a00dc01b23320ea4abf92df002a03e4075818100b2000c0a780750dc6155200dc0e10751005e0cc811a802b0054160800925fa0e2408d91990712000cad4809119cd00561c492fd01ce0ea2006d2fd1932000e001801b0762007c022800300360ec400a840b0d8a0f0c2a8864f0e6622143f9800d0076094c0b58167019624841e040158006006c1d88037066e01041ef854f0d9e003400b83f100764bf403783e1002a0b641e194a9110a220c90d87b326820cbc19485bb040e0cc4074870725060f3c9758d1b1c1d00de00680170076055406686b1006e20cc17282eb03fa052a01bc00300360ec41ef8045007603c41e1911f0aaa52a403d8885079e1fcc2f592730781007e1c883e0803700ec0164017932e003601d8037000600b424d4003808a005c00f800d0e5200ec0d4801b0502005c00f803b0006006c00b81cf000a007c97e8017001a07742a4806f00f20e0c0388fbf254100760d481f9073a5bbc8a89714803700ec0d48017003e0e4c1d44017808a00342a4803b03521ca400b801b000e00dc00e8fa70d821584518872f1102472c1a592f3016601f40588423024a088495985290a4a55d40ec91cd02320444325401b8036265c06a401b801a00ec97e806f21a621dc43788790fe6431c3a480c904a6043c51180731449005e0068549267e220487291cb002e00744cb8245001a152499f88812396062200bc00d007606a43948353002e45dc00380371406006c03e877d041e2a2a00dc03b022d003601d802d0036010401d801b006e4bf4037800d0a52011c2dd80cd151e1adc4cb8a06808f011c33d803b0352022453c8a35006e4bf402280490e0e00cc0084049869e515c37a9237009208e42088873250644cc01740498a8603bc9418a41056600ba023c03b006e06a404486950d32052c1a6834f041605aa00dc00d008a14a401d81a911ae234c55086a10a6a296c979887510f21ffc3a48047003e29e427e911b111e150c2dd822b0ad615b423c848502f2006c198854305e20b9406189272e8a0dc4256812d0a3a3d82023c00d008e001c0278051009202ca028c5bb007606a42d8914d0dc6519405b814103360ba408283e7217a029a027caa1008e001c51a86cb001a011429a8a5b25e621d43ff8877232a486c31386a10a5200ec3768331009202cc2f18a8f2e8e07ac07680ab21f629aa024c047003a014c51a404795420034022853514b64bcc43a87ff008e28d4bae8244808f00340228aa1008e140c4cb8a070a6a296c97988750f5621dc8ca86270d4214a446b85bb0dd2013c547914d0f3629ac037814521f6440413081ef060602b41de82df05ba0122027c03b014249fc1dd910114d5011e550800d008a14d452d92f310ea1ffc31386a10a5200ec02385bb2c3e1bbc1988a35165a01bc172879b124e46fc027914c808f587c4cd401b810e01ba006c0510fc629ac022803b15421a8400691cd0a46148452d86130c1610d4313926108f621dc8ca843b0776006c02384f921d9011e2ab80472795006e5358045039e054402b400d95421a845358045007606a429e800d039e015c52d8423003604044cb931103b2001a02bc43524c211ecb67400d8a7a2a843508a6b008a00ec00686050846147c52d84350c4e498423d90ed10ee21e427c91950e9210ec2b783bb097612f436084ed024e001c0f48d7a801b29ac022803b0352149403180570f8a296c00d81ad00c2003405f9523088e02dcaa6406395421a84535804508f2018c52d8f25086a189c93090ed10ee13e48ca970b2795018e01d81170035015e2928a6b008a00ec0d4805700c611ec52d80af0036062c030960f132e429c05f83cb078a001c13d896e80c73f14031843514b5015e2928aa10d4229ac022803b0352235c46981d303aa015c0318a5b086a43b480d909f0a025d52031c03b035202bc116801b03165b4c4cb80c1023e4534031405794d6011401d81a90ace11ec52d80af045a062c0308a8f023e0eec8a688f280a3014421a85b314b5014653c8a35003e))) (q (ReplayFast.packedGroup 5 0x4c96f8001003a1204108838b20dd007e00992df0016105401e801f0066154c9b3840d237a04b41c5819f1e8900ce9368012801b008c005837f001200cc017800100264b7c00e852f20d621e43a480070016073c29e856f0ada15d427c81d9007e0032019c00b002655f447a40238002004c96f801d0016073c0208481004614bc835803310f21cf43a483cc8047000400992df003a002c01180412ae655fc07280350686120400492df237a067c01c812d0fd6154c370804309ed00e66678f32806b004c96f80e506f6000400e800b0082120401a8553036a46f41a2838b033e1ea201ac73d24e60cec1a485c5191e59cc1a240338002004c96f801d0a5e0dfc104402380264b7c00580070d820f8c00840178bfe0dca009c0010016006c00e91bd002600bc00b819f2afe008a010c01b000e027c075849300425bbc18a40238a5255f46718535008d005e005801b0002001400e800925ce46f400b800b237a067a009c00b237a067c000800b003600540098005003a002497391bd002f008c000800b0036007400492e7237a14b400b8067128608b404584b68047001c03f90a101161204b668040802f006c00386c1032e12fc49181bd1c89005600d80070d82054c05c40138016006c28e8001000a00740038009237a14d400a815b00ce5b340ba40118236051c725400b8002005c0088c990d82002c0a9851d0025005e01780112482034c6fc400d8cb61a4a005cb1100ba4e5400080050076179c4cb9605261a01b4ad4961908461db404180812386063c0458d888003002c008800b00020d1c27691330025002e0cc88f903321c2400080090036248c00382f10332023437382f90aaa002c06f80048003000400d800703320c5434c86c1001a1c2402d400d802e00063b880050d66003429a8d21097e130c04c83c501ee008c003802104ae1a341b5800119fa01fa011c29f0f410036aaa8771000a00441a38007001a0d9400088bd1b12061c6c8401d803a001c0118033006a0142019c023261a00cc02487708067008c986802f0182339a011c023003a013c01c8033005e37e4b7b9529010900ce01796311cf609c400391bd25ce00241ce96bd000a053422d8029014a200c05394112aaa00cc0458edf05f243e201cc04f0046001c01c8053237a4b9c004839d000a07cc09d815b00ae58c428e96bd029a12dc1418d230ea6163404540578046013c01c80530276001c1ce81f3000a044c42985e3002b002497391bd02b6022c55f8dbf002a05ec0d9809712463972029c0490025013e00e804f00a3002497391bd000e0014047811b08b640041418d2302162aac0fd81150301) (q (ReplayFast.packedGroup 4 0x1a005c009000206a40648ce70132184407a815d006e5812004c04500020024058800b0192024c0b0802704e9002600480130f7a002c00b8001035200441ce831506220b9c00680c9216e0362008c00900261ef401780150021004e005804526d2003600081668017003430680010016115404d400b80160942006c00b001a184c306800103ce076c003400b801a00240058013002f006c003401380024b9c02580b4801b002400081a9001600340178c99034207e40a180f9062a0c44339859126220342006c001004a00ba005c61300020432004c009261a3684005802f00020024012800d002e007c25681390aaa0a6c36e80131789007e01780010012009400683470099005e9868ce9001300bc005801b000e002488984ad26321552004d1bd001612b49738157246e00240178493261a0004095802d0002032402a81ab01fe16bc63b4013800200c4044400b80160172006c0010059002e292800102ae002491b8164800300041cb80128003004c96f80070d82002c1f1800b0026000400692df000a0044abe8016801b0014011800100264b7c00e80070016003400f80330e7a019424091bd25ce151c0cf80d7214500ce011800d003e000400992df003a001c00580330012154c20b87192d9a0882019c023001a007c00591bd033e) (ReplayFast.packedGroup 3 0x6006c00580070002004c93980048003002400083470032046a002c0092d7a0004b188e7b0352001c009801125ce00840068029014a029c0ff8015073a20e40078005026a576421b820108e1005600496310026008403440138012004c04c809f2c62147c28e957f000206a40168ab1000a57640d68067003a14b457f8e29038a075a009c0092c62147400386c102de04244b7802b097d0046004800101420044064875280230024b18800d801255fc003816f00420424063839d00b1002e004801b0016042498696f71bf20004012801b02fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37304 : (runProg 6 (evenMask 217) (s37304,get4 s37304 0) p37304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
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
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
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
  intro h15 h64 h78 h79 h87 h91 h94 h96 h103 h106 h109 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s37304 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,(R Z7588 u94 94),(R u1 Z4 1)⟩,⟨Z914,(R Z4764 u78 78),Z914,Z914⟩,⟨(R u4 Z1834 4),Z5584,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),(R Z6769 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3882,(R (R Z7817 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1121,(R (R Z4886 u78 78) u112 112),Z1121,Z1121⟩,⟨Z2038,Z5856,Z2038,Z2038⟩,⟨(R Z2911 u128 128),Z6937,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4270 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1313,Z5182,Z1313,Z1313⟩,⟨Z2259,(R (R Z6166 u64 64) u128 128),Z2259,Z2259⟩,⟨(R Z3100 u128 128),(R (R Z7157 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z661,(R (R Z4526 u103 103) u112 112),Z661,Z661⟩,⟨Z1517,(R Z5445 u91 91),Z1517,Z1517⟩,⟨Z2560,Z6486,Z2560,Z2560⟩,⟨Z3463,(R (R Z7352 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3762,(R (R Z7684 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R (R Z4799 u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),(R Z5691 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),Z6826,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z3991 u78 78) u91 91),(R (R Z7839 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u87 Z1166 87),(R Z4902 u78 78),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R Z2079 u103 103),Z5954,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2947 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4314 u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1347,(R Z5329 u103 103),Z1347,Z1347⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),Z6246,(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,⟨(R (R (R Z3206 u94 94) u125 125) u128 128),Z7193,(R (R (R Z3206 u94 94) u125 125) u128 128),(R (R (R Z3206 u94 94) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4616,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1649 96),(R (R Z5492 u91 91) u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2634,(R Z6554 u94 94),Z2634,Z2634⟩,⟨Z3547,(R (R Z7433 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3803,(R Z7738 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R Z4821 u78 78),Z1023,Z1023⟩,⟨Z1949,(R (R Z5734 u103 103) u112 112),Z1949,Z1949⟩,⟨Z2805,Z6871,Z2805,Z2805⟩⟩,⟨⟨(R Z275 u78 78),(R Z4028 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R Z5097 u91 91),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6022,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7052 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4374,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1420 u32 32),(R Z5370 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2407,Z6330,Z2407,Z2407⟩,⟨Z3327,(R Z7254 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z723 15),Z4674,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1736 u42 42),(R Z5525 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2669,(R (R Z6670 u64 64) u128 128),Z2669,Z2669⟩,⟨Z3586,(R (R Z7473 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3859,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u4 Z152 4)⟩,⟨Z1082,(R (R Z4853 u78 78) u103 103),Z1082,Z1082⟩,⟨Z1972,(R Z5838 u112 112),Z1972,Z1972⟩,⟨(R Z2880 u64 64),Z6902,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4142,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),Z5132,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,Z6090,Z2222,Z2222⟩,⟨(R u121 Z3037 121),(R (R Z7094 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4480,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1473,Z5411,Z1473,Z1473⟩,⟨Z2463,Z6394,Z2463,Z2463⟩,⟨Z3378,Z7284,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z843 65),Z4718,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z5557,Z1789,Z1789⟩,⟨Z2706,Z6732,Z2706,Z2706⟩,⟨Z3645,Z7503,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3724,(R (R Z7626 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z926,(R (R Z4784 u78 78) u91 91),Z926,Z926⟩,⟨(R u68 Z1848 68),(R Z5660 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),Z6779,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3886,Z7825,(R u68 Z173 68)⟩,⟨(R Z1126 u94 94),(R Z4890 u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2044,Z5860,Z2044,Z2044⟩,⟨(R u57 Z2918 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4294,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,Z5187,Z1322,Z1322⟩,⟨(R Z2268 u42 42),Z6182,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3104 u128 128),Z7167,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z665,(R Z4542 u103 103),Z665,Z665⟩,⟨Z1553,(R Z5452 u91 91),Z1553,Z1553⟩,⟨Z2585,(R Z6494 u94 94),Z2585,Z2585⟩,⟨Z3470,Z7367,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R Z7694 u94 94),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5696,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2762 53),(R Z6842 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z225,(R Z4002 u78 78),Z7843,Z225⟩,⟨(R u87 Z1176 87),(R Z5081 u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R (R Z2105 u42 42) u45 45),Z5970,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R u57 Z2953 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z505 15),(R (R Z4328 u91 91) u103 103),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1364,Z5336,Z1364,Z1364⟩,⟨Z2348,Z6270,Z2348,Z2348⟩,⟨Z3211,(R (R Z7201 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z711 15),(R Z4652 u112 112),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5496 u91 91),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2646,(R (R Z6626 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3564,(R Z7448 u94 94),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R Z7751 u94 94),Z88⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4825 u78 78),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1959,(R Z5741 u103 103),Z1959,Z1959⟩,⟨(R u53 Z2809 53),Z6878,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4040 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R Z5101 u91 91),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2193,Z6034,Z2193,Z2193⟩,⟨(R u57 Z3002 57),Z7065,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4385,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1435,(R Z5399 u112 112),Z1435,Z1435⟩,⟨(R u15 Z2411 15),(R (R Z6345 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3337,Z7262,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z729 15),Z4681,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u106 Z1746 106),Z5529,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2677,(R (R Z6686 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3594,Z7477,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3863,Z7782,(R u4 Z156 4)⟩,⟨Z1090,(R (R Z4857 u78 78) u103 103),Z1090,Z1090⟩,⟨Z1976,(R Z5842 u112 112),Z1976,Z1976⟩,⟨Z2891,Z6910,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z361 68),Z4166,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R Z5146 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,Z6106,Z2233,Z2233⟩,⟨Z3072,Z7119,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z613 15),Z4490,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1490,Z5415,Z1490,Z1490⟩,⟨Z2472,(R Z6410 u94 94),Z2472,Z2472⟩,⟨Z3412,(R (R Z7289 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z859,Z4727,Z859,Z859⟩,⟨(R Z1813 u103 103),(R Z5569 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2713,Z6739,Z2713,Z2713⟩,⟨Z3672,(R (R Z7521 u64 64) u128 128),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,(R Z7649 u94 94),(R u1 Z15 1)⟩,⟨(R u87 Z950 87),(R Z4790 u78 78),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u68 Z1857 68),Z5674,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),Z6789,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3954,(R (R Z7831 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u87 Z1157 87),(R Z4894 u78 78),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2050,Z5864,Z2050,Z2050⟩,⟨(R u121 Z2930 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4303,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1335 u94 94),Z5192,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2276,Z6210,Z2276,Z2276⟩,⟨Z3158,Z7173,Z3158,Z3158⟩⟩,⟨⟨Z669,(R Z4548 u103 103),Z669,Z669⟩,⟨(R u15 Z1572 15),(R (R Z5462 u91 91) u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2602,Z6518,Z2602,Z2602⟩,⟨Z3489,(R (R Z7387 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,Z7714,(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R (R Z4810 u78 78) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1933,Z5703,Z1933,Z1933⟩,⟨(R u117 Z2782 117),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z249,(R (R Z4008 u78 78) u103 103),(R (R Z7848 u64 64) u128 128),Z249⟩,⟨(R u87 Z1180 87),Z5086,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u106 Z2177 106),Z5986,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2974 121),Z7031,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z523,(R Z4346 u91 91),Z523,Z523⟩,⟨Z1394,(R Z5352 u103 103),Z1394,Z1394⟩,⟨Z2368,(R (R Z6290 u64 64) u128 128),Z2368,Z2368⟩,⟨(R Z3235 u64 64),(R (R Z7226 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4662 u112 112),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u1 Z1663 1),(R Z5502 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,Z6642,Z2659,Z2659⟩,⟨Z3574,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3829,(R Z7756 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4843 u78 78),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1964,(R Z5749 u103 103),Z1964,Z1964⟩,⟨(R u117 Z2833 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4044 u78 78),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1223 96),Z5109,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2204,Z6050,Z2204,Z2204⟩,⟨(R u57 Z3012 57),Z7073,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4398,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1444 u91 91),Z5403,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u15 Z2421 15),Z6354,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3352,Z7274,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z762 15),Z4690,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1761,(R Z5537 u103 103),Z1761,Z1761⟩,⟨Z2683,Z6702,Z2683,Z2683⟩,⟨Z3620,Z7481,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3874,(R (R Z7790 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1100,(R Z4871 u78 78),Z1100,Z1100⟩,⟨Z1995,(R Z5847 u112 112),Z1995,Z1995⟩,⟨Z2898,Z6917,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z371 68),Z4178,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1288,(R Z5174 u112 112),Z1288,Z1288⟩,⟨(R Z2237 u105 105),Z6122,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3086,(R Z7133 u94 94),Z3086,Z3086⟩⟩,⟨⟨Z653,Z4500,Z653,Z653⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5420 u91 91) u103 103),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2479 u64 64),Z6434,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3418,(R Z7297 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z885,(R (R Z4753 u78 78) u91 91),Z885,Z885⟩,⟨(R Z1817 u103 103),Z5573,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2717,Z6749,Z2717,Z2717⟩,⟨Z3683,(R (R Z7551 u64 64) u128 128),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R (R Z7672 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R Z4795 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),Z5678,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2754 53),Z6797,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3979 u78 78),Z7835,(R u65 Z206 65)⟩,⟨(R u87 Z1162 87),(R Z4898 u78 78),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2068,Z5868,Z2068,Z2068⟩,⟨(R u121 Z2938 121),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4308,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1339 u94 94),(R Z5324 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2293 u112 112),Z6226,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3181 u64 64),Z7185,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z674,(R Z4596 u112 112),Z674,Z674⟩,⟨(R u87 Z1594 87),(R Z5479 u91 91),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2610,(R Z6538 u94 94),Z2610,Z2610⟩,⟨Z3527,(R (R Z7397 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3791,(R (R Z7731 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4815 u78 78) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1942,(R (R Z5718 u103 103) u112 112),Z1942,Z1942⟩,⟨(R u117 Z2786 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z254,(R (R Z4022 u78 78) u112 112),Z254,Z254⟩,⟨Z1198,(R (R Z5091 u91 91) u103 103),Z1198,Z1198⟩,⟨(R u106 Z2182 106),Z6006,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7038,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4362 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1404,Z5360,Z1404,Z1404⟩,⟨(R u109 Z2382 109),(R Z6310 u94 94),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7238 u94 94),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4667 u112 112),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1706 u105 105),(R Z5507 u91 91),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2665,Z6658,Z2665,Z2665⟩,⟨Z3581,Z7464,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3839,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4847 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,Z5803,Z1968,Z1968⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6897,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4048 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),Z5113,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2214,Z6074,Z2214,Z2214⟩,⟨(R u121 Z3026 121),Z7079,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4414,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1469,Z5407,Z1469,Z1469⟩,⟨Z2456,Z6374,Z2456,Z2456⟩,⟨Z3359,Z7278,Z3359,Z3359⟩⟩,⟨⟨(R Z784 u32 32),Z4699,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1773,(R Z5552 u112 112),Z1773,Z1773⟩,⟨Z2694,Z6716,Z2694,Z2694⟩,⟨Z3637,(R (R Z7485 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3878,(R (R Z7802 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1108,(R Z4875 u78 78),Z1108,Z1108⟩,⟨Z2030,(R Z5851 u112 112),Z2030,Z2030⟩,⟨(R Z2907 u128 128),Z6929,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4254 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1305,Z5178,Z1305,Z1305⟩,⟨Z2242,Z6146,Z2242,Z2242⟩,⟨Z3093,Z7142,Z3093,Z3093⟩⟩,⟨⟨Z657,Z4506,Z657,Z657⟩,⟨Z1507,(R Z5427 u91 91),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6454 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3452,(R (R Z7306 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z901,(R Z4759 u78 78),Z901,Z901⟩,⟨(R u4 Z1827 4),Z5579,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),Z6758,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3691,(R (R Z7566 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3719,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u1 Z7 1)⟩,⟨Z915,(R Z4765 u78 78),Z915,Z915⟩,⟨(R u4 Z1836 4),Z5586,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),Z6775,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3883,Z7819,(R u68 Z170 68)⟩,⟨(R Z1123 u94 94),(R (R Z4887 u78 78) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2040,Z5857,Z2040,Z2040⟩,⟨(R u57 Z2914 57),Z6940,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4272 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1314,Z5183,Z1314,Z1314⟩,⟨Z2261,Z6170,Z2261,Z2261⟩,⟨(R Z3101 u128 128),Z7160,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z662,(R (R Z4528 u103 103) u112 112),Z662,Z662⟩,⟨Z1518,(R (R Z5447 u91 91) u112 112),Z1518,Z1518⟩,⟨Z2576,(R (R Z6489 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3464,(R Z7358 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R (R Z7686 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R (R Z4801 u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5692 u112 112),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2759 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3993 u78 78),Z7840,(R u65 Z214 65)⟩,⟨(R u87 Z1169 87),(R Z4903 u78 78),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R (R Z2080 u103 103) u112 112),Z5958,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z2948 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4322 u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1349,Z5331,Z1349,Z1349⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),Z6250,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,⟨(R (R (R Z3207 u94 94) u125 125) u128 128),Z7195,(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R (R Z3207 u94 94) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z708 15),Z4618,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5493 u91 91) u112 112),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2635,(R Z6562 u94 94),Z2635,Z2635⟩,⟨Z3548,(R (R Z7443 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3806,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4822 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1951,(R (R Z5735 u103 103) u112 112),Z1951,Z1951⟩,⟨Z2806,Z6872,Z2806,Z2806⟩⟩,⟨⟨(R Z276 u78 78),(R Z4032 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u87 Z1211 87),(R Z5098 u91 91),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u106 (R Z2187 u105 105) 106),(R (R Z6025 u64 64) u128 128),(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨Z2999,Z7053,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z557 4),Z4376,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1431 96),(R Z5371 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u15 Z2408 15),Z6334,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3331,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z724 15),Z4676,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z1738 u42 42),Z5526,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2670,Z6674,Z2670,Z2670⟩,⟨Z3589,Z7474,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3860,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u4 Z153 4)⟩,⟨Z1084,(R (R Z4854 u78 78) u103 103),Z1084,Z1084⟩,⟨Z1973,(R Z5839 u112 112),Z1973,Z1973⟩,⟨(R Z2881 u64 64),Z6905,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4146 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1250 57),Z5134,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2223,Z6094,Z2223,Z2223⟩,⟨(R u121 Z3039 121),(R (R Z7106 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z599,(R Z4486 u112 112),Z599,Z599⟩,⟨Z1484,Z5412,Z1484,Z1484⟩,⟨Z2465,(R (R Z6398 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3380,Z7285,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z845 65),Z4722,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R Z5566 u112 112),Z1790,Z1790⟩,⟨Z2707,Z6733,Z2707,Z2707⟩,⟨Z3647,(R (R Z7511 u64 64) u128 128),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3725,(R (R Z7631 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z938 u23 23),(R Z4785 u78 78),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1851 68),(R Z5661 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2744 117),(R Z6783 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3930 u103 103),(R (R Z7826 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R Z1127 u94 94),(R Z4891 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2045,Z5861,Z2045,Z2045⟩,⟨(R u57 Z2920 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4298,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,Z5188,Z1328,Z1328⟩,⟨(R u106 Z2270 106),Z6190,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7169 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z666,(R Z4543 u103 103),Z666,Z666⟩,⟨(R u15 Z1565 15),(R (R (R Z5457 u91 91) u103 103) u112 112),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2598,Z6506,Z2598,Z2598⟩,⟨Z3471,(R (R Z7369 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R (R Z4807 u78 78) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,Z5698,Z1924,Z1924⟩,⟨(R u53 Z2763 53),(R Z6844 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z228,(R Z4004 u78 78),Z7844,Z228⟩,⟨(R u87 Z1177 87),Z5082,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u106 Z2173 106),Z5974,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2955 57),Z7027,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4334 u91 91),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1365,Z5337,Z1365,Z1365⟩,⟨Z2362,Z6274,Z2362,Z2362⟩,⟨(R Z3232 u64 64),(R (R Z7214 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4656 u112 112),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5497 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2648,Z6630,Z2648,Z2648⟩,⟨Z3566,(R Z7449 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3826,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4838 u78 78) u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,(R Z5743 u103 103),Z1961,Z1961⟩,⟨(R u53 Z2817 53),Z6879,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z281,(R Z4041 u78 78),Z281,Z281⟩,⟨(R u96 (R u87 Z1217 87) 96),Z5103,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2194,Z6038,Z2194,Z2194⟩,⟨(R u57 Z3003 57),(R (R Z7067 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4387,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1436,(R Z5400 u112 112),Z1436,Z1436⟩,⟨Z2418,(R (R Z6346 u64 64) u128 128),Z2418,Z2418⟩,⟨Z3339,(R (R Z7264 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u15 Z730 15),Z4682,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 Z1749 106),Z5530,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2678,Z6690,Z2678,Z2678⟩,⟨Z3595,(R (R Z7478 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3866,Z7783,(R u4 Z157 4)⟩,⟨Z1091,(R (R Z4858 u78 78) u103 103),Z1091,Z1091⟩,⟨Z1982,(R Z5843 u112 112),Z1982,Z1982⟩,⟨Z2892,Z6913,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z365 68),Z4168,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),Z5159,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2234,Z6110,Z2234,Z2234⟩,⟨(R Z3073 u64 64),Z7125,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 Z644 109),Z4492,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5416,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2475 u64 64),Z6422,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3413,Z7290,Z3413,Z3413⟩⟩,⟨⟨Z864,Z4730,Z864,Z864⟩,⟨(R Z1814 u103 103),(R Z5570 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2714,Z6744,Z2714,Z2714⟩,⟨Z3675,(R Z7522 u94 94),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3730,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u1 Z16 1)⟩,⟨(R u87 Z956 87),(R (R Z4792 u78 78) u112 112),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1859 68),Z5675,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),Z6790,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3958,(R (R Z7832 u64 64) u128 128),(R u1 Z181 1)⟩,⟨(R u87 Z1158 87),(R Z4895 u78 78),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2052,Z5865,Z2052,Z2052⟩,⟨(R u121 Z2932 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z436 u105 105),Z4304,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R Z1336 u94 94),(R Z5313 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2278,Z6214,Z2278,Z2278⟩,⟨Z3178,(R Z7178 u94 94),Z3178,Z3178⟩⟩,⟨⟨Z670,(R Z4550 u103 103),Z670,Z670⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5475 u91 91),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2605,Z6526,Z2605,Z2605⟩,⟨Z3493,(R (R Z7391 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R (R Z7722 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R (R Z4811 u78 78) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1935,Z5704,Z1935,Z1935⟩,⟨(R u117 Z2783 117),Z6852,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z250,(R Z4013 u78 78),(R (R Z7850 u64 64) u128 128),Z250⟩,⟨(R u87 Z1181 87),Z5087,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u106 Z2178 106),(R Z5990 u94 94),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7033 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4354 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1396,Z5354,Z1396,Z1396⟩,⟨(R (R Z2370 u42 42) u45 45),Z6294,(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,⟨Z3237,Z7232,Z3237,Z3237⟩⟩,⟨⟨(R u15 Z716 15),(R Z4664 u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u1 Z1668 1),(R Z5503 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2660,Z6646,Z2660,Z2660⟩,⟨Z3575,Z7457,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3830,(R Z7757 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4844 u78 78),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1965,(R Z5798 u112 112),Z1965,Z1965⟩,⟨(R u117 Z2834 117),Z6885,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z334,(R Z4045 u78 78),Z334,Z334⟩,⟨(R u96 Z1226 96),Z5110,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2207,Z6054,Z2207,Z2207⟩,⟨(R u57 Z3013 57),Z7076,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4402,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,Z5404,Z1447,Z1447⟩,⟨(R u109 Z2439 109),Z6358,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3353,Z7275,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z765 15),Z4692,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,(R Z5538 u103 103),Z1765,Z1765⟩,⟨Z2684,(R (R Z6706 u64 64) u128 128),Z2684,Z2684⟩,⟨Z3632,(R (R Z7482 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3875,(R (R Z7793 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1101,(R Z4872 u78 78),Z1101,Z1101⟩,⟨Z1998,(R Z5848 u112 112),Z1998,Z1998⟩,⟨Z2901,(R Z6922 u94 94),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z372 68),Z4181,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1299,(R Z5175 u112 112),Z1299,Z1299⟩,⟨(R Z2238 u105 105),Z6126,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3087,(R Z7134 u94 94),Z3087,Z3087⟩⟩,⟨⟨Z654,Z4502,Z654,Z654⟩,⟨(R Z1499 u125 125),(R (R Z5424 u91 91) u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2507,Z6442,Z2507,Z2507⟩,⟨Z3420,Z7301,Z3420,Z3420⟩⟩,⟨⟨Z895,(R Z4754 u78 78),Z895,Z895⟩,⟨Z1818,Z5575,Z1818,Z1818⟩,⟨Z2718,Z6750,Z2718,Z2718⟩,⟨Z3684,(R (R Z7556 u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,Z7674,(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R Z4796 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),Z5679,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),Z6798,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3980 u78 78),(R (R Z7836 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u87 Z1163 87),(R Z4899 u78 78),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2072,Z5869,Z2072,Z2072⟩,⟨(R u121 Z2943 121),Z7005,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4309,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1340 u94 94),(R Z5325 u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u109 Z2323 109),(R (R Z6230 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3182 u64 64),(R (R Z7187 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z675,Z4600,Z675,Z675⟩,⟨(R u96 Z1637 96),(R (R Z5488 u91 91) u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2611,(R Z6542 u94 94),Z2611,Z2611⟩,⟨Z3531,(R (R Z7410 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3793,(R (R Z7732 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4817 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1945,(R Z5721 u103 103),Z1945,Z1945⟩,⟨(R u117 Z2787 117),Z6866,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z258,(R (R Z4024 u78 78) u112 112),Z258,Z258⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5093 u91 91),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u106 (R Z2183 u105 105) 106),Z6010,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R u121 Z2979 121),(R Z7043 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4364 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1409,Z5361,Z1409,Z1409⟩,⟨(R u106 Z2391 106),Z6318,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7247 u64 64) u128 128),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4668 u112 112),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1712,(R Z5508 u91 91),Z1712,Z1712⟩,⟨Z2666,Z6662,Z2666,Z2666⟩,⟨Z3582,(R (R Z7467 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3843,(R Z7763 u94 94),(R u4 Z145 4)⟩,⟨Z1076,(R Z4848 u78 78),Z1076,Z1076⟩,⟨Z1969,Z5811,Z1969,Z1969⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6898,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4126,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),Z5114,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2215,Z6078,Z2215,Z2215⟩,⟨(R u121 Z3027 121),Z7080,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4416,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1470,Z5408,Z1470,Z1470⟩,⟨Z2458,Z6378,Z2458,Z2458⟩,⟨Z3373,Z7279,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z4704,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1782,Z5554,Z1782,Z1782⟩,⟨Z2697,Z6725,Z2697,Z2697⟩,⟨Z3641,(R (R Z7487 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3879,Z7806,(R u68 Z166 68)⟩,⟨Z1114,(R (R Z4883 u78 78) u112 112),Z1114,Z1114⟩,⟨Z2032,(R Z5852 u112 112),Z2032,Z2032⟩,⟨Z2908,(R (R Z6931 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z379 68),Z4258,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1310,Z5179,Z1310,Z1310⟩,⟨Z2247,Z6150,Z2247,Z2247⟩,⟨Z3094,(R (R Z7144 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z658,Z4510,Z658,Z658⟩,⟨Z1508,(R Z5428 u91 91),Z1508,Z1508⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6466,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,(R (R Z7319 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z908,(R (R Z4761 u78 78) u112 112),Z908,Z908⟩,⟨(R u4 Z1828 4),Z5581,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),Z6760,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3692,(R (R Z7577 u64 64) u128 128),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3721,(R (R Z7604 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z916,(R Z4766 u78 78),Z916,Z916⟩,⟨(R u4 Z1837 4),(R Z5654 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),Z6776,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3884,(R (R Z7822 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R Z1124 u94 94),(R (R Z4888 u78 78) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2041,Z5858,Z2041,Z2041⟩,⟨(R u57 Z2916 57),Z6942,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4290,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1316,Z5185,Z1316,Z1316⟩,⟨(R Z2264 u42 42),Z6174,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3102,(R (R Z7162 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z663,(R Z4532 u103 103),Z663,Z663⟩,⟨Z1519,(R Z5448 u91 91),Z1519,Z1519⟩,⟨Z2581,(R (R Z6490 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3465,(R Z7359 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,(R (R Z7687 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),Z5693,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2760 53),Z6836,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3994 u78 78),(R (R Z7841 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u87 Z1172 87),(R Z5073 u91 91),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R (R Z2081 u103 103) u112 112),Z5962,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z2950 57),Z7023,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4324 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1358,(R Z5333 u112 112),Z1358,Z1358⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z6254 u94 94),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨(R (R (R Z3208 u94 94) u125 125) u128 128),Z7198,(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4649 u112 112),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5494 u91 91),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2639,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2639,Z2639⟩,⟨Z3550,(R Z7444 u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3808,(R Z7745 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4823 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1954,(R (R Z5736 u103 103) u112 112),Z1954,Z1954⟩,⟨(R u53 Z2807 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z277,(R Z4037 u78 78),Z277,Z277⟩,⟨(R u87 Z1212 87),(R Z5099 u91 91),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2189,(R (R Z6026 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u57 Z3000 57),(R Z7058 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4378 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1432 96),Z5387,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2409,Z6338,Z2409,Z2409⟩,⟨Z3333,Z7259,Z3333,Z3333⟩⟩,⟨⟨(R u15 Z725 15),Z4678,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u106 Z1743 106),Z5527,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2671,Z6678,Z2671,Z2671⟩,⟨Z3591,Z7475,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3861,Z7776,(R u4 Z154 4)⟩,⟨Z1087,(R (R Z4855 u78 78) u103 103),Z1087,Z1087⟩,⟨Z1974,(R Z5840 u112 112),Z1974,Z1974⟩,⟨(R Z2883 u64 64),(R Z6907 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),Z4154,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),Z5136,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,(R (R Z6098 u64 64) u128 128),Z2224,Z2224⟩,⟨(R Z3050 u91 91),Z7115,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4487 u112 112),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1485,Z5413,Z1485,Z1485⟩,⟨Z2467,Z6402,Z2467,Z2467⟩,⟨Z3382,(R (R Z7286 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z849 65),Z4724,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,(R Z5567 u112 112),Z1799,Z1799⟩,⟨Z2709,Z6734,Z2709,Z2709⟩,⟨Z3651,Z7513,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3726,(R (R Z7632 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R Z940 u23 23),(R Z4787 u78 78),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u68 Z1853 68),(R Z5662 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),Z6784,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z175,(R Z3947 u112 112),Z7827,Z175⟩,⟨(R Z1128 u94 94),(R Z4892 u78 78),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2046,Z5862,Z2046,Z2046⟩,⟨(R u57 Z2922 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4301,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1329,Z5189,Z1329,Z1329⟩,⟨(R u106 Z2271 106),(R Z6194 u94 94),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7171 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z667,(R Z4544 u103 103),Z667,Z667⟩,⟨Z1566,(R (R Z5458 u91 91) u103 103),Z1566,Z1566⟩,⟨Z2599,Z6510,Z2599,Z2599⟩,⟨Z3472,Z7384,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R (R Z7704 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R (R Z4808 u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1929,Z5699,Z1929,Z1929⟩,⟨(R u117 Z2780 117),(R Z6845 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z238,(R (R Z4005 u78 78) u103 103),(R (R Z7845 u64 64) u128 128),Z238⟩,⟨(R u87 Z1178 87),Z5084,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u106 Z2175 106),Z5978,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2972 u42 42),Z7028,(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4342 u91 91) u112 112),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1366,Z5338,Z1366,Z1366⟩,⟨Z2363,Z6278,Z2363,Z2363⟩,⟨(R Z3233 u64 64),(R Z7217 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4658 u112 112),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5498 u91 91),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2649,Z6634,Z2649,Z2649⟩,⟨Z3568,(R Z7450 u94 94),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3827,(R Z7754 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4840 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1962,(R Z5747 u103 103),Z1962,Z1962⟩,⟨(R u53 Z2818 53),(R (R Z6880 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4042 u78 78),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u96 Z1219 96),(R Z5104 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2196,Z6042,Z2196,Z2196⟩,⟨(R u57 Z3010 57),Z7070,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4394 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1438 96),(R Z5401 u112 112),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u15 Z2419 15),(R (R Z6347 u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3341,(R (R Z7271 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z731 15),Z4683,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 Z1752 106),Z5531,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2679,Z6694,Z2679,Z2679⟩,⟨Z3596,Z7479,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3868,Z7784,(R u4 Z158 4)⟩,⟨Z1093,(R (R Z4869 u78 78) u112 112),Z1093,Z1093⟩,⟨Z1984,(R Z5844 u112 112),Z1984,Z1984⟩,⟨Z2895,Z6914,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z366 68),Z4170,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z5163,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,Z6114,Z2235,Z2235⟩,⟨(R Z3074 u64 64),(R (R Z7127 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u109 Z645 109),Z4496,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5417,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2477 u64 64),Z6426,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3415,(R (R Z7291 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z877,Z4732,Z877,Z877⟩,⟨Z1815,(R Z5571 u112 112),Z1815,Z1815⟩,⟨Z2715,Z6745,Z2715,Z2715⟩,⟨Z3680,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,(R (R Z7659 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R Z967 u91 91),(R Z4793 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1860 68),Z5676,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6791,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u1 Z182 1),Z3963,Z7833,(R u1 Z182 1)⟩,⟨(R u87 Z1160 87),(R Z4896 u78 78),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2055,Z5866,Z2055,Z2055⟩,⟨(R u121 Z2934 121),(R Z6992 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z440,Z4305,Z440,Z440⟩,⟨(R Z1337 u94 94),(R Z5321 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u106 Z2282 106),Z6218,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3179 u64 64),Z7179,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z671,(R Z4552 u103 103),Z671,Z671⟩,⟨(R u96 Z1583 96),(R Z5476 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2607,(R (R Z6530 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3495,(R (R Z7394 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R (R Z7726 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R (R Z4812 u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,Z5705,Z1937,Z1937⟩,⟨(R u117 Z2784 117),Z6853,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z251,(R Z4015 u78 78),(R (R Z7851 u64 64) u128 128),Z251⟩,⟨Z1182,(R Z5088 u91 91),Z1182,Z1182⟩,⟨(R u106 Z2180 106),Z5994,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2976 121),(R (R Z7035 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4356 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1398,(R Z5356 u112 112),Z1398,Z1398⟩,⟨(R u109 (R u106 Z2379 106) 109),Z6298,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7235,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4665 u112 112),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1689 65),(R Z5504 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,(R (R Z6650 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3577,Z7458,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3831,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4845 u78 78),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1966,(R Z5799 u112 112),Z1966,Z1966⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6886,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4046 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1228 96),Z5111,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2210,Z6058,Z2210,Z2210⟩,⟨(R u57 Z3014 57),Z7077,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4404,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1450,Z5405,Z1450,Z1450⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z6362 u94 94),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3355,Z7276,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z767 15),Z4694,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1770,(R Z5539 u103 103),Z1770,Z1770⟩,⟨Z2690,(R (R Z6710 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3633,Z7483,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3876,(R (R Z7795 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1103,(R Z4873 u78 78),Z1103,Z1103⟩,⟨Z2001,(R Z5849 u112 112),Z2001,Z2001⟩,⟨Z2904,Z6923,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z373 68),Z4182,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1300,(R Z5176 u112 112),Z1300,Z1300⟩,⟨(R Z2239 u105 105),(R Z6130 u94 94),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3088,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z655,Z4504,Z655,Z655⟩,⟨Z1505,(R Z5425 u91 91),Z1505,Z1505⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6446 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,Z7303,Z3422,Z3422⟩⟩,⟨⟨Z897,(R Z4756 u78 78),Z897,Z897⟩,⟨(R u4 Z1822 4),Z5576,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),(R Z6754 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3686,(R (R Z7560 u64 64) u128 128),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R (R Z7677 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R Z4797 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,(R Z5689 u112 112),Z1871,Z1871⟩,⟨(R u53 Z2756 53),Z6799,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3988 u78 78),Z7837,(R u65 Z208 65)⟩,⟨(R u87 Z1164 87),(R Z4900 u78 78),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R (R Z2077 u103 103) u112 112),Z5870,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z7006,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R Z466 u42 42),Z4310,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1343,(R Z5326 u91 91),Z1343,Z1343⟩,⟨(R u109 Z2325 109),Z6234,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3183,Z7190,Z3183,Z3183⟩⟩,⟨⟨Z676,Z4604,Z676,Z676⟩,⟨(R u96 Z1638 96),(R (R Z5490 u91 91) u112 112),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2613,(R Z6546 u94 94),Z2613,Z2613⟩,⟨Z3534,(R (R Z7422 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3797,(R Z7736 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4819 u78 78) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1947,(R Z5723 u103 103),Z1947,Z1947⟩,⟨(R u117 Z2788 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z264,(R Z4026 u78 78),Z264,Z264⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z5095 u91 91) u112 112),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6014,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7049,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4366 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1415 u32 32),(R (R Z5366 u103 103) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2401,Z6322,Z2401,Z2401⟩,⟨(R Z3263 u125 125),(R Z7248 u94 94),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4670 u112 112),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1718,(R Z5521 u103 103),Z1718,Z1718⟩,⟨Z2667,Z6666,Z2667,Z2667⟩,⟨Z3583,Z7470,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3854,(R Z7764 u94 94),(R u4 Z146 4)⟩,⟨Z1078,(R (R Z4850 u78 78) u103 103),Z1078,Z1078⟩,⟨Z1970,Z5812,Z1970,Z1970⟩,⟨Z2859,(R (R Z6900 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z345 4),(R Z4130 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1244 57),Z5129,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2220,Z6082,Z2220,Z2220⟩,⟨(R u121 Z3028 121),(R (R Z7081 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4418,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1471,Z5409,Z1471,Z1471⟩,⟨Z2459,Z6382,Z2459,Z2459⟩,⟨Z3375,Z7281,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),Z4714,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,Z5555,Z1787,Z1787⟩,⟨Z2698,Z6727,Z2698,Z2698⟩,⟨Z3642,(R (R Z7488 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3880,(R (R Z7807 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1115,(R (R Z4884 u78 78) u112 112),Z1115,Z1115⟩,⟨Z2033,Z5853,Z2033,Z2033⟩,⟨(R Z2909 u128 128),Z6934,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z384,Z4266,Z384,Z384⟩,⟨Z1311,Z5180,Z1311,Z1311⟩,⟨Z2248,Z6154,Z2248,Z2248⟩,⟨Z3098,(R (R Z7151 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z659,Z4512,Z659,Z659⟩,⟨Z1509,(R Z5429 u91 91),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6470,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3458,(R (R Z7331 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z911,(R Z4762 u78 78),Z911,Z911⟩,⟨(R u4 Z1831 4),Z5582,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),Z6761,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3696,(R Z7578 u94 94),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3722,(R (R Z7617 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z917,(R Z4767 u78 78),Z917,Z917⟩,⟨(R u4 Z1838 4),(R (R Z5656 u103 103) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3885,Z7824,(R u68 Z172 68)⟩,⟨Z1125,(R Z4889 u78 78),Z1125,Z1125⟩,⟨Z2042,Z5859,Z2042,Z2042⟩,⟨(R u57 Z2917 57),Z6943,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4291,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,Z5186,Z1317,Z1317⟩,⟨(R Z2266 u42 42),Z6178,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3103 u128 128),(R (R Z7166 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z664,(R Z4538 u103 103),Z664,Z664⟩,⟨Z1520,(R Z5450 u91 91),Z1520,Z1520⟩,⟨Z2582,(R (R Z6491 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3467,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R Z7688 u94 94),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R (R Z4804 u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5694,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2761 53),(R Z6839 u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3996 u78 78),(R (R Z7842 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u87 Z1174 87),Z5074,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R Z2082 u112 112),Z5966,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2951 57),Z7025,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z493,(R (R Z4326 u91 91) u103 103),Z493,Z493⟩,⟨Z1363,Z5335,Z1363,Z1363⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6266,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨(R (R Z3209 u94 94) u125 125),Z7199,(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4650 u112 112),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5495 u91 91),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2645,Z6578,Z2645,Z2645⟩,⟨Z3563,(R Z7447 u94 94),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3809,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4824 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1957,(R (R Z5737 u103 103) u112 112),Z1957,Z1957⟩,⟨(R u53 Z2808 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4039 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R Z5100 u91 91),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2191,Z6030,Z2191,Z2191⟩,⟨(R u57 Z3001 57),Z7062,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4380 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1433 96),(R Z5398 u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u15 Z2410 15),Z6342,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3335,Z7261,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z728 15),Z4680,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1744,Z5528,Z1744,Z1744⟩,⟨Z2675,Z6682,Z2675,Z2675⟩,⟨Z3593,Z7476,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3862,Z7778,(R u4 Z155 4)⟩,⟨Z1088,(R (R Z4856 u78 78) u103 103),Z1088,Z1088⟩,⟨Z1975,(R Z5841 u112 112),Z1975,Z1975⟩,⟨(R Z2885 u64 64),Z6908,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4162 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),(R Z5142 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2225,Z6102,Z2225,Z2225⟩,⟨Z3052,(R (R Z7117 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z611 15),(R Z4488 u112 112),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1487,Z5414,Z1487,Z1487⟩,⟨Z2469,Z6406,Z2469,Z2469⟩,⟨Z3385,Z7287,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z851 65),Z4726,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,(R Z5568 u112 112),Z1805,Z1805⟩,⟨Z2710,(R Z6738 u94 94),Z2710,Z2710⟩,⟨Z3671,Z7516,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3727,(R (R Z7642 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R Z942 u23 23),(R (R Z4788 u78 78) u103 103),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u68 Z1854 68),(R Z5673 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),Z6787,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3950,(R (R Z7829 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u87 Z1156 87),(R Z4893 u78 78),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2047,Z5863,Z2047,Z2047⟩,⟨(R u57 Z2929 57),Z6979,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4302,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1334,Z5190,Z1334,Z1334⟩,⟨(R u106 Z2272 106),Z6206,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7172 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z668,(R Z4546 u103 103),Z668,Z668⟩,⟨(R u15 Z1569 15),(R (R Z5460 u91 91) u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2601,Z6514,Z2601,Z2601⟩,⟨Z3488,Z7385,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,Z7712,(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R (R Z4809 u78 78) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1931,Z5702,Z1931,Z1931⟩,⟨(R u117 Z2781 117),(R Z6846 u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z248,(R (R Z4007 u78 78) u103 103),(R (R Z7847 u64 64) u128 128),Z248⟩,⟨(R u87 Z1179 87),Z5085,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u106 Z2176 106),Z5982,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2973 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z517,(R (R Z4344 u91 91) u112 112),Z517,Z517⟩,⟨Z1367,Z5339,Z1367,Z1367⟩,⟨Z2364,Z6286,Z2364,Z2364⟩,⟨(R Z3234 u64 64),Z7224,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4660 u112 112),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1659,(R Z5499 u91 91),Z1659,Z1659⟩,⟨Z2658,Z6638,Z2658,Z2658⟩,⟨Z3572,(R Z7451 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3828,(R Z7755 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4842 u78 78) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,(R Z5748 u103 103),Z1963,Z1963⟩,⟨(R u53 Z2820 53),(R (R Z6882 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z304 u23 23),(R Z4043 u78 78),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u96 Z1222 96),(R Z5108 u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2198,Z6046,Z2198,Z2198⟩,⟨(R u57 Z3011 57),(R Z7072 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4396 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1439 96),(R Z5402 u112 112),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u15 Z2420 15),Z6350,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3351,Z7273,Z3351,Z3351⟩⟩,⟨⟨Z758,Z4686,Z758,Z758⟩,⟨(R u106 Z1755 106),(R (R Z5535 u103 103) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2681,(R (R Z6698 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3613,Z7480,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3873,(R (R Z7786 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1098,(R Z4870 u78 78),Z1098,Z1098⟩,⟨Z1986,(R Z5845 u112 112),Z1986,Z1986⟩,⟨Z2897,(R (R Z6916 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z367 68),Z4174,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1282 u91 91),(R Z5172 u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2236 u105 105),Z6118,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3075 u64 64),(R Z7128 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4498,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5419 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2478 u64 64),Z6430,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3417,(R (R Z7292 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z882,(R Z4752 u78 78),Z882,Z882⟩,⟨(R Z1816 u103 103),Z5572,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2716,(R (R Z6747 u64 64) u128 128),Z2716,Z2716⟩,⟨Z3682,(R (R Z7538 u64 64) u128 128),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3746,(R (R Z7666 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z970,(R Z4794 u78 78),Z970,Z970⟩,⟨(R u68 Z1862 68),Z5677,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,(R (R Z6792 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z202 65),(R Z3977 u78 78),Z7834,(R u65 Z202 65)⟩,⟨(R u87 Z1161 87),(R Z4897 u78 78),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2056,Z5867,Z2056,Z2056⟩,⟨(R u121 Z2936 121),(R Z6998 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z461,Z4306,Z461,Z461⟩,⟨Z1338,(R Z5323 u91 91),Z1338,Z1338⟩,⟨(R u106 Z2284 106),Z6222,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3180 u64 64),Z7184,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z672,(R Z4594 u112 112),Z672,Z672⟩,⟨(R u96 (R u87 Z1588 87) 96),(R Z5477 u91 91),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2608,(R Z6534 u94 94),Z2608,Z2608⟩,⟨Z3498,(R (R Z7396 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3789,(R (R Z7729 u64 64) u128 128),Z35⟩,⟨(R u68 Z1010 68),(R Z4814 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1939,Z5707,Z1939,Z1939⟩,⟨(R u117 Z2785 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z253,(R Z4016 u78 78),(R (R Z7852 u64 64) u128 128),Z253⟩,⟨Z1195,(R Z5090 u91 91),Z1195,Z1195⟩,⟨(R u106 Z2181 106),Z6002,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2977 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4358 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1403,Z5359,Z1403,Z1403⟩,⟨(R u109 (R u106 Z2380 106) 109),Z6302,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7237 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4666 u112 112),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u65 Z1698 65),(R Z5505 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2662,Z6654,Z2662,Z2662⟩,⟨Z3579,(R (R Z7460 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3837,(R Z7759 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4846 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1967,(R Z5801 u112 112),Z1967,Z1967⟩,⟨(R u117 Z2843 117),(R Z6891 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4047 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1235,Z5112,Z1235,Z1235⟩,⟨Z2212,(R Z6062 u94 94),Z2212,Z2212⟩,⟨(R u57 Z3015 57),Z7078,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4406,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1455,Z5406,Z1455,Z1455⟩,⟨Z2455,Z6370,Z2455,Z2455⟩,⟨Z3357,(R (R Z7277 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z771,Z4697,Z771,Z771⟩,⟨Z1771,(R Z5540 u103 103),Z1771,Z1771⟩,⟨Z2693,Z6713,Z2693,Z2693⟩,⟨Z3635,Z7484,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3877,(R (R Z7796 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1105,(R Z4874 u78 78),Z1105,Z1105⟩,⟨Z2003,(R Z5850 u112 112),Z2003,Z2003⟩,⟨(R Z2906 u128 128),Z6928,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z377 68),Z4186,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1302,(R Z5177 u112 112),Z1302,Z1302⟩,⟨(R Z2241 u105 105),Z6142,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3092,Z7141,Z3092,Z3092⟩⟩,⟨⟨Z656,Z4505,Z656,Z656⟩,⟨Z1506,(R Z5426 u91 91),Z1506,Z1506⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6450,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3424,Z7304,Z3424,Z3424⟩⟩,⟨⟨Z899,(R (R Z4757 u78 78) u103 103),Z899,Z899⟩,⟨(R u4 Z1825 4),Z5577,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),Z6755,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3690,(R (R Z7565 u64 64) u128 128),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R (R Z7681 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),(R Z4798 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1874 53),(R Z5690 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z3989 u78 78) u91 91),Z7838,(R u65 Z212 65)⟩,⟨(R u87 Z1165 87),(R Z4901 u78 78),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R (R Z2078 u103 103) u112 112),Z5871,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z2946,(R (R Z7008 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z469,Z4311,Z469,Z469⟩,⟨Z1346,Z5328,Z1346,Z1346⟩,⟨(R u109 Z2336 109),Z6238,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7192 u94 94),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4612,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1640 96),(R (R Z5491 u91 91) u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2623,(R Z6550 u94 94),Z2623,Z2623⟩,⟨Z3546,Z7431,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3801,(R Z7737 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4820 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1948,(R Z5724 u103 103),Z1948,Z1948⟩,⟨(R u117 Z2789 117),Z6870,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z270,(R Z4027 u78 78),Z270,Z270⟩,⟨(R Z1208 u32 32),(R Z5096 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6018,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R u121 Z2981 121),Z7050,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4368 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1419 u32 32),(R Z5369 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2406,Z6326,Z2406,Z2406⟩,⟨Z3323,(R Z7251 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z722 15),(R Z4672 u112 112),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1734 u42 42),Z5523,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2668,(R (R Z6669 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3585,Z7471,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3858,(R (R (R Z7765 u64 64) u94 94) u128 128),(R u4 Z147 4)⟩,⟨Z1079,(R (R (R Z4852 u78 78) u103 103) u112 112),Z1079,Z1079⟩,⟨Z1971,Z5813,Z1971,Z1971⟩,⟨Z2878,Z6901,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z346 4),Z4134,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1245 57),(R Z5131 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2221,Z6086,Z2221,Z2221⟩,⟨(R u121 Z3036 121),Z7086,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4472 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1472,Z5410,Z1472,Z1472⟩,⟨Z2461,Z6386,Z2461,Z2461⟩,⟨Z3376,(R (R Z7282 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z840 65),Z4716,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z5556,Z1788,Z1788⟩,⟨Z2703,(R (R Z6730 u64 64) u128 128),Z2703,Z2703⟩,⟨Z3644,(R (R Z7500 u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3881,(R (R Z7814 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1118,(R (R Z4885 u78 78) u112 112),Z1118,Z1118⟩,⟨Z2034,Z5855,Z2034,Z2034⟩,⟨(R Z2910 u128 128),(R Z6936 u94 94),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z387,Z4268,Z387,Z387⟩,⟨Z1312,Z5181,Z1312,Z1312⟩,⟨Z2249,Z6162,Z2249,Z2249⟩,⟨(R Z3099 u128 128),Z7155,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z660,(R Z4520 u103 103),Z660,Z660⟩,⟨Z1510,(R (R Z5443 u91 91) u103 103),Z1510,Z1510⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6478,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3462,(R (R Z7342 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z913,(R Z4763 u78 78),Z913,Z913⟩,⟨(R u4 Z1833 4),Z5583,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3706,(R (R Z7587 u64 64) u128 128),Z3706,Z3706⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37304 ok37304)
