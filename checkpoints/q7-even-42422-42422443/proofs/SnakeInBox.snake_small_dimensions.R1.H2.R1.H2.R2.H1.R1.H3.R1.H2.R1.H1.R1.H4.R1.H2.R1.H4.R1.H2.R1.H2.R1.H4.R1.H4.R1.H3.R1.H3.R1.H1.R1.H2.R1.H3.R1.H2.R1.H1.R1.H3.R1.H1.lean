import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s30091 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 990893082621181966) (lf 90117)) (node (lf 2617548835) (lf 8322285575) (lf 8560262142076933308496) (lf 2617548835)) (node (lf 1035945575462789254) (lf 1035923578652573742) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9224444023323630321834) (lf 138003474399246) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1187973) (lf 783713199668314119) (lf 999903580813508628) (lf 1187973)) (node (lf 11745468587) (lf 117653515976732) (lf 11745468587) (lf 11745468587)) (node (lf 44535523106831) (lf 102261024309302) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566549) (lf 124807187578918) (lf 8389566549) (lf 8389566549))) (node (node (lf 663569) (lf 1026916381478387758) (lf 846773497304055834) (lf 663569)) (node (lf 62125695688745) (lf 8456732700) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976533143) (lf 102263038115898) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260687) (lf 124809469542470) (lf 3260687) (lf 3260687))) (node (node (lf 14564139161) (lf 102263507550266) (lf 7674737344151785357360) (lf 14564139161)) (node (lf 12685107373) (lf 1026907584781385758) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076773038304280644) (lf 1035945570361720918) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277119) (lf 855787292689154060) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335429) (lf 3391869) (lf 6051207677487115059220) (lf 1335429)) (node (lf 125905692598437) (lf 126452293746693) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012103) (lf 1035923579323858990) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 1044959918052671508) (lf 1957999) (lf 1957999))) (node (node (lf 1812062219) (lf 86870345089054) (lf 6493947550754970746902) (lf 1812062219)) (node (lf 11068532857727317475340) (lf 102262903357468) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 101553310987325458780586000) (lf 1035945568885194806) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023641) (lf 124809335144496) (lf 2023641) (lf 2023641))) (node (node (lf 12013707411) (lf 5637570565) (lf 990896381961420826) (lf 12013707411)) (node (lf 3959857203) (lf 86866653511710) (lf 3959857203) (lf 3959857203)) (node (lf 12691760790363645214744) (lf 1035940072803582028) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3375389) (lf 127558584352872) (lf 3375389) (lf 3375389))) (node (node (lf 120409073868947) (lf 9060384846) (lf 122060556140600) (lf 120409073868947)) (node (lf 12819325087) (lf 981879282806997036) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563847118798918) (lf 125352782102624) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359055) (lf 990906276626694156) (lf 3359055) (lf 3359055)))) (node (node (node (lf 565253) (lf 94560953008133) (lf 846766899831537684) (lf 565253)) (node (lf 8486285992611741450374) (lf 86868935032860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 963882476215304244) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510992464) (lf 138003608682518) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81000834017446539126980612) (lf 94563637493765) (lf 999890386807996438) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 119852807913500) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134467) (lf 8322416694) (lf 14430134467) (lf 14430134467)) (node (lf 2056411) (lf 107764756799556) (lf 2056411) (lf 2056411))) (node (node (lf 10000416900) (lf 8321925125) (lf 120958896865316) (lf 10000416900)) (node (lf 34638307680279) (lf 86869740535838) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245066907) (lf 125352782102606) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 7231790286609372577804) (lf 3162407) (lf 3162407))) (node (node (lf 2080563215) (lf 8926494804) (lf 1044953873423073368) (lf 2080563215)) (node (lf 14161584323) (lf 8412697176895033917484) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227497) (lf 666609717308719116) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227993) (lf 846759202847375374) (lf 3227993) (lf 3227993)))) (node (node (node (lf 335879) (lf 6442680325) (lf 7674674278363839266836) (lf 335879)) (node (lf 11879653543) (lf 95665833492508) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301381) (lf 117655261069364) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023669) (lf 1044959918455324698) (lf 2023669) (lf 2023669))) (node (node (lf 96217938927759) (lf 94566926499884) (lf 999906879482658838) (lf 96217938927759)) (node (lf 97318524510351) (lf 119855089664028) (lf 97318524510351) (lf 97318524510351)) (node (lf 47834326425623) (lf 102263037788218) (lf 47834326425623) (lf 47834326425623)) (node (lf 3416479) (lf 1022425979815510078) (lf 3416479) (lf 3416479))) (node (node (lf 1253401) (lf 9060483126) (lf 7674701309857208188966) (lf 1253401)) (node (lf 11585104751532957909034) (lf 86869740732446) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967062686) (lf 8456503380) (lf 14967062686) (lf 14967062686)) (node (lf 3522869) (lf 7969687071156861091852) (lf 3522869) (lf 3522869))) (node (node (lf 999886538786652302) (lf 1035947767908483077) (lf 7674737355146901635140) (lf 999886538786652302)) (node (lf 1026932878448541828) (lf 95665833541678) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811083) (lf 124809469067276) (lf 811083) (lf 811083)) (node (lf 3375461) (lf 999883789201260558) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 90119) (lf 3457393) (lf 7969849201842958352398) (lf 90119)) (node (lf 12013838499) (lf 9060728928) (lf 1044956074325377112) (lf 12013838499)) (node (lf 5436416071) (lf 95665833803822) (lf 5436416071) (lf 5436416071)) (node (lf 7584194637) (lf 1022408384810631188) (lf 7584194637) (lf 7584194637))) (node (node (lf 1253521) (lf 86870344515614) (lf 7674737328758622568468) (lf 1253521)) (node (lf 11745452195) (lf 126450682740764) (lf 11745452195) (lf 11745452195)) (node (lf 12322920481182758518798) (lf 112157702848566) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7852433461) (lf 124809335062566) (lf 7852433461) (lf 7852433461))) (node (node (lf 14026940559) (lf 95666438111278) (lf 7010591495007622332442) (lf 14026940559)) (node (lf 11215841098488869093392) (lf 8412490003615593103390) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8191327264458147414166) (lf 112158642389068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195157) (lf 124809335406672) (lf 3195157) (lf 3195157))) (node (node (lf 50029859676187) (lf 102262903357445) (lf 990910677089189936) (lf 50029859676187)) (node (lf 34638576148511) (lf 86869741010974) (lf 34638576148511) (lf 34638576148511)) (node (lf 130307766132901) (lf 117656200904790) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195205) (lf 1044938477039058956) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 3506557) (lf 7969669061156398088212) (lf 1597575)) (node (lf 1026915284114751620) (lf 8926494832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564335817) (lf 95665968349230) (lf 14564335817) (lf 14564335817)) (node (lf 7584210991) (lf 1022413882503069718) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 86870345105438) (lf 7305604289999667413014) (lf 13624254603)) (node (lf 103915728511141) (lf 112156629106716) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912656949392) (lf 119854284357686) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007257) (lf 124807187726392) (lf 2007257) (lf 2007257))) (node (node (lf 14161207443) (lf 117653515960327) (lf 990906277566218266) (lf 14161207443)) (node (lf 102266595197074) (lf 86868935213086) (lf 102266595197074) (lf 102266595197074)) (node (lf 14564384921) (lf 8322187342) (lf 14564384921) (lf 14564384921)) (node (lf 3522845) (lf 7305550241306580729868) (lf 3522845) (lf 3522845))) (node (node (lf 981886983952621714) (lf 7516831751) (lf 120959031279678) (lf 981886983952621714)) (node (lf 1564861) (lf 94566321930284) (lf 1564861) (lf 1564861)) (node (lf 135805324288167) (lf 8456634464) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490127) (lf 122060555780108) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1613957) (lf 8925904924) (lf 990882087907393556) (lf 1613957)) (node (lf 1384489) (lf 94561624227868) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 6443089972) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312604388730732592) (lf 1022413882771505178) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 774698310208405636) (lf 94566926254124) (lf 7674674279463350894614) (lf 774698310208405636)) (node (lf 26941189349391) (lf 7516880924) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933972369477) (lf 918836585008037946) (lf 48933972369477) (lf 48933972369477)) (node (lf 208915598884980) (lf 114361826566224) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 84022336846697872777953286) (lf 8456142855) (lf 999913477492047908) (lf 84022336846697872777953286)) (node (lf 93696104730988573316399126) (lf 8043618172535514284062) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029609626) (lf 8456634446) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309863) (lf 8559955859918876213260) (lf 3309863) (lf 3309863))) (node (node (lf 34636696838159) (lf 8926511188) (lf 7674728344649111994430) (lf 34636696838159)) (node (lf 1613893) (lf 94566456492076) (lf 1613893) (lf 1613893)) (node (lf 15638257893) (lf 1022407284762116108) (lf 15638257893) (lf 15638257893)) (node (lf 3359067) (lf 7674521152677973508110) (lf 3359067) (lf 3359067)))) (node (node (node (lf 335877) (lf 7516422149) (lf 8560117993903508357140) (lf 335877)) (node (lf 12416524453) (lf 5637570588) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301325) (lf 119854284357684) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023651) (lf 103365099675684) (lf 2023651) (lf 2023651))) (node (node (lf 783705509597364358) (lf 95666437537838) (lf 990906277297782806) (lf 783705509597364358)) (node (lf 131403519221903) (lf 7516979228) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110882003) (lf 981886979791339578) (lf 122610110882003) (lf 122610110882003)) (node (lf 3211529) (lf 138003474792510) (lf 3211529) (lf 3211529))) (node (node (lf 5972893719) (lf 8926396470) (lf 990910676418101286) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 86867861733406) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859683) (lf 126452293746772) (lf 1859683) (lf 1859683)) (node (lf 3211577) (lf 7010510422517748121612) (lf 3211577) (lf 3211577))) (node (node (lf 8191210140077751713934) (lf 125351037239301) (lf 990906280384790596) (lf 8191210140077751713934)) (node (lf 56630687899719) (lf 95663954509870) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958125) (lf 1022401787338113038) (lf 1958125) (lf 1958125)) (node (lf 3506533) (lf 990882087504740366) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 990900779202691086) (lf 155659)) (node (lf 8338730055520019054755) (lf 125351842578439) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 963865986225324078) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 124807187431444) (lf 7315693613) (lf 7315693613))) (node (node (lf 1646745) (lf 86870478979102) (lf 8560226080294565445652) (lf 1646745)) (node (lf 12550758539) (lf 918836583665713180) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434573) (lf 7516831798) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523800631) (lf 1022418282294476848) (lf 8523800631) (lf 8523800631))) (node (node (lf 936845489248256140) (lf 3624304645) (lf 882808891392950298) (lf 936845489248256140)) (node (lf 11879702701) (lf 783713200205316126) (lf 11879702701) (lf 11879702701)) (node (lf 9076798001593970114710) (lf 963882478765523020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162391) (lf 124809335472216) (lf 3162391) (lf 3162391))) (node (node (lf 50031738707979) (lf 112156629106695) (lf 120958897029176) (lf 50031738707979)) (node (lf 69823216705567) (lf 6862972516317008347180) (lf 69823216705567) (lf 69823216705567)) (node (lf 134705543946405) (lf 8486529214475047567450) (lf 134705543946405) (lf 134705543946405)) (node (lf 3342661) (lf 999903580276637708) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 3408255) (lf 6493947549655459119124) (lf 1335443)) (node (lf 30239724199971) (lf 8456634375) (lf 30239724199971) (lf 30239724199971)) (node (lf 1663051) (lf 8321941556) (lf 1663051) (lf 1663051)) (node (lf 8523735119) (lf 1022421579084578838) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624369291) (lf 94561490010117) (lf 999883789738131478) (lf 13624369291)) (node (lf 130304007577741) (lf 117653516173340) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912656949392) (lf 8322285622) (lf 114912656949392) (lf 114912656949392)) (node (lf 1908921) (lf 1022431476971077688) (lf 1908921) (lf 1908921))) (node (node (lf 1220629) (lf 8926265396) (lf 6789194542823244169252) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 918821190502891550) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1558312547387064346) (lf 117656066375758) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3277089) (lf 5534689831825006821388) (lf 3277089) (lf 3277089))) (node (node (lf 1946378253) (lf 9060728910) (lf 122058945560644) (lf 1946378253)) (node (lf 12685090993) (lf 837764097147093036) (lf 12685090993) (lf 12685090993)) (node (lf 9076870068535266394278) (lf 125352782299236) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391829) (lf 6493920524759159963662) (lf 3391829) (lf 3391829)))) (node (node (node (lf 319495) (lf 9060139036) (lf 6789194534027151147028) (lf 319495)) (node (lf 7046766631) (lf 981879282806915100) (lf 7046766631) (lf 7046766631)) (node (lf 100344827885064449117683724) (lf 117653516222516) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 958515) (lf 1022421579353014298) (lf 958515) (lf 958515))) (node (node (lf 918828891648401540) (lf 1026915279751708679) (lf 120958896750614) (lf 918828891648401540)) (node (lf 34637904994319) (lf 1026938369496236060) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544308436063486623812) (lf 963872580610670650) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1720444884832141422) (lf 14765490275) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 118207768879251) (lf 8926117942) (lf 6789194543922755797030) (lf 118207768879251)) (node (lf 11511025036863824265240) (lf 837756400565698590) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810650) (lf 117656200593492) (lf 1810650) (lf 1810650)) (node (lf 3178801) (lf 7010438364923710062604) (lf 3178801) (lf 3178801))) (node (node (lf 105014032031887) (lf 117656670568534) (lf 990906279982137406) (lf 105014032031887)) (node (lf 97926090784102505085681668) (lf 1035922480617537580) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1049465172316979368) (lf 103363489062924) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490139) (lf 6493947546356924235790) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598033) (lf 8321728517) (lf 972880883537870868) (lf 598033)) (node (lf 15637881001) (lf 126450682724380) (lf 15637881001) (lf 15637881001)) (node (lf 130305886822541) (lf 125352782102580) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 1022425978070679588) (lf 2056403) (lf 2056403))) (node (node (lf 1140973581) (lf 837765192095219719) (lf 999917874599100438) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 125351842578460) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804653084887) (lf 102262903668794) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326217) (lf 1022431477776384068) (lf 3326217) (lf 3326217))) (node (node (lf 466969) (lf 8926494774) (lf 8560118009296671146032) (lf 466969)) (node (lf 103916399583387) (lf 963857189998084126) (lf 103916399583387) (lf 103916399583387)) (node (lf 811043) (lf 981902374833176662) (lf 811043) (lf 811043)) (node (lf 3359035) (lf 7231916387398939181068) (lf 3359035) (lf 3359035))) (node (node (lf 6509813785) (lf 126450683084805) (lf 122060556238916) (lf 6509813785)) (node (lf 98531217785703672605851654) (lf 837765194645454894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941675) (lf 1022418280012775438) (lf 1941675) (lf 1941675)) (node (lf 3457383) (lf 999890386271125518) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 990910674807488526) (lf 548899)) (node (lf 88253503491431971867082756) (lf 126451354222597) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047159881) (lf 95665028595758) (lf 7047159881) (lf 7047159881)) (node (lf 15906676941) (lf 1022431474555158548) (lf 15906676941) (lf 15906676941))) (node (node (lf 1006739467) (lf 1035914782559158277) (lf 1044956069761974292) (lf 1006739467)) (node (lf 24741897609229) (lf 981886979388424220) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 6443139126) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023655) (lf 1022424879364341808) (lf 2023655) (lf 2023655))) (node (node (lf 5570207763) (lf 112155286732805) (lf 1044938477978583066) (lf 5570207763)) (node (lf 11879686289) (lf 783713204902936606) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348761) (lf 112157703012428) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293463) (lf 15235530972) (lf 3293463) (lf 3293463))) (node (node (lf 120407194820755) (lf 112158508154885) (lf 990896383974686776) (lf 120407194820755)) (node (lf 69823216607263) (lf 1026915279751774252) (lf 69823216607263) (lf 69823216607263)) (node (lf 9003056068993060733092) (lf 119855224062042) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342663) (lf 7674737324360576057356) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 3539327) (lf 7674539170375017906196) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 86864908501020) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5167996939) (lf 102261024309300) (lf 5167996939) (lf 5167996939)) (node (lf 16040902830) (lf 1022435872735952918) (lf 16040902830) (lf 16040902830))) (node (node (lf 42333143965709) (lf 918828887084204037) (lf 999889287296352278) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 7516831772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704933443) (lf 125352647884854) (lf 5704933443) (lf 5704933443)) (node (lf 1024123) (lf 124809469427768) (lf 1024123) (lf 1024123))) (node (node (lf 83418980732527781374738436) (lf 126450682724359) (lf 7010591500505180471332) (lf 83418980732527781374738436)) (node (lf 34638441930791) (lf 86867861487646) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610379350219) (lf 125351037239374) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195173) (lf 6493920523659648335884) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 126450682986501) (lf 122059750867024) (lf 1302559)) (node (lf 104466222612656) (lf 94566456393772) (lf 104466222612656) (lf 104466222612656)) (node (lf 62129454243941) (lf 8456732784) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424599) (lf 990873291411587086) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1368199) (lf 5234720775) (lf 7674638249566820237332) (lf 1368199)) (node (lf 3825606697) (lf 94566456066076) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301387) (lf 8322187316) (lf 121510062301387) (lf 121510062301387)) (node (lf 811091) (lf 1022431474957811738) (lf 811091) (lf 811091))) (node (node (lf 81604190059559036492267526) (lf 94565516541957) (lf 990896381692985366) (lf 81604190059559036492267526)) (node (lf 91277957880799342247591950) (lf 117656200593436) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12544308436063486509076) (lf 102261024522298) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 14093884496544902529086) (lf 15235530940) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7895918115861830975622) (lf 117653515976711) (lf 990893084231794726) (lf 7895918115861830975622)) (node (lf 1515689) (lf 86867861684254) (lf 1515689) (lf 1515689)) (node (lf 122610245099679) (lf 125351037239380) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309873) (lf 6493947545257412608012) (lf 3309873) (lf 3309873))) (node (node (lf 122606218043535) (lf 117656200593413) (lf 999917877283455038) (lf 122606218043535)) (node (lf 125907840344261) (lf 94566456721452) (lf 125907840344261) (lf 125907840344261)) (node (lf 892971) (lf 1022425976460066828) (lf 892971) (lf 892971)) (node (lf 3408225) (lf 7305604285601620901902) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1187975) (lf 8455946245) (lf 7231979442191768993812) (lf 1187975)) (node (lf 3959791659) (lf 102258474139676) (lf 3959791659) (lf 3959791659)) (node (lf 8707800064226900869260) (lf 8456634420) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1728691) (lf 1044959919126413348) (lf 1728691) (lf 1728691))) (node (node (lf 139277) (lf 95666437783598) (lf 7010501423015074758682) (lf 139277)) (node (lf 8781505959783715618958) (lf 126452159528988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976631495) (lf 1035930177198932026) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293453) (lf 1044959921273897028) (lf 3293453) (lf 3293453))) (node (node (lf 12416393367) (lf 9060728886) (lf 122058408591408) (lf 12416393367)) (node (lf 9224227824150620029082) (lf 86868935573534) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859747) (lf 117656066457686) (lf 1859747) (lf 1859747)) (node (lf 3506491) (lf 7010591487311040937996) (lf 3506491) (lf 3506491))) (node (node (lf 1297053187236364304) (lf 7516979207) (lf 999917877820325958) (lf 1297053187236364304)) (node (lf 127008023044291) (lf 918829986730311726) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859787) (lf 1022425976594284558) (lf 1859787) (lf 1859787)) (node (lf 3260777) (lf 7674638246268285353998) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 120958896685070) (lf 155653)) (node (lf 87650737709102135901454371) (lf 9060712544) (lf 122060556337232) (lf 87650737709102135901454371)) (node (lf 1035945575395639430) (lf 95665028448302) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 124809469083662) (lf 1941613) (lf 1941613))) (node (node (lf 1253509) (lf 86864908500997) (lf 8560145015501272629268) (lf 1253509)) (node (lf 11611234467) (lf 119852807667740) (lf 11611234467) (lf 11611234467)) (node (lf 12322920481182758551622) (lf 1035930175722176566) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389566517) (lf 1022421580158320678) (lf 8389566517) (lf 8389566517))) (node (node (lf 5436219409) (lf 1035923578652311557) (lf 7010555466210603302938) (lf 5436219409)) (node (lf 62125695688721) (lf 774706000816341022) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804653068439) (lf 112156629123148) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293455) (lf 1044959921408114758) (lf 3293455) (lf 3293455))) (node (node (lf 972878684850667668) (lf 102261024309253) (lf 990906279042613296) (lf 972878684850667668)) (node (lf 12685099180) (lf 1026907584915603486) (lf 12685099180) (lf 12685099180)) (node (lf 107598678076773038304280612) (lf 1035945570495938646) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3350935) (lf 936852085981970444) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138823) (lf 3416479) (lf 6493929535256949604372) (lf 1138823)) (node (lf 774711505958748292) (lf 126452763705446) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14027399365) (lf 1035923580263383086) (lf 14027399365) (lf 14027399365)) (node (lf 7584211047) (lf 1022401787874983958) (lf 7584211047) (lf 7584211047))) (node (node (lf 9597722763) (lf 86869740339207) (lf 846761402407534614) (lf 9597722763)) (node (lf 97318390292621) (lf 102263037575196) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901283135817486237712) (lf 117655261069366) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023609) (lf 138003474677808) (lf 2023609) (lf 2023609))) (node (node (lf 14161191059) (lf 8926167092) (lf 999903581216161818) (lf 14161191059)) (node (lf 3959873587) (lf 86867056164894) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438467608) (lf 112158508449868) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3391773) (lf 6124958620587021942796) (lf 3391773) (lf 3391773))) (node (node (lf 120409073868939) (lf 6443089927) (lf 1044956072177893432) (lf 120409073868939)) (node (lf 12819226783) (lf 94564442882092) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563847118798886) (lf 126452159529056) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408207) (lf 999913475881435148) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1155205) (lf 95666437472284) (lf 7010501419716539875348) (lf 1155205)) (node (lf 1035920284480454790) (lf 86869740339228) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504387) (lf 112156629106740) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510992432) (lf 1044959918186889238) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81000834017453136398098436) (lf 94566926155820) (lf 7010555464011580047382) (lf 81000834017453136398098436)) (node (lf 8707709976289488437388) (lf 6443139100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 8456634422) (lf 14430134419) (lf 14430134419)) (node (lf 2056379) (lf 124807724630084) (lf 2056379) (lf 2056379))) (node (node (lf 10201768068) (lf 8926494772) (lf 122058408493092) (lf 10201768068)) (node (lf 34638307581975) (lf 86869874753566) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 126451354222670) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 7674512144379207122956) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 8322187271) (lf 14899970236) (lf 4228112407)) (node (lf 13624729795) (lf 981879284283686956) (lf 13624729795) (lf 13624729795)) (node (lf 13282128667113555558440) (lf 1022398488668962828) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3277145) (lf 7010438366023221690382) (lf 3277145) (lf 3277145)))) (node (node (node (lf 598023) (lf 8926265372) (lf 7969822183543728963604) (lf 598023)) (node (lf 12416524455) (lf 95665967710236) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323589) (lf 117656066375732) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007267) (lf 1022408385884373028) (lf 2007267) (lf 2007267))) (node (node (lf 96217938911371) (lf 94566456066055) (lf 7674737329858134196246) (lf 96217938911371)) (node (lf 105015240155303) (lf 119855223881756) (lf 105015240155303) (lf 105015240155303)) (node (lf 12618104419557713788998) (lf 963872581281824826) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3514795) (lf 1022431477373730878) (lf 3514795) (lf 3514795))) (node (node (lf 1677910037) (lf 125353251864630) (lf 990896382766727206) (lf 1677910037)) (node (lf 11585104751532957909018) (lf 86869874950174) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967029918) (lf 125352647884884) (lf 14967029918) (lf 14967029918)) (node (lf 3408183) (lf 990876589812301836) (lf 3408183) (lf 3408183))) (node (node (lf 999903581552459926) (lf 119855693824090) (lf 990900782826569796) (lf 999903581552459926)) (node (lf 1026932878649892996) (lf 95665967759406) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 811051) (lf 1044959917515800588) (lf 811051) (lf 811051)) (node (lf 3391845) (lf 6493992582353198022670) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 155655) (lf 3482023) (lf 990896381156114446) (lf 155655)) (node (lf 11476983971) (lf 1035953267547095140) (lf 1044957173837004888) (lf 11476983971)) (node (lf 5973286983) (lf 95665968021550) (lf 5973286983) (lf 5973286983)) (node (lf 7584194605) (lf 792714904921833492) (lf 7584194605) (lf 7584194605))) (node (node (lf 1384593) (lf 86865042718727) (lf 990900779605344276) (lf 1384593)) (node (lf 12550791339) (lf 7516635164) (lf 12550791339) (lf 12550791339)) (node (lf 12322920480632667160590) (lf 112158508154934) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2007269) (lf 138003474595878) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 95666438127662) (lf 7674674281662374150170) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 774706005648179230) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061571222) (lf 112157702914124) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277077) (lf 138003474939984) (lf 3277077) (lf 3277077))) (node (node (lf 32437539397651) (lf 102263507877946) (lf 999917876343930928) (lf 32437539397651)) (node (lf 69823216705591) (lf 86869875228702) (lf 69823216705591) (lf 69823216705591)) (node (lf 134705812644005) (lf 119854284406874) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227973) (lf 7674701295563557027852) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 3539325) (lf 990874391325884436) (lf 1204363)) (node (lf 1026915284316102788) (lf 9060712560) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15638077641) (lf 117653515976756) (lf 15638077641) (lf 15638077641)) (node (lf 8523735143) (lf 1022418280549646358) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 86869874556935) (lf 7674539171474529533974) (lf 10403045515)) (node (lf 97318390243469) (lf 112158508154908) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912656949392) (lf 125351037239350) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007225) (lf 1022421581366280248) (lf 2007225) (lf 2007225))) (node (node (lf 12013756563) (lf 119852807651333) (lf 990910675612794906) (lf 12013756563)) (node (lf 31339638464533) (lf 86869740519454) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311374549144) (lf 8456405070) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178785) (lf 7674485122781442850828) (lf 3178785) (lf 3178785))) (node (node (lf 981886983952621706) (lf 8926494798) (lf 122058542907454) (lf 981886983952621706)) (node (lf 12819308721) (lf 94566456148012) (lf 12819308721) (lf 12819308721)) (node (lf 128108608413863) (lf 8456732768) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244369) (lf 1044956069225103372) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1105927) (lf 3489890311) (lf 999889287162134548) (lf 1105927)) (node (lf 2751782949) (lf 837764092583575580) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 7516831796) (lf 44535388872717) (lf 44535388872717)) (node (lf 974965) (lf 1022418280818081818) (lf 974965) (lf 974965))) (node (node (lf 918813498284261508) (lf 94564442800135) (lf 990893083158052886) (lf 918813498284261508)) (node (lf 34637904994343) (lf 8322187292) (lf 34637904994343) (lf 34637904994343)) (node (lf 46734814781461) (lf 918836586081779770) (lf 46734814781461) (lf 46734814781461)) (node (lf 208915598884972) (lf 124808529936464) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 84023517438318590189256710) (lf 102258474139653) (lf 990910676283883556) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 837756398552432670) (lf 1515577) (lf 1515577)) (node (lf 9224362949183415074970) (lf 8456732750) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457325) (lf 5682272791614206427148) (lf 3457325) (lf 3457325))) (node (node (lf 87421577519247) (lf 8456404999) (lf 990899682912272446) (lf 87421577519247)) (node (lf 46734412161093) (lf 1026915280557473836) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257865) (lf 1022408384273760268) (lf 15638257865) (lf 15638257865)) (node (lf 3391835) (lf 990874390923231246) (lf 3391835) (lf 3391835)))) (node (node (node (lf 598021) (lf 8926396444) (lf 855787293226024980) (lf 598021)) (node (lf 15637749925) (lf 117653515960348) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323533) (lf 7516979252) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 124807187562532) (lf 2023635) (lf 2023635))) (node (node (lf 783713206245908614) (lf 95661135872007) (lf 999913476552523798) (lf 783713206245908614)) (node (lf 96218744414351) (lf 8322285596) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 981886981670387770) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227913) (lf 138003609010238) (lf 3227913) (lf 3227913))) (node (node (lf 204821) (lf 7516635143) (lf 122060555993126) (lf 204821)) (node (lf 105016045559963) (lf 86868935475230) (lf 105016045559963) (lf 105016045559963)) (node (lf 827491) (lf 8322416724) (lf 827491) (lf 827491)) (node (lf 3227961) (lf 7969741114352389636108) (lf 3227961) (lf 3227961))) (node (node (lf 2080612377) (lf 125353251864672) (lf 8560226106682844512324) (lf 2080612377)) (node (lf 56630151012419) (lf 95665028251694) (lf 56630151012419) (lf 56630151012419)) (node (lf 1941731) (lf 1022407284896333838) (lf 1941731) (lf 1941731)) (node (lf 3539301) (lf 846767998940528654) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286731) (lf 3506547) (lf 999907978457432078) (lf 286731)) (node (lf 1351717) (lf 125353252061284) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 981880382721572910) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 1022421578950361108) (lf 8389501005) (lf 8389501005))) (node (node (lf 1646761) (lf 963857190736281630) (lf 990910675210141716) (lf 1646761)) (node (lf 1417261) (lf 102259816349724) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 8322138166) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798679) (lf 103365904982064) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 8925921332) (lf 936852086921494554) (lf 1204243)) (node (lf 11879702697) (lf 6862972508620426952734) (lf 11879702697) (lf 11879702697)) (node (lf 1777753) (lf 963882478899740748) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 124809469689944) (lf 3211543) (lf 3211543))) (node (node (lf 85232590831888008332066826) (lf 1035940071326973957) (lf 122058408656952) (lf 85232590831888008332066826)) (node (lf 34638307647519) (lf 783720901618548780) (lf 34638307647519) (lf 34638307647519)) (node (lf 9003074085041039229124) (lf 1026940569324912730) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162439) (lf 8560145011103226118156) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 3441023) (lf 846761402273316884) (lf 1597587)) (node (lf 56628540203047) (lf 9060728944) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302231115) (lf 8456159284) (lf 5302231115) (lf 5302231115)) (node (lf 8523735087) (lf 1022424877619511318) (lf 8523735087) (lf 8523735087))) (node (node (lf 7453250302387237781643) (lf 94561490010119) (lf 8559982887014198624278) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 119852807864348) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 8456503350) (lf 1728595) (lf 1728595)) (node (lf 1777849) (lf 1022435875017654328) (lf 1777849) (lf 1777849))) (node (node (lf 29139004465171) (lf 6442876935) (lf 7010555471708161441828) (lf 29139004465171)) (node (lf 11363716796102272647188) (lf 86866653528094) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1558312547386998810) (lf 117656200593486) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3326241) (lf 5682263784414951669772) (lf 3326241) (lf 3326241))) (node (node (lf 15944730714125) (lf 6443139079) (lf 120959568150598) (lf 15944730714125)) (node (lf 1548473) (lf 918828890305691692) (lf 1548473) (lf 1548473)) (node (lf 9076843046387410583718) (lf 126452159610982) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424597) (lf 846758103335731214) (lf 3424597) (lf 3424597)))) (node (node (node (lf 581639) (lf 102263507337244) (lf 846773496901402644) (lf 581639)) (node (lf 3288670245) (lf 94564442800156) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531386380) (lf 6443139124) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974947) (lf 1130507970409906202) (lf 974947) (lf 974947))) (node (node (lf 1171471) (lf 1026915282100977708) (lf 122058408378390) (lf 1171471)) (node (lf 34637770743823) (lf 1035945568885194780) (lf 34637770743823) (lf 34637770743823)) (node (lf 12544182333624451366932) (lf 102261024473146) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 14093884496544902529086) (lf 15235514556) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118208171548823) (lf 9060335670) (lf 990888686185218086) (lf 118208171548823)) (node (lf 11511025036863824265240) (lf 7896125284738862252062) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832845004) (lf 119854284357716) (lf 14832845004) (lf 14832845004)) (node (lf 3211569) (lf 7674521151578461880332) (lf 3211569) (lf 3211569))) (node (node (lf 122606218076303) (lf 117656066375685) (lf 999913479236878398) (lf 122606218076303)) (node (lf 97926681079912863791333380) (lf 1035922480751755308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909421) (lf 124807187365900) (lf 909421) (lf 909421)) (node (lf 3539291) (lf 846761401870663694) (lf 3539291) (lf 3539291)))) (node (node (node (lf 598041) (lf 8926494748) (lf 120958896734228) (lf 598041)) (node (lf 8560118009301034123428) (lf 7516618780) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306960629901) (lf 126451354222644) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056371) (lf 1022431475628900388) (lf 2056371) (lf 2056371))) (node (node (lf 139279) (lf 918829986595848197) (lf 122060555862038) (lf 139279)) (node (lf 8781505959783715651750) (lf 125352647884828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881943) (lf 102263037886522) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195149) (lf 1022435875822960708) (lf 3195149) (lf 3195149))) (node (node (lf 729113) (lf 8456159237) (lf 855787295105073200) (lf 729113)) (node (lf 105015911276699) (lf 963857190132301854) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876195) (lf 981902374967394390) (lf 1876195) (lf 1876195)) (node (lf 3391803) (lf 7674638245168773726220) (lf 3391803) (lf 3391803))) (node (node (lf 6509813777) (lf 126450683084807) (lf 1044957172494827588) (lf 6509813777)) (node (lf 98531217821732469624815622) (lf 837765195719196718) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958115) (lf 103363623280654) (lf 1958115) (lf 1958115)) (node (lf 3178857) (lf 6789194530728616263694) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 999917874062229518) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 126451354222599) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 95665833902126) (lf 13490512069) (lf 13490512069)) (node (lf 15906676909) (lf 1022435872601735188) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812045835) (lf 86868935032839) (lf 1044957169273602068) (lf 1812045835)) (node (lf 26941055082509) (lf 102261024309276) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418129) (lf 7516880950) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023639) (lf 1022425978875985968) (lf 2023639) (lf 2023639))) (node (node (lf 1812127763) (lf 112159112134708) (lf 7231979445490303877146) (lf 1812127763)) (node (lf 797232803100295312) (lf 783713205037154334) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287332425) (lf 112158508318796) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326231) (lf 16846143708) (lf 3326231) (lf 3326231))) (node (node (lf 102815008776331) (lf 112159112527948) (lf 990906279579484216) (lf 102815008776331)) (node (lf 11732412989545260630046) (lf 837764092583657516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9003074083391570215076) (lf 119855224160346) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375437) (lf 7969885229540465754124) (lf 3375437) (lf 3375437)))) (node (node (node (lf 106501) (lf 8926396423) (lf 7969687075554907602964) (lf 106501)) (node (lf 88859811120685952419553286) (lf 86865042718748) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107553867) (lf 102262098051124) (lf 6107553867) (lf 6107553867)) (node (lf 62129856913457) (lf 124809334931478) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 42334217805837) (lf 918828890909671468) (lf 7305658333195195957270) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 8322138140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933395) (lf 125352782102582) (lf 5704933395) (lf 5704933395)) (node (lf 1040507) (lf 1044959920468590648) (lf 1040507) (lf 1040507))) (node (node (lf 83418980840614172431630340) (lf 7516618757) (lf 990893084097576996) (lf 83418980840614172431630340)) (node (lf 34638441930775) (lf 1026907583170396190) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610379350171) (lf 7516979278) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227941) (lf 6789068428839538032652) (lf 3227941) (lf 3227941))) (node (node (lf 2080595991) (lf 8926396500) (lf 1044949475376562256) (lf 2080595991)) (node (lf 4765294659) (lf 8412679162496524402732) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 16845865059) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473751) (lf 5682272792713718054926) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1630343) (lf 5637373957) (lf 990888684977258516) (lf 1630343)) (node (lf 7046832169) (lf 95661135872028) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082829) (lf 8456405044) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 1022435873004388378) (lf 811059) (lf 811059))) (node (node (lf 81605370651179753903570950) (lf 94566926385196) (lf 999903580947726358) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169870) (lf 119853210615836) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 1035930175722389562) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 127555966140515) (lf 3162371) (lf 3162371))) (node (node (lf 963853893275631750) (lf 119855693643830) (lf 8560118003799113007142) (lf 963853893275631750)) (node (lf 1515673) (lf 1026907583170592798) (lf 1515673) (lf 1515673)) (node (lf 14967062742) (lf 126450683084884) (lf 14967062742) (lf 14967062742)) (node (lf 3424565) (lf 846761401736445964) (lf 3424565) (lf 3424565))) (node (node (lf 122608365592727) (lf 117656670683222) (lf 122060556189758) (lf 122608365592727)) (node (lf 918844288368394372) (lf 95661135921198) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909411) (lf 1022431474018287628) (lf 909411) (lf 909411)) (node (lf 3473761) (lf 7674539167076483022862) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1253511) (lf 8926511132) (lf 7674701299961603538964) (lf 1253511)) (node (lf 3959808043) (lf 112155286749212) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132620) (lf 8456732724) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224480056518695862450) (lf 1022413883576811558) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 95663954444293) (lf 7674584209669826576410) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 126452293746716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609976631447) (lf 1035930177333149754) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162383) (lf 1022431477910601798) (lf 3162383) (lf 3162383))) (node (node (lf 14563877015) (lf 918836583665713157) (lf 7305766433879904206896) (lf 14563877015)) (node (lf 9224227824150619963546) (lf 86869740879902) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 117656200675414) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 7969822179145682452492) (lf 3522875) (lf 3522875))) (node (node (lf 10625756948515482959888) (lf 9060614240) (lf 122060556255302) (lf 10625756948515482959888)) (node (lf 963880284776317062) (lf 918829987938271278) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859755) (lf 1022431474152505358) (lf 1859755) (lf 1859755)) (node (lf 3309929) (lf 990888684574605326) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 122058408312846) (lf 286725)) (node (lf 11208532131) (lf 8926511200) (lf 1044956073788506192) (lf 11208532131)) (node (lf 1646665) (lf 95665967972398) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 1044959917650018318) (lf 7584194661) (lf 7584194661))) (node (node (lf 1384581) (lf 86870344499230) (lf 7674728321559367811092) (lf 1384581)) (node (lf 12550774955) (lf 6442893340) (lf 12550774955) (lf 12550774955)) (node (lf 100949364581849158054887438) (lf 102263037575222) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7852564565) (lf 1022424878693253158) (lf 7852564565) (lf 7852564565))) (node (node (lf 9731956877) (lf 95666438012974) (lf 7674638252865355120666) (lf 9731956877)) (node (lf 62125695672361) (lf 774706000950558750) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804116066455) (lf 1026932871938031692) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326223) (lf 1022435876628267088) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 102262098051077) (lf 999913478297354288) (lf 1269787)) (node (lf 1564735) (lf 1035914784036143134) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 117656066588758) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 120958896668684) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3441021) (lf 6789077440436839301140) (lf 1204359)) (node (lf 8412490009117514285188) (lf 126452897923174) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270277) (lf 95665834033198) (lf 14564270277) (lf 14564270277)) (node (lf 8523751535) (lf 1022407285433204758) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403029131) (lf 86870479306782) (lf 7010456384819777716246) (lf 10403029131)) (node (lf 95119232770189) (lf 112155421147164) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461164236816) (lf 117656066375734) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16577798361) (lf 1044959919931719728) (lf 16577798361) (lf 16577798361))) (node (node (lf 10403111059) (lf 117653515960325) (lf 8560145018799807512602) (lf 10403111059)) (node (lf 12550824099) (lf 963857187447668766) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210304249880) (lf 112158642667596) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3440925) (lf 6493893502061884063756) (lf 3440925) (lf 3440925))) (node (node (lf 837756402512576650) (lf 9060483150) (lf 891817192441036862) (lf 837756402512576650)) (node (lf 105015911243935) (lf 1026915279751790636) (lf 105015911243935) (lf 105015911243935)) (node (lf 108203214782563297027211302) (lf 126452293746784) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440975) (lf 990910674673270796) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1220741) (lf 95666571690012) (lf 7231862348601457147924) (lf 1220741)) (node (lf 1035923583082487942) (lf 86869874556956) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698504331) (lf 112157702848564) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510795824) (lf 1022407285701640218) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112711552835723) (lf 981879285692973100) (lf 990888685111476246) (lf 112711552835723)) (node (lf 1433647) (lf 125351037141020) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 8456732726) (lf 14698569923) (lf 14698569923)) (node (lf 1711436586065756268) (lf 108864268427334) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1237015) (lf 8456142853) (lf 7674701308757696561188) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 837756397344473118) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 126452293746766) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227943) (lf 7969660049559096819724) (lf 3227943) (lf 3227943))) (node (node (lf 4228112399) (lf 9060712532) (lf 127558114312296) (lf 4228112399)) (node (lf 14161600707) (lf 94565516967980) (lf 14161600707) (lf 14161600707)) (node (lf 13282160193960348811304) (lf 1022399588180606988) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3293529) (lf 7231799294908138962958) (lf 3293529) (lf 3293529)))) (node (node (node (lf 139269) (lf 6442680327) (lf 990893083023835156) (lf 139269)) (node (lf 15637749927) (lf 3624304668) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 117656200593460) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 1022413883442593828) (lf 2007251) (lf 2007251))) (node (node (lf 6420178585566483398790) (lf 95666437521454) (lf 990900779739562006) (lf 6420178585566483398790)) (node (lf 97318524477583) (lf 125351037239324) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419557713788950) (lf 963872583160873018) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3383707) (lf 1022435875420307518) (lf 3383707) (lf 3383707))) (node (node (lf 204823) (lf 126450682740741) (lf 990906278371524646) (lf 204823)) (node (lf 11585104751532957843482) (lf 963857187447930910) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510288977) (lf 125352782102612) (lf 6510288977) (lf 6510288977)) (node (lf 3424567) (lf 8559982881516640485388) (lf 3424567) (lf 3424567))) (node (node (lf 999903581552459918) (lf 119855089664005) (lf 8560181070686570725444) (lf 999903581552459918)) (node (lf 1630279) (lf 837765192095285294) (lf 1630279) (lf 1630279)) (node (lf 614443) (lf 1022398488803180558) (lf 614443) (lf 614443)) (node (lf 3424613) (lf 7305649321597894688782) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286727) (lf 3359091) (lf 999903580410855438) (lf 286727)) (node (lf 12013854883) (lf 1035953267681312868) (lf 127558248792168) (lf 12013854883)) (node (lf 7047028807) (lf 963865984212058158) (lf 7047028807) (lf 7047028807)) (node (lf 8389501029) (lf 1022413882368851988) (lf 8389501029) (lf 8389501029))) (node (node (lf 1646737) (lf 86870478929950) (lf 990906277163565076) (lf 1646737)) (node (lf 11745452171) (lf 8321941532) (lf 11745452171) (lf 11745452171)) (node (lf 1712209) (lf 117653516173366) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 124809469280294) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 95665967710215) (lf 990893083426488346) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 774706005782396958) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076770979996205891734) (lf 112158508220492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293461) (lf 124809469624400) (lf 3293461) (lf 3293461))) (node (node (lf 50031738724379) (lf 102263507894330) (lf 122060556075056) (lf 50031738724379)) (node (lf 34638576082975) (lf 86869875327006) (lf 34638576082975) (lf 34638576082975)) (node (lf 128108474179749) (lf 119855089713242) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260741) (lf 7969849200743446724620) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335435) (lf 3359103) (lf 999881590580625428) (lf 1335435)) (node (lf 1368103) (lf 8456634373) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 6442893364) (lf 15638143177) (lf 15638143177)) (node (lf 7449927759) (lf 103364160151574) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476787339) (lf 86870479323166) (lf 7969687076654419230742) (lf 11476787339)) (node (lf 103915728511117) (lf 112158642372636) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027423888) (lf 126450683084854) (lf 14027423888) (lf 14027423888)) (node (lf 16443580633) (lf 1022424879901212728) (lf 16443580633) (lf 16443580633))) (node (node (lf 14161240211) (lf 119855693643828) (lf 122060555894810) (lf 14161240211)) (node (lf 11363716797751741530148) (lf 86869874737182) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1794139) (lf 117654187327566) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 7969633027961332547596) (lf 3211553) (lf 3211553))) (node (node (lf 981886983751221386) (lf 9060712526) (lf 936856487249707076) (lf 981886983751221386)) (node (lf 1564857) (lf 837764095133827116) (lf 1564857) (lf 1564857)) (node (lf 131407143297191) (lf 1035953267077333092) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342673) (lf 5682263785514463297550) (lf 3342673) (lf 3342673)))) (node (node (node (lf 122887) (lf 9060122652) (lf 6789149498030877360148) (lf 122887)) (node (lf 3288670247) (lf 94563637493788) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688531386436) (lf 8322138164) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958563) (lf 103364428587034) (lf 958563) (lf 958563))) (node (node (lf 7527046280383705464964) (lf 1026915279751708677) (lf 855787293360242710) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 8456405020) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327403610181) (lf 918836586887086138) (lf 64327403610181) (lf 64327403610181)) (node (lf 1711436586065756268) (lf 118759873077336) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 84023517546404981246148614) (lf 102263507337270) (lf 999917875538624548) (lf 84023517546404981246148614)) (node (lf 31339772813353) (lf 837756399626174494) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956382669815962) (lf 117654187327572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522861) (lf 6051207673089068548108) (lf 3522861) (lf 3522861))) (node (node (lf 105014032031895) (lf 9060728916) (lf 990900782423916606) (lf 105014032031895)) (node (lf 55531042054213) (lf 1026915281362780204) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241481) (lf 1022413881831981068) (lf 15638241481) (lf 15638241481)) (node (lf 3440987) (lf 999881590177972238) (lf 3440987) (lf 3440987)))) (node (node (node (lf 204817) (lf 7516422151) (lf 882808890990297108) (lf 204817)) (node (lf 12416589993) (lf 6442876956) (lf 12416589993) (lf 12416589993)) (node (lf 130306960629957) (lf 8322285620) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023603) (lf 1022421580024102948) (lf 2023603) (lf 2023603))) (node (node (lf 783713206178758790) (lf 95666571755566) (lf 8560226081394077073430) (lf 783713206178758790)) (node (lf 105015105872015) (lf 8456503324) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441748119) (lf 1026922976333529146) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260681) (lf 1044959920871243838) (lf 3260681) (lf 3260681))) (node (node (lf 3825410069) (lf 9060614198) (lf 7010591507102250238000) (lf 3825410069)) (node (lf 103916399648939) (lf 86869740781598) (lf 103916399648939) (lf 103916399648939)) (node (lf 843875) (lf 8456634452) (lf 843875) (lf 843875)) (node (lf 3277113) (lf 846773496364531724) (lf 3277113) (lf 3277113))) (node (node (lf 2080612369) (lf 125351037239303) (lf 999917877686108228) (lf 2080612369)) (node (lf 56630687948871) (lf 95665967775790) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056429) (lf 1022408384407977998) (lf 2056429) (lf 2056429)) (node (lf 3408231) (lf 7305658328797149446158) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548875) (lf 3539315) (lf 7969930266636251168782) (lf 548875)) (node (lf 55528894275619) (lf 125353252077668) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973352521) (lf 981880384600621102) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 1022424877485293588) (lf 8389500973) (lf 8389500973))) (node (node (lf 7379454317793767374980) (lf 86870479077406) (lf 999917874464882708) (lf 7379454317793767374980)) (node (lf 26941055131685) (lf 102260219002908) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192783) (lf 117653516222518) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986798647) (lf 124807187660848) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 102258474123269) (lf 972880883940524058) (lf 1543675923)) (node (lf 11879702673) (lf 783713201815928862) (lf 11879702673) (lf 11879702673)) (node (lf 53332287348821) (lf 981896876469731404) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 1044959922616074328) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 112159112429644) (lf 1044938479991849016) (lf 85232590957989897410068490)) (node (lf 69823216672815) (lf 963864884029063212) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074085041039229092) (lf 1026940570264436826) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211591) (lf 7674728317161321299980) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 3473791) (lf 7010456383720266088468) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 8456732677) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5167996995) (lf 918836583665713204) (lf 5167996995) (lf 5167996995)) (node (lf 7449731119) (lf 1022425977131155478) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 94561624227845) (lf 7674584207470803320854) (lf 1155085)) (node (lf 130303739076749) (lf 6443089948) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 1035953265466703926) (lf 5839167571) (lf 5839167571)) (node (lf 15638143161) (lf 124809335210040) (lf 15638143161) (lf 15638143161))) (node (node (lf 46732801187861) (lf 125351036878853) (lf 990888686051000356) (lf 46732801187861)) (node (lf 11363716797751741415444) (lf 963857187447685150) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12765696388194831515674) (lf 119854284357710) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522851) (lf 6051198665889813790732) (lf 3522851) (lf 3522851))) (node (node (lf 1946329101) (lf 9060483156) (lf 122059079778374) (lf 1946329101)) (node (lf 1548465) (lf 94565516869676) (lf 1548465) (lf 1548465)) (node (lf 9076870067985174806694) (lf 126452293828710) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 7010429358823966933006) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1171591) (lf 112155286536197) (lf 7010555462912068419604) (lf 1171591)) (node (lf 3825541157) (lf 94565516541980) (lf 3825541157) (lf 3825541157)) (node (lf 12249124496039062568972) (lf 125351037141044) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974931) (lf 1022424877887946778) (lf 974931) (lf 974931))) (node (node (lf 25840603766799) (lf 1035922479140667397) (lf 7674701301061115166742) (lf 25840603766799)) (node (lf 34637770711055) (lf 117655261069340) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308436063486623764) (lf 102262098214970) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1720444884832141374) (lf 14765490299) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 118208171532435) (lf 8926167094) (lf 8560081975002093977638) (lf 118208171532435)) (node (lf 1405154423445192728) (lf 918821193724297246) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14832845004) (lf 119855089664084) (lf 14832845004) (lf 14832845004)) (node (lf 3244337) (lf 990874390789013516) (lf 3244337) (lf 3244337))) (node (node (lf 122608365592731) (lf 117656066375687) (lf 8560226103384309628990) (lf 122608365592731)) (node (lf 97926681115941660810297348) (lf 94566322405420) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893027) (lf 1022421578413490188) (lf 893027) (lf 893027)) (node (lf 3318163) (lf 7010456380421731205134) (lf 3318163) (lf 3318163)))) (node (node (node (lf 598057) (lf 8321728519) (lf 122058408362004) (lf 598057)) (node (lf 1400875) (lf 8321925148) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 126452293746740) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859795) (lf 1022435873675477028) (lf 1859795) (lf 1859795))) (node (node (lf 3288473615) (lf 918829990421299246) (lf 1044956069896192022) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 125352782102556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441649815) (lf 1026922978078392378) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 124809335308356) (lf 3244301) (lf 3244301))) (node (node (lf 5973155865) (lf 8926511158) (lf 972880885416919088) (lf 5973155865)) (node (lf 102816351084699) (lf 981871588507598878) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892579) (lf 1035945568885276758) (lf 1892579) (lf 1892579)) (node (lf 3440955) (lf 990888684440387596) (lf 3440955) (lf 3440955))) (node (node (lf 6509797401) (lf 126452897726560) (lf 990906280519008326) (lf 6509797401)) (node (lf 118210990497987) (lf 837765196524503086) (lf 118210990497987) (lf 118210990497987)) (node (lf 1958091) (lf 124807187382286) (lf 1958091) (lf 1958091)) (node (lf 3211625) (lf 7010555459613533536270) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 122060555796494) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 126452897808486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 95665968119854) (lf 14027399367) (lf 14027399367)) (node (lf 15906480301) (lf 124809334915092) (lf 15906480301) (lf 15906480301))) (node (node (lf 2885787659) (lf 86870479208478) (lf 6051225692985136201750) (lf 2885787659)) (node (lf 11068532859376786292772) (lf 1026922976333217820) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 62128917192777) (lf 8456405046) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781975) (lf 1022431476434206768) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 5234917381) (lf 7674701303260138422298) (lf 10134659219)) (node (lf 1466419) (lf 86865042898974) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 112158642536524) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162395) (lf 127558584336488) (lf 3162395) (lf 3162395))) (node (node (lf 120407194820747) (lf 112159112544332) (lf 999913478834225208) (lf 120407194820747)) (node (lf 11732696719070832541726) (lf 94563234922540) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1892455) (lf 125351842578528) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 990900779068473356) (lf 3457357) (lf 3457357)))) (node (node (node (lf 172037) (lf 86870344319004) (lf 990876590349172756) (lf 172037)) (node (lf 127005338427555) (lf 86866653331484) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980291) (lf 102262903357492) (lf 13758980291) (lf 13758980291)) (node (lf 62129722695761) (lf 138003474464790) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 80999653353768227677749252) (lf 918828887084204039) (lf 7674593214670058078230) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 8456355868) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 126451354222646) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 104466221916222) (lf 1007707) (lf 1007707))) (node (node (lf 83572884127876) (lf 8926396468) (lf 8560118002699601379364) (lf 83572884127876)) (node (lf 65425170178103) (lf 1035914782559354910) (lf 65425170178103) (lf 65425170178103)) (node (lf 121510733439131) (lf 8322285646) (lf 121510733439131) (lf 121510733439131)) (node (lf 3309861) (lf 846758103201513484) (lf 3309861) (lf 3309861))) (node (node (lf 2080595983) (lf 9060614228) (lf 120960776110168) (lf 2080595983)) (node (lf 5033730115) (lf 963864886579478572) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243881) (lf 124807724097604) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178841) (lf 6124994650483552600078) (lf 3178841) (lf 3178841)))) (node (node (node (lf 139271) (lf 5637373959) (lf 999895884231999508) (lf 139271)) (node (lf 7046897705) (lf 95663149137948) (lf 7046897705) (lf 7046897705)) (node (lf 112713566560397) (lf 981902372551442484) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 124809334964250) (lf 679987) (lf 679987))) (node (node (lf 81605370723237347941498886) (lf 94565516541959) (lf 8560145016600784257046) (lf 81605370723237347941498886)) (node (lf 91277957943850287122137102) (lf 1026940568519524380) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48934106587159) (lf 102262098264122) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195139) (lf 127558584074344) (lf 3195139) (lf 3195139))) (node (node (lf 963857191877664902) (lf 8926265398) (lf 120958896881702) (lf 963857191877664902)) (node (lf 1531963) (lf 1035914782559551518) (lf 1531963) (lf 1531963)) (node (lf 122610177982622) (lf 7516979284) (lf 122610177982622) (lf 122610177982622)) (node (lf 3473717) (lf 7010456379322219577356) (lf 3473717) (lf 3473717))) (node (node (lf 122608365592719) (lf 117656200593415) (lf 1044956072580546622) (lf 122608365592719)) (node (lf 8412634141899923931268) (lf 1026916379263402030) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909387) (lf 1022435872064864268) (lf 909387) (lf 909387)) (node (lf 3490145) (lf 7969687072256372719630) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1384583) (lf 8455946247) (lf 7969849205141493235732) (lf 1384583)) (node (lf 3959775267) (lf 5234933788) (lf 3959775267) (lf 3959775267)) (node (lf 8707854107422429315212) (lf 918836583665713206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 1022418281623388198) (lf 2007157) (lf 2007157))) (node (node (lf 5435957261) (lf 95666437881902) (lf 6789149501329412243482) (lf 5435957261)) (node (lf 1450033) (lf 8322416668) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 102262903799866) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211535) (lf 1022435875957178438) (lf 3211535) (lf 3211535))) (node (node (lf 12416393365) (lf 918836587491065914) (lf 990896383437815856) (lf 12416393365)) (node (lf 9224218816401005428890) (lf 86869875097630) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 64328477483077) (lf 1026938371106963542) (lf 64328477483077) (lf 64328477483077)) (node (lf 3162431) (lf 990893082486964236) (lf 3162431) (lf 3162431))) (node (node (lf 1297089471254298640) (lf 8322285573) (lf 990910679236673616) (lf 1297089471254298640)) (node (lf 1035937878814244998) (lf 918829989817319470) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056395) (lf 1022435872199081998) (lf 2056395) (lf 2056395)) (node (lf 3342697) (lf 7674674275065304383502) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 7674701296663068655630) (lf 548869)) (node (lf 11476967587) (lf 8456503303) (lf 122060556402776) (lf 11476967587)) (node (lf 4899528773) (lf 95665028497454) (lf 4899528773) (lf 4899528773)) (node (lf 8389533805) (lf 1022401787740766228) (lf 8389533805) (lf 8389533805))) (node (node (lf 1646725) (lf 86870478716958) (lf 990899680093700116) (lf 1646725)) (node (lf 11611234443) (lf 125351036895260) (lf 11611234443) (lf 11611234443)) (node (lf 12322920481182758551566) (lf 963882476215304246) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7852564533) (lf 1022425978204897318) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879456911) (lf 95666572230702) (lf 990888685379911706) (lf 11879456911)) (node (lf 62125695672337) (lf 774706002561171486) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061571270) (lf 112158508171340) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178773) (lf 120960238510160) (lf 3178773) (lf 3178773))) (node (node (lf 32437673631771) (lf 102262098051079) (lf 8560226095687728234544) (lf 32437673631771)) (node (lf 34638576148527) (lf 1035914784170360862) (lf 34638576148527) (lf 34638576148527)) (node (lf 130307766132933) (lf 117656200806486) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178821) (lf 122058408296460) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335431) (lf 3473789) (lf 7674521155976508391444) (lf 1335431)) (node (lf 1026913085091496068) (lf 8322416645) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638012101) (lf 95665968250926) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 1022408384944848918) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 86869874556933) (lf 7231817313704694988822) (lf 11476770955)) (node (lf 103915460059277) (lf 963882476215304220) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027423944) (lf 119853210615862) (lf 14027423944) (lf 14027423944)) (node (lf 2007273) (lf 103366441852984) (lf 2007273) (lf 2007273))) (node (node (lf 12013723795) (lf 117656670355508) (lf 999907979262738458) (lf 12013723795)) (node (lf 12550824083) (lf 86867861471262) (lf 12550824083) (lf 12550824083)) (node (lf 14564384969) (lf 7516880974) (lf 14564384969) (lf 14564384969)) (node (lf 3490077) (lf 7010402336126691033100) (lf 3490077) (lf 3490077))) (node (node (lf 981871590588432522) (lf 126450682937349) (lf 972881985733853246) (lf 981871590588432522)) (node (lf 105015844126878) (lf 94565516623916) (lf 105015844126878) (lf 105015844126878)) (node (lf 131407277777095) (lf 8322416736) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457359) (lf 999917873928011788) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1351813) (lf 3489890309) (lf 7969732111551181389844) (lf 1351813)) (node (lf 1035923583015338118) (lf 94561490010140) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 117653516173364) (lf 1679437) (lf 1679437)) (node (lf 13577312605488242360368) (lf 1022408385213284378) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 112711552868493) (lf 94564442800133) (lf 999895884366217238) (lf 112711552868493)) (node (lf 26941189349415) (lf 126450682986524) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698569875) (lf 918836583800078394) (lf 14698569875) (lf 14698569875)) (node (lf 1711436586065756268) (lf 124807858847814) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 47832447049751) (lf 8926511156) (lf 990906278237306916) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 7896044219945569435678) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 8322416718) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260711) (lf 990873291277369356) (lf 3260711) (lf 3260711))) (node (node (lf 17044242358287) (lf 8456404997) (lf 127558248530024) (lf 17044242358287)) (node (lf 8338874188302428700867) (lf 94566322274348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282160193960214593576) (lf 1022401787203895308) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3342681) (lf 7305586271203111387150) (lf 3342681) (lf 3342681)))) (node (node (node (lf 204805) (lf 125351036682245) (lf 999900282278576148) (lf 204805)) (node (lf 11879653541) (lf 5234917404) (lf 11879653541) (lf 11879653541)) (node (lf 130306960662733) (lf 119853210615860) (lf 130306960662733) (lf 130306960662733)) (node (lf 2007219) (lf 1022418281489170468) (lf 2007219) (lf 2007219))) (node (node (lf 711647915559436422) (lf 95661135872005) (lf 999907978994302998) (lf 711647915559436422)) (node (lf 105015240155279) (lf 126450683084828) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104419007622332438) (lf 963872583295090746) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178761) (lf 124809335259198) (lf 3178761) (lf 3178761))) (node (node (lf 3825410071) (lf 126452763508790) (lf 999913477626265638) (lf 3825410071)) (node (lf 11585104749883086422042) (lf 981871586225848350) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 193520556769360) (lf 126452159529044) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178809) (lf 6789140486433576091660) (lf 3178809) (lf 3178809))) (node (node (lf 999903581552427150) (lf 119855693938778) (lf 7969930296323065118788) (lf 999903581552427150)) (node (lf 47834058006599) (lf 95663149203502) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288176133264657432618) (lf 1022399588314824718) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457381) (lf 7969732108252646506510) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548871) (lf 3391859) (lf 990899679691046926) (lf 548871)) (node (lf 12013887651) (lf 125353251962980) (lf 12013887651) (lf 12013887651)) (node (lf 5436416069) (lf 963865986091106350) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 103364025933844) (lf 7315693645) (lf 7315693645))) (node (node (lf 1384601) (lf 86867055984645) (lf 999913476418306068) (lf 1384601)) (node (lf 12550758563) (lf 8456159260) (lf 12550758563) (lf 12550758563)) (node (lf 53331750412365) (lf 6443089974) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800663) (lf 1044959919260631078) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027202705) (lf 95666572345390) (lf 855787293628678170) (lf 14027202705)) (node (lf 11216124826914660876304) (lf 783713200071098398) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061472918) (lf 112158642438220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326229) (lf 1044959922079203408) (lf 3326229) (lf 3326229))) (node (node (lf 50031738740763) (lf 112159112200268) (lf 936852088934760504) (lf 50031738740763)) (node (lf 69823216705583) (lf 783720896786710572) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307497435301) (lf 119855223930970) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293509) (lf 990896381021896716) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597579) (lf 3383707) (lf 6051225691885624573972) (lf 1597579)) (node (lf 30239724216359) (lf 8926511216) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443769540) (lf 7516635188) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927727) (lf 124807187447830) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 783720902088310828) (lf 990876590483390486) (lf 13624270987)) (node (lf 130304812916909) (lf 5637783580) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027391120) (lf 7516979254) (lf 14027391120) (lf 14027391120)) (node (lf 1908953) (lf 1022425979412856888) (lf 1908953) (lf 1908953))) (node (node (lf 7748434236364146507923) (lf 6442876933) (lf 1044956070164627482) (lf 7748434236364146507923)) (node (lf 11363716797751741530132) (lf 837756396002263070) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1558312547387064394) (lf 117655261069390) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3244321) (lf 990869992742436876) (lf 3244321) (lf 3244321))) (node (node (lf 1946378261) (lf 8926511182) (lf 120959433932868) (lf 1946378261)) (node (lf 1564849) (lf 8412553061706957799468) (lf 1564849) (lf 1564849)) (node (lf 9076870068535266394310) (lf 125352782200932) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375445) (lf 6124985643284297842702) (lf 3375445) (lf 3375445)))) (node (node (node (lf 188423) (lf 8925921308) (lf 7010510426915794632724) (lf 188423)) (node (lf 3825541159) (lf 963864884028997660) (lf 3825541159) (lf 3825541159)) (node (lf 12248998395249496195084) (lf 8456355892) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 958547) (lf 124807187480602) (lf 958547) (lf 958547))) (node (node (lf 918828891447050372) (lf 1026915281966759980) (lf 972880883672088598) (lf 918828891447050372)) (node (lf 61026184060967) (lf 117654187327516) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933972254741) (lf 918836587021303866) (lf 48933972254741) (lf 48933972254741)) (node (lf 208915598835820) (lf 124809066807384) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 84023517546408279848181766) (lf 112159112134710) (lf 1044956070835716132) (lf 84023517546408279848181766)) (node (lf 31339772813337) (lf 837756400431480862) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832845004) (lf 117656066375764) (lf 14832845004) (lf 14832845004)) (node (lf 3457327) (lf 6789077436038792790028) (lf 3457327) (lf 3457327))) (node (node (lf 122606218076311) (lf 117656804655190) (lf 999907981678657598) (lf 122606218076311)) (node (lf 55531042086981) (lf 1026915281496997932) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241449) (lf 1022418279878557708) (lf 15638241449) (lf 15638241449)) (node (lf 3473755) (lf 6125012664882062114830) (lf 3473755) (lf 3473755)))) (node (node (node (lf 335889) (lf 9060614172) (lf 936852086518841364) (lf 335889)) (node (lf 15637815465) (lf 125351036878876) (lf 15637815465) (lf 15637815465)) (node (lf 121509793800333) (lf 8456503348) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 1022424878559035428) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 837765197128482862) (lf 990910675344359446) (lf 1187857)) (node (lf 131403384938639) (lf 1035953265466703900) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110881991) (lf 102262098362426) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293449) (lf 1022425980218163268) (lf 3293449) (lf 3293449))) (node (node (lf 5972893717) (lf 8321941509) (lf 990893084902883376) (lf 5972893717)) (node (lf 103916399648923) (lf 86869874999326) (lf 103916399648923) (lf 103916399648923)) (node (lf 811075) (lf 8456732756) (lf 811075) (lf 811075)) (node (lf 3309881) (lf 7010555458514021908492) (lf 3309881) (lf 3309881))) (node (node (lf 6509813789) (lf 125353386082400) (lf 8560262135479863541828) (lf 6509813789)) (node (lf 98530627489893313900199942) (lf 837765193840148526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941707) (lf 1022413881966198798) (lf 1941707) (lf 1941707)) (node (lf 3424615) (lf 990883187016384526) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 990906276760911886) (lf 286739)) (node (lf 55528894341157) (lf 125353386295396) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094345) (lf 981880384734838830) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 1022425976996937748) (lf 7315497005) (lf 7315497005))) (node (node (lf 1138699) (lf 1026907583170199557) (lf 122060555845652) (lf 1138699)) (node (lf 26941055131661) (lf 963872580610506780) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434513) (lf 119852807913526) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 1022421580829409328) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 102263507337268) (lf 120958896783386) (lf 1812111379)) (node (lf 11879686313) (lf 783713203023888414) (lf 11879686313) (lf 11879686313)) (node (lf 53332287348809) (lf 1026932871938179148) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277079) (lf 14899970147) (lf 3277079) (lf 3277079))) (node (node (lf 102815008776339) (lf 112157702848519) (lf 7674701319752812838968) (lf 102815008776339)) (node (lf 69823216672799) (lf 94564442865708) (lf 69823216672799) (lf 69823216672799)) (node (lf 8707908163813707907236) (lf 119855089844314) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260743) (lf 8560172032700990390284) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7231817312605183361044) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 8926511228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107537483) (lf 963872580610506804) (lf 6107537483) (lf 6107537483)) (node (lf 16040911023) (lf 1022431474689376278) (lf 16040911023) (lf 16040911023))) (node (node (lf 42333143932939) (lf 94566925910060) (lf 990882088041611286) (lf 42333143932939)) (node (lf 130304812884109) (lf 126450682937372) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107603027) (lf 125351842578486) (lf 6107603027) (lf 6107603027)) (node (lf 1108019664322756792) (lf 138003474743352) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 83417800140907063963435012) (lf 126450682724357) (lf 8560081973902582349860) (lf 83417800140907063963435012)) (node (lf 31339772796951) (lf 981871586225602590) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610379350227) (lf 119855089664078) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178789) (lf 6124985642184786214924) (lf 3178789) (lf 3178789))) (node (node (lf 1279038238836817932) (lf 125353251864660) (lf 120960239239248) (lf 1279038238836817932)) (node (lf 1515697) (lf 94566322176044) (lf 1515697) (lf 1515697)) (node (lf 1908841) (lf 126452293927014) (lf 1908841) (lf 1908841)) (node (lf 3408215) (lf 7969660050658608447502) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1237127) (lf 5234720773) (lf 7231916391796985692180) (lf 1237127)) (node (lf 7046766629) (lf 94566321848348) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531337228) (lf 7516880948) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974899) (lf 1022425977399590938) (lf 974899) (lf 974899))) (node (node (lf 43433863667727) (lf 1035922479140667399) (lf 7969849206241004863510) (lf 43433863667727)) (node (lf 91276186993368266130636814) (lf 117656066375708) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12544308434414017740820) (lf 102262903521338) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1720444884832075838) (lf 14899708003) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 711652314142883974) (lf 117656670355510) (lf 7674674288259443916838) (lf 711652314142883974)) (node (lf 1405154423310975000) (lf 918821193858514974) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1810636) (lf 119855223881812) (lf 1810636) (lf 1810636)) (node (lf 3260721) (lf 999881590043754508) (lf 3260721) (lf 3260721))) (node (node (lf 105014031999119) (lf 117656804884566) (lf 990910678028714046) (lf 105014031999119)) (node (lf 125907840311491) (lf 94566456623148) (lf 125907840311491) (lf 125907840311491)) (node (lf 893003) (lf 1022424876948422668) (lf 893003) (lf 893003)) (node (lf 3375457) (lf 7231817309306648477710) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79791760605869320014184452) (lf 9060712476) (lf 1044938477575929876) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 8456142876) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 8322416692) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859763) (lf 124809335046180) (lf 1859763) (lf 1859763))) (node (node (lf 5435957263) (lf 95663149137925) (lf 1044957169407819798) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 126451354222620) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804250415255) (lf 1035930176393625658) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260685) (lf 124809469526084) (lf 3260685) (lf 3260685))) (node (node (lf 10268893333) (lf 8456159239) (lf 120958896963632) (lf 10268893333)) (node (lf 9224227824150620029098) (lf 981871588641816606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859779) (lf 117655261151318) (lf 1859779) (lf 1859779)) (node (lf 3473723) (lf 999895883695128588) (lf 3473723) (lf 3473723))) (node (node (lf 6509797393) (lf 7516979205) (lf 990910678565584966) (lf 6509797393)) (node (lf 127008023060679) (lf 837765196658720814) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958059) (lf 1022424877082640398) (lf 1958059) (lf 1958059)) (node (lf 3228009) (lf 7305703364793423233038) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1044956069359321102) (lf 1204357)) (node (lf 125905692565667) (lf 126452159528965) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270279) (lf 1026916381008625710) (lf 14564270279) (lf 14564270279)) (node (lf 130307430383788) (lf 124809469132820) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 5033271307) (lf 86869740339205) (lf 6125012669280108625942) (lf 5033271307)) (node (lf 11068532859376786292748) (lf 102262098051100) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62128917192721) (lf 117654187327542) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023657) (lf 1022435874480783408) (lf 2023657) (lf 2023657))) (node (node (lf 10403094675) (lf 8926117940) (lf 7969849208440028119066) (lf 10403094675)) (node (lf 3691421747) (lf 837756396002246686) (lf 3691421747) (lf 3691421747)) (node (lf 103971162662587912732344344) (lf 1026932873548824652) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244315) (lf 138004280344680) (lf 3244315) (lf 3244315))) (node (node (lf 120409073901723) (lf 8926167118) (lf 990910677626060856) (lf 120409073901723)) (node (lf 12819325103) (lf 963864884029079596) (lf 12819325103) (lf 12819325103)) (node (lf 57731273252903) (lf 125352647884896) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 7969930265536739541004) (lf 3490125) (lf 3490125)))) (node (node (node (lf 303109) (lf 86870478536732) (lf 8559982885914686996500) (lf 303109)) (node (lf 783718705347707014) (lf 86867861291036) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14698520779) (lf 102263037575220) (lf 14698520779) (lf 14698520779)) (node (lf 62129454063665) (lf 124809469149206) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000833945388945089052676) (lf 94566926106668) (lf 990883187553255446) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 117653516222492) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698602707) (lf 126452293746742) (lf 14698602707) (lf 14698602707)) (node (lf 1007675) (lf 124807321976894) (lf 1007675) (lf 1007675))) (node (node (lf 83572884127876) (lf 9060614196) (lf 936852087592583204) (lf 83572884127876)) (node (lf 31339772698647) (lf 86868935229470) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733373595) (lf 8456503374) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326245) (lf 7010429357724455305228) (lf 3326245) (lf 3326245))) (node (node (lf 4228112411) (lf 8322187269) (lf 122060287737944) (lf 4228112411)) (node (lf 13356277955) (lf 963864886713696300) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227529) (lf 1022395190134030348) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211609) (lf 6493929531958414721038) (lf 3211609) (lf 3211609)))) (node (node (node (lf 204807) (lf 117656670355484) (lf 846777894947979284) (lf 204807)) (node (lf 11342766245) (lf 95665028186140) (lf 11342766245) (lf 11342766245)) (node (lf 121509793849485) (lf 117654187327540) (lf 121509793849485) (lf 121509793849485)) (node (lf 111830139851395718072385586) (lf 138003608715290) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81605370723245044590043142) (lf 94566926483500) (lf 990899680227917846) (lf 81605370723245044590043142)) (node (lf 91277957943849737030778894) (lf 119854284357660) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106488855) (lf 102262903570490) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 1022424880303865918) (lf 3293443) (lf 3293443))) (node (node (lf 963857191810515078) (lf 6442893319) (lf 122058408509478) (lf 963857191810515078)) (node (lf 34638576115739) (lf 86868935426078) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610177982622) (lf 8322285652) (lf 122610177982622) (lf 122610177982622)) (node (lf 3506485) (lf 7674539165976971395084) (lf 3506485) (lf 3506485))) (node (node (lf 855771350710796430) (lf 119855827910746) (lf 1044957172092174398) (lf 855771350710796430)) (node (lf 1026930679425286276) (lf 95665028235310) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909355) (lf 124809334849548) (lf 909355) (lf 909355)) (node (lf 3514795) (lf 990876589946519566) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 9060728860) (lf 990896381558767636) (lf 1646727)) (node (lf 3959775243) (lf 5637586972) (lf 3959775243) (lf 3959775243)) (node (lf 8707854109071898083468) (lf 963872580610506806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389566565) (lf 103365233893414) (lf 8389566565) (lf 8389566565))) (node (node (lf 401425) (lf 1026916379263352837) (lf 7010510430214329516058) (lf 401425)) (node (lf 62125695688749) (lf 8456634396) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804653068487) (lf 102263038017594) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244303) (lf 124809335324742) (lf 3244303) (lf 3244303))) (node (node (lf 14563877013) (lf 102263641718842) (lf 999903582692556848) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 8486529181489698734110) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731139018789) (lf 1026938371241181270) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244351) (lf 999900281741705228) (lf 3244351) (lf 3244351))) (node (node (lf 1297089471120080912) (lf 8926494816) (lf 999917878491414608) (lf 1297089471120080912)) (node (lf 8486466154191170060422) (lf 95663954706478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 124809334865934) (lf 1663147) (lf 1663147)) (node (lf 3359083) (lf 7969822180245194080270) (lf 3359083) (lf 3359083)))))))
set_option maxRecDepth 524288 in
private def p30091 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1efc384c81d0e1114962088524a6974cec37447c18f82205c9a4c72f03fd1c0e3ac87d50e054d1e08a814aa53b05ec0ab46f3a53a1bca9a2c321064630c23b2c8190ec94d0e34388119032204432f5341902e1f0299fc72b0df7206c37d533d8f82205c39747bb8d26138c3dd85a0a677207437953398de6207438949ef8f5e13524f5c9eb13de0252376c52500ee1bb43e147ab8f561baa99bc41502e6159429284a50f821eae40b87aaa66b015417d473b902e1cea50bca15142e0252999c109012906ae0c08094835306ac01581a8a4c748743409262a6634c642a58601098e13141438283006d4cbe193832525d14cb63bd87850fa50d2634b83488f7320643dc532b821e0252994c7850ef51fc640587f0a5871afc1c592c2a64f1afc191838906c120b641687710da71aec369865706c14c96924881ea647190c17e82f2a6431afc0c78532a63f208c3ec47a1903e20bc3d052c78ada4b1a98ec68d0c561b4298dc10701cd4c662fc86750a950d260a38348a5cb0fb42d047dd8fba4b9298bc61701764912976c4270129485e361921506fa485c192832725d91c7640d871ca62b1cc4989c6ed00ed485636185ff051e0a4490a53118e5e1dae40b876a8edf1f543b747c98c4a1f22372c6e50da1200631286d08bcf20042f352eb8d8619e4192832725d61532962c6c30a8e19e41bf46e18dc220823e5c4910c891b9635e882d10621b94370881f0f964b142eb86caa5a71af421b861325a54c3e361828b073e0dea934c28b0c011f2635e87dd25ca1f2436886e50c9649a2986c82f0f914b9635e85330a62177497246d78d761b5a985c6310dad499634886d48fbb1ae441688310dca1b8440f87cb24c91b8e37187dca54f01dc9538356a61304940af53078c4a1a4436853058a2a139297fc61525fe1b42287c6c3033e4b82284c50f0cd61422981c6330d761a441ca86d28d8b1aec36292cb26031aec346862b0da516962b685a48d9f1a0436752ffa5961b2a97ec26504be165297dc5750af209023ffc6e50ffe179a366c6cd25f3179c40f882f0ffd1f4637187d0a5ef184c97ac6bb25e21b14979c81f0dca1f244169238a5e310ec31886bb0c96193c36884ad0a5d4bbe41187caa5db1114975c443006d4ba6220843d006d12b625687caa5cf00cc0d352c9a59220ca972c6550da14b8e2bb8579006d4b8625f85590a994b7e34786d0a5bb209c3cec80b0f394b6e3058491086602ec22952d98c864b5e4108823100d44e612e825722714b566a18804a50f187494352d390621b843e5882d0dca207c362864f0a5d4b4631292cf8d761b4a966c28b05ed4b2e959882ca59320643f752c787da16923ddc7f110161eea962c6bd0a5e193c36452c386460d82960c5d90bca19141648486a57f12d427152bd8c0e4aee35c86c48da31aec36852b9891a190295bc52f08a61f24417879aa56b1f24959c82f103d1d3e405874ea5631d3c4058834a55f03b4075802b01120562956c23f0c6e090a955c059047e18dc93952a986aa01dc953c76d0ddb200c37652a5877e0ff2951c04704be081411352a180b20984171823e8193010c15680c8a53f1c2494ec81d0e594a6e25f8546a53303e40fc41238246048433d4143808a050a94bc41d09554a5633686790a0d4a4e27484f10cf54a46022817d012913fe2d5842109fd4a3e2ba85ad0c014a361028224a51715cc2bb83dca513098412f82baa50f1b0c1428600a50b0604216928289ff016427f528380b2098c04a413d823e05f409e52818502187421f860089ff090c01a83fe89f313fc27c867aa4ff1074257527d80b6108404a527b856649d293cc11f027949de93a80cb0c3a0aea93ac04301911ce640e8738a4e30164938527384be01641028242a4df0b8c93752718486008404a526f80b20984122526d802a0024000807707de1b9c3c9c81b0f2549ae3729269903e1b32933c6b90ee21de437286e3103e1f44932c5310a66193c931c5d70d9949861ac835b0129497e35d8691072e1b6292ec42b0129496e92d86cd103e1b943b8880d06c2178c32f525b8baa176432f8361102220643ba5259833e495e1d09240a4ab04740a05253811214aa928c4b50a2a138a927c69b0a4e141a926c199033a00da925c4bf0d82153422183fca49320bc3b852478d760c8c3488369245a1b4a91ad2350acd12b63708830894f129c04684aca48b123c921c43308a5484e909854ca4831b0c142838106f532f635d838f0c6609ec36b922d06c931ce6da8cbd0dca207c6398db2a44f15ac3438611244d48fe09a84d4997b20b465e523d8a2a159a2c9c5730b2548ee360843f0a9548e635d863108761b4432a852ea46f1aec1c8818704f20d92820c217026a410291acd430fad31ce35d8c730d061b22919c6830c2a1b1a918c6bb246148ae35d922aa4631b5436b864b0ba61b1a917c6bb030e48ae91586e5103e1b2432586510daa0d8c916c8310ee7208c3b9522b8d761dc441683630cae1b52914c32106c1489e10b8584a44b123c2b352238d761f243e586e50dc2207c41886c50ba61b4265ec6bb197948861918366a43f0c94121521d8d7a12dc297521b877e106c34583de9a8720bc4164cbd997a1a4436886311a8548663718836a42f152c33c837ca42b152c909c4c5098e00da908c3c30805483e21983ed0905) (ReplayFast.packedGroup 6 0x8fa9d9d2ef0a5d4ec63409372a75f1b843db43d98c320f642c953ad901e20c29d5c0ab01c94ea609293a782f2055a9d2c03307f94e8e13885d0a7430bdc17c828904854e7e3ac86e8a73b05f409f539b85160dda9ccc32106c54e5e194802d03494e5605580eca72717a42c95391824604fa9c7c6e90eb20c329c6c6152575483e97786e1241d4e2e36e86fca71302ac98d53878156039a9c2c315062602529b9c6132575205e2478816a6d74ad495d4365a64a0d929b4c10901d54d563718566a6a310dc29746cd8d7209ec366534784b24aa299bc26f0ba14cc621d852ea5ff0c6418b8094a5cb1e443e652c1824a055a187c6e90eb20c3a95bc4bf0a894ac608380eaa55f0efc1ff527782e24aa2932c43724391fbe01d87eea4c71b04998525b8c6a4b02925c6bd256d491e35c925aa44315cc9b947bb8ada1eea909c6b925fd483e35c9262a1fb1b049095083808649da417c3932561208e0809336903b1a4c972481b80b6492a40cc38b248d205e316920e8b4715b42d1481582a24daa409c6c326a9203635f90fc9017013c9a348098ada4d42171c05905c5200e35d90828ffb1a6c9b447fb80ae4aba3fcc6bb24c90d9635f83648b0315ac2c04137807a04da2d0c56d0b41086e01f821a843b00fc10e4219807e08621e9c04107a50f4602083d087ab01041ea40c18076030205ec03b017902fe01d80be818700ec061414d809e05320a5c04f0295053e027814e8293013c0a4413b807a04ea06cc04d01b1037602680dc81b7013406d40df809a037a11bc051046d08e60288238846b014411a423b80a208ea09cc03d02711fde35f922087e3014c1f843f380a60fca1f7c05307dd1b5635d86d48e47208c39147b190461ec23f1c8230fc51bbe41786ee8f1b200c3c6474790061d1a37bc8030ded1f7e40187f88eaf200c3ab470190061c023cbc8030f2d1e2e40b87f68f0b205c3c54745902e1d1238ac8170e29080e3c282028ec31e143b0474d8f0a1d32394c7850e511ed63ef87b48f3f1f7c3cf47278fbe1c9a2f3c80b0bcd1ece40588088eb720643ad479190321eca3c1c7830f211f563c187fc8f8f1e0c3e347ad8f061eb23ccc7830f311e263ea87fa8eb31f543ac47498faa1d2239ec7d50e791b7640e86dc8efb20743c446db90361b6a3a0c81b0ef91cd640d87408cbf205432f46f19026197a377c80d0cbd080e39a820280ef1bc403b46e98dde01da373c6e900ed1b7e373807680371b7c00d46dd8dba006a3bdc77b0f0a20e4967530b8d764c2a1b0c6bf06c10da635f836886c71afc1b143678d7e0d9a365c6b90d9514ce35e85328a5f1af429745318d7a14c229ac6bd0a69160e2b585828b0b15ac2c2537980b64de294ec05725394c6e02a931aa557097c95552ad80b24ab2064c10b01914bf62b992fca54b016c952530980ae4c229c1c63125bd4b8636092e0a5371b0494d528d84be4a3209ec045027913fe13284fea4f3011493c5381814a49ea11fc059047d090602c824084870164121424780b2091a1ffc05b07fd100e02d840287fb016c1fe43fb80b60fea200c05b0801484602d9210848b01641224225808e089290fc059243d152636085488a8f1b042a3437f8d860dfa2a6c6c10a99151636085448a971b042a540cf8086033a065c043019508462bc8210878f15dc1e34141808a0502074c05501d103b602a80ec8b6b15d42da5255808a49520acc05702b1056e02b815a82bf015c0af415d80ae0572075c05501d5039602a80e481cf015407340cd80860332068c04301a104fe022813e82af015c0ab45958ae616522ccc5730b3116ce2ba85b28b6315d42d845af8aea16ba111c047044508ae023822a844f011c1134229808e08a21eec04907b90f6e02483da87c301241f043df80920f7a1f1c04907c50dde361837686f31b0c1bc437b8d860dea1bec6c306f948ce35c92328b2f15cc2cb459b8ae6166a9b2c04726c94c663609318a5f7016497d528b80924a2a90dc04924351b6e36d801aa6ff07bc545537d815e18021e2c3ff0aee0f1433d537b8bf60a44147867b269b130426180368f5317ec3d4521982de01049a647a98bf202cc97145a38c56168a36cc6bb0c62121c36c92190f514de61e183fca6ef015402c82f4a56318cc06b925f25620b7a9bac611042e0a729b9c5790bf6089c15e53718866123c243536f8d1a1a3c6c0536d9f1e06d483f536b89864da27b1c1af036a3d8a9b4c5290a194d9e84b81b51f514d9603e8027044d4d8e0118025034d1f9e3bd87850fcd1dc635c8770a63f15b4317869526c5208698f8820a6c708cc2d146c78d721b1a9b0c16d25514d7e33f860d25754d767ad90328e97202c3a552b388764872935c045008e48a67088e6b06563aa2364c6b90d9143f613d9228a09b43f40d7904ca10712f429846c78d8e20b6959882c8f4f202c3d34f93a10606d47c94f5b835e06d47ad4771a4d61dc29a6c4cf26994d6e194867aa6031afc13d838706c11f9e41c93008ebb1f9c405875ca6b3085c735535784963a3a9a5d34b00ed4d5617082e706fd1fbe03b934b01851e963f788190f494d4e40587e6a6a318ac2d046eb902e1bac03b47ab8f5601da3f2c7e510322092171c2e304814d3e27784f503cd4cf60fe933d0a451ef63de871190361c42407c823101e197a9a6c5250272)) (q (ReplayFast.packedGroup 6 0x54a61028222aa4f042c93a4bdd8d0619fc5ee5525844e4a8c13585b0aa470c941478376aa43166c1358592aa3f055c287815a97f3126424a8bf8aa3b18641eb859aaa37187416055198346500aa8bc17f24f150de34c94370cf554567c39143053645e2a89c6a30d5619ea0f4c05700aa07a2a6fd4df14bd54460cf92eb2a19543ea85837caa1b067ca85837ea5d719e4975550b8bfe0a3c14890fcaa13051c879479f879e1e7aa83c691259d541621f8544aa0718549df481d8ada207229bc6790a6e150490a837eaa034aec95a9330a9ff125421d86270c0e4aec413881f0f4e4c3424381bd0a65537ea6f8a62a9fb05e40ae54fb904e1ecc32052eb8a9a111497554f9897e141a9a4c6eb269153de30d82bea9eb143c0cf85ff06fd537ea6f86250da220c437094db14c153ce21f92e0a9e303ec18480bd26761d4aa77d2cf0bbe0d823f4c69d0b5d1e7e2c0844d0f3e1fa2a76c5c90d6d53ae1f69383106a1e9c24154e9a6621f4441486caa9cf189430484990c81539613c8360a9c716dc17e8642a9c30aec160831901951f8e3f188068b9f186423a847d0b2604342e785cd0129537e3488a5aa9bb19ac35b54db8c0e1b2a96ad2d50da1536630394108d5b4b5432046a5824e04a435686a50cf50546018802b02a251daa6bc15b29ab04a4093867a8e0b1e643824289851208f4a69c63705e504ee2678115027511fe2f485f508f111de23f85ef08ed117e239845f0c015346192828f06f9533e3b7870ca99b0bbca1554cb8b3e08daa64c61b0b29531e01d80fd0dbd53162c3846307b9530e2d383fca95b06d409c490d822e06bc09c48f18f321c6a3acc053009e439a185c6e90eb20c2a475c90d11e20e2c4754737a95a1cdaa60c10f096152fe23484b0a97b043425754bb8292005c11a54b98bd217d423d542b8c3a50aaa5bc093011612baa5ac12525394b6630392d8a9671034375446b88b611ac30054b182de045426f814ca95f04ac052836f035952b639a8236a957043423284a8a95304ac33d54a78412089a2c5c58b044d1be612f823e80e701cc038807504321cf438686f9294b04dc00880bca9471864a50c68b0b29527e2d585d0a93b0424255549b8a020feaa4cc0a50195525e39e870ca92b4cec37e471f811212ba06ec09901b9064e08d819302961c5438f54938146041407346d39a864924369465b8ca6196ca48d2cf291f48b41b0548d84ce089a96cd2d92575522e1348224a5db01249765489897e142aa43c4bd096a3552a42c65706c1520e08d8148a903028406d547f8e2a0522a3ec03d008200fc822547b882a3c3a2e3c6e90f12171aa3cd1890aca460aa3bd34d0a154f1634193c4a55f106c957547585560892a39c67f0d89516e30a86ca85b70b6c6d381b90f5631aca2d86d9a5964ff216dc2db070251c40f781b90db10b6ea22853b03724c3c3d582db28e307bc57f544b82fe050aa0bc28506f5300e96586ca905f0c9c1be46d995fa2ae452a86312896484a16dcc0310621b8441a87a70e9e1a441cb81ef03e607c457e886910da2ae452f80d715921a0495d85d90bae185416d882f282e1b641268409061d51be28a813528db12d426a546b8e121c4aa34c0a5034d519e05581a6a8cb041406854638c664b3aa30c75b065d517e09a832ea8bb0dfc193815ea8b736a4a078d3aa8b31a049c654238c1e508aa2bc13509ad514e9899452a8ab31ac6ce82171789514e3e18520a8a304940ac544f8caa1774297544d99aa123c665544b8d221eaaa1dc7d30fa24ca441b943aa89304d40db5447a87e1eaaa0bcab914be18c4a0b544583721582a21c13515fd510610b86870b0550fe1cb87f8a87b17941b4543b87221b5c36a85df0cae0da2a1cc3990c661b5aa1bc6a70b5d50d61c08b3ea8671a0436454318bb21b2aa17c5d9257550b614082f6a8570a043005429831e0d9aa13c2170659509630686151795508e1e78584a8430dbc33d434984660d22a0fc755283b1dac1ab541b8f6220c2a0cc63116bd505e06b848aa6f74dec1be53cd8d164f32a0ac5e10a5d1ede3d887b69a33184c68c4c218c663082a09d38505ed504634192ba9807497ca0786331805503e318925ea81b05dc0ab540ba5924c7aa04c691241d501e2b68695102150161c48cfea8070a441bd540188da18029ffc18f06d2179499053fd8d061b2216dc0d70c6a0b6a86bc1bb037e435a2eac5d525754fee377881ea62b4c540fc53f98dd61bfa9fbc1470d2e4c1625a9304a7eb17fc15f53f386460d8a9f8c17b02b94fbe2ed86d0a7db022425853eb830e0d8a9f4c3b505e54f9e318930b038a4dc29f2c61b0b354f8e30c83dea4cb1a049b992b524c948be1c8922ea6ff0ecc35b4b3f850a0dda3d5cb3f26fe32ba251c7ab09454f8605680eca7bf029c93a520f896e483a9e6c69927994f761e083daa7b70e7c9cd5223a44614bc2eb85dd277d4f4e3448810a41f1a0490792230a5e20c49e953d98fb21f5c3708d4327af4aec2e986d0a7ab350c29793d38bba1b429e8c02d06514f3e2db83e50b5d4f362e492fca77f4f2c36852fd8b5e16cc2f4863725fa4efc11f53cba5964aea9e4c6370b5d4f1e1048222a78b04d426b93c3a5764f063da8828a77f08142ca53bd877e0fea9ddd373091e4d569aa8828a7734aec9928362a76f1df41e953b584ca) (ReplayFast.packedGroup 6 0x541ab36c1792cd9575e0b695d6abb305a4aec557d82ca55f2aa2c0432a89573e08395cea95b05aca56413b82d204eaa65c2512995080e2b88202ac2b09acb0a54c5885653122c5c26b0b1558de2209636abc7109caf1560f84ca583aab1c5eb2ac557062f595c0ab6b06c4ada54c38842530a40ec62d1039526e20e949a81bb03c406e547584ce51d2a12c6072849168e34685a2902b1a6c40a480b82c6202a404c68d10110b8e13082e2acff03d4186957f0ea1577605195dc85c3041c1705531883654c2ac8c1052b2159f62129564acf710749bc52ab840a4aaa952c41b25494a36023928c8ef70e2c3bd92c2acf309e41c58360acef4f2ca835675a65220ac3645673831a14cab38d32d06cd09b62e985d9292106ae13681aaacdf099c111563387b658cc1ef566d8d36056ab35c1cb270d59a634e85b2a6d307649b45667809e05a4375537d820e03a4170937c851b0a34177937caccb0424b31c1d3270d59860859638acbf041c9d5565d821a11a4a4c565b837a572ab2cc5e90bee0aeab2bc7570e61595634d8510aca70424074525d84de497237cc2050df159461df95ccac9f43f40d08036ac9b10cc226564ba5ae1912b24c41d07f90be637d871101b600440a442f185f217dc17856478ada188c3ff564590721b5a9f9c8310ee64fcab21c5490a9612fc2b154a9a95211d2b20c21f042158fe9f1847aac7b4b8c90d83bf0cf60c9401b563b904e4d4c2c25639814a49d2a86c6790a6e5432b1bc0c5050e02ca8ffc27b103147e680d91ff090247e2a54c61d24ea11da3ddc3ed0b721eea95bc559256d51ae08a946a921b0404486412d825a52a2b1ac09901e202fab19c6190b2958c61528600ac5f006410d562d877657f2b15c201046958a620f8094ac4f06c401d81012bdb0594af6562583b2524ab11d3130f86148ab10c79900ed587e08484aeab530434ad4561d8212039ab0dc6a90d425352161c32b06ad0ae615c85f1058544060d79100ac3313d41fd43cb813206d4038933b0e1202fc1e594acac2f23c41f956158b1a089ab09d493285958460159274ac1f16ac121560d883a0feab05c53b0aa1582621383deac0f10841ff5605844654cc113560388de032a94fc137253e07e2b00c3bf08360f6aaffc09b017d57f620483eeab4f059c12e814906aa1c663b78718a8d7058ca3595a6a62307e49888354abf7107c1fd55f9824a056aafbc0a3020a032aafac8ad11520252af9c0a5210552ce02994b2abe3082419455ef803a008c04a55e7839e579aa52d33b294957b602781bb262957ae34d869907fd57a621584b0921b014c0208407269102a60b5890c814f029c0548600abcf13cca2855e5885205ec279852aabc716341ee552985aa036212fc25f2a5157860458093019a00bc1ed5481838e5202addc03d2b75577e0e893aaa8a305eca2855dd820a49d2aedc4290961576626f814aabaf045c1958136abab10842d59378aba705fc09f5253811a494aa35d46b0271001e3cb9313000e0fbaae8c0ff2a5d0b8605682e101d14ef620d93bca4bb043c92e55cf85ca090401680e8ab9b108c23083daab97028406c55c99eb63cf2adbc5fb0ae615e4ae080cb0116042cadb4ee59bb615946ee4ee39dca159477155c781564b8aae2ce5b0aca3962aa2d5952a8957062fd95c0ab8703cc6fd55c1858256c415f4ac5899e2b12adfc1632b4f04540a455a3ab463be42078f0ea6af569c9ab8e78ab7b05cc0b58e1aab774c4c3858138ab73041405180e4ab6f089c15d55b581f256ce04d80bcab6315cc2bc948cab5f052c71b55ad9c220cac73555ab9d96159476755a988d2032aad3c25704a2398aad2c041007e39baad1c41708263bc2ad0ce11035e393aacfc0f90202376aa52c7092949567623783e0ab3711a42535599807a010470a55979ba606d47085595804601e406555939e1e159478a5591814603a2426c63f1099563eac78ea5049a3a3aac7c25b04a239ea789cf0d0aca3c4aac6ce1b0aca3862ac5c1af1ca956260d78e58a43306bc08b92188eef179c3bb8366ab0f0b3470255859e1218fc7505583823e0502ac0d27900f6551aabec1b12af955fe37d80d8aafb03e404d81bb017a1bcc0fd557b8ae615e4aa655799d623ab42258dceaaef00ac06555759c9639141958e06aae705940a5557180a6013c71a556f81fe0c3aab6c6690cea15d42bb83fd0a1955ae78485651e2155a62b9857904d6089a972d2e509a9559e25e8530aacb15cc2bb83deaac70204045810d021e4882426c2cd0615212699d80bc908b212442680949087210c4228094aac3118421183dcaa8f0114aa3555f9cf238841958ebaaabb05f40a14ac58ae615d45648ac70b722b12aadc5730aea29cc53885b914dd52ae21194aaaab320c43b98362aaaf15cc2ba807f00fa17423f3c38f0fce20326efcddf036a3872aaad5430d6d554e733857f1d5952fe08694beaa5f1baca97539fa73e0c22aa8d2a305e512a608684a8aa9f06740cc92e2aa9b09a4113554b8d0e15fc19655499e023c4c26f8e3eaa8f047caa2c0a525c5550e2b985750122023c2e855418fa64ca41b1553f887614caa9ec42b2a77043c25755398bd217c417b5537841a0ca2a9ad2a32a5254ce30d8592aa630efc1ef450589fa141433d552f8e5e07f2a96c263048554ae08e817702b5))) (q (q (ReplayFast.packedGroup 6 0x5f2eb9e810703cd5f261c48b1aaf8f17d42a257c587120e1c58d57c38c2a4c9abe0c8270f3a5f0205bc627016d033eb4f80cf088a4b82be0c48f2c995efe9929300a7d70c8c1c493eaaf7b189c24a8640af77188c32057b9870e2f8a980c32326015ede13d83608f9718243e543dd877e0f7229ac77325de14d2bdac4950c895ece24c86090c895ec63128640976718245d957af8d8215d431b9280af5b524c17a57abacae07e2bd4c38b2edd5e9e24b8482a87b06341b14535a87a14d2b84c6132e115e962fa847c9a0b125424c8d04af4703fc98a401b8036086abd0c2810575490e07f840f271d1de699488390ef21f4425e92cf0bba14d230bc0bb0c2e490abcfc3a305e51cde100873704395e7624a8566af3709e4bcd57978c624b3abcac323071609b495d97952f2d5e6e312877aaebb1a7431b85b0a8331894a0c557f8eaa0c228ffc63323fd53de9a692e92eba00da242c28529ed02de219849125b61f2c320845304b616dc05c80b70fd20c241f287512afe1212bccc5570a895e5e13693caaf2b207c2ef924925855e4e0c393b88fd318dc3f4579189222ad2bc7c6e126bd5e36093815e8ee31dc41b0578b983a5a0c63757898eb60cb2bc3cbad246630e2a5cc5e92971519e0e99466a97352e423e8423095d5e16044831aa7f715ac9fd935eaf070c9c0d08378af0318943188d3aa8c35184412577f8ac61512afed6212bf95df613c877aaef700c40d257798922334a9e7c4330c824f3c2415777a81e334aa0ac825103e20449869414aeeb53540af5773a5964e0a94dc4bf0a9a5dcc94d542f8ee61b84a178360aee710fc2ab577182f2056abb7c6252ced5db6ac18141064e0de2a7ac19f0ab24baca7a576b8c621b423dac7b509a95da640184ad25bd5d9e31292deae8b1af436888332e8a20c2bb2c32106651d7610b94410eba0ccabb1c39129c952461c7863304f65242aacc1870722556496747ff8c6a10cc3ff570788765c1abb0c5f7057d5d7e412879109a95d76b5883d7078d5a56b4996950a89169631585a486cb0d94364575b84f60d9abacc32127f65042babc6050bcd573e13095ceaeab0e34b41575384c20c6a624cd1b1a7a12446d34c43988631ac2488c48aea3067cba6574f95520f3c572574d8ab24a6a993c279264d5d2e0d79070ae9318cc9e5543b831e50ec2985747833e5a82ba2c81125de505232fc6bb0cbd5cee319973aae872bac9af8ae48bc71dd42f1465f8bb6197c40893290bc720cca7745db8bc6176aba0c0e301655cfe31293caae7b079c0f180ab01d15cee3188bfeaceb59d44065739813203c40605737834606849715735901a306a1b8c3710c015cce21283e2ae630124023859aae5f01e401b572d887e11ea226c79d08995cae2b6862d0876179ab94c6c90ec31d84415572780b64d34282812eae4b029c06757238bf219ea923c3230d02491ab90c4192c455c7e34086b92e3b12d4b6e5247896a491ab8dd4a316ad477e31f91deae3315fc1e955218d165482a6ec66529b95c5e1e7964cae2b067c1bd57138822588ab88cbcf0b722f4ab87c6990b5d5c36333866d0d6d5c2e2db94a2ae1310cc2f357078c6a179a923c697248d5c160d784d4ae07016402d85b4ae0317fc15e56ff846a1d1c38b56fd81260902b7dc43708a55be630d8596adef4cfc0fd56f58c32164ab79c03d0082135ab6ec56d2db955de0449576ade3048c0a0535b806600d49ad56ef89225932378c7b50de15bb62b6862d0bcd5bae25f867aadd300d41eb9520adc3189cb7055c983625722b73c0a503595b96225908cadc704b40d656e1892219023f1c7e30c8144360d7910cadbf4434ac19064adbb1a4c408401b8e7a006a1edc42507b55b6e25b950a858317bc2ff82c0adb3011c02182b8adaf00bc01981a49a3f18243028d1eadab3fec0e090c4ada702ec30b829e819b042c06656d1a0e606d47c256cfa1a60704802550b887614d23e5c6270f9511c6a8592eb06f9117622e84710c015b2625b96c8ad9b1a6c28556cba21a06c47be56c9886e14d2b63c0a701955b1608580d0ad8716c4b60c5e90bea11d2b5fc42507bd5af63148642ad771724b5cc6990b615ade80181c121a14b9e01792e6ad6b1a2c2e493cd0b2a166420d83bf0c320f6ab59d05b035e441a3eac7d50b855ac602d83f9006d5abe0869638ad1f5a3c2a256ad896e14d2b55c05700aa079a962d2c50bfe1522a21d44318f14c6e179931b05f55aa694a96a7a53a1442b52c3252d0e0dfab51d50b25d60dfaa90c59b2a42088a9c9d3930b5d5a8614583a506fd4ece96f84bd276620c2b4fc0a5019d538e31b82f329c616c2b4ec5b70c85543e0cf950ead3702b41be56998c1a19fc2c156978a8e15242639695888a00dab49c4c508861512b48c43f250d5a3e33a8600a64f4aec9929326ad1b0a1415d568bad0e53423bbc6bf0eed5a2613b9374a91b1874a8d948d057d5a1e0168031034d5a1613b82ff24664dd43a6882aa7974f2c9675683a8224c94406531f8b724c7ab40c32127d5539619094e48b9f1a2c2e7537b8d864deab3bc6072ced0f2e0b583caa86f15d4a1b400780a6001a1e2c05b0789492e21b924a8ef71a443bd55b782ea0d52a75c5eb2b6d05460418150a81b0474a06465b8c6253aa2edc5db0cb548862f59220acf30c8cb3c55078c4a) (ReplayFast.packedGroup 6 0x60eac4bc5fb0cee0ebc1da8376ab0f15d46db9823190615cc6d68579058a091cc4986772b0e625ca1a956918ea60ec5e958978aea15cc6d685fb0bd60ea4be8935f0426209c15d935317a6510463a5587858a17ec33b8ebb1d1e3bb4752833f07520e84ac38e4306fa4eac09280ab2e5d608ec1185750af20b141238e8384663a0ac11c3230aea15cc6d68db730465eda741ce8307523a02c49d885075a626cc499897070e62747415893b12619dc1d985fb075a0ddc2b98575314333d4641989f8b7233fac4ed89b0cee0ecc2fd83ad06ee17cc1db988505e615d4c4b98991d7d626ec4985730aea32ec65f85b9198562661c39894b12f624c2f983b70bf662141d682f3311d6256641823317ed624e1d986b11db9624617f9710b11f15cc2ba8c23184e16e460f588da4aa390ac45cda1311316e46d4547ba8f6106420b8f04a8f751ec78a55618ae615dcab0563b8c1a19fcb1d935eb10f104c20c8ef2b10b15d42bc952cb10715d42bb83fc9ce33bbc2bf8e70b103375c6ee84cf1b8561fec3596a0921f25e45128233121d61b6c368afeb0d7065c0cd92e29d3f61ac74f57cd9b5e5f3463c57b9af7230fa9d1c5730aea10ac9d1587dabde49d2c3dc1b50362381a112c5730af20892b97c5790aee0204b9758799c4607046f4587784ca0902722ce451c920a6c6e34e6584aa09647324e139cda3aac1958e12b0eb39942bf8e98b0e715d42bb84f507fd61be2b9857530dd4ae63d992b8b0e300fc12a9348b0df31c42dc8c74b0db15cc2ba8afb0b722bd26a2c6230c4e3512196c321065961ae70684cf1d3161a62b9857530cf023404585d0b0cb19fc96c57118ae615d4b8842a98ae615e4154822584ce0892ac2d5851e395f3610b8bd6ab8f375c72a80f902d65f321cec01129590b6609295c685af05c4954835503e603cc07f876705ae0b643a0827b0739561eac38e8ea2830cac8a05863885212baa21d4431ad9410682088e0b0c303e40b581b503f14cce21493329f033e04418585f8c0e4bd22d2d31d25921692820c08301020114023808710f6251c50b90411391617630d85c929415186a3092baaa0b12fca825655897e5952c2dc4330cb55fe630297f8a76710ec9d95697ad264934b4b5859a7fa1d84199585780ae016c28853b7a76e1b9ab54c66d2d5161561e793c4b0a74c0c6575851a716036ac27c311057908e619f8238ac53016cb1442dd90621dcc419875b106a1d2c9a9861104f20c84343821728824b0c14e832d302e0ccc2c2841304b64d8216bc2dd0bbe0b5ac26c279071e612e31986c6aa7f0e2c9234f81a5de54fa3bcc1b51f0114d60de900c86d312f43bc853506d220c42ef92ceaa1712f4a85583985fa0bc2b91c69330714c9699294328a9b1b04b91854c8cbf12d4347865eb09353949169796a7a712dc9e9584785fe1f2ababc56b2ead4be62b5860d25f24d7aa47c81f0d95115e08695e8889f115c2eb844ea8474ec43f294228d8f1b1cc238651291d611e967864b0d8d61161c59506b0870c8ca77c69129dd610632892bab07f181cb41583d84d60892147c325051e0dfa7bcc1b11ef160ee10b8e6cb07318b496358378d1a4efac1ac443078d60ce34793beb0631a2409a8332905f0504ac1882eb05f1764a08582d8c265042c15c0a5006d51ce3069472add71b04b7547a58b4a1e942455827b04e4aeac14c1e30156079ac13d32506cd60964788148a5134a24122400d84a60c243aa873b0dd6003410c5429831e50a432e8530af1f5e3c4035823a64a4d7ac10c2132fa15ff630697fcb03f013480c581d8bfe11d2c0dcd43260560660cf923ab02f0a8407d829cb02b10fc92692e0a7ab4c349ea44ada56612b4bb5581387320e5451d47dd831a1f72c08d2cb0dad603e30686cea8db1454a36580da2ee400c166915ca90b1b5c36a85df2909602e13d97068f631ec43ec5807896a601ac04c8352871601e28a84d0ad4f199433096a70a0d60160c393cb0cae4ee2c01c5b910114b7630283cf25ba4ec2c00c68f241d5ffe31286d6affb12dca8057fb8b722072410c4950d9e208491e52dda5ba5bbabddc5b92f754a7e0b5929eaff316e4bde57958d225e52bfbc3952edd4ad60c292b4afeb181c36757f3887e1532b64c4790aad4ad6b6492b5276120b6319827b071e20b4a1957f180a601442d257ef807a010426c57eda59650cabf5cb1905fe2c2abf4c6270c523012bf2c41f07fd4d4605581a4a5cb1a6c35b46ad8c4a1ab4400523f8c261954325936b26a133ee247923c99f31a2491f4cf7892a181c2b388212575320e6418cf899b74acc09a84b725c9320ebf28cfb19b6207c6a186d10d22320a66dccdb0d9e181c67b480f863e1a2440757e781f605cc12d9314afcb33dc3128cfaafc700b401881acafc31e9c24554bb8e2a1d14a5d57df81320362beec67b025a14f40d657db8552097abecc15d02ae1a6ca6a5741864e0dfa3dac28b2e811d7e3da875eafaf00ac044813eaf1348cc10b978910495f562f28452afa712f499857d1ad321f949af57cf831a54fabe6d34b2b691cde21b85e68497092c39b571988265c62940c6c125015ba630c96e8ad4b0a3cb5255b784ba56da0a8c07b02a15e5e3479796a8471a14a1145a58d1a169268fc6071a3d51063089440aa9b0824aa6563d80b658f2bd0c3112f41)) (q (ReplayFast.packedGroup 6 0x52ccabf4973801a0e144bc8225312615cc2ba8c3f190633d4c4f894485af15cc006822512e6305c1c298930aea31c45968b8716a25f144bc8cbb161a085c16b85b9171532ee0068385044a25cc6388b512f8a25e42f985fb0bd632ea638c00d044a25cc1c285f30bf617ac1c4839317ee25e46388cbb8622584c15e4c71801a0e144b9822507260e245fb89790aea320c61f8573182e624c5d88217313e0b5a60bccf507122e0a4b9c573182e25cc57a81ef1b41308e7418be292e7305c00681c3001a089460b83930bf619dc1c2837f06ee624c4b98be318e2308c64ed86f18f131c62f985fb18e125ce0068225182e0e4c2bc85730cee0e142fd8377070208a41bf98930be625cc16b8e83184631c671793e8984719a433186b7296a390a4b9c5790ae619dc00683850bf60ddc1c0822906fe624c33486630b6e1adca5a8973042e389260bc5790ae619dc00683850bf60ddc1c0822906fe0894c4986690cc62cb45c18b0d042e399c16b833b0b6e3894a5a86b6944b17cc2fd805500b20bea4bcc5f30bf615d493995b105e525de73d8225001a0e1c1c982d116a237b40ec8e8c92e75c445eb49459d76557c19d988c8c5f2ec42b98cf5312615e41148db5187d160675d83391d1d0b5e7338e79067238bc731422599860b5c2ba8cbf044a2fb431785731976331430682fd0b725e3c321422585ae0c445d58225076a15cc4a28cba85af330c16b8575197e25cc4bb85731976624c33486630b723aec75282590d6e03fc93b967d193a0f3477c42d7998a15cc65d867f0c1a17cc00683850bf638bc1798bed0b6e4d7c41393530e9e1eccb4c85810aea32fc3178e2f0b6e25cc4bb800d3126330c321864104a60b2c2078cb305ae39f2006c575001a32fc2b98cbb198616e44bc8eed07523b724bcc575001a32fc66186230ae632ec2dc8cb3198a25d44bc86af2a86308c51283af24ba3b8a512cc171449308e30683a926be3b8c95c8826944b15cc65d85fb0bd6289260bc573304232ea512c2bb175625169ac8c32801b25141da800c8fdb15d42bc8261048516ee2dd80590be617ec1d293350b7719dcc3f400d982e1fb451298930be617ec2ba85790aee16ec1d18e4b1d560bdc74b8c23048649cc0498e6d07fa00fc770840d02e203fc00682932bba384a2ddcc170fda251451298931c8e38c47558e97184639b489c803f02e203fc2b9857518ea31c44a485ba9c631fb41cf8c171c6215cc61f8c71165a29dc191860d0cfe5e4a723c5f30bf615d493983a905e538c660b8c7a9c2715d41d18e4b1d2e3754939829b1cd9305e4a283a91c26061460b87ed0bf619dc2b9857518460dfcc504e138bf617cc3f69377312615d471883a305e60bdc72892731d5e384a718c5fb0be61fb49bb8945312638c492a8e9b1d5e39441768e469d5f01142bc85770156047c01b4e318fda2514c4985730af23abc718808f0112089c9c395749d5f17cc2fd8e9b87520bda718c5fb0be61fb49bb8945312638c42ba81571d36011c93992e30156391a74dce132aea0dac9a84e31a92617cc2fd85730aea15e400f802b01ce022c121822724420bccaba836b0705305e3f68945182e0ea4611c5f30bf60bcc7178eec982f0d744a2838305261fb451298930be617ec2ba85790aee0ea475582f31d2e0d341a7824324e603fc049808f1c2639b4184927924aa04fc01f87551ca238c40898715296606ec0a58ee109b60ffa3f6ca25128a4c9c5f1831f14c60e045fb8c290ae6307c306867f0aea308c34a98930bf215dc3b892bb285e177c2f2827f103e1e8c3f692492d0250f41b18b1b182e06149708c05080630441f692c7103a3abc74d848b049e16e4b3f5327a64e2514512857317c63a0c1d48e6ca64f15cc2bc8228a4d709e43b84ec7835e518275fc1d7025d3a0e60f8217172538be2ba85791beb09941214945944a3a0c75f98931d52561c2fd8677128a0df46fa926b30d64f6c5318b1b03de30726fac67727b62f8a4a2cec717c60e8c1d78e95128a03d407d8df52926374a4a2d8931d523b1c5f189451c5e0ebc74a825907462cb463d857318e2183433f8c3f283a1d549938308a83b624c7548be3075e3a5412c83a3281a3844937c16d2839251676398931d5215cc2ba8579009e0cfc0b38e810486091c176926f049209946fa8e951dba03d44a28c710b7761bc2dd938e9d8f624c75485750af20d341a78ec71d02090c12382ed24de49cc04782651bea3a549148edd2b5a38bcb1d92791c9d58ee2b980a1038e59fc2dc83a3170556b608e963a9d8f624c754834f0ae615e419f8e2f1d8e58ec0478177044e56b2763d8931d5215cc2ba85790aee0474ad69569044e3b74049859f07fa3b1ab1dc157037207340eb8e4f1bea03ccae586fb0e5607e409f95a0ab0f015c02c9890aa97389c721859f1c69392e2f985fb2f3d391e7238e23067e392a741c575144a308c75f83a31d0615d45e985731b5a15e4114935918e93a0e2ba85f30bf617ac18882bb057e49ccbd64db5842e399a512c5750af20b141238e83304615d42bc82c5048e17ec33b85730bd615dc5128dad1446320c6db98972b0e60ec1d4837d26be20943ad8db505760afc10980a52c7600dc63a8125063e552cc48ce2f067e3a026dac5751d2a62446da583b8aea15cc6d686770af250d463a8bd30452) (ReplayFast.packedGroup 6 0x5b42b98579058607e46118edf00e60cac7378ec3008e089c9b2822925460acc04582931d0a375c4a280bd012e02649718df7024a577c71982c5000925164a286f4916715cc2ba824904ba3be421585d080e70064756816d058607e46118edf0372288c37a8755182e0ebc00c8e6f1d5a05b474c8a2500e65abc6eb4073807a0a6c05e94a51166004c03986e6944b17ec2f58a250579305e2b985792b623a6411492a30526558c7428309058a0b349d58df6944700649378eac85870064756872f058639bc4a2c0191d5a56c474c825902da00f42b985750af215dcab482271df2024c473d4b3183d0d5e0b6835685871cbc3b5818182da09541614019928a00640c08e9902d6305c613872f1446239a613c0ff03f20eb476f8c23838a301677b96651bed288e0c08e9904b603fc0b58c05007a288c3754c17803225140da8dd7144b597477a49798106072c0ab479585ce577a00cce5512f2375c00c933b2b6a1e5460b8ec292f330144a2957b1cde25e4512825727463be24bcc94512f21ad477c8a239446308a4bcc10d00863bccc43897908163be40bc8eef04e249f2602c051180928967618a25182f0ec474c4a2582d6395401e80ff0dd61bfc5128df72cb60b34602d8851d09289602181310cea19dc2bc857700aa028c01b812f2c4a3bda4a2c131007a19d433b85790aee3bc460b98851d0a014406a81811d3209340b589451dbe289416282cd1bee01546028c270086041405180371d7e0392613cc05310a3a140c08e99049a014460b803d1bae1e54ae34c0583023a64c428e85007a014406a824d02d63bc460b89451dbe28941668df7058a07449ca4a259de2301460b938e928b093402882cb180a4e3a3cac5730af20a4c14d948b1cdd06061d88ec28033621401e8e8500a228947198163128a308c373801901ab0404778401980323a145128e3302c6251401e805118461b9c08a8181058a03bc3898429083a3bcc77795d9037203540758df680333a145128e3302c6251401e805118461b9c0808ef1144a308c7198e850e861e540c08429083a10ac7798eef1df2137ca65859f00320fca0c0ce85144a38cc0b18945007a01443898c230dce19a433b866f0aea198c0c08ef32ada0f147778c27296106067428a251c66058c4a2803d00a21c4c61186e7030231c426d852a98e304540b1814d184f0d0c76f83ab01fe3a62611c5750aee10144bc86b51df2103460fc3fd1ddd25e620286690cee19bc2ba86631de6102cab68978982f3bc420a95a30d6a3bca602c63f11cd289674283b71d320934028803d0d623be4511816b01fe1b9a4a2c25111cf1ac477c47a980a2094437342359c2a1fb47428575046a56c41198e6f065629c211ac171046a0014719423580ae08d4022811d25c62894602824f00a250343d488e7128a03cc6fb4945814603e46eb48e7a81a06e402b8045023a4b8c04b824f00a2251475780a301c639546eb88e703624c524a2cedf045a01442f985fb1bee0bec4a288e727f11ea60dc80570ae615e40eb81cd1bee1ea472a80f328ea305a512cc05046a011412780510bf217ec2b98579067e0ce47198edf00ae0474a0692e30372075c0e680b31bee3954a3a8171144a305eae595a527f130162b98575080a4cdc202953b2b45289607980f91bee375c0eb82e7014603bc0724235ab6208d419c83af1dbd288e2029887081a0fa6c398eee846b38540b6824f1cde080419582350e6a1d9c1a84005800a0cfc12783548477028c0644005867e093c02886690cee19bc2ba86630ece1db4388873512ee08ec0028017029a052426d81c103763bdc6fb8e552cca3bc40809313080a0fa44bcc3c51ddd25de127833f046925ce1d98ec2928b15d42bc80d92a520b141238e84921f1a1c3418bcc8c5f03fcbd5830885af03cc07f8dee844b06ec0de8de6801b15d42bc82d7121e25e40068977048638bc04285bb12e500364bc890f128a0b5c112800d070a624c2f985fb0cee08b41a1833905f618bc71581cb06fd25e64878225001a0e14c4985f30bf625e4116833905e60ed47544979928a0d74c49800d12ee1fb41c18385077125de487800d070a17cc2fd8c0505e5243e2bc8573128a08a4112800d0aea091c4878e6312ee0d741c38e832f71243e2bc8573128a08a4112800d31260ce47338c230aea243c16b8225001a0e142fd8677313208cc1bf8a2330d525de2ba8579048e15cc4a2822905ae08940068385312617ec33b8e7d1cc60cec713805712ee0dfc92a986b1c120cac4a34977af7225e410b8bb0928b08940068385312619dc2ba8579286a25141238a2517ee625473e833b1c4e25dc602c3b51d0128960068225128a0e1c51283850cee50d4614857312f218349af8c1d104e1ecc61397bd180928964a2988e92f333d41c38c1e928b00341c28677286a0a4c16b82250be617ec2b985eb0aea15e42bb8979144a0c44a1682f3057a038c11682431c5e010cafb803701260ff44b98c17128a36b46d88d4115ea1a5431693fd104e207c3f8930d258e5f3c6bf98151b29305e16b8225001a624c2ba8c75189e327475d8f0306760fb4721815518c925162ba85790be600341c285fb05e6090c1248e2f12f20b1411298930cd2198c4a2986d0d6e31c460b967d2aa5305e1a78c1698e362246d24c17acfa5694c3a8e7103ee)))) (q (q (q (ReplayFast.packedGroup 6 0xfa4036806f01de39dc7448e5d040206ec07482c505ce3b9c1a183ffadfe052216bc0ff02020b5c4598e9d014656a4750439d8ae615e41248253044e39da05fd33b0e120e7405f43e188124c4a00bc40d26250016002967d000a15cc2bb9609002d08d6083879483ff6214ac74017802e1d1cabd988526ad005e3a38005128a5584a3d85730aee005c78281ff2b3a05f46ee92791cb6589c92a8e3883ff005c11a8efd07fe00144a295611e0a040478a85730aee56f470d803d29661cbc1f0846f03fe37721ffc005128a55843a383b32b55005e00289452ac230142248747000a2514ab0947b046a213400b81730ae615dc252803d0dce4cec1f08005128a558411a85651e2605cc02486690cea111c2378ddb036a0ffcb1a853b1bf6015416c81d30a1a1572252c4490aca1d1c00289452ac251ec11a884d02e60d2c2b985772b1a56740be83e10de625e46ed844709431b9c99d8c1e889300142b98577089200144a29561180a2514002956128f61d1c00b8235094221340b9834b184e28944bc8c230dce01dc99d87ad183e129470b813d1cad1296ab08c7102fa1bcc93c84a50c7e0edc7244c719c32381c25284810c7e379470f8e0d020e598a611c84d02e60d2c4bc80770f5a308a512ca250009309e4a280052ac251ec3a38017046a21340b985730aee00f403b86eb0f5a1cbc0ff959d18470014ab08ddb094a18fc1db8dcc83ff06d40ff44a1909a05cc1a580052ac201242b985772aca0f8403f809108de567c4bc86e700ee4cec3d684a11df6376c60f86f31cb206d405f963524da37ec26f82d91c6d307e0d895fe92f300fc01d8978909b62144264c17835e288a602c0ef0ede567c0519602802f00142ba92a5000a2514ab08f0f0202564c0b9947b0ae615dc7818053180a378c01d80170dce1bac99d872f03f606e4ab283e1011a111c05f9635012e039c7024c05800a2514512c5730aee5672511c1172b75005e00281b503623884730811f002d1bce70c92791cb10ffe0da8005128a558407c85752b8a0ffc04d803b0ae615dca5986f5089202fa061c6f3018509c613892ec846b08d400249799b9255ec6e74977957e2b1c1f68aae92e739740d78e1c928b25141d98ed2858f015c16349458e8e15cc2bb960900091c362b9870c91cf595c18448b381fe03e46e6484d80a6014474347ef82e605c475947bd837a5bdcb2d476f8202570a3a3c6630cd21ada386c5750ba1112622383e0885f09c494843ffa54a3bea1a9c33b2b4d0c2e78684811e010b3e02b81250edd08d620d9882832714ec2ae40bd8ae615d499b4017aaca024409f400ba92a02f2002cef7002e001470a800b1c6605dc08e8193000a3854005952b1c65064e2ac815680170c2c77981731dee005c77a853b1caa0b3c296800b06a608d4c418eef09be2b3c0c98565012e026c77895a91bad0d4e29684db07fe064c0508df6846b0c2c1a9842b04690d4e202830b1de63bdc00b8ef50a7639542ba85771de215941a98403085d0ffe29684db0ab2064ca49809b1bad0b3e77a82cf002e3bdc0028e150cd2198c29d8e5507fe574c0d88dd708d204349ce95e90d6d0ffe77b80170a763954167802b2b5206c46eb42cf9dea3bdc00b853b1caa0b3c77880051c2a0c2c7798415046a0d4c92a8e3286a705cc005811b06a60d5e29187bd2ae50d4e2ba857709b6137cb038eee86170014a258e14859f3bc40028e150aca512c779400b800a38540dd81c11caa002c6fb42c7823a4b8a11ac6690cc625cc35b421982ce0cfc4bb83550e8e1db206ac1d90a1901cec348019885612ba005c0551d5d001677b800b000a562cb058ef4802f154477a400b80323ab412c82551d3256c47374005800a0064756816d001638cc08a80731bae086409b80d5002d086600c8ead0ae615e41958e6f1d860acc1144073801638cc08a804f000a3bc400c8ead02da00f46de85730af203f400b8137065639bcad892a32ad208a474c8e851df2568c149833f0c7e1fbc65b830b1982112416782c725f1005e08a804f1de20064756816d007a15d42bb87070e161c4498984052b46102477783ff09b6053419f8e2f1d09002e0028ef100323ab40b68131007a015c03983570eda1c2c080800b1bee013437387390e1a39bc19595d7026e3954089801704321dbc6eb829b1d3208d41a9476f8af215dc021982a8e1b0014778810100e6002c6fb80192b623a640268ead02da00f42b98579254655a41148e851df20a4c426400b800a3bc408083570e1601cc02b80191d5a05b401e85730af21c3474c800b1cde011c16c8e55254655a41148ec31d0a3be414982b30f52375c99d82c280170d5c385870d1d320014778810100e6015c00c8ead02da00f419595d7026e3954005801705b21b9c02187391bae0a6c10c470d80ae0064756816d2b6239bc19595d7026e3954089897905b10d5e00280d506ad0fa613082e525f50d5e01e80051de201cc00c8ead02da4c4c0288e8500323ab42b992a31cde0cac4254073880a105420483e91de500160028e55022e0064756816d00e604dc386876f116600641ab8eac8587026c07d80bc80e7001472a80191d5a22cc0b6803d0ae615d42bc8577065639bc76195b1044e55a411482b31d32024c77c82931bae03ecad988e70de9001600280f31809001600c8ead1166) (ReplayFast.packedGroup 6 0x20c0408047009202140438955136e1a2cb5a89c1137616642cd92710c0e18942db85e90be2186c461892324661a0c413976f0f660e14991486d8cfe4dca426c84d26be2702426c463103e350c41dc9550d221b44318899e90431894409c607277d1fb6140861d309d1eb6022804300923d1cb7290868f4b0bdc95682f08f3f085cbe847958caa20023b7c49929f51d6631893be8e8715ac9a14709897a53a2383c38101591716022804326b916b699085e528511626aa085308b03181c410446388c621ea252c68b27c9118e4a389c9026a010c023846311c20a04c278a05145e02040228049010e186c30e8a15133a12c424c83cf2109118e1498a37145e181c4e48947026a2814252846303de22a2252ca05145e02040228043010e2674258849901763d0a231c0210092021423190410c325482231c3a3146e2724a19881f261a0e0c23189e7256626ba231ca051392251c09a86890106011400f80872e8e067ca79831d12ea276c295815b28c2145483e833b2051108679e81b120650fa60b8906285d716dc2cc89b6855f1854935400b813203c400597de851b0ff428840ad86225b6202fc57f2c5e5c6202ec051009a1d648608fcd015a01741468f5705d6017c30c928d00c242e487b83e9218e0a6c46e88d1055e15fc875846321c10fa6083975280bf01347e6875900be43ac1eec109252d017e02f90f7055e0f7202fc05f05d60a347ab805d015a01347e68051218209942c3858921c242e422588bd0536431c083831a87bb0bac1468f5711ba265c05d886c80bf0bac1468f5700a243043ac928d00c242e487b82af1422265c2bf805f07ba4382175c28d1eae02b402890c10eb2187430d806121ee0bac20e805f21d60abc4cb42eb815a186c30e804d1f9a1d641ee90e105d6527487542eb8eb2014486080ad0c36018487b861d051a3d5c157844b132d0a3602e804d2b223f32030c2650842527a02fc41d083643ac22590e080bb01347e6805121820b9405685f1051a49cc175805d05720414051908280bb0bac1498051218201347e682ed21b60b9486382c5015a002403082b71eae017c02e81b9037e42c4a7880ab07d20e040d2405f85d602b415b8f570c3a0a4c02890c1009a3f3417290c7058a002403094f1036206d4858902d24f2545c048808921e212c42b290ea80bb0bac149804d1f9a014486082e5218e0b1402e805f00c20c3647381fc85d70144860828d24e642e40268fcd05ca431c175829b2bba3d5a175c28d11ae238c02880530b490a363ac8051218216ac87b804d1f9a167417290c7015a0a3431f90eb02121074255846721e50a36162805d00c6018418687550f161712056c04d1f9a014486087591c8238fc056810921d60a3417582ed05de038486d86012baa43dc15787ab14620e5c44d428d809a3f34056810921d604147ab8107218e022c02890c10eb208fc12286f9041616ac85c82bd21ee0a6c15788dc815b01347e6805121821d64720828d01590abe157863f218d02b6074802f005a02b4057928f2dfa0ff2146c04d1f9a014486087591c8238fc17582e505da0bbc14690c721b6180407395d521ee12943ac83c30862012c41d89a90b0216b4908823d12d600dc518838b130e1bce0cb83272d4116b6026805100a60fdc50d8a310c5a1e922c0c83b07864de41fd823d2d6225ac518838b03c6065c4c344a58eb218fc93f90ea855f0144860804d1f9a38fc7208759094a0144860804d1f9a0b94130810706360abc86944a585ca573c2d6937c889318fc20b938e87d306d40d8902d023e42c21d8d2ad285a08fa1b4ca93154618c43458aa1152a2a74c07881f1a861b44173c69114f10b66307879e85af155cbf985508477133ca35406d80e203bc00280f901e60b5c036959f1b7e02f41f48de31b960b1c6ec83bb0b3e08ec6e282d91b8e046c0dd82e707e623c4ab942e7858e376426f98631bb90b66b328de08553585c405423b81f201b416b959f017a378c0798dbf07d2372c1638dd90b3e0aa402a82d904750aa600285730aea011c505857f1b9108ee07c806d1b8e0b5c6e982a900da03e416b80f31b7e0fa46e58dc9000a567c05e8de30afe0b1c6ec859f0ae615d411d8dd5037e2dfc0ec8de084770b9c9b48de080db0b5c080806d0ede08ec765406d80da0b5c05e83b70e8d01b6079806d058e37e400282d7017a38142bc857328ea37ac2bf804301de15d421483691bce1fb46f6859f141a06ac6f8833f19690da6214800501e601b41638df907760b5c05e8e050af215cca3a8deb0afe010c077805702f602541308ded0b3e06443c79719088e12a20c8c07100de1e242e1406d80da0b5c05180ef01d20c44b3041378d220c8c1b4406d80aa010c05192e305ae0fa405e85790ae651d402e80ef0cee112407482c5102601b41638137022600142fc86750aea388c7128e271c6a552cad482010776532c641854b03221d0a163c5750aee592209bc2d72c4a08ec76c406d85ae028c07780e905ce0b14224805500864b8c08983e9017a15e42b9947500da01bc7218e8f1cc239e477682c71c4206bc1d881370e0e1cd4b1583b70b010ec62bc857328ea557c1d88edc83af075c17380e48323001402085730aea08042bf86dd0322364205ec42b0179112616b80a300aa010c97185790ae651d408995a905ae)) (q (ReplayFast.packedGroup 6 0x11c14283812a35011639f809d079e0e141ca839912aa253c4448045116e496492092b512b501169d888270e9601121e7c76909621a0c07e8607008e4af4362976f103e259c4aa8d432d6a4b444b18655079e4f14427476981fa263c175894e813b007404e88fc8e7f03f400e85c511ea23e447793b1103e350c3b445c581fa1cfc4c0894d0d025fda258c0fd1226248c175c6812edd027607e8625003a0bac2e280fd0c4a0bac04e84b1003a03f44778769b08a23a2258c0fd0c4a0bac04e883b0102021c258873f122e155c42981350f591cfe07e873b8c0e0a7e1c7829e85d7181c0238049106a20c43d986e12fea263c24c937310da190433e82ea813b03f400e809d260e23a204ec0fd0c4a4c0c3038043008e253c4aa809d2762209c3d9864505fa0bfc45b870787020ae22e2c8f52606253a231c60718050ef698188b681fb03f44dd429f84f6612a04fc38f3091011600e88e904ee0214010823f008a010c427809f01765b4c1658f3681fb03f44b44295871e203207ec01d120a4c0c41886e127624d7c14f401d803a1c1c4268463052a03f41de920f11890ef607e829508c61a4445b40fd81fa010c02387ec852b007438384630c2a0a541de869112b6118c3488707109a48cc40f930d256625421dec7070c2a0a5407e8447109a118c1de829f0ad6234410b9233104a207c3ad88d712d10ef638384630c4a21343409502852b00743838463125a4bd448f40fd8e0e213423180fd28120a5214cc31f0e850a5607e8707109a49944a740fd803a256c383884d003a1a0423186911042278a060d2cb257902b631283972ced00e640f8d43260d0076383884d0d02118c01c92bd103e350c00e9307013f213c09a8912813b257424c894e80730074471884c803f0f3c468401d909a1c1c3408463013a0074bca8968803b007441e82950072085c231809d0c4a5df4489401d813a1c1c4268043008e027c140984f0c06187400e801f13a20ef44358995127a12d4c2a401f8e0e1294426868108c61aec95e8825103e350cc22891312c6255c19084b52dba239c4b3401d808e010c140984f0c3a17bc25f9799008e02741ae80430502613c30e85ef003e00742ac8557034a590a04fc09d109a1c1c340846311b64af440f8d43308a22da04ec299013e236c14c809f0102010c0248087052a22ec21f809d095e11e204ec299107a027c14a88bb013a011402480c10afe421c23388c9015a4212060c707109a1a042318299257a209c3d9809f0c0e5ec446480ad892a22fa04fc043008e0a040568381309e187414a897c813b1c1c1de860708c620f4360884d0d020b14022804300924af4413881f0f6602746e18f470aae10fc04f80c11e925ec4353848d11e211fca1588ce8183010c02283bd0102021c31f84af1e85027e38383bd0c0e118c31280450086011c0248f390c860c442db88cf0d16166204ecd430c4a1aec2e286430c8a105c12b80fd013a030437a878b263a170a04ec2570026027404f821b2c8e1f5439f45c584a603ec18487550ea61cec99d821b002603021dec8b30d16283a14cc83d053224f410b8295053f283c4ca868b11e10a66149883d052a00e410b82990e0e213434092bd104a1e4414a808301020214043838312362114498843f28da249c28781ef11090a6641e82950072085c0418081010a021c4228917126217140f7819f11090a560408087088e155c25887ac807320f423187070c4a185442686810d760114021803900920a5495e906d1e7a383c413829b053203e43f887b320a623742f383b70826095c1de905f07a605c44394295907a011402183b5053e0a5414c8f38853f118c383884d0d024af441387b30e9620f41da886307660ea4312861505261aec02280430092179c21888a11e823cfc14f8f3b077a094c0b889450ed21df41e99719081e5ec24a2c083008a010c00f835506763cc4a8f83829143118c383884d0d024af441387b30fe20ed41d98615008a00e4024829b20ae414446e83bd04aa05c407c84132e3221ce3c7877d0f121b9cbf885c290c701140218dc10536382a42fd2491a860e44a42483d909a020c0228047010e22844a2883d0ab214ac823885f0a2a218a41ec8a10106011400f804710e640bc41e81bb02ae4082450c045008e4124450902f0a7625160228047209522860228047008606c479a4873808a011c824853b20951c1e4268463008a011c4a2839f0e0e250c46f89751426085c4bc8873026a410c4cb819f11420e5c4b8499792ea284c4a2870711be21344398943042e0114023813500863cd40d8902e92f3251438388df128625d45098217109a01140238873026a154482449758d1623c44cd89450e0e237c4a1884d008a010c43981350176155c7a34945931625144b8496b906a1eccbd849459452118c1c5894511be118cc22846310621dccb3c4945909a0114021801f003a011c0248281062212945098873057a250c09a861d13360f3c83c83a3114206940c3903691e3011c02486190b35239e426868511ce253cbd7895b2ffa2542473c84d25ba2542471c93d026a21aa46ec6250c85235e34486bb0d220c7c37784cb0665129602380490949234691987e5244d17162e280450086572245ec33b1e9922ce0238049141e166c30d88da91531b84365487b8d064efa426c84d08c6) (ReplayFast.packedGroup 6 0x24dc363c68306426162198c6c7062200fc01e8381073e4e6c49b831d0d060ee41a583310eb62094a6c8a188d8f269c01d86c71326184c4f892450f3a209c9b988998d0624da363ca211432181c30e8899134e240c31a8041000a4bd431c89e10d8210fc92c8601190609d41c786c6913328644818899144250e441886e12fea26e24d4c03f008219fc2c249a185a2239a161c0fb049a4d2c161499f848a091c049803507f9007600e93328b7700742dd499d803a61aa4cdc01d2c51265e00e96a2932b0074b4b498f803a60524c6c01d29ed262e00e951088e300742384981803a49324bec01d2d2925e600e94f492eb0074b934971803a5ac24b4c01d2a1d259e00e964e835700740d54963803a58f24b0c01d2a19257600e925c92b70074aa74537803a14da2e7c01d0b9d255e00e92ea92ab00749bd4953803a51da4a8c01d2699253e00e9384929b00749104947803a4bfa4a2c01d2429250e00e9262927b007490b4931803a4ba2496c01d25c5249e00e90fc92470074941491f803a4a1248dc01d24f900de00e8036812b007404a49178466245a143c2bf050e0a140d24917ae464b24bcb49138cea19ac33886652ee9242ec0892bc92130074214932a920b059c0a4490181261194af0822107c50f8602983e091fb1af49e9434987260d2205fc0f9017d017e12b805e8433093c10c48f98cf25aa2307c60f2e2d23d634297fc91e31af4c0548ef8d065e22470c67f11c123a656280048cfb124433e470d88561c323dac19b0f69233e34488ce83af041c0eb48e781e6596a472c6252fd1238e07897de80bb013c02e48e18d724fea46fc5f52971237635e941491b7189cbd348d78d725c22467c32128bd2326344945e918b1a0cb3a48c38d7a5c1a45fc6c12d1d22ee30496ee916f0964ae848b3855659821f0c10107c11eb622587ac915f1b843b98321282217641b048ad8d1251ba44ac01d2e6e4c62448c1bd1f9520fe41f88ad112220fc50489b1092a28ca330c6610cca1432448c05500ae22ca41fc8af107e223444888310dc250cc4d04891a87e254a41fc83f112a015402b8891116743a40e09016912307bc24a886e907f225403d8025027e224441f8495113920fe443908d026a20fa457c8a5112a07bc43b48a180b6015c25f88a0912b22544da48a18d36143244aca0313f61a0444a80ad12c1222602d80572ca92216873848121d521ce0e281c31f9921ae80e81c121e5218e0d795d690a713cc9f8450382f2055c0ae850329a9213e4278f9f08163e62427c409082a3e6a3dec01d24c11e5e21283bf2c31128601d84a08e0306ec0a543ef81e61ef200ac7010f2e036c00a83ee909b0454aec45cb803a098c0bc98852fb201640f2884d047e090c956869929aa056c28084fb0cf61fa419485cb0516504a426d88502f200c4106966d02b613ec33d48438c0a181c65c483d8776101c1ea483b807603c436f47ed80a6147428a95fc8fd7029429d81a68fc31a8c355812c8fab10a4a6047ad81f2307a3b4c40f082e47923aec01d2e6e5baa3a6c6270f661e9c24893ce8cfb10cc31384828ce70d5438c814e8c230b441669162865b3fec7f782cb20150a76188942d05e24aacb2c42778c1609dc17f829c8367359410b86870c220c8413c832d28821d743f087eb24921d341b382a103662b32196cd650c2235bc4e5941104f20c8410b86870c22209c412881f26a61d2c3ad9249244e0a74c0b82a1065a0ccc1b3841304b206cc0b68a2289b30074339932f24d1134e0178033035912965be8b3907162d2a1dec1690295021e24c9778810b136432784d281070a2c179408185720afc103822680930eb4a1a40478c6e5aec12f96b4808b0cecadf40438d024dacb56402184ea0af200ec3bd004200740418081010a021c4858a37145e26bc31486b90d06181c50284af092a010c4ce843326e6209c3d9864505fe19f4470898d094a09ecbab8a168087008451b8607003a242c3148043008e012495e88270f66191417e82ff11c21874022473f8bfe11e2383c2ff2d1119f6010801d12160bf417f88e10086011c38345c58c0e5d522cbc3872d050f3e2db96f8877b00844a3431b836a06bc7ac42c18d0e509a04ed055036a3dba010c01d0102010c0238085079e0bf418d83b505820084514809d0c66010c02484a513fe284c1de8605100a191424684991336187423c43cf804228a404e83cf05fe237cb6c83811286262c1c7880d09634ca441c97fe879f0084514809d0c660ef440283cf14261a2c02380492e621664301969c877b00841de809c879f18144ff8645092a26aa1ded81b12e103f61909490813b008400e8908808b5c0423c40218042011404e80fd003a0ef447797a911d10ef601085c4813b19f4340867f11e226da010c045013a0f3c010861907790f3e07e86070c4a007445788b711861a441ca868127950ef600e80830102021404383bd11f223a45ee88e51086240418f8135042e61621dec0fd077a516440f8d432606244cb428962877b248cb4289b68043007401088f91186248c34183ce804303f400e8083010200840248085010e1a0495e881f1a860ef41e788e911ca210c18f813530b2085ca908900879f03f495e881f1a86209c3a58625008e0124981827705fe244c96c93750b6e165c4b143bd803a0ef4457409d8086))) (q (q (ReplayFast.packedGroup 6 0x22d2121c20d048526be53d8aad07162a421c3c387151d26660dd81c11fbd264e8a4832b233926261908323186522f645e8f66930b47548a2857f2391260e348868d0d1e328245ac8b51761063e08380948313063c54d818919d1063e0c3818f15b525be015832892cb0c7c34897449297016413280948b970bc42e581de916f05c445b44bb8f3a4bbc25d4949a46a5ffa4a0c209045124ee096867b27a206b249cc6290c4e188c6004935983212445ff492f8932123c55c492b95d25e445544921872a537a252cf87036a41d21c4c4a507220e2248ed1b120ea133c8df491995c62a641c58a82922b15fc1974911892a299a487c087289a33ba043c08719921254663490391f623fc1f68c9f071635ea47fcc8f071634fa47dccad071636920d9cc5b177206cc670438999660e246794201a2ce46748a4820121d523de47b8bdb07322c7247bc395072e2c3a45acb91072a2e6a458c8b1116923ce4798cf319660e1c60e48f391e62fc41ca8c8091e70e3c1c58be891ab0e346428399165d234e5fb8b13072e2f92466c38b2f910e361c78387071a2d0a1a2c6910689231e49c97f11291231620596229183101c18748b9a16207047f040938126023c29545c78afe104c2e34219990a0c7c61f42018402086245acbab070e2e4a458c38f07162e3a298c77325de0634b3985310bca2352327c5d70c9e14ba197cbcd065e20c437093fd17310cbe1978385179e1fe45d24899a5965ffa44bc6832f291de63448cda8d8f1de48354533871e2312197c32f179912ee21b860909321b1c299432f979e2e94348832f17822f2c31286e4865f2f2c5cc8ba5179e234c48780c1015a5e545dd8b0912f22eba00dc31f0d221aec41988310eb620443b9832f066612e425d92c3069a09f413f801a911f03b4075802d011608fa441c259269121a69f9984490cf16e4a204861864e065c1bc4855891e3522423c8471a3a125468448478932124469f47e581224fb2060c0c12ecd1cde19087428e5318ac3128c208e4b0a0cb204721853656d2213c42707820f7a07dc03b01f64c4a378c1690816137c291435782d20d5a363c1b12df51a562b9868b0cf5178626b86d50dae1f44a2745dd8c365282224c03d02d603fc36f43ff84b61122009c24d29761bfc06c801100260ffa2dac1c30676053a2d4c28b073e0bda2d0c69109ae1f4435d84b70a5e17742f092cf101e20c226bc83709ae1b5217dc69906960d6c1ac8345045a16d42d882fb05e6041c48d44d7906e1b5c3188691106e5ffc64840438876010cb6d85d92ce111562d49272866b0bfcb5e406b8d7a1cda034c10f2a7a0f642574067887a0f1a032c03b007e010401e90491e6a11bc822400786621b1c1c0800712de289c34a8a3512820c7c01f803d1002260c4194007807e00f43f280070c2a22c434188b5063e6162003c00710d227dc03287291056504449d4065927600f401d81b703de0d74001800100ce01a401f8683282220943ad8333066a197432b831f06aa1d9c38e8195244628b2003c03b007e00f403586cb104e20a43a5872708aa019400388cd10ce24d413b81b70d06616447f81ef030a0c74b50889680cb1b2c4148727104e1d2c01d803f007a22e448c8855054209dc3419859036e09d403288f2800f01ac36588290e4e209c3a58825000e16dc26b884710b61a0c48144d78d1618642ca96e90f2200ec020803d036e07bc0c285a10e421a0444c84d7120619743784721807e230413b88f68b43097c3458041007a0e7c145828f06fe088cb37866d064e01f41ac82f10d6e00dc28980e3010a223a035c03b007e00f449788c710c21a0c9198827104a20a43a5875b0e4e0a8413b8333036e09d447d8065863a06141cf837e800f188c3658827104a1fc43d9875b0f725ef4320885703de159448e800300ca019c0358069007e00f43419859066a197432b831f06aa16843b3876d000e1c440a484e48d8f0cc401f803d0d8e259439089150d061c94a0888250eb6252c19947258c0e2612390c3310d8e259439088470d065ca44bd472186621b1c4b2803f007a1c840c2818d030e1c9437887f78d066162378c6b90ada00f4497892b110610fc970892512421a4c34084b50de251b2392c32106462442390c03b007a06dc39287210e521d6c924882b12f650c43fb891092cb00ec01f803d13fa21c44c48941064225940db872513071d6c1998689137d25960c28187113e25940c689d329e627924b2c3210d7e15b434989bf11b322b434489ae8f37181c60197668ec31a349094455807600fc02086130d96209c3ce874b08aa179415088c712ca2362363c331007e00f436387610f36184c3658827104a1e743ad896513051e6e51a8a2712ca1e6c6a1931c9307261449d897b8d06264a3b0c9fd125e260c341982d0ec2264a363c99912321b1c4bd49b7808224bc91389e8935f12d4378494b863e252a4b2c03b0082259244cc68111324f0495e49ab8b72269a4d4c0a5034912ae21184aa920700fc01e890288a300ec02084330c12124422849a7903a4b249c14917872a245a4c9c03f007a5d92198c331143d259624c844e926f1a1c2c248d58cba0d9a44cc4b72de50cc619888d50c2a226495d881f1a86259450c93071441240e3c8875b2de6197419947e58c1a4d7c3f289a886630cc4641803f007a) (ReplayFast.packedGroup 6 0xd42728d1831ca203d480b4e6d86724aa25c9ce6d037a2e4a736cfdb03763f22728ce512305398e13493c69cc306bc83b4e5b83623e8270cc0cb056e029a705c2592629327664e81bd03763f12156c2ad2d8935968a38d652119276e4ed81bd03763efa4ccd5891c31224670589991121184645a80ec865b24d416ac611065a0b548be4e59a20a06bc82c4e57a11a06d47d04df19be244940dd90dc9cab3e2c0da907a9c97392c8294e51a1d2466c8b2901702cf059c70a4e4b836a3db239fc5f10e7d391eb3e94009c8759f423a444188ee00bc220963e816711040594e4185a2475255bc6230c4e2ada71acf850362445a6e3c63f1b8d38ce84c81b51f55381602790e49b8f371c719903e8637381418d81b11e7138ce0da8f649c632c1417f8b109c4f06bc0da8f5e9b9b37347dc4e259eea06d482d44758bd617e423a4e238bd617e423e4a21aa4621845104911922229b216ac2d522a5388629d8552925b19dc33a892c9c3736440f34e1780fe01ec2954e15867e004a584c04f1611384e1288c030dd5309e020803b184d382e4cc90ae9c1314f42a843c1884a0f04b194c3f9b6a4812611cc23187e44c412b917096b3124c24e8b589c0f3d8c81e81b11e8d381618d90309bf33e240da90769b8f06bc0d88f489b8761ec6e181af1b8d09be137818e9bef3d540da902a8187030c94c4df1837e070c85946118c220cb26f7c68319ed37b60da8f9c9bd7031406394a89bcf336c90290e9233636d46f1c33b255134e60b892a69a2f2cf42dc8b3a85630a8c15886009a0b341469c8d050922345a6eed4a90195376e83781af222537662f793f49baf17a4bb04dcfad6624bc31f8aa59b9e44a2497d12f035e4262495c92b125e12545524dd5883e10026e7c1af211937360da8f2e9b9757e40f34dc98ad615b46d64d458c4a3512649ccb1092a324a15ac2b52c61371645a867a9b8344fc8dd857f235936fe01e8dbd82d64c526dac413081a4782602c16b02e230126d8c16b02e24182164c2970592002a6cad18f20de0cac89f4d9182f657e26b2c32b233535064a383b89767181c3058bb29a7f181ca7d94d89a1305c49884d0380a601440268fec99eb00f4020803b1e813086b0294a718412c260298b0899d333a40df81bb218533a688181c32141336e029804f21c5308e61f8c22984f309c7b84bcf81fe2f3a664c03d007e00ec79a4cc783864202662d1390c7e0c247c5829b2289330e87681c323a91da6204876897f3070c8644bf197e22fe265fccbf232e435419f9160997f32fc8648339217932fe19d834322ad32ee86f90f50afe42da65cc33b0686456265bc429297932d62f8981c925b04bc4964ca18aee4d6a600c04f180132767eb81c1214d300e0278c02976303fc5d84c858376070c8914bc182d62f02638c0ab2c3930fe12d825304b2307c89e48498132070494c8a2f0e5a0bfc4244c279f2e18fc7ca4c23983e305a4a0c941045230862bc867a983f0924a9a8250982f095412e9136980b414431f906881bb20ec37d80dc9807014c02890ba980301440268fbc97f344ec12b91a297e3095412e914e8f77188c3dd4bed80b2098404a4169809e05a45624bdb8aca462a512ca250a192b1612e8ac487d305cc1f44a19a15a070c88f4a17a0f6070c81348cd9ffa401c2da8fc8831f01540c7449f942e28640e281c31f75126e4668bec892f127c24d84971a052f3e07c81011ee52f3607c810101e63caa5e5d187002e46025e0c17102ca40925ddc055020a02525d8c0f302023fe2324c0f901e63c92323c6490ba6191a5d7c971078d17f62f685fd08f5187e31b97028b0f161c30f4ba5a83e0c2249acbf9126a2fea5ccc4652bc52e4e0e090aa9723044404a4b8f9ea642d439090aa96ff05ac0fc4b13a40a15949044b09809a3f1a0a6c11502992b6e0b281732051009e0138094802f014c00b44ab821212aa562c419254d0566b0d815895530b2c1688fae953b0b445174a998a02057a3c6c61b07a31a2c2c9400f82d602a460b870b001e1e341e84a938d82154478d4a918bd617e423c4a678b220f8a51bc2ab019928ce519916f04a644ea519c25504b244d2128ca3304a2096c126915a84a328cc8a8825122e128ce127825d04b24552518c205254128be0fc933f01b113ee27d8912945b05c4c384a2982f6266a513c99b085a4f22512c1cf0a0d288e172871984c208fa1a8c1630676011438c83509443500c01b48f9864e23e250fc6390c01286ea9183a12d1510867ad8420943342940e08fd4942f06fc0de81bb1f85004e1668012942b06f40dd8fcc94273f947fb829b1e51283e0a98182941b2a7c34088208f431254313843b09061e8495e4a0ba5ea29f2504c1ad306a00da1b0c2790c2a61041b04a058d12515a498c931250d280e14089ff8ae6186c30044d98cee13624fed2491a860c8c1c594ee93f71854c2649f7a8164c0a4f8c423298127a61528207840e088a0b6c25d007a05b4a5940db809e0be406d80010dbd16362379498884f1634aa684270cf5279e35c975893cb22b49e093fc93c7196c31f89a693c3023cbc2475f864204d43af983093b73f440e090a093a35d9ca0d946c9393145491a9766938314ec0ef4803831a0d9c9968802937740d40da8f5c937304d410b904892df41fc0d79120916b00b44b748b19162)) (q (ReplayFast.packedGroup 6 0x36d250bc259182d25f60b58ada816f182405b4975806225d24b1c6831d8d24ee140984e92730e44c0244a181f212821ffc10307fd24d634194608eef1b0c4b14441897e1b043bb892b24761d9c22047778a26474448881c3240613cc874414d99b6330c50b825b029a2fe48cb44418d823a14220877689d33b7c3b38dce89a71abc2b084e886a7149c1a984a7297a134a424ceeb037e397a1a9c4a710920d4c360869b097e48ec00b86a9252604b45f384bf272e48ea488ca3d148628fc6f78a3889630e4425848cd87320e4446948498a4e52f406e80171092158478d4849802e1aa4294944b2fb2005c359856126ce21223b3c67b025a3a320a6c03d25520d543b38711029a43b420690e28eef04b45f381a4814f029c74347038a525f62258c4b106c5005e1d980168c77079cb558125006d0d4ea8284a6803b014c0269010802f512c00b86af003a13a200bccb7002d007600b801d037213cc29385290d5e0ea4a5e832d17760924ac882c5020a028c6e78bc12bba49ec77b829306a618bc794891122de0cac89a45fd81fe04048c144f1814604145dd95912bba49eca66827289db014c7024017a896005a275c6cb0d025d7a269d67d1c450d4e87491d1240a466c08d8352802f134c00b86af01ba13a6901918d0c7e483200bc4d3003a381c0dc84db09de13cc0ee80dd17822f3c3578ef703f21cac3968711267613a400b8f3922f9005e0fc8731060a3cbc77d803b0c7e005c8fa44e99e5656d44058f5489a700741d4832c88631a44532432d83be13cc0f242f585a203d406f8703061109162d5899e81bb0424c31401d8d5203740e581d300aa149c35786a1003a1b040cc84bf256e5a4c4ad897d0cf614441fe85f5041a16c200ec1d10396545c5e080ab00aa06e400e958505ea06b431d838109d6577476f8bcf17de2a741228efb1e5e1cbc12f825b0c7e00ec7a38d0923350bd60898f34803b14a402a94b7003909165e78bc1078233240888a9d17de1cbc77d8f470c7e379a06ed51701ba1564b49950507b603742ac9505256e17e42fa85ff086217bcb499751097e06740cc86c1030a1aa429386af0d42222433d8593006e0c74af8820d022251f42d882f526f224e428881cd094e347c12289351a0a021c2b58776848b340c5d88c05240a466c8f4916523a2104c73640dd87520372088cc1f1845037606e84f109ee079a06ec6a901ba149c357811100ae049427682450c7606b40528edf12563c2cac2893a848b390c5f396e70bf904463578527269e03745d881b91782079c58484e9182a04441228be700b2565494595a32b32377cac79314822306e406e85270d5e079c60a8529269e136c26983db02223cdc052969f011606b401883b105e20cb2088cb0917822ec40888edf184e24ac0fc872b0e2223347858ded035a044cad7812c9bdb07e439880972bde28bc1249315179636d47204c1589d2390c5f385fd295e029494981ad02263b2a2fec4410bfa5b8a5f3c6c3284118ee361863a953b2dfc0fc817120c905b6395872f0df6037c8008fb9203e05b4808463b86de267433d40dd89b6618c03c86a9153a579427781d5048a129c223986301de10a4a5e94b7037203747128f52848b1b0c1b7899d252503760c284d317821a8435786a908521234289824526da38cc6e680dd1bee37b412d863b05a23d345f3829306121d5438a94b3000655ca5f3c8f31162159c5f387d925de1b84b6d9459182909167a6824525fa16bcb5f8e709ea73dd48628ffb20b658d499c880a9e9b0bc49e493a1255a4aac73880352c653d263958b7e953b618c0778429297a06e41d49367231a46847d491db203a05c404c8a9c9df7468c87a91dd04b23bea684c0ff1e7a34227a3d1dd2966473279ec33b067242fa5f7d16f1eea45f48628f3d01f23bea5f3cbe718165df45f74d0984b234227a1c2cd1ed13cf6128825f182d3cee7d88ff306563f8a122c24505aa537a79cd16f20b6011486240dd961238cc712864926da096c6f68dcd081a0b4406f80dd0dfe3df40b68f469e6f1aa405294992c72390c1d48381035a044c0928f359d9604b2743ce8724e91f8e5e482ff1839160e3f185829b63480c7d4844b23e130166028db09bdb37b48454f31a3a6477c8bf4ef79dee44a2797cfa10c7e3eaa179c5e90be20bca09cc16b02713cae81e95b31e8d3ca682d863f21313c9631f90f69e3f41cc0d791169e2b417484d863f211d3c3e8bc91c70c7e46e2781d12d035e425a424c649203a46347d491a121e605c44244efda4824f7c1bf4efb8676342277cd5f10652083c15d4ef7a20e18fc8974ef586e60e9a779c26704553bc6b3096d09ddf41cc8a091909ddb05ac8324ee98d1e03f2770d0230676415276fce251db338cc31f8e569d9738f478f8ee906a63ada5c8c03d26c108862ee822105662e42761c62513063afe96a86449d5f1814305832e804f57c41948273004d0cb61968e509d5b04249d54eab823e06b2754c9472a4d192607f86489d4b494cc314e279d4a389c81c4ea59c4e06c47a14935810e09ec49a4e9983363a3e19280369d1b02941b781a4991f323c06b8be8925b03144968e868abb10fc2ae4e878c3a0a9c3004e85a47611dcb9684c5084a4f8a112c22530f13a0e08887bc9cfb187415f4e7b8c3a39e614182bc9ce317a4bd24e6f8656) (q (ReplayFast.packedGroup 6 0x15fc9f28a110b8d1c0ea1988290dc6243c2b344a38d022a7cbca8a8a804f00843698017111e008436980172866207c0138cef13fa32ba013c0210da6005ca19881f0a260ecc35486af088e1c0c25189fd105a4c343ee838307521eac34d8ca917d6009cb7544a38d0250cc41287912fde20a4371881f1a86261c2b38c3b03ea07dc09a808509aa0f24207865502225dac25147038da6005ca19881f00422a7c4fe8a8a80431b4c35786a9002e144c6b68a150d0250cc412881f10521e443ad92490e4e00841c0944318f2021426a83c90cba5bd4be687f680432bfc67f876719fe2bfc6b68383288631e430e81b7064260c405a836704260082369c3a9002e144c6d38afd0da631dc3bc88b88da7005c3578d6b15fa36e41d486a90766512c63b86d3026a155c3b0907e8da7005c67e8d6b15fa36e434d8513070631dc1908689026a1f24b7586d32f5e4a0463986210d1a55645c48027a9e6066401346d399fa3094381863304f65244369865513dd28ae6858c571aba60b441486e3244a349a50ac557002e34946d4944b094e3524247944321192826a238a40927f24fc4bc8c68930b0c7c464494190de2a2c4bc8691241e2b7a488d07f05b642023bccd6b15fa28ac4bc8778917307bc5c4488f98ae3374341979519351f66190868128665e544128a8b0eb623223e4cd6b15fa1de66cb87791a8d1d9e0c68d99030a061ca798b8a8ec333f41c58cc08e0733f41c78c24858f0ba4958429f8c0e1f2206fc6072c96536a00bc3b501be19a400b82c7053e1c0c2ba86750aee149cb05828c8e0759f416784f19522155a14fc0df058e005c1d4829f09e615d4b3e86770bf60dfc2898557048200345489493044a13c430386cb103e350c983931d16790b1e00b80df0ec21c0c33486752c160b1c28847038af215dc02b87030aa11d8606f86750cee1d84059944b025d1d8600b84f3053d02ce21485fb095e02ccb974703930252d2120c2410aad0aa620482a88c230424aed44e98776101c1f9436d8f260fca197c32f1fb20704854432f837a06ec7e342ef942a22e214fd29b0aa1037e35780de802b202c00a8716848353cc2a8422184ae097412892a32261083e3969860829b046c38040df802e154434d86a9097e037c0a68be70705053600b8551253613bc279820f01be0ea4360944b0d361aa4b7584bf0aae0904359851309b60e0c1b682212926053412f888f09b6144c00b8551253613cc277814d179e0db45e08557087e1b0416287e9000e487c17782491c8e0a7c6748df1147a18fc66d86eb0dea1d545c781c3198905365e78bc1029a0a7a110cbc11762127c58489110e0611bc239845f0b260444310894100ca08849e484e9065e1da4375872f03fa12545ad8b0716425a145b0432f9cb20bfc1978b0d160a0e544c2422184421da4375872f03fa12545838b6316c21d845ae4221844206bc88e910b21f639bc8554221a0f6424483090270676345a107c0df002e15442ab94f3033e0e0a06fc0170752154434d86a92dd6155c12086b30702083c06f861104410a7e38189108443005c35986a90482155c2a883a90702083c30e843f097e1b04294869b0a4e0a7cb0587672dae222423c822107bd0a7e06f80170d661aa412085570aa20ea41c0820f0c3a512c289929b09e6127c488870308de164c27484f115b6181c36588290dc6159c24a8b63053e2d12381ce271b8e0c6a06fc0170d661aa412085570aa20ea41c0820f0c3a0a4c360944b087e1a6c16297af000e037ca4994cd08f24a94381812d26a11c0e1288bcf0a26136c94d84f31782300c381814d99d237c431f8cbf02991c0e5e789111c4e0c6c5ac939e81bf005c2ab85512f5e001c16286b30d5209041d48381041e187414985270d82512c34d96eb0a52144c26d8bb105e201641068221254624ec2378a3f02221c0c94d849f178213bc19489111612044c27886070d9620a437187d90ed21bac989872f0dfe1d5438b81fd0612052c24a80df1f7d1f6672c8567061913c65a08b6116f62e345a7849507162522107c61d087e1a6cb7586c10a52149ca798559025a5aac013820f269e13c423c953107ae528410f8980841f1b04af88329041e083473d845f0b6618e2013c43f0d8214a429387d9299a038401347d9aa6e0bc2120c0170482154436086a90d3612fc5f387d9025a06949e896ea8fb75ddc64047d9802e1544120819d0d3612fcb0598570d521b040968be70aae119c23085930a4e52fca5b80dd18420ea49a78a091cf60e0a120c527002e154436086a90aae119c23085930d365bac25f843f297e123428992e1253652dc06e83a909e613bc610849f048252dc34d96eb0b5e59a410692ac84831f6490f820d048224ec1c147d985e218e4300836d09d22b6c2b387d90fb61b845b694d916452b6e5bd8b2716960e24c1f47db8fb61f643f886e128662e045c2931f168113a658a8b1917ba33dc58b44d3800a0f24a5e8e23094d0d4e092946881670374a5e80b3094d005e1a986af2b0a005a220c63f1e11005e1a9801707521aa4357869b0a4e134c36084bf289613a422044d3802e0d4c269490b8c4a242a4c4c1971d310fa60b583e88d7b1af4b954219931208622dac1650b690cd630583348e0305943804a9d8c0e5ef241dc04d107502fe0da80be947f04ac7464a3d882e) (ReplayFast.packedGroup 6 0x4f4b684027a38601a402496650a8212340c286c1076e0eb435186ab147a328433d8981041a0bc48d48a5f1162182c04f8aa31602298c0138a76813f027c515876713922a5a024c06902ea08ec51f85450cf2012211dc0690d8208ec09e96d1160e18743f08aa90a82470a11dc17500d21b041d6835b2bf204f452581b9156e0a7425381d3021253348ed87bd0846481c879909723e245ac1a1823a956f01a41d68a4b033a0d6cafc8ab72ca6079a55bc069075a292c0cc86c10a82129c30e8aa9876e297635186ab1df219ea525c6c114960da414e80ab0fc20692525c6c123b6150451ec7e10d461aac6e281a48b9f548c01b85632d250da6a6f981314b901a6034898e850f292c1c58a4880d301a40ba8369077228f414389bd0772043c17e96af02ea1234360854124fe129c00c84af11be5c340488423286e173c93c8ef12352297c55b8aa901be2c0252fca8b153e0e2c57f4a3d86d20ee40ba8563050d210e5628ac686d30da40ea91c288fb181c3058a5686d3158c8e1418398e62bc457e947315fd05d621f84a680d3263c0c183b902ea1a2c03484a682eb060c1dc84a7087e05d4143c5452a7a53720bac1830772129c30e843f091a0c4418c82fd030a1b04b32927f0ac649640e78019095e2c24048842308fa0a8c15592790c0251f431086390d321adc143817506d2210c55e8acd1602160456c4843947a20d43d986450bb220644214a3db08a1a7ebb38a80850f0a1c0bad1c5237a46440fb8eef02e90a1e1b48a8b15fe47fc52f4183830628f44c342838d4e1a7c33d4183850e0ebc25381d5132a0a0c0e6843f0c3a151415f82bb29ba560c086826b0856060c04a4287894e0ebc30e8b15098e53741438b17885652f258ac4a7087e5dfa4b5c96b2ffd2c1e086949895b7260c3684855908e2152563c7ab280a2e2a562c7ab07160e5c5a64aa99d5e3b0a469c2ff1815126e24d88d294cb35bc28a8d8882eb05d45624a618d0219fc3418c5494bb29141c98a8e947f26f42b14a3d83aa158a04fca6115422b5c55d8a57013e29d2515d22b071632f452d4a159f0a238c8014a09a3ae15948e849fba9d60294ae049ef8d1e1a4464f49bd833e24f239bc6bf0e6d26e6c3395e88f631ec42b3499d908e36a24c7d1bd0aca46da2e3c2570b8d261e9018565240d197e34283230cbd0e961d28978929b41740da8f7692833adc7518e8b1c02385471e49079a3a02ec5e4485590aa3492460c8c105960b4479148c19e863c9a44ac89505960b447e748959faa0b3487f47699552413c1668fb48ebb32c46d189f7183516eeb9a8c6c86530ca4af88e788b6b103420991e28b4b18542d243618daa20c43b986e10b6a16ec4578361172d16ee63694e5178d16d6bc38cf08b4b09e4c1345118a22070c0e0900a8a2343640e28fca89a7134c0e181bb2241134e85781bf21b10e7687581c323a509ce663902c844b1da461f412f99fa31dc07e8c24816717e44ad92e0804302cc01085f90af215dc112812f04e6225403c9863107d09ce11280b3004217ec33b86630d360ea41bf875d0a762222112c021002e02cc1da85511d42261c2fd86770aea15e42dd83a1048e0dfc7738e89133a0b2c4834163864632ba097c55912821564444898e816700841da8163000a010429395650bf219d42ba85770cc6005c26d80b326321514269951707fa13ccab8806d07060a4c1d986af07520444ad18bc126260c3c38b8e291d2216d474b40b382c6149c01095650be617e433a86770cde005c2ab8383289609cc27985590a7604bc0598a91125a524c112889c84e70e0c2ab80210aea005c639800d076a058c33a85290d36149c444929b073a1abc46082cf018e0acc288809507ca09cc11685a49183149cab285570bf217ac4a684790116618a1cec3590f7a031c4a6416387060a4c0108017076a1544a258ea11c3a0e7478c8005008213cc277806d1c7655c477f81631181261e2b08f1892db4ca4b224021876a00824a0c4bf2f3124fea1f8c968c9f1b2c32786c891731a0c629489b9b6e2f4c63a88ef1b59223e35d868d275a4c723f3ccf1183647fc65847dda5e24bcc36447c98c5660da3bcd35528651d9e54a8a5d13f62932381ca69152a2b1c3f38a5c8da71a04a199795103e299452d92490529128e016977a804f165c54740218a52005c28983b30d521abc1d486d30042009c1c0944b0946326c62b8bb5137a48cc40f930d1a8650fc5b589791aa648e469344a3870250cc412881f0f221d6c6a184a30e0631ac6578135063e0214c1883c904261664a2a4703a86620a437183810d861a6c3b387030aae5d443bc8c8924ca32a23bcc691241e34549128d348ecf1eac3409433104a1e44bf788290dc6207c6a1875b287e4c0cbec8b2911362f0409a8985010a3b841a692430acd1c0ea1988250f221a043818c2f12da04d44bc84d5096e32a2381c691241e24fca1988250f221a0409a831f010a13543fb83c90966084cb7a8be729e609045e189b91b25128e4a08a08804f008436986af0d52005c28983832896009c2ab8a2b0d0250cc41287910eb65fbc251870319de27e46358321026a233cc18808520b6426412a80ff02e2171a381c681286620943c897ef10521b8c3ad87030ece31149128c4a8ecf0c8409a88cf3062021482d9099042609541e480ff03ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54ea094c2250402078c0f2817b02b654ac08382e1005604a4093837f01d20c44aee854905ae381a100c2251b22079c08397cb062258e4172831305d20b14c1483b50d4216c46ea8c03075611eca9182232a2e08048a184a5232646d40808409145911ee0d68549023e12921d5c6a90d4208941da8d9103ce041cbe583112c720ba417080d330525aac360898b12b6152423d817f2da2155c29f8e47075511ee18885490d521a841da9639129e109493c83ab0aae5b42112c6af0d66494cc31822487b70c241e0c769036a2302112c1b9044a15441e095172342480c906918d212e105c31f803d13f222da1e0c0932d56078c0bd92551452025421291a1240646348fd91f11e0605c412c890c844b1aa43508927044a3644b9e42258d521a844938e1b2d56262c1dc86a90d42249c4ad819d0332545c06981cb11fe02441e085572d2657ec1ed822509d90f0636083ab078219ecaf88ca12c650f0621f853d098a0f041ef93810b1e11ea1d5c43f1302061436096f529525f7418e88fb1baa5ebc75783ab19c633cc6768cd919e218943478685277d0eae1d594db103e49241b1836704f2188247dc31d130206149e488fa91ff072c06996ab1316256c0ce8093012a266c2028425144e23fc276cbc10372155cafb899509da33d45e781fd0e5e384c375820517e123fe4c081850d8210fc1ec94a92fba0c7447dc8fb19c633cc6768cd31356320a47dc8ff1b46356c6568d7511f6491a47fc8ff1af236ac6cf89ab1a7923fe6a28a610c0e4af4c1393b9104e179447f89032fc1249eb5586c103c605ec493435f8cae0d7c19093cb18dd059e802919321a645e48af80f502cd06560ca8d4c93cf3c3c4c04927a9ae056c2bc85f90056249a4c0cda91aee369c69d8d5d12d75fb49c14943b1163692110ca17044244f41299170920b36a46bb8da71aba32bca9f8cee91cf239c70c80d091cf11cc05348e586fe0e0a46fc6c10bde17d421f96c68443096c11048d5800a0f24548454b8a6e152a45fc25904b64652134c269044522c650182812aa1226e1c988d4903301440268ff08fb309349cf45358fb206fc29a47d9a24607147f047578eae321485847bb8c0e34623baca37055600b4b37476798b21454631475d8eba06fc0dd90d48ebb44740e190aa8eaf06fc0dd90da8e3f1d5c1848bca8e3b06f40dd8fc08e030cec48246f1a1ae2862296c52d223e06f480446d3820203cc80a452d837e07147ee4027804e14b42ad8f188a5b009c2fd85f90bd617cc45f85770af24c644c085628a4b40340e090da89bb4cfc0fe43ef814a3aaa0cac13518bd009e01391c282df5e043684027804e1c7c0b78195127a156a0cac1952bba38d454d8acf15da2bac561953f150906568de8173222e400c0de80f303fa1cac37d88e7058a156c2b1819503b61b4a0cac52d222e400c0de80f302e607f439586fb11ce1cbc9a0871d0e22028476a8ed121a2046c37881490e0206548d9832326021a5c26e93bd0eea46bc40884cd0a4905be2ad871f07de05bc2b181d9004e1c7c1f7816f0ac607740dc86c10526445c8de90d1235205ccabe88f31f0a0b1418895f722ee10fca6680ff061a09348ae43ef927a495c2af416f804e1c7c3ae856303b6495478f9073222e46f480191a915da2a6c0b7838f07dd1d762ad85630e3e077c1c281b9004e14b488b91bd1da23b54868900302e603cc0fe811b01421cac37d87110e3a520447381492bb21c040ca9301064646cc34b84dd0eea4ca49de8811107246bc26697971ac11c7e3b3871f004e158c3ae81d5039e06e48de90d1200646a40b980f303fa1cac39786fb26821bc48d988f3058a2854b4f96612d5e4ef465a96c105ed1c7e38f876783a6158a38fc5630e3e1d764de855a8e3f009c2b181d5053a1b4e47991a88c432f245d1838b175904de6c68d7919e232c40c681368b9f16ec67845af978e34f468d9847183515265768a5315362ba4bcd8a8489671a04347950287130e2467984b316950eae1d58bc689670e5c64043ab84f233c46d58da71962189440c42f99b56369c6d1875d0b72367a11dc6830642609a0c1d1ed241615fc8a640db85563bca001c2f901b61b7c37f800328fd030e061901882eb43bc1a19168804f470c013855a8187159480b406981f2030a013c98f004e1b040ba854b0cca19ac03481831e3d01a601381750a96131433584b30cca01a449e86c1094e08ecb21835b29ae0d2c2a4848d075a1ac40ef81092bba58343de88df07b216bc6a283ab157a2b64566821915ea226c28a87ba8a932a7c5648afd15fe1f64539423b82ea152c3358665091a24f435b85b70856590ca9d83b9070a0e8c11d847d11ca25ac5808d3f14ed08ee54f8ac915fa1b4c57f4069804e01a478f898f0d8205d42a586650cd6060e9c8809f81221c7a034c98f004e24f424681750a9612cc33584c7013e01a4253861d128617dc310823b0576375ca55810d0d620f4493f92a30b66060c1d58aa316022b6453b8a8f1b92181c530869713cd0eae56d883510621ecc37083ab15e6536453743ab8c0a5ec42dc8af9282229c20c1ca5f030508ee25383ab021e0c4446f95912ee2077a04fc1750a96129c30e894329ba10aca9e94bd1bad01a60ba85630a91012634180c0804f263c03480492d5e027c01389bd0342068c1d685ce813f) (ReplayFast.packedGroup 6 0x50cc66e45cd8d1e18cc36888310dc220cc3c880fd115a4ff466f41958642065225dc835097620c22decd0117b20c8413c818d06ce4cb4ab344e3ad0a09dc19a84e31afd0f6634585cd07b116ee1d081e88b5f499c3e88367105260ba2c7d10703623dd22a4d10d20c9151e83281b51ef913b6703836b26d913ae34b829889cf011c6bf44e384265c2a26cd3c13059134631b84d88967067c4ab8968892718dcb87448b8c6e0bda231d38b01b10f3e0bc94d686c320b407e8c5686bf0af41c1416387da18b4349856d097a10ec0b187cf0f9a1e9c3f887b90916120c46d881d09c6139c31e84930b7a599c47886bd0dfe09fc06c42ad8b920d7c9e642258c4e181c24892dd11764b6c3208d7f07920f3c5df404387161a44021416faf2a3232021c32313fa010a05cc607086612443e592db08a602e49cf404384da523a016c18d0085001e0038aeb15d2181c0038aed159e2bac53686830d1e2ba431293be800f001c0168bc91af631bc6d58d6128b204d4412875b1ac212d434186b919661a5c18f971f06661d0c6d282132d6a3682016c00718de00b40038dab1af61a0c92c8d8f097a32cc34b831f11ba4ff2003c0071aee35e431282ad0449001e34784b3000e369c5e282ad0c2a5e049df4007800e00b4259816f0c4a1a3c1b08c6d1b1a521c6af8cb10d1225920b7c68f08c631b46af84b50d121a3c35d816f106a20cc3a587b30eb61344ba3831d11921d0cb6e834b1b3e368c2e4970c89a32f1c60d85af04ee0cd438382130b6e528c6cf44b3805a12cc6d38d5d300249646c544b3805a4964310925688c71894156881286c3189436892cb09a107a60cf81e913150b6634282d885f71a6431b82e98c121d320cac18d1006177cbb44163831a542a016c02d02c60e8c6d58da90c0e33cc1c2978a82c700b41c2816319de338c67886250d1e15249674163805a0e140b18da71af21a3c96888310ee60e8c60d93011961058e01683a302c504de06982f0805b00b46bd8cf31b5206546d28cb306460ba2016c2fb130204dc2318da31af200b431286d1106a1fc42598d9f0d1613ac2db8cb107161dec1b085e52a6634f49de83ed13c646941da917a89d7269c69e44b3aff634f2231c02d08c504de09b82fb99de163c6714137826e0bec6d344638c4a118c368413793de189436888310dc21dcc41a8699096632c49a2838b026e0d8413685bb2f5e18dc69e874d1a3512cea6c943318a50ba66d58d612e3e2094bfa416393de0ba4677816318310ba6b9d89ef11e6118c96742ad8d0222e20cac19505d20ab46d48da719de0bee657889718d50ab631b82ad1b5633c465889ef0c4a4d141c5877b0bc609d43b282fa855b0d2c1568cb318de5364412875b130a35821afd3bd0f190ab61568683187230b44fe881f29b50ba6003816d05d236a46d38cef195e367433f979485d3001c0b682e91af236ac6788cb11abe367c1c5865e85d3001c0b682e9055a35ec6798d611966368425a869706462382174c6810cfe3562156c625044b27bc409419586be23cc0ca822505d236ac67882ad1835125e16b854686bf35dc6bc8d7b19c61cec60642ad8c521a3ca4880fd0ca231b4303835e832b36a46778c191dd231aa0b6c6990d1653b2094ce612231001e0038acf02da2ba2003c0071af6144c6d48d611b5612d434097f5104a1e4426a813518dd034634b8323102100b6347868d1ae9001e003855b0251001e01680070a26495cbc080d11aee35746d384b31789034624b816f0caa1a3c6a68d79032a181c275402d800e0344156802d13010ba647982e8805b494c289944b07063c7c210847324ea11bc24b802d02de548432a868f1d5e35346bc819509d50ab606889810a260ab4bd7849702de4c743478d74892f20c437088330f22536c6bc8d5f18da12d467c42ad93025e0447986d710621dcc37094db0b9d03469298007055a495c2ab80d12896381a156c00703720ab20b1c16329210ab675292530aae2604a258e071e3e2a9427686b30d5e0ab406884972d660a4c1598c0517e20c32276cf1f075225bc552838f121d1346a6c86e518cd001e0038ae9000e2b3c0b6caed15d65d9c30388310dc2504453640078252156c09495e703a607540dc853b033e06742a1951724a6144c75280071af636a46b084b502da0f246b08dab0c0e1a049e184d082db3774a5488471cad001e752951724a6001cb1c96d11cae241435783b51c6618fc7124007af023a94a8b92531c2e061436594a9084a4ef429587bd161205843578981000e33646788ce30d02181cc1940078c3a5cb41498cbd09da5ebc18883b924f62ec400381fd14661cbc398816d0dd6124c38f44ed983613b460646cb830a52649b68dcd1bee2f3472b8c491886243c3dd8321071e504440f924906ce09fc06c86fb0e5605940fe4621830a1a3c31297690da2118c6c6458f99e25d9c2a4c8310dc2536461c44ed983a2ffcbb994da88f7387c0da8de0875726ec0d881af1e7d088e7d181b5211d04a609483af0d5e088a174d4db103e350c1748d7b19e632cc9238d6085d34b44a83868f193d089617482250c0e194432b973f0431089617489050c0e0892174c7e71b550896365881f1a8649241b18cf319de541c64042239d4a04a41d489e682531abc09442019b960792094c22504021acc09442018852)) (q (ReplayFast.packedGroup 6 0x18c4368869110521b8c41387b3092a2a74bce80df083207dc12d8c9512b249dc46740d3a7fa207c6a180b90c621b443488c7e81731a0c0b78cd0808f00b411980070172011c2ad80d3025e0c8434786bb0aa2172c78b88d8825f18c49d98cea81a7335c0ca8d36808f08cc01680b902c6001c02380d30bc635aa069c68f031a03f461280d32f5e2f543b0984881a7001c347818d06421aec2538d23091e35ac2ab8f0711b1011e003976710661e4445680472ece20d43d987f10f4e12543188d67025e0fb432d9723074612242eb822d01a660e43224047800e011c0c641b387ca034c24440478d325d9c4198791115a20d409789bf138618dc1748d0d2f5e2edc02382dd1ac5063667e80072ece20cc3c888ad19bd058e0038233005a1b2c05cc68301824ff440f8d4327061a0c66a9795192100b6119802d1b12339c6998321017235cc0c685af2f9d02e6003802d1b1234cc1198ce70172360c6c3862d0642125469f85b70b7235fc3458d5129b220943ad88270f661e74c1882130b2a089430c8d128173361c69994d9104a1d6c3c888270f661d2c3ce8627092a34fc06f83211aa204d446798310426089468980b9177e138c10b84e7182102e6109825b0c0e27644ee97af30ba30446bf8597060616fc2bf92a90a3a0212016c233000e06e405c802d1a0228d46a58d9b064212f42de818d08765f3c29885890fa61e8c1c293292eb60d9c61482750bbe0c440d98db702c636e20d9cd4b091636e40698495090d00b600380b90ab608cc2a886210a42470c1908383052606cc6cc802d1ad902e605c86bc826f4ef49e640b98c7a001c11980b90d721484190845f29b216040d9882706c20a4c3d387f10f660e8c09b445f98e635b42b6869311b106ce3418627092a160467b80df1a7e271c4e583610a2e146412d81f708bd02e631e8007046602e40d986830b0222b45eb8791104a4e320d9c5210366011c1b040b9800e18f411986830a4202e4bd783610a2a160425a88ad0ebe1e44109882530ba4d7c6d7436186421a0c6b689c71396302c3138607092a33dc2cb827b01be145c28c823b06060d8205cc4a70172160445684d91a4902e62ab86831ada271c4e58d0f27fa189c303849519ee10cc41380df1a7e3c1c28b85190d9a1e743d9825b0171148667f858119c1117e162939e86c34d1c4b142338742148411983610b9a35c46988d8508be4dbc2568d4e88bf35c422f8381282e32940c28f81260d17361d0819f051e49645de89d712c234c431880071b0a125430585cd26de3604368883526a61e743d98867262e5ef43228d7d1a2216dc17f868b2dea5ba421f923b181e11bc37987b5006d17366c2925908bf2ef46a78ca5063e4c1c419875b3062084c10b96b51af90d86290823306c2001c9fe881f1a8618c436886910cae195498e88250eb61e4441387b30d06325409a84d5140a60c4464851b0a3a09541aa876d0fbe117c54e8ca288bf15fc2e14361a7fa207c6a18d2f260e3232119c0070b9a117c11983610bc6172e31893b31aa90d86003865f0467117c2e680070742496436b8631033e1b0c2f182331ad6359c5db9767092a0fb44d3860b106a20dc2db85b90e961e9c3d986e31ac65e7424483610c8a1a2c28980d32e8e0bf42e5970c846718c49c188350f3a1e9c3f887b30c6a12545d9864505fa1b941f688172e461224645822d0466034c1788bfc8dcb2f4498b8d208bc71a3c34481350bc627441f68db288bf173422f86e5000e4e0c41892ef10661e4445697d31aa91b96003845f0cbf173469b84bd0d1e4f543d7865e88bf1b5c92c85cd000e0e849c1883510661e743a587b30f2222b4318845f000d18d65ea93171a45117e0cf86990aea1b0c6b589c5176e125430597bd12c24c5c2db8d0d087e48ec1b0828b0de618dc9e494e308be18d494746d78b9a001c365cd472ece20cc3c8865f915a34a22e6c0070d0603049fe8825103e1e446a188ad2706349a290c0070a4217346c48d330cbe35cc21d93fd103e4c3490e8d508cbf067c92c8bbf0d064e34413879d262e344c3d9874b26a60e841478d831b0e2efc3418cf710ce2a7427185131afe16dc608861929425d1c134970c8b9b148435e85cd000d188669585510a2a04d484b944b240d17369fe88250f2222b440f930d0c425f4c6ab83a10c424ff44128791115a209c3d987f10f4e496409bcd691ada0fb431697230c0e125411685cd01be122417e81368a43001c32f8d891a6616746c393fd103e4c34412875b104e1ecc3a5868313b227743138607092a34fc67b86450832096c0fb81f526261ba43e187890a42170c95992dd1ae6344c92c8bbf09c6085c6089831063a5d1a32fc65f0d7b352c0038db9092a35bc53287b11159197e00393fd104e209440f879d0f661e4498688ad0c7a5f4c6ab8007033e496400683a10d8627345dc89610c2a4c5c6879819087e35b42e6849505161bcc31b860108be18d60a084671c4d173660586351ada1734bda463d800e18869fe88250f2222b469545e3915a1edc92845cd9ada234c5dc436198122edc19a870704ee16dc6b18213294504be1b0868f0b9a04bc5f08c09026a1a244e845cd8f362f7c4f28c0686c31a3c31986d110661e442e6836118b230f43b384b5197a5244328970486c31a3c31986d110621b843cd83610b9f) (ReplayFast.packedGroup 6 0xa60c280330026154401684db03720edc1d780612a2e5b44778810b05560c5c18894990a521abc29386a90ab6266c8e294c917da015c014804b00ca2fc4b348bc12c6616d486880c303ee1b7c388880b029e41fc79e96de81870be44f589b513be23d44d240618066154403095832da1018600983af076e00cc2a8802d0216598415182ab062e0c44ac1869b01862894507891b0d6e526403280a501d20182061c679098609b2030c3e909b606e433386a70c6a0ddc5f896e72fc6044c0aa823f18024344ab987170e364c4c3e381f70a461b4a019c3b50027154400980332da2560c71a4033805a0084016806124aa04c40098bcf0aa2560c0a081432aba5b2c2c78033012202240b0881507fa05b4a98847704b2044c0158551005a136c0dc83a903be03a40b182c50de6243c13e838305260c243aa876b0e2a0d540a5838b21b1018601680210026154401684db1cae0ecc05c85651cae02e420a83e9179e06e499e40138aa2004c0308f1f289600b42a8806100263c7c92a81b90282050caae8033006200ac26181210122023c04481610772032c1d1823f0d3620540a881dd07fa2ec44a0857502da0a0c1ef96c280c300b401083a90766004c2a8802d09b606e4061925503be5644aee82c505020a4c1598141028600cc089809102c2205451983fd0b3a05b4a6983df00c2165c09d9479162607dc18487550e2a1e2cab98cbb0b8504ee2fe933d061a4622061c1b9154a5acc1f48549020609644b780c32bba041405182930566490409d81d901d218ec1628565061904ee12c83e90372261c47982c50619030eb598549154a040c26d81b903ca077c280801d02ea030c2b29093035e44aa061c3e9116e4cf401e90928027154401680a50d36004c06186b307720e840ea81cd15260632061c013005a1a6c2a884db0372178c06196e7004a044c0aa84d903a62ec44be90d12ae61c44395898f03f9030e2a8802d00261a6c05283a1143621841dc835906b61ac48e280c3286a19e4512805b0eee25c401b878d2a5a0f0c1fa82dd05e637ac5dd82d5131e250c17c8bff18264bdc5fd40c3802615441d083b910c2286c016869b014a5774b1c807912a228944b8952d131e1882009c551005a008434d84db03720ecc1d481952dce5f8c1c183ef004a055415983e909b2074c5198bb100260ec4132808b0d6e526431a80650c5a51e450480c3009a0b4409d4195805a52bc1d983a9004202940dc86c3032e0e04aee969f2c722ec4044972f02860fa40ca81cf0026169c519806509f2282431d85651aca466c8748351211918ee849919f229639bc877413b87d21a6c332868b0d4e18d4512953116264c4c1ff870b23fa3594874908d027647a227cc1cf09b606e40fe862d0e5618d438884f902ea47f4874908d109a47d20bac415081247da009c3e917623944310856528f2282406190ef22d205d40094195805a02240a183e91762136c0dc898703fa1cbc9a09203032a481a31ac69b0cca1a2c3538a252a62165a316c1fd0e5e4cf4c0f86ea8c430bc416a8c1b17fe304c3ee8c1c8bc704f41f783a10771177e0f381e502aa5b9a2dec3a12d56079cc1495dd070250d450d866d12a5165e2de85972402104c8f3421183ca0554b5582110c7625442ef83c6848f25c412345df85e2084431d89710786287a2e6c5cd1e8a06c481d45cd836a06bc7b045cb849a41322dec4150b9516bea1692ab05e1162604893a489fb49fc28444d9814a1622031cbb10d36136c0b984d90b5e13f41418695044216f4031933c8b5f136c2d7933c89b3136c5d884d889cf139c79645cb881e105c8f745bdac465c8420891ea8b5f102c20891e08b4f1be495592cc8b2f104420c91ea835b02940d680250b135f8c4a98155035915fe48e91bf23723c3c411455b8a52149c04a45318b920f42290d10f035e41aa273c1b51f6d138eba5911489b3105499e448f821249fa16ec2dd2869118e74183b888bf05cc99e43ed9f0606c488943ebabba0c44ac8436185a23faa181d55d0286512caaa96f085bb5534b46427f8b4e18e213ec855133909d60da8f7e84db02941bb81ac84674954a25850a844b418c0da8f7a83eb3ecc0d78fd282a3050c0a0944b02a1065620a8522831b5f8c0d68ed3004a04b435489528317548cbf1416fa37e137c86940818c3a02020b1d08d2b0605040a19129005602240658e5a825f12544e440b9a12606d47d240478aca46e2016c02d008e04bc6308c63186e319405c94da825f00b40238c6106ba00b40238c4718ca18c40038c63124a24a40dc8607092a4bd462e9259172a314406f92130d021de428d830505fe0c1c0fa869112164c4c3c0839a8173207c4fe8c2a808f00b40238c77005a011c626800718f64e0c41b86e30ece5e72023c02d008e02e49c188310dc21e6ca198c56817300b4023800718f2160462d4047989e1e6c625402d846600b402380b919ca0c8469889d313aa001c0dc8d85092a04bc9b78d81100220d441887a70f661dcc652863101a60e2c3bd826d06c6179413f827d0c8a062c241848707d603d4231412f8c620c840698c0f1b0a1a646529845025e20c42988d70825f18dcbcd9845177a20d4bd782e91a21034e1c7896d2f6d02e6003802d0466011c06980b927fa207c6a186310da21a4465193fd104a1d6c4bd881f1a86))) (q (q (ReplayFast.packedGroup 6 0xc00a84e116b62d7419b857d111d07fe0ff81d582ea00141e4827d0ac60084ad081d108ea27ec0ea427d800a0f242fc85eb1bbe370c23c8e2084eb1abc0ba4251856660f2120c6690cde198c18141758cc619a40ba866f06050846234845682eb05d478c82412b2e19a43318175042209442a8937f044b17ec2f580bd0e1a555c135822506bd09461208005079213c2120c21102ea19a433a85750aee566c1678f130a16001c20186750cd20b3c2858f132a92524c696830b1c0508460ba81ff8cd219d433b86630a9a15444b94175842207fc0ba8ddf12e619a433186b7021a17ecabd83b3076e57ca108c1751bbe2c5c0ffc1751bbe25cc0ea82cf000a3c4420883c90bf237acafb9545022607fc26d8e3b1bfe55ac0e0835683ff05d46ef897303aa00141e480a50bf237740858ea1011a0a4c167897d00da3c4420880410cd219dc33785750cc60f14ab898690d6e3c740ff8441061d05d60ba959b2c16370a0bad60b000a370c4cc95a1081e09b4120949304ea03dc12883b50e8e09d402695a10bf619dc0ba8e2f00be0ea40198293042109d66f481af1bc909b6009856284a30eccad042339cca3a42112c5f90af215dc0d18966844305cc7674211800a0104ade819d273d07f6012807b027d0796958849e83c305940b88e2a83ab00141e4969f2d5e11d20e8c53b0ac107362368586832f3de488440b18162150c0d3409d813a18fc7c9402d88ce11640164195832e06520d6c4210a765b420cec895035e1da20cdd0a303823f4a0cbc1c3037e428a0cad0cd0376443a075c0ed2fae03aa0c6c2a513fe4a8a0c1d10120a505d670681af1c91059e510819b006d058e0da908082771a6c09d4161a0de06d47c141558056027c09f401daa7200720a9c6650ce219ac33a96f082a306d47d3414fa0aa45b419591328277382428541318b5661da06ac14302820224b0840cf99723cf486540cb87665b42061c1711dd902ce34d815080cb09d48334063a38e450c8d89515122901861658360808f011c8df405f84b2172a019c3a911c900b63618370802700b40098033256e5d3402f83b52b0617e477896d10632237a02fc013005a00ccba68199256e17e42fa85ff0bde1564a8284a72ea21b0434d80612a2e0084354805f057657c4b7540618d364adc2fa85ff2ea21564a82974d097e136c0dc850b0a0e261c0e581cd17620bdcb0088f32396475c208845e8067004c01680330ab24a6a019c061002600cc0168559097e1a6c119802d0026156425240618aae00b400984bf0d361564010850b0396141c1d496ab01660ecc0cf838305260ed40ce819900661b04223861d0652007428286950506486c03092a31cf6091a030c033005a004c2ac84bf0d3608cc67a864907d206e4128894d07b60f043aa87510ea61dac37d933b00c23e4c03190092e723e32031c41910321baa030ccf507d223ac9cf8063044a018419c835480c7106420891f280c3139c4718f6a806700b40098559097e1a6c44480332bee5774a7981d10396142c29385290d6600846a04033802600b42ac888901661a6c01986a900425bac259806325c253cc0f085ef11be033c0aa806080c700b40098559111200cc01084b3033202cc34d86a92dd6149c29486b300c654dc0e681b9075e059a031c19d1d520ee2019c013005a156444480b30d3612fc360850b0a0e055401992e129e607942f785ff0bea110c22288df019e0ea4a708037011a12ccaf8820510360a0cb5c406182163be2019c02d002612fc34d85590a16073429f819d02a6141c44480b30d82155c01983b52a4e251c158829d07ee18e2019c47308de00b400984bf0d36156428581cd2cba067c29f819d02aa141c44480b304661b0403086b105060ee4a9b838300660bc413f4061888e00b400984bf0d3615642858155111202cc360806100c629741dc4063888e018414983d10b2e2ec4016869b0026156425f85070a16222405986c103720ecc15982a707d25c34032821104424a3c06582c500c6030c8ce908f230a264c5d240c387d2165c5d880c30aca2f6c24a818314224e7a031c3e91762018ca97804d12663f9c7db832b1ffd032e016869b0026156425f899f0a0d030e2b28bdb20360bd48ec4061805a004c2ac83830afd017e1c197252da100ce15382b70c0100a6284805b12a5007614085af0579004e009801d013e050a00ec02900261544703810d30c6004c2a88029005a00747038f1f021a49fc1d9869b00660064a6e403381aa141a00ec0130aa200a470394ab021a06e493f84a7297a006422384051e3e0ed4b5983b30a9209641f483a91c0e5c344b7892f003a3bf41c18293056651f401981f7116d00ce9cf86e90dce0b4439e877d1fd2017c80740298026018401480130aa200b4b6896af021a1a6c01981d524fe52f4c318a2500fe130426180c32dcd00ce01685510052004cb68869b021a618c01940c3931250d2019cb0708b65abc01980c3074206b2061c1e70bbe0b3cb5580a5143621842de9435250e00dc0e5929507f20a7431c4029802601840168021002600a41d483b3076a154426d81b91c4a151c9b683e904b2030c6fb81cf26cd030e19d867280c3027c93c40338212072c27e4029ad5e04341c096e702aa130c34d802124fe1432009c551002600cc0148e351e3e49541d783eb03bd) (ReplayFast.packedGroup 6 0xb76001850285af000c3f042d580061172167c0032dd50b2e00197d88587000c4ba42bb80064a0215bc0032d2104b6001812c8567000cb0d42b180065352155c0030d490a9e001846a8247000c09142a580064a1a151c0030c010a36001867a84ff181cbd8427d850a20ba13ac9212edd09b6a808a7c84cb085cc18425187760fca120c6d1263a1a3c5694111abee0442119c9390c961944aac4229872e541a0b3d52302cd0446088849e844f1894c0894da844b047ca334221875e0ea47258df90c7e0582108c25b273d02763638e55076a02720ffc63f0305078696594d8831b11c41d4899683034b5cb70416382c63e420bac6250c622ae2088c15d2aee057a069c63301a502f62a592c4816f06e444d4093a5a648fc4004073858a02da00dc689003501b620487ec803f03cc51740159de23c7a007c36d0dbd003608784290355001603c807f095d000e007944b003e0014ad8800324520bf400a800d0ae615d45378a7114ea556c539862b30c90016039800f2896007c2bc80030bf617ac0ba809308d20afc2b98229245200141e48663001e1abc088806d002a00142b9818114de0f34534409382ea23540368003001e005400283c90be617e433785730aea15e4331801f0d5e568c08881e10452089c0c680932896060426d80bd15fa2bdc57883b914c218341c286c5001902f600283c9001e1abcad1800300da144c00a80410ae615d460280bd1d0201449a486df24ee1e4c19c800d2ffe252441a8831092a1fc4370962d29b22bccc018af883c300141e4801f0cc6003c35781112b4617ac001806d02ea17ec15d81e1245206020f0c0d511a9060600a80050082556c4258d391d7505d62ab80739da6000e1da8073000615d42bb800f00425f9400a800500823bfc0368053080e1acc3578eb51e3a09740b8931503724fc471d81bb0382397478c96651bfd01ce03980050792568c03680030aea15dc00780212fca01042b985791dfe3a84ac28f1d00a6096c3598eb502e2171cab78e77052608a2001c241001e000c010848d0a260054006857302ea15d498e8aef15ce2b4c57c85670d1e19fc9ec4175906220dc37086e30ace5d0a001c3b5000502f67588e910c7e3aea001c00300e6003c0108093000a0f2433486750cde15cc3318c20800702f400f8073001e008400685750aee5f942a892531c2e582c4ad9451270e000a05ec6770bf600cc0078021002a0ea41c080bc828b044c0ad40bd8bf617ac15e85f30bf219d43378e170aae0b5c4968145017a07649f840bd801a17cc2ba942d0ac61ca4381800715b6260c41988310f721b84982943315ad01ce357800e803f1acc007c01f001e09b43a38015000a0f242fc85eb00e649e40fe808f2a8e1c3423c827c80e709b43a38073003e003c00283c90bf217acac096c8803f09b43a3801f030209b40ba87472ad248a42db80150bf617ac0f0848d017a084415d8005079215cc2ba8a6f14e229a45398a470d0a3a7cc408eaf0c460a6c2c141e1801e007cb058f1282eb007c007826d0e8e05d40c0c0732ad505d6b0585570aa23c4c2348224803f09b43a38015003e55a49148a6c803f09b43a385b7002a0ed43f78005008215cc0c08ae510ca2b0c10983cd03c201b49a4400f84da1d1c039800f002a00141e4828c801f09b43a38015003e003c38680bd042209941358220801f007cad5826d02ea003a0c0cae52fa22baa0bac74705fa16dc00a85730aea2b945738ae90c0a188c321978f15d5007e136874700e60ed4007c17500da003c13687472ad20784151925502ea005400280412b8a57b471b85651c71003e13687ef0e8e005400283c90bf615cc2f58575030255a4914800f0e1a02f4108824913720aec2238a4714de29a44258e45079a1284c40400f84da1d1cab481ff001e007a0ffc26d0e8e55a49148015075e08cc771806d2b1a571408b81bf253d003e0ba826d0e8e55a491485fb0bd601b415d81e1001e24cc0ff400f80da09b400a800f2b1a57142238117253e51940de8274830309b43a385fb0bd6060438680bd042209ac15e85fb0cee00ca0c0c005079217e42f581812d91007e13685fb0bd601b415e81e1003e3b9400a80050792003cac695c504fe55e422595d71d3a1c2c37b8720803f01b400283c90bf217ac23c81750ae607fc4d988cb140227b44c8801f1265060613687470ae615e42ab8447076a0944136806d02ea0784151800f83c205d400a80052b1a571413f800f099e3accaeb94cf03010a8e13687ef002a001402088652691088600280411d9e393c1108dd31cd63a54740841105360144161428d88ea09f6ab5827c84ff39d42b28e7284db55741d986b1002a09b213ec0050ae65d3c56142759bf615946fe426d9d9e3b744748e10846700147678e112432393a0ffd5bd002a0014020934883c308cc73282531ccd05d6002840f08223c1200ac175289600520c9c6e70efa20f200ac0150326565cad0965d1da5064e0c98f1902ea0084136419383c211ec0f08dc302ea0084009819283c305d400a81d5885252fa00ac1752896004c0ba86690cea15d42bb81d5002a008429395972b420b3c146401583aa11ec0ba81d50aea15dcbf2827529261acc0ff82cf001a000eab881e100da00141e495a30ad215cc2ba8e1f1e1a3ae47808f211c0638fc240825d0382)) (q (ReplayFast.packedGroup 6 0x11e45808acd04fe2bec17d92dd15e90bee5808acd0d161724576844108a20f241f2939284ff2c04566868108f2024c016869b065e10cc22382d915ea1a2c253855715da3c2c0c0845129fe4eec2db83e515c6144c24d402d812600b45808acd15b21604576402d865e024c219847905f60b4ca6f802d012610cc313847904fd0bee17d8ad684ff20d441887a70f661b84241827f27620f942db849312ed0bee219938330b60b4c41a8af905f6537a228c4330c4e182424188a90f45064e304868f08d64e0c41a87b304fe096c21986270f4e121c07a848307ce014c3ce845110621b8422e886d117614640c941818c1206049d844a995ca1e3452944a195ba1e34528449ba5ca0b7625f94f90a1a156416e40939576111c2ab8093088e129c23c920288f7225c53e4093812611ec3048abd08f21a3c2359767106a1ecc13f825b106e1b8c26d885910ae2ad42b18567037203fc0b98517262911ee42c88571562156455a8abd065e11c46a1943f14f9024e5598093157911e6223892a88eb01fc23a447795b229ac54b8ad7112e2a020b3c86102cd07865358ad703c211d69838a8088e3126430486250fae201440f85670c8a19049d8841902e603fc12d9452867b2cb410b8b0c855f181495d88250eb6209c3a58321042e09e43cf88ef055e605c19985bf0b820cf2231c41d09510cf619e8b9088b712642354459aec60e444b64457892a1a34356403997e62fdc5fa94db00722f921edc32107b5050692a944b028605042c4850c889704b44d4442f8caa14ba164c3912ffd01ae304924b0f960b2403543efa87619741c893fe874b355c1d2881f1a860fbc0098ac087df24fc5b343a59aaa536c6a9432f9482290c197881f1a8629149838a3a82b300840bd815886ef0e7c188829d29260e3a197ca4129b228e2095c17328a50016002812a85eb00141f74167800a059a0c6c00503190036002800c85df00142314271800a12ca05ec005017907f600289bc839300141d24027800a009a0e3c00505e906ae0028270834b0014484413f800a10ba04ac005131901fe002897880fb00140d5407b800a257203cc0050a6d016e002895480b300144a84057800a253a02ac005128d012e00289448093001449e4037800a4a42012c005006d008e0028094802f1ef4002c017000a008c225807b00f201f403f8013110e224c45280492be9005e011844b00262272002c44b0026005c0028551107d005e01183cd113a112c0fe80051142222441f80170a76223424a8dda804706e402a80570046001441f81c7075e127a011c07900fe12bc03f807b00f201f40e4987d034a0e04aca861d2d1a111c0dc805b00960094011805500ae20fc5d887eb2c060cbc24f89db1726016464e8409075a04fc9b2824d00820eec5e0857b276d072603d844b0372009402a8057000a20fc0e3849f075207220e3c05b037214ec9b141a5804a06e401181a500aa015c24f83a9038e016602a80570e3a01620e3c07b089606e402a8057004a008c0d2849f0752071c0e4c13f0841071e01281b90046069402b8055093e0e9c02b844b0372009401181a500aa071c03f94bf1726127c02d83a9065e115c2b1856111421abc0fe81c908b2167c09441c9889626c44bf922f1359071e0dc805500ae009401181a51121016e03c807f095e112c02d805705de14240f789cf134a0bbc0dc805b004a008c02a805723f20ddc26f81472026035c0e381c9224e116c0d2839f11d90bbe177807b00fe222429542ef83720094011805500ae069c177415182a2425202cc05900aa015c84f81c11f9d11b600383cc88d7189475f44678c0a5eea22ed2350da1116e02d8057239e436c26f91d888b3287424a89f488af1a6430f444b90ee21fc43786250c0e01ec03c807d00fe2144348887b10890cbe02d805500ae0cba220c6132f821b3a214c6272f69109e25f86c10d361a52095c12b1d1e06921e8c61907a1100e0098a8a87f35efc36442d98b720b621fbc6892e390d4631384330922121a169c63101ae0d42005c6130c621ae49b98827103e1e743d38d43248a4dc498593e70da2002c16986530ffd0fbe1cf84d127350fae3e788350f2a14ba1f4c41d29790f7e12c825d0c850f6e0c384b0816f233405b43cf9fea06f488142b1856213dc9f843cd96f62ce45bc8b7d0c4a1a4436888310dc2536459343c58b6e144c972411d823a4e72176c2ed040a4ed21e1c33f02ca520a1e0c01315fd0ec6102960e871f0ae46eb8dd911610e36215894a870f00d4b0a42258a7608921bbc8851f990dc6448836b2d6d0db65468b0115ae2aec48b8af886c30084972414982360d0c0a4401f838a0b4400f42b185624a72091c12327390d7e1c0968c86af4e9cb8643558d2a1a2c2cc95331cc65c321a8c4870f4e602219ccd5f1586004c5b48d6118a63574a6c881f1a8608a464c43378d360b3a194caa700262d4c6208d131a224ff440f8d43287e321a18cc3950d225d2218bc39110be22bc40f8831246102be9f080af01d90c3e1878a63070e2a8a187c92114f20e3c52d40b789360e3405b8b50861b4f7434a40af815e0a8a0b7c16f236900b6114869e8007000c016430b80060f3a184c00311cd0a0e001828285f3000ca8940a78006029a17bc00317cd0ad600182b485eb000c498415980060562179c003084d) (q (ReplayFast.packedGroup 6 0x3af2000c0011d9a05ec6dd81bd02e2001c74980ff00023b342b684f71da2118435986af2e661aa476d88bf25fa0cc4053402ba4aa383a007d6511da1000621180071d26024c015815d00025034707814502ee05e475381ab04b203fc029840b001e4c4c44184db0e1614540af81130271003e2b7856d0816003a0bbd40d1c1e051401192c1021239340cb8df282bb00f401d8e0f1ba205dc08680228003000476d8419000e3a4c12d821d035500060038e931b76075c0008e7f02ba3b140fc821d04b2094c7538e69040a162c22a82f283f300fc0fc83871cd1087602981b901fe024c2b7856d26261b7c398879307e6136ca958e0f041705145bf41f9807e00ec7348b991ba105761df94c3298a0572000c24d00010576b0785ab041659ec151402b800e3a4c045808f049200ac0ae8edb071a39fc00081d7881606ae7628171877e526c76b415d8372092407f80930832000473f82631d4e04743c5872f002607e2000c1b901fe024c000812782e237ca000c0510ae215b416682370e6a1d1436f86ff00020362015c249011e022c21180071d2615c42b792c102ae0574a068e4d0056044c0938e0f03ae00f475381ab12463b6c73f841900a2039c2248df301421b6a0ebce0f005609242b6856b03ae3b6c135838d1cd239fc195824b058a0b340728df283af383c01584db084636ec2b7856d083204743f987f50f261ce41f981471d8a3b4473482c308c2299a0dec2b302b5001e0038ed108c227c20c9c0930a4505160da81af1ba23934b2e8ed0800f051400384db0326495470781b5035e37447268ed1021616320c9cec91d9a159420a81011d9a024c3e08522806306bc03540079d92051476685650202024c2b8856f2a56383c01e80311be601340038113024a39340d780a1037a064a003cec9028a3b342b2800702bd00c610e8dd12a56383c76481451d9a105408083b71d4e028c0eb8ebd006205c40af4031807a00c40928a231c9a39fc0d781bf00a2093c6de421daa56383c76481451d9a15940da806a833b4ef47624197837a0cba0c9c6db0e5607ea0a2c3b71d4e3b246dd817b084a051476d81930556056a0c9c4f31dad05160bd8101012615c42b7825d082e064c73482670046063c0858df31ba2013401d94c70132029c0a286da8327097401f80a71b2254ac7268e0f028e525c431417183b23b5a0a3c5710ad60cac10e411d8ada15ac12e84190b8504462b7856b099e0f52053c4f51d8a014c04980a7081a5882064c10101fe3b2474982610349029e2b7856d09b613d4762840d07e5024e0b28e2d02d6383c0b8811d1d4d017eac18033814e0f34049806b03da07ac0a3940d206a0eac4b7803d292614847ea8535009a00cc429811129fa05740af852d0aba11bc0478089006200ac88d83090192133c20892ad2206017c376414780d60f340f581ed093e4294a498f5d075600ec887955d032e064c0a384052c3e512c3ae84150de1064e12c8255049e33a487c97db21fd051e02792a9028e588ca2586f0814f0f3403580a7075650340dd81b11ea1029e1e6806b030e0f340499493032601ac29a849f12de00ccbc6815d02be1484088808f011200c401580c90aba11cc05383cf0bee4ab41bf82f1033a00e20c9d40d093d024e36186c1012500ce1e6849f09e614b40198193037e07147d68fdf0672155c267846f1fad064e1e6806b032606bc0de8fb4832701ac1e6896f0066127c279852d206a0ce42ab84cf08de446a0c4c181079900ce1e6849f09e601ac21083ab03020ed41d982f107120074147828b0066122c6fa970c830306041cb8393183906065f483991965024e0c48e5280d72bac5748aed14da2a14348862529b2207c6a186d0805b024c23c802d159a2c0435c84330c4e18249d892dd0302209c57a85b70f3a1ecc345964d08a619141e485932a6617a452c82972dda2bec34c82e8805b00b40dc809308f2064c13f82fb05b22b843e784330c4e1e9c24387b3096e12b4329806a85f709fc22385550326024c219862708f2182497b92dd03024ec42db88270f3a1eccb2684530c8a0f24250829711ae129c783427f84fe064c016809308f2182417d93b12706209c2208477074211d2220c55908661e7422980b52c9a0f2422384a70aae36c217dc27f005a024c23c844727062b5c2ac84a70aae480a13fc193005a024c23c8835106220dc3ce87f125de1b8437193b105b209fc2ac84bf0d361b04304860f2c9a2bcc1e482fb29f20d541f285b70b92202457c42fb8a265e7457542d9a5662b8213fc8370dc620c4370819301264ec456b8cfb15d5064e016809308f22b2c97b8ac104fe0b6455f819306710b6642e885b05f509fe9c18abf0ab216ec54a984514fd00b6197802d04fe0b64565885b10ba0bec1148a7e85f7136c6a1847106710b6617d809304fe10cc23c844108a22bcc16c8af888a31a0496e8aef0d1a2082220c4470aae129c13f86bb065e024c219862708f218242bd8441276206047838827103e16dc3ce87a70f66179c6a1964d08a6191414b93e7079212a2220c4470aae129c17d809304fe00b434d862708f218245758af908ae1a3498e92031e1616dc22e88350ac2144c3ce84bf2c9a0f241aa42fb84fe00b434d832f012611e4219862705a6537c31b82e9104e20d49d8925f151909fe016869b0126) (ReplayFast.packedGroup 6 0x3a9a028c02b001100c60008e2d006e383c08a801f009e01146e8809901e200240158030801f0044760800f0011011600880511d8100dea25800900223b040008e2d1d9a01bc76884612ca23b1420580530f321c6c0a68e4d0a9e14ec76b401f80223b04004803d1c1e00fc734803b1ba2007c08684650ada0cc4211890107c600dc0b6401f821a108c0bf8901004500260048ecd003e00f4a258e0e803f3b5c00f807103a601d40048ecd1da2545c29d8e0f0abe00247668ec9000238b426d84ef008a3b1203aced700e23b4429d9444803f01c476480011c5a37cc0e080751c1e045400f80991ba23b440048ecd1d92004476080011c5a11bc2c696011d8a011426d925280eb0024a8b8ecc80e33b240008e2d1c9a046c0dd80711be6028400f40719c9a01c404b809b1ba2041400880751d8101c60008e2d0376046c0088ec1009e024c2b8856f0dba1cb40388dd1020a028c03ad6031da101c60d8929880a33b442378556808b15bc2b682a8803f03dc0088ec1000238b402780930ae215bc36e80310e2612040a5801f1d8900c62b8856f30a100267648415020215940228e0f006237440048051000238b440580710e3500260008e2d037207040044031807a06d4018806f00e100c60498733006207ea038c0930f8e148a022c0011c5a01140dd81c11c9a37cc76b82251da101be0088ec1000238b426d84df033901160228ec880a715bc2b684df07e501162b28101082a117c28980111d8200047168dbb09b6137c762841b077e4abca98921b2bd6048c0b640118022014c766856f0ad61044022405380a63b24037802b800200ac716406f80de1acc753406f9da215bc2b5801100e23744037844707a6101c76280531d92512c70780011c5a0454c30872d0796123c6f9406f81f2014c76480011c5a512c7078115008201bc2038ec507ba37cc1e5820e80e3014c0ea8ec880df05140008e2d009e024c70587d51d25014e2b7856b0022103c022c3d31da2111c2ab402b837607047268df32cca3b5a008c041000238b43c787870efa1d2437d872d0022101403a80710822103c20984071d9a3b2476d8ec500563a4c0298e0f008a04240868df31ba2070447182c5059a091473f4053800238b402785710ade045410586db0372070404b961d1be501160008e2d0ae215b40bf813f12963a9c11c8e7e805700442098edb081e54f476440118f0e1c443c7873d0f0601040008e2d00223b3401880451c1e05fc01580ef01fe040406480531d263b2473f8e4d001a0f0c753402b80821e0c0088ecd000238b4027809300ee00ac0268e9280570004716804f01261e0c02080770492004476680451c1e05fc3be81a51d9200ac6f9818f085a3b6c3d482571cfe39a417286f88057004476680451c1e05fc3c286f50f0e1e4c020806f1d8a00ac0858dd10f5a545c726406f8ade15b4054404580821e0c01880111d9a1df439687870e221e4c0008e2d009e024c2b8856f0ada045436d806f00ee029c0268df31d2602646e8810b008a3a9c006807d1d92107c76280a989020fc2022c0011c5a095412780451cd239fc5188ebc80df1e3c39e806f01fe03e40808e931ba23b240068ea71da2051c23487751cd1029e0008e2d0062013c0498077009a3a4c0538ebd046a39340d78b7e814f041c0008e2d2b7e045438083431d4e39fc172891f0df23b6c12b8e68809b096412d8ea70d6a3b6a018c0011c5a013c04981bb0382070c7268df31d7a08d474980ff00ee093412d82531cfe3b6c1768e6880231e0c38780011c5a00447078115099e04e4a5681451ba2004c76494930aca37cc0e083cc802315b40008e2d0f0e1e4c0538ec500821e0c0188e4d0e221bec3c787890e7a013c049804d011205f4753811d1db6014c03b8255049e09647348e7f1d2608142d5813105c60b141728ebd1be6070c380801101b1029e26f84e880a715c42b5806f01fe03e47498dd12c7222cc149821b1cd1013602087870f0600c4026405189b611b2026d2791c9900c638880011c5a013c04985710ade05340dd811b09b6137c36d8ed71d8a025c050809b1be63744082949301d2077475e81491cfe0b9427f8e931db603fc12d807680571e0c3c780011c5a013c049856d0ad6107c4cd824900ee03dc0818df31d2609bc0c88eda8013524c6f9400180023b0402085710ade00240dc92551c1e3b5c0ec81cf1be6393402680f30142045c0d786db1e9100260188009281a383c0008ec10126104426781110efa1e0c3df870f0a3e02a426d93091c990026a068e0f00023b042b680511d9205140158ecd0822133c0888ed70f0e1e0c3c9870f015204e4726811326122a6426d82511d89001e159929c800300047648009000e01462b280319d9a00ae4298ed6800f001c004940d1c1e00c4726400780125034707803d000e3a4c0008ec90206024c9d494b526123a9c76684db0aca096420a81930f8a1f0c39e878907c24c4c0a3811d1d8a01447348edb076239fa004c009039e3b5a004c0091d9a06e40038e9300023b2408180931c9a3b5c0ec81db1be63af42b284dd1341007e26d93bc8013007c72680090055007eaf38ed6801300f4212817b0372001c74980011d92040c04981af003e0024050809b1be637445dd8249262a10243cb8ec4803f049c0d780071d26024c00f8ed703b6))))) (q (q (q (ReplayFast.packedGroup 6 0x20c437094d91869011e35b80058766001200fd303165d0046025828f017a0dfc221844500130c9c01240058d820d6c355800900220edc1d686a30d661ac42b18337003e011c0c888b5009a0cdc36082cb000a134c197404d8286064a023c6b10d661aac35183ad076e0044004801f0ac6013419b86c106b60b2c1ac95232f0654640248971004a560c90f817d008e032c8d494bd014e263c0c44047865e011cb328510808f01ac0a68a08803f158c026835b06b214ec2b183370d820b2c0a1801f116a011c0ca832e808f14ec0d681290a42060cad488430c7e376a00fc97d097e4c3c92095232f06546403e8777048e03b4a3e8c01093e155c19780f5025214840c1806107fd0026008835906b60edc1d686c10d461aac35986b100261564185802702fe14e429d800924b24c3ca91951902ce0dec03e80e9047e17c42fb808d0b2a16c420080b729be01441b683c9284a1a0c0bb92bb02ea4b2c12040098d821564185802702fe004c0a1806b08ee002428a801e801306e48e09175234e433c838825b061e03fc0278dbf01c2002200fcacd15961e6c5644017825e2b2a008c35b075a1b0435186ab0d66004400981e900d6002c185820108ee011c247816e80230d6c1d686c10d461aac35982cb2912009c00886790a7a0de4091875702e20f3402394bf083a05bc5b28b3516e62c945b88b470d125e52008c6b30d461b041ad86ab0596522401383b705f2005c0468143032e06341ba855707b25534af9951b0021005e36082f90d661a8c1ad86ab059652241ac83b7075a1ac400b801f00a64f1c050814300230044a8a84a514aa01fc526832f149e052452b40a197760bc4121820d0142124c0c883fa80a70a7408280a2803f1b0417c86b30d460d6c35582cb2912009c1ac83b7075a1ac400f8209278e553437c96050c364ef407b80af03020bbc4f4863913fe110c29f800f008e014a0c0c461094d02beadc8dd7015d007e36086b30d460d6c35582cb2912009c1db83ad0d62050c2ab94a30302011cacd8461003d060603583cd03025b3cadc86c6832f064445a8005092d064e78f844b2da1064636084c5194105fe4e081e682fb0fd40264179931e14ec023417796022bd44688a5882e31084197415da9260b1c6eb414d80d6053419781c3073a582c874414d865e070c2b290f12c1643ba0a5c7fb272a1d5a0a4d7f5275e4fda0a3c3710a2101fe5d18ba9175601fc5cd8149160a48bc524407f82962e7c0ae8ba117562ea40a38b0500fe2e741c2930b259605320aecba717562ea4c2f8b9c8297136c5d58ba9173e2e749c188310dc2052a0a6d45b0297536c5d34149802629220a3c1ef1491051695e88270f661e9c30384952a02496c32c88c2827f486c35b413996ea2ddc5a48043166d048624e85bf0c8100fe2db85c90242190a01dc03f00760a84420413195b2078456a40f581ea3c7a095c4bb260d00a63598028824f17a498d4045896a1a1402241218c463692078c28f01e20dfa08ec38b2cf248b43fc411b82e6102c1084119826a0ce2068c60901a1045e08c95ba82271aec6a193ef0ddd0446bae87e9047a25c2086c21f0e4a199ca64410b8c0e4aec41387b308525ef467b825b08321464bd140d9a5660362083c39f07020a7202cc02500b22eba081c4030f55040615b9687038d03e61538b0681ef1a642d940f5884211a46ed40f3950e32ac00981ef167503c6148802481b3181c21d8627153a125421497d3090e120c2b3825b01ea103409540d1886e126422683ea819f209441993d681931ebc3c88d43104a4f5a05bc01300dd02a618683e2814f524c17840a385020afc2f6838e814308fc95685a8813704d43fb4097812e470c1428e7d0aa5025e1428e7d1bb2121404b82b881333c94863409784261b0c2ab85450cca19ac18196d1097e025c55f8ad715a2508c194409784e212fc2ab832f122654245438a8d14fe508c53d4093827a4e74090837880fb081c1bd4037aa46128a005c559253606142ac85bb00162bf45808aa1006e2a32005c06b033206142ac806f0b761a0c0058aa304322a3c57f83f90d92181ca6f882704764ee43d9827914b22af401697bd135e16dcbd78afb0b722bd421395f10bb9002e03786830ab216ec0058691112e208454f400b8ab24a6c0c285bb00fa004c0358a790ab216ec009806f0d060c84a19881f1a86492414a836306ce537c13c828714fa002c98e8a7b2f5e2a2203ec01300de01f455f85590b762a5444b8a7e80fb004c037868314fe225c54a819f074249045268aaf0c2a18c4c1940758bc220c43b984d70fa20fba038d31d151101be53a8a7314d229dc34084311041018e555802d15f9014e1c4803280a313141e3404d8d820b72022c6bf01a100de1c58868806313b4b68402b837202da00fc2b900c50046252806a801b033c006400f967e4904a8c8004801b458c06790d9067e4662004c40500450006004802b000238b401b8e0f022a0034766806f077a1c4c2b78571000238b401b8e0f022a007c02786dd00223b0400484232956374404c8ed11be61184a4e400d801200346f980111d8218442308ed0801b15bc2b880011c5a00dc7078115003e013c0228dd101321b7438986fd0db6003c7628009012600c4028880b2b7e238c1f382c5107608bc73f86f91cd2013412a8e93001a) (ReplayFast.packedGroup 6 0x2e14944931f13ee2e042db83d1021a0f5c012401190661e4441a80a716aa0cbc21f8b6d00224c3ca688049079a01b414282a524820df459583af064e22b473e8b71018a11bc02c863880db0f343d98b0b2fd6182c214812e8023029c5aa8b6d10661d6c3c888350f661fc41978b41171a1aec44f838116162cac305831f026a1a244c29831069a084c10b8b810d165474b5a861929460ea41da8b850b3616dc00883cd280e0f24ae697b12f7a202423784b9010a2f3c03640a7865e01541e68499171a2d0498388350f3a029c1c08b0b0c2e04ba053c3cd171a01545a09307106a1ecca7385b709321894348845d0a26182423580a701764c3cbf5828506fa0014b8640a780aa18245c6862516821a44451889f16ea10dc1e6849907d60344053930708ba12ec3ce87b308225becbf394e681770cbc02a8b8d01762dd45a0812b079902ee0c2832f01b602ec03d8b2b171a2d0458c83950d22518c4188723106a1ecc3ce883900aa182431283cd0932539cbd985b705fa0c0407680b5090a0ae46eb8b810df2119cb5c8b8481db16dc18f88a3113e114c22781b70bca10e421a83c9082604cc224878d0db62e041188215040502ee1978b0b0176111cb4f80db00aa0f3424c80ed1c423e1a076c4a71f41036e19781a100aa111c5a0838106d62c2cb4f80bb000a0f3424c80db0aae3e3c7d0833b0fca055c7aa40db9efa38847bf40cf877e57ac09f40c9864e0c944b888f880130c9400440a1879a2e34050812e8187053c0e28f3a80eb0e4403a40a78c12116a051c38b019101ee36180da80d3192c157404180825c4a02ac07b00aa06e406187aa80ab028c0098aff00aa004c067405580d201542e985d7014e01ec9fe8053103e20c4986842f0da1033e034805525ea2ae203dc07b1ad9029e03d8c5680d3040c03d8069018635b2034c069014701ec5b54069819e029c034810302fa1a5c009805524b22bfc52a80a31571033e067810300aa03b467f8b4d287e20c437085ce81db033c03480ed1b522e2c0f7803a81db040c0218054819f01a407640c98ec61d943b98833308501a60538069020601ec6b68b6b018750fc41886e100f601549fe8c56814f01ec1d240a38c62484a03dc0c30372015403d868102a6056c25a85150d1e029c06493d9019e05acc03923d0f72103c95f84e507760454051896b2866207c6a186d5263a0d04c1283f08147033c35c81131022207c051415b82b6059c06180698ab216ec034416782fa030a0adc0c30026054c02a868115be12dc911869100aa054c3ee8c9082a70f04061c0550186059c0618b8b0f56043e34894190da1030e3d58055018651c403d4095856e109c19383250c72057404a81a32c6d030ebf6943e80f701ac061806b00aa01ec657932527d501ee03d8cef070201ec142806b18d620bc09a907305b641d206dc38106ed01ee0358055178a516440f924900f6306406d81b91b5248dc677839f18d604d4657839700be244206dc06b0187004c1e6407b80aa2f14a2c881f1a86614c6d4406980aa004c05b80671516225c57f405580aa2e240098afc80ab2bf40f78da6804740140e291aa801b0edc1d7800d0aa2002c01d886124b25c540cf82e10516077c4f0815a801b0ebc011803b10c207f402a807b00760ebca91815b0e3200340344055804600ec02a806f075e548c188966f1ddd01ee011803b03fa0ebca91871900d2009c0bd800c80d329fc5408a8d150660045474055875e5db2011c06b00aa01a4507802304ce064a034c05524aa050c04481530ffa49fc4c7402380aa283c0c9898f141e030c1d7869b0372043c03d802325ca5c34a6e841d0d16289411580db06f20a4c18884a7061e111c0348f8e80ab0ebc00585290a4e01540c98267031e0cb40c5966e832701bc0a18eee83233ff40e090c8830338d400ad583002905fe01e86ed026a4d220bec01315a90556341814481cf04240aa80e682ef42747a5829b21410396b4d80e482eb27cc50387c9140105c624c84951a0d05be30380131601059e41886e128662daa0a6cb4116861e6c59a404d864a01320a4c8350f660f3409797f9171104de2488433104e207c3ce87a70f66350cb26845306a219f43e5930b263a0b44471870509d104be5af812f16c24af440f8d4316c64c1c599412f96c21a0c59041238e3a066a085c2b91bae1214a9240f58db24c72076c013007503a644c97f4807700ec23b40dfa0da06bc88840cb8c0e1814579403b80762bfc0358b01015f2af42c08acc808b15ac022403b815e2a340338afd308a20c4977803b00de018c55d80cb2fa62b82065c61d151a611441983230d7e032ca6f97af15f20fdc56540cb8d1e136c1b68acb096a1cdc57981370a6102be34780af00de1a0c53e8631277e181c54540af80ce225c037403b80ce02bc01d8b0101962bf205ec2ff08522aea01dc067015e02f406f8aff10fa185413c938d104e1d2c01d806b151e5f0c0858abc81bf4e3440f8d432f2a5d9c54540bd817a2c0457e8067015e032ebcd8a8c817b019c0578681159a04743cd8a8a815f295c52a879b14b1029e34080c909a9028e32685d48143125406f406795460b9c033407daf3a0f14bde4067952a283455040618ede4dca029d2ef0dc2193a028d3a92e824e9a026c679064e019c012404b98fa333c6659307199a)) (q (ReplayFast.packedGroup 6 0x27c960401b81f25974be3400d801a003c00d805503de006c006800f003e007463683db1b5500e60278de2803f33c400ec00d00360074341800f003e0c841c481872f2617641b2401f801e33cc36c87da803b003c61c922f18dd006e02a801b003a2c04037800d001e18940338459007601ac55d849500c60b2441b86e3106a1ecc3f887a70e9e18941c88acb0ace146c0f881f30a261a6c00f94df04f60b4c06b85d705be1224bde822d07ca167c2db80f715f1007e52b887510e20b14bd78af908ce2bcc34580470b6e168c3ec8646803b01ac033806f064200340078683062e181ca6c85c5104e209440f87b30eb649244bd887d157a2a74214825b159a33dc28d851d03e64e7c2d281bf29c9006e0378067001a003c00d831729b2207c98692490b5a2b8a00dc00d001e019c57080751601003600980b70076019c00683830526006c2ac806b00aa007400f8039151a2b841c585a1159500e603386830c0e208448588970caa09b448c401f90f221f4580816f157a2b8c34180530c4e12543d08cf7100e190432280ff0235007619080d316022af40aa8ae28037004c05b803b001a0e0c00d94df0042002c035801d003e1074215924f0766537200fc01f00d5007618883a3003a007e2a88986803b52f425780e10039006e03382c5061e2034994882b10720154a6c8b012a0e2a32006c013001a004c00d800b0075006e0098067016e006c55e847b1575006e03383210372006c580801f07720d2c0698a8d07161a440518347068a04748b98165049a18ba00fc3a3151a537c34880fc8037006c57193fd103e4c349598acc80371f7444b8a82801f007c00d8b43065e003c00f8b2d161a48cc412875b0f220c7c01c8b83067a012a01cc3cd063e007c5b788ad11922dcc1a580550d1600e200dc043003e2d0c596804500d20c7c0078683003e0f349fe88270f3a006c5a883f916360c44bd082b92cb2180c02a861d016a524ca168b57070a1264bea87708037003c9fe88270f661e74341801f00aa01ec58d862900c20adc00d965880c3015400f807b163618a40078607079a2d5c24c80612f6616dc17e85dd057259645c180b508ce113c5c383c92e1e118c6e04069803e2d0c1098b2d063e003c197809b16dd011600f8b2d16860c7c007832f27fa20943ad80450426012ec188b6e808b003c00f8b2d079a4ff441387b30f3a2d0c1c08b510d060fe458d80450bd2015431b893b0c0e04bc5c380b5092a2a7423392450b6e5c6c5c14045803e2d0c007838116a22cb434183f916360a041da804305763a6c00f8b571686003c1c08b51165a1a0c1e6832f07f22c6c14093fd104e1ecc3d3879d104a0ed4a498055057a126430d8b8308ce2e1c0258b73008a2dba025c073025d010e02a83cd001e007c5bb88a711562cb4a6c8827103e20a43d387b3261a1b8c06c812e8073003cbfa88270f661a040978cf7078a2a7200fc06d014204e41e6804300da021400f8055001e1e6c01c8b47112e053201cc00f0c0e1a0c36488290dc6207c6a188270f661a74097979d153a1d6498385130b6e011c345888b165e01fc03480f2803f003c0218683079a1b2441486e3104a1d6c41387b3010a0a4c00f88970a6625ec02a86070f3600e409797af2f3a2a74214832f110210640fb8173042100e60078607025e04dc598401f801e010c34186c900da007c0258055001e184c3cd81371689007e036800f00861a0c364881f1a860214bd7801f00710216042800f01ea010a042c06d001e010c6418897167901b6042806d166e028609787dd001d02160078043079a4ff4413881f10521ecc6a186e3010a043c1c0807b001e2c4431992df166a04bc9858385167e015400286670c0e01f2042c06d001e010c1e693fd10521b8c41387b3010a0154162835d001e1a0c30388211216195c1cd877f0e821dac445812f2f3a2a7421484192b6e096c2248934810b010c1e6806d00aa04bc007860727fa209c3d98e31085101b6007804327fa207c6a1810e8087003c58e806d00862c7a036cb1d0d2201b402a8625001e01ec9098b0280db003c58780550c0e2c7418c800f0d061a04591401b85fa0282007c32f171a2d04348800f00aa2d3c1c592d1106a0f3400d8b550c4a126430488310ee62cac3ce93990ef617940d8845280372e345a08691001e01545a7838b25a220c43b98b2b29ca2c2c451889f16da16845ba832f01fa04d458c85db00365ebc0a48b84801f003c02a401185220e04062948c801f2e345a0800f260e20c49778b75025e4acc5b6400f971a18945a086910da200440078b4107022c2c418872310661d6c1da8b2b063e06141978b6d2b0604d4c189449016a0a6c82e8037ac163892007cb8d0c4a2d0434886d10022068c419875b106a029c5aa832f001e2c2c03693db1656199c18e80092dd22db41328b80801f029c5aa8285171a18945a086910da220d43f880110342068c03d8085025e040441b86e310661ee49a9843f079a003c01b802500b213141e38b7107ca49445b64037879a04bc5c68b410342040434886bb006e0ebcb2c8b2b0426087c18f8b810e861814343858516da1324bce400fa6a60f2405d800f004a0ebcb2c8b2b0426087c5c08605126d02ee1e4861d0f664d4c1eb8b8116da181434285850852084c17e835e810b2c6430e8b41171a) (ReplayFast.packedGroup 6 0x1a011c0010032002c038807b00d6006401180b3005b15449b3402380e200642b0400b80e2002a00cc07105160e1403d802300aa00b4147930f06fe0ed433383270ac60014000800f070a0d8402380190eba50340ab8e27011e57743d24019803252dc08487a4808f324c1cb8dab092a352a016c071000a0e14011807b000214ec016836f002a0ee2016c0230a7606840d18071001e00140008055070a01e403d80730d864f6c14183b52b0600b4178825f018614440ab8089013e58e476c402380e2006c007800100f601bc1c2800500460dbc1da804705e2018412f940d2612109c0f7805680fb02249c3404780e2524c1c2800f0002001401183b50036015463893870042022493c81510446324c1cb85651b55000e1b783850d860a0c2a280470006155a011c0710036003c1dc9389004501ce63d8397186101c6009800080df01fc1cb8bd880d7000400995dd06a6018e009800f0ac221ca02bc33918da367c09a8217209500b600094932c3a3b7a014c679098e131429e80f0802f06e40008061281a1292005c5610035000602a806f002e00a456b800115f215b4580868f0d762aec9c18831159612d44078a8c8003005c580802915ae1aec005806f00022b84bb384bd106600b45464001802e0004a6f800b2f5e018a016c4eb055a2bca014c00d0002537c014800a802f0004a6f800d0016005c014c69b073e0e04083807b06224904a9180e303a6072c01483b8802f01bca6c881f1a86181c098801700e61c2455e40178002537c005800d02625d9c03d925915c50006006800b00d60e04000802d00e602bc098400180de00340058a8d063e0e040008b010d224c0c419801715c223f45654017801a2c040058a8d260620cc3b28381050a4964003837b075e00b4006828506fa0c9c33694d1001e01bc546831f15ae057c1a4812315f2524c085400b80ae537c037801729b2207c6a18071260611f4bb3943903c2003c0058a0b150501c602b94df0c5201bc00b94d9104e1ecc3a58a592d0a0bfc19a827715ea16dc10994a300d65ecc5564057801a015c035839f14b221f443c828b00de005ca6c88290dc6207c98688270f661e9c9a98683157a2a7406c85b715c62b34002858115b233dc289970d06fe109c0d181a115ea04444338afa80af00341cf8625051601bc00b94d9103e350c41387b30f4e11f402b8071001e08a40358a7d092a2a7421485b705fa124c0d9848a80e3005c312806f29b2207c6a1930d0d0611f4006976703c207249df93070caa2a0c9988a7c80af01bca6c881f1a864c749838a88802f2c0400b93071519005e580806b0c4a1aec52b887508fa01bc41a883326a61ecc3ad801715e61a1c10b94410242489c2e08a8d15760c7c348829908520b041998307069e132c08b4017906a1ecc035847d002e16dcbde8aba802f1a2c0068071073e0a2c00b869b00d61b0c03e93db2a4619e402b83b70d6600141ac826906aa15443d294a30956263a02bc39f25ca14a42938057077101f61d9836080e32c04a6f807d106a1ecc038407da6062a3200bcad700d62c0400b8aba80e301ac52b847d017a537a024c563003500b6162800d005a2c04546806315764c0c41a8831106e1ecc97786e300922b849598aca80930a140359259000a025400380cb06fa199c03e402d801a0a14162802d00d601bc3418071010a025c55e8aad010205142fa8ae30a1e0254024800702ba53441be9637291a0c9c02c80c72c05025e037868304e9012692c8007009102163038a8f14fa4bd4541925906d203a453f407180de1a0c00682c500d618e4a6c881f1a8602049818070810300b455e8aad028a0adc571407380de1a0c06081e080db06d4427404b873e039201dc6670561006e01d801b001e154489681bf0752476a01dc01b0aa2470a00dc18d0019001e003801b073e4e5200dc007003602ac02194350772002400292e680370c44b2f400780da00ec1b983af00861b0c00385410a76012c013869b084e560c00d809f094e52dc960808107d2143200dc00700da14ec02a803b00861b0c1b985410096009c213869b0506068c1d683af001e0a1400d92a306be0ae4841861d011a022405492c128fa2ec4b6a91c50c7e43a48fe81911b2a05a2025c6a10d520a3200dc6c300760dcc03680070a820a0c29d854303420eb41d781070086003c013804b00e6006c0d6407380865ada00dc043050a1b0c0ab8501011203dcaf986390569001e036803b06e601541d783850086003c14286c3012e20bcb679309000e006c34d82cf0d4e01cc78a807502f201aa03ac1ef023101ce0bc8339185a31bc1758c6c80db00ec1d78043001e158404b83532d9d00ee01d800f00c200ec007806983a21442033c00f0abe018201dd435064e19e402181070d865034984800727520d5c03385012a46003c0588069034e009429d83c72c2a46a4777803a80d3068c2b040678046003a030c8730a49014e361800680370d4c25f801a809701bc02586f91ddd013e1c2803124aa21aa025d80d29bd011660d80d71a7900ee0dc88f718660e4c5f140218d661abc0dc803b077200842b19451008a03747988047873a070c04c40458372158c439804480771acc0dc83b90042158c01d884902b101160dc85630a49010e1c0800c80771d5c0f1800e803f00141dc401dad9e))) (q (q (ReplayFast.packedGroup 5 0xc00081ef0065000e00180710002003c0f781888007000c18883b5261e002400580010a760052005c00900e21582004c00900060ed4987838500e2003c9c480608013000c1898311076a4f6c9e383270cf219b433383852a464c3c1db8071001e0a2c361803700764b0404886b7001223e4b07805701921ddc2e881270b350026038828b006e4f6c280800b001254642b0400b801600bc18880cd0aae0604000400b805e4c3c03892c101225034189831127b64f1c333828b0d86547402693370c6e0bd416a81cd2da20002001c0230002000c021800b00e2003c1c281ef037e071400c8683004a0084a068055271a209c40f93531a8600a4aee8035060a00b201bd30928b900b6a0684fb10a600b400781ef03d607b42b184db0d36140401b8039080a1054205961f00da422201cc0410a461f0c3e380fb02fe01dc7a08f33136e33242c882f6806f268c503940f12bd00d601b831a805b1734b0580b880531a0c000828b00e201449c688290e4e0154429940d0c2a003c0f781eb03da0bc424585a71e76158c0ba830509b614040148a1309ce33244624029800202d403a81b6804301c4007800100060e140108063093e14ec28840218046010caee8071001e00040f780190386000c005828b070a0ecc02a802904be020ca6985610ac6008403c869b0a1a4a94247847f0aae05046fb4029abba003c00081ef004a070c0df817706de02ac0e181bf03de00940bb94d9103e350c1c286c3005232cc14f931d2ece329c6568c9f00f2068414489710c6e50da014d4d910521c9c41387b30c0e070c0df81ef072e0c7c01487f7036a22f2014c2171b4200a47a7832b036d00a614d8907007e528a012c07f072e2f22001c03500460ecc038801b001e0e140309387011249e45e080ef011a31c402195dd0156002c01680010d860154010860729b604ec413881f0fe21ecc6a1827300ca0544111841500720a2431b80250aae4b9c21e80290005009634c83fb09260094353812c807300f402e8d4515b60f7c42380390dce019c2238f57026a02fa01ac02300e2006c1b7828b070a4c2409292c10122023c035848b0f4a00d4b52833707fa5a9a035c07100364b04044966a80cf231c953402d80360004021802d281a4b04044963926cd00b6000800f070a0184aee936700fa49e2011c023070a4c3c038802d001e015e05280ab002d00b603893db064e4c3c00f81a680470e14038801f0ac1006663783971859002e00c8071070a002c01680232612019a016c0230032002c055805700e2157c00081a7023e00b202bc3850032002c023963900e20a2c0458315020a5a943d2404780e2) (ReplayFast.packedGroup 4 0x4ca25800f00120ebc02a86af075207fc094401180aa00160068071001e00141d48008800b0014038800f002a14ec000800d261e00241d781ef001e14ec0008011035a503400bc0eb0245004619c800f000211bca4980d501be07d42718183099a011464780ad0fc500160388015008614ec21f8005002200349878639054900462b180430a76000421f816d2f5e005c02194d1050a5234008837d08de0c9c02c4017801e0e9c015801f0a4250340f2401580e2003c00a801700e2006400d800f074e4c240a580608033005c038848d0036560c29e800f00021b04004805526120ea41b98283044256e4b67401780e2006c29e8017001a006c00780010d821234ac1802129260062010c01b001e00843548053066e3bd403040218d82006c0d08007001e000421f848d2d9a0064b1c80892a3d006602a800904420dcc141401780e2003c00ac00d00170e7c004c00b001206e400b80430029005e00080030d860ee400f82d7027a069c05286c6802b015400080090372000c361836f002a4b04a069309011258e49b68551097e0a0c04f809c802b002400a80612c16051a00ac0010372000c00a81ef00bd00560dc94930012000400180312c16058a005c00b076a0024001804703720004b3086c7002e5034034400b801206e49c440098372)) (q (ReplayFast.packedGroup 3 0x56001866d0d3654ac00a80890026003c00480190096048a00cc69b0cda4f6c009800f002a02243508027000654acb0593ab2d9d00560a180028023000c1d68092800f002400640038006004c0078011001206a40034011800e00442a8800d2da2524c00c4011800e003cb0596d129260d4cb5b40078aa23c7a001c01300060044b68800d000e5b44a4996b7001d0046001853b002a003429d800f0016155c00881611d5a007200ac00f29260034b678007a582022400396388007003c78f84212b36376c0088015108e181c3128233044e000c0434019801e013c1a9886a802b05c462440118022005429d8001001a) (q (ReplayFast.packedGroup 2 0x15400183a90026001c0074003801a004c001958300060054002800902860224048944b281a00441be805b04fa4f7c33086a71c6a033c93f873f0aad002600780090016000ca068373002d00160078009000a0dcc02440058006560c001944b004e155ca06800f06fa006c142855f000a03541f680e70245) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30091 : (runProg 6 (evenMask 217) (s30091,get4 s30091 0) p30091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6555 := (m.poolC false [29, 45] [60] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h16 h30 h46 h47 h64 h78 h90 h91 h96 h103 h106 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s30091 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R Z6988 u46 46),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z4667 u112 112) u126 126),Z7835,(R u1 Z814 1)⟩,⟨(R Z1816 u103 103),(R Z5263 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2752 117),(R Z6088 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z164 68),Z4055,(R Z7142 u47 47),(R u68 Z164 68)⟩,⟨(R u117 Z1053 117),(R (R Z4804 u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1984,(R (R Z5424 u91 91) u112 112),Z1984,Z1984⟩,⟨(R u57 Z2952 57),(R Z6410 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z4230,(R Z7333 u30 30),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1189,(R (R (R Z4903 u78 78) u126 126) u127 127),Z1189,Z1189⟩,⟨Z2233,(R (R Z5586 u126 126) u127 127),Z2233,Z2233⟩,⟨Z3386,(R Z6642 u47 47),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z592 68),(R Z4382 u106 106),Z7667,(R u68 Z592 68)⟩,⟨(R u96 Z1528 96),(R Z5045 u126 126),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2581,(R Z5809 u126 126),Z2581,Z2581⟩,⟨Z3610,(R Z6839 u30 30),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3874,Z7039,(R u65 Z22 65)⟩,⟨Z903,(R Z4705 u127 127),Z903,Z903⟩,⟨(R u68 Z1854 68),(R Z5303 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2806,Z6162,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z186 1),(R Z4114 u126 126),Z7176,(R u1 Z186 1)⟩,⟨(R Z1101 u30 30),(R (R Z4824 u78 78) u126 126),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2052,(R Z5476 u91 91),Z2052,Z2052⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z6478 u46 46),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4273 u90 90) u106 106),(R Z7366 u46 46),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R Z4941 u90 90) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2266 u60 60),(R Z5700 u126 126),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3451,(R Z6702 u47 47),Z3451,Z3451⟩⟩,⟨⟨Z644,(R (R Z4516 u103 103) u106 106),(R (R Z7727 u46 46) u47 47),Z644⟩,⟨(R u96 Z1582 96),(R Z5094 u91 91),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2634,(R (R Z5842 u112 112) u127 127),Z2634,Z2634⟩,⟨Z3680,(R Z6870 u46 46),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3977 u78 78),(R Z7085 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,(R (R Z4747 u78 78) u120 120),Z966,Z966⟩,⟨(R u117 Z1907 117),(R Z5354 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2880 u64 64),(R Z6224 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z251,(R Z4149 u106 106),(R Z7224 u47 47),Z251⟩,⟨Z1127,(R (R Z4860 u78 78) u106 106),Z1127,Z1127⟩,⟨(R u121 Z2123 121),(R (R (R Z5504 u91 91) u120 120) u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6537 u30 30),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4305 u90 90) u126 126),(R (R Z7527 u30 30) u46 46),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1353,(R (R Z4964 u91 91) u126 126),Z1353,Z1353⟩,⟨Z2334,(R (R Z5742 u103 103) u127 127),Z2334,Z2334⟩,⟨Z3498,Z6740,Z3498,Z3498⟩⟩,⟨⟨(R u16 Z710 16),(R (R Z4582 u106 106) u126 126),(R Z7761 u30 30),(R u16 Z710 16)⟩,⟨(R u65 Z1694 65),Z5166,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2679,Z5957,Z2679,Z2679⟩,⟨Z3727,(R Z6907 u30 30),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4021 u78 78) u112 112),Z7122,(R u4 Z146 4)⟩,⟨(R u68 Z1002 68),(R (R Z4782 u78 78) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1961,(R (R Z5386 u90 90) u120 120),Z1961,Z1961⟩,⟨(R u121 Z2930 121),Z6286,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z315,(R Z4186 u127 127),(R Z7269 u47 47),Z315⟩,⟨Z1158,(R (R Z4881 u78 78) u126 126),Z1158,Z1158⟩,⟨Z2204,(R (R Z5550 u106 106) u127 127),Z2204,Z2204⟩,⟨Z3331,Z6574,Z3331,Z3331⟩⟩,⟨⟨Z546,(R (R Z4344 u91 91) u112 112),Z7599,Z546⟩,⟨(R Z1469 u30 30),(R (R Z5010 u103 103) u126 126),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z5773 u106 106) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3570,Z6774,Z3570,Z3570⟩⟩,⟨⟨(R Z753 u80 80),Z4629,Z7797,(R Z753 u80 80)⟩,⟨(R Z1763 u106 106),(R (R Z5206 u90 90) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2731 53),(R Z6018 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3775,(R Z6929 u47 47),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3829,Z7004,(R u1 Z8 1)⟩,⟨(R u65 Z845 65),(R (R Z4672 u112 112) u127 127),(R Z7844 u46 46),(R u65 Z845 65)⟩,⟨(R u4 Z1825 4),(R (R Z5275 u106 106) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2756 53),Z6118,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z168 68),(R Z4062 u91 91),Z7152,(R u68 Z168 68)⟩,⟨(R u117 Z1062 117),(R (R Z4808 u78 78) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2002 u47 47),(R (R Z5450 u91 91) u120 120),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2956 57),(R Z6434 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4246 u126 126),Z7344,(R u68 Z367 68)⟩,⟨(R Z1203 u32 32),Z4915,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2237,(R (R Z5662 u103 103) u127 127),Z2237,Z2237⟩,⟨Z3413,(R Z6658 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z603,(R Z4413 u126 126),(R Z7678 u46 46),Z603⟩,⟨Z1565,(R (R Z5052 u120 120) u126 126),Z1565,Z1565⟩,⟨Z2599,(R (R Z5816 u126 126) u127 127),Z2599,Z2599⟩,⟨Z3633,(R Z6846 u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,Z7048,(R u65 Z27 65)⟩,⟨(R Z915 u90 90),(R (R Z4714 u120 120) u126 126),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u68 Z1862 68),(R (R Z5312 u126 126) u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2810 53),Z6186,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4118 u127 127),Z7181,(R u65 Z208 65)⟩,⟨Z1113,(R (R Z4842 u78 78) u112 112),Z1113,Z1113⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z5484 u91 91) u120 120),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z6494 u30 30),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4279 u90 90),(R Z7384 u46 46),(R u65 Z428 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4948 u90 90) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u124 Z2278 124),(R (R (R Z5715 u103 103) u106 106) u126 126),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3458,Z6724,Z3458,Z3458⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4539 u103 103) u120 120),(R (R Z7737 u30 30) u46 46),(R Z648 u78 78)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5100 u91 91) u126 126),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2648,(R (R (R Z5849 u112 112) u120 120) u127 127),Z2648,Z2648⟩,⟨Z3686,(R (R Z6878 u46 46) u47 47),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3986 u78 78) u90 90),(R Z7091 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,(R (R Z4753 u78 78) u91 91),Z970,Z970⟩,⟨Z1928,(R (R (R Z5366 u90 90) u103 103) u112 112),Z1928,Z1928⟩,⟨(R Z2885 u64 64),Z6246,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4162 u112 112),Z7242,(R Z275 u78 78)⟩,⟨Z1132,(R (R (R Z4864 u78 78) u106 106) u120 120),Z1132,Z1132⟩,⟨Z2138,(R Z5525 u112 112),Z2138,Z2138⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6545 u30 30),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4311 u90 90) u127 127),(R Z7554 u47 47),Z514⟩,⟨Z1367,Z4971,Z1367,Z1367⟩,⟨Z2345,(R (R (R Z5749 u103 103) u120 120) u127 127),Z2345,Z2345⟩,⟨Z3505,Z6746,Z3505,Z3505⟩⟩,⟨⟨Z722,(R (R Z4586 u106 106) u127 127),Z7770,Z722⟩,⟨Z1712,(R (R Z5177 u112 112) u127 127),Z1712,Z1712⟩,⟨(R u124 Z2694 124),Z5974,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3733,Z6911,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4033 u78 78) u120 120),Z7126,(R u4 Z150 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z4789 u78 78) u90 90) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1965,(R (R Z5393 u90 90) u120 120),Z1965,Z1965⟩,⟨(R u121 Z2936 121),(R Z6361 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4194 u91 91),(R Z7279 u46 46),(R Z330 u103 103)⟩,⟨Z1165,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1165,Z1165⟩,⟨Z2216,(R Z5559 u112 112),Z2216,Z2216⟩,⟨Z3352,(R Z6588 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4354 u91 91) u120 120),(R Z7623 u46 46),(R u4 Z555 4)⟩,⟨Z1473,(R (R Z5014 u106 106) u112 112),Z1473,Z1473⟩,⟨Z2507,(R (R Z5782 u106 106) u127 127),Z2507,Z2507⟩,⟨Z3582,Z6809,Z3582,Z3582⟩⟩,⟨⟨Z757,(R Z4649 u112 112),(R Z7804 u46 46),Z757⟩,⟨Z1773,(R (R Z5215 u91 91) u112 112),Z1773,Z1773⟩,⟨(R u117 Z2737 117),Z6038,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3782,(R Z6955 u46 46),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R Z7018 u46 46),(R u1 Z12 1)⟩,⟨Z859,(R Z4679 u120 120),Z859,Z859⟩,⟨(R u4 Z1833 4),(R Z5284 u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2760 53),(R Z6130 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4084 u106 106),Z7161,(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),(R Z4814 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2033,(R (R (R Z5460 u91 91) u103 103) u120 120),Z2033,Z2033⟩,⟨(R u57 Z3012 57),Z6450,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4253 u90 90) u91 91),(R Z7354 u30 30),(R Z384 u80 80)⟩,⟨(R u96 Z1210 96),(R Z4922 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2241,(R Z5678 u126 126),Z2241,Z2241⟩,⟨Z3422,(R Z6674 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z619,(R Z4487 u112 112),(R (R Z7693 u30 30) u46 46),Z619⟩,⟨Z1569,Z5059,Z1569,Z1569⟩,⟨Z2606,Z5823,Z2606,Z2606⟩,⟨Z3641,(R Z6853 u47 47),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,Z7056,(R u65 Z31 65)⟩,⟨Z928,(R (R Z4719 u120 120) u127 127),Z928,Z928⟩,⟨Z1871,(R (R (R Z5325 u90 90) u91 91) u126 126),Z1871,Z1871⟩,⟨(R u53 Z2820 53),Z6198,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4125 u90 90),(R Z7185 u47 47),(R u65 Z219 65)⟩,⟨Z1118,(R (R Z4850 u78 78) u103 103),Z1118,Z1118⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R (R Z5492 u91 91) u112 112) u126 126),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6510,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z440,(R (R Z4286 u90 90) u112 112),Z7501,Z440⟩,⟨Z1312,(R Z4954 u91 91),Z1312,Z1312⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z5723 u103 103) u126 126),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3472,Z6731,Z3472,Z3472⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z4552 u103 103) u127 127),(R (R Z7745 u30 30) u47 47),(R u16 Z654 16)⟩,⟨(R u96 Z1643 96),(R Z5114 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2661,(R (R Z5862 u126 126) u127 127),Z2661,Z2661⟩,⟨Z3708,Z6889,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3992 u78 78) u91 91),Z7107,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),(R Z4760 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1947,(R (R Z5373 u90 90) u106 106),Z1947,Z1947⟩,⟨(R u57 Z2918 57),Z6258,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z280 u78 78),Z4167,(R (R Z7253 u30 30) u46 46),(R Z280 u78 78)⟩,⟨Z1137,(R Z4870 u78 78),Z1137,Z1137⟩,⟨(R Z2157 u46 46),(R Z5533 u103 103),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z6553 u30 30) u46 46),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z523,(R (R Z4326 u91 91) u103 103),Z7567,Z523⟩,⟨(R Z1415 u32 32),(R Z4978 u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R (R Z5760 u106 106) u127 127),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3545,Z6755,Z3545,Z3545⟩⟩,⟨⟨Z745,(R Z4606 u120 120),(R Z7783 u46 46),Z745⟩,⟨Z1734,(R Z5185 u126 126),Z1734,Z1734⟩,⟨(R Z2715 u120 120),(R Z5989 u30 30),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3739,Z6920,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4041 u78 78) u126 126),(R Z7132 u30 30),(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),(R (R Z4794 u78 78) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1969,(R (R Z5407 u90 90) u127 127),Z1969,Z1969⟩,⟨(R u121 Z2940 121),Z6374,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4199,(R Z7284 u47 47),(R u4 Z335 4)⟩,⟨Z1176,(R (R Z4890 u78 78) u120 120),Z1176,Z1176⟩,⟨Z2221,(R (R Z5570 u112 112) u126 126),Z2221,Z2221⟩,⟨Z3359,Z6606,Z3359,Z3359⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4362 u91 91) u126 126),Z7641,(R u16 (R u4 Z563 4) 16)⟩,⟨Z1481,(R Z5027 u126 126),Z1481,Z1481⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5794 u126 126),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3589,Z6821,Z3589,Z3589⟩⟩,⟨⟨(R u16 Z765 16),(R Z4653 u112 112),(R (R Z7812 u46 46) u47 47),(R u16 Z765 16)⟩,⟨Z1788,(R Z5228 u112 112),Z1788,Z1788⟩,⟨(R u117 Z2741 117),Z6058,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3789,(R Z6968 u47 47),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R Z7027 u46 46),(R u1 Z17 1)⟩,⟨Z885,(R Z4693 u120 120),Z885,Z885⟩,⟨(R u4 Z1838 4),(R (R Z5294 u112 112) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2785 117),Z6146,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4101,(R Z7168 u46 46),(R u1 Z176 1)⟩,⟨Z1082,(R Z4818 u78 78),Z1082,Z1082⟩,⟨Z2044,(R (R (R Z5466 u91 91) u106 106) u112 112),Z2044,Z2044⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6462,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4265 u90 90),(R Z7360 u30 30),(R u1 Z396 1)⟩,⟨(R u96 Z1222 96),(R Z4935 u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2249,(R (R Z5689 u112 112) u120 120),Z2249,Z2249⟩,⟨Z3428,(R (R Z6690 u46 46) u47 47),Z3428,Z3428⟩⟩,⟨⟨Z638,(R Z4505 u126 126),(R Z7701 u46 46),Z638⟩,⟨Z1573,(R Z5082 u90 90),Z1573,Z1573⟩,⟨Z2610,(R (R Z5834 u120 120) u127 127),Z2610,Z2610⟩,⟨Z3651,Z6863,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,Z3886,Z7062,Z35⟩,⟨Z941,(R (R Z4735 u78 78) u90 90),Z941,Z941⟩,⟨(R u53 Z1881 53),(R (R Z5333 u90 90) u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),Z6214,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z243,Z4141,(R Z7212 u47 47),Z243⟩,⟨Z1123,(R (R (R Z4855 u78 78) u103 103) u120 120),Z1123,Z1123⟩,⟨(R u57 Z2091 57),(R (R Z5497 u91 91) u126 126),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6522 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z462,(R Z4295 u90 90),Z7513,Z462⟩,⟨Z1346,(R (R Z4959 u91 91) u112 112),Z1346,Z1346⟩,⟨Z2323,(R (R Z5732 u103 103) u112 112),Z2323,Z2323⟩,⟨Z3489,Z6736,Z3489,Z3489⟩⟩,⟨⟨Z705,(R Z4569 u106 106),(R (R Z7756 u30 30) u47 47),Z705⟩,⟨(R u96 (R Z1653 u80 80) 96),(R (R Z5156 u106 106) u127 127),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2667,(R (R (R Z5871 u120 120) u126 126) u127 127),Z2667,Z2667⟩,⟨Z3719,(R Z6897 u46 46),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4007 u78 78) u103 103),Z7112,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4767 u78 78) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1952,(R (R (R Z5380 u90 90) u106 106) u126 126),Z1952,Z1952⟩,⟨(R u57 Z2926 57),Z6270,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z302,(R Z4173 u120 120),(R Z7261 u46 46),Z302⟩,⟨Z1152,(R (R Z4875 u78 78) u127 127),Z1152,Z1152⟩,⟨(R Z2162 u46 46),(R (R Z5544 u106 106) u112 112),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3237 u47 47),(R (R Z6558 u30 30) u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z541,(R Z4335 u91 91),(R Z7584 u46 46),Z541⟩,⟨(R u124 (R u96 Z1438 96) 124),(R (R Z5005 u103 103) u112 112),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2440,(R (R Z5768 u106 106) u112 112),Z2440,Z2440⟩,⟨Z3550,Z6767,Z3550,Z3550⟩⟩,⟨⟨Z749,(R Z4617 u127 127),(R Z7788 u47 47),Z749⟩,⟨Z1750,(R (R Z5192 u126 126) u127 127),Z1750,Z1750⟩,⟨(R u53 Z2725 53),Z6002,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3759,Z6925,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4045 u78 78) u127 127),Z7137,(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),(R (R Z4799 u78 78) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1973,(R (R (R Z5414 u90 90) u120 120) u127 127),Z1973,Z1973⟩,⟨(R u121 Z2944 121),Z6394,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4214 u106 106),Z7311,(R u16 (R u4 Z345 4) 16)⟩,⟨Z1180,(R (R Z4896 u78 78) u126 126),Z1180,Z1180⟩,⟨Z2226,(R Z5579 u126 126),Z2226,Z2226⟩,⟨Z3378,Z6622,Z3378,Z3378⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4368 u91 91) u127 127),(R (R Z7649 u30 30) u47 47),(R u68 Z580 68)⟩,⟨Z1496,(R (R Z5038 u112 112) u120 120),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5800 u112 112) u126 126),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3595,Z6830,Z3595,Z3595⟩⟩,⟨⟨(R (R u16 Z779 16) u32 32),(R (R Z4659 u112 112) u120 120),(R Z7824 u47 47),(R (R u16 Z779 16) u32 32)⟩,⟨Z1805,(R Z5247 u103 103),Z1805,Z1805⟩,⟨(R u117 Z2747 117),Z6074,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3797,Z6976,Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R (R Z6997 u30 30) u46 46),(R u1 Z5 1)⟩,⟨Z833,(R (R Z4668 u112 112) u126 126),(R (R Z7837 u46 46) u47 47),Z833⟩,⟨(R Z1817 u103 103),(R (R Z5264 u103 103) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2753,(R Z6090 u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z165 68),(R Z4057 u90 90),Z7143,(R u68 Z165 68)⟩,⟨(R u117 Z1056 117),(R (R Z4805 u78 78) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1998 u47 47),(R Z5426 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2953 57),Z6414,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4233,Z7334,(R u4 Z353 4)⟩,⟨Z1192,(R Z4905 u90 90),Z1192,Z1192⟩,⟨Z2234,(R (R Z5656 u103 103) u112 112),Z2234,Z2234⟩,⟨Z3388,Z6646,Z3388,Z3388⟩⟩,⟨⟨(R Z595 u80 80),(R Z4393 u112 112),(R Z7674 u46 46),(R Z595 u80 80)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R Z5046 u127 127),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨Z2582,(R Z5810 u127 127),Z2582,Z2582⟩,⟨Z3613,(R Z6842 u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3875,Z7041,(R u65 Z24 65)⟩,⟨(R Z911 u90 90),(R Z4706 u127 127),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u68 Z1857 68),(R Z5306 u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2807 53),Z6170,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4115 u126 126),(R Z7178 u30 30),(R u65 Z202 65)⟩,⟨Z1105,(R (R Z4825 u78 78) u127 127),Z1105,Z1105⟩,⟨Z2053,(R (R Z5477 u91 91) u120 120),Z2053,Z2053⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z6480 u46 46),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4274 u90 90) u106 106),(R Z7367 u47 47),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R (R Z4942 u90 90) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2267 u60 60),(R (R Z5703 u120 120) u126 126),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3452,Z6718,Z3452,Z3452⟩⟩,⟨⟨Z645,(R (R Z4527 u103 103) u112 112),(R Z7728 u46 46),Z645⟩,⟨(R u96 Z1587 96),(R (R Z5095 u91 91) u112 112),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2635,(R (R Z5845 u112 112) u126 126),Z2635,Z2635⟩,⟨Z3682,(R Z6871 u47 47),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3982 u78 78),Z7086,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z967 u91 91),(R (R Z4749 u78 78) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1914 117),(R (R Z5356 u90 90) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2881 u64 64),Z6226,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z254,(R Z4150 u106 106),Z7229,Z254⟩,⟨Z1128,(R (R (R Z4861 u78 78) u106 106) u112 112),Z1128,Z1128⟩,⟨(R u121 Z2125 121),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6538 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z4306 u90 90) u126 126),(R (R Z7528 u30 30) u47 47),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1358,(R (R Z4965 u91 91) u127 127),Z1358,Z1358⟩,⟨Z2336,(R (R Z5743 u103 103) u120 120),Z2336,Z2336⟩,⟨Z3500,Z6742,Z3500,Z3500⟩⟩,⟨⟨(R u16 Z711 16),(R (R Z4583 u106 106) u126 126),(R (R (R Z7763 u30 30) u46 46) u47 47),(R u16 Z711 16)⟩,⟨(R u65 Z1698 65),(R Z5168 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2690 u60 60),Z5958,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3729,Z6908,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4022 u78 78) u112 112),Z7123,(R u4 Z147 4)⟩,⟨(R u68 Z1004 68),(R (R Z4783 u78 78) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1962,(R (R Z5388 u90 90) u126 126),Z1962,Z1962⟩,⟨(R u121 Z2932 121),Z6350,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z321,(R Z4187 u127 127),Z7272,Z321⟩,⟨Z1160,(R (R Z4882 u78 78) u127 127),Z1160,Z1160⟩,⟨(R Z2210 u47 47),(R Z5552 u112 112),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3337,Z6578,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z548 4),(R Z4346 u91 91),(R Z7601 u46 46),(R u4 Z548 4)⟩,⟨(R Z1470 u30 30),(R (R Z5011 u103 103) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R Z5777 u106 106) u126 126),(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3574,(R Z6775 u46 46),Z3574,Z3574⟩⟩,⟨⟨(R Z754 u80 80),(R Z4634 u120 120),(R Z7799 u46 46),(R Z754 u80 80)⟩,⟨(R Z1764 u106 106),(R (R Z5207 u90 90) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2732 53),Z6022,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3776,Z6947,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R Z7005 u46 46),(R u1 Z9 1)⟩,⟨(R u65 Z849 65),Z4674,(R Z7846 u47 47),(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),(R (R Z5276 u106 106) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2757 53),Z6121,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4063 u91 91),(R Z7154 u46 46),(R u68 Z169 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2003 u47 47),(R (R Z5452 u91 91) u126 126),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6436 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4250 u127 127),Z7347,(R u68 Z372 68)⟩,⟨Z1205,(R Z4919 u126 126),Z1205,Z1205⟩,⟨Z2238,(R (R Z5668 u106 106) u120 120),Z2238,Z2238⟩,⟨Z3417,(R Z6660 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z605,(R Z4414 u126 126),(R Z7679 u47 47),Z605⟩,⟨Z1566,(R (R Z5053 u120 120) u127 127),Z1566,Z1566⟩,⟨Z2601,(R (R Z5819 u112 112) u120 120),Z2601,Z2601⟩,⟨Z3635,Z6850,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R Z7049 u46 46),(R u65 Z28 65)⟩,⟨(R Z916 u90 90),(R (R Z4716 u120 120) u126 126),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u68 Z1863 68),(R (R Z5318 u90 90) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2817 53),Z6190,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4119 u127 127),Z7182,(R u65 Z212 65)⟩,⟨Z1114,(R (R Z4847 u78 78) u126 126),Z1114,Z1114⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z5488 u91 91) u112 112),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6498,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4281 u90 90),(R Z7388 u46 46),(R u65 Z430 65)⟩,⟨Z1302,(R (R Z4950 u90 90) u126 126),Z1302,Z1302⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R (R Z5716 u103 103) u106 106) u127 127),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3469,Z6725,Z3469,Z3469⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4546 u103 103) u126 126),(R (R Z7738 u30 30) u47 47),(R Z649 u78 78)⟩,⟨(R u96 Z1637 96),(R (R Z5101 u91 91) u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2649,(R (R (R Z5852 u112 112) u126 126) u127 127),Z2649,Z2649⟩,⟨Z3691,(R Z6879 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3987 u78 78) u90 90),(R Z7092 u47 47),Z88⟩,⟨(R u4 Z973 4),(R Z4754 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1937,(R (R (R Z5369 u90 90) u103 103) u120 120),Z1937,Z1937⟩,⟨(R u57 Z2914 57),Z6250,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4163 u112 112),(R Z7244 u46 46),(R Z276 u78 78)⟩,⟨Z1134,(R (R (R Z4866 u78 78) u106 106) u126 126),Z1134,Z1134⟩,⟨Z2145,(R Z5528 u120 120),Z2145,Z2145⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6546 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z515,(R Z4313 u91 91),(R Z7557 u46 46),Z515⟩,⟨Z1394,(R Z4972 u112 112),Z1394,Z1394⟩,⟨Z2346,(R (R (R Z5752 u103 103) u126 126) u127 127),Z2346,Z2346⟩,⟨Z3531,Z6748,Z3531,Z3531⟩⟩,⟨⟨Z742,(R (R Z4587 u106 106) u127 127),(R Z7772 u46 46),Z742⟩,⟨Z1723,(R Z5179 u120 120),Z1723,Z1723⟩,⟨(R u124 Z2700 124),Z5978,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3735,(R Z6913 u46 46),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4034 u78 78) u120 120),(R Z7128 u30 30),(R u4 Z151 4)⟩,⟨(R u68 Z1012 68),(R (R Z4790 u78 78) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1966,(R (R (R Z5399 u90 90) u112 112) u120 120),Z1966,Z1966⟩,⟨(R u121 Z2937 121),(R Z6362 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4195 u91 91),(R Z7280 u47 47),(R Z332 u103 103)⟩,⟨Z1167,(R (R (R Z4887 u78 78) u112 112) u126 126),Z1167,Z1167⟩,⟨Z2217,(R Z5564 u126 126),Z2217,Z2217⟩,⟨Z3353,(R Z6592 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4355 u91 91) u120 120),(R (R Z7627 u46 46) u47 47),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1476,(R (R Z5017 u106 106) u120 120),Z1476,Z1476⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z5784 u106 106) u120 120) u126 126),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3583,Z6813,Z3583,Z3583⟩⟩,⟨⟨(R u16 Z759 16),(R Z4650 u112 112),Z7806,(R u16 Z759 16)⟩,⟨Z1777,(R (R Z5218 u91 91) u120 120),Z1777,Z1777⟩,⟨(R u117 Z2738 117),Z6046,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3783,(R Z6961 u30 30),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,(R Z7019 u47 47),(R u1 Z13 1)⟩,⟨Z864,(R Z4686 u126 126),Z864,Z864⟩,⟨(R u4 Z1834 4),(R Z5285 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),Z6134,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4088,(R Z7163 u46 46),(R u68 Z173 68)⟩,⟨Z1076,(R (R Z4815 u78 78) u103 103),Z1076,Z1076⟩,⟨Z2036,(R (R (R Z5462 u91 91) u103 103) u126 126),Z2036,Z2036⟩,⟨(R u57 Z3013 57),(R Z6453 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z387,(R (R Z4254 u90 90) u91 91),(R Z7356 u30 30),Z387⟩,⟨(R u96 Z1213 96),Z4923,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2242,(R Z5679 u127 127),Z2242,Z2242⟩,⟨Z3424,(R Z6678 u47 47),Z3424,Z3424⟩⟩,⟨⟨Z621,Z4493,(R (R Z7694 u30 30) u47 47),Z621⟩,⟨Z1570,(R Z5072 u127 127),Z1570,Z1570⟩,⟨Z2607,(R Z5824 u120 120),Z2607,Z2607⟩,⟨Z3642,Z6854,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R Z7058 u30 30),(R u65 Z32 65)⟩,⟨Z935,(R (R Z4720 u120 120) u127 127),Z935,Z935⟩,⟨(R u53 Z1874 53),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2821 53),Z6202,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z225,(R Z4127 u90 90),Z7186,Z225⟩,⟨Z1119,(R (R Z4851 u78 78) u103 103),Z1119,Z1119⟩,⟨Z2083,(R (R (R Z5493 u91 91) u112 112) u127 127),Z2083,Z2083⟩,⟨(R u128 (R u124 Z3097 124) 128),Z6514,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z446,(R (R Z4287 u90 90) u112 112),Z7503,Z446⟩,⟨(R Z1313 u30 30),(R (R Z4955 u91 91) u103 103),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z5724 u103 103) u127 127),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3475,Z6732,Z3475,Z3475⟩⟩,⟨⟨Z657,(R (R Z4563 u106 106) u112 112),(R (R Z7750 u30 30) u46 46),Z657⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5136 u126 126),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2663,(R (R Z5864 u120 120) u126 126),Z2663,Z2663⟩,⟨Z3710,(R Z6891 u30 30),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3994 u78 78),(R Z7108 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4761 u78 78) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1948 u46 46),(R (R (R Z5375 u90 90) u106 106) u112 112),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2920 57),Z6260,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z281,Z4168,(R (R Z7254 u30 30) u47 47),Z281⟩,⟨Z1143,(R Z4871 u78 78),Z1143,Z1143⟩,⟨(R Z2158 u46 46),(R (R Z5535 u103 103) u112 112),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z3233 u64 64),(R (R Z6554 u30 30) u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z526,(R (R Z4328 u91 91) u103 103),(R Z7574 u46 46),Z526⟩,⟨(R Z1418 u60 60),Z4993,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R Z5764 u106 106) u120 120),(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3546,Z6758,Z3546,Z3546⟩⟩,⟨⟨Z746,(R Z4613 u126 126),(R Z7784 u47 47),Z746⟩,⟨Z1735,(R Z5186 u127 127),Z1735,Z1735⟩,⟨(R u53 Z2721 53),(R Z5990 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3741,(R Z6922 u30 30),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4042 u78 78) u126 126),(R (R Z7133 u30 30) u46 46),(R u4 Z156 4)⟩,⟨Z1018,(R (R (R Z4795 u78 78) u90 90) u120 120),Z1018,Z1018⟩,⟨Z1970,(R (R Z5408 u90 90) u120 120),Z1970,Z1970⟩,⟨(R u121 Z2941 121),Z6378,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4205,(R (R Z7287 u46 46) u47 47),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1177,(R (R Z4892 u78 78) u126 126),Z1177,Z1177⟩,⟨Z2222,(R (R Z5571 u112 112) u127 127),Z2222,Z2222⟩,⟨Z3373,Z6610,Z3373,Z3373⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4365 u91 91) u127 127),(R Z7643 u30 30),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1485,(R Z5028 u127 127),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5795 u127 127),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3591,Z6823,Z3591,Z3591⟩⟩,⟨⟨(R u16 Z767 16),(R Z4655 u112 112),(R Z7815 u47 47),(R u16 Z767 16)⟩,⟨Z1789,(R Z5231 u120 120),Z1789,Z1789⟩,⟨(R u117 Z2742 117),(R Z6061 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3793,Z6971,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R Z7028 u47 47),(R u1 Z18 1)⟩,⟨Z887,(R Z4695 u120 120),Z887,Z887⟩,⟨(R u68 Z1848 68),(R (R Z5296 u112 112) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2786 117),Z6150,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4107 u120 120),(R Z7170 u47 47),(R u1 Z180 1)⟩,⟨Z1088,(R (R Z4819 u78 78) u112 112),Z1088,Z1088⟩,⟨Z2046,(R (R (R Z5469 u91 91) u106 106) u120 120),Z2046,Z2046⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6466,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4266 u90 90),Z7362,(R u1 Z398 1)⟩,⟨(R Z1231 u120 120),(R Z4936 u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2253,(R (R Z5691 u112 112) u126 126),Z2253,Z2253⟩,⟨Z3430,(R (R Z6692 u46 46) u47 47),Z3430,Z3430⟩⟩,⟨⟨Z639,(R Z4506 u126 126),(R Z7719 u46 46),Z639⟩,⟨(R Z1574 u32 32),(R Z5088 u91 91),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2611,(R (R Z5837 u126 126) u127 127),Z2611,Z2611⟩,⟨Z3671,Z6864,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3959 u120 120),Z7063,(R u4 (R u1 Z36 1) 4)⟩,⟨Z942,(R (R Z4736 u78 78) u91 91),Z942,Z942⟩,⟨(R u53 Z1885 53),(R (R Z5336 u90 90) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2866,(R Z6218 u46 46),Z2866,Z2866⟩⟩,⟨⟨Z248,Z4142,Z7220,Z248⟩,⟨Z1124,(R (R (R Z4857 u78 78) u103 103) u126 126),Z1124,Z1124⟩,⟨(R u57 Z2093 57),(R (R Z5498 u91 91) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6526,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z464,(R (R Z4297 u90 90) u120 120),(R Z7518 u46 46),Z464⟩,⟨Z1347,(R Z4960 u91 91),Z1347,Z1347⟩,⟨Z2325,(R (R (R Z5734 u103 103) u112 112) u120 120),Z2325,Z2325⟩,⟨Z3491,Z6737,Z3491,Z3491⟩⟩,⟨⟨(R u16 Z706 16),(R (R Z4574 u106 106) u120 120),(R Z7757 u30 30),(R u16 Z706 16)⟩,⟨(R u1 Z1663 1),Z5159,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,(R Z5914 u30 30),Z2669,Z2669⟩,⟨Z3721,Z6901,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4009 u78 78) u106 106),(R Z7114 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4769 u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1954,(R (R (R Z5381 u90 90) u106 106) u127 127),Z1954,Z1954⟩,⟨(R u57 Z2927 57),Z6274,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z303,(R Z4174 u120 120),(R Z7262 u47 47),Z303⟩,⟨Z1153,(R (R Z4876 u78 78) u112 112),Z1153,Z1153⟩,⟨Z2189,(R Z5546 u106 106),Z2189,Z2189⟩,⟨Z3317,(R Z6561 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R Z543 u91 91),(R Z4338 u91 91),Z7586,(R Z543 u91 91)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z5006 u103 103),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R Z5769 u106 106) u112 112),(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3566,(R Z6769 u30 30),Z3566,Z3566⟩⟩,⟨⟨Z750,(R Z4618 u127 127),(R (R Z7791 u46 46) u47 47),Z750⟩,⟨(R Z1760 u106 106),(R (R Z5193 u90 90) u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2726 53),Z6006,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3761,Z6926,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4046 u78 78) u127 127),Z7139,(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R (R Z4801 u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1974,(R (R (R Z5417 u90 90) u126 126) u127 127),Z1974,Z1974⟩,⟨(R u121 Z2945 121),Z6402,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4225 u112 112),Z7314,(R u4 Z346 4)⟩,⟨Z1181,(R (R Z4897 u78 78) u127 127),Z1181,Z1181⟩,⟨Z2228,(R Z5580 u127 127),Z2228,Z2228⟩,⟨Z3382,Z6630,Z3382,Z3382⟩⟩,⟨⟨(R u68 Z581 68),Z4373,Z7653,(R u68 Z581 68)⟩,⟨Z1497,(R (R Z5040 u112 112) u126 126),Z1497,Z1497⟩,⟨Z2560,(R (R Z5801 u112 112) u127 127),Z2560,Z2560⟩,⟨Z3596,Z6834,Z3596,Z3596⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4660 u112 112) u120 120),(R (R Z7827 u46 46) u47 47),(R u16 Z780 16)⟩,⟨(R Z1813 u103 103),(R Z5251 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2748 117),Z6078,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3799,(R Z6978 u46 46),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R (R Z6998 u30 30) u47 47),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R (R Z4670 u112 112) u127 127),(R Z7838 u46 46),(R u65 Z840 65)⟩,⟨Z1818,(R (R Z5267 u103 103) u127 127),Z1818,Z1818⟩,⟨(R u53 Z2754 53),Z6094,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z166 68),(R Z4058 u90 90),Z7146,(R u68 Z166 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2000,(R (R Z5430 u91 91) u127 127),Z2000,Z2000⟩,⟨(R u57 Z2954 57),Z6418,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4238 u120 120),Z7337,(R u68 Z361 68)⟩,⟨Z1195,(R Z4906 u91 91),Z1195,Z1195⟩,⟨Z2235,(R Z5657 u103 103),Z2235,Z2235⟩,⟨Z3390,Z6654,Z3390,Z3390⟩⟩,⟨⟨Z599,(R Z4405 u120 120),(R Z7675 u47 47),Z599⟩,⟨Z1553,(R Z5049 u126 126),Z1553,Z1553⟩,⟨Z2585,(R (R Z5812 u120 120) u126 126),Z2585,Z2585⟩,⟨Z3620,(R (R Z6844 u30 30) u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3876,Z7042,(R u65 Z25 65)⟩,⟨Z913,(R Z4708 u127 127),Z913,Z913⟩,⟨(R u68 Z1859 68),(R (R Z5308 u120 120) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2808 53),Z6178,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4116 u126 126),Z7179,(R u65 Z206 65)⟩,⟨Z1108,(R (R Z4838 u78 78) u103 103),Z1108,Z1108⟩,⟨Z2056,(R (R Z5479 u91 91) u126 126),Z2056,Z2056⟩,⟨(R u124 Z3086 124),Z6486,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4277 u90 90),Z7368,(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z4943 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2268 u60 60),(R (R Z5704 u120 120) u127 127),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3454,Z6719,Z3454,Z3454⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4528 u103 103) u112 112),(R Z7734 u30 30),(R Z646 u78 78)⟩,⟨Z1593,(R Z5096 u91 91),Z1593,Z1593⟩,⟨Z2639,(R (R Z5846 u112 112) u127 127),Z2639,Z2639⟩,⟨Z3683,(R Z6874 u46 46),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3984 u78 78),Z7087,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z968 u91 91),(R (R Z4750 u78 78) u127 127),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1917 117),(R (R Z5359 u90 90) u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2883 u64 64),Z6238,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z264,Z4158,(R Z7234 u46 46),Z264⟩,⟨Z1129,(R (R Z4862 u78 78) u106 106),Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6541 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4309 u90 90) u127 127),Z7533,Z493⟩,⟨Z1363,(R Z4968 u103 103),Z1363,Z1363⟩,⟨Z2342,(R (R Z5746 u103 103) u127 127),Z2342,Z2342⟩,⟨Z3501,Z6743,Z3501,Z3501⟩⟩,⟨⟨(R u16 Z713 16),(R (R Z4584 u106 106) u126 126),(R (R Z7764 u30 30) u46 46),(R u16 Z713 16)⟩,⟨(R u65 Z1700 65),(R (R Z5174 u112 112) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2691 u60 60),Z5962,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3730,Z6909,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4023 u78 78) u112 112),(R Z7124 u46 46),(R u4 Z148 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z4784 u78 78) u90 90) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1963,(R (R Z5389 u90 90) u127 127),Z1963,Z1963⟩,⟨(R u121 Z2933 121),Z6354,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z328,(R Z4190 u90 90),(R Z7274 u46 46),Z328⟩,⟨Z1161,(R (R Z4883 u78 78) u112 112),Z1161,Z1161⟩,⟨(R Z2212 u47 47),(R Z5557 u126 126),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3341,Z6582,Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4349 u91 91),(R Z7619 u46 46),(R u16 (R u4 Z551 4) 16)⟩,⟨(R Z1471 u30 30),(R Z5012 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u16 Z2472 16),(R (R Z5778 u106 106) u127 127),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3575,Z6777,Z3575,Z3575⟩⟩,⟨⟨(R Z755 u80 80),(R Z4641 u126 126),Z7801,(R Z755 u80 80)⟩,⟨Z1765,(R Z5208 u91 91),Z1765,Z1765⟩,⟨(R u53 Z2735 53),Z6030,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3778,Z6952,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3833,(R Z7006 u47 47),(R u1 Z10 1)⟩,⟨(R u65 Z851 65),Z4676,(R (R Z7849 u46 46) u47 47),(R u65 Z851 65)⟩,⟨(R u4 Z1828 4),(R Z5278 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2758 53),Z6122,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4080 u103 103),(R Z7159 u46 46),(R u68 Z170 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2030,(R (R Z5455 u91 91) u103 103),Z2030,Z2030⟩,⟨(R u57 Z3010 57),(R Z6438 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4251 u127 127),(R Z7349 u46 46),(R u68 Z373 68)⟩,⟨(R Z1207 u32 32),(R Z4920 u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2239,(R (R Z5670 u106 106) u126 126),Z2239,Z2239⟩,⟨Z3418,(R Z6662 u47 47),Z3418,Z3418⟩⟩,⟨⟨Z609,(R Z4418 u127 127),(R (R Z7682 u46 46) u47 47),Z609⟩,⟨Z1567,(R (R Z5056 u126 126) u127 127),Z1567,Z1567⟩,⟨Z2602,(R (R Z5821 u112 112) u126 126),Z2602,Z2602⟩,⟨Z3637,Z6851,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R Z7050 u47 47),(R u65 Z29 65)⟩,⟨Z917,(R (R Z4717 u120 120) u127 127),Z917,Z917⟩,⟨(R u68 Z1864 68),(R (R (R Z5320 u90 90) u91 91) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2818 53),(R Z6193 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4120 u127 127),Z7183,(R u65 Z213 65)⟩,⟨Z1116,(R (R Z4848 u78 78) u127 127),Z1116,Z1116⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R Z5489 u91 91) u112 112),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u124 Z3092 124),Z6502,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4282 u90 90),(R (R Z7392 u46 46) u47 47),(R u65 Z431 65)⟩,⟨(R Z1310 u30 30),(R (R Z4951 u90 90) u127 127),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2295,(R (R Z5718 u103 103) u112 112),Z2295,Z2295⟩,⟨Z3470,Z6726,Z3470,Z3470⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4548 u103 103) u126 126),(R Z7742 u30 30),(R Z650 u78 78)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5108 u112 112),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2658,(R Z5856 u127 127),Z2658,Z2658⟩,⟨Z3696,Z6885,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z3988 u78 78) u90 90),Z7096,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4758 u78 78) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1945 u46 46),(R (R (R Z5371 u90 90) u103 103) u126 126),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2916 57),(R Z6253 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z277,Z4165,(R Z7248 u30 30),Z277⟩,⟨Z1135,(R (R (R Z4867 u78 78) u106 106) u127 127),Z1135,Z1135⟩,⟨Z2150,(R Z5530 u126 126),Z2150,Z2150⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z6549 u30 30),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z517,(R Z4314 u91 91),(R Z7558 u47 47),Z517⟩,⟨Z1396,(R Z4975 u120 120),Z1396,Z1396⟩,⟨Z2347,(R (R Z5754 u106 106) u112 112),Z2347,Z2347⟩,⟨Z3534,Z6750,Z3534,Z3534⟩⟩,⟨⟨Z743,(R (R Z4588 u106 106) u127 127),(R Z7778 u46 46),Z743⟩,⟨Z1726,(R Z5181 u126 126),Z1726,Z1726⟩,⟨(R u124 Z2706 124),Z5982,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3737,(R Z6914 u47 47),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4035 u78 78) u120 120),(R Z7129 u30 30),(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z4792 u78 78) u90 90) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1967,(R (R (R Z5401 u90 90) u112 112) u126 126),Z1967,Z1967⟩,⟨(R u121 Z2938 121),Z6366,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4196 u91 91),Z7281,(R Z333 u103 103)⟩,⟨Z1172,(R (R (R Z4888 u78 78) u112 112) u127 127),Z1172,Z1172⟩,⟨Z2219,(R Z5566 u112 112),Z2219,Z2219⟩,⟨Z3355,Z6594,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4356 u91 91) u120 120),Z7634,(R u4 Z560 4)⟩,⟨Z1478,(R (R Z5019 u106 106) u126 126),Z1478,Z1478⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z5785 u106 106) u120 120) u127 127),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3585,(R Z6819 u30 30),Z3585,Z3585⟩⟩,⟨⟨(R u16 Z760 16),(R Z4651 u112 112),(R Z7809 u47 47),(R u16 Z760 16)⟩,⟨Z1782,(R (R Z5221 u91 91) u127 127),Z1782,Z1782⟩,⟨(R u117 Z2739 117),Z6050,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3786,Z6964,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3841,Z7022,(R u1 Z14 1)⟩,⟨Z873,(R Z4690 u127 127),Z873,Z873⟩,⟨(R u4 Z1836 4),(R Z5290 u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),Z6138,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4096 u112 112),(R Z7164 u47 47),(R u68 Z174 68)⟩,⟨Z1077,(R (R Z4816 u78 78) u106 106),Z1077,Z1077⟩,⟨Z2038,(R (R Z5464 u91 91) u106 106),Z2038,Z2038⟩,⟨(R u57 Z3014 57),(R Z6454 u30 30),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4257 u90 90),(R Z7357 u30 30),(R u1 Z389 1)⟩,⟨(R u96 Z1216 96),(R Z4926 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2243,(R Z5683 u120 120),Z2243,Z2243⟩,⟨Z3425,Z6682,Z3425,Z3425⟩⟩,⟨⟨Z625,(R Z4498 u120 120),(R Z7695 u30 30),Z625⟩,⟨Z1571,(R Z5079 u90 90),Z1571,Z1571⟩,⟨Z2608,(R Z5827 u127 127),Z2608,Z2608⟩,⟨Z3644,Z6857,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,Z7059,(R u65 Z33 65)⟩,⟨Z938,(R (R Z4729 u126 126) u127 127),Z938,Z938⟩,⟨(R u53 Z1877 53),(R Z5328 u90 90),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2822 53),Z6206,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z228,(R Z4129 u91 91),Z7209,Z228⟩,⟨Z1121,(R (R (R Z4852 u78 78) u103 103) u112 112),Z1121,Z1121⟩,⟨(R u57 Z2086 57),(R Z5494 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 Z3098 124),(R Z6518 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z459,(R Z4289 u90 90),(R Z7508 u46 46),Z459⟩,⟨(R Z1314 u30 30),(R Z4957 u91 91),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2320 u46 46),(R (R Z5728 u103 103) u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3486,Z6734,Z3486,Z3486⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4564 u106 106) u112 112),(R (R Z7751 u30 30) u47 47),(R u16 Z663 16)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5153 u106 106) u120 120),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2665,(R (R Z5865 u120 120) u127 127),Z2665,Z2665⟩,⟨Z3713,Z6892,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4001 u78 78),Z7109,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4764 u78 78) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1949 u46 46),(R (R Z5376 u90 90) u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2921 57),Z6262,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z289,Z4169,Z7259,Z289⟩,⟨Z1146,(R (R Z4872 u78 78) u120 120),Z1146,Z1146⟩,⟨(R Z2159 u46 46),(R (R Z5538 u103 103) u120 120),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z6555 u30 30) u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z532,(R (R Z4330 u91 91) u106 106),Z7576,Z532⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5000 u126 126),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R Z5766 u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3547,(R Z6760 u46 46),Z3547,Z3547⟩⟩,⟨⟨Z747,(R Z4615 u126 126),Z7785,Z747⟩,⟨Z1736,(R (R Z5188 u120 120) u126 126),Z1736,Z1736⟩,⟨(R u53 Z2722 53),Z5994,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3756,Z6923,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4043 u78 78) u126 126),(R (R Z7134 u30 30) u47 47),(R u4 Z157 4)⟩,⟨Z1023,(R (R (R Z4797 u78 78) u90 90) u126 126),Z1023,Z1023⟩,⟨Z1971,(R (R Z5411 u90 90) u127 127),Z1971,Z1971⟩,⟨(R u121 Z2942 121),Z6382,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4206,(R Z7288 u46 46),(R u4 Z340 4)⟩,⟨Z1178,(R (R Z4893 u78 78) u127 127),Z1178,Z1178⟩,⟨Z2224,(R Z5576 u127 127),Z2224,Z2224⟩,⟨Z3375,(R Z6614 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4366 u91 91) u127 127),(R Z7647 u30 30),(R u4 Z566 4)⟩,⟨Z1490,(R Z5034 u126 126),Z1490,Z1490⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5797 u112 112),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3593,(R Z6825 u46 46),Z3593,Z3593⟩⟩,⟨⟨(R u16 Z771 16),(R Z4656 u112 112),(R Z7819 u46 46),(R u16 Z771 16)⟩,⟨Z1793,(R Z5233 u126 126),Z1793,Z1793⟩,⟨(R u117 Z2744 117),(R Z6062 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3794,Z6973,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R (R Z7031 u46 46) u47 47),(R u65 Z20 65)⟩,⟨Z888,(R Z4696 u120 120),Z888,Z888⟩,⟨(R u68 Z1851 68),(R (R Z5297 u112 112) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2789 117),(R Z6154 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4108 u120 120),Z7174,(R u1 Z181 1)⟩,⟨(R Z1098 u30 30),(R Z4820 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2047,(R (R (R Z5472 u91 91) u106 106) u127 127),Z2047,Z2047⟩,⟨(R u121 Z3039 121),Z6470,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4269 u90 90) u103 103),Z7364,(R u65 Z415 65)⟩,⟨Z1235,(R (R Z4937 u90 90) u91 91),Z1235,Z1235⟩,⟨Z2255,(R (R Z5692 u112 112) u127 127),Z2255,Z2255⟩,⟨Z3441,(R Z6694 u46 46),Z3441,Z3441⟩⟩,⟨⟨Z640,(R Z4510 u127 127),(R Z7720 u47 47),Z640⟩,⟨(R Z1576 u32 32),(R (R Z5091 u91 91) u103 103),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2613,(R (R Z5839 u112 112) u120 120),Z2613,Z2613⟩,⟨Z3675,(R Z6865 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3974 u78 78),(R Z7064 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z956,(R (R Z4740 u78 78) u103 103),Z956,Z956⟩,⟨(R u117 Z1903 117),(R (R Z5338 u90 90) u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2871,(R Z6220 u46 46),Z2871,Z2871⟩⟩,⟨⟨Z249,Z4143,Z7221,Z249⟩,⟨Z1125,(R (R (R Z4858 u78 78) u103 103) u127 127),Z1125,Z1125⟩,⟨(R u57 Z2095 57),(R (R Z5499 u91 91) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6533 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4298 u90 90) u120 120),Z7520,(R (R Z487 u78 78) u90 90)⟩,⟨Z1348,(R Z4961 u91 91),Z1348,Z1348⟩,⟨Z2328,(R (R (R Z5736 u103 103) u112 112) u126 126),Z2328,Z2328⟩,⟨Z3495,(R Z6738 u30 30),Z3495,Z3495⟩⟩,⟨⟨(R u16 Z707 16),(R (R Z4576 u106 106) u120 120),(R (R Z7759 u30 30) u46 46),(R u16 Z707 16)⟩,⟨(R u1 Z1666 1),(R Z5163 u126 126),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2673,Z5923,Z2673,Z2673⟩,⟨Z3725,Z6904,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4011 u78 78) u106 106),(R Z7115 u47 47),(R u4 Z144 4)⟩,⟨(R u4 Z990 4),(R (R Z4774 u78 78) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1957,(R Z5382 u90 90),Z1957,Z1957⟩,⟨(R u57 Z2928 57),(R Z6278 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z304,(R Z4175 u120 120),Z7263,Z304⟩,⟨Z1154,(R Z4877 u78 78),Z1154,Z1154⟩,⟨Z2193,(R (R Z5547 u106 106) u120 120),Z2193,Z2193⟩,⟨Z3319,(R Z6562 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4342 u91 91) u112 112),(R (R Z7593 u30 30) u46 46),(R Z544 u91 91)⟩,⟨Z1447,(R Z5007 u103 103),Z1447,Z1447⟩,⟨(R (R Z2449 u103 103) u112 112),(R (R (R Z5770 u106 106) u112 112) u120 120),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3568,Z6770,Z3568,Z3568⟩⟩,⟨⟨Z751,(R Z4619 u127 127),(R Z7792 u46 46),Z751⟩,⟨Z1761,(R Z5202 u90 90),Z1761,Z1761⟩,⟨(R u53 Z2728 53),Z6010,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3762,Z6927,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4047 u78 78) u127 127),Z7140,(R u68 Z162 68)⟩,⟨(R u53 Z1041 53),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1975,(R Z5419 u91 91),Z1975,Z1975⟩,⟨Z2946,Z6406,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z347 4),(R Z4226 u112 112),Z7321,(R u4 Z347 4)⟩,⟨Z1182,(R (R (R Z4899 u78 78) u120 120) u126 126),Z1182,Z1182⟩,⟨Z2230,(R (R Z5582 u120 120) u126 126),Z2230,Z2230⟩,⟨Z3384,Z6634,Z3384,Z3384⟩⟩,⟨⟨(R u68 Z586 68),Z4374,(R Z7656 u46 46),(R u68 Z586 68)⟩,⟨Z1498,(R (R Z5041 u112 112) u127 127),Z1498,Z1498⟩,⟨Z2574,(R Z5805 u126 126),Z2574,Z2574⟩,⟨Z3606,(R Z6835 u46 46),Z3606,Z3606⟩⟩,⟨⟨(R (R u16 Z783 16) u32 32),(R (R Z4665 u112 112) u126 126),(R Z7833 u46 46),(R (R u16 Z783 16) u32 32)⟩,⟨(R Z1814 u103 103),(R Z5256 u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2749 117),Z6082,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3800,Z6986,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,Z7003,(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R (R Z4671 u112 112) u127 127),(R (R Z7843 u46 46) u47 47),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),(R (R Z5273 u106 106) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2755 53),Z6106,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z167 68),(R Z4060 u90 90),(R Z7148 u46 46),(R u68 Z167 68)⟩,⟨(R u117 Z1059 117),(R (R Z4807 u78 78) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2001 u47 47),(R Z5445 u91 91),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2955 57),Z6422,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4240 u120 120),(R Z7339 u46 46),(R u68 Z366 68)⟩,⟨Z1198,(R Z4910 u103 103),Z1198,Z1198⟩,⟨Z2236,(R (R Z5661 u103 103) u126 126),Z2236,Z2236⟩,⟨Z3412,(R Z6657 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z602,(R Z4407 u120 120),Z7676,Z602⟩,⟨Z1564,(R Z5050 u127 127),Z1564,Z1564⟩,⟨Z2598,(R (R Z5813 u120 120) u127 127),Z2598,Z2598⟩,⟨Z3632,(R (R Z6845 u30 30) u47 47),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3877,Z7047,(R u65 Z26 65)⟩,⟨(R Z914 u90 90),(R (R Z4713 u120 120) u126 126),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u68 Z1860 68),(R (R Z5309 u120 120) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2809 53),Z6182,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4117 u127 127),Z7180,(R u65 Z207 65)⟩,⟨Z1110,(R Z4840 u78 78),Z1110,Z1110⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z5481 u91 91) u112 112),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6493 u30 30),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4278 u90 90),(R Z7380 u47 47),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R (R Z4945 u90 90) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2276 124),(R (R (R Z5713 u103 103) u106 106) u120 120),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3456,Z6722,Z3456,Z3456⟩⟩,⟨⟨(R Z647 u78 78),(R Z4533 u103 103),(R Z7736 u30 30),(R Z647 u78 78)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5098 u91 91) u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2645,(R (R (R Z5848 u112 112) u120 120) u126 126),Z2645,Z2645⟩,⟨Z3684,(R Z6875 u47 47),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3985 u78 78) u90 90),Z7090,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z969 u91 91),(R (R Z4752 u78 78) u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,(R (R Z5364 u90 90) u103 103),Z1924,Z1924⟩,⟨(R Z2884 u64 64),Z6242,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z270,(R Z4161 u112 112),(R Z7235 u47 47),Z270⟩,⟨Z1130,(R (R Z4863 u78 78) u106 106),Z1130,Z1130⟩,⟨(R u121 Z2128 121),(R Z5521 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6542 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4310 u90 90) u127 127),(R Z7553 u46 46),Z512⟩,⟨Z1364,Z4970,Z1364,Z1364⟩,⟨Z2344,(R (R (R Z5748 u103 103) u120 120) u126 126),Z2344,Z2344⟩,⟨Z3503,(R Z6744 u46 46),Z3503,Z3503⟩⟩,⟨⟨Z716,(R (R Z4585 u106 106) u127 127),(R (R Z7766 u30 30) u47 47),Z716⟩,⟨Z1706,(R (R Z5176 u112 112) u126 126),Z1706,Z1706⟩,⟨(R Z2692 u60 60),Z5966,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3732,Z6910,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4025 u78 78),(R Z7125 u47 47),(R u4 Z149 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z4788 u78 78) u90 90) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1964,(R (R Z5390 u90 90) u112 112),Z1964,Z1964⟩,⟨(R u121 Z2934 121),Z6358,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4193 u91 91),(R Z7275 u47 47),(R Z329 u103 103)⟩,⟨Z1163,(R (R Z4884 u78 78) u112 112),Z1163,Z1163⟩,⟨(R Z2215 u47 47),(R Z5558 u127 127),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3351,(R Z6586 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z554 4),(R Z4350 u91 91),(R Z7620 u47 47),(R u4 Z554 4)⟩,⟨(R Z1472 u30 30),(R Z5013 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z5781 u106 106) u126 126),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3581,Z6795,Z3581,Z3581⟩⟩,⟨⟨(R Z756 u80 80),(R Z4646 u127 127),Z7803,(R Z756 u80 80)⟩,⟨Z1770,(R (R Z5212 u91 91) u106 106),Z1770,Z1770⟩,⟨(R u53 Z2736 53),Z6034,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3780,Z6954,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3835,(R Z7012 u46 46),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R Z4678 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1831 4),(R Z5283 u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),(R Z6129 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4081 u106 106),(R Z7160 u47 47),(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2032,(R (R (R Z5457 u91 91) u103 103) u112 112),Z2032,Z2032⟩,⟨(R u57 Z3011 57),Z6442,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4252 u127 127),(R Z7353 u30 30),(R u68 Z379 68)⟩,⟨(R Z1208 u32 32),(R Z4921 u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2240,(R (R Z5671 u106 106) u127 127),Z2240,Z2240⟩,⟨Z3420,Z6666,Z3420,Z3420⟩⟩,⟨⟨Z615,(R Z4474 u106 106),(R Z7691 u30 30),Z615⟩,⟨Z1568,(R Z5058 u91 91),Z1568,Z1568⟩,⟨Z2605,(R (R Z5822 u112 112) u127 127),Z2605,Z2605⟩,⟨Z3639,(R Z6852 u46 46),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,Z7054,(R u65 Z30 65)⟩,⟨Z922,(R (R Z4718 u120 120) u127 127),Z922,Z922⟩,⟨Z1865,(R (R (R Z5323 u90 90) u91 91) u120 120),Z1865,Z1865⟩,⟨(R u53 Z2819 53),(R Z6194 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4122,(R Z7184 u46 46),(R u65 Z214 65)⟩,⟨Z1117,(R (R (R Z4849 u78 78) u103 103) u106 106),Z1117,Z1117⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z5490 u91 91) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6506,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z436,(R (R Z4285 u90 90) u112 112),(R Z7393 u46 46),Z436⟩,⟨(R Z1311 u30 30),(R Z4952 u91 91),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z5721 u103 103) u120 120),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3471,(R Z6727 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u16 Z653 16),(R (R Z4550 u103 103) u127 127),(R (R Z7744 u30 30) u46 46),(R u16 Z653 16)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5109,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2660,(R (R Z5859 u120 120) u127 127),Z2660,Z2660⟩,⟨Z3707,Z6888,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3990 u78 78) u91 91),Z7098,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),(R Z4759 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1946 u46 46),(R (R (R Z5372 u90 90) u103 103) u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2917 57),(R Z6254 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z279 u78 78),Z4166,(R Z7252 u30 30),(R Z279 u78 78)⟩,⟨Z1136,(R (R Z4869 u78 78) u112 112),Z1136,Z1136⟩,⟨Z2151,(R Z5531 u127 127),Z2151,Z2151⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z6550 u30 30),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z518,(R Z4322 u91 91),(R Z7562 u46 46),Z518⟩,⟨Z1397,(R Z4977 u126 126),Z1397,Z1397⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R Z5759 u106 106) u126 126),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3540,Z6753,Z3540,Z3540⟩⟩,⟨⟨Z744,(R Z4596 u112 112),(R Z7779 u47 47),Z744⟩,⟨Z1729,(R Z5182 u127 127),Z1729,Z1729⟩,⟨(R u124 Z2707 124),Z5986,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3738,Z6919,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4036 u78 78) u120 120),(R Z7131 u30 30),(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),(R (R Z4793 u78 78) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1968,(R (R (R Z5402 u90 90) u112 112) u127 127),Z1968,Z1968⟩,⟨(R u121 Z2939 121),Z6370,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z334,Z4198,(R Z7283 u46 46),Z334⟩,⟨Z1174,(R Z4889 u78 78),Z1174,Z1174⟩,⟨Z2220,(R (R Z5568 u112 112) u120 120),Z2220,Z2220⟩,⟨Z3357,Z6602,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4361 u91 91) u126 126),(R Z7639 u46 46),(R u4 Z561 4)⟩,⟨Z1479,(R (R Z5020 u106 106) u127 127),Z1479,Z1479⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R (R Z5788 u106 106) u126 126) u127 127),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3586,Z6820,Z3586,Z3586⟩⟩,⟨⟨(R u16 Z762 16),(R Z4652 u112 112),Z7810,(R u16 Z762 16)⟩,⟨Z1787,(R Z5225 u106 106),Z1787,Z1787⟩,⟨(R u117 Z2740 117),Z6054,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3787,(R Z6967 u46 46),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R Z7023 u46 46),(R u1 Z15 1)⟩,⟨Z882,(R Z4692 u127 127),Z882,Z882⟩,⟨(R u4 Z1837 4),(R Z5291 u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2763 53),Z6142,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z175,Z4097,(R (R Z7167 u46 46) u47 47),Z175⟩,⟨Z1079,(R Z4817 u78 78),Z1079,Z1079⟩,⟨Z2040,(R (R Z5465 u91 91) u106 106),Z2040,Z2040⟩,⟨(R u57 Z3015 57),Z6458,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4258 u90 90),(R (R Z7358 u30 30) u46 46),(R u1 Z392 1)⟩,⟨(R u96 Z1219 96),(R Z4930 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2247,(R Z5687 u112 112),Z2247,Z2247⟩,⟨Z3427,(R (R Z6689 u46 46) u47 47),Z3427,Z3427⟩⟩,⟨⟨Z637,(R Z4499 u120 120),Z7699,Z637⟩,⟨Z1572,(R (R Z5081 u90 90) u112 112),Z1572,Z1572⟩,⟨Z2609,(R (R Z5833 u120 120) u126 126),Z2609,Z2609⟩,⟨Z3647,Z6861,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,Z7060,(R u65 Z34 65)⟩,⟨Z940,(R (R Z4730 u126 126) u127 127),Z940,Z940⟩,⟨(R u53 Z1879 53),(R Z5331 u90 90),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2845 117),Z6210,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z237,(R Z4130 u91 91),(R Z7211 u46 46),Z237⟩,⟨Z1122,(R (R Z4854 u78 78) u103 103),Z1122,Z1122⟩,⟨(R u57 Z2089 57),(R (R Z5495 u91 91) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3102 124),(R Z6520 u46 46),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z461,(R Z4293 u90 90),Z7510,Z461⟩,⟨Z1344,(R Z4958 u91 91),Z1344,Z1344⟩,⟨Z2322,(R (R Z5730 u103 103) u126 126),Z2322,Z2322⟩,⟨Z3488,Z6735,Z3488,Z3488⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4566 u106 106),(R (R Z7755 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5155 u106 106) u126 126),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2666,(R (R Z5868 u126 126) u127 127),Z2666,Z2666⟩,⟨Z3718,Z6896,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4005 u78 78) u103 103),Z7110,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4766 u78 78) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1950 u46 46),(R (R (R Z5378 u90 90) u106 106) u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2922 57),Z6266,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z301,Z4171,Z7260,Z301⟩,⟨Z1150,(R (R Z4874 u78 78) u126 126),Z1150,Z1150⟩,⟨(R Z2161 u46 46),(R (R Z5540 u103 103) u126 126),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z6557 u30 30) u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4334 u91 91),Z7582,(R Z540 u91 91)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5001 u127 127),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R (R Z5767 u106 106) u127 127),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3548,(R Z6761 u47 47),Z3548,Z3548⟩⟩,⟨⟨Z748,(R Z4616 u126 126),(R Z7787 u46 46),Z748⟩,⟨Z1744,(R (R Z5189 u120 120) u127 127),Z1744,Z1744⟩,⟨(R u53 Z2724 53),Z5998,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3758,Z6924,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4044 u78 78) u126 126),(R Z7135 u30 30),(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4798 u78 78) u90 90) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1972,(R (R (R Z5413 u90 90) u120 120) u126 126),Z1972,Z1972⟩,⟨(R u121 Z2943 121),(R Z6386 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4213 u106 106),(R Z7290 u47 47),(R u4 Z341 4)⟩,⟨Z1179,(R (R Z4894 u78 78) u120 120),Z1179,Z1179⟩,⟨Z2225,(R Z5577 u120 120),Z2225,Z2225⟩,⟨Z3376,(R Z6618 u47 47),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4367 u91 91) u127 127),(R (R Z7648 u30 30) u46 46),(R u68 Z574 68)⟩,⟨Z1495,(R Z5035 u127 127),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5798 u112 112) u120 120),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3594,(R Z6826 u47 47),Z3594,Z3594⟩⟩,⟨⟨(R u16 Z773 16),(R (R Z4657 u112 112) u120 120),(R Z7823 u46 46),(R u16 Z773 16)⟩,⟨Z1799,(R Z5234 u127 127),Z1799,Z1799⟩,⟨(R u117 Z2745 117),Z6070,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3795,Z6975,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R Z7032 u46 46),(R u65 Z21 65)⟩,⟨Z897,(R Z4701 u126 126),Z897,Z897⟩,⟨(R u68 Z1853 68),(R Z5302 u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2805 u120 120) u126 126),(R Z6158 u47 47),(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4113 u126 126),Z7175,(R u1 Z182 1)⟩,⟨(R Z1100 u30 30),(R (R Z4822 u78 78) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2050,(R (R Z5474 u91 91) u112 112),Z2050,Z2050⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6474,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4270 u90 90) u103 103),Z7365,(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R Z4938 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2264,(R Z5696 u126 126),Z2264,Z2264⟩,⟨Z3445,(R Z6696 u46 46),Z3445,Z3445⟩⟩,⟨⟨Z641,(R (R Z4514 u103 103) u106 106),(R Z7723 u46 46),Z641⟩,⟨(R u96 Z1581 96),(R Z5093 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2623,(R (R Z5841 u112 112) u126 126),Z2623,Z2623⟩,⟨Z3677,Z6869,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3976 u78 78),Z7066,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z964 u91 91),(R (R Z4744 u78 78) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1905 117),(R (R Z5339 u90 90) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2878,(R Z6222 u47 47),Z2878,Z2878⟩⟩,⟨⟨Z250,(R Z4146 u103 103),(R Z7223 u46 46),Z250⟩,⟨Z1126,(R (R Z4859 u78 78) u106 106),Z1126,Z1126⟩,⟨(R u121 Z2121 121),(R (R Z5502 u91 91) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6534 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4300 u90 90) u120 120),(R Z7525 u30 30),(R (R Z490 u90 90) u106 106)⟩,⟨Z1349,(R (R Z4962 u91 91) u120 120),Z1349,Z1349⟩,⟨Z2330,(R (R (R Z5737 u103 103) u112 112) u127 127),Z2330,Z2330⟩,⟨Z3496,Z6739,Z3496,Z3496⟩⟩,⟨⟨(R u16 Z708 16),(R (R Z4581 u106 106) u126 126),(R (R Z7760 u30 30) u47 47),(R u16 Z708 16)⟩,⟨(R u65 Z1689 65),(R Z5164 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2678,Z5954,Z2678,Z2678⟩,⟨Z3726,Z6905,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4014 u78 78),(R Z7118 u30 30),(R u4 Z145 4)⟩,⟨(R u68 Z999 68),(R (R Z4780 u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1959,(R (R Z5383 u90 90) u112 112),Z1959,Z1959⟩,⟨(R u57 Z2929 57),(R Z6284 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z306,(R Z4182 u126 126),(R Z7268 u46 46),Z306⟩,⟨Z1155,(R (R Z4879 u78 78) u120 120),Z1155,Z1155⟩,⟨Z2198,(R (R Z5549 u106 106) u126 126),Z2198,Z2198⟩,⟨Z3325,Z6570,Z3325,Z3325⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4343 u91 91) u112 112),(R (R Z7594 u30 30) u47 47),(R Z545 u91 91)⟩,⟨Z1459,(R (R Z5008 u103 103) u120 120),Z1459,Z1459⟩,⟨(R (R Z2450 u112 112) u127 127),(R (R (R Z5772 u106 106) u112 112) u126 126),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3569,Z6773,Z3569,Z3569⟩⟩,⟨⟨(R Z752 u80 80),(R Z4624 u112 112),(R Z7794 u47 47),(R Z752 u80 80)⟩,⟨(R Z1762 u106 106),(R (R Z5204 u90 90) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2729 53),(R Z6014 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3763,(R Z6928 u46 46),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4048 u78 78) u127 127),(R Z7141 u46 46),(R u68 Z163 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1976,(R Z5422 u91 91),Z1976,Z1976⟩,⟨(R u57 Z2951 57),(R Z6409 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4229,Z7323,(R u16 (R u4 Z351 4) 16)⟩,⟨Z1186,(R (R (R Z4900 u78 78) u120 120) u127 127),Z1186,Z1186⟩,⟨Z2232,(R (R Z5583 u120 120) u127 127),Z2232,Z2232⟩,⟨Z3385,(R Z6638 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z587 68),(R Z4380 u103 103),(R Z7657 u47 47),(R u68 Z587 68)⟩,⟨Z1499,Z5042,Z1499,Z1499⟩,⟨Z2576,(R Z5806 u127 127),Z2576,Z2576⟩,⟨Z3609,(R Z6836 u47 47),Z3609,Z3609⟩⟩,⟨⟨(R (R u16 Z784 16) u32 32),(R (R Z4666 u112 112) u126 126),(R Z7834 u47 47),(R (R u16 Z784 16) u32 32)⟩,⟨Z1815,(R (R Z5261 u103 103) u112 112),Z1815,Z1815⟩,⟨(R u117 Z2751 117),(R Z6086 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3801,Z6987,Z3801,Z3801⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30091 ok30091)
