import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s17202 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144016568389992506) (lf 155653) (lf 155653)) (node (lf 11879702697) (lf 140752388227152) (lf 11879702697) (lf 11879702697)) (lf 1071983720075411622) (lf 117656670355500)) (node (node (lf 79174300680324) (lf 9371981942711529554020) (lf 79174300680324) (lf 79174300680324)) (lf 35738356260921) (lf 15906709713) (lf 1144009971319816220)) (node (node (lf 10805780631) (lf 140754334023716) (lf 10805780631) (lf 10805780631)) (lf 121509793849485) (lf 1153061709118554302) (lf 7600896314765679738910)) (node (node (lf 15369314469) (lf 120957017686036) (lf 15369314469) (lf 15369314469)) (lf 12618104419007622332438) (lf 3547567) (lf 1135024762163740716))) (node (node (node (lf 106501) (lf 6443188288) (lf 106501) (lf 106501)) (lf 1531963) (lf 1958125) (lf 139646903238720)) (node (node (lf 7600842263877932630150) (lf 138003608600588) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 15369609413) (lf 958515) (lf 138546787123228)) (node (node (lf 102264984453258) (lf 1130507972691607612) (lf 102264984453258) (lf 102264984453258)) (lf 114912858300559) (lf 3293449) (lf 1144001175226941470)) (node (node (lf 7046832169) (lf 855771900465889306) (lf 7046832169) (lf 7046832169)) (lf 1549287205854838808) (lf 3342681) (lf 837765194242801710))) (node (node (node (lf 204817) (lf 112156629221452) (lf 204817) (lf 204817)) (lf 68723839311931) (lf 8389501029) (lf 1144052852273938439)) (node (node (lf 14027071633) (lf 124809469132820) (lf 14027071633) (lf 14027071633)) (lf 7047028807) (lf 17181769944) (lf 1035945568885194780)) (node (node (lf 105014166282395) (lf 124809469624400) (lf 105014166282395) (lf 105014166282395)) (lf 53331750412365) (lf 3326229) (lf 1026907583170691102)) (node (node (lf 12550758539) (lf 140750106132540) (lf 12550758539) (lf 12550758539)) (lf 140202699514015) (lf 3391851) (lf 1144009971320176686))) (node (node (node (lf 1812062219) (lf 117654187360342) (lf 1812062219) (lf 1812062219)) (lf 69823350956063) (lf 8523735087) (lf 117653515894812)) (node (node (lf 1253525) (lf 124807321747518) (lf 1253525) (lf 1253525)) (lf 5302231115) (lf 1711436586065756220) (lf 1144052852273938460)) (node (node (lf 8191210140627843104918) (lf 120957017620492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14564352197) (lf 3178801) (lf 102261024309292)) (node (node (lf 105015240155303) (lf 120958896013368) (lf 105015240155303) (lf 105015240155303)) (lf 57731139018789) (lf 3359103) (lf 918836585008037946)))) (node (node (node (node (lf 155659) (lf 9298194943326812946490) (lf 155659) (lf 155659)) (lf 12684927125) (lf 1908967) (lf 125351036813319)) (node (node (lf 1171471) (lf 1022398488668962828) (lf 1171471) (lf 1171471)) (lf 1441187619047702576) (lf 17248886961) (lf 963872580610506780)) (node (node (lf 1269787) (lf 1022431475763118118) (lf 1269787) (lf 1269787)) (lf 130306155323533) (lf 17249067261) (lf 8412553054010376405022)) (node (node (lf 15503532199) (lf 122060555845652) (lf 15503532199) (lf 15503532199)) (lf 122610110881943) (lf 3260743) (lf 139646433181740))) (node (node (node (lf 1155205) (lf 139646433230912) (lf 1155205) (lf 1155205)) (lf 94905178115550791936065562) (lf 1941675) (lf 1135019265209892940)) (node (node (lf 3288473615) (lf 1022398488803180558) (lf 3288473615) (lf 3288473615)) (lf 98530627489893313900199942) (lf 811091) (lf 1135019264605519900)) (node (node (lf 33537050976269) (lf 140754334220348) (lf 33537050976269) (lf 33537050976269)) (lf 122609439695047) (lf 3244301) (lf 9298077834343338311710)) (node (node (lf 15637749927) (lf 1153024869035114522) (lf 15637749927) (lf 15637749927)) (lf 1777865) (lf 3473755) (lf 9297996778346138517550))) (node (node (node (lf 1253511) (lf 9371972922318135263308) (lf 1253511) (lf 1253511)) (lf 35738221912093) (lf 8389500973) (lf 86865713807388)) (node (node (lf 1812111379) (lf 124809334931478) (lf 1812111379) (lf 1812111379)) (lf 7047094345) (lf 2056315) (lf 126450683035676)) (node (node (lf 122606352326807) (lf 124809335472216) (lf 122606352326807) (lf 122606352326807)) (lf 14027448465) (lf 3277079) (lf 1026907583170740254)) (node (node (lf 90673421238059478307651596) (lf 120959433703492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 139652943691934) (lf 3482023) (lf 9371972905825460846638))) (node (node (node (lf 13624254603) (lf 1144031961552781398) (lf 13624254603) (lf 13624254603)) (lf 69823216607263) (lf 1958095) (lf 138546786959388)) (node (node (lf 10256777027746147745798) (lf 124809066578008) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 6107521035) (lf 139104127525053) (lf 86867458752542)) (node (node (lf 88521290481808) (lf 1153024868095590412) (lf 88521290481808) (lf 88521290481808)) (lf 14832836805) (lf 3277113) (lf 1144016568389681196)) (node (node (lf 105015105872015) (lf 1153025970828460092) (lf 105015105872015) (lf 105015105872015)) (lf 128108474179749) (lf 3473791) (lf 9371864826031473524794)))) (node (node (node (node (lf 1138821) (lf 112156629106752) (lf 1138821) (lf 1138821)) (lf 1343636) (lf 1908905) (lf 139646903238700)) (node (node (lf 81605370723237347941498886) (lf 1022408384273760268) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 13624729795) (lf 1153052362330144944) (lf 1035930175722176540)) (node (node (lf 50031738740763) (lf 1022431476434206768) (lf 50031738740763) (lf 50031738740763)) (lf 8707800064226900869260) (lf 3416479) (lf 918821190502973470)) (node (node (lf 8486285992611741450374) (lf 999895884366217238) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 122609976533143) (lf 3359055) (lf 1035953265466703916))) (node (node (node (lf 122887) (lf 1144040757645852736) (lf 122887) (lf 122887)) (lf 103916399583387) (lf 1958059) (lf 1135024762768031830)) (node (node (lf 9731956877) (lf 1022431474152505358) (lf 9731956877) (lf 9731956877)) (lf 7896134315035445444742) (lf 2056403) (lf 113256140750876)) (node (node (lf 17044242358287) (lf 124809469526084) (lf 17044242358287) (lf 17044242358287)) (lf 131405532684431) (lf 3244303) (lf 927828391100006430)) (node (node (lf 1400875) (lf 120958091526192) (lf 1400875) (lf 1400875)) (lf 1558312547386998810) (lf 3375457) (lf 1144009971319963694))) (node (node (node (lf 1384593) (lf 8486466157483194499150) (lf 1384593) (lf 1384593)) (lf 16980091067) (lf 1941709) (lf 86867861291036)) (node (node (lf 10403111059) (lf 1130507970409906202) (lf 10403111059) (lf 10403111059)) (lf 14564270279) (lf 1007675) (lf 126450683084828)) (node (node (lf 122606218076311) (lf 17181728988) (lf 122606218076311) (lf 122606218076311)) (lf 1728595) (lf 3522845) (lf 9298194927933650157598)) (node (node (lf 26941189316623) (lf 17181671584) (lf 26941189316623) (lf 26941189316623)) (lf 23623114832) (lf 3219847) (lf 102260621705274))) (node (node (node (lf 11476885643) (lf 126450683084890) (lf 11476885643) (lf 11476885643)) (lf 105015911243935) (lf 16040911023) (lf 918829986595848220)) (node (node (lf 7895918115861830975622) (lf 16846143648) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 13893198019) (lf 2089087) (lf 1144001175226777630)) (node (node (lf 88521290481808) (lf 999881590177972238) (lf 88521290481808) (lf 88521290481808)) (lf 120960776290500) (lf 3473723) (lf 138546787123244)) (node (node (lf 8781505959233624260750) (lf 1153040264479834172) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 57731273252903) (lf 9060483100) (lf 963872581281824826)))) (node (node (node (node (lf 1597579) (lf 1135020364117164096) (lf 1597579) (lf 1597579)) (lf 1360022) (lf 909387) (lf 1035930177802911802)) (node (node (lf 113811198713999) (lf 1022425976460066828) (lf 113811198713999) (lf 113811198713999)) (lf 11953832472922519257092) (lf 1153051262549885104) (lf 6040322076)) (node (node (lf 837756402512576650) (lf 140752723509296) (lf 837756402512576650) (lf 837756402512576650)) (lf 44535523106831) (lf 3178761) (lf 86867861569566)) (node (node (lf 3288670245) (lf 999913476552523798) (lf 3288670245) (lf 3288670245)) (lf 999917878962077846) (lf 3342673) (lf 837765192497971246))) (node (node (node (lf 1171591) (lf 8412679180088710447180) (lf 1171591) (lf 1171591)) (lf 1126004372998013082) (lf 2056363) (lf 1144039658738401380)) (node (node (lf 10805715085) (lf 124805308383252) (lf 10805715085) (lf 10805715085)) (lf 8486466157489704943750) (lf 8523800679) (lf 1144027563506122780)) (node (node (lf 1288063580369010710) (lf 124809469542470) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 8781650092566125297806) (lf 3178773) (lf 963857188119035934)) (node (node (lf 11745452195) (lf 14899478584) (lf 11745452195) (lf 11745452195)) (lf 16913244364) (lf 3514795) (lf 963865984212058158))) (node (node (node (lf 1646761) (lf 1135020364117311566) (lf 1646761) (lf 1646761)) (lf 35738356244511) (lf 8523735143) (lf 95660598984732)) (node (node (lf 1220629) (lf 124806382223408) (lf 1220629) (lf 1220629)) (lf 15638012101) (lf 2072701) (lf 1135032458745249820)) (node (node (lf 122606218043535) (lf 17181925598) (lf 122606218043535) (lf 122606218043535)) (lf 1728659) (lf 3375405) (lf 95663954444332)) (node (node (lf 91277957943850287122169870) (lf 1153024869840420902) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1876195) (lf 3441021) (lf 1135009369000771642))) (node (node (node (lf 42334217805837) (lf 1144039658134208608) (lf 42334217805837) (lf 42334217805837)) (lf 17114325167) (lf 16040927409) (lf 95663954444316)) (node (node (lf 3825410069) (lf 1022413883442593828) (lf 3825410069) (lf 3825410069)) (lf 44535388872717) (lf 1720444884832075838) (lf 9297942726354516951070)) (node (node (lf 11476983971) (lf 6936768483318561112078) (lf 11476983971) (lf 11476983971)) (lf 1761367) (lf 3375425) (lf 1026932871938015276)) (node (node (lf 35737416605713) (lf 1153049060572987452) (lf 35737416605713) (lf 35737416605713)) (lf 128108608413863) (lf 1134993976442454046) (lf 1135009369000984634))))) (node (node (node (node (node (lf 548869) (lf 8486529196882861523002) (lf 548869) (lf 548869)) (lf 11879702673) (lf 1908841) (lf 6040158213)) (node (node (lf 918813498284261508) (lf 9372081021903331885156) (lf 918813498284261508) (lf 918813498284261508)) (lf 35738356228145) (lf 15906709681) (lf 102258876825628)) (node (node (lf 14563877015) (lf 1022413883576811558) (lf 14563877015) (lf 14563877015)) (lf 121510062301381) (lf 1153061709118423230) (lf 7896044219945569435678)) (node (node (lf 1026913085091496068) (lf 122056529313812) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 122610110882003) (lf 3227973) (lf 6443188268))) (node (node (node (lf 172037) (lf 138546787336256) (lf 172037) (lf 172037)) (lf 94905178124558541550665770) (lf 1941731) (lf 963882479503720524)) (node (node (lf 7600842271574581174406) (lf 1044959917515800588) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 8412634141899923931268) (lf 974931) (lf 139646432968732)) (node (node (lf 15944730714125) (lf 138003474776124) (lf 15944730714125) (lf 15944730714125)) (lf 122609573945543) (lf 3326217) (lf 7896125284738862252062)) (node (node (lf 7046897705) (lf 120957017735194) (lf 7046897705) (lf 7046897705)) (lf 1549291054346862616) (lf 3359067) (lf 837765194645454894))) (node (node (node (lf 598057) (lf 1144026463994593356) (lf 598057) (lf 598057)) (lf 33539064438813) (lf 7315693645) (lf 86864371630108)) (node (node (lf 14027202705) (lf 138003608666132) (lf 14027202705) (lf 14027202705)) (lf 5436416069) (lf 2097384) (lf 1135024762163740700)) (node (node (lf 122606352326811) (lf 138003609157712) (lf 122606352326811) (lf 122606352326811)) (lf 12396576851988690042896) (lf 3162391) (lf 1035914782559649822)) (node (node (lf 26941055082509) (lf 120959031050302) (lf 26941055082509) (lf 26941055082509)) (lf 139652943757518) (lf 3441003) (lf 1035923578652721198))) (node (node (node (lf 9597722763) (lf 1144031961552732246) (lf 9597722763) (lf 9597722763)) (lf 34638576082975) (lf 7449731119) (lf 6040158236)) (node (node (lf 1237015) (lf 124807724400708) (lf 1237015) (lf 1237015)) (lf 6107537483) (lf 1711436586065690684) (lf 837756396002181150)) (node (node (lf 8191210140627843104910) (lf 122056529248268) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14564352149) (lf 3244337) (lf 1026922976333217836)) (node (node (lf 97318524477583) (lf 140750105313336) (lf 97318524477583) (lf 97318524477583)) (lf 107598678076773038304280644) (lf 3383707) (lf 8412634134196832010298)))) (node (node (node (node (lf 548875) (lf 9371981919621785370682) (lf 548875) (lf 548875)) (lf 12617810068) (lf 15638257833) (lf 125353386082348)) (node (node (lf 43433863667727) (lf 1022399588180606988) (lf 43433863667727) (lf 43433863667727)) (lf 1597507) (lf 15638077617) (lf 102260621656092)) (node (node (lf 32437673631771) (lf 1022435873809694758) (lf 32437673631771) (lf 32437673631771)) (lf 121509793800333) (lf 2105599) (lf 8486340030305348829214)) (node (node (lf 11745419427) (lf 120957017702422) (lf 11745419427) (lf 11745419427)) (lf 119311441649815) (lf 3342663) (lf 125351037239340))) (node (node (node (lf 1220741) (lf 1135032458745249856) (lf 1220741) (lf 1220741)) (lf 94905178124557991190806554) (lf 1958115) (lf 1144026464464650316)) (node (node (lf 5435957263) (lf 1022399588314824718) (lf 5435957263) (lf 5435957263)) (lf 118211393167559) (lf 811059) (lf 1144026463994478620)) (node (node (lf 1279055281468424212) (lf 1022431477373730878) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 113813078204559) (lf 3260685) (lf 9371864810638310735902)) (node (node (lf 11879653541) (lf 990896381961420826) (lf 11879653541) (lf 11879653541)) (lf 1777817) (lf 3490139) (lf 9371783754641110941742))) (node (node (node (lf 1187973) (lf 963883575995449422) (lf 1187973) (lf 1187973)) (lf 68723839311917) (lf 7315497005) (lf 918821190502694940)) (node (node (lf 1812127763) (lf 124809469149206) (lf 1812127763) (lf 1812127763)) (lf 7047159881) (lf 1024123) (lf 138546787336220)) (node (node (lf 105014166282383) (lf 124809469689944) (lf 105014166282383) (lf 105014166282383)) (lf 14027432137) (lf 3293463) (lf 1134993975838244894)) (node (node (lf 90673421238057828838834188) (lf 120960239009872) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1144036915261587614) (lf 3252619) (lf 9298194936729743179822))) (node (node (node (lf 10403045515) (lf 9371972927815693402198) (lf 10403045515) (lf 10403045515)) (lf 12819325103) (lf 1958063) (lf 139646432804892)) (node (node (lf 10671562903) (lf 15235514528) (lf 10671562903) (lf 10671562903)) (lf 13893214411) (lf 1153060609606910172) (lf 86867861405726)) (node (node (lf 88521290481808) (lf 990896381021896716) (lf 88521290481808) (lf 88521290481808)) (lf 14832836757) (lf 3309881) (lf 6040322092)) (node (node (lf 131403384938639) (lf 1153029269363392572) (lf 131403384938639) (lf 131403384938639)) (lf 1062977070778040516) (lf 3506559) (lf 7896134307331279798330)))) (node (node (node (node (lf 1138823) (lf 963883575726948416) (lf 1138823) (lf 1138823)) (lf 12819161239) (lf 909421) (lf 1135002772535476270)) (node (node (lf 81605370723245044590043142) (lf 1022413881831981068) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (lf 14161600707) (lf 1071986469257216176) (lf 1135009369000722460)) (node (node (lf 50031738707987) (lf 1022435874480783408) (lf 50031738707987) (lf 50031738707987)) (lf 8707854109071898132620) (lf 3514795) (lf 927828389891932190)) (node (node (lf 1384489) (lf 1153024868766679062) (lf 1384489) (lf 1384489)) (lf 999917878962176198) (lf 3408207) (lf 1135032458745249836))) (node (node (node (lf 188423) (lf 1144052852273938496) (lf 188423) (lf 188423)) (lf 1126004373065261226) (lf 1859787) (lf 138547391594586)) (node (node (lf 10805715087) (lf 124809334865934) (lf 10805715087) (lf 10805715087)) (lf 8486430125394151096454) (lf 1859795) (lf 1026933971449659420)) (node (node (lf 34636696870935) (lf 140754334285892) (lf 34636696870935) (lf 34636696870935)) (lf 8781650092566125297862) (lf 3260687) (lf 9298086841542593069086)) (node (node (lf 3154485291) (lf 122057603153968) (lf 3154485291) (lf 3154485291)) (lf 12765696388194831515674) (lf 3408225) (lf 7896125293534955274286))) (node (node (node (lf 1646737) (lf 9298122896727891165262) (lf 1646737) (lf 1646737)) (lf 16912982202) (lf 15906676941) (lf 1035914782559158300)) (node (node (lf 14161207443) (lf 138003608715290) (lf 14161207443) (lf 14161207443)) (lf 15638012103) (lf 2072827) (lf 138546787385372)) (node (node (lf 122606218076303) (lf 138004280361064) (lf 122606218076303) (lf 122606218076303)) (lf 6107619411) (lf 3490079) (lf 9371981904228622581790)) (node (node (lf 34637904994319) (lf 17181687968) (lf 34637904994319) (lf 34637904994319)) (lf 193520556769360) (lf 3375485) (lf 102261024358458))) (node (node (node (lf 13624369291) (lf 138546787385434) (lf 13624369291) (lf 13624369291)) (lf 140200551866543) (lf 17114718415) (lf 927837185984806940)) (node (node (lf 1677910037) (lf 127558583844968) (lf 1677910037) (lf 1677910037)) (lf 13893197963) (lf 1720444884832141422) (lf 6862972508620426952734)) (node (node (lf 10805772432) (lf 936836692953399310) (lf 10805772432) (lf 10805772432)) (lf 120960776290452) (lf 3506491) (lf 139646432968748)) (node (node (lf 1450033) (lf 122060556173372) (lf 1450033) (lf 1450033)) (lf 108203214782563847118798918) (lf 138546786828293) (lf 8486466146488078221370)))) (node (node (node (node (lf 1335443) (lf 117653784674368) (lf 1335443) (lf 1335443)) (lf 12752044182) (lf 909355) (lf 1035930177937129530)) (node (node (lf 113811198828687) (lf 1022431474018287628) (lf 113811198828687) (lf 113811198828687)) (lf 125907840311491) (lf 974965) (lf 6442975260)) (node (node (lf 86871821664394) (lf 140754334122032) (lf 86871821664394) (lf 86871821664394)) (lf 12322920481182758551622) (lf 3211529) (lf 1026907583170478110)) (node (node (lf 3825541157) (lf 122060555862038) (lf 3825541157) (lf 3825541157)) (lf 999917328870719638) (lf 3424599) (lf 7527109347266800336942))) (node (node (node (lf 1237127) (lf 8486466156383682871372) (lf 1237127) (lf 1237127)) (lf 1548349) (lf 1663147) (lf 1135033558861054054)) (node (node (lf 11879456909) (lf 1022424877485293588) (lf 11879456909) (lf 11879456909)) (lf 4899528773) (lf 8523800663) (lf 117653784674332)) (node (node (lf 1288063580368977934) (lf 138003609075782) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 8781650092566125265038) (lf 3195157) (lf 9298122870339612098590)) (node (node (lf 12550791339) (lf 855787294031331388) (lf 12550791339) (lf 12550791339)) (lf 140202699579599) (lf 3424613) (lf 9298122879135705120814))) (node (node (node (lf 7379454317793767374980) (lf 1144027563506270286) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 69823350956091) (lf 7449927759) (lf 102258474057756)) (node (node (lf 10182728842672787832836) (lf 15235022904) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 14564335817) (lf 68727329366077) (lf 1144039658134208540)) (node (node (lf 122608365592727) (lf 720654015100207116) (lf 122608365592727) (lf 122608365592727)) (lf 14430134467) (lf 3457325) (lf 1026916379263352876)) (node (node (lf 91277957943849737030778894) (lf 990895283926171696) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1892579) (lf 3473789) (lf 1144016568389730362))) (node (node (node (lf 81000833945388945089052676) (lf 1135033558256894048) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 17114325151) (lf 17248936113) (lf 1026916379263352860)) (node (node (lf 5972893717) (lf 124805576065060) (lf 5972893717) (lf 5972893717)) (lf 12249124497688531386380) (lf 14093884496544902529086) (lf 9371729702649489375262)) (node (node (lf 1351717) (lf 990895281644470286) (lf 1351717) (lf 1351717)) (lf 48934106488855) (lf 3408193) (lf 1026933971449659436)) (node (node (lf 11215908654132681343016) (lf 140752388079678) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 131407143297191) (lf 112159112134700) (lf 1144016568389943354))))) (node (node (node (node (node (lf 90119) (lf 9298185936127558189114) (lf 90119) (lf 90119)) (lf 97318457376912) (lf 57731273498697) (lf 8926216236)) (node (node (lf 112159649513604) (lf 9372081023002843512934) (lf 112159649513604) (lf 112159649513604)) (lf 35738222010417) (lf 15906513073) (lf 918836583665713180)) (node (node (lf 10805780629) (lf 124805710282790) (lf 10805780629) (lf 10805780629)) (lf 114912724033677) (lf 1148555359906676926) (lf 837756398149779486)) (node (node (lf 1368103) (lf 140748226986004) (lf 1368103) (lf 1368103)) (lf 119311441748119) (lf 3342661) (lf 125351037190188))) (node (node (node (lf 303109) (lf 139646433181760) (lf 303109) (lf 303109)) (lf 94905178124558541550665754) (lf 2056429) (lf 1026932871938015239)) (node (node (lf 1187857) (lf 140752723214348) (lf 1187857) (lf 1187857)) (lf 1630279) (lf 974899) (lf 963882476215304220)) (node (node (lf 33537051025429) (lf 138003608993852) (lf 33537051025429) (lf 33537051025429)) (lf 114912858267791) (lf 3178765) (lf 918821191442595870)) (node (node (lf 11342766245) (lf 122056529362970) (lf 11342766245) (lf 11342766245)) (lf 1777879) (lf 3391835) (lf 8412553062806469427246))) (node (node (node (lf 79791760605869320014184452) (lf 1135019264605683788) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 68723570860077) (lf 7315693613) (lf 783713199668314140)) (node (node (lf 1204243) (lf 124805308399638) (lf 1204243) (lf 1204243)) (lf 5973286981) (lf 2097368) (lf 1144031961552699420)) (node (node (lf 88521357582479) (lf 1044959922079203408) (lf 88521357582479) (lf 88521357582479)) (lf 14027448525) (lf 3211543) (lf 1134993975838195742)) (node (node (lf 33538393350157) (lf 122058542678078) (lf 33538393350157) (lf 33538393350157)) (lf 122609909481630) (lf 3457387) (lf 1135002771931267118))) (node (node (node (lf 10403029131) (lf 1035945568885276758) (lf 10403029131) (lf 10403029131)) (lf 69823216705583) (lf 1958119) (lf 6442811420)) (node (node (lf 10256524826167014998022) (lf 124807858618438) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 6107553867) (lf 14020088513050675347516) (lf 86865713922078)) (node (node (lf 8191210140627843072142) (lf 140748226920460) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 14832787605) (lf 3309873) (lf 1035930175722176556)) (node (node (lf 131403519221903) (lf 17181687864) (lf 131403519221903) (lf 131403519221903)) (lf 107598678076773038304280612) (lf 3408255) (lf 8486421110491804434490)))) (node (node (node (node (lf 548883) (lf 9372080998813587701818) (lf 548883) (lf 548883)) (lf 1540260) (lf 1908965) (lf 126452763508780)) (node (node (lf 81604190059559036492267526) (lf 1022401787203895308) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 4765294659) (lf 17248690353) (lf 102261024309276)) (node (node (lf 50029859676187) (lf 124806381371440) (lf 50029859676187) (lf 50029859676187)) (lf 130306960629901) (lf 2105597) (lf 9297996769550045495326)) (node (node (lf 15503515811) (lf 999889287296352278) (lf 15503515811) (lf 15503515811)) (lf 122609976631495) (lf 3375437) (lf 138546787385388))) (node (node (node (lf 1351813) (lf 1144039658134208576) (lf 1351813) (lf 1351813)) (lf 105016045559979) (lf 2056431) (lf 963883579015348302)) (node (node (lf 5435957261) (lf 1022401787338113038) (lf 5435957261) (lf 5435957261)) (lf 127007486173379) (lf 679987) (lf 963883575726948380)) (node (node (lf 1279055281468424204) (lf 124809469476926) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 131406606491847) (lf 3162383) (lf 7896134291938117009438)) (node (node (lf 15637749925) (lf 122060555894810) (lf 15637749925) (lf 15637749925)) (lf 1558312547387064394) (lf 3539291) (lf 95663954591790))) (node (node (node (lf 1253509) (lf 963883576398102606) (lf 1253509) (lf 1253509)) (lf 68723839311901) (lf 1941733) (lf 963857187447488540)) (node (node (lf 10134659219) (lf 138003608682518) (lf 10134659219) (lf 10134659219)) (lf 13490512069) (lf 1040507) (lf 139646433181724)) (node (node (lf 122606352326799) (lf 138003609223256) (lf 122606352326799) (lf 122606352326799)) (lf 14027432081) (lf 3375389) (lf 1144001175227203614)) (node (node (lf 1433647) (lf 120960775880792) (lf 1433647) (lf 1433647)) (lf 193520556769360) (lf 3449251) (lf 918836583665762362))) (node (node (node (lf 11476787339) (lf 9298194958719975735382) (lf 11476787339) (lf 11476787339)) (lf 12819325087) (lf 17114718439) (lf 837765192095219740)) (node (node (lf 10671546515) (lf 16846127264) (lf 10671546515) (lf 10671546515)) (lf 13758980291) (lf 1153060609606910140) (lf 1026907583170314270)) (node (node (lf 10805821592) (lf 122060555780108) (lf 10805821592) (lf 10805821592)) (lf 14564237461) (lf 3359035) (lf 6442975276)) (node (node (lf 8781442908838841073806) (lf 1153030368875036732) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1062977070778040484) (lf 3539327) (lf 927843784262795322)))) (node (node (node (node (lf 1204363) (lf 113255738097728) (lf 1204363) (lf 1204363)) (lf 1556646) (lf 893003) (lf 918836587491065914)) (node (node (lf 81605370723245044522893318) (lf 124803965452300) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 14161633475) (lf 1153052362329948336) (lf 1144016568389681180)) (node (node (lf 102815008776339) (lf 124809469362224) (lf 102815008776339) (lf 102815008776339)) (lf 8707854107422429315212) (lf 3547567) (lf 963857187447767070)) (node (node (lf 3288670247) (lf 999906879482658838) (lf 3288670247) (lf 3288670247)) (lf 999917878962176150) (lf 3457359) (lf 1144039658134208556))) (node (node (node (lf 319495) (lf 963882476483821644) (lf 319495) (lf 319495)) (lf 1126004373065261210) (lf 1859755) (lf 138547525812320)) (node (node (lf 11879456911) (lf 124809469083662) (lf 11879456911) (lf 11879456911)) (lf 8486466154191170060422) (lf 16779067602) (lf 1035941170838618140)) (node (node (lf 34636696870927) (lf 1022431477910601798) (lf 34636696870927) (lf 34636696870927)) (lf 8191291231262545068174) (lf 3293455) (lf 9371873817837565493278)) (node (node (lf 3959791659) (lf 140749300826160) (lf 3959791659) (lf 3959791659)) (lf 12765696388194831515674) (lf 3440993) (lf 918829987938271278))) (node (node (node (lf 1384601) (lf 113256140849230) (lf 1384601) (lf 1384601)) (lf 1564735) (lf 16980484301) (lf 1134993975837704220)) (node (node (lf 14161240211) (lf 124805576917028) (lf 14161240211) (lf 14161240211)) (lf 14027399365) (lf 2089211) (lf 139646433230876)) (node (node (lf 122608365592731) (lf 17181687907) (lf 122608365592731) (lf 122608365592731)) (lf 1761491) (lf 3522847) (lf 9372080983420424912926)) (node (node (lf 34637770711055) (lf 1153024869706203172) (lf 34637770711055) (lf 34637770711055)) (lf 827491) (lf 3391869) (lf 1026922976333267002))) (node (node (node (lf 7453250302387237781643) (lf 139646433230938) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 140200551866527) (lf 17114718383) (lf 963865983540641820)) (node (node (lf 3825410071) (lf 17181728928) (lf 3825410071) (lf 3825410071)) (lf 1679437) (lf 14093884496544902529086) (lf 783713200876404766)) (node (node (lf 2617548835) (lf 120957017636878) (lf 2617548835) (lf 2617548835)) (lf 118761350267028) (lf 3522875) (lf 963882476215304236)) (node (node (lf 26941189365801) (lf 140752253845564) (lf 26941189365801) (lf 26941189365801)) (lf 108203214782563847118798886) (lf 138546786828295) (lf 102261024571450)))) (node (node (node (node (lf 1597603) (lf 117654187327552) (lf 1597603) (lf 1597603)) (lf 171528109367336) (lf 614443) (lf 1135009369605242938)) (node (node (lf 6420178585566483398790) (lf 1022435872064864268) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15369543875) (lf 958563) (lf 125351036977180)) (node (node (lf 102265185853586) (lf 124808529051704) (lf 102265185853586) (lf 102265185853586)) (lf 12322920481182758551566) (lf 3227913) (lf 1035914782559436830)) (node (node (lf 7046766629) (lf 1044957169407819798) (lf 7046766629) (lf 7046766629)) (lf 1777753) (lf 3211609) (lf 7600896323561772761134))) (node (node (node (lf 1368199) (lf 9298122895628379537484) (lf 1368199) (lf 1368199)) (lf 35738222026797) (lf 9224444023323630321834) (lf 1144052852273938437)) (node (node (lf 14026940557) (lf 1022425976996937748) (lf 14026940557) (lf 14026940557)) (lf 5436416071) (lf 7986798679) (lf 117654187327516)) (node (node (lf 88521357615255) (lf 1044959921408114758) (lf 88521357615255) (lf 88521357615255)) (lf 8781650092016033906830) (lf 3227925) (lf 9371909846634584522782)) (node (node (lf 11745452171) (lf 120958896832572) (lf 11745452171) (lf 11745452171)) (lf 122609976598687) (lf 3408231) (lf 95663954804782))) (node (node (node (lf 1006739467) (lf 9371972923417646891086) (lf 1006739467) (lf 1006739467)) (lf 35738356146207) (lf 7449927727) (lf 4295327772)) (node (node (lf 1243006692703223812) (lf 124807187529788) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 15638143177) (lf 1711436586065756268) (lf 1135033558256893980)) (node (node (lf 122608365592719) (lf 999881590043754508) (lf 122608365592719) (lf 122608365592719)) (lf 14430134419) (lf 3440943) (lf 1144009971319816236)) (node (node (lf 97318524510375) (lf 1153024870511509552) (lf 97318524510375) (lf 97318524510375)) (lf 1859779) (lf 3506557) (lf 7896125300132025040954))) (node (node (node (lf 81000834017446539126980612) (lf 1144040757645852768) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 140200551768223) (lf 16040730801) (lf 1035923578652311580)) (node (node (lf 5973155865) (lf 1022435873675477028) (lf 5973155865) (lf 5973155865)) (lf 12249124496039062568972) (lf 141304358756543) (lf 837756396404949022)) (node (node (lf 55528357437477) (lf 1153024868229808142) (lf 55528357437477) (lf 55528357437477)) (lf 12618104419557713788998) (lf 3506497) (lf 117654187327532)) (node (node (lf 11215908654132681342992) (lf 122060556255302) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1071984270166999238) (lf 112155286667271) (lf 1035930175722487866))))) (node (node (node (node (node (lf 548871) (lf 9371972912422530613306) (lf 548871) (lf 548871)) (lf 3959840803) (lf 57731273498665) (lf 6040158215)) (node (node (lf 112159850864772) (lf 1022395190134030348) (lf 112159850864772) (lf 112159850864772)) (lf 1441187619047702584) (lf 17248886993) (lf 927843783054671900)) (node (node (lf 14563942553) (lf 1022425978204897318) (lf 14563942553) (lf 14563942553)) (lf 121510062301325) (lf 17249067261) (lf 837756398552432670)) (node (node (lf 10846892702916925472774) (lf 1153024868632461332) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 122610110881991) (lf 3211591) (lf 138546787336236))) (node (node (node (lf 565253) (lf 138546787385408) (lf 565253) (lf 565253)) (lf 94905178124558541550600218) (lf 1941707) (lf 1035940073407561804)) (node (node (lf 1140973581) (lf 140754333827084) (lf 1140973581) (lf 1140973581)) (lf 56630687948871) (lf 1007667) (lf 112156629106716)) (node (node (lf 33537051025421) (lf 140752723607612) (lf 33537051025421) (lf 33537051025421)) (lf 122609573945487) (lf 3195149) (lf 918821191845249054)) (node (node (lf 11879653543) (lf 140748227035162) (lf 11879653543) (lf 11879653543)) (lf 14564384921) (lf 3440987) (lf 8486340039101441851438))) (node (node (node (lf 1187975) (lf 1144026463994642508) (lf 1187975) (lf 1187975)) (lf 68723570860061) (lf 8389501005) (lf 837756396002066460)) (node (node (lf 1543675923) (lf 1022431474689376278) (lf 1543675923) (lf 1543675923)) (lf 5973352521) (lf 1900760) (lf 6443188252)) (node (node (lf 105014166282391) (lf 140754334384208) (lf 105014166282391) (lf 105014166282391)) (lf 14027448521) (lf 3227927) (lf 1144001175227154462)) (node (node (lf 90673421238059478307651620) (lf 140750240350270) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 139652943757470) (lf 3285391) (lf 1144009971320225838))) (node (node (node (lf 11476770955) (lf 1135024762163822678) (lf 11476770955) (lf 11476770955)) (lf 69823216705567) (lf 2089199) (lf 125351036813340)) (node (node (lf 84023517438318590189256710) (lf 124808529707088) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 6107521091) (lf 141304224522429) (lf 963857187447603230)) (node (node (lf 8191210140077751713934) (lf 990895281510252556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 14161584277) (lf 3227961) (lf 1135009369000722476)) (node (node (lf 96218744414351) (lf 990896384243122236) (lf 96218744414351) (lf 96218744414351)) (lf 130307766132901) (lf 3441023) (lf 9298077849736501100602)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963882476215304256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1540244) (lf 1908937) (lf 138547391594540)) (node (node (lf 81605370651179753903570950) (lf 124805308317708) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 13356277955) (lf 1153052362330144976) (lf 1026922976333217820)) (node (node (lf 50031738724379) (lf 1022425978875985968) (lf 50031738724379) (lf 50031738724379)) (lf 8707854109071898132676) (lf 3162371) (lf 9371783745845017919518)) (node (node (lf 15503581351) (lf 999890386807996438) (lf 15503581351) (lf 15503581351)) (lf 118211661586583) (lf 3457357) (lf 139646433230892))) (node (node (node (lf 1613957) (lf 1135033558256894016) (lf 1613957) (lf 1613957)) (lf 105016045559963) (lf 1958091) (lf 1135020364721520718)) (node (node (lf 5436219409) (lf 124805308334094) (lf 5436219409) (lf 5436219409)) (lf 127008023109831) (lf 2056419) (lf 113255738097692)) (node (node (lf 1302559) (lf 138003609010238) (lf 1302559) (lf 1302559)) (lf 122609439662223) (lf 3211535) (lf 927828390697353246)) (node (node (lf 15637815465) (lf 120957286219812) (lf 15637815465) (lf 15637815465)) (lf 1558312547387064346) (lf 3318163) (lf 1135002771931004974))) (node (node (node (lf 1253521) (lf 8412679181188222074958) (lf 1253521) (lf 1253521)) (lf 68723570745373) (lf 2072813) (lf 86867458637852)) (node (node (lf 10403094675) (lf 124805308432410) (lf 10403094675) (lf 10403094675)) (lf 14027399367) (lf 1007707) (lf 125351037239324)) (node (node (lf 122608365609119) (lf 15235530972) (lf 122608365609119) (lf 122608365609119)) (lf 941365585509941392) (lf 3490077) (lf 9371972897029367824414)) (node (node (lf 34637904994343) (lf 14899970208) (lf 34637904994343) (lf 34637904994343)) (lf 23623114840) (lf 3187075) (lf 963872580610555962))) (node (node (node (lf 13624270987) (lf 125351037239386) (lf 13624270987) (lf 13624270987)) (lf 17114325179) (lf 16040911055) (lf 95661806960668)) (node (node (lf 14429708439) (lf 15235530912) (lf 14429708439) (lf 14429708439)) (lf 13758980235) (lf 1139548160517701820) (lf 1134993975837818910)) (node (node (lf 10805821584) (lf 140752387670028) (lf 10805821584) (lf 10805821584)) (lf 14832672917) (lf 3391803) (lf 125351036977196)) (node (node (lf 8781505959783715651726) (lf 1153035866433257532) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1892455) (lf 113258757996572) (lf 8486430117691059191866)))) (node (node (node (node (lf 1335435) (lf 113256140750912) (lf 1335435) (lf 1335435)) (lf 1556630) (lf 892971) (lf 102263641866298)) (node (node (lf 96217938927759) (lf 1022421578413490188) (lf 96217938927759) (lf 96217938927759)) (lf 1613893) (lf 1153052362061512880) (lf 117653516058652)) (node (node (lf 102815008776331) (lf 138003608895536) (lf 102815008776331) (lf 102815008776331)) (lf 1695823) (lf 3383707) (lf 86867458916382)) (node (node (lf 3825541159) (lf 999907978994302998) (lf 3825541159) (lf 3825541159)) (lf 972895731106496662) (lf 3244369) (lf 1144052852273938476))) (node (node (node (lf 581639) (lf 963882476886474828) (lf 581639) (lf 581639)) (lf 1126003273486385306) (lf 2056395) (lf 1144039658604183652)) (node (node (lf 14026940559) (lf 138003608616974) (lf 14026940559) (lf 14026940559)) (lf 8486466157489772093574) (lf 8389566565) (lf 1135020364117164060)) (node (node (lf 34636696838159) (lf 1022435875957178438) (lf 34636696838159) (lf 34636696838159)) (lf 8781587041621250719886) (lf 3326223) (lf 963857187716382750)) (node (node (lf 3959808043) (lf 14765260856) (lf 3959808043) (lf 3959808043)) (lf 16980353229) (lf 3490145) (lf 9298086850338686091310))) (node (node (node (lf 1646745) (lf 1035941170838765646) (lf 1646745) (lf 1646745)) (lf 35738356244527) (lf 1957999) (lf 1144001175226662940)) (node (node (lf 945840594210685075) (lf 124805711134758) (lf 945840594210685075) (lf 945840594210685075)) (lf 14564270277) (lf 2056379) (lf 1035953265466703900)) (node (node (lf 105014031999119) (lf 17181728990) (lf 105014031999119) (lf 105014031999119)) (lf 1728707) (lf 3162407) (lf 837765192095219756)) (node (node (lf 91277957943850287122169894) (lf 6936768496512700645414) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 843875) (lf 3416479) (lf 1035930175722225722))) (node (node (node (lf 1155085) (lf 1144052852273938522) (lf 1155085) (lf 1155085)) (lf 12819226783) (lf 16040714415) (lf 95663551791132)) (node (node (lf 5972893719) (lf 17181925536) (lf 5972893719) (lf 5972893719)) (lf 44535388921869) (lf 1720444884832141374) (lf 783713202621235230)) (node (node (lf 11208532131) (lf 6936723447322287325198) (lf 11208532131) (lf 11208532131)) (lf 120960373522580) (lf 3350935) (lf 112156629106732)) (node (node (lf 35737416622125) (lf 140752388063292) (lf 35737416622125) (lf 35737416622125)) (lf 131407277777095) (lf 1035914784774340638) (lf 1035930175722438714)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135024762163740736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 171527639466008) (lf 109412288176133264657432618) (lf 112159112134720)) (node (node (lf 7600770206283894702214) (lf 124809469067276) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 13758963909) (lf 958547) (lf 126450682822684)) (node (node (lf 102265185853578) (lf 16846143544) (lf 102265185853578) (lf 102265185853578)) (lf 114912858300615) (lf 3260681) (lf 1134993975837982750)) (node (node (lf 3825606697) (lf 846764701211131930) (lf 3825606697) (lf 3825606697)) (lf 53332287348809) (lf 3227993) (lf 7896044228741662457902))) (node (node (node (lf 1630343) (lf 9371909871923351961676) (lf 1630343) (lf 1630343)) (lf 35738222026781) (lf 1941613) (lf 1144052852743716988)) (node (node (lf 11879587985) (lf 1022431474555158548) (lf 11879587985) (lf 11879587985)) (lf 5973286983) (lf 17248887001) (lf 1026938369496236060)) (node (node (lf 88521357615247) (lf 1022435876628267088) (lf 88521357615247) (lf 88521357615247)) (lf 1712209) (lf 3277077) (lf 86867861782558)) (node (node (lf 12550758563) (lf 122058408460348) (lf 12550758563) (lf 12550758563)) (lf 140202699579551) (lf 3424615) (lf 1135002771931217966))) (node (node (node (lf 1812045835) (lf 9298194954321929224270) (lf 1812045835) (lf 1812045835)) (lf 69823350956079) (lf 8523735119) (lf 113254932512796)) (node (node (lf 1220755) (lf 138001327063100) (lf 1220755) (lf 1220755)) (lf 1663051) (lf 14020088513050675347516) (lf 1144040757645852700)) (node (node (lf 7010483411371519295630) (lf 936836692819181580) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 14832836819) (lf 3457327) (lf 102258876825644)) (node (node (lf 97318524510351) (lf 140752387964976) (lf 97318524510351) (lf 97318524510351)) (lf 1859747) (lf 3539325) (lf 918836584605384762))) (node (node (node (lf 112709673787531) (lf 1144052852273938528) (lf 112709673787531) (lf 112709673787531)) (lf 1144019321196232862) (lf 17248919785) (lf 1135002771930857500)) (node (node (lf 10268893333) (lf 124809469263908) (lf 10268893333) (lf 10268893333)) (lf 114912724082829) (lf 1153061709118554334) (lf 7527109338470707314718)) (node (node (lf 15369281699) (lf 140752387686414) (lf 15369281699) (lf 15369281699)) (lf 12618104419557713788950) (lf 3522881) (lf 1026938369496236076)) (node (node (lf 11215908654132681310224) (lf 140752388145222) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1071984270166999206) (lf 113258623778860) (lf 1135009369001033786))))))
set_option maxRecDepth 524288 in
private def p17202 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x130c20184090ace107c221833f09160fcc1a2831c888700a40178437062224cc314441f8886159c014802f0986102431c8437088212dc20f8311005200bc26a84fb126618aa27dc029005e135c49986270c2a096c53e441f8c7211042b38029005a130c402848b07e60d1427d88a7083d13ee014802d09aa229c30844438ace130c20484030c72201426a84c9087210b426b861f067e122c1f98345063a110c480861088871104480841f8bfe29bc302431d87aa18cc31f861d0c76183c31781b50972116422282e50b82175c2c985bd0bca0c741fa84fb011207540c281ed0c250fce245840908060f5426a84c90962135c2fd84430c0218cc31f861d0c76183c17181b50972116420f85c30b8a17342e485bf0b520fcc15282e300960d3c5578aad0c6217e41de83a507251806015802f09aa132425884b706ea0e9448086110c0a183430082e30972284c5574901805200b4453c91b1202070c45345fb8c56189c30a86290bf612e422c824506b1187e2b38029005e10dc1888029005e187c499c94712660be44534ab98062023c13480908a3b172c28e804491ef2ae402246f58dea099437e45d9896e11041ea8211041e05ec11d83e509be16ee2dd85cd0bb1159e40284c3082210b42b3849515822b2c47b41e183c20642565cac30989150e2e785429277135449d45d186320dec3164567898620142b384c48b3b167429dc5d10a7524ee1e1893a8acf2b2c1a483a509aa159a565c41107562b0402d4567878625622b1c5670ac52b2601d803d0435167e2e5859e8a5b173c29645278ba2149a563c15b04312b1607782189587041c05f805a958300ec01e82188c7318e4415c40d09852016216840f091e0b6c2604639900a18e44154abf8182016a402c63909ae2014494824b04821d8a402c63909ae20143c9823d125120ae494882b09ae1f52415c82b048e1a7255ec3ab09892aee0608172957314742e585968c73135c1294575807207c208fc6370c72016a08ec3a50729005608f801502390ed6113857507692ade12689bc956b112412584e28aeb15d42c085ac956702fc0b8459b8b9a166a558c5810ae9178615783fc8adb17842b684f5899a13d42528222955728d42e94a3789a209640888aab044a107451b4aaf86a60eb2556c4d102220ec2555c25914192aa60a1816c954f175c2d94aa5897211642794aa3854e0fca533c5b714cd2a861a28336953f092c539c1f7051117062d285c114e5147e28f80448acf172c2b3456b8b5e15aa54ec35306fd2a6e228848e9533145c2794a978b8a107a54ac46709fd25be03c896e94a3132c25d84f68a2314442ea4517899e17842f285170a22174c2d28a51082a138a549c1090469297e26782e3088e297a548c1bb0879178e2db85dd0b56299a2d1c5e30b45299e26783b1075e106453344f9899a13e2547c05300ae05aa546c2af02dd2a2e22f84f89513132c224824b03ee138c543c289146717542eb857a8b2328cc2c845b7899617842f285170a22174c2d28a868a27144c2db4a1789ae285a543c3b1075e105424f84dc950b070408b8a8384da08e2119c4d7046508d626b826d046929e626b82349423097c5084359889229e4279435786ae0d6400f4a8189ae09bc2824a7f85e60bc400f4a7d899a137452b8a7b899a12e422c84f494f3295c2714a7784f2140253ac3db07be0642507ca0f09e529ce1d684a9083d16ae28985aa94e3111c537c4cd14d61374536c5d30a2e168c2f08a2694d70b9422f84cd0936127c2798a31075929a62eb85a4946328c42d2429580e60a5406a801e94ab29542f34a67894613ca532c3dd07be007a11cc4d70471298e25d84f28b1f17242c74a6186aa0e5a52fc5e50a2216942f085170ba6137424f83ac94bb133427a4a5b813606ec13881ee94b303bc10b4a57949217822aec55d14ab17342df4a53836e075a119c26d0465294626783ad093e1382279c4cd09e5293e1d682fb149b168c2f1858c9497168c524c5e30ba5157e2e4855e8a3f171c28f4a47896a034c10b4a45851e0aca521c0bf02e50e0e1c184b494830f6c1fd843c947f05dc0c14a3d807e0a4417582b08653239415e88e6861f0ae419482b7056a0c8c147830e86530b34167830e85730ca415c4a3b88de0bac21e438d871a12d208cc22f023112ae05c8168810300a404044a78956129c252841f07ea17042eb85bc89cb132c51c83b1044a168c25085170ba6139251cc4cb0ada15cc28b85130ba616ac1d783b1093e10542724a37895a0eca50cca19083a0bf251ac5e30ad928ce2f185b0946314442f24a2f81de059a516c34107a1281e0fb8a069433112c50c4a2b87b20faa514c1f30391289e266845f05ca13cc25183ac944b1334133810b048606d4113457f8bda0a2428ac5150afd288e088822a9443138c20b822285370a6c00f4a1f89ae08ca50ec4cd09ee13e424d841309bd285611284a11429286e2f2856f8bae15ba50cc0790395285e0dd8232942b089c20b84de942713342d185a50a2e14442e985e509ba104c2794a11899a13dc2f285110b4a0b8c2258a1109520eb2508c4cd08c206cc27a8a0f883e17942eb85c0941b133c0888226941715e4504c5e30bc1281e1248288940b0924501c079025905be1ed8471031e10020b6c16d009e05ba15cc29105710b8617082a70635) (ReplayFast.packedGroup 6 0xa945a6838096a719c45a9867f16ab14344c24b53896e19ec150c2a107d52d460838964969f282452e4b4d81c6085a5a5c411165f110c02d40d381a612d24cbc063165d061e0c38518861b031c06e4301861a0c0421e4523837e08da0c3c5430a4603940c3812f039a027219dc28d05310cd619a833a806f00dc019899696930d7c25a4b4785a60ada5a2c05302e52d0e2bb85409683015c0b94b3f81721812184c471031e0ffa17fc2ff061210f259ec19b004a00cc07a851e86c30d8425a4b3b818e036a064c0c90246036a59cc06501052cde02e808f00f6149c2974b27964e14c259ac0630162027a27aca09146a13d2599ca5d1663286c11145658a62151c073400d8a3e01142a4856501d200341544b2f81620202596c4a504452cae123824d0fad2ca6030808e964f151c0724b2589fa0f1a1adc35b072918a616686288c4f00fc3134b23849e2c8622484e2963f135c25a48a7914e07ba58ec0b9010d2c6e05980a29633036c29d8544962f118452e4b158a260f3a589c26b037608e2588c109046d2c3e25d84f6961b063c10d4b0b84c22c02584c44709c52c1e06880f0960b128c20c83ac960709745444b018bd6177427c84f708262bfe24d84dc95fb11cc57dc26f0a012be612884ec845716b42d58ab10bd608aa57bc109036208da57ac1110457099c27c84f7083612941154af384d22bba578c44109b92bbe23084f88b5f11d42d74aed822208a2575c35509692ba6031801e95cf112426e41c78892093c0e34a5b888e296a572c5b709ed2016231880495c7022c23181d895c30bac1e24adf80a201540b54add80a60a8a56dc05302e127f64cd837b13f92b66117801495af08f40da822695ab11dc21e4ad3849e0d6247bc8f706852b4622084b709b92b3e0df81c106ad2b360338080958f112412584de9427284c1d684150832137452b84f2956b16cc2d885111412137420984f2955f28241d6841909e5280e0868a02955716ac1d74aa794ae137a551c28f056129265248341128f251c2ee4a978bba137254ac5ab0bd62a92545ca69075929f614c8577008929de0dd81f094eb14842ab81fe94b7292c26f4a4f80d6027a524c44709b9291652584e085c30d041704a3f888e24cc52584dc94472aac1134a2189f616a250ac47309fd261622a83b709d52596060816a928f144c1e6493386a6246e17183ac92030b941d648a78166016a402c1b30b090cd621783348c530a3c15a45d9899617621dac4d10769184e2678a4e86b3132c1ac45d7899628822e7c0390c51172e2658a148b9312f4551430f807e0c3a2e3c4d114450b8622d82e08b730f5c309459389aa164a2d7c4d514ed078601e81e08adb13342b645a1899e2aba2c4c4cb156904660328118844f134411343e387aa0f8a14cc027053101f6010807c80f7008403d40e9806603a2073c03301cd039601980e481bb008c06e408d80620232048c0310121023e018808e812b00c404a40938062024a0c3c035030d036e01180da855300dc15444f7899a13da1fac3d707e914ae2e3852a8a67171c29945838b8e16222c0c5cb0b05151e2e585468a7b172c29e45558b0215522a8c5810aa1154e2dc85528a9f16e42a745858b922a5a2bbc5770b0916662bb85a08b1715dc2cc45658aee162a2abc5af0ac9003e2e7800e8a47173c2ab40458a460112290c5210089146e28d80448a33146402245a584ce044411284ad099a089c20e84a5083629742f285d70b4a0eca31fc4cd1515088e268822284571344115422589a20892114c4d10451137626584dc89c7132c27143b1899e0ec21d6c4cf07590ebe26783ae8767133c1d943e587aa0f92148c03f05210c7e01f831e8873135421c45ff868a17fa2fcc4510bf10c76269831c8c77135454a463981760202319c03f148918c623b8a5a8c5f117c53142b9807e0ae2315c1a5147d064601e8190856b00fc15a42b3807e0aca158c03f05610ade01f82b68a071354281450189aa140227fc4d509fd141626a8504830700b40c1408580520212050c039014110061ed840081e300ec07840a38072028a04ec0390139027e01c809e810700a404140878052021a1f6c3d907d90ffe1ed83fe87fb0f6c1fe42a3805e0a8a11bc4d7046d13be26984ee89db134c27644eb89a613aa190c03906410fae22683ea8a1f00f453a400f8a1e003a314c09d00da01bc21e4627856a0f7414984b48c3f12d406b861c86bb10d40e081bf096a0d6e1ad835d003d187621a843300ea299230acac70429184e22c83f4864302dc1908612863f0c7c148c2910565184e037809e883f0f6c0c7841e8bc311a41ed84090bc1184625c84bb10d9183e1d284c48c1b118422c87ca8c0b041c0b94601820613121d3c3a7072d17fe23482eb067117ee20884c28bf311a41a2849481d703ac10b45d588d2103c1a3848e8b9b2a9c2ea45678996159a1c2c3850989171625b844109bf132c26f45c387b6107a2adc5c90ab5170645c888f0b7f048c46744e18996138220fc409083d0136026804b02e516f64c289650246269a2cac40908ca12422c9c26f087115b61a983ae8acf137c524856c89f717242ca41d783ee075a264c55f0ae1110e015802d042110e62338500883f11941ff43f3946a15e20ebc1b303ad0fae1ec840d07d50c7626b842d0872132426a88050c72)) (q (ReplayFast.packedGroup 6 0x3540904c0b847e1b2a13cc47504f21412604c10b02221b2a603c23f047a19a2602c2eb0625300e03c844b0391300602a804f04092ffe12486ee950309bc11c8431150128ae17183b287db02ec043417f88a628ac0bf83ec942f09ac50b4bfd84e2285a14dc03b007205920bfc17f053529461308a5097f706ec138823897f30bac22885ff132e0c4a5fbc26109f12a2e5318353151617925fac065010903c606680f0974f089c252841b14b90f9622084b707c9148e0868a668237046c29144d1836e11742688ba697e7174c20d8bf2876b044427c84f70836106425183b497db05bc1848b4b85a60ac208dc0170036046a553caa714b916762078b4a800300cc000454b81f6167207ac0f50a950d7626b835c8c270b8c30942cb85962fb2593c131164d2f2e0a7816c957f00ec55f4bc781562f2a073c0f701cd2e7e0558bc682d7050c0b54b37814e2cda19dc2bf06750c3607b830c949f054c52745c988b617222dcc1ab0305158625c85b883c3069c0f041ff815207fc5cf85608cdb06c43364b7584f62dd2551c2cd15450c7e167831e863b109418e4633859a18ca315c02d0c552fce51a822297b7043c1d8436786a60ed205ec413082e2cca006c0bd010d000e1b384b480030034001800117b52fc6515818287330ef41cc4bef88d2124c213833897db068c2c0c0fd0a39001e01385810a3a001c14c4b39817a0c1c59c407381821812038c07300e210f25f5c46905d62fa6228843c957f040455f4be78a1618ea2e7c47504fa14020efc1df016a173a593cb2901962c9a5f2c731077e21325f1c0b917c301940404bdf88ca124a58cc0c716312cee0798b3a8a97087c2a580e481ab035425a4bdd80ba2f725c4c05517112f76053807a97b715240744bd9829205aa59ac32f029a2cd22cec0db0b3a0e825ebc51f17ab14fc06e4bd38a7603725e8c5450a7603cc1864bcf820e2852041c30b0105017e02f807a979b041c5dbc0b302e1152e2b5854a963303cc58c8bb6960f04f458340d380ba029c047401381a603c2008c0110026016a1c4c15107112f160698bc087ff11bc1ff406780ce01a421e438987122f125e5c319011d2ca60988b28976b008c5da4bc9804603ec1638bb4978f017417c807c978b040c5834a15805202e402d432b877628520f2c32b066210f20efc1df03ca10f2073c37b01cd2f0e16983f905212f06081838901e1293e1978a4e8b070d541d283748007160c28f800305510c562288314977f009c162851e811b01840464bbd8cae191c1328644977701ac5324bb989660a5c1ba4bb7818e039210dc21b159203b430e4bb58a3e14fc06d409d8162018c04e4bb380ae2d12458c0af015222c25d8c3b705452ebe0828172975b04145d5c0b902e52ea6009804701050e1e1688386974f16142b88228974b04045d1c14702d12e86053851e973f14b40464b9d834e08625cdc4b306e12e661f088e2972f12cc1ed83dd072e0e5419182b2972b2e5446b438787b60f741c382b4972b0fc4472430386060b541514b8b80562e2a5c9c3db07be085c10c827703212e4649c894b06f6232a3fac10d0fe92e3e4c286a6971b12cc1b94b8b819e01945324b8980a205ca5c3c5ad156208925bac473078214121f9c3f305112dc61c784b493af07544eb4b6b837e287a5a9c451162b0d34588c0b906252bde01d803902cd196628689d28363196434081b116ea19d233ec0bf0c0919ee1a983b28cb319ec2338a8083632e0c34081b10cfe135c5a985e5154a2e1c33e41b18cf606c434085c38a1218ea0d8c659089e094426684d7170e2dac33e86710cee0f5c22c8aa505c6112c2f485e50b0a29a40d88b11076116562e1859515e2069c58a4af188ca1024247467b97061a042668b710cea135c5c3867d07ae116455285e90bca29a433d867f089e09445b586590ce219dc22582e307622bdc2c2467b97061a0426b8b710cea2e1c33e8aa50bca14441aa8381163e0f64578867a970f0f6c5754b8586ea0c2c1b94b838a16164a57cc44f15f12dc65b8864516ea1a045bfc27516fb142c21c4b7587022dd45be867e96eb2dd41288b7f0cfe2e0622784ec96ff0e045bec677142712ec1a98a1296f716ac2f5862e94b7296c4994b79954e13ca5bac4bb07022dd25bbc45104a22daa5bac67706a6284c5b9c50d0cfd12661a98b6e892f102426144218932108424b45c987ae17225b8c12f06f20f141e3850b15f92dbe26e8a4b12012db622a8b6b876e13ba5b4c355163d28ee1ed8a3a962b030c10243818cf20e04340850b16292d9e4808b638b5617742714b158cde0e04340863b162a19fc1c08681093e2d8c1e086770ce624042d585dd0b1219625b2c40d07d92d8e0b68659087219fc12589c104de094a58ac44f16292d861ce84c4962b0e04340850709da2c5432c4b5f8c8a2d760b6801516b704444d34b1587021a042838b150b2619b258ac1b504760e043408507094213141ce843904aa088c58a857296b314242754b5789aa12d21c0c3810cfe113c5ac8b570cb12d661c0867f0936143427682510cde19b412d84f696af17942b783810cfe143425084ed04760944337866d04b606d41114381870217945a9c5110cb216243374381896e19ec5a9849b093e19dc53584f7154a13cc48d867304aa19f422b85a7081a17841fe859b0cea) (ReplayFast.packedGroup 6 0xf6c1ef8b99842e078410c4b4f87b2220c5a6c36d16632e6446a4b2d898e0f641ef820d0b7210ac211849300e62b8a1fac4bd07e90f8e63183e2965706a42874aed896612bc0a381410c3d2b8e46e88db050a2362557c3d907be16e2553c215043204040a3842b086a09fc5db81ec9543084c0f74a9f82d208540a38218952f12cc548c2d706e529660688bba914f10ac21a88a70a1d29364d789b103862582519c01d031a0aca517c251142d28b61368a589377270c27389ba941b090427149ff8ebe01e4341497f940227fc18c897e94072a9400d499f88d200fc01c82eb15410ff620483fc8c33097c30c496f848a06d4132880b88c2159a404c4bb18b9158653d8a550ac1201628485ae9007128426f42af86aa0aba3fec25b09760d4c11f810f0766317460644c9836e2b8c2648a0c8fef096c2b3c5670fee128459847f794ba126c2b347f3848a11240da85730bba043c26f84a104511fbe2d585eb0b5a2ac43f2c25b07351f5e0d68182837f06fc11c461988c22a7c30c857909362d3a176c2ed06551eee50485a306a6316c53147a78386223a3b2c065003d02f625684a3093e090412d80bd18ae2fcc26f470b85d6319a348c11115da186e25683ae8c332b1c5198a9e888b0f542224205816a078c10246138482096c55345cd87a202bc05681c88b6f168c5574445888a20122c8c3090f75139612f8aee87e7099427c439b89f213dc20d8b2c873306dc60e435b848e1392157c0ef055d0cae2288a90863711443bc416595ae08f40fb83f281ab0b9406a4139969a04e200dc7f70fae0594405831b0fca006c3858261065620242868691002a05b461f432b94be2c0427b85ab0946246a0b2c50b06361f943fe882b10060594404844f0ffa0c6c3f2882b1006059440482e300361c2c2768691047604341d885ad0aa2280c3b24165888e12dc1958a3f06820592195c4b709ba17341e8431b80361c2c348810d002a1f5c0b689a3076e20241268253133d0bee2db8a6715ca13e42d5849b08262a5a155c10d134905963f9832b0fdd006e00d87fc81ab117c545401b8636006c3f982fb0fde0f0440582ab0fee24cc1718a8b0eca16a42ad841308360d4c23480d5089e14342768691047601e460181650c250c6e17d87ef08d2035422782ab05ea14343b2869118a225ba17dc01b0fe60aac3fb89330b4616c451642f38a1210e2155c0d516aa1f9206ac80905561f94223869110122cac27180d50ba50aae40481211016006c3f987f7142612dc17940d58242202c00d87f30976168c50484f30832035213dc27b0a090486285843881ab16843fb401b8ffa048406a8809062e006c1aa83a50fee0b940778397054a18cc1b883b70fca0d0418d85911459035609082ab0fca035440582fb0ba6168c5048a270fed0bee56882f38542200a155c2ab1016035623380d48557048453887f684fb0f441448165867e07cc24a41218fde03bc1de811d86aa047200dc45700361e9c23080d51015006e5178165002e006c0904165873609f4405845f0fde026c1de84570c32186c13b80ef02ca0e6415582fb067210ec17981ef15860d6a17dc27d1016117c3f7809b077a28bc2ff82fb0fc90e6e517827d1016117c3f7809b077a17fc3f2845707360bee19f81090832104c3b287f70d2201e41d88a4d05f528be13e880b08be1fbc04d83bd145d0e6e100809b06722fbc21d81a907350e661de8399066a0b6c083834900b511ee23d806695370d142348a9a95ab06ec56a45bb86a624021f2c3e50b762b42514c077145131be0638bb498db0b8c2c243b584ce0ed2548c4d7152131ae26984b4984b09246124c078482301a61bc451186d30ae21a8c2a970314245c04187806a061a17dc2e305f531a64cb8629186d319e1a2833294932174524884898cb06dc1114c638b761372147c28f0545318629e8b3a98bf11a419b4a1b86e20dcc14f80e100b50e6e23b839a8b4b1a840878822876b169450d83b498bb2ac42f685730b560d4c52e8c5b88320eca1cdc09b03d90abe157839a8f6f118422f87b698b3091c34d4c57817a2a9a62ac10f0e7d295e52b8ad0952b2a542b64a318ada28c45314c538c560862599c26508c206dc5994c1d85ca3072281c5010a0611cc1e24a2394461382268c3d709a13126624868d04821b4a628c00d07da12525acc44f16b1313e50485588a0b119c28240f181fe03c2625c25f162d2a0e0428bf503822a0a623cc471895313622784ee98971e341268664945f09dc517422b822208ac1d74c49849a08fc3ff4c47849609243694c4588d20d142494c29868a30a45f24c438da6310656886ce952311ac5484205834e081261fc10d134d30f613d8500887309ec21c4c3b846210f25fcc34517f130e612c822697cb11441a28c048e632f9439883bb0e712f9609783c117c930de1a282eb0621035613d83bf0a0901c603880d4986b05240b64c33820e05c213ec475077e09f42824c31808e007a617c2570df530b625884b317d530ae1368a83022e2b2408a8a649853265c19b4c27838626ba612c1b303ee300a611c067010930863158210983f048c4b04c1d88c6161260dc03d007e100202cc05903213066086812a982f05dc10c4c1582ee06420c5c18b0429304e13b8b0c982309dc52c445b87ae116c2c24c0f8766303620e822681ab))) (q (q (ReplayFast.packedGroup 6 0x13e01784b307b20f7402b80550092013c0838a1b0545174625b8a128acb00ac255c0b907b20f74255830b16820a8a255c0b90c0a02e458e8173005e12cc02a804914350dfe3028b8c860b02e4185808680cb0f641ee82d506090006255800106fe15940158065129d1596015843309660f6421183dd0aca2a5c151837300e60c4a2b2c089005610ac21983db06060ce431985650b2f250418c89388acb00ac1b483db0c6612cc1c983bb1722255c285856500590f8e25b83e28acb00ac017856487c711041f1456587b6214422c84b907b2213c316850d02da204c429821d088212dc30987ea87770404583437f800223ba032c3d907ba01941858add01050ca618188ea800312ac01584b300020c0c1b988eb02862d42000caa900010a7e0d78489159601245594001895600ac1ec83dd1172239c055800105ae0e1c1c482a30652239446282f5063203cc06380d10b2e0d0a068c53d01b9000647380ab095622e4044802b085610cc25983d907b60f7447480fb00020c5c19b82cd0c520a8c1bc839107760ef45c288c5005a005444780c70252017446e822f11c22ae409b85648003239c47482c7095622e407d85d1015600ac25983d907b618cc4728319053e0dfc0688397118a0dec4278851020623cc2038000820712cc1ec83dd05b2040a14fc3db005618cc47288e9095622e41ec83dd111e04a446e88eb053e0a8c17a88f511ce0c6416388b901f602ac01180310ee6122447b88d9033e236a3b9c8e706320b1c055803111e6239c2158423092623dc557819d11a90a7e14f88f50ecb139c1dc44ab80560dbc3b28773095623aa2e8c8e711d202242158433007600fc37d88c5066e174447244ab86de10cc1ec842307ba04140a18797054612ac1894797820a050c56d477386de253a3b2c36f0eca18f4477476591d61d76082814312c91bee259803b007e0e5a10dc03915d1047e0e981fe8057238c498811f117600ac0828aa902da05cc0a6814f00a6014402380b9017e229c10d4641860e003231ec105157518de0a28bb6823f036408f821086ff0f7c1ee80290ec9047e1bf811e8a1f069c0f1850e86ff238c060837e8c4315fc53d4575885610d45508b2a8ac7158c01e842b086a09c42ba85628b7f2e2c0238be08b6716cc49a430387b20f7418145b3928a0fc4484456397f6087608a811714c9020604087970cd6091c3b440818102203412786948103091410e402d87be0f64016850d0bf6060c21184eb098a0dac108401181760044040437f82e604040b680551725084e21983d908460f745d883130545040e5c282a2809b223c46c81c311a9012e1ef83dd009630c2016c02d009a0dfc10685b30206094c2218c2b11b6236414185bf11c219ac378822f119e04343c44103809a0dfc2d9802d041a00a410988cf0206094c6158b1311b207dc0d886fb021a1f02109cac117160842081c02d009a0dfc1068103086a094c4cb823916261d742b188d9115e084c0e888d68b7f1e9c46a45b38b6600b4026820d0206158c12945b38d4600b4108804d06fe2b042df872111aa23642d988cf1716223c0e187728b7f1884560802d04220334532820d150a094a2dac1a9032116ce08688248ac70f6c1ef8217043209ac0c881a911e512f62df88b88717069c28742bd857a2ed21bfc04d020623cc24488f4809b0f6c1ef804d177602fc080837f034e06441c5825316260f4e09e8168871700b4106437f809a2eec08083d30429087611e8832809b0dfc1c58217020205b402681731856014c028821c8717084c0b68b8917250dfe10a8219028e05b216dc19b033e23e2142c0e1041d08765608aa70426229a016c02d023f10ac211811f155e124a08fc3d907be1f5a016c1f9005a047a0fcc4c7090e131208fc10311e6121c47a410387b6100c0fc84c709860e7408f8103067e12341bf838b043a21f401688db11b20a144a385c4805b00b416d8ac10182041c02d81a5153d087620184c705b60f641ef821c87170b6c1ec83db07be20c410ec1830c5601441c541fb91b6236410e856303f50e2e02a821504320e2c5d18b9486ff100c2638103023e08440398b4c860b0c14151437789660dda081c11f0806131c215842309262eec081837f155e12f41b68210897b10ac211840309262b041ed83df097a069c0c8820384062cba25ecbbb042a0f4c598438b87b60f741c582b487a702fc5d1437f88060ea4263411f8806131c1d481f907b2100c41684c70856108c1bf849303e62eec0818795049616242ef85150c7a0f641ed83df034e047c101819086ff07e41ec840310f220b431b84c7067e0f4c615880704820e741e6839d07b216d42d9859b0ade14441d2886b09c20f6c1ec8881097a18dc6158807093e12841bf80e3042e095413b8c650f910f4e19f83d9080621e441683db1102131c1ce81f90c82127c24d83a5165a21ac11d83d30b6a16cc2cd851106fa0a9c42e834516122122320c403098e130c1ec882d10f212341d5833f073a19040b88ae304760e741e985b30a221382320c34d0692292231ec21504aa0a22202c10102d107e620183d911060f6c4428833080e10142158423098e2cb45f98493169e01cc320863d11b2236c45c80f9043e15a428f81f90f2d2d3e21584230806124c1048073169d2fce20184c7155e084433e8b4e9777) (ReplayFast.packedGroup 6 0x18c00f84b3028a04fc06b408f816612cc1ed8629072a05142024057808e05ca01dc42b0846123a000c02b000200ec02b802b08660f6421183dd011e0254082836f17660a8c5d58312812b02540b640fb896612bc02380b90c3d02561ed83170c66165c0a1814f09660524044802f095e0254564861e812b12cc04a830506e502561b4843308460f641ee82d705462cfc189408f805618f418180c106fd019602e81fe80af0f6c18b863307b20f74472831911ce23bc16a830300ca0a8c44782f517ba14a429e859f00ae0db447482bf011e23141bd80f70741023e44780a7004200c404482cb11e6122c2ba88d911ae06542b288da80af12cc45c8373167623141c488cf019200fe07c88da80770004015803b007e239402b83d907ba0b3415183db0c5218cc044842b08660ce41c888c5011e0c2c475408f85ea10cc211888f06262f741b7852918c222e202bc3d907ba015c472403f80560f641ee803f05aa0c0c060806505460bd404788990b022cda047c3d907ba015e16a82a307b60d14319403f811200ac017842b086612cc25783db011e03ec01f86330c52015c19c83870722040c04a40fb811210ac21983d9066e1acc219842b01120cdc015808f096603ec09a8101020e2af41d3850b0d5a0f0c5c8413580560b642f78403142a084c1c940fb811210ac21a81af0352243c48381ed03a219ca047c42b0846023c08280e79486124a047c4ab0112039c45e893d07b20f740be88990046023c16484330856022419b80ab00620f6421183db05ea0c4c5ee83690d6a1acc2948937080e03ec28e40e7805e10ac21984b3095e0f641ed83dd007e18cc166862906720a8c1c38391170a0256554861e811f0224215843309660f641ed83dd126a18cc166862906720a8c1c3839105ea231c02b88bf170a2cec44d853f0a562f7202bc42b08660f6c31983390c520ef41ec83dd059a0a8c211836f1622012a01dc001005605ac1cb805700760db4263403b80ae00ec152808f125622fc011894505820224018891d034603e404989111162074c1418a7481272abc108408f886610ac044833707b60f7c02081e10b661ad2020c42b0846124a01dc4b307b20f7416a830301820a8c17a803b166e04bc0208c3306e50106082803b07b20f7416a82a305ea2cdc09789648077019406080310112228c1608041112602a40d0803b011e04041e9408f80ca222c047888901e631ba047c06511160b54152842b08660db444e8b9706f61ab43ae833c807702a4032802f111a00ec4458131165214c429e854701cd00ee0d080a9058200c4044803b0c3a03140668889176a03e444a404180ca228c044802f026a22340308093012a010404785310a7a151c073888b00761874066889501f2222204ac065018200bc04a81cd071622441f881d5112e2e944468093011212cc25783db113e053c2fb8ab3020a187a09ac0650ee6050c44f409580ca0224017888d0126018404a85310a7a151c073888b0076187406280cd01b62222049c0c1026a04c444b8ba51115015e1528093014e02a402b80650916224a049c3d907ba0b6415182f5054a0a7c294853117ba015c18180c100ca122c449852f01261606097804a8a5f07340e88b2b1121015e1ec83dd05b20a8c044842b0866015a14fc3d907ba0b6415182f5054a02242158433053e04bc59b852f00af0cdc44d830b009e17bc50a81af0352015c48881d1121114be03284871149039e59d80cb1112039c309429f854a02242c0829f0a5e0174316477386060304025452f81120a9414f858107b20f7416c82a305ea0244297852700f618b602b80c1090e2af40b8461386da227202bc3d907ba0b64151842b086610d419b889b061617bc027867300ae285214fc2d9005e0a7a2c0c2d9005e073459585811212074414f89108b030734595806509161604010889103a2224a2c0c581018207345958031120624140cf85651866242a2c0c0c100620744245890d032e159461989128acb0afc2c0439787b20f7447382d500ca0a8c44782f500420174053807b0a5214942968091039a0e5c59588d703a2122c46c4397806223cc16082cb11d20db445c88db01f2068c28e42cb80620b2c46d416b854a0004044842b08660cfc19b816b005623ac1b483d907ba1acc263840305b22ec41c9c3e30d6d05ae01584ab02d5064e185817d97660a8a0b5c02b000210cc152842b01120cfc19b817d02d60da455484b307260eec5c886ac82d70f64219842307ba0c4c02782a300a605ac4a7417d88660a942158089067e0cdc01585ef005e108c30e839702fa0c4c25e417d80560a94219842b01120cfc19b85ef005e18741cb84b3095e187c32f80c5015600c41b4817d113a252c08083d907be05245ec8adf017e060c48981c311f905f661a865f07b21acc1ef88c11792064c0be818311fd0e5e15284b306da03341cb86ad06de25241bd88c889bf091426f44bd89660f641ee8a910545015e0d481ec8097013c0b4400180560004025805711d60f641ee830b0546014c0434057911e12f402ac36f11d5012e000802b0aca01541b7802b011210cc21a8075005e12cc257805701ae187c0258049809205ca02bc089005e00ec30e80ed02d901560278b4508660f6421183dd05460c4c060860509660dcc211843307b20f74151863d0625)) (q (ReplayFast.packedGroup 6 0x2c4c135875102120ecc2d6855502710b2627b84f909760b5a13ec5eb0c7e09f401c85eb14f6217c20f82ca84fb089413e80390bd60b242048b0f0b210b2613e80390bd6184427b427d807217ac53d85730bc208943e58c1115ea1d42112c5eb15dd00e601a82c9044a139c24b827d05920894273823b15f217ac53d801b059a00e213ec2c9044a13a4273823b0bd615f427b84f90946106422b83ad0b4616c413e42ed96c20f3a112c0d7059100e62f58573044a12b401c42d9895a0892164c5eb0bba0b2416c84f709f2126c20984dd05ad0b662f58b0e859317ac58785eb09f217ac2ee841305922bfc27b42c98bd629ec43684f70bd629ec3068c110ea2106c2b984a50b8e0b245b48b1304d624b455488e085af118420485910bc2107c3db42d584ee0852166c01b021e1a7a165c7b709f10b2653d82c1883e006a01ccba700710aee2ff809d17c9064e08781928567069460a42a9889e14342ca42a384ee03bc58640798896156c2c7807914310a7e2678c6c852b0b8c545429188b2298a147c24d09c50a36120825b14ba17942b7851109c212842eb42798b922954317421d895a08a210dc4430ac5084e221821c840b110c1ae41ff888630aa0bfc44302fd07ee2218abe83df110c56741ed888618720f5c443052907a62218ac283cf110c53f41e588860d5a00fc443003d078e26b801483c3203c3d981f70ee9064623a846d03210756087835a8387098c264416584ae05920d7c4cf073101ee234807a8343135c56a404d84d201320cec44909bd002615d8008811f09ac047419587ba0bb20b5c44d0635005e019801680f70bac614400b899e3072003c44305ba06bc561400585f2001c294807b000a002c0b54193848e288a051c2f91391027e4998a2105c101b619080a3013e0d3c036846b17d1061e04d847704e229da0bec217042a03c461041798ae62ac42d585df076605d620a84e282e7168c51a8a3680b7110c02d81af098505c62268b6482d7009c17c82c314f904d6612855b0bb62c22081c5db09c503ee137821481f3102428584c281cf07dc12f857f1895035e227850d09d9031613280c4819311941fe40c5836e202a05ac2450acd02c651a8a0904ce0e6a01ac44f006902860f98630812b1024260408f831e0852041c45f16f101f61e2827880df0d4c5b34063955a107434840598a1616ba01ccb87075d00de4c08c1f134500d628684ea803300f401c843b085e07c200bc01708a2005c01b844d0032018c4cc8035131e005c226862b131a01644ae82f90bfa18940e183e11322120c4ce4063806a263c00b844d0c56263402c895d006e0b3c2428481051e26444ce899503860f8430440598062265c4b84019932a0b341474017806225c401a898f006e2334465801700a600640f381eb0132018c21e401980b200c44b88017016e02d40288053006a263c01b88cd11960794519819107f6006202cc03112e2005c05a80b700a200d44c78037086205e40c8801987f2124a00bc035131e00dc466803112e201f400b801907f20cc41928493006a263c018820512e1006601b8035131e01f4466803112e2005c46581e502f20cc41928191034e06a424940178142006400b806d00de290402c82b280fb00c44b88035131e00dc46688cb03ce078c0f581e5087a2f0c2498309063d01ae08a8bfa80c72f0c184829080ab00840188ba0809f01343d882590f55013613382610f31012e1b184b4807f00fc000404180022ce401fc29706ed00a601483df07ba086a015c001052e2e6a012cbb90001002614682a8800300ac0048001004a013c017c0b302e50096012802b06d2131a000c02b000200240128041005e0f641ee816d032600040158009007e22a44438123115a050c45a4041805e0c0c01f88a902da04bc0208101163222aa020c42b0846039a017c03f005e0dfa01fc36f175e00be1ec83dd00a604d2012c00900560f641ee82d9054600941b780d7175d0096015804b0012009425f8489005e10ac21a8103007e07bc5958214807f05b40a3814115da03ec024402580560b641ec83dd054600240178433084602cc01f8041004a0da40838313012a05c2012c02b0096002401f804105b212241ec840309660f7c08182130fae013456f8145004901361ec83df0056012c004803f0fae0b6425980410206084c05980390912100c017805b020205b4012c14d072a023c5c8889f004a24540e188fe808300e416c83d907ba0a8c017843308460f7c1b78040807f121c02540258efe0f8c3c040098096000401588af004a1224194802b00960004457803f1172236c07c88e700460f641ee802505b20a8c17a88d9015e067c25f88e902060b1c447804d00aa235c01a851b0a4e14ec03e800901b9015646d88d9033e2cac0e681e903f60a0c470403f87b20f7401282d9054600e4017843308460f7c1b7803f00830c4c03180df003d00fe24380258652015447988e7059222e4041888f015a010401f816b11aa143c46b8175006a23cc0ce8025005e146c29d806b0192233a035c50f11ae02d401c83df07ba01ac52c801f118a03140c3408380c602c404188ea82d70ca455780408097000402588f4809b0f641ef87d70099012e015804b098904d606b82a280970db41b484bd01ae22cc025814d129d035e2198423162902561ef83dd0072) (ReplayFast.packedGroup 6 0x1f541a984bb0b6e163426d83eb05420a5c3e682e313fe0bf21f1c3e3048226f21f1c3e313790fa620484c687c7091c122865c87c30ec44de43d385421b3a1d8cc490fa631644134369849a090434641df884e10bc24a408588d20d140ef85f880d3265c042800d00d20ce20ecc3b906d230da091c0b706d6273a05bc98312c6048c4d2400b80160762036c0b700d90e9e4fd828313c9077e0ef8336874309844e2420387d6076a100c20104050e662f0801a872f096c12f86f28117138c04584e082eb02f412d82250fde17941d6851102e90e562fc84bf0727114462241af8b8a11040d785da871729ac53684e0819f033c12d82638bca0892032c1d300c90976220808880432cec29c8543004100160568004835706ac1c5402181e600820d2c4690e1506460d28190809f2c7c00a404d809e0134131825d0fb50e2e219842b06710e0e1de833486ef135c1bb437f984e25821bbc2130969047e08f89b8856f260415b89bc8147028c4b043758486091c603877086e7301c32d824b0d250dc61b4831086cf048c09289688417082c4de405b8176016a199c23904a50bc611f824d05a309243b342cb845e094a15bc125134506460bb8190856b0ad411f824d0e190ad637e82470e3d082e4b08127134507a64c589c30266268a0d5c3870595069e06f81ec828b0b4415b411f93660a0c4e2409184de085a030c33505e20ad202ec1ab0415015e02b80ad0156256a02bc95f014e25ca022c4711835008606380e8802f23c45d98959085a0d9c030811f084a124c2088409128612c421b894d122e247c16380af033e03f40108101020a005c46688c306ea008c3148045066624ec2cc837b0741008648b891f033e02bc26a8437085a135c02b8b2f142a02cc4508339116e008402e82b70062146449d852d06322f1c048812f039a074c13f892e823f1224263406192b2041c1d4806115660d72030c95900c22b040f4835c80c3256448f84bf12a6068c097836706e20eec0a2814711a622dc4978061042a069c48b8283023d0dc64ac8b9d06b90d9e0b680ef12b212c41ca867d06bb10b421284bf09250d6e33e849286af108c219831086631a0c32481110d310ca60a58b1a864303dc593431f89fe053c28042f385e605b2002c2c300090c6e22481b309960b94231831b0b0a16a42ed8901093e2b9a18dc4a9093a2dba189c245036a1124401822285f7086c0d042f78a1620aa14fc3db096902d60da80b483b3156c2af829f03922cdc0ec42ed889225ba16ec42d086e0cda165c43308560cda164caeb01e105861f4862a82bf09342db85d30591026e0af816101360f0a148c2910ca23154383429185221fd4346429182160444363427d92da26b4091898882cf2bdc0b3816101662cba139c1291305089e1718366843b043c165420588960a7a067c56f14d2043c5ed83af083a0872066c7d70419022e20a849f075902263c587850cce1dbc0448255019a1e5411285e50a2200e42d580cf0efe24cc2d08779082a0a3c5aa879281131dbc0448763019a022c3ca40898f0a1e2c305876f040a127c33380cd0f2a033c3bf80890dda2a140ff8b1f03ca06fc084856d059616ac2f580cd0f2a182c516877f0ede18bc12f877b0eb606e41488790840b03343ca82050f260c7c3bf8a130f09081612880cd0f2a182c50b8a1f14f21d6c0848461040a1dfc518878483b7308410a41d184ce044417d416b8c56083209dc27316f904e60b689a0819b142c06680f90f2103363b785930ec610e45be825508ce16bc3ad863b09aa04e409d85fb019904ee13e879304821bb43ad860b0bf607cc49381b708ba131426189c105ba2f142018bcf020e264c4b48b2f018202cc4f7849512fa10fc0b5813103a20bdc25384d082731dbc2c9876304fa094a066c4c3080613141f7813907be24640c18b99042203345e0413988ba2f141c182190efe0614529855d07e904660db8265044d022e3c281190efe199c067878a8113022408c87628113022411d832101ae1e4a044c261097613dc2f5851301121434176408984c212ec27b85eb0aa604e43ad85e514d213c43c981db025e04ec044808b0ef60de43c283c7126617fc3bc41db8976098427b85eb0aa604e43ad84610bca14442f4855f01c608640c283130262076c20b84e286272b943c2413984d62c4c084813882331e1412d84bb09ee17945348330819f0ca42f28a690ade033c3b1825b021e08fc6068bda819f0ca42f5851307a20cfc1e7839d0bca29a418d8a2d0dda05b40868523075e0ec43c9835105be0b8c3bc8455076e2db418983731386268c06781188637098418d4329844a098412d86ed145a1d8a13ec78b0a1a1e1419484390f2a096c26c827d067b144c17643318ffa199a194c6ed0a1a1e141108b5c86430934333431f945a1bb418f85e514d20c82192c4b506e20a5c00043218f0a148c333431f95e62a943ad808f0f210c6e51686ec8617174c5064305849606d43fb4303896e28fa17cc44716c624ca0dcc18f03710b5e0598a4e859b1a3c12286d885972aac01c42c989c61384209849b1531089601c84f709f216ac58241f19416281a0dec14f156506e62378401055a026c13b81f1037a06e400f80ed182500e65808225007217ac1644225844a09f401c85eb14f61f2c00d84f709f2128c30884191822)))) (q (q (q (ReplayFast.packedGroup 6 0x207441088110f76174c58440978312059c0c9816b012e174c2098461051e1f120c9c86703261df20f2c3e9040907661a983b30b5617ac3178aa517da215a071c81d102e2dec07141ab84be29ca0d2c46104be13e42f485e50bda156c5348515034a0d4c48d8a730eed06263d68461031106960f2877c81cf039c3e241938c321ee20b5c4bb141213cc23087bd06a616da0b1c4bb09e6025c2f288730a222c82050c0a11805051613681ff15920c92071c82106a60ecc16f82e505f6205a061c8211532209a04bca99018500f601e800b00c31434262405188a217fc63481a4807b014401e880104ee185c3f8800b083e131426380eb00361224201840d0b3a121c13c809700c21fb2028c03d0f4620043ff87d30c321d8201ec05110ce00f443f82770c6a219c00584c5098e107c0758487080610342ce848910f609e404b885900c301841298234807b21fc12187c504ca12ec58b85e50ade00f2028c0510016131c201840d10f20f9404dc17b013501c6150887880a301c40718277040a095412380510f7a1f0c28b8aa4823321341c5886081c7002c10a84c7081a094c0b54051848e2ccc17681b70942014204dc253041901c600583e880a3064c3c1403d8232043c439401184a62702005c1210022002c34d86d50d7a12ec0b18051073a14344c286c70d4e0d4c1718497075a1b442d385ab08b2166c2f58a9d18962974071867904aa026a005c0110da61b5435e84bb00e204bc1d583a90cca11240a283c30d8e00f433c846103661a6c0518c4b03ee002a0a2c07100220eac369866507521af42f886d50d1a0ec41e186c70d361fbc17689330cf21a9c100839480bb17742e288788023017400884d700e205140d58451078611a41ca8be500f618e41c3806683570514008816300a22a0c01b836303fe2c7a0a2c3ab0022058c03881ab04060f0c0ec81450729080e1b5835f00a22a0c10141ab86d60d7c00884d702c601c40288203132e2a0c2288307078606ac14083948407170458f40118022017603883c30a1a11a4227803509a6058c02883b706be0dac62882028023014403883c30022090c12989bc80230dac1dc81d907560ea41ca801104a60172102c4bb09722192101c5c10969079641b8c250f71059e43084bb02cd0626410881d052a204208fc5e50a2e144408f41878712085a01ec631030e00f4100416790821e0c3de8c4b189e30920b1c0710712055410b412389762a643dd84130ba60a3a08fc5c510dd01c65f3811f00e21af436386d5097617c434d83ab0752048c100850d0cca19e41548985189606cc23086d10d4e17a41eb820482471b5425d85f10d3607cc09786d30402199405186790892312c0d984610017097c2f48b79093a002a038c123023e01442868035130a0fb41b580b7024600d41af811f00a223bc227850d09a62c7c03884790985051605d81450b3a2a6c1f64145933e2ea2091c14500a2028c091899702c609b412989be80eb01d44df411f80a219640b38051073a12fc0c486d50d361af436986c7023e12ec1a9825509ee179c52f859b0d4e0df41c982a50d62032415386d0831312fc028818903ca273c228835f06d602dc183835d092610ac25a41e58772273a0efc5c50d9d062602886590289059e02889d2828b01440a280a3137d051616582530536135c10983610096080a03ac27312c50146028826d0cfa01440a38141029e04bc3028073167e01d40a28167085a10ac0258189169200d20c4c3b9131209f458c899a82cf059c25f8495089e0ee412980a313e5059e210850d04a60d2a0a2cb5308a20dc203ac1df097e0c12028c07300a1014e0c483fe80a319f430280b3066e01840288421081205141a640518cfa18140598337008e01440298b3f020e0dcc25f82f1060a0d740b3807501da07b402584b5042208540bb81e486e70eec10b435783ca2c7a1a6c9df12fe0e9c40b434b892611441d883b913e50d0e216843706710cde0a48216864b0c4c58f431580020a5c1ab431383de08e2156c4b30649018603082ad17dd0c16213842f09250186234833917de102403042ff954628f418a42fd881216d2178c4290862124a156c2d30669090e121824f048e1d82121c78d04861ffa061c29510890036061800d159a0bfa140c47b0c71099e5de826704d219b212ec44904b9015e0158056846b083410ec62b0c2907f6629820c80af313402b41c588920c120e0c56f0a220c4a0a9c15305e20dca0a9c15306ea1d7c12787d882a71a0c32e82450d4104561a6834b165d034e0aa8151042d028e62388270eda093c34d4057937a273c14089d1043a07041e383c308d20c5c09789cd046a2fd40a98155022a045c4b0897516d6270c0f3801f01a614d429b85570b16015c053848d136207140e981fc80af0c5c4e582c700ae0cdc156862901460d0a140c21d139e0f1c11a815513860a044db41c1843a07044e742d194d6284a0e0c45109ae0f0c5f58be5038201ec31c830f08120e4a10ec21d137908ae49985ab0071087617e821d0d260b443ec421d87c20bf44de821d1816208a10ec21d07c6207a10ec08106a608ac60386a10b4a1c7c10e8a3104ca116422f87af105e06e440c43e3847e1b0a17ec9bd07c60bf455b837285fb1f3c3e887db142612dc3ea82fd05f20a843e642fd8fb61f443e78a13096e) (ReplayFast.packedGroup 6 0x34e06b83b901a6082a0d9c10f022219120d7c2b3043106b62338c50835308ec27641a78d92023c33b4087821a043c38640018002021a0b3c00102cd0506000814080bb000402e400d80020032042c0010109013e000804e834b000461140138002004a0d0c0010591066600081a0832b0004195406d800201b2025c0010095064e0008c6a80070004001418980022faa033c00100cd061e0008b7083070004575417580022d5a0b5c0010601056e0008a46825300041c64125800210f2090c0d50e650186030872c821700045b440e188a22bc2020c2410081037e14e8182819b043460487f8812706240b586fc80d701ac1268bfe80d71b94127871e80932c4c3e0404781aa1d12020c173061500fe087802a80770a543884031800212d2016c001163d00ae120806a80532f9417f4027848205d2012c6650d3608f43464007829e085a002c2b50caa191c1208648800300140248000800b00140158000800b000400380730009001e0028007000210ac211835a800f0014000842b084612fc0038494800b131c25782ad0002131425984e702da00940828bad0b3a02cc1298377034d00060008031155e0832000c031000a0e74014842311ea000427783a5004e0cfc01640018062035c00288f500020a5c1b58583004e0cfc01d403191d600141b588f5000a00c419f83a509ce00ee1ce8029005b00ec285802c80770f6401d83db154a1b5c36886c10dba0f3425d84b7156900ee2f285eb0a22144c1e68c428063024c013c4230856124c00284bf11e9001600284c707b20f7c066400583f213142638489004a082401f802900020104013888f000a239a013c02504120104023803b007e00040138997115e00c428f8569043e236a03fc3c504ea0f0a023c8e7015e2362020c12505b6066447d403f835223a201dc00105860b1449f4029805200ec015c3d907be069410640298056010401d80290c0a05b402380b301be025c0f6402b80fe00ac01f407f807601cc014402b8082000414b8433084600aa020c03b167e00a201dc02900fe00ec070812900820482070c03f11de03842e08179030e00a2070c641007700a401d807f86d623aa015c3110eca00aa01dc8ef00760f6410e8210807723bc01483a50056142c1e3402b807600a425f802b06d62542015c029097e10ac2118211155e1252014c025005218f42638001052e10cc2578423098a00ac18882ad07720f641ef807e805700a45d68024805323bc01280290b7e1314015850d077207e418a40bb835a0832014c1f9005223ac26280bb09ce0652014c4af055a131c26283d907be00a403fc4e7019900a6263802507b20f7c03f80e1041a16e406f8029032615d430a40e1886a08dc20183d907be233c106817b0b722b8c070810b0fb20f943ea40e1856a237203fc07f098e10d40c9815b066501fe262850b004a037c07084c7098a0f7c1ee8765078e1bec00f807f0b3906a607e88da824b0b6c486412191ba233c09288b8817723744478127119d021e05d8121010d06965c48182832b000414b843308460c441dc4193972606a410c418b8e9a1c1c12d87188313043408587d082ff0c345a1833a82f3055456c4129911e237409488b882d7043c38b4167986e0bac3148084826b119c23483c8824704d409141639466057e1fc85b480cb276c4f0828313c2276c4bd8967033e019209ac1cf0269050626b8c3a823b03bc08e413583a625da091c9d712f1048605d8acd0601047e1e189f28093011c02441199802290a067c23f019d045e2868af881cf143424b40e3899a11840d98a0e8187135c1ed846f183628ec0f784b4817b2a9441d40b5849a2c22050cbfb022e086c05083568147202456b40a184ee062a04bc141027a085a029c40b00a501c625d835302bd011602281b880d702f412d81790b96292c00c4061849a0e2a02ec4c50096083a01ec3d5035d002e090800a80330b64607400b8016018400c86c7007a1b5435e84bb0d361994051805d0ba628243dd8c4b02122fec33c405d96421b4a01ec0190da61994224868d0be21b5434d825b016a0bb422c845f0cf21b440dc86b0803300f400c825116da01aa00cc06b003221a401e878f00ba2fec3e381b3105207dc43f824f012e1714038409790ea21fc12784490bb6174c2ad85a30392071c2dd807702f6216c61b8be506de084202ec01910d201ac43a835310fe1e3c1278109075e16ac150805c80d70064434803d108e01ac414878f04a22ff43e38c250ab221d42d18353152628aa035c019108e21a401e887f0f1e093c414887506a601ac5fd81350f8d01ae43f878f049e211c0848a2b0b5617745844019807a025c5bb809708a2002c0f2803d09ae028c050821b037601ac138819506562fec5f582df05de006408480e30186219c0ec88728187046409188550c5e047c206817e81430284061819301ce1124147816b0ba5030e3d68461018502863c687830eb2118454c40978016079401e809704a22ff40c4816701421df441b8a110f7102860b3816b06a61534050810914f2095427b85e514d2246c3da877704920692050ca3108c21d6450287b4812f00f400581e50146025c5fd810903fe0284433877d10c2178c59040a18402058c20d845908be080c3dd81230ab2211405088588407023c43842018f1a048c3c141ff904e)) (q (ReplayFast.packedGroup 6 0xed44d4850b0da905960b286d508c202f434d80e70d8e2fdc2f28a5f0a221a9c1508c4082cb05945c1868c82df042c34641658d36039c0b286d508c20714332416584420094081c50b09aa131412981f8817b1a6c0b2868d005607cc08183bd0d6205e436a86c701ce0da405e8a710ba61a9c2e283d282cb00ac51681f2820707cc0158a2d02ca04e434681030daa07cc015869b04b609dc497818282cb040c36a868d01ce0bb4332410384f600aa073c0250da5028e14f830902de0a8c02282931695004600886c30d121a5c12080a30d8a119c28582f7187a1afc04785c50ba605cc35d401181461b1434b868901ce04e400886ad16ea023c330816502221aea073c0a3100a1b12051c0a3006b00d4286810281471b0c344869701461af2008c4670a12113c33081a901ce30f400840e78d2e07dc0e186ba8147009c35d400f85ce0ba4007409f84de084a042c2eb033100063d0809f0f3e06e43d480850ba628242d180010f56289c0514085810a1e62051caa507321e7204fc09f0f5200043d5850d01ce006c22c89850f420a543cd409f827200043d584bb013e174c2d18a0909e610642d087a0813f2c8c3ab40858b121d5a000c4d503061e8404f879d0f3e142c17b87a500022a6c10280a30f3500063cf809f0f3a00043cd87a105ee1e9428584d500620214051c3030f5102160518034800310245f383c10a1611cc26a845105d602142fc816700020c3a04fc7a3062e1e845f3850b05ee1e9404f87a9088212dc11483bf09321e7a114c60f0789027e28587a1130a039c3cd801b013e06e43cf421b84420134617821a843b01341cb821b809a1bd4390411780620b4c1fc838f0c4d004e1d28012811f087432a821b0ba628d450480110cae023c08b8646844f11841f9408f843a195400886570436174c504808f02721394324408f843a195400886570436174c5048aa5011e194a10ecb550c96004432b80e70ca6116426980110cae060c32782950c99086e32485890c85004628580108427080c0164011842608740b6801115fa086a10ec6490caa092c321421b83020f1431d42138a122d6426a80a30061081628484c284072b0418940579582015a08acac10229016e560805a84032b042ce41ff958228520f7cac103dd07ae56081ea83cf2b040f3401f9582007a087cac1165d019e03381668143043c05041f98096083a005c00b005507564fe83ce838f117c0e240c58892031409c41938a0e13120c5c4510a162f9c26a83c515c20d140e3808482f715c42f4839a822f00143f2864881c705b41d0407983020f22012c0790d1a19940da80250d3606e40f9825900161af428689850d8e0a4411386a680f306e4005850d00f207e436a40798a1a2e3c34d81b90d8e143400584f1078e0b8c332844b0d7a07cc13089fb09762554071826b0cf1004e1d58012805700ac3a684d50a160bdc08b80d70e9601e40d581fc822f00ac3a6850b08ce045c57d8706822f00ac3a6850b0442094c01a81038326028e1af84c480f300ac3a6873f17ce0de439882e505ee1d245be82550ca211040ea810b0e0d00ae0158707022e1bac3a584490ca2093c051874900f2040a051c02b0e0e042c39c874b096e284c39f40798ca20fac0b882a1052e05ec03c87268057028c3a5822105221cfc01587188147088437584f109a61c640c5818305221cfc051873883f309bc28141f3801619420f8c2c701fa1482003c9b5000e05b20f6c3f7065a2d1a003c007136907861b28030800f078400389de83cb2f4c2c341e182da05244ef41d9820218da0e9c3231545073e0638b3d17a9072600d810f0222194a033c45108d217e4033863880eb02dc56c8074838f142c57885d509aa189a0d5c601002506061aa817482f30efc0054155830205c205eca35141209043f240a1848e28e40da87f3045216ac30d4059814220fc0bc80590f6502863ba80bd101e188c0aa825b04be1f7405087b282ab203c352815514f620ec0d5857b0a221624073883c8357203c352815514f620ec12481ab083e1eca0aac2490bca17b428885150b1206ac41e87b302aa0a240f9844f0a1a039c23584911076100c2b0818505a9055612d8a2f0fb902f640786a50e461dd40d887b3049205b40e380bd02aa1f720d8c26103e22bca0aac26104d606c41dc40bd944a2ac40aa841f0bda02f20e3c4f103670f1c4e741b19376271a0bcc1cd17061f740aac2210362078440787b304ae035c073823b10760554310883e82ab035c28682f30b862df40aa81790e462d6c41a41b1901e1f743d98257107a09040d8883903c22a1c2e241b1907a1f743d982f7107e0bb43ba415597ce20d42338b7d063e09d40aa87dd0d4a043c4d341398cde19dc0d8866d02721a0412d8679007216ac013867f03660d440c941b39236261433841b182721a0433c866d004e2dca09cc66d0702071c33b81c9036619cc17281390c8a0efc33a83530cde073c1208a45075904e60e381c909fa19dc0d8866d025e04e20d9c1c7039213f433b81b10cda2dd43228139802a06cc3378259027107260e381c9039f142433f41c98cee19b41c0866f048213842e9817304f619120e3c1b10cda19dc21c8b5e8373134c0c1414f86ca083a069c0d3029e0cda069c0d317522fd40dc82b711da01740c1804b0a16015a0dcc0d70771) (ReplayFast.packedGroup 6 0xedc00c86e1007a004433484cf16ea1adc17285bb0b520a8428586d90b9e111409c403d876e006400781810dc10066021818100aa006400783b7010219ac35c82e5036a112426782a10db6171401e85db0272116c20f86de8087015400c800f076e004402180810cd61ae4224806e808700441a9805f0ba6168c480865f048a010a02fc1531642171417b808880ab0064007865b0d2a1a1c0c080110b7616ac2ee85890d05006600782a104ba0064335865b16ea023c020865c8033003c1db801902061a52021c2530037142c0034019876e003c1508019096e09140ce85d30b4628d4031808f04a608d40a78345002e00c200cc6db0d1e0b345ba81b5011e044451c8c390d39003e00c800f00361a2c331810b005a1aec0f784bb00860d6422f8c2d0d5d010e12586988037006c00c810b008a0a8412e8a6f0d5a1744359401b80aa04e400a8019001e13c432d831b0d0e0a8434784b715a2284c2e980111412089455282670086006a02ac019001e015432d844914de1a1c150868f096e2b4450985d30022168c5048c11151a299c55281c880ab00640dd810b005a285c11d838b00ce30b43564019876e003c34986cb00321b0c06a86b7008b00b40f78c2c80330edc007810b0d25003e00a83b7008a1b2c33481b50be617d411082f500aa01b4112803902f617942d585130ab615bc00c8223022612b410383ad001e105429285cd00be026c0e5406d876e011412d86a080ab0edc1108152808b015402281d1011e08841db81530442019c008806d0ba628241138c11027101b627182a104b9019e25d83530b6e174c2718413082a2a2a022c6630d5e09140628b210ba62824058808f008a2a943644055876e015433181c70d31015611081530715011e228806680870ef4157403380860de418b83c517ce00cc06a87548067010c1bc8317078a2f9c16885bb0b561774023803301922a8c1f58ad10e9d011e2dd85ab0bba16a427d82d105c21cac56882a10e9d010e1bc8317078a2f9c3a3862f0bd2179427d8511008e00cc17080430e49011e3a280c915460fac568874080870de418b83c517ce0a8402180470ea9010e02187470e9e110425b849880870b445528a570e8100ce3a9874305a21d42017c009027e05b2012c0930661008e278821c80430d8c016400d82da23b2005c0cd001500264cb80090042268a004c043004600bc0068025001223b40198a6102ba0cbc03c4043805e00340ae8025164a1312019c157034100be01189ce804b008c476804b0011008e0068009016604140a5816880430084004400d80120034010c105005d00360108009041608244d789b7033600344c58159139d0036097800c8043002410589b7041226bc0cd88ed034207a44c5800d819603d2005c0870e89002601b800902da00da004c14d04f9001e4e08007125200244be80ab014e02a44f7896913ba11f40064009932e001c4948969015a27bc4fb814d064e2a3c036400781be264c02a8987018e03cc06e800713e2037c4c9804306f627b41bc800913de27dc1638055130e03cc0118033125214fc28f89e3039e065c0cf81a313aa27644ee89f902ee0fe40af81ed004a0ae40ee8124801327040058009004227b4167800713e2037c4c98055130e031c07980c1069e0bd40218379073e2a8c15889eb05160a642bb854101b90086004800713e2037c4c98055130e031c0798033057e27dc05f89c1017a27ac010807305ea05fa039c0c1069e034c5474021800e27c406f899306f60afc02a8987018e152a004c0df000e27c44c9807313da0dec18b8055130e008406380f3006602fc05e89eb03ca0022039c32313ed0086005800713e20e7c021400b800e27c406f89930042010c4fb837b13da002c4e08055130e2cd416b813a8017037c4fb89c112fa264c039800b0087037c4c98055130e031c0798bd101d1008602180df1326015401089868087001c4f880df132601544c380c701e600cc1bc89f706f627b406d853f00862f245df816113dd010e06f899300aa261c06380f301b615042cc800713e2010c1d14073826e2f2c4f4400793ee02944e089a9011a01cc4f78055130e041c00380b9167e0d9a003c0df132601544c380c701e600cc0978131026625f44f4809d065206f44b48367065e001c4f180ad13da067c15e40a595522702046c1cd1382029406f899300aa261c06380f301ca25f40b6812f028626a4068808c81cb05345e640a5814a270205fc02317ad029603989ef014a02ac619814d12f901ce03989c0817301544c380df1632264a02ac9c101ce05944e080df132605bc4d48173014a02fc05980b9000e25f44b4813102f227c407b82c703320c5c18c89ed154627ac07285450a92149c2998055173e07d404640e582de26a40b989c1016625f40bc89f101be264c07b80e48333037c190899282f30dac4fa40e5819604c40724173975e27020b7c9c1155227da0b2c929030505860e989ea81bf037c4fb40d181a214c209dc3671351039e31e89ee81bf30d44e040bd93c6066c4ea89e3032e068c4ec816113f100961f387d6803b007406f400b86f2002a00ac6c70d3602f401280e7188e04ec36a80150d7a294417c85e50d4e0a8428881de802b00540b7413b82ca04e400a813b0d19005634d8025188e088412980bd025e088400a86c70222))) (q (q (ReplayFast.packedGroup 6 0x1cb43978071011d01ce1e489ce8083012401780270bca280a019c02b083e13c400c803f0e0a00cc37b403f809200bc131402980520134020803f009201d401785e500e619aa03ac0410cc501ce13082248083013401f8049005201041308b010b56148c303860300e6177c2f68a1c80e709845808513079e0f440248515050e0a2407e80af033e07c42b5821e808300fc0248003021a010403987690aa2306409680d900ee042c0b683c7139e01d403582a103b500a603f816d06aa0124014407f809a1e3c024803f0efa29442f285110b8a02241508777016a0052039c5ad0bbe022a02fc3c500be0954282405f878a09bc0b689c4807f00fc02686f080b3012417c403f8dd2023c01f86e300e2042c373404d8a16017a024c049049a08ec026808f00af135c11981ef0061013602484d7047604bc08d8a17041e07e426381a105fa0862024c24d000d00ce120846100660a342e9849b09c1001e003850b00c202dc024820f041a011431581fd042a09fc11a8147158a008402b89250095012605b8061041e083402281fd0c56085413b802112460682022c20f07d60db40114033836e099423084f4805f29a4288808a803f1f7c01787e900e61f340198059003e1bfc58585ab0a461a12019c02f0fd201cc3e680710d09007e1d2801e805f1f84039850b05ee1f8c568833d0bb9008e20684c68007000c366401f81de04742638a6104320ef42078c1102c500464768182800721d43c4800300d60a84008816d0046007c01e826d06e5007e0b680b7046a007c00b804c80470d5401680b700450046412807f049600441aa8029805a02dc46f80308023000c035882500fe16242ee854f049600441e182eb0052065405b88df009900a641287c10092011412b87fa802301ac15089bf016e00f4084822f025603640ed4003800605b400681830365000e412807f0b1217742a78513049602f4431800309ae09b4008802f0472042450288430052062401989ce80532ecc55483bb17c600a40ea402f84620512008c07f104a2adc0088bfd13ce287c5b5802f0f820464091804f85fa0bc2001c07f104a02f412580b7156e248c08f8b891766013c10781fd00060faa05ec07f104a092c1aa802d016e248c0184035816e01844df4021806a0082005c035001502ee01a8332817300d416540b7806a094a058c0350e7502b601a8732815700d437c40a9806a1b2a053c0350cd1029601a86c2813b00d4350409b806a1b7204ac0350d6d024e01a86a8811b00d43a24087806a1d52042c0350dc1020e01a870c810300d43a8407f806a21da03cc0350e5101ce01a87e680db00d4377406b806a0ee2030c03502a5001e01a8006807b051401e4045806a01141dc4049806a21dc3c48a890f8100f601a83b90042135c0c1816d078e00f4002806b00c20124155881a80d7135c0c1806a80c30aac40a4049806a0aac41188250ed612ec22f8ad2807b00d426b818300420ee40b683c705422694024810d007a01ac03087350e9e1cf43aa844100dd018601a806100e20482030c03500c21cea035c45101860142024c03509ae060c1dc8451054201243a2803d0e8e1ba43a0873704ba186425b84bb0dee020c042872e809300d401084d703060ee40b683c700d621dc3c48b03009101ae01a82a109ae060c1d0806b0f0e09240d889bf0f7e08b4235816b03c202da035c3a104c2135c126825d137e138c11685d303122824528863f1095018e1048a4c80bf16bc02d402381de07f200cc02300310106088804080b710e426a8175098a03e402d8363035e084202dc1ab070a00c202ac183078d001e0a98006809f04040ec814703f6052419a834300aa03b410a8627031a0fec0274055830e0e0a029c1a10421013e02981e7021e02cc19c404d829e00c2023c9ab12d6049c4f34041947230e420b8040807702ec0874021801e0ee200fc63d041d007600f801d17e10046142802100221044263401189ae060c01d8be7022a035c010804701820042023c0210402131a01dc03b021e0d1c019403b869200ce1e1807f16f90086010820e800f094c0034005809a00cc38b80050e2a0354389804f012a0c7438e804708b200ea027c0050e2a1c5c026850d0e3e00f403340058e2e01341aa860f0a1a1c7c002838b0a2e1c4c2f08aa50e3901363908033009a064c38f404d89aa01341bc804f03161c42027c717147e0bdc25b871a806700ac027871f0e2e00cc390803d00ce0e9438a404f96aa1434388844f09d6023c0b6835f06d6013c32083ed092a04d42348a0106821c4a027c04f0b7900ce019844f0a122d645c0898506d6023c0b681ad0b7a2b645be403380660bdc38d403380660cfc38f839d128e2b42019c4d5006601360c1871480671c7c285803305ee1c4c38d84b7074a1c5418e83ab0752015402d804d0e2211440708166809b1c7c026871680ab0e9438a871f0e2e0e54388804d94b600f6035808e800b00b40024019809a086c38740118772015a007c011001e1b3426a83b700620d940a7821104a609bc04f80fb03b606440bb845303d60502008c00f002200f400c802d06be0d9426384030bb20a8436d404383061b1201ec3b7001e1b8400ccb83002300f41db8019001e1b8400880430d6e135428580f9008d010e01e83b70032004400786e1062e0f145f34011801e) (ReplayFast.packedGroup 5 0x4140068149002e051c09e8a7917662e2408780b3148607fc097803106ca011c0308064801b08345218c17041a085c13b821905660bf45ef400786d623b2000c00d001e02a400a804d010a00440008007027209a401c85ab004202941e3801b04562fe404940078022013400683c7000e0044000800f009a021413580e30139006e00780a9012a0b94008804d014a0f2c00d867a8023001c00780a9001e02740268085002204e412f8461014e13942f4855f03ae061413682148023003c026808509ae2fec0848a2d0146029454a809a801f00440b6800f09e200341e38021139d006e08480028023003400886970092003c00a800d0d7600fc017825f0bca04e4552841f0d810046007800700221a64033823b00ad004600784bb000e0124033866306b2118422c81a6801f001c5c186a300420044007804d02da001c26b8073139e009c03d4011809a1b3400384d70d560164021400f800e2dfc003826d145a135c02486c50cd611242c48217042a176c2e986cd0042156c2d1893300de168435586b9083a114402f811700f500360858006801305b4478400580d60032001c00302da00d2001c16d150200f44e7400180060024026870f00360004381816d0021000600785d31412000c00284bb18962a941608000801f003c00180050092171458487090542007a004c02b09ae006c002800f0092023c0b68ab713a200a459185d30bba177c2d185130a9e14545c18073001204241188a0503121c94533872a801300240b684d700e611a40198041084e10ec0d28239006e0954104837f05110106004816d00e600cc234804100d20ce401b848d00c501061e3812907a20cfc62f403385d62fe41a28c5f004f04a41e3401b8036042c0158003000a003c013870f0e0a00cc02040278302006e002800f009201ac0b6801b17060f1c4df803d054208bc0be401b800a000c00780490e061c14033804d0e1d000e0028029001e006c01380030142023a013c005001e012412d81c10bca009c56385d3146a1f92013c49b09ed006e00780050092006c11080b6801f003c0138005011a016c04780cf0055009e0858082801f01b4026808d01620d4c02d84bb0b6e15e406a8027000a00ac1e3807100f2014405582bb04be281c007405180b60234058804d01aa009c015807100f20f1c20f805080e302c4002808d00b60b8c1158a8b04aa097c22c82150156063c040405f868a0e4c5148c0480a7135c029405b809a021a014c02900d9009e02d810b004d016e013805f00e1009e00280270e6a01d4285805a80eb009c39a807d004e060439a4027815a1c0401580270e5d01c639a8005015a)) (q (ReplayFast.packedGroup 3 0x2dc10484d700a6024410b822f00aa000a002c00d02da0014003804a800b003400781a101e203fc26a81e30012002c0028391098e0f241a282dd081e026401d400f808a07f2005c00d09ae135400c827f11a2248401280490015003600680b7001e2e245d9800d04da085c10a80eb012e07ec52180bb17f606fc027400f801e09b454284d70022113410a815502e210340ad817700390046007801104da00b40ed8365139d00461368217005a0544101400f816e00361078057001a003c10680110c2a05dc003820d098e008c3eb4011801a00d2007c00d0096008c11a8034801b0034212805d03f211fc263400d8c7a) (ReplayFast.packedGroup 1 0x40018005041d000e002800d016e135c00180b9042e076c00980228007135c0018183013e0f1a002c00d000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17202 : (runProg 6 (evenMask 217) (s17202,get4 s17202 0) p17202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h16 h46 h47 h64 h78 h86 h90 h91 h96 h106 h109 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u124 (R u91 (R u90 Z1424 90) 91) 124)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s17202 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5571 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u120 Z1215 120),(R (R Z7841 u47 47) u64 64),(R u120 Z1215 120),(R u120 Z1215 120)⟩,(R Z2665 u123 123),(R Z4154 u86 86)⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z5856,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,Z1607,(R u120 Z2897 120),(R Z4783 u78 78)⟩,⟨⟨(R u68 Z577 68),(R Z6400 u64 64),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1959,(R Z3259 u123 123),Z4968⟩,⟨⟨(R u90 Z905 90),(R (R Z7078 u16 16) u46 46),(R u90 Z905 90),(R u90 Z905 90)⟩,(R Z2215 u47 47),Z3620,(R Z5163 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5625 u96 96) u109 109) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1447,(R u117 Z2737 117),(R Z4466 u96 96)⟩,⟨⟨Z330,(R Z6020 u47 47),Z330,Z330⟩,(R u106 Z1755 106),(R u57 Z2918 57),(R (R Z4836 u78 78) u96 96)⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z6536,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,Z2007,Z3357,(R Z4990 u96 96)⟩,⟨⟨(R u4 Z989 4),(R Z7298 u16 16),(R u4 Z989 4),(R u4 Z989 4)⟩,(R (R Z2266 u42 42) u60 60),Z3732,(R Z5227 u109 109)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5680 u109 109) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,Z1504,(R u53 Z2758 53),Z4731⟩,⟨⟨(R u68 Z378 68),(R Z6158 u47 47),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u4 Z1828 4),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z4871 u78 78)⟩,⟨⟨Z734,(R Z6662 u47 47),Z734,Z734⟩,Z2032,Z3420,(R Z5030 u109 109)⟩,⟨⟨(R u117 Z1069 117),(R (R Z7452 u16 16) u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2447,Z3803,(R Z5291 u109 109)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5789 u109 109) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,Z1563,(R u53 Z2821 53),(R (R Z4759 u78 78) u86 86)⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R Z6314 u16 16),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,(R u53 Z1874 53),(R (R Z3181 u46 46) u64 64),(R Z4903 u78 78)⟩,⟨⟨Z754,(R (R Z6789 u16 16) u46 46),Z754,Z754⟩,(R u106 Z2164 106),Z3545,(R (R Z5108 u86 86) u112 112)⟩,⟨⟨Z1160,(R (R Z7693 u46 46) u92 92),Z1160,Z1160⟩,Z2576,Z3880,(R Z5525 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5579,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u90 Z1331 90),(R u124 (R u120 Z2697 120) 124),(R Z4167 u86 86)⟩,⟨⟨Z281,Z5958,Z281,Z281⟩,(R (R Z1630 u16 16) u64 64),(R u120 Z2903 120),(R Z4817 u78 78)⟩,⟨⟨Z599,Z6426,Z599,Z599⟩,Z1966,(R u120 Z3292 120),Z4973⟩,⟨⟨(R u91 Z952 91),(R (R Z7167 u46 46) u47 47),(R u91 Z952 91),(R u91 Z952 91)⟩,Z2222,Z3647,(R (R Z5171 u86 86) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5637 u96 96) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1472,(R u117 Z2741 117),Z4506⟩,⟨⟨(R u4 Z340 4),Z6030,(R u4 Z340 4),(R u4 Z340 4)⟩,Z1787,(R u57 Z2926 57),(R Z4847 u78 78)⟩,⟨⟨Z669,(R Z6568 u64 64),Z669,Z669⟩,Z2014,Z3375,Z5000⟩,⟨⟨(R u68 Z1006 68),(R Z7361 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u124 (R u106 Z2282 106) 124),Z3738,Z5233⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5697,(R u68 Z161 68),(R u68 Z161 68)⟩,Z1514,(R u53 Z2762 53),(R (R Z4738 u78 78) u96 96)⟩,⟨⟨(R u1 Z392 1),(R Z6218 u46 46),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u4 Z1837 4),Z3105,(R (R Z4878 u78 78) u109 109)⟩,⟨⟨Z738,(R Z6674 u46 46),Z738,Z738⟩,(R u120 Z2066 120),Z3427,(R Z5036 u112 112)⟩,⟨⟨Z1100,(R (R Z7464 u16 16) u46 46),Z1100,Z1100⟩,(R (R Z2451 u109 109) u112 112),Z3830,Z5302⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5801 u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1573,(R u120 (R u117 Z2835 117) 120),(R (R Z4766 u78 78) u86 86)⟩,⟨⟨(R Z517 u27 27),(R Z6330 u16 16),(R Z517 u27 27),(R Z517 u27 27)⟩,(R u53 Z1891 53),Z3204,(R (R Z4913 u86 86) u109 109)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z6847 u64 64),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R u106 Z2173 106),Z3585,(R Z5114 u86 86)⟩,⟨⟨Z1172,(R Z7740 u64 64),Z1172,Z1172⟩,Z2602,Z3884,Z5531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5591 u96 96) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u124 (R u120 Z2710 120) 124),(R Z4186 u86 86)⟩,⟨⟨Z304,Z5978,Z304,Z304⟩,(R u65 Z1698 65),(R u120 Z2907 120),(R Z4821 u78 78)⟩,⟨⟨Z615,Z6470,Z615,Z615⟩,Z1973,Z3331,(R Z4979 u96 96)⟩,⟨⟨Z966,(R Z7235 u47 47),Z966,Z966⟩,Z2233,Z3680,(R Z5178 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5646 u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1481,(R u117 Z2745 117),Z4614⟩,⟨⟨(R u68 Z361 68),Z6078,(R u68 Z361 68),(R u68 Z361 68)⟩,Z1813,(R u121 Z2940 121),(R (R Z4852 u78 78) u112 112)⟩,⟨⟨Z716,(R Z6618 u47 47),Z716,Z716⟩,Z2022,Z3385,(R Z5005 u112 112)⟩,⟨⟨Z1023,(R (R Z7430 u16 16) u46 46),Z1023,Z1023⟩,(R (R Z2319 u46 46) u47 47),Z3758,(R Z5246 u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5720,(R u68 Z169 68),(R u68 Z169 68)⟩,(R u90 Z1533 90),(R u120 (R u117 Z2782 117) 120),(R (R Z4744 u78 78) u112 112)⟩,⟨⟨(R u65 Z424 65),Z6260,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u68 Z1853 68),(R u57 (R u53 Z3123 53) 57),(R (R Z4884 u78 78) u112 112)⟩,⟨⟨Z744,(R (R Z6698 u46 46) u64 64),Z744,Z744⟩,Z2083,Z3458,Z5049⟩,⟨⟨Z1135,(R (R (R Z7485 u16 16) u46 46) u64 64),Z1135,Z1135⟩,(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),Z3868,(R (R Z5513 u96 96) u109 109)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5818 u109 109) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1593,(R u117 Z2845 117),(R Z4772 u78 78)⟩,⟨⟨Z541,(R (R Z6340 u16 16) u47 47),Z541,Z541⟩,(R u117 Z1909 117),Z3211,(R Z4920 u86 86)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z6914 u47 47),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,(R (R u106 Z2183 106) u122 122),Z3594,(R (R Z5125 u86 86) u96 96)⟩,⟨⟨Z1181,(R Z7762 u64 64),Z1181,Z1181⟩,Z2623,(R (R Z4024 u78 78) u112 112),(R Z5552 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5606 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R u53 Z2728 53),Z4402⟩,⟨⟨Z317,Z6002,Z317,Z317⟩,(R Z1734 u42 42),(R u120 Z2911 120),(R (R (R Z4830 u78 78) u96 96) u109 109)⟩,⟨⟨(R Z646 u78 78),(R Z6490 u64 64),(R Z646 u78 78),(R Z646 u78 78)⟩,Z1984,Z3351,(R (R Z4984 u96 96) u112 112)⟩,⟨⟨(R u4 Z982 4),(R Z7280 u47 47),(R u4 Z982 4),(R u4 Z982 4)⟩,(R Z2240 u123 123),Z3696,(R Z5222 u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5674,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R Z1499 u89 89),(R u117 Z2750 117),Z4692⟩,⟨⟨(R u68 Z371 68),(R Z6110 u16 16),(R u68 Z371 68),(R u68 Z371 68)⟩,Z1817,(R u57 Z3010 57),(R Z4858 u78 78)⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z6642 u47 47),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,Z2027,Z3412,(R Z5022 u112 112)⟩,⟨⟨(R u117 Z1062 117),(R (R (R Z7441 u16 16) u47 47) u92 92),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R (R Z2398 u78 78) u109 109) u112 112),Z3763,(R Z5278 u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5736 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1556,(R u53 Z2817 53),(R (R Z4751 u78 78) u86 86)⟩,⟨⟨Z440,(R Z6302 u16 16),Z440,Z440⟩,(R u68 Z1860 68),Z3158,(R Z4892 u78 78)⟩,⟨⟨Z749,(R (R Z6708 u47 47) u64 64),Z749,Z749⟩,(R u121 (R u106 Z2119 106) 121),Z3527,(R (R Z5066 u86 86) u112 112)⟩,⟨⟨Z1153,(R Z7596 u64 64),Z1153,Z1153⟩,(R u121 (R u117 Z2538 117) 121),Z3876,(R Z5519 u96 96)⟩⟩,⟨⟨⟨Z248,(R Z5842 u112 112),Z248,Z248⟩,(R u91 Z1597 91),(R u120 Z2892 120),(R (R Z4777 u78 78) u112 112)⟩,⟨⟨(R u4 Z560 4),Z6354,(R u4 Z560 4),(R u4 Z560 4)⟩,Z1937,(R (R Z3235 u47 47) u64 64),Z4935⟩,⟨⟨(R u65 Z849 65),Z6972,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2189,Z3614,(R Z5132 u86 86)⟩,⟨⟨Z1196,(R Z7768 u64 64),Z1196,Z1196⟩,Z2649,Z4114,(R Z5564 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5572,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u120 Z1218 120),Z2666,(R (R Z4157 u86 86) u109 109)⟩,⟨⟨(R Z277 u86 86),Z5862,(R Z277 u86 86),(R Z277 u86 86)⟩,Z1611,(R u120 Z2898 120),(R (R Z4813 u78 78) u96 96)⟩,⟨⟨(R u68 Z581 68),Z6402,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1961,(R Z3260 u123 123),Z4970⟩,⟨⟨(R Z913 u86 86),(R (R Z7079 u16 16) u47 47),(R Z913 u86 86),(R Z913 u86 86)⟩,Z2216,Z3635,(R (R (R Z5165 u86 86) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5630 u96 96) u109 109),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1469,(R u117 Z2738 117),Z4480⟩,⟨⟨Z332,Z6022,Z332,Z332⟩,Z1761,(R u57 Z2921 57),(R (R Z4837 u78 78) u96 96)⟩,⟨⟨Z657,(R Z6556 u46 46),Z657,Z657⟩,Z2008,Z3359,Z4993⟩,⟨⟨(R u4 Z990 4),(R (R Z7303 u16 16) u46 46),(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R Z2268 u42 42) u60 60),Z3733,(R Z5228 u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5686 u109 109),(R u4 Z157 4),(R u4 Z157 4)⟩,Z1508,(R u53 Z2759 53),(R (R Z4733 u78 78) u86 86)⟩,⟨⟨(R u68 Z379 68),(R Z6160 u47 47),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u4 Z1831 4),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R Z4874 u78 78)⟩,⟨⟨Z735,(R Z6664 u47 47),Z735,Z735⟩,(R Z2053 u56 56),Z3422,(R Z5031 u109 109)⟩,⟨⟨Z1088,(R (R Z7457 u16 16) u46 46),Z1088,Z1088⟩,(R (R Z2448 u109 109) u112 112),Z3805,(R Z5293 u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5795 u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1567,(R u53 Z2822 53),(R (R (R Z4760 u78 78) u86 86) u109 109)⟩,⟨⟨Z493,(R Z6318 u16 16),Z493,Z493⟩,(R u53 Z1879 53),(R (R Z3182 u46 46) u64 64),(R Z4907 u86 86)⟩,⟨⟨Z755,(R (R Z6790 u16 16) u47 47),Z755,Z755⟩,(R u106 Z2166 106),Z3547,(R Z5109 u86 86)⟩,⟨⟨Z1161,(R (R Z7696 u64 64) u92 92),Z1161,Z1161⟩,Z2581,Z3881,Z5526⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5580,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u124 Z2701 124),(R Z4168 u86 86)⟩,⟨⟨Z301,Z5962,Z301,Z301⟩,Z1659,(R u120 Z2904 120),(R (R Z4818 u78 78) u109 109)⟩,⟨⟨Z602,Z6430,Z602,Z602⟩,Z1968,(R u124 (R u120 Z3295 120) 124),Z4974⟩,⟨⟨(R u91 Z954 91),(R (R Z7198 u16 16) u46 46),(R u91 Z954 91),(R u91 Z954 91)⟩,Z2224,Z3651,(R (R Z5172 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5641 u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1473,(R u117 Z2742 117),Z4510⟩,⟨⟨(R u4 Z341 4),Z6034,(R u4 Z341 4),(R u4 Z341 4)⟩,Z1796,(R u57 Z2927 57),(R Z4848 u78 78)⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z6578,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,Z2016,Z3376,Z5001⟩,⟨⟨(R u68 Z1008 68),(R Z7366 u46 46),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u124 (R u106 Z2284 106) 124),Z3739,Z5234⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5717 u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,Z1515,(R u53 Z2763 53),(R Z4739 u78 78)⟩,⟨⟨(R u1 Z398 1),(R Z6222 u47 47),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u4 Z1838 4),(R u57 (R u53 Z3110 53) 57),(R (R Z4881 u78 78) u109 109)⟩,⟨⟨Z739,(R Z6678 u47 47),Z739,Z739⟩,(R u120 Z2068 120),Z3428,(R Z5040 u112 112)⟩,⟨⟨Z1101,(R (R Z7475 u16 16) u46 46),Z1101,Z1101⟩,(R Z2453 u109 109),Z3854,Z5305⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5806,(R u65 Z212 65),(R u65 Z212 65)⟩,(R u91 Z1590 91),(R u120 (R u117 Z2836 117) 120),(R (R Z4767 u78 78) u86 86)⟩,⟨⟨(R u91 Z525 91),(R (R Z6334 u16 16) u46 46),(R u91 Z525 91),(R u91 Z525 91)⟩,(R u117 Z1900 117),(R Z3205 u122 122),(R (R Z4914 u86 86) u112 112)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z6852 u46 46),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,(R u106 Z2175 106),Z3586,(R (R (R Z5119 u86 86) u96 96) u109 109)⟩,⟨⟨Z1174,(R Z7747 u64 64),Z1174,Z1174⟩,(R Z2607 u122 122),Z3885,Z5533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5599 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u91 Z1384 91),(R u53 Z2721 53),Z4246⟩,⟨⟨Z306,Z5982,Z306,Z306⟩,(R u65 Z1700 65),(R u120 Z2908 120),(R Z4824 u78 78)⟩,⟨⟨Z618,Z6474,Z618,Z618⟩,Z1974,Z3337,(R Z4980 u96 96)⟩,⟨⟨Z970,(R Z7256 u64 64),Z970,Z970⟩,(R Z2236 u123 123),Z3682,(R Z5181 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5652 u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R Z1495 u89 89),(R u117 Z2747 117),(R Z4642 u109 109)⟩,⟨⟨(R u68 Z365 68),(R Z6086 u46 46),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1814,(R u121 Z2942 121),(R Z4853 u78 78)⟩,⟨⟨Z717,(R Z6628 u64 64),Z717,Z717⟩,Z2024,Z3386,Z5010⟩,⟨⟨(R u53 Z1027 53),(R (R Z7431 u16 16) u47 47),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R Z2320 u46 46),Z3759,Z5249⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5723,(R u68 Z170 68),(R u68 Z170 68)⟩,(R (R (R Z1550 u78 78) u86 86) u96 96),(R u117 Z2785 117),(R Z4746 u78 78)⟩,⟨⟨(R u65 Z428 65),(R Z6284 u47 47),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u68 Z1854 68),(R u121 (R u117 Z3136 117) 121),(R (R Z4887 u78 78) u112 112)⟩,⟨⟨Z746,(R Z6704 u47 47),Z746,Z746⟩,(R u57 Z2095 57),Z3465,Z5050⟩,⟨⟨Z1137,(R (R (R Z7487 u16 16) u47 47) u64 64),Z1137,Z1137⟩,(R (R (R Z2479 u16 16) u47 47) u64 64),Z3873,(R (R Z5514 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5821 u109 109) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1594,(R u117 Z2846 117),(R Z4773 u78 78)⟩,⟨⟨(R u4 Z548 4),(R Z6342 u16 16),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u117 Z1913 117),(R (R Z3232 u47 47) u64 64),Z4923⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z6940 u16 16),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,(R (R u106 Z2185 106) u122 122),Z3595,(R (R Z5126 u86 86) u96 96)⟩,⟨⟨Z1182,(R (R Z7763 u46 46) u47 47),Z1182,Z1182⟩,Z2634,(R Z4041 u78 78),Z5554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5617 u96 96) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u53 Z2729 53),Z4404⟩,⟨⟨Z327,Z6006,Z327,Z327⟩,Z1744,(R u57 Z2914 57),(R (R (R Z4831 u78 78) u96 96) u112 112)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z6492 u64 64),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,(R Z1998 u47 47),Z3352,(R Z4985 u96 96)⟩,⟨⟨(R u4 Z984 4),(R (R Z7287 u46 46) u47 47),(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z2241 u123 123),Z3719,Z5223⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5675,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1500,(R u117 Z2751 117),Z4702⟩,⟨⟨(R u68 Z372 68),Z6138,(R u68 Z372 68),(R u68 Z372 68)⟩,(R u4 Z1822 4),(R u57 Z3011 57),(R (R Z4868 u78 78) u109 109)⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z6644 u47 47),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,Z2028,Z3413,Z5027⟩,⟨⟨(R u117 Z1064 117),(R Z7444 u16 16),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2444,Z3778,Z5283⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5737 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1557,(R u53 Z2818 53),(R (R Z4754 u78 78) u86 86)⟩,⟨⟨(R Z462 u42 42),(R (R Z6306 u16 16) u92 92),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u68 Z1862 68),Z3176,(R Z4893 u78 78)⟩,⟨⟨Z750,(R Z6716 u16 16),Z750,Z750⟩,(R u121 Z2123 121),Z3531,(R Z5067 u86 86)⟩,⟨⟨Z1155,(R Z7648 u46 46),Z1155,Z1155⟩,(R u121 (R u117 Z2544 117) 121),Z3877,(R Z5520 u96 96)⟩⟩,⟨⟨⟨Z250,(R Z5845 u112 112),Z250,Z250⟩,(R u91 Z1598 91),(R u120 Z2894 120),(R Z4778 u78 78)⟩,⟨⟨(R u4 Z561 4),(R Z6358 u92 92),(R u4 Z561 4),(R u4 Z561 4)⟩,(R Z1948 u46 46),(R Z3237 u47 47),Z4936⟩,⟨⟨Z864,(R Z6997 u46 46),Z864,Z864⟩,Z2198,Z3615,(R Z5142 u86 86)⟩,⟨⟨(R Z1204 u56 56),(R (R Z7795 u47 47) u64 64),(R Z1204 u56 56),(R Z1204 u56 56)⟩,Z2658,(R Z4142 u86 86),(R Z5565 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5575,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1229 u86 86) u96 96),Z2669,(R (R Z4158 u86 86) u109 109)⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z5868,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,Z1617,(R u120 Z2901 120),(R Z4814 u78 78)⟩,⟨⟨(R u68 Z583 68),(R Z6406 u92 92),(R u68 Z583 68),(R u68 Z583 68)⟩,Z1963,(R Z3263 u123 123),(R Z4971 u109 109)⟩,⟨⟨Z917,(R (R Z7081 u16 16) u64 64),Z917,Z917⟩,Z2219,Z3641,(R (R Z5166 u86 86) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5631 u96 96) u109 109),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1470,(R u117 Z2739 117),Z4491⟩,⟨⟨Z334,(R Z6026 u64 64),Z334,Z334⟩,Z1765,(R u57 Z2922 57),(R Z4840 u78 78)⟩,⟨⟨Z658,(R Z6560 u47 47),Z658,Z658⟩,Z2010,Z3372,(R Z4994 u109 109)⟩,⟨⟨(R u68 Z999 68),(R (R Z7304 u16 16) u47 47),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u124 (R u106 Z2271 106) 124),Z3735,Z5229⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5691 u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1509,(R u53 Z2760 53),(R Z4734 u78 78)⟩,⟨⟨Z387,(R Z6174 u16 16),Z387,Z387⟩,(R u4 Z1833 4),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),(R Z4875 u78 78)⟩,⟨⟨Z736,Z6666,Z736,Z736⟩,(R u120 Z2059 120),Z3424,(R Z5034 u109 109)⟩,⟨⟨Z1090,(R (R Z7458 u16 16) u47 47),Z1090,Z1090⟩,(R (R Z2449 u109 109) u112 112),Z3806,(R Z5296 u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5797 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1568,(R u120 (R u117 Z2833 117) 120),(R (R (R Z4761 u78 78) u86 86) u112 112)⟩,⟨⟨(R Z514 u27 27),(R Z6322 u16 16),(R Z514 u27 27),(R Z514 u27 27)⟩,(R u53 Z1885 53),(R Z3183 u46 46),(R (R Z4908 u86 86) u96 96)⟩,⟨⟨Z756,(R (R Z6792 u16 16) u64 64),Z756,Z756⟩,(R u106 Z2169 106),Z3550,(R Z5110 u86 86)⟩,⟨⟨Z1165,(R (R (R Z7731 u47 47) u64 64) u92 92),Z1165,Z1165⟩,Z2582,Z3882,Z5527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5586,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R u124 (R u120 Z2703 120) 124),(R Z4170 u86 86)⟩,⟨⟨Z302,Z5966,Z302,Z302⟩,(R u1 Z1663 1),(R u120 Z2905 120),(R (R Z4819 u78 78) u112 112)⟩,⟨⟨Z603,(R Z6450 u92 92),Z603,Z603⟩,Z1970,(R u124 (R u120 Z3301 120) 124),Z4977⟩,⟨⟨(R u91 Z958 91),(R Z7212 u47 47),(R u91 Z958 91),(R u91 Z958 91)⟩,Z2226,Z3671,(R (R Z5176 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5642 u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1475,(R u117 Z2743 117),Z4520⟩,⟨⟨(R u4 Z347 4),Z6038,(R u4 Z347 4),(R u4 Z347 4)⟩,Z1803,(R u57 Z2928 57),(R Z4850 u78 78)⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z6590 u47 47),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,Z2020,Z3382,Z5003⟩,⟨⟨(R u68 Z1012 68),(R (R Z7392 u46 46) u47 47),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R (R Z2316 u46 46) u47 47),Z3741,(R (R Z5240 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5718 u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1516,(R u120 (R u117 Z2780 117) 120),(R Z4742 u78 78)⟩,⟨⟨(R u65 Z415 65),(R Z6224 u47 47),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u68 Z1848 68),(R u57 (R u53 Z3116 53) 57),(R (R Z4882 u78 78) u109 109)⟩,⟨⟨Z740,(R Z6680 u47 47),Z740,Z740⟩,(R u120 Z2072 120),Z3451,(R Z5041 u112 112)⟩,⟨⟨Z1129,(R (R Z7479 u16 16) u46 46),Z1129,Z1129⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3861,(R Z5509 u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5809,(R u65 Z213 65),(R u65 Z213 65)⟩,(R u91 Z1591 91),(R u117 Z2843 117),(R Z4770 u78 78)⟩,⟨⟨(R u91 Z531 91),(R (R Z6336 u16 16) u46 46),(R u91 Z531 91),(R u91 Z531 91)⟩,(R u117 Z1903 117),(R Z3206 u122 122),(R Z4915 u86 86)⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z6878 u46 46) u47 47),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,(R u106 Z2177 106),Z3589,(R (R (R Z5120 u86 86) u96 96) u112 112)⟩,⟨⟨Z1178,(R Z7753 u64 64),Z1178,Z1178⟩,(R Z2608 u122 122),Z3886,(R Z5535 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5600 u96 96) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R u53 Z2724 53),Z4374⟩,⟨⟨Z307,(R Z5986 u92 92),Z307,Z307⟩,(R u65 Z1703 65),(R u120 Z2909 120),(R Z4825 u78 78)⟩,⟨⟨Z637,(R Z6482 u47 47),Z637,Z637⟩,Z1975,Z3339,(R Z4982 u96 96)⟩,⟨⟨(R u4 Z976 4),(R Z7269 u47 47),(R u4 Z976 4),(R u4 Z976 4)⟩,(R Z2238 u123 123),Z3684,(R Z5182 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5672 u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R Z1496 u89 89),(R u117 Z2748 117),(R Z4668 u112 112)⟩,⟨⟨(R u68 Z366 68),(R Z6090 u47 47),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1815,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z4854 u78 78)⟩,⟨⟨Z719,Z6630,Z719,Z719⟩,Z2025,Z3388,Z5011⟩,⟨⟨(R u53 Z1032 53),(R (R Z7433 u16 16) u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2321 u47 47),Z3760,(R Z5251 u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5725 u109 109) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1553,(R u117 Z2787 117),(R Z4749 u78 78)⟩,⟨⟨(R u65 Z431 65),(R Z6294 u16 16),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u68 Z1857 68),(R u121 (R u117 Z3142 117) 121),(R (R Z4888 u78 78) u112 112)⟩,⟨⟨Z747,(R (R Z6705 u47 47) u64 64),Z747,Z747⟩,(R u121 (R u106 Z2112 106) 121),Z3467,Z5056⟩,⟨⟨Z1146,(R Z7530 u64 64),Z1146,Z1146⟩,(R u57 (R u53 Z2512 53) 57),Z3874,(R Z5515 u96 96)⟩⟩,⟨⟨⟨Z225,(R (R Z5822 u109 109) u112 112),Z225,Z225⟩,Z1595,(R u117 Z2847 117),(R Z4775 u78 78)⟩,⟨⟨(R u4 Z554 4),(R (R Z6346 u16 16) u64 64),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1924,(R Z3233 u64 64),(R Z4924 u96 96)⟩,⟨⟨(R u1 Z814 1),(R (R Z6942 u16 16) u46 46),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R u106 Z2186 106) u122 122),Z3596,(R Z5129 u86 86)⟩,⟨⟨Z1183,(R (R Z7765 u46 46) u64 64),Z1183,Z1183⟩,Z2635,(R Z4043 u78 78),(R (R Z5559 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5618 u96 96) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1416 u26 26) u27 27) u60 60),(R u53 Z2735 53),Z4414⟩,⟨⟨Z328,Z6010,Z328,Z328⟩,(R u106 Z1746 106),(R u57 Z2916 57),(R (R Z4832 u78 78) u96 96)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z6510 u92 92),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,(R Z2001 u47 47),Z3353,(R Z4986 u96 96)⟩,⟨⟨(R u4 Z986 4),(R Z7290 u47 47),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2242,Z3726,Z5224⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5678,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1502,(R u117 Z2752 117),Z4729⟩,⟨⟨(R u68 Z373 68),Z6142,(R u68 Z373 68),(R u68 Z373 68)⟩,(R u4 Z1825 4),(R u57 Z3013 57),(R (R Z4869 u78 78) u112 112)⟩,⟨⟨Z732,Z6646,Z732,Z732⟩,Z2029,Z3415,Z5028⟩,⟨⟨(R u117 Z1065 117),(R (R Z7449 u16 16) u46 46),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2445,Z3786,(R (R Z5285 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5742,(R u1 Z176 1),(R u1 Z176 1)⟩,Z1561,(R u53 Z2819 53),(R (R (R Z4755 u78 78) u86 86) u96 96)⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z6310 u16 16),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,(R u68 Z1864 68),(R (R Z3179 u46 46) u64 64),(R Z4896 u78 78)⟩,⟨⟨Z751,(R Z6761 u47 47),Z751,Z751⟩,(R u121 Z2125 121),Z3539,(R Z5072 u86 86)⟩,⟨⟨Z1156,(R Z7651 u64 64),Z1156,Z1156⟩,(R u121 (R u117 Z2550 117) 121),Z3878,Z5523⟩⟩,⟨⟨⟨Z251,(R Z5846 u112 112),Z251,Z251⟩,Z1599,(R u120 Z2895 120),(R Z4779 u78 78)⟩,⟨⟨(R u4 Z566 4),Z6382,(R u4 Z566 4),(R u4 Z566 4)⟩,(R Z1949 u46 46),Z3247,(R Z4966 u96 96)⟩,⟨⟨Z877,(R Z7000 u64 64),Z877,Z877⟩,(R Z2210 u47 47),Z3618,(R (R Z5158 u86 86) u112 112)⟩,⟨⟨(R Z1206 u56 56),(R (R Z7827 u46 46) u47 47),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R Z2660 u123 123),(R Z4143 u86 86),(R Z5567 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5576,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u57 Z1253 57),Z2670,(R (R Z4159 u86 86) u109 109)⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z5954,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,(R (R Z1629 u16 16) u64 64),(R u120 Z2902 120),(R Z4815 u78 78)⟩,⟨⟨(R u68 Z590 68),Z6422,(R u68 Z590 68),(R u68 Z590 68)⟩,Z1965,(R u124 Z3291 124),(R Z4972 u112 112)⟩,⟨⟨(R Z938 u27 27),(R Z7136 u64 64),(R Z938 u27 27),(R Z938 u27 27)⟩,Z2220,Z3644,(R (R Z5170 u86 86) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5636 u96 96) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1471,(R u117 Z2740 117),Z4494⟩,⟨⟨(R u4 Z335 4),(R Z6028 u64 64),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1782,(R u57 Z2925 57),(R (R Z4842 u78 78) u112 112)⟩,⟨⟨Z660,(R Z6566 u64 64),Z660,Z660⟩,Z2012,Z3373,(R Z4995 u112 112)⟩,⟨⟨(R u68 Z1002 68),(R (R Z7306 u16 16) u64 64),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u124 Z2278 124),Z3737,Z5230⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5692 u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1510,(R u53 Z2761 53),(R Z4737 u78 78)⟩,⟨⟨(R u1 Z389 1),Z6210,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u4 Z1836 4),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R (R (R Z4876 u78 78) u109 109) u112 112)⟩,⟨⟨Z737,(R Z6672 u64 64),Z737,Z737⟩,(R u120 Z2062 120),Z3425,(R Z5035 u109 109)⟩,⟨⟨Z1098,(R (R Z7460 u16 16) u64 64),Z1098,Z1098⟩,(R (R Z2450 u109 109) u112 112),Z3823,(R Z5297 u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5800 u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,Z1569,(R u120 (R u117 Z2834 117) 120),(R (R Z4762 u78 78) u86 86)⟩,⟨⟨Z515,(R Z6326 u16 16),Z515,Z515⟩,(R u53 Z1888 53),Z3200,(R Z4912 u86 86)⟩,⟨⟨Z757,(R Z6844 u46 46),Z757,Z757⟩,(R u106 Z2171 106),Z3583,(R Z5113 u86 86)⟩,⟨⟨Z1167,(R Z7737 u46 46),Z1167,Z1167⟩,Z2599,Z3883,Z5530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5589 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u124 (R u120 Z2709 120) 124),(R Z4182 u86 86)⟩,⟨⟨Z303,(R Z5970 u16 16),Z303,Z303⟩,(R u65 Z1689 65),(R u120 Z2906 120),(R Z4820 u78 78)⟩,⟨⟨Z609,Z6466,Z609,Z609⟩,Z1971,Z3317,Z4978⟩,⟨⟨(R u91 Z961 91),(R Z7224 u47 47),(R u91 Z961 91),(R u91 Z961 91)⟩,Z2230,Z3675,(R (R Z5177 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5645 u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1476,(R u117 Z2744 117),Z4546⟩,⟨⟨(R u4 Z353 4),(R Z6042 u16 16),(R u4 Z353 4),(R u4 Z353 4)⟩,Z1808,(R u121 Z2939 121),(R (R Z4851 u78 78) u109 109)⟩,⟨⟨Z705,(R Z6592 u47 47),Z705,Z705⟩,Z2021,Z3384,(R Z5004 u109 109)⟩,⟨⟨(R u68 Z1015 68),(R (R Z7407 u16 16) u46 46),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R (R Z2318 u46 46) u47 47),Z3756,(R Z5245 u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5719,(R u68 Z168 68),(R u68 Z168 68)⟩,Z1520,(R u120 (R u117 Z2781 117) 120),(R (R Z4743 u78 78) u109 109)⟩,⟨⟨(R u65 Z418 65),(R Z6234 u16 16),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u68 Z1851 68),(R u57 (R u53 Z3122 53) 57),(R (R Z4883 u78 78) u112 112)⟩,⟨⟨Z741,(R (R Z6690 u46 46) u47 47),Z741,Z741⟩,(R Z2078 u112 112),Z3456,Z5046⟩,⟨⟨Z1134,(R (R (R Z7483 u16 16) u46 46) u47 47),Z1134,Z1134⟩,(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),Z3866,(R Z5512 u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5817 u109 109) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u91 Z1592 91),(R u117 Z2844 117),(R (R Z4771 u78 78) u96 96)⟩,⟨⟨(R u91 Z538 91),(R (R Z6338 u16 16) u47 47),(R u91 Z538 91),(R u91 Z538 91)⟩,(R u117 Z1907 117),(R Z3209 u122 122),(R Z4919 u86 86)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z6882 u47 47) u64 64),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,(R u106 Z2180 106),Z3591,(R (R Z5121 u86 86) u96 96)⟩,⟨⟨Z1179,(R Z7758 u64 64),Z1179,Z1179⟩,Z2613,(R Z4008 u78 78),Z5537⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5601 u96 96) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R u53 Z2725 53),(R Z4396 u112 112)⟩,⟨⟨Z315,Z5994,Z315,Z315⟩,Z1712,(R u120 Z2910 120),(R (R Z4829 u78 78) u96 96)⟩,⟨⟨Z639,(R Z6484 u47 47),Z639,Z639⟩,Z1977,Z3341,(R (R Z4983 u96 96) u109 109)⟩,⟨⟨(R u4 Z978 4),(R Z7275 u47 47),(R u4 Z978 4),(R u4 Z978 4)⟩,(R Z2239 u123 123),Z3691,(R Z5192 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5673 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R Z1498 u89 89),(R u117 Z2749 117),Z4690⟩,⟨⟨(R u68 Z367 68),(R Z6092 u47 47),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1816,(R u57 Z2951 57),(R Z4857 u78 78)⟩,⟨⟨Z722,Z6634,Z722,Z722⟩,Z2026,Z3390,(R Z5021 u109 109)⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z7440 u16 16) u46 46) u92 92),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u106 Z2391 106),Z3762,Z5266⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5733 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1555,Z2806,(R Z4750 u78 78)⟩,⟨⟨(R Z436 u89 89),(R Z6298 u16 16),(R Z436 u89 89),(R Z436 u89 89)⟩,(R u68 Z1859 68),(R u121 (R u117 Z3149 117) 121),(R Z4889 u78 78)⟩,⟨⟨Z748,(R (R Z6706 u47 47) u64 64),Z748,Z748⟩,(R u121 (R u106 Z2117 106) 121),Z3498,(R Z5059 u86 86)⟩,⟨⟨Z1151,Z7568,Z1151,Z1151⟩,(R u57 (R u53 Z2518 53) 57),Z3875,(R Z5516 u96 96)⟩⟩,⟨⟨⟨Z228,(R Z5837 u109 109),Z228,Z228⟩,(R u91 Z1596 91),(R u117 Z2848 117),(R (R Z4776 u78 78) u109 109)⟩,⟨⟨(R u4 Z555 4),(R (R Z6348 u16 16) u64 64),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1928,(R (R Z3234 u47 47) u64 64),(R Z4929 u109 109)⟩,⟨⟨(R u65 Z840 65),Z6961,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R u106 Z2187 106) u122 122),Z3613,(R (R Z5131 u86 86) u112 112)⟩,⟨⟨Z1184,(R (R Z7767 u47 47) u64 64),Z1184,Z1184⟩,Z2645,Z4104,(R Z5561 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5623 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R (R Z1418 u26 26) u27 27) u60 60),(R u53 Z2736 53),(R Z4422 u96 96)⟩,⟨⟨Z329,(R Z6018 u47 47),Z329,Z329⟩,(R u106 Z1749 106),(R u57 Z2917 57),(R (R Z4833 u78 78) u96 96)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z6524 u47 47) u92 92),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,Z2004,Z3355,(R Z4989 u96 96)⟩,⟨⟨(R u4 Z987 4),(R Z7297 u16 16),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2247,Z3727,Z5226⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5679,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1503,Z2753,Z4730⟩,⟨⟨(R u68 Z377 68),Z6146,(R u68 Z377 68),(R u68 Z377 68)⟩,(R u4 Z1827 4),(R u124 Z3095 124),(R Z4870 u78 78)⟩,⟨⟨Z733,Z6654,Z733,Z733⟩,Z2030,Z3417,(R (R Z5029 u109 109) u112 112)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7450 u16 16) u47 47),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2446,Z3787,(R Z5290 u109 109)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5745,(R u1 Z180 1),(R u1 Z180 1)⟩,Z1562,(R u53 Z2820 53),(R (R Z4757 u78 78) u86 86)⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z6312 u16 16),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,Z1871,(R Z3180 u64 64),(R Z4897 u78 78)⟩,⟨⟨Z752,(R Z6787 u16 16),Z752,Z752⟩,(R u106 Z2163 106),Z3540,(R (R Z5102 u86 86) u96 96)⟩,⟨⟨Z1158,(R (R Z7686 u47 47) u64 64),Z1158,Z1158⟩,(R u121 (R u117 Z2551 117) 121),Z3879,(R Z5524 u109 109)⟩⟩,⟨⟨⟨Z258,(R Z5852 u112 112),Z258,Z258⟩,(R Z1603 u96 96),(R u120 Z2896 120),(R Z4782 u78 78)⟩,⟨⟨(R u68 Z574 68),(R Z6390 u47 47),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1954,(R Z3258 u123 123),Z4967⟩,⟨⟨(R u90 Z899 90),(R (R Z7035 u47 47) u64 64),(R u90 Z899 90),(R u90 Z899 90)⟩,(R Z2212 u47 47),Z3619,(R Z5159 u86 86)⟩,⟨⟨(R Z1207 u56 56),(R (R Z7831 u47 47) u64 64),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R Z2661 u123 123),(R Z4146 u86 86),(R Z5570 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17202 ok17202)
