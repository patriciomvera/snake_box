import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s34538 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 7674674279463350894614) (lf 90117)) (node (lf 1035920284480454790) (lf 11677581358) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 52232104501263) (lf 117654455763022) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194287) (lf 1022435875957178438) (lf 16175194287) (lf 16175194287))) (node (node (lf 1646737) (lf 131950321729590) (lf 6789149504627947126816) (lf 1646737)) (node (lf 97318524510351) (lf 12080382004) (lf 97318524510351) (lf 97318524510351)) (node (lf 1761367) (lf 9372081016405773746266) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 1044953870201716748) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 119855693889626) (lf 990882084149493796) (lf 14161207443)) (node (lf 34638441930791) (lf 119853479051318) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810525) (lf 1022439171136667668) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 8191183109130111352846) (lf 3195157) (lf 3195157))) (node (node (lf 14832377997) (lf 138550008840236) (lf 990896377800671292) (lf 14832377997)) (node (lf 1564849) (lf 14227767374) (lf 1564849) (lf 1564849)) (node (lf 13208400242012121219110) (lf 127558583877668) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408215) (lf 7674674278363839266836) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1204359) (lf 1080958477495304236) (lf 1044939577221431318) (lf 1204359)) (node (lf 15637749925) (lf 1135002771931119662) (lf 15637749925) (lf 15637749925)) (node (lf 131955422724240) (lf 8043744303011894837332) (lf 131955422724240) (lf 131955422724240)) (node (lf 16174948529) (lf 1022439175700070488) (lf 16174948529) (lf 16174948529))) (node (node (lf 11476885643) (lf 1105998) (lf 7969822190140798730272) (lf 11476885643)) (node (lf 62125695688749) (lf 963869282746941492) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804653068487) (lf 1144052852273938552) (lf 135804653068487) (lf 135804653068487)) (node (lf 1040507) (lf 7010438366023221690382) (lf 1040507) (lf 1040507))) (node (node (lf 1237015) (lf 139647037456484) (lf 8191210143922015158310) (lf 1237015)) (node (lf 12416622761) (lf 1144046255204073526) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 1022438071759241238) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309861) (lf 1044942875219492878) (lf 3309861) (lf 3309861))) (node (node (lf 6375612431) (lf 9298122878036193493036) (lf 8191291221909447508030) (lf 6375612431)) (node (lf 8338874188302428700867) (lf 14228062292) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893003) (lf 1022431476434206768) (lf 893003) (lf 893003)) (node (lf 3514795) (lf 1044953870738587668) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1351813) (lf 95666437914670) (lf 720660606801412122) (lf 1351813)) (node (lf 12550791339) (lf 1144009971320225838) (lf 12550791339) (lf 12550791339)) (node (lf 14698569875) (lf 1144030862041186388) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 6493929530858903093260) (lf 2007251) (lf 2007251))) (node (node (lf 95667109314694) (lf 1106040) (lf 1044942876427452448) (lf 95667109314694)) (node (lf 8855234388183685070992) (lf 12482723894) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526963769417) (lf 1022435872064864268) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529118) (lf 7674539167076483022862) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3825475609) (lf 98967589650476) (lf 999895880608219184) (lf 3825475609)) (node (lf 1126004372998078618) (lf 963872580610670650) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139652943790294) (lf 1022438072027676698) (lf 139652943790294) (lf 139652943790294)) (node (lf 3473719) (lf 7010438369321756573716) (lf 3473719) (lf 3473719))) (node (node (lf 6509830161) (lf 1144008871808794668) (lf 1044949476047454278) (lf 6509830161)) (node (lf 127008023044291) (lf 139652607492186) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056431) (lf 127558584041528) (lf 2056431) (lf 2056431)) (node (lf 3408241) (lf 6125039690877872898070) (lf 3408241) (lf 3408241)))) (node (node (node (lf 335889) (lf 1080962875541815348) (lf 1044936278954934298) (lf 335889)) (node (lf 130304007577741) (lf 98962489393204) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330785989) (lf 1144031961552814166) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131093) (lf 8191093036038052151308) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805715085) (lf 981901273039798279) (lf 7010510435711887654948) (lf 10805715085)) (node (lf 33538930286613) (lf 17046683702) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961290) (lf 1022439170734014478) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227907) (lf 7674584203072756809742) (lf 3227907) (lf 3227907))) (node (node (lf 12550627475) (lf 94566053494828) (lf 7674701319752812838968) (lf 12550627475)) (node (lf 4228341807) (lf 981886979791339578) (lf 4228341807) (lf 4228341807)) (node (lf 12986944728738600517664) (lf 1022438072430329888) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3350935) (lf 7969714097152671875092) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414891845003001860) (lf 981880382318624814) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270277) (lf 16107110512) (lf 14564270277) (lf 14564270277)) (node (lf 16175177901) (lf 1130517868430622782) (lf 16175177901) (lf 16175177901)) (node (lf 3473785) (lf 747680005542428694) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548871) (lf 94566925910060) (lf 1044936278686498838) (lf 548871)) (node (lf 2751782949) (lf 11677728814) (lf 2751782949) (lf 2751782949)) (node (lf 53331750412361) (lf 119853210615886) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 127558584156230) (lf 1974385) (lf 1974385))) (node (node (lf 7379454317793767374980) (lf 139646903238710) (lf 8191102054232423186464) (lf 7379454317793767374980)) (node (lf 131403519221903) (lf 138550545711156) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232641372183) (lf 139646433263712) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 5903624714399380570126) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 9060515936) (lf 7674728330355460833316) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 126450683084854) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057749) (lf 1022405086409916438) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326229) (lf 990869989521588238) (lf 3326229) (lf 3326229))) (node (node (lf 120957017735316) (lf 1135001672419491884) (lf 990906273405468732) (lf 120957017735316)) (node (lf 1515681) (lf 819278) (lf 1515681) (lf 1515681)) (node (lf 9076870068535266394310) (lf 1022421580158320678) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359067) (lf 855765297222090772) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335435) (lf 1135001672419213319) (lf 1044943975268007958) (lf 1335435)) (node (lf 8560118009301034123428) (lf 8855392014166615818286) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107603027) (lf 963886876543598676) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 1130525567025397852) (lf 958547) (lf 958547))) (node (node (lf 9887652990688889487364) (lf 14228185172) (lf 936836688792485920) (lf 9887652990688889487364)) (node (lf 11216124826914795094032) (lf 981883681524891700) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8191327264458147414166) (lf 1022399588180606988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089211) (lf 7969669057857863204878) (lf 2089211) (lf 2089211))) (node (node (lf 83573018345606) (lf 1144046255673950320) (lf 8191291208715307974694) (lf 83573018345606)) (node (lf 34638710399003) (lf 12482887738) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523620447) (lf 127558583762966) (lf 8523620447) (lf 8523620447)) (node (lf 3408175) (lf 8117504219226196017166) (lf 3408175) (lf 3408175))) (node (node (lf 6375563287) (lf 981879284820557868) (lf 1044953873557159998) (lf 6375563287)) (node (lf 11953940559313576148996) (lf 14362083414) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909387) (lf 1130525564072607792) (lf 909387) (lf 909387)) (node (lf 3457381) (lf 5903651740395191353366) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 98965106638900) (lf 8191075029336124031002) (lf 188423)) (node (lf 6862972516324592599178) (lf 9298194936729743179822) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132995625029) (lf 1144030862041350228) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023635) (lf 1044917586317459468) (lf 2023635) (lf 2023635))) (node (node (lf 3288473615) (lf 17046757502) (lf 1044943975939096608) (lf 3288473615)) (node (lf 3959873587) (lf 1135009369000722486) (lf 3959873587) (lf 3959873587)) (node (lf 119311441764505) (lf 127558583681036) (lf 119311441764505) (lf 119311441764505)) (node (lf 115457101795695841518534718) (lf 1044919785474965518) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805780631) (lf 8043591158634331406380) (lf 1044939578966261808) (lf 10805780631)) (node (lf 33539064504365) (lf 1080966172667134010) (lf 33539064504365) (lf 33539064504365)) (node (lf 17047478486) (lf 127558583795738) (lf 17047478486) (lf 17047478486)) (node (lf 3277113) (lf 1044917586854330388) (lf 3277113) (lf 3277113))) (node (node (lf 2617548835) (lf 98967723868206) (lf 1044957172628963398) (lf 2617548835)) (node (lf 1646665) (lf 983136) (lf 1646665) (lf 1646665)) (node (lf 1859755) (lf 124807723647036) (lf 1859755) (lf 1859755)) (node (lf 3506545) (lf 7010483406417541988374) (lf 3506545) (lf 3506545)))) (node (node (node (lf 598057) (lf 1144013270325116980) (lf 7969849208440028119066) (lf 598057)) (node (lf 8707655931444491223180) (lf 1144013269854765108) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510599237781) (lf 119853479100506) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389566517) (lf 6789194529629104635916) (lf 8389566517) (lf 8389566517))) (node (node (lf 14027202705) (lf 1080980467727859796) (lf 7010555471708161441828) (lf 14027202705)) (node (lf 93091568025198314593337364) (lf 6711525430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825607806998102042) (lf 1022407285298987028) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178761) (lf 8117315068041846112270) (lf 3178761) (lf 3178761))) (node (node (lf 14698373275) (lf 837764093925867564) (lf 7969876246530466807864) (lf 14698373275)) (node (lf 69823216672815) (lf 102261293056058) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859683) (lf 127558583844896) (lf 1859683) (lf 1859683)) (node (lf 3260741) (lf 7010501419716539875348) (lf 3260741) (lf 3260741))) (node (node (lf 6641602578041397330052) (lf 95665565122606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638143177) (lf 17046683768) (lf 15638143177) (lf 15638143177)) (node (lf 7584211047) (lf 1022438074443595838) (lf 7584211047) (lf 7584211047)) (node (lf 3375485) (lf 8117315072439892623382) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286739) (lf 11543085063) (lf 936831191234347030) (lf 286739)) (node (lf 3825541157) (lf 138550143057966) (lf 3825541157) (lf 3825541157)) (node (lf 62128917192777) (lf 1135026961187029070) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194321) (lf 1130524466708447312) (lf 16175194321) (lf 16175194321))) (node (node (lf 1812062219) (lf 102263641718842) (lf 7010555469509138186272) (lf 1812062219)) (node (lf 131403384938639) (lf 7896161325630509187124) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038389123694614) (lf 1135039055815114848) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 8191020979543525720078) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981059645284720644) (lf 8926462048) (lf 1044931881713664038) (lf 10182981059645284720644)) (node (lf 31339772813353) (lf 126450683117622) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353237) (lf 124804636573718) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 7674701296663068655630) (lf 3522847) (lf 3522847))) (node (node (lf 2214813719) (lf 954857685445673004) (lf 999917870841004092) (lf 2214813719)) (node (lf 4765294659) (lf 16912449614) (lf 4765294659) (lf 4765294659)) (node (lf 131957033582792) (lf 972868785621631014) (lf 131957033582792) (lf 131957033582792)) (node (lf 3490139) (lf 7674701299961603538964) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597603) (lf 95666571755566) (lf 8117540252421261557782) (lf 1597603)) (node (lf 3154468899) (lf 981880382721572910) (lf 3154468899) (lf 3154468899)) (node (lf 14430150867) (lf 981901275053113428) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 5903597691702104670220) (lf 974899) (lf 974899))) (node (node (lf 11610988683) (lf 1089632) (lf 127554086731808) (lf 11610988683)) (node (lf 11879702697) (lf 1080962874132398132) (lf 11879702697) (lf 11879702697)) (node (lf 9076798001593970114710) (lf 1022408384273760268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68726792364093) (lf 5903651735997144842254) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1253401) (lf 1144052852743716988) (lf 8191345251910836518950) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 12483035194) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364451407) (lf 1022418280818081818) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260721) (lf 1044953870335934478) (lf 3260721) (lf 3260721))) (node (node (lf 4228046863) (lf 1080958476085887020) (lf 7674737355146901635140) (lf 4228046863)) (node (lf 116561454579844) (lf 14362280022) (lf 116561454579844) (lf 116561454579844)) (node (lf 614443) (lf 882806688678707256) (lf 614443) (lf 614443)) (node (lf 3424615) (lf 7010456384819777716246) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1237127) (lf 98964972617780) (lf 1044926383350136858) (lf 1237127)) (node (lf 33538393350157) (lf 1135002771931463726) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132995510293) (lf 8855419057754612645974) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056371) (lf 6789122472035066576908) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 9060515918) (lf 1044949473497317408) (lf 5435957261)) (node (lf 12148170915) (lf 14362001462) (lf 12148170915) (lf 12148170915)) (node (lf 119311374549144) (lf 1022408384407977998) (lf 119311374549144) (lf 119311374549144)) (node (lf 17114718431) (lf 720654009731645454) (lf 17114718431) (lf 17114718431))) (node (node (lf 12416393365) (lf 8855247897879028072492) (lf 8191327243009885143088) (lf 12416393365)) (node (lf 1423171021246464044) (lf 954865382027067450) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332690018385) (lf 1022418281220735008) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440955) (lf 1044919785877618708) (lf 3440955) (lf 3440955))) (node (node (lf 11476983971) (lf 810743596881182766) (lf 8191345275000580702288) (lf 11476983971)) (node (lf 5436416069) (lf 16107044964) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 120952923586620) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3473779) (lf 8117288050842128351254) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1384583) (lf 1089590) (lf 1044949473094664218) (lf 1384583)) (node (lf 1433647) (lf 837768493180338228) (lf 1433647) (lf 1433647)) (node (lf 134705007206597) (lf 1144034160576036954) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549845) (lf 1044931879968833548) (lf 16980549845) (lf 16980549845))) (node (node (lf 1812111379) (lf 981902375437156438) (lf 7010591500505180471332) (lf 1812111379)) (node (lf 134702591025317) (lf 139646433083446) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510733373595) (lf 124804502355988) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 7674638246268285353998) (lf 3293449) (lf 3293449))) (node (node (lf 10805797013) (lf 11543363628) (lf 1044949475107930168) (lf 10805797013)) (node (lf 17114325179) (lf 1144016568389992506) (lf 17114325179) (lf 17114325179)) (node (lf 1859779) (lf 124805576097828) (lf 1859779) (lf 1859779)) (node (lf 3457359) (lf 1044925283435839508) (lf 3457359) (lf 3457359))) (node (node (lf 810742502202318980) (lf 837765193437495342) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 6107521091) (lf 116554675683406) (lf 6107521091) (lf 6107521091)) (node (lf 8523735143) (lf 1022425980218163268) (lf 8523735143) (lf 8523735143)) (node (lf 3473789) (lf 792716001816215574) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204357) (lf 981879285692973100) (lf 7674701301061115166742) (lf 1204357)) (node (lf 12416524455) (lf 95663954706478) (lf 12416524455) (lf 12416524455)) (node (lf 16107839688) (lf 139646433230926) (lf 16107839688) (lf 16107839688)) (node (lf 16175177905) (lf 990910671921840216) (lf 16175177905) (lf 16175177905))) (node (node (lf 13624254603) (lf 1080966174076698682) (lf 1044931881311010848) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 954862085102796852) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122610110881943) (lf 139646433427556) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466033208) (lf 6124994650483552600078) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12147957909) (lf 126450683117575) (lf 990883183661121574) (lf 12147957909)) (node (lf 66524279119913) (lf 139646433263670) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332690034767) (lf 1022431474689376278) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178789) (lf 1044939576684560398) (lf 3178789) (lf 3178789))) (node (node (lf 2214780943) (lf 9371900847131911159852) (lf 7674728344649111994430) (lf 2214780943)) (node (lf 14161584323) (lf 14227865684) (lf 14161584323) (lf 14161584323)) (node (lf 1080992019110232232) (lf 1022418282294476848) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3408225) (lf 8191246162823429537812) (lf 3408225) (lf 3408225)))) (node (node (node (lf 303109) (lf 95666571952174) (lf 1044956069896093718) (lf 303109)) (node (lf 11611234467) (lf 9371927869829187059758) (lf 11611234467) (lf 11611234467)) (node (lf 14698602707) (lf 1080980466318442580) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 1044913188270882828) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5301985295) (lf 1106020) (lf 8191210140623480274976) (lf 5301985295)) (node (lf 11879686289) (lf 1144013269855141940) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 1022421578413490188) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020088513050138345532) (lf 693632411967373326) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5972893719) (lf 783720899605282860) (lf 1044936280431329328) (lf 5972893719)) (node (lf 105015911276699) (lf 12483231802) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376054863) (lf 1022424877887946778) (lf 6376054863) (lf 6376054863)) (node (lf 3473717) (lf 5682272796012252938260) (lf 3473717) (lf 3473717))) (node (node (lf 10551960982613844508686) (lf 1144008871808630828) (lf 1044949475913236548) (lf 10551960982613844508686)) (node (lf 98530627489893313900199942) (lf 14630551642) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056429) (lf 1022435875017654328) (lf 2056429) (lf 2056429)) (node (lf 3457387) (lf 7969687076654419230742) (lf 3457387) (lf 3457387)))) (node (node (node (lf 139271) (lf 98964972765236) (lf 7969786158045244817434) (lf 139271)) (node (lf 97318390292621) (lf 12080037940) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400518164) (lf 1035945568885276758) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9224480056518695862450) (lf 6789140486433576091660) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9731956877) (lf 9060679758) (lf 8191345248612301635616) (lf 9731956877)) (node (lf 837768498751226002) (lf 15435874358) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52233044189211) (lf 1022425976594284558) (lf 52233044189211) (lf 52233044189211)) (node (lf 2089213) (lf 7969714093854136991758) (lf 2089213) (lf 2089213))) (node (node (lf 14564139161) (lf 837764092583657516) (lf 855785088431390776) (lf 14564139161)) (node (lf 1564735) (lf 8043744288718243676218) (lf 1564735) (lf 1564735)) (node (lf 53332555800609) (lf 1022425977802244128) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195197) (lf 6789122476433113088020) (lf 3195197) (lf 3195197))) (node (node (lf 1351717) (lf 9371756733043346669614) (lf 1044956074325278808) (lf 1351717)) (node (lf 14027399367) (lf 131956831289446) (lf 14027399367) (lf 14027399367)) (node (lf 7584194605) (lf 138003608223804) (lf 7584194605) (lf 7584194605)) (node (lf 3375481) (lf 738672806287671318) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1384581) (lf 116557158711350) (lf 6789140497428692369440) (lf 1384581)) (node (lf 34637770711055) (lf 12080234548) (lf 34637770711055) (lf 34637770711055)) (node (lf 9003002018649834406036) (lf 1144034160576069722) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523817079) (lf 999876089398919180) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 119855693693018) (lf 1044936279626022948) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 1080981565829988406) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675162) (lf 1022431474555158548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260685) (lf 1044931880103051278) (lf 3260685) (lf 3260685))) (node (node (lf 14832328853) (lf 11543511084) (lf 8191345261806441168952) (lf 14832328853)) (node (lf 12819308721) (lf 9298239979323086733370) (lf 12819308721) (lf 12819308721)) (node (lf 13134604257418382426148) (lf 1022435873675477028) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391829) (lf 7674638249566820237332) (lf 3391829) (lf 3391829))) (node (node (lf 127005338443943) (lf 8855274920576303972398) (lf 127005338443943) (lf 127005338443943)) (node (lf 119860392116362) (lf 1135023662652096590) (lf 119860392116362) (lf 119860392116362)) (node (lf 8523735087) (lf 1022439174357893188) (lf 8523735087) (lf 8523735087)) (node (lf 3383707) (lf 8191147084731138834454) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90119) (lf 3539327) (lf 7969822184643240591382) (lf 90119)) (node (lf 1035923583082487942) (lf 116559910174766) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100949364644900102929465358) (lf 1080981565829988430) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718439) (lf 1022438074980466758) (lf 17114718439) (lf 17114718439))) (node (node (lf 1384601) (lf 8926462006) (lf 7010510433512864399392) (lf 1384601)) (node (lf 105015240155303) (lf 12080414772) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232775721031) (lf 126450683117664) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 8191345237617185357836) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 1135026961925505114) (lf 999889283538452516) (lf 12013756563)) (node (lf 34638441930775) (lf 119854821228598) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332555817045) (lf 1130525562193559572) (lf 53332555817045) (lf 53332555817045)) (node (lf 3227925) (lf 1044936278149627918) (lf 3227925) (lf 3227925))) (node (node (lf 14832279693) (lf 139649520484396) (lf 999903577189630012) (lf 14832279693)) (node (lf 1564833) (lf 14362001486) (lf 1564833) (lf 1564833)) (node (lf 108203214782563297027211302) (lf 1022413883576811558) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424599) (lf 7969822183543728963604) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335431) (lf 1080958476085460999) (lf 8191237156723686408214) (lf 1335431)) (node (lf 12416589993) (lf 1144009971320078382) (lf 12416589993) (lf 12416589993)) (node (lf 131955422724240) (lf 963886874932985940) (lf 131955422724240) (lf 131955422724240)) (node (lf 8892402629997261095088) (lf 1130525566756962392) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13624369291) (lf 14227767301) (lf 8191183119025716002848) (lf 13624369291)) (node (lf 62125695688745) (lf 963869284357554228) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976533143) (lf 124807724097604) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007707) (lf 7231799294908138962958) (lf 1007707) (lf 1007707))) (node (node (lf 47832447000599) (lf 1080990363466727526) (lf 1044939578295173158) (lf 47832447000599)) (node (lf 12416622745) (lf 138546787582006) (lf 12416622745) (lf 12416622745)) (node (lf 6510338135) (lf 1130524462816133142) (lf 6510338135) (lf 6510338135)) (node (lf 3162407) (lf 7969885230639977381902) (lf 3162407) (lf 3162407))) (node (node (lf 6375858209) (lf 9371909854331165917228) (lf 1044949475510583358) (lf 6375858209)) (node (lf 1613893) (lf 138552693194836) (lf 1613893) (lf 1613893)) (node (lf 892971) (lf 1022435874480783408) (lf 892971) (lf 892971)) (node (lf 3375461) (lf 8191345242015231868948) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1613957) (lf 95666438078510) (lf 7010483408616565243930) (lf 1613957)) (node (lf 11745452171) (lf 95665565499438) (lf 11745452171) (lf 11745452171)) (node (lf 1744981) (lf 1080980466855444564) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 675616913946230796) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 16912523388) (lf 7674737335355692335136) (lf 1187857)) (node (lf 1466419) (lf 102259816349750) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 1022438071088152588) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544902529086) (lf 7969687072256372719630) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972959257) (lf 810742496161595436) (lf 127555160473648) (lf 5972959257)) (node (lf 1126004372998013082) (lf 981886979388588090) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14967062742) (lf 1130524463084568602) (lf 14967062742) (lf 14967062742)) (node (lf 3178809) (lf 7674521155976508391444) (lf 3178809) (lf 3178809))) (node (node (lf 1297089471455625232) (lf 9372080991117006307372) (lf 8191327255104513048646) (lf 1297089471455625232)) (node (lf 963880284776317062) (lf 819296) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958091) (lf 104460248924220) (lf 1958091) (lf 1958091)) (node (lf 3441009) (lf 6493974572352735019030) (lf 3441009) (lf 3441009)))) (node (node (node (lf 598033) (lf 98964972961844) (lf 936833390257602586) (lf 598033)) (node (lf 130303739076749) (lf 1080962874132054068) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785941) (lf 1080981566367072342) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131061) (lf 6494001588452941152268) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879456909) (lf 116557158809684) (lf 1044926384021225508) (lf 11879456909)) (node (lf 31339638464533) (lf 116553870327862) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961242) (lf 1130525561790906382) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3416479) (lf 1044925283033186318) (lf 3416479) (lf 3416479))) (node (node (lf 14698111123) (lf 1135001672419295276) (lf 8117423177522647384120) (lf 14698111123)) (node (lf 69823216705583) (lf 981886980059775034) (lf 69823216705583) (lf 69823216705583)) (node (lf 12986944728738600452128) (lf 1130524463487221792) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3547567) (lf 8191075026037589147668) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552483) (lf 95663954509870) (lf 95119098552483) (lf 95119098552483)) (node (lf 15638012101) (lf 138554572243056) (lf 15638012101) (lf 15638012101)) (node (lf 16980484269) (lf 972881979761164350) (lf 16980484269) (lf 16980484269)) (node (lf 3506553) (lf 7010510428015306260502) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 155659) (lf 94567060127788) (lf 855766396733718550) (lf 155659)) (node (lf 3288670247) (lf 11677761582) (lf 3288670247) (lf 3288670247)) (node (lf 62127843434569) (lf 119853479051342) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722499121) (lf 1022435876628267088) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1138699) (lf 139647037456438) (lf 1044926383752790048) (lf 1138699)) (node (lf 96218744414351) (lf 139650057355316) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151174) (lf 1080990361923141728) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 6493920524759159963662) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836929063844724740) (lf 126452897726560) (lf 1044949473765752868) (lf 10182836929063844724740)) (node (lf 93696104730989123407855638) (lf 131948912312374) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766869) (lf 1022408384944848918) (lf 139103053766869) (lf 139103053766869)) (node (lf 3162391) (lf 999877188910546958) (lf 3162391) (lf 3162391))) (node (node (lf 120957017735308) (lf 1144008871808450604) (lf 999913472794427452) (lf 120957017735308)) (node (lf 1450145) (lf 15435874382) (lf 1450145) (lf 1450145)) (node (lf 9076870068535266394278) (lf 1022424878693253158) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391835) (lf 936830091722719252) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 1144008872278605868) (lf 7969930271034297679894) (lf 1597579)) (node (lf 1400875) (lf 9298113871936450363438) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 9371909876321398472788) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 127558584336476) (lf 958515) (lf 958515))) (node (node (lf 1206973497100812292) (lf 14362402902) (lf 972865486348320800) (lf 1206973497100812292)) (node (lf 11216124826914660876304) (lf 9371927873127721943092) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061571222) (lf 1022401787203895308) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056411) (lf 8117243010447808053262) (lf 2056411) (lf 2056411))) (node (node (lf 963853893275631750) (lf 1144046255808168048) (lf 1044949473899970598) (lf 963853893275631750)) (node (lf 32439015923739) (lf 116560715481146) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909938767) (lf 1022405086678351898) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457327) (lf 8191291195521168441358) (lf 3457327) (lf 3457327))) (node (node (lf 4228079631) (lf 9298140892434703007788) (lf 8191345265104976052286) (lf 4228079631)) (node (lf 117111478853827) (lf 14362116182) (lf 117111478853827) (lf 117111478853827)) (node (lf 909355) (lf 127558583975984) (lf 909355) (lf 909355)) (node (lf 3506533) (lf 6493947550754970746902) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 837768495663366196) (lf 1044923084815204378) (lf 319495)) (node (lf 1417261) (lf 9371981913024715604014) (lf 1417261) (lf 1417261)) (node (lf 51133264076869) (lf 9372081013107238862932) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023603) (lf 6493947545257412608012) (lf 2023603) (lf 2023603))) (node (node (lf 5435957263) (lf 117656804573262) (lf 7969930276531855818784) (lf 5435957263)) (node (lf 3691405347) (lf 1144016568389681206) (lf 3691405347) (lf 3691405347)) (node (lf 119311374647496) (lf 1022399588314824718) (lf 119311374647496) (lf 119311374647496)) (node (lf 17114783983) (lf 6125039686479826386958) (lf 17114783983) (lf 17114783983))) (node (node (lf 12416393367) (lf 810742497369554988) (lf 7969930285327948841008) (lf 12416393367)) (node (lf 68723570860085) (lf 102262635085882) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051161) (lf 1022407286104293408) (lf 53332690051161) (lf 53332690051161)) (node (lf 3309881) (lf 5903651739295679725588) (lf 3309881) (lf 3309881))) (node (node (lf 11208532131) (lf 810743595673223214) (lf 8117540284307098763344) (lf 11208532131)) (node (lf 4899528773) (lf 16912449632) (lf 4899528773) (lf 4899528773)) (node (lf 2056395) (lf 124807857881148) (lf 2056395) (lf 2056395)) (node (lf 3359091) (lf 7231844335302459260950) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79791760605869320014184452) (lf 1144013269854748679) (lf 8191210137324945391642) (lf 79791760605869320014184452)) (node (lf 1062946280693907596) (lf 102266661453876) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 134704738771141) (lf 1035947767908532314) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852564565) (lf 7010555458514021908492) (lf 7852564565) (lf 7852564565))) (node (node (lf 7674638256168252850316) (lf 116557159006292) (lf 8191147092427720228900) (lf 7674638256168252850316)) (node (lf 93091568025196665124454420) (lf 126450682937398) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610379350227) (lf 1022408384810631188) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211529) (lf 8191102044336818536462) (lf 3211529) (lf 3211529))) (node (node (lf 120409073868947) (lf 837764095133827116) (lf 8117450199120411656248) (lf 120409073868947)) (node (lf 8523341879) (lf 1035930175722487866) (lf 8523341879) (lf 8523341879)) (node (lf 827491) (lf 1022408385884373028) (lf 827491) (lf 827491)) (node (lf 3342661) (lf 7674584206371291693076) (lf 3342661) (lf 3342661))) (node (node (lf 774711505958748292) (lf 1135002771930923054) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8560262142083443769540) (lf 139654889193596) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523751535) (lf 1022439173955239998) (lf 8523751535) (lf 8523751535)) (node (lf 3391869) (lf 8191102048734865047574) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548883) (lf 11543830572) (lf 972859988790181910) (lf 548883)) (node (lf 3825606697) (lf 139649654702126) (lf 3825606697) (lf 3825606697)) (node (lf 62128917192721) (lf 1144034160575987790) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194289) (lf 1022439175163199568) (lf 16175194289) (lf 16175194289))) (node (node (lf 9597722763) (lf 954865384510095418) (lf 7231916398394055458848) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 954862083492184116) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122610110882003) (lf 1144046255204073568) (lf 122610110882003) (lf 122610110882003)) (node (lf 1693419988264583256) (lf 1044916486940033038) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12147925139) (lf 138547525812320) (lf 7674674288259443916838) (lf 12147925139)) (node (lf 66524279136309) (lf 131948912345142) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553297944788) (lf 137998776107030) (lf 138553297944788) (lf 138553297944788)) (node (lf 3211553) (lf 7969849201842958352398) (lf 3211553) (lf 3211553))) (node (node (lf 2214813711) (lf 8855392013067104190508) (lf 127557845057596) (lf 2214813711)) (node (lf 5570601027) (lf 17046683726) (lf 5570601027) (lf 5570601027)) (node (lf 131957033582760) (lf 1022438072832983078) (lf 131957033582760) (lf 131957033582760)) (node (lf 3539291) (lf 8191210134026410508308) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7158066364012550996100) (lf 837765197128482862) (lf 8191327228716233981974) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 8855419035764380090414) (lf 3959808043) (lf 3959808043)) (node (lf 14698586323) (lf 9298140914424935563348) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 6493893502061884063756) (lf 811091) (lf 811091))) (node (node (lf 11611021453) (lf 786439) (lf 7674701306558673305632) (lf 11611021453)) (node (lf 11879702673) (lf 1135006070466150452) (lf 11879702673) (lf 11879702673)) (node (lf 1777753) (lf 1022413881831981068) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347548) (lf 6125012664882062114830) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1677910037) (lf 783720896786710572) (lf 1044956070969835558) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 12483067962) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6376087631) (lf 124804905009178) (lf 6376087631) (lf 6376087631)) (node (lf 3309873) (lf 8191345238716696985614) (lf 3309873) (lf 3309873))) (node (node (lf 6375530511) (lf 1135001672419639340) (lf 8191246189211708604484) (lf 6375530511)) (node (lf 116561655931012) (lf 138552827412566) (lf 116561655931012) (lf 116561655931012)) (node (lf 109412288176133264657432618) (lf 1022424879901212728) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457383) (lf 7231817313704694988822) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 954862085975212084) (lf 6789194537325686030362) (lf 1368199)) (node (lf 33538124849165) (lf 1144009971320422446) (lf 33538124849165) (lf 33538124849165)) (node (lf 102762974726248130400632900) (lf 981902374564741206) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859795) (lf 7674566187574735667212) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 126452897726542) (lf 8117540257918819696672) (lf 3288604689)) (node (lf 12148170899) (lf 14630469686) (lf 12148170899) (lf 12148170899)) (node (lf 119311240331416) (lf 1022413881966198798) (lf 119311240331416) (lf 119311240331416)) (node (lf 17114718399) (lf 7010483402019495477262) (lf 17114718399) (lf 17114718399))) (node (node (lf 14563877013) (lf 810742498980167724) (lf 1044953872617635888) (lf 14563877013)) (node (lf 1423205656064114740) (lf 8855392020763685584954) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 53332690018337) (lf 124805307662368) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473723) (lf 6051252713483388846100) (lf 3473723) (lf 3473723))) (node (node (lf 12013854883) (lf 8855247898978539700270) (lf 1044956073788407888) (lf 12013854883)) (node (lf 5973286981) (lf 983140) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 124809334456380) (lf 1941613) (lf 1941613)) (node (lf 3506547) (lf 8191075027137100775446) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1646727) (lf 1105974) (lf 8191345245313766752282) (lf 1646727)) (node (lf 34637904994343) (lf 8855274923874838855732) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510330671253) (lf 1035947767908565082) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549813) (lf 1044936278015410188) (lf 16980549813) (lf 16980549813))) (node (node (lf 3422724115) (lf 117656804655190) (lf 7674674287159932289060) (lf 3422724115)) (node (lf 828761849185206420) (lf 116554675683382) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610245066907) (lf 1022421578950361108) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 7969786151448175050766) (lf 3326217) (lf 3326217))) (node (node (lf 10805797005) (lf 116559775957036) (lf 8117540271112959230008) (lf 10805797005)) (node (lf 17114325167) (lf 1080966172667314234) (lf 17114325167) (lf 17114325167)) (node (lf 1859747) (lf 1022424878559035428) (lf 1859747) (lf 1859747)) (node (lf 3244369) (lf 6494001592850987663380) (lf 3244369) (lf 3244369))) (node (node (lf 1368103) (lf 8043618181331607306286) (lf 1368103) (lf 1368103)) (node (lf 6107521035) (lf 1035944469373550670) (lf 6107521035) (lf 6107521035)) (node (lf 7449927759) (lf 1022431477776384068) (lf 7449927759) (lf 7449927759)) (node (lf 3506557) (lf 7010555464011580047382) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335429) (lf 94566926254124) (lf 7969849206241004863510) (lf 1335429)) (node (lf 15637749927) (lf 1035923578652573742) (lf 15637749927) (lf 15637749927)) (node (lf 14027391120) (lf 1135039055815114830) (lf 14027391120) (lf 14027391120)) (node (lf 16175145169) (lf 1022438076188426328) (lf 16175145169) (lf 16175145169))) (node (node (lf 10403045515) (lf 102263507845178) (lf 828750296393383968) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 9298113875234985246772) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441649815) (lf 9372026979807314968678) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693419988264353848) (lf 6493929531958414721038) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14295441557) (lf 131950321729636) (lf 127554489384998) (lf 14295441557)) (node (lf 66524279119897) (lf 126451891093558) (lf 66524279119897) (lf 66524279119897)) (node (lf 69825498701915) (lf 1130517865746268182) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195173) (lf 7305793436785970806798) (lf 3195173) (lf 3195173))) (node (node (lf 4228128791) (lf 8043744281021662281772) (lf 8191246185913173721150) (lf 4228128791)) (node (lf 13624729795) (lf 14227898452) (lf 13624729795) (lf 13624729795)) (node (lf 131957033337000) (lf 124806381404208) (lf 131957033337000) (lf 131957033337000)) (node (lf 3440993) (lf 8191291198819703324692) (lf 3440993) (lf 3440993)))) (node (node (node (lf 565253) (lf 954858787440328750) (lf 1044957169407737878) (lf 565253)) (node (lf 12550774955) (lf 1035923578652721198) (lf 12550774955) (lf 12550774955)) (node (lf 14430134467) (lf 1135023662652194900) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 6051198665889813790732) (lf 2023669) (lf 2023669))) (node (node (lf 783705509597364358) (lf 16107217008) (lf 1044939577892519968) (lf 783705509597364358)) (node (lf 16174686381) (lf 1035926878395613236) (lf 16174686381) (lf 16174686381)) (node (lf 53332287332425) (lf 1022424876948422668) (lf 53332287332425) (lf 53332287332425)) (node (lf 114852565098911132447113276) (lf 7010456380421731205134) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214797333) (lf 9371729710346070769708) (lf 855780690384879664) (lf 2214797333)) (node (lf 105015911211163) (lf 138550948364346) (lf 105015911211163) (lf 105015911211163)) (node (lf 8523604055) (lf 1022431474957811738) (lf 8523604055) (lf 8523604055)) (node (lf 3359031) (lf 5903633724897170210836) (lf 3359031) (lf 3359031))) (node (node (lf 10551960982613441822734) (lf 9298194935630231552044) (lf 1044953873959813188) (lf 10551960982613441822734)) (node (lf 118210990497987) (lf 131956025983066) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941707) (lf 1022438074040942648) (lf 1941707) (lf 1941707)) (node (lf 3539307) (lf 8117261029244364079126) (lf 3539307) (lf 3539307)))) (node (node (node (lf 204807) (lf 98964972798004) (lf 1044931880908357658) (lf 204807)) (node (lf 95119232770189) (lf 98961281433652) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237843) (lf 1080981565830070358) (lf 121510599237843) (lf 121510599237843)) (node (lf 2007157) (lf 7010501415318493364236) (lf 2007157) (lf 2007157))) (node (node (lf 10805715087) (lf 138547525812302) (lf 1044956070567182368) (lf 10805715087)) (node (lf 1482805) (lf 16107044918) (lf 1482805) (lf 1482805)) (node (lf 51133398278219) (lf 1022431474152505358) (lf 51133398278219) (lf 51133398278219)) (node (lf 2089201) (lf 8117288046444081840142) (lf 2089201) (lf 2089201))) (node (node (lf 7969822190145161576596) (lf 11543167020) (lf 936849882932019256) (lf 7969822190145161576596)) (node (lf 34638576148527) (lf 963872581281824826) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332555735073) (lf 1022431475360464928) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244349) (lf 720657308266528788) (lf 3244349) (lf 3244349))) (node (node (lf 55528894308389) (lf 837765192095285294) (lf 1044957173836922968) (lf 55528894308389)) (node (lf 14564270279) (lf 15436021862) (lf 14564270279) (lf 14564270279)) (node (lf 8389501029) (lf 15571116092) (lf 8389501029) (lf 8389501029)) (node (lf 3408249) (lf 7674584207470803320854) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1646725) (lf 8926265398) (lf 738678303845810208) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 116560312827956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9002984002601856041108) (lf 1035947769116541018) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147495) (lf 127552744554508) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 119855827910746) (lf 855774093315112996) (lf 14161191059)) (node (lf 1098977826827436180) (lf 117655797940278) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029609626) (lf 1130517865612050452) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293453) (lf 828740400788733966) (lf 3293453) (lf 3293453))) (node (node (lf 14832328845) (lf 11543543852) (lf 1044956072177795128) (lf 14832328845)) (node (lf 12819308705) (lf 9372026955618059157562) (lf 12819308705) (lf 12819308705)) (node (lf 107598678076771388835266596) (lf 1022438072698765348) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424597) (lf 1044931880505704468) (lf 3424597) (lf 3424597))) (node (node (lf 127005338427555) (lf 837765196256067630) (lf 127005338427555) (lf 127005338427555)) (node (lf 52232238784583) (lf 1144030862041055310) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449731119) (lf 1130525565414785092) (lf 7449731119) (lf 7449731119)) (node (lf 3408255) (lf 1044931880639922198) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155655) (lf 810742499852582956) (lf 8117396137233185439766) (lf 155655)) (node (lf 1035923583015338118) (lf 117659421818926) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100949364644900102929432590) (lf 117655797940302) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 1022439174492110918) (lf 16040911023) (lf 16040911023))) (node (node (lf 1646745) (lf 138546787041285) (lf 7305658338692754096160) (lf 1646745)) (node (lf 97318524477583) (lf 131953475846196) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232775720983) (lf 131948912345184) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800631) (lf 5534689832924518449166) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 1144034161046044762) (lf 127554355167268) (lf 14161240211)) (node (lf 31339772698647) (lf 1144034160575987766) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057755) (lf 127558583746580) (lf 68725987057755) (lf 68725987057755)) (node (lf 3277077) (lf 855761998687207438) (lf 3277077) (lf 3277077))) (node (node (lf 87971266199692) (lf 954857684640317484) (lf 127556100014140) (lf 87971266199692)) (node (lf 12416589985) (lf 14630469710) (lf 12416589985) (lf 12416589985)) (node (lf 128108608413863) (lf 1022418281623388198) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490135) (lf 8117396136133673811988) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597575) (lf 94566926450732) (lf 7674737329858134196246) (lf 1597575)) (node (lf 15637815465) (lf 8043735274921919152174) (lf 15637815465) (lf 15637815465)) (node (lf 1728595) (lf 963886875201421396) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 127558584303704) (lf 974965) (lf 974965))) (node (node (lf 7453250302387237781643) (lf 14228168788) (lf 1044936279357587488) (lf 7453250302387237781643)) (node (lf 62125695672361) (lf 9371909858729212428340) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804653068439) (lf 1022395190134030348) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007675) (lf 7305586271203111387150) (lf 1007675) (lf 1007675))) (node (node (lf 5838921751) (lf 1144040758115811430) (lf 8191237165519779430438) (lf 5838921751)) (node (lf 101716906541208) (lf 139646433427510) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825498701903) (lf 1022439171270885398) (lf 69825498701903) (lf 69825498701903)) (node (lf 3457325) (lf 8117459183229922230286) (lf 3457325) (lf 3457325))) (node (node (lf 1812127759) (lf 981879283209945132) (lf 8117540274411494113342) (lf 1812127759)) (node (lf 55531042054213) (lf 139652204838996) (lf 55531042054213) (lf 55531042054213)) (node (lf 909411) (lf 1022438073504071728) (lf 909411) (lf 909411)) (node (lf 3391845) (lf 1044956069761875988) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1105927) (lf 1144009971790233646) (lf 7231844337501482516506) (lf 1105927)) (node (lf 12550758563) (lf 1144009971320258606) (lf 12550758563) (lf 12550758563)) (node (lf 48933972369477) (lf 9298239993616737894484) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056439) (lf 7010438364923710062604) (lf 2056439) (lf 2056439))) (node (node (lf 1140973581) (lf 16912539772) (lf 7969885240535582031904) (lf 1140973581)) (node (lf 3691421747) (lf 102261024309302) (lf 3691421747) (lf 3691421747)) (node (lf 103971162662587912732344344) (lf 1022439170599796748) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544902398014) (lf 8117261024846317568014) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5973155865) (lf 7822230229749414133804) (lf 7674701315354766327856) (lf 5973155865)) (node (lf 1126002723126591642) (lf 102261024473146) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139652943790294) (lf 1022439171539320858) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211577) (lf 7969669061156398088212) (lf 3211577) (lf 3211577))) (node (node (lf 1319065) (lf 810743594062610478) (lf 1044953874094030918) (lf 1319065)) (node (lf 1035937878814244998) (lf 15435874400) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958059) (lf 124807320944700) (lf 1958059) (lf 1958059)) (node (lf 3457393) (lf 6789122477532624715798) (lf 3457393) (lf 3457393)))) (node (node (node (lf 335897) (lf 1135006070465789959) (lf 999883785980313626) (lf 335897)) (node (lf 792728653582860428) (lf 98964100005940) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237829) (lf 9298239994716249522262) (lf 121510599237829) (lf 121510599237829)) (node (lf 8389566565) (lf 8191102043237306908684) (lf 8389566565) (lf 8389566565))) (node (node (lf 14026940557) (lf 116554675683335) (lf 6789194542823244169252) (lf 14026940557)) (node (lf 33538661720085) (lf 119852807864374) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357895706) (lf 127558583697422) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3514795) (lf 7010510423617259749390) (lf 3514795) (lf 3514795))) (node (node (lf 12550627467) (lf 1144008871808253996) (lf 8191210153817619808312) (lf 12550627467)) (node (lf 8523341883) (lf 981886981401952314) (lf 8523341883) (lf 8523341883)) (node (lf 12986944728738332016672) (lf 1022439171941974048) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195205) (lf 1044923084412551188) (lf 3195205) (lf 3195205))) (node (node (lf 99517413499043) (lf 95664222945326) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564335817) (lf 139654083887216) (lf 14564335817) (lf 14564335817)) (node (lf 138554573168812) (lf 1022435875420307518) (lf 138554573168812) (lf 138554573168812)) (node (lf 3187075) (lf 7305658333195195957270) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 837764097616855084) (lf 882787994900594710) (lf 286731)) (node (lf 3825541159) (lf 131953073193006) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192783) (lf 1080983764853276750) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792662171728) (lf 1130522267685158992) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1006739467) (lf 12483338298) (lf 6789194540624220913696) (lf 1006739467)) (node (lf 105015105904783) (lf 963869282075787316) (lf 105015105904783) (lf 105015105904783)) (node (lf 103367511432038939215151126) (lf 1135033558256894048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 7010429358823966933006) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981044251920580612) (lf 131950321729632) (lf 1044956070835617828) (lf 10182981044251920580612)) (node (lf 93696104730988573316399126) (lf 138546787385398) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832853205) (lf 1022413882503069718) (lf 14832853205) (lf 14832853205)) (node (lf 3408159) (lf 127552878772238) (lf 3408159) (lf 3408159))) (node (node (lf 120956615032972) (lf 7896161321232462676012) (lf 127557308121148) (lf 120956615032972)) (node (lf 104465954111648) (lf 16107044942) (lf 104465954111648) (lf 104465954111648)) (node (lf 9076870067985174806694) (lf 1022425978204897318) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440987) (lf 990873288056471572) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335443) (lf 1144008872412823596) (lf 8191291199919214952470) (lf 1335443)) (node (lf 3154485291) (lf 963865984212058158) (lf 3154485291) (lf 3154485291)) (node (lf 6107586627) (lf 981901273442500692) (lf 6107586627) (lf 6107586627)) (node (lf 974947) (lf 127558584352862) (lf 974947) (lf 974947))) (node (node (lf 1206988890263601156) (lf 14630821978) (lf 990879885126238240) (lf 1206988890263601156)) (node (lf 11879702701) (lf 98962758172724) (lf 11879702701) (lf 11879702701)) (node (lf 9076770979996205891734) (lf 1022405085738827788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056379) (lf 8191029986742780477454) (lf 2056379) (lf 2056379))) (node (node (lf 117657945956486) (lf 138547391594616) (lf 8117540261217354580006) (lf 117657945956486)) (node (lf 94905178124558541550665770) (lf 117660227125306) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364451415) (lf 1022407285701640218) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211569) (lf 1044949472289357838) (lf 3211569) (lf 3211569))) (node (node (lf 6375563279) (lf 9371927868729675431980) (lf 1044956072580448318) (lf 6375563279)) (node (lf 109964384813188) (lf 126458199326806) (lf 109964384813188) (lf 109964384813188)) (node (lf 811083) (lf 124806918275128) (lf 811083) (lf 811083)) (node (lf 3359079) (lf 6789095455934860443670) (lf 3359079) (lf 3359079)))) (node (node (node (lf 581639) (lf 12080685108) (lf 6494001596149522546714) (lf 581639)) (node (lf 33538393350181) (lf 9298239972726016966702) (lf 33538393350181) (lf 33538393350181)) (node (lf 51133264076821) (lf 981902372954128470) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056419) (lf 6125039685380314759180) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 119855827861582) (lf 8117504229121800667168) (lf 2214731789)) (node (lf 3691405331) (lf 639030) (lf 3691405331) (lf 3691405331)) (node (lf 977398781112287384) (lf 1022401787338113038) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17114783967) (lf 6493974567954688507918) (lf 17114783967) (lf 17114783967))) (node (node (lf 14563877015) (lf 810742497637990444) (lf 8191291214212866113584) (lf 14563877015)) (node (lf 68723570860077) (lf 1135009369000886330) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690051153) (lf 1022408385615937568) (lf 53332690051153) (lf 53332690051153)) (node (lf 3359035) (lf 6493947549655459119124) (lf 3359035) (lf 3359035))) (node (node (lf 11476967587) (lf 7822230230848925761582) (lf 8191327260602071187536) (lf 11476967587)) (node (lf 5436416071) (lf 17046683744) (lf 5436416071) (lf 5436416071)) (node (lf 2056363) (lf 124808529051708) (lf 2056363) (lf 2056363)) (node (lf 3391859) (lf 7674566193072293806102) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1187975) (lf 1144013270459334708) (lf 1044939577489866778) (lf 1187975)) (node (lf 1062944631225090188) (lf 837768491972378676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307415701) (lf 1080983764853325914) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852564533) (lf 7674638245168773726220) (lf 7852564533) (lf 7852564533))) (node (node (lf 1204243) (lf 1135023663390621780) (lf 1044931881579446308) (lf 1204243)) (node (lf 101716973740197) (lf 131948912164918) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610379350219) (lf 1022413882368851988) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227913) (lf 1044926382544830478) (lf 3227913) (lf 3227913))) (node (node (lf 120409073868939) (lf 8855274919476792344620) (lf 7969930289725995352120) (lf 120409073868939)) (node (lf 8523341871) (lf 1080966172667281466) (lf 8523341871) (lf 8523341871)) (node (lf 843875) (lf 1022413883442593828) (lf 843875) (lf 843875)) (node (lf 3162439) (lf 7969732111551181389844) (lf 3162439) (lf 3162439))) (node (node (lf 810740302977712260) (lf 1144009971319881774) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1663051) (lf 963886874261880910) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 1130525565012131902) (lf 7584211023) (lf 7584211023)) (node (lf 3416479) (lf 1044926383081701398) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94566926106668) (lf 999881586957058070) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 954858784151945262) (lf 11342766245) (lf 11342766245)) (node (lf 12396644407632502259728) (lf 131948912312398) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 132507057856689) (lf 1130525566220091472) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403029131) (lf 102263507648570) (lf 7674638256163890004000) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 954862083760619572) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881991) (lf 139646433427552) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693419988264583224) (lf 5682272792713718054926) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14295408787) (lf 139647037456480) (lf 8117396146029278461990) (lf 14295408787)) (node (lf 66524279136297) (lf 8053882934) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 1022424877619511318) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 8117423154432903200782) (lf 3244321) (lf 3244321))) (node (node (lf 4228128795) (lf 954857687056285740) (lf 999920069864292412) (lf 4228128795)) (node (lf 13356277955) (lf 117661971955796) (lf 13356277955) (lf 13356277955)) (node (lf 1080992019110232232) (lf 1130525563401519142) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3318163) (lf 1044939577087213588) (lf 3318163) (lf 3318163)))) (node (node (node (lf 106501) (lf 11678031918) (lf 1044953870872805398) (lf 106501)) (node (lf 3154468875) (lf 981880384332185646) (lf 3154468875) (lf 3154468875)) (node (lf 14295916739) (lf 9371927890719907987540) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 7010402336126691033100) (lf 811059) (lf 811059))) (node (node (lf 774698310208405636) (lf 1106016) (lf 7969849211738563002400) (lf 774698310208405636)) (node (lf 16174686383) (lf 1144013269855109172) (lf 16174686383) (lf 16174686383)) (node (lf 53332287348821) (lf 1022418279878557708) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675347516) (lf 6493947546356924235790) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214797335) (lf 6862972516317008347180) (lf 828759092486406192) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 126456320278586) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523604059) (lf 137999044542490) (lf 8523604059) (lf 8523604059)) (node (lf 3375413) (lf 1044956069359222798) (lf 3375413) (lf 3375413))) (node (node (lf 6375858199) (lf 1144008871808598060) (lf 1044943978355015748) (lf 6375858199)) (node (lf 1630279) (lf 139652339056726) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 1022431476971077688) (lf 1958125) (lf 1958125)) (node (lf 3359083) (lf 7305604289999667413014) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1630343) (lf 954862082686615559) (lf 7010555466210603302938) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 9372080992216517935150) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762089264516544363790356) (lf 9371927891819419615318) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1859763) (lf 8191075021639542636556) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 131950455947342) (lf 8191327234213792120864) (lf 5436088337)) (node (lf 12550824099) (lf 786486) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 124804099702798) (lf 1794139) (lf 1794139)) (node (lf 17114587327) (lf 7231844330904412749838) (lf 17114587327) (lf 17114587327))) (node (node (lf 12416458905) (lf 9297969755648862617644) (lf 8191345257408394657840) (lf 12416458905)) (node (lf 1423205656064114732) (lf 954865383637680186) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 53332689952801) (lf 1022421579755667488) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506491) (lf 6125039689778361270292) (lf 3506491) (lf 3506491))) (node (node (lf 12013887651) (lf 810743598491795502) (lf 1044957173300052048) (lf 12013887651)) (node (lf 5973352521) (lf 16912449636) (lf 5973352521) (lf 5973352521)) (node (lf 7584194661) (lf 138003473989692) (lf 7584194661) (lf 7584194661)) (node (lf 3539315) (lf 1044923084546768918) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1187973) (lf 8926117942) (lf 1044957169676173338) (lf 1187973)) (node (lf 26941189316623) (lf 9297996781644673400884) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002018649834406084) (lf 1080983764853358682) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443416757) (lf 855760899175579660) (lf 16443416757) (lf 16443416757))) (node (node (lf 5570207763) (lf 1080981567373705302) (lf 7969822192339821985828) (lf 5570207763)) (node (lf 1098979476296319140) (lf 1080980466318344246) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245001371) (lf 1022424877485293588) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 8117360104038119899150) (lf 3195149) (lf 3195149))) (node (node (lf 14832378011) (lf 117659287601196) (lf 8191327247407931654200) (lf 14832378011)) (node (lf 140200551866543) (lf 102262635266106) (lf 140200551866543) (lf 140200551866543)) (node (lf 59930162274341) (lf 1022425978070679588) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342673) (lf 1044926382947483668) (lf 3342673) (lf 3342673))) (node (node (lf 56628540203047) (lf 837765194645454894) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504387) (lf 1080980466318344270) (lf 14698504387) (lf 14698504387)) (node (lf 7449927727) (lf 1022435875822960708) (lf 7449927727) (lf 7449927727)) (node (lf 3539325) (lf 7674638250666331865110) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597573) (lf 94566926286892) (lf 8117423158830949711894) (lf 1597573)) (node (lf 11879653541) (lf 1080959575597367342) (lf 11879653541) (lf 11879653541)) (node (lf 131955422724240) (lf 138546787582030) (lf 131955422724240) (lf 131955422724240)) (node (lf 16175145137) (lf 1130524467245318232) (lf 16175145137) (lf 16175145137))) (node (node (lf 11476787339) (lf 1144016568860000314) (lf 7010591498306157215776) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 9371900851529957670964) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415255) (lf 1135033558257041510) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693419988130136120) (lf 6789077437138304417806) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 14295670933) (lf 8926462052) (lf 7674701309857208188966) (lf 14295670933)) (node (lf 11511025036863824265240) (lf 1144040757645852726) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510338139) (lf 972859989528608790) (lf 6510338139) (lf 6510338139)) (node (lf 3227941) (lf 7674728318260832927758) (lf 3227941) (lf 3227941))) (node (node (lf 6375612439) (lf 963864884700430380) (lf 7969930293024530235454) (lf 6375612439)) (node (lf 14161600707) (lf 126458065109076) (lf 14161600707) (lf 14161600707)) (node (lf 909421) (lf 1022424879364341808) (lf 909421) (lf 909421)) (node (lf 3473761) (lf 1044949472692011028) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1155205) (lf 95666437881902) (lf 6493974574551758274586) (lf 1155205)) (node (lf 11611234443) (lf 1080959575597514798) (lf 11611234443) (lf 11611234443)) (node (lf 14430134419) (lf 1144030862041153620) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 7231790286609372577804) (lf 2056437) (lf 2056437))) (node (node (lf 79174434898054) (lf 16107233392) (lf 7305793446681575456800) (lf 79174434898054)) (node (lf 16174686377) (lf 9298194940028278063156) (lf 16174686377) (lf 16174686377)) (node (lf 66526963769429) (lf 1022425976460066828) (lf 66526963769429) (lf 66526963769429)) (node (lf 1139548161054703836) (lf 7231817309306648477710) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3825410069) (lf 810742494550982700) (lf 936845484885508144) (lf 3825410069)) (node (lf 102816351084699) (lf 139650460008506) (lf 102816351084699) (lf 102816351084699)) (node (lf 8523604047) (lf 1130517866014703642) (lf 8523604047) (lf 8523604047)) (node (lf 3408183) (lf 6789077440436839301140) (lf 3408183) (lf 3408183))) (node (node (lf 1318945) (lf 9371981911925203976236) (lf 8191345268403510935620) (lf 1318945)) (node (lf 127007083520195) (lf 14630715482) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941675) (lf 1022439173552586808) (lf 1941675) (lf 1941675)) (node (lf 3285391) (lf 8191048005539336503318) (lf 3285391) (lf 3285391)))) (node (node (node (lf 335879) (lf 98962757812231) (lf 7674674281662374150170) (lf 335879)) (node (lf 97318390243469) (lf 954862082686631988) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530437) (lf 1135024762163822678) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389599349) (lf 7231862344203410636812) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879456911) (lf 139647037456462) (lf 1044957170078826528) (lf 11879456911)) (node (lf 31339638579237) (lf 983094) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398278171) (lf 1022435872199081998) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072817) (lf 8191075022739054264334) (lf 2072817) (lf 2072817))) (node (node (lf 1269787) (lf 981879282806997036) (lf 990893079265771576) (lf 1269787)) (node (lf 4228341815) (lf 8855401027962940342330) (lf 4228341815) (lf 4228341815)) (node (lf 53332287299617) (lf 1130517866417356832) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277117) (lf 7010483405318030360596) (lf 3277117) (lf 3277117))) (node (node (lf 55528894341157) (lf 11677384750) (lf 1044957174105358428) (lf 55528894341157)) (node (lf 15638012103) (lf 138553901154406) (lf 15638012103) (lf 15638012103)) (node (lf 7315693613) (lf 1022424880303865918) (lf 7315693613) (lf 7315693613)) (node (lf 3424633) (lf 8191093041535610290198) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1253521) (lf 9060483126) (lf 7674584212968361459744) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 117659824472116) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002017000365523092) (lf 9298239996915272777818) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147479) (lf 1044939576550342668) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 1080983766262743130) (lf 936838887815741476) (lf 10403111059)) (node (lf 1098979476296204436) (lf 1135024762163740726) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9224362949183415074970) (lf 1022435872601735188) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326221) (lf 7010591488410552565774) (lf 3326221) (lf 3326221))) (node (node (lf 10805747853) (lf 131952938975276) (lf 1044957171689439288) (lf 10805747853)) (node (lf 1564857) (lf 1144016568390189114) (lf 1564857) (lf 1564857)) (node (lf 1892455) (lf 1022439172210409508) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 7010591491709087449108) (lf 3490133) (lf 3490133))) (node (node (lf 783718705347707014) (lf 9297996778346138517550) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535523106831) (lf 981902372551442510) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 127558584139844) (lf 16175194343) (lf 16175194343)) (node (lf 3441023) (lf 828744798835245078) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286727) (lf 810742494416699399) (lf 8191183113528157863958) (lf 286727)) (node (lf 1384489) (lf 119858445107246) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 1144031961552699470) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 1130525565549002822) (lf 17114718383) (lf 17114718383))) (node (node (lf 1646761) (lf 138546787041287) (lf 7674593220167616217120) (lf 1646761)) (node (lf 105015240155279) (lf 12080578612) (lf 105015240155279) (lf 105015240155279)) (node (lf 48934106488855) (lf 138546787418208) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 5682263785514463297550) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 8926298208) (lf 1044939578160955428) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 6711672886) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725718605909) (lf 1022401787874983958) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293461) (lf 936826793187835918) (lf 3293461) (lf 3293461))) (node (node (lf 990879889287708812) (lf 94564443078700) (lf 972891874627551292) (lf 990879889287708812)) (node (lf 1515697) (lf 786510) (lf 1515697) (lf 1515697)) (node (lf 131407143297191) (lf 124805710315558) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277145) (lf 1044936278552281108) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1204363) (lf 94566053412871) (lf 8191246163922941165590) (lf 1204363)) (node (lf 15637881001) (lf 954858784957300782) (lf 15637881001) (lf 15637881001)) (node (lf 5839167571) (lf 8855401042256591503444) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 1022439175968505948) (lf 958563) (lf 958563))) (node (node (lf 1155085) (lf 14227767303) (lf 855771894291857440) (lf 1155085)) (node (lf 11215841098488869093392) (lf 981883681256456244) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571270) (lf 1022398488668962828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072827) (lf 7674521152677973508110) (lf 2072827) (lf 2072827))) (node (node (lf 84023517546404981246148614) (lf 1144040758250029158) (lf 1044943976341749798) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 1144052852273938486) (lf 1531963) (lf 1531963)) (node (lf 6510338127) (lf 1130525562327777302) (lf 6510338127) (lf 6510338127)) (node (lf 3359023) (lf 8191246159524894654478) (lf 3359023) (lf 3359023))) (node (node (lf 4228079639) (lf 981879283478380588) (lf 8191327250706466537534) (lf 4228079639)) (node (lf 11953868501719538221060) (lf 119861129461846) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1007727) (lf 1022439173015715888) (lf 1007727) (lf 1007727)) (node (lf 3424613) (lf 1044957169273520148) (lf 3424613) (lf 3424613)))) (node (node (node (lf 122887) (lf 1144009971924451374) (lf 8117288053041151606810) (lf 122887)) (node (lf 12550758539) (lf 8855473078959908634670) (lf 12550758539) (lf 12550758539)) (node (lf 48933972369429) (lf 9372026969911710318676) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023651) (lf 8191029985643268849676) (lf 2023651) (lf 2023651))) (node (node (lf 2214731791) (lf 17046741118) (lf 8191246169420499304480) (lf 2214731791)) (node (lf 3959857203) (lf 102262634922038) (lf 3959857203) (lf 3959857203)) (node (lf 119311441764553) (lf 1130525561656688652) (lf 119311441764553) (lf 119311441764553)) (node (lf 14093884496544365527102) (lf 8191048001141289992206) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10268893333) (lf 7896017206044386557996) (lf 8117423173124600873008) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 102261292908602) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17047478490) (lf 1130525562596212762) (lf 17047478490) (lf 17047478490)) (node (lf 3227961) (lf 8191029990041315360788) (lf 3227961) (lf 3227961))) (node (node (lf 1319057) (lf 6862999539014284247086) (lf 8191345269503022563398) (lf 1319057)) (node (lf 8486466154191170060422) (lf 16107044960) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859787) (lf 138001460478012) (lf 1859787) (lf 1859787)) (node (lf 3482023) (lf 720658407778156566) (lf 3482023) (lf 3482023)))) (node (node (node (lf 598041) (lf 1144013269854748677) (lf 7674701303260138422298) (lf 598041)) (node (lf 1062946280693907620) (lf 1135006070465806388) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 134705007239381) (lf 1144031961552978006) (lf 134705007239381) (lf 134705007239381)) (node (lf 8389566549) (lf 1044926382410612748) (lf 8389566549) (lf 8389566549))) (node (node (lf 14027071633) (lf 116557158842452) (lf 792723698397610020) (lf 14027071633)) (node (lf 93091568025198314593337380) (lf 6443089974) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584816600607743361050) (lf 1022405086275698708) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3383707) (lf 7305658328797149446158) (lf 3383707) (lf 3383707))) (node (node (lf 14698111115) (lf 102266124582956) (lf 1044939579503132728) (lf 14698111115)) (node (lf 4228309039) (lf 9298140900131284402234) (lf 4228309039) (lf 4228309039)) (node (lf 12986944727638820388896) (lf 1130525562998865952) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227973) (lf 6493992585651732906004) (lf 3227973) (lf 3227973))) (node (node (lf 99517413531813) (lf 1035923578652377134) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638077641) (lf 16912449656) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 990896378270679102) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 7674593214670058078230) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 11543814188) (lf 891795194289553430) (lf 548875)) (node (lf 3288670245) (lf 11677925422) (lf 3288670245) (lf 3288670245)) (node (lf 62127843434513) (lf 119854821228622) (lf 62127843434513) (lf 62127843434513)) (node (lf 1657386792662171696) (lf 1022438075651555408) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1812045835) (lf 12483354682) (lf 792721499374354464) (lf 1812045835)) (node (lf 105015105872015) (lf 1135006070466002996) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511405016791359471638) (lf 131949449314400) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783959) (lf 7231790287708884205582) (lf 17114783959) (lf 17114783959))) (node (node (lf 83418980840614172431630340) (lf 131950455947360) (lf 8117360117232259432486) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 139646433230902) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 1022418280549646358) (lf 16980353243) (lf 16980353243)) (node (lf 3440927) (lf 7305766415188206534670) (lf 3440927) (lf 3440927))) (node (node (lf 120957017686156) (lf 8043735273822407524396) (lf 990910671452045372) (lf 120957017686156)) (node (lf 1597507) (lf 983118) (lf 1597507) (lf 1597507)) (node (lf 132506789404841) (lf 1022431475763118118) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473755) (lf 127553281425428) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597587) (lf 95666437537838) (lf 1044949472826228758) (lf 1597587)) (node (lf 3959791659) (lf 8855401021365870575662) (lf 3959791659) (lf 3959791659)) (node (lf 6107586579) (lf 8855419056655101018196) (lf 6107586579) (lf 6107586579)) (node (lf 974931) (lf 138004280361054) (lf 974931) (lf 974931))) (node (node (lf 1206988890464952324) (lf 14630838362) (lf 999887084515196960) (lf 1206988890464952324)) (node (lf 132503030849709) (lf 1035926877187604532) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061472918) (lf 1022407284762116108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 1044917586451677198) (lf 2072701) (lf 2072701))) (node (node (lf 117657878806662) (lf 139646903238776) (lf 8191327237512327004198) (lf 117657878806662)) (node (lf 94905178124558541550665754) (lf 119859250413626) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087639) (lf 1022408385213284378) (lf 6376087639) (lf 6376087639)) (node (lf 3244337) (lf 8191327224318187470862) (lf 3244337) (lf 3244337))) (node (node (lf 6375858203) (lf 94564711661612) (lf 1044957172092092478) (lf 6375858203)) (node (lf 954873085387358340) (lf 131955757547606) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 811051) (lf 1022421581366280248) (lf 811051) (lf 811051)) (node (lf 3408231) (lf 693636810013884438) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1171591) (lf 12080701492) (lf 7010510430214329516058) (lf 1171591)) (node (lf 26941055082509) (lf 9372026949020989390894) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 981902373222563926) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 6493974566855176880140) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 9060483150) (lf 8191291205416773091360) (lf 3288473613)) (node (lf 12550840499) (lf 14227767350) (lf 12550840499) (lf 12550840499)) (node (lf 119311374647448) (lf 1022405085873045518) (lf 119311374647448) (lf 119311374647448)) (node (lf 17114783935) (lf 6789122473134578204686) (lf 17114783935) (lf 17114783935))) (node (node (lf 10805780629) (lf 8486313016404165951532) (lf 1044949474571059248) (lf 10805780629)) (node (lf 68723570810925) (lf 1144016568389845050) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051105) (lf 1022413883174158368) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391803) (lf 7674539170375017906196) (lf 3391803) (lf 3391803))) (node (node (lf 12013838499) (lf 8043591159733843034158) (lf 1044953874765119568) (lf 12013838499)) (node (lf 5973286983) (lf 15435874404) (lf 5973286983) (lf 5973286983)) (node (lf 1663147) (lf 124809065988156) (lf 1663147) (lf 1663147)) (node (lf 3424627) (lf 7969714098252183502870) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1253511) (lf 102263507337270) (lf 8191291202118238208026) (lf 1253511)) (node (lf 1062946280693858444) (lf 7822257255745224917044) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134704738771093) (lf 1135026961187078234) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852433461) (lf 8191147079233580695564) (lf 7852433461) (lf 7852433461))) (node (node (lf 1543675923) (lf 1144030862511161428) (lf 828752495416639524) (lf 1543675923)) (node (lf 101716973625493) (lf 138546787237942) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350171) (lf 1022418280415428628) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260681) (lf 7010555459613533536270) (lf 3260681) (lf 3260681))) (node (node (lf 981886983751221386) (lf 9371783753541599313964) (lf 8191291218610912624696) (lf 981886983751221386)) (node (lf 12819325103) (lf 1135009369001033786) (lf 12819325103) (lf 12819325103)) (node (lf 1892579) (lf 1022418281489170468) (lf 1892579) (lf 1892579)) (node (lf 3211591) (lf 8117306064141126238228) (lf 3211591) (lf 3211591))) (node (node (lf 810742502000967812) (lf 102266258800686) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6107553867) (lf 981901273039798350) (lf 6107553867) (lf 6107553867)) (node (lf 7584210991) (lf 127558584090686) (lf 7584210991) (lf 7584210991)) (node (lf 3441021) (lf 6789194535126662774806) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138821) (lf 954857687928700972) (lf 127553415643158) (lf 1138821)) (node (lf 11879653543) (lf 981880382318821422) (lf 11879653543) (lf 11879653543)) (node (lf 12396716465226540187664) (lf 138546787385422) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175177937) (lf 127558584238160) (lf 16175177937) (lf 16175177937))) (node (node (lf 11476770955) (lf 102263507681338) (lf 8191147090228696973344) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 8855392017465150701620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653084887) (lf 1144052852273938528) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496543863466033208) (lf 5903633721598635327502) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 117110136283283) (lf 126452763508836) (lf 1044936279760240678) (lf 117110136283283)) (node (lf 66524279136281) (lf 138546787418166) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690034775) (lf 1022425977131155478) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 8191210130727875624974) (lf 3277089) (lf 3277089))) (node (node (lf 6375612443) (lf 9298113870836938735660) (lf 127558247759932) (lf 6375612443)) (node (lf 13624713411) (lf 119860995244116) (lf 13624713411) (lf 13624713411)) (node (lf 128108541313192) (lf 127558583894054) (lf 128108541313192) (lf 128108541313192)) (node (lf 3375457) (lf 1044942875622146068) (lf 3375457) (lf 3375457)))) (node (node (node (lf 172037) (lf 11678048302) (lf 8191345243114743496726) (lf 172037)) (node (lf 11745468587) (lf 9298140893534214635566) (lf 11745468587) (lf 11745468587)) (node (lf 14295916691) (lf 116554944217172) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 7674485122781442850828) (lf 679987) (lf 679987))) (node (node (lf 1171471) (lf 1089636) (lf 8117423164328507850784) (lf 1171471)) (node (lf 11879686313) (lf 98964100382772) (lf 11879686313) (lf 11879686313)) (node (lf 66526426882133) (lf 124803965485068) (lf 66526426882133) (lf 66526426882133)) (node (lf 14020088513050675216444) (lf 6789095451536813932558) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3825410071) (lf 95669054717996) (lf 7674674293757002055728) (lf 3825410071)) (node (lf 105015911276715) (lf 131953878499386) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364418639) (lf 1022421579353014298) (lf 69825364418639) (lf 69825364418639)) (node (lf 3424565) (lf 1044957168870866958) (lf 3424565) (lf 3424565))) (node (node (lf 6375858191) (lf 1080958476085919788) (lf 8191291225207982391364) (lf 6375858191)) (node (lf 56630687948871) (lf 14630518874) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 1130517868027969592) (lf 1941731) (lf 1941731)) (node (lf 3391851) (lf 7674539171474529533974) (lf 3391851) (lf 3391851)))) (node (node (node (lf 57349) (lf 981883683739484212) (lf 7674638252865355120666) (lf 57349)) (node (lf 97318390292645) (lf 837768490630168628) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632852) (lf 117654455844950) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1728691) (lf 1044923083875680268) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 8926462030) (lf 1044953871543894048) (lf 5436219409)) (node (lf 12550824083) (lf 819254) (lf 12550824083) (lf 12550824083)) (node (lf 52233044189259) (lf 1022424877082640398) (lf 52233044189259) (lf 52233044189259)) (node (lf 9408965512754617893054) (lf 7674566188674247294990) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14563942553) (lf 9371756731943835041836) (lf 1044957171152568368) (lf 14563942553)) (node (lf 1423205656064065580) (lf 9371900854828492554298) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 53332555800657) (lf 1022424878290599968) (lf 53332555800657) (lf 53332555800657)) (node (lf 3522875) (lf 6493974571253223391252) (lf 3522875) (lf 3522875))) (node (node (lf 8338730055520019054755) (lf 9297969756748374245422) (lf 8191345279398627213400) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 17046683748) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 124809468690492) (lf 8389533805) (lf 8389533805)) (node (lf 3252619) (lf 6789140491931134230550) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1253509) (lf 9060335670) (lf 6493992592248802672672) (lf 1253509)) (node (lf 34637904994319) (lf 9371783757939645825076) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117540287063797563540) (lf 119854821310554) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 936825693676208140) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 1144031962157006934) (lf 8117396144929766834212) (lf 10134659219)) (node (lf 1098979476296319124) (lf 1035945568885194806) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029675210) (lf 1022425976996937748) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 8191147080333092323342) (lf 3244301) (lf 3244301))) (node (node (lf 10403094669) (lf 119858310889516) (lf 1044953873154506808) (lf 10403094669)) (node (lf 139650796044462) (lf 1144016568390025274) (lf 139650796044462) (lf 139650796044462)) (node (lf 13134604257418382426180) (lf 1022431475628900388) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375445) (lf 7010555462912068419604) (lf 3375445) (lf 3375445))) (node (node (lf 88858040197222780681601030) (lf 837765194913890350) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504331) (lf 116556286296142) (lf 14698504331) (lf 14698504331)) (node (lf 8523735119) (lf 1022438074846249028) (lf 8523735119) (lf 8523735119)) (node (lf 3359103) (lf 8117360108436166410262) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138823) (lf 1035922479140667399) (lf 8191210135125922136086) (lf 1138823)) (node (lf 12416524453) (lf 95665565319214) (lf 12416524453) (lf 12416524453)) (node (lf 16107839632) (lf 139646433427534) (lf 16107839632) (lf 16107839632)) (node (lf 132506789224625) (lf 999917871176597592) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13624270987) (lf 1089614) (lf 7674674284960909033504) (lf 13624270987)) (node (lf 1450033) (lf 8043744285419708792884) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 9372081023002843512934) (lf 122609976631495) (lf 122609976631495)) (node (lf 1024123) (lf 675618013457858574) (lf 1024123) (lf 1024123))) (node (node (lf 7822230218758660702340) (lf 139646903238756) (lf 8117423167627042734118) (lf 7822230218758660702340)) (node (lf 11511308765289616048152) (lf 1135039055815114806) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332690001999) (lf 1022435872735952918) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260709) (lf 8191237152325639897102) (lf 3260709) (lf 3260709))) (node (node (lf 4228128783) (lf 963864886311043116) (lf 8117504245614475083838) (lf 4228128783)) (node (lf 14161633475) (lf 131955623329876) (lf 14161633475) (lf 14161633475)) (node (lf 893027) (lf 1022425978875985968) (lf 893027) (lf 893027)) (node (lf 3490145) (lf 8191327227616722354196) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1220741) (lf 95666572099630) (lf 6789122479731647971354) (lf 1220741)) (node (lf 11745452195) (lf 1135002771931267118) (lf 11745452195) (lf 11745452195)) (node (lf 14698569923) (lf 116556286427220) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 1044916486805815308) (lf 2007267) (lf 2007267))) (node (node (lf 95667176464518) (lf 1089656) (lf 7674728328156437577760) (lf 95667176464518)) (node (lf 16174686353) (lf 9372080995515052818484) (lf 16174686353) (lf 16174686353)) (node (lf 66526426865737) (lf 1022431474018287628) (lf 66526426865737) (lf 66526426865737)) (node (lf 2089087) (lf 7305604285601620901902) (lf 2089087) (lf 2089087))) (node (node (lf 5972893717) (lf 6862999537914772619308) (lf 990888681219260464) (lf 5972893717)) (node (lf 1126004372998078634) (lf 954865381221711930) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 140202699612375) (lf 1022435873004388378) (lf 140202699612375) (lf 140202699612375)) (node (lf 3424567) (lf 675621311992741908) (lf 3424567) (lf 3424567))) (node (node (lf 6509830169) (lf 9372026947921477763116) (lf 8117504250012521594950) (lf 6509830169)) (node (lf 127008023060679) (lf 138553095848026) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958115) (lf 1130525564609478712) (lf 1958115) (lf 1958115)) (node (lf 3375473) (lf 1044919786011836438) (lf 3375473) (lf 3375473)))) (node (node (node (lf 204817) (lf 1035926877187244039) (lf 8191183115727181119514) (lf 204817)) (node (lf 130304007577765) (lf 981883680853508148) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530389) (lf 1144031961552781398) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121131109) (lf 7674584201973245181964) (lf 8121131109) (lf 8121131109))) (node (node (lf 14026940559) (lf 981901273039798277) (lf 747687702123823140) (lf 14026940559)) (node (lf 33538930286629) (lf 16912449590) (lf 33538930286629) (lf 33538930286629)) (node (lf 50033349713947) (lf 1022438071222370318) (lf 50033349713947) (lf 50033349713947)) (node (lf 17047716080) (lf 1044923084009897998) (lf 17047716080) (lf 17047716080))) (node (node (lf 6107389979) (lf 94564442882092) (lf 127555697344568) (lf 6107389979)) (node (lf 69823216705591) (lf 9298122885732774887482) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 1022435873407041568) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309885) (lf 7674566191972782178324) (lf 3309885) (lf 3309885))) (node (node (lf 88253503491431971867082756) (lf 95662746550318) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399365) (lf 139653412798566) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 1022431477373730878) (lf 8389500973) (lf 8389500973)) (node (lf 3449251) (lf 1044925283570057238) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1384593) (lf 8926298166) (lf 1044925284241145888) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 119858847760436) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9003002018649834291348) (lf 1144034160576233562) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147447) (lf 8191327223218675843084) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1080983766396960858) (lf 972867685371576356) (lf 12013723795)) (node (lf 34638441930803) (lf 119853210615862) (lf 34638441930803) (lf 34638441930803)) (node (lf 9224371956382669815962) (lf 1022438071625023508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 7674674275065304383502) (lf 3178773) (lf 3178773))) (node (node (lf 14832378005) (lf 11543707692) (lf 936853181466918972) (lf 14832378005)) (node (lf 12819243169) (lf 9372080998813587701818) (lf 12819243169) (lf 12819243169)) (node (lf 13208400242012121219142) (lf 1130525563267301412) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359063) (lf 7231952420594004721684) (lf 3359063) (lf 3359063))) (node (node (lf 8486285992611741450374) (lf 9371783754641110941742) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 52232238784527) (lf 117654187327566) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114734831) (lf 1022431477910601798) (lf 17114734831) (lf 17114734831)) (node (lf 3473791) (lf 7010591492808599076886) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p34538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c740575329847609b2993c5fd0b151e263c487f90f2e157a992c7c70f511bb63eb86ed00d54986035926103bd4c8e3d387df0fdd48060a580888e171f9438547cd8fda1f3431c47018a0a4802377c6ef00d51bd63f3870089431bd425082aaa6430d2c4b5531f92ae0d2c4b7531da60e1baa98dc71503854c5e2829316a633141445a53178a0e2e62988c6a926224c5698a85170a32146c6035315a62a30642958c5ea62b14b42988bfea6231aac354931118e24c4e604853718994c4635586a917fa4c3e62a851f18252ff6290852517f94c365df8bcb0a062e8a39fc7df0e7d4c2e3ef87cf8f9e18e2984c7b30ea54c1e3f386f4a60b039c0444c4f816609aa484c51b189d241e48389090111498638d86ea8ddf1bbc08687bd0e091e1e03592610f0d1c763eb871c9243247c4908088a60705640445301857e0af404452ff855e4bf63008298a5f747a433385a10d6511fe353851123c911de23b864108fd4be696c84fd0ba2110421f823d047200ca97bc39d072a11d297ac6a30592057c8ff84e325e71d5c3b18792a5e31a941af879ea41b48343c452d78d164b5a3c1c7df0f05164e2198592a5df03a404452ed8ec61d5a975c2ad05294ba615682988f671f1c3d952738d4a0d7c93947f78d4a0b241ae832c8d871fdc3a686a10d8618c419652e7a4221fa2972c6a502be147427252e3a51e1742970c7ed0f314b7e0b48342a5bb05a48f652db8d0217c436052d98b8e194c27e52d7824a0c3296ac3b70afd4a463c59290a5a7037405e51e387c602221a2c6ad23c20d148f182d505ae4a62968d26100d5478635685cf048a091c8f052cf8e2a1d1e3eb8746a59b08842cc474b8f2a1d2a965c42b09194b262f586c08f731ee42d952c78c020a5294bc6ad0cae0b5416b929709fd4b1635684f90cae0d1a371c6e30fd51b9e37387e90d690d0e356824106de0d0a961c2410ba14a9e9538782a583190c32b8478867f1ab412083750c0e0cfc32586d6a57f1fe43c452918d46139427185a925211b1e35086c6a57b1ab4123816d06894aee2fb86c6a40b1ab490252b981723c5a95bc125203d1e7e34286c48f171a7c3fb87fb0dce1b8c3f4878b256d1b96372879ea4c701ac931831ea56f139427185a10c521aca95ac0fd025d4ace3568342a56319c423c52af896a1232956c30f053e0e32267c46d0311132e2658085099d4aae21a8437006512be092836703ea3f8a254c4af0c9212a2954c5f90d421a141b486c2a54f1f7c3fe52a58d421acc93e92a38d421a042f886c28b0715b42c152a18ade15cc0ff47b58dce1ed42d947918dca1e4294fc6ad0689480629886a1253a1acc3f486e70f121fdc900529d8a620fbc2fb86a10c4a18a4360841f09c14a6e3f6878aa5330fdc94bc3f50065107e20f878aa52b178c13352938f621ff2948c62f0d814a3e2b8857300654a3634185370d814a2e30792898fd61fb43e05287a3ce1efa942c5eb25071a84361528183a6081293fc241053149f693587f68f631f7c3d8527b845a0a8413d52798ffa1b0293bc5c50b6a099a3dbc7b70b6549d615d8266a4e70b24196527184660b2419a526f829a04a2245c42709151b0635086c0a4db1e24935c7f90fd11cae3e3872aa4d307f43028200a4cf03dc08f526580a607f4302921ea4c71d24930c7bd0ddd497e1ca83c4a4bb010c04c80b485fb010410a81cb03d90bce179864305f9496e38087e70e25496621c84f8a4af0b3c19f52558c96195c25352538926125c32c50c3a18643141e690caa4a3426410990a4a49f435c1ea90d0a1870f3c1ea90c2a49b00fc0a880888b0f15bc2c385d0a497072c0f5523d80aa48f2924c34d0661491e2b883aca48b48ec2e886ab02dd490e10b821504cd490686083d121a142f685e83cd079642fa85ed0c307a242f291fd0c90796430291ec39b078548ee356823b0ba148e60ac83e9246500060078001089e0e9a91bd08b041241fa91ac20b211548ce0298219011148c6109831ca45f05dc7ad522d89ea1742250c7e70e59127e250849f0cb148ae30d8422a45301541ee8088a44f15bc354868d0cb148960b882faa4470df41c39090a4430f9c30d85988e371f9c38d521f842a014c0e5820085070a0c90d521d80a60864100801b0111486e029821704051db63f2876ca4331a7c3a687550dce1b943f4879109c6139431485a10d7506e61b080b90371485e350868506d61b2290ac7cf0fbe1d42909c4390d5613fc1fa83c4a4231fe43a6520f8d420b24342833523f61b0a906c7f90f2d107e37187fa88331064040841ea3bf477c27f51ed8d5a47b2905c5e304d547ce2b5866d0bba47ca904c2cf05f5481e25a855ea40b0d041a186430b7a1af2901c11d0311480635085f707de1b0431784e0a3ff057c19a51fda3ce1e5a8fbc6690bbe0d3c35a474f8d4247f2198c6a123ee1b9c3f483310e9e1b8c3fd91fd8d8a1b1c312859d0d690cc6197862b066147ee3fd91f98fda1d3a8fbc6a10e9a1fdc19786310d8947d6163832ca3e707742bd43318662168c35a51f18d5a0cfa8f7c6a10f121e2c37386e30fd21fec359859d0d8147b611d8342a3d7057c11984e30c6e0cd23dbc7ed0f6d47a635184290a0e13828f3c7f90fed479633886bca3c713f432b8344a3c313f48efc43f088200ca2c9c50b09ed16462c880870b25) (ReplayFast.packedGroup 6 0x4f460f28266a79f10a49e253cd86de4de29e5d1ef09c216842d486b324fa1b029e2c6670a0e1fe48f784e10ff64f12953d2a709194f263cc87970dc6479c359859d0d814f1e8f384e1278b16a436053c38f22138a9e0c23b02d24a7a9dfc43308e94ef693e86b4a77718142c453b982d20d129dbc16909f94ed62f285d0a7670b1c1a5832ea7630e541e153af8ad61eda9d6c19109190cbe35a92e7065d1eee3c287baa757180c34683db07d216229d4c6030d1a16342c4821b0b354e9e2188474a74b086c0fe53a38fe61aca9d0d29b09c14e7e1d3876100d51f9e3f3939d8d264e6e3bf87d8a7330c3c17a5397813602ea9cac0f702514e4e37187daa72303f49c7c14b02514e3632f8694a71708ec94f5389844e16629c3c5c525654e1632e8505097a1fe43ed8696a7070a6414d823f04014e0639986eaa353435c81a819b23514dfe163832ea6fb026c060537b8dd61ccc1545379848247c29bbc19b0ac11fe694d86e30ff14b4e04d92d2a6eb026c05e441d81ce10729b9c2b3056202223d5c43309ed1df63be87aaa6e3037c05f536f897a140c2af536d8326158a9b5c49509a1481e2849206a6b708740f8533788524cae1f784e0a5f70ae415b8088a5f303f409452f58cc24b5625e8692a4f71bac39982aaa4e312e4349526b84660cd2917c2250b31488e06e80bea427141c3fc520f896e1a4a8ffc035265547d635592f8a3d70d848f551df809e4daa86fc35d25e91fe634f92fa8fdb1aac8ef47e78d0e4b523f2c05524251f7e35291fe8fbb0d7c90747d78ada4d6a3eac6a523e91f4e2f093368fa3178486f47cb8d4249aa3e3c5ef24f51f161ad92708f3f1a843cf400187a600023dec3e508351eb60b9922e8f4b0e2491145778ad615da085c037021515fe2b6857e83c300e40f041df8072077a1d4c03b07510e9e01d83a6815b00d405640a9806a02a2055c035015502be01a80ae824f0124093410f806e043a0fbc04b03ed044601b8110821b00dc08643b9809a0ee2362c6a10d8916062b685808ef31fb43bc47a18fda1e92378c7f90de11dfe3fc87ac8ed31fe43bf473b8ff21cea3b3c7bd0ed11c7e3de871e8df31ef437c47318f7a1cc200ac7d700291d8e3eb87668e071f5c38147118ec61c423c2c7a10f091df63d0877c8f731f1c3dc47a78f8e1f123cac7df0fb91cde3ef87368ef71f7c3bd476b8fbe1e9a3b0c7610ed51dd63b087748ebf1e543af47338f2a1cca390c7950e411d963f387648eb31f9c3ac47238fca1c8a31cc7d50c711eee3e986388de71f4431c46f18f9618e22d9c7bb0b6501ae379806a8dd71bc403546e98dd601aa370c6e900d500563708014a5771a8495d432d8d4a0cb219ac6a506690cbe352832e86671a9419946b38d3e1aca35dc69f0d751ae634f86b88d931a8436444e58d461392274c6a309d1138635184e089c71a8c27144e78d46139a2bcc56b0af115ee2b5857aa6af01549ab5355809e4d528cdc571233549be028926ea5a7013c96953278ade4c9a97fc23725fd4a060299280a4cb0854932526980a649a28f2c6a723c9499e01f9266a4bf015492f529584764a5295ac05125694a362fb928ca4b31aac92c52578d5a495a925c21524954886113922083fb014c0fe41ff80a607fa100c053040108160298204878f01541e343c580aa0f121e1c05507851b5e35486d68407014c10141eb808207aa27dc6ab09f513e635584f8868f1ab41a344ff8d5613fa27bc6ab09ed13f635584fc8b271aac2c941d78ae6075a1d0c5710741030602780c08b1b15bc2c6412b80a204aa097c051025d04b6028812c817f013c05f40bb809e02ea05ec04f017902d601e80b4823f00fc08f412980a204a22c5c56f0b1516262b7858883d301040f441f1808207c20f6c04103d907be02081ee875b010c1d643b180860ec21d7c043075d0ece02183b286831ab41a051f78d3e47da35ec6a70d794d66027935896cf1a7c5b34c818d3e3202822c04120894cc62f09330a5b31aac96c52a180a64a82923c043248d4dae05d809d26d3027c2e8536780d6042c37a86eaa6cb1964083935ea6c7172412382450cb24d8621d843d00654d7e2e485c7014a4a3a9aec18f0312025405a535b8be216029acc0df26a94d5e1cd83c4a6ab027c05e5353809e014c14b4b678d461a945b34c818d461a84640535180aa12a29a7c5730b9207b41345347a6924d1a9a6c23b02e609aa9a5c43108f54d26292851b18214d1e60b853118dd466e1ed83e107414116038802303d93e667cd8e9107fa3e627e5cf1723420ff48cd4ed59daa3f2c0d29044a66b411c7e881a51db51d5e3ab876326691b9e34f86e6a68b479c3d153438ada17d43449344a5c31994119836326851fae97087eaa68b07d42c053438bf21b0e34f86c2a68319942ed86b58d3e1ad286fc2bb047609a239cd0ef1fb20c1486f47258e721f1c392533f807e01046788d7105c636b299ec30f05e51ade34f86b6a3eb08cc8fa526b885614b427146c38d6a49ac36147718f8e1dc23a6c52d0d811b9e373874ca6770b6432c53398d4a08cc1ad832ca66f0aec137533590064a8a994c03d00824ca2999c03f008248223d4c7a90f8e1ce2998c03d00820abc11b82688f9f1f7c21287cea42b485431c47278ff21c9a997c1dd1ae14cb61048d96a63b4c74035532b80d6)) (q (ReplayFast.packedGroup 6 0x4a0a9e9c6572a3a4f4c94f554187ea0eb29ccc7ff0ffa4c943ca85790d2a07649cc553faa5a1ffaa9ec7a10f8152dea5b87fcaa7715e4a9b8694aa7310c426855378f421f6aa9ad1e7250554ce169811305ed54c6137826b03ca08f4019552f88661434a06552d8f4e183aa95d1e70d8154a6334834b0d69549e8fe86c0a8c71ab4a315525a50e1832a91c5090cce1acaa90d5212a46263c2828996aa47140c28489aaaa4326444d285071365040608080ff0cb1547e30282948027004c1d4551d85aa091494f551b8216546618e95178e961c1a384c3cb0722043438483a6aa2b00c41d65513800602aaa88c72303ee09c405d4001800202aaa87c2ef023d54361f48596aa17113c1c883a6aa1301340249026aa0f180c36b5505874e540e3b086fcaa03166404184d0a9ff03a421154fd80fa13424cfc0e50841265631d864908f126364ca84bd097226324cac995096a267a384c7610e1153ee0ab84d0a9f3021c03f8420a517175c94554f78b76173c13354f586420e32a79c5e329e319cc35e54ef844e53b61f4859aa9d71ecc37954bd81b252f2081c1030cb153a6077810ca3c700948f154e78cb253960e781eca9c708842cd472180ce018c03481df0e421c1c37d800b8216002c05454db80ce018c006801129b553861e483b2a9bf1c8437d54dd8dee02a2a6dc0a929260432a6cc0f10219535e25183c2a9ab0f24a69c3950759534608887210e0d533e04980d9017918b63168635299b4a0ca65d1fb0659532611d938b059e0b54135826d298f08740f6528ba5161acaa62c675023a0bdc17d94c3843e07aaa60c5050a3650daa5fc6670a121ada8f1c04323c552f604980b4a97714242838c6aa97310e425554b78f2a1a52a5ac52d27bd52ce335866d0cbe2a62a58d191230e155485554af8cea4aac23d54ad8a4214b463454ab8b3a4a0aa54c67f0cfa2bf2a53c6f10fb118c6318832ca94b03240639094a94703540658ecca9430f5470b549f8b3a1acaa4ec5df0cce1ad2a4dc64b0cae12aaa4cc23304f951d63ca87fca8a307240ef541d84ba07aa630cd0505ca3602484cc611212315a952c66525494bce342945c98874bcc2878c430dbd10161da8404a7c3052409652f39886151a647c1a51da5310e36c92f30a7e13bc280850d0daa2f8ca1c91ed064e51443f787f30f061b9464793e1175e132c621941f15b651d480d81951f71323e62d8c39283a323a9f0c561175e12d49f0541d8cfa109ca258adaa7c3507462193e0a92f1b942b05475824a2ebaa28d45128e95256213944aa9271be438254918cf21b12631cc43184e12f46314c43897212d4621548f81fa04aa185c2c50615523636386c50b3a1894359548b8cf25172a44c6750cb151ee3c9879125da2004a3d548783b215e2a42c1dd0cda15e2a41c36b0f3d5206162930aa8ff16c419a547d86da1b12a3dc3650d8e1b142d58631066951de1b69476a8f30d2c3ea54778bf21b1aa3ad4410d6551ce33d930aa8e30d84119879325da1f7aa37c23704d551b611b8298a8d70334057546982be0ccaa33c42909c5519630383750dad518e167936324ad501e08e9406a8c3180c2c6545f883e139295cc72f0e8e0c7a628ca3306ce4ae436b868f18a2507c95b52b9867e28cc2e292b326fa4ae4606545d8d6649f4362545b808200fc1795459a6c64a7aa2bc5ad09c150ee33485df287551560498032a7e7181c9f954538bbe1acaa28c6690cce2a5aa27c5f9148d50be1b7942ea82b5054272544d8bee485aa25c125096e12328f7d1ef252151260a38128a88f0b3c94f52f3a5e6151aa22c5db17a1510e342878d0f224c2c40085a5242d51062ef897ca83b50745a986b323da177c4c9543fa5264d0aa1ec6910b1550ee1a786baa8730b3c1a054378f161b12979cadb25e62eeaa1ac675023a11eaa19c12509721232979d2f317c5508e12392b2a5e71404a118bc717c2197497987e924224afca188b36a5e71acc9798b36a8471404a198be10cba508c3f492bf282a13940ae83431419508e28086b3141a174c2ef8241068625f40bd9422a8671b545f086a30a0250cc3f887e9257e505427284e102ba18cc8f692b304562e342fd897d0bbe1ee2a19c65d06ce09c428086b3171a174c2ef80b912fa08ec8f6925702f64df4542826b06260e1c77e543186ba0b240af83350b624b92979c5a10b460d74164815f066a4bcc972542f8482495aa16c125203550ae117834d0fed50a63ca8696a84f02e42fd827ca84b08dca11c2ad04d550863ad87030215507e09792b501fe0d02a0ec65d0cce310aa0dc6f10fd14b5e16492d6a833021c04184d2a70b19fc9c25417860a1a5a957c1250d16109c957541587de2e32a09c5cf04d550460a6812ca5c70864101416b82da05ac19d92e28a17164c285940f8b764792a06c675023a11e2a05c3ad08ed50262188478a80f19d417b5405870247c2a01c24523e1500608e818ea7ff01f421153fd859e0bda9c3d3870dad4fee1b88340a7f30e0436b53f7a066066479753f5829204a29f9c3730dad4fc637a86e8a7df01f426953ed8b421aca9f5c5e30d794fa68fe8560a7cf11f40ab83e109a14f9611d91f0a7c70b3c32c53e18fd615829efc6790cba4f2a9eec7fb0dc61aca9edc5db0cca1aca9ecc09d01814f5e11d9256a7ab09149e9c2472555) (q (ReplayFast.packedGroup 6 0x1bd43768005021958361f183aeaaf70854abd46ef806e1bbab05c037027e0f543775609829a523aa6fc43109614c5e01e80e101114c361f284228edf0f2c1c883b9074e1d943b7439987320ec2144c289261a2edc2848b9685134c5c986428185020a242e840ad815a537ca28560781e20b8c085560580fa021420d560387ba16149ab560187c6166a375c6eb0e960c72affc03103d957f607e926ea7630f5c9d855fb890e34a23d0c5790f421ebaafcccbf0aba3302afbcde50aba377aaface250aa638b2af9c09b251d57c669f855d1a7534b62e48d2c8f1310a43c455ef9b6a15746dc55edab9e35bc6d682e519dd57ae0638cdaa08b0f244cf95e09a5b09b4a63826a8ebb339c09f8d5e86ab178c31f86bd0b92092c3ae83551a5a41140c1826b195a4d9caf4cd5b2bcf188420c50458eba34b46a985e30c7e1af467395e7208a0b6c17282e11a9656546a855e78b9215bc0bd826b2bba35a29b3c0d1015d41163ae8d2d19ce178c31f86bd0ae214441d88d570b9215bc69580f11ad2164430d95dd1ab6099c6a783d12486088406b8d4d0b2e012c10583e91abe04fc9b34d2d8bc618fc35e85c903020e2c13543558eba178c31f86bd0b92092c35786fb0ebe0d54822826d04d6531c1c582db1a5941160bd81811a550d5637b87030eba178c31f86bd0d5e41140c081831aa6339c07883551aa25796170813d02150d566a986fb0ebe092c1be835506523552822d5e50df61d7c3ae8cad07124112af2c6fb0ebe178c2e480a704d60e1c822c5e30b9209ac13694c705b618fc32a875d0d7a092c35782f702fe34b61ab8d528ebb178c2e48d2d04da4114a6386af0c7e1af410e95e505de05e42b795dd04961d746a455e58caa18fc1c382f6abc70f94a7f55d98f4e1e3a696c56f0bc618fc82295dd0d7a1abc0bd818304ba578c2b7857304960e1c15682b7070207fc9968dc10276573caf395e51ae2576469655e79b0e34bcaecc0f12bb15796a28871b0e3a1d143ad831d06ae0c046e255e38ade577468255e19bfa0f4470b532da65a3602aefc2e528a1577630e8590a08b178c31f86bd0ae214441d885c92bb615bc12586af04d6099c0bd80b103064114a10c6dd0b2133f60a1813b19f941168228ddb2bba3704682821f2841577609d8d04a84315cc0f682db2bba508407880ef1a0d5776028928f01da5082ae2c7070ebe0d5a921c5c90ade15cc9218200a08b19542b9863f061e0bdc0f6904505fa021c0418207251e134c0768ddb028257146d58dfd1a0a365c71280d305c2042c02583d327e156fe06c95beabb7010401e826cabb304ecae79421a8420d5a3aecddb0caa15cc31f82db05ea0d5ca0e875d19921be4aebc0cd2bab023c05454c78ae6531aae9c15308d2134aae8c0d70192336aae7d5cf19e20b7c67455cf85c20b8c6b84ceb9b0e0b846754dcf9b9a15746e7526183924982ae4d5c90dd1573606680d5197d572e37686e90dee002e37a800aab931bd408855c788e60ec2ae2c037007633d29b3c03726cd56de3238653094e339c6ad8d591abe569cadb8d64ab870bbcaca55c19c2e15747124cd18096011c66855bf812602eaadecdab0416365aaddc04b1b2d56861ed95a09c4338846af8d650aa2356a710ce211c16154c7094e218aba155471055b999fa157467c55258baa5492adbc3fb09062fb2adaccf3089e3772ad9c0c525a156562b995948e6b484439a55b1809a012468b55af81a649eaad6c6470ca615bc2b883c509595676ad68d612b3a357aad6d5ad0aba156c70d55ad9c1e156470555ab8b62139aad4c573044207b2ad3cd57089e357aad2c5170856138aad1c57108ca0eba9a7c07500fe0394074934eab4315bc2b88495078d567e1ef83acab3b155c6ad558f807e563a3eac3df133d1d5e1b187570fa9566e1008294ab330bf414a559781ca106a5ffc53d17fd565610f81eca6271afc98a9312ab2735446a582e319cd38167028e21090e3492ac8c21703fd563e07c8095251d56362b7808501061652ac5c3e70c3e53faac4c16702c600caac3c5eb0cf24a0a5acc52d0a362d6a3c3cb590a422d82262c787098956162da85bd0531560e073841aab030404094557f820204baabec2190401499e0a39266aaf7072c0f4540385aa500aabcc58d274a16228a0c40d140105b60b69422a207197c2bb4e799cf2440c1279140aaef18841c65527897a19e4a938560aaeb036c9cb52978cae4a5a3f6c5cf048a091c3f65429a8521ff29e2c4290a624f12ab9c685250554aea9587d8aae31a44a31556f8a021acaa44c431291155b63ec8696aad71a0c21584f2a7974ef436044f38a0a4f2a275c65709d613cc8f08346aad31acc936932a8f131e24995520da41a4dbaab3c6b327261a4a9b6c40d07de17b42eb85050d661fc43f487f30ee24afc372840326da13929d1c7910bae4e8aab2c53f0dad1f9e2f6856d0fcd558e0a5812c8eff1dfc3f4529789fe0fdc94b474d8d061d3298dc6ed263555863fe87950d25557e976880325055576a9b8578aab7033c15380a9260e1cb2aacd5370d25555e349939b0afd555694185ab0659111e39b879526160ba42238696aaa71a54aa8c7950f851bce3dc86f2aa9f0f8c1d9554d858a1bc2aa5c3e3075955260af84e2aa8f08bc1965545853e183aaa1c1cb03f954962f586792a4a) (ReplayFast.packedGroup 6 0x40fc85181a91f895b6679d8f6303663a22b6bc4290a660fbc27456d583423a6ab5dc1f52d755b4e12092b2ada31fb494b929eaa771754a9d473b8e761f62b67c5d522065b36a9e860eacd359a494f56cb8bde183ab64c18f01c64d72b63c67d096e1a5ab62c153023d5b0e02a83c1006545ce9ba8292a2d745cc7c2844f22d55b0621484e6a58b4b142e784faad7f4954b5ed26f09615aee33d85e90b024e6c34a56b98d4610a43e656b78cc21f9a9d0c7ed252e0d1a614c6790d0630a23a6c74d085614b49d087fa8e830f742cd427b84660b240fa830904f61cac3a053d184724f42b5ad3250f4e15e4126860ead674df4060809d253d5ac6ab1812d028e0bdab57c5db0cca15e294cc65705a64a6427f56ad887e562427c84fb08820fdc019443f887e0fd427b56ab83ca075ab54c2cf27155a9e1fa83f72b1200cc0898188ad4b0bcca7b826502ee13f23fbc6b525ce1fdab51c5e12d4308ec133569fa96e561ab4ed51d271607aab4dc2270b3554fe2f585d52a7e561aa68d3bd0fd216aca685699846e17842e85697a3ee49f4a3b56958cda5a0ab49c5d5173d5a46aa9860eaa6f177433696832a6e52123d0c5d50f424d0ab46c3692d065a2ea3a9586a77b4ef49415479aa524b9ca3c5547858e0d24aa35687855a0aec514568386265a0633f8694ac1f04ecb0754598d5a51620b5c6ad02d54f762eb93dcac2f190c9f2555f8796585a056c2090159490e2db9242aa3704f4a8d544b8d16512aa21c6a128854d8e3569362a3d71a948f553cb8d0a557a5acc67927951d9606687648f0f2d643c3550d844e5432a80c3e92a014db6293936c8c5b169431654958d165252ac5c2c92b15536e30194daaae717acab9567f82960c92a70c13d29c14c160289304ac0f04f4b0355df8412577a086c13b0219542e1e7950a98871454621567b8a52520a3fcc5070ff159e633d938cac7f08847f854af82ae589a08bc117295d584e10f9612ac5b051cb16560184425802a87c2272c7d51461049450a69f16dc9a751038baa440a696c5b71a5905460a8950ea9af0f64a6b541d843a5072a52c0cb2949528e06b94a2a883175ca20544d8a7a51323ebc6810fad1f1635287c4aa870854aa155a387c2568aa83c68d2a0d4d5e1ec9356a4cb072c932525f87ae497a925c0412495557e1af955f24e5562e117835f0659536e3469578a9ab06640ce8f00a7bb4f74ab9546f85a659ea157c2af28dd5346908832ca6d3139420f86c8a60716742d194cca457088c9815013875a00ac05a500f843a07a2806c2250b353fc61f185969e7f090c14893689c87037c9ba473380761d8c3768009074d133e06e939680c7133c80683d120220f2420d84cf201a0f2c80783d320260f2439980631e7e054c2688495202a0f44b3f90108e6753547d784cf201a0f4c80983cb201e0f2426984cb00fa055c24a96831f8d018e267900d0796403c1e99013202e0f4480883c900c60104110873309a248a424a96808e67133c806807d29a1018e22180631fb11beea6d872080c7133c806901707a24044031958b1fe1018e9158e43099e40341e99013202e018c034824f29b61c8417180af1ffa1beca7787330c120aaaa70c2e3022148ae267900d07a24044072922b202d5356a6a84cf201a0f44b439010a9ab133c80694d1a02e0f44808922b879248aa267d4d5201e0f3480890170c36535480783cd2022133c07383c908453f869d48590899f3f84a7094d5201e0f3c8098465099d3f86a6a900f202e0f3480883cf2026019c03494e1088611b479f968d1fb25a2c113821b044a3ff47f08ff105c60724b3c8e43012a5a2412594d128a15a2ea6a900f202e0f3480883c92d155a3e01283ac8e2f0aac3988716ad1b53548079017079a40441e482212d17186c2cd568981ca02d2b43c0e701be3f1c0c98e9ead0b028c05085d0ad0740540d093751d3d5a0680a967f81ce037c7e3967d83423a7ab3dc2d1006559e61278720acef00c40f5567581be106a982c14926094f8e35693e2ace74e2c91d967182ca0584947566f81ba477aa7ec3d907890a6e04094fc85270a6c2e28292acdb4f942f186430d7959ae92b86732cd316f435e5585846e0ab4ac2826aaccf13ec27e84390a915996303837304820e2c14c56638ae20ebab30c0db26e9597e21c853f09ed597615a92fcacb70e2c31147e78d0e12dc3f356598bae54a29e5c65d2795595e11987dca3873cbc8e683fd238553a609994e8820704140815655811a0314055565384b61742b28c3db0111593e026931aac9b0f7cacb564b8c121062b24c08f2c6d591e06f80bc84df055c269426584ca16f4137564587d2134aa57c0270042006401694aeac87055c98b5641805a07f2b1fc159064958f61ee83c4ac770fa42685639872a0f5c1d7563781a202aa1dcc3cd077158d62869633886613f2b18c50d0a8558be38981c2ac5b03dc095562b844248a23b2d3070eca5892b14c43309f1589e1f284d0ac4b0e9c00780aaac4700640108088ac43073c16c561f802e007c04442f185e20bb432c400ba60e002ab0ec13d05c248c4a8bd5170221586e03e808109a210c4269558387ca560ab0cc3970759585e0268391273d58561f3922aac270bb40f65611844e165aa6cc13b29b1026604b80990ba1582624c9608ac1f00dc0e187130e2a)))) (q (q (ReplayFast.packedGroup 6 0x13f45e183ed275d1f9e56a8de70db62f2c33087e718b2541c28a853f255a175c35987ef2f0e2ea2956c44309961a943dd8c5a98b31f9c3528661255a3164aacd72d17514ab621c975f2aca14fcbcb85c30bce13fc0ae81752e6e1fc43f787e90f4e1e5490883350f8a168c51d92ad14791f9e35284430a025e5c26587e72a0e14543dd8ba88fcf1404bcb87e69bcf0b2456a4c598886132c2b68de3096e31625b3d5ab06690cae1958b672ab22edcba2867f0cc2379cbdd8c96ae1f4bc4ba887fd0b4a4c2a6f3c4290cc2110c2838de72f6e2f32aacc2c92e892d9e1958b670db61ed45db86db2ab151ce214866116de2db428385d70d661fbc3f4930b28e64afc2d68b6b2e561382aacc67f2f1255645e556f3845e1f7aaacc4290cc2110c5e385d70d661fbc6f3930aaa93370cbac549d8cc25c5a6f3c5131bcd2c262248ae695ff08bc1a6949d25ce0cb2573d55922051ed633082c916de2d845b686358a0e175cb8786b286572d9c5868aff158a0cac5878679278a2b9a195c4290a0e198436d8b0b0bae1acc3f787e9257e18d4584832b28e518d621495070a2a5522195cae70c6a4afc1f785ed2de60cac3da57c1884e12dc6f1930aaf7f47ec19a57bd8b560cd2bddc53524295ee60fa970aa42b0d7416486a50852057c7bf84e90b6216b490a87deaf6f1a7c3e6930b0ff61fbca5557b5a3ee5eceaa687e88f770b2425b84270cfe19841ae944b1bc61eea7bfc35d0592057c7bf57b18cf24b22bd7c67328c55d4635186c10ffa5d443fd572d8cc2109cb9657ad854236aabd5c15d0a2a13ea3d4c1dd290a1ea417557a986da4a0a39ac2c7045e0774199873505d55e9e1b29546a75b14ec9d654cd86c617e411994ccaf4b17542f587ff05ba1e9c4a589d12f470a8430742dd8baa19e433082dca4f30a84a9f42dd8ffe1ff4bce93250f2a15e416e86948de71b7464244d78d421bcc98584d724f116be2d787deaf4317644bc579fa6161e34270579d8ad619e435086610ffe1ff499287952e2e4c2abcdc3652b0d1df633e86610ef95e6690887a28efb15ac3be5797aaca170cb2f579583423c12b8cc7fb23f2551ab7cc3ef2e3151ee3508c6f268e10a40af947b0d8a13a4b7c87fcaf2717141354b598bee177c5ac54aba9561acabc8c16707ee13fabc7c5f70a7a1b02bc6c5e104d55dd6156826b299e51b297fc2bb0bc24bfc11b9774ae0315b4b8053df8a6a4f7a2c1c5f10b054fb694d86e327da5b02a68c36506960b1c98194d12a515e2e04093a8af13110c14457878f2a483a956d705255a183aa4ec34d29395e162a19506a4db49b4b8d57838312063c04a816eae1f1fa495f970eaf030d84a3c577f82de0612bbed4410d655dee31f924b05e91f9e3308ba9178e2e1c3f38bc4aef3533c14b57778ffa1e7a3bccba917862f1c25b8778aeeb533c13557738b9e0fd41fb95db00655dc628794f2aedf1a3c32c576d845e1fdabb5cbcd0a7a2e1abb4c043007e1132bb3c51528b95d9621c853f09fd5d8e2e784fcaec3010401f82faaebf181cab2c68f2ac95d768488ff303323bbabadc64b0dad5d66b8687eeaeaf1a44a2c575582be14d4a3d84e2aea714c499b5751a6164a6ca2b574f8bf24a0a5ffc53b17fd5d1e2fc9746aa6b54d43f455558ea21ff4aaa462d8b5e18b2ba6d6b90ff55d26ba4974b8a7a14d4604574998e214cc60c57478bee2862ba2cb6116de2dc433c97438a6a4f3ab4cc6012d314b0e354860725855d060b49438ad6f2d6c5a296b716d55cfe22387eeae1f2d84b878b44ae7b0b3cb98573b9e2a40740cc90b6ae730f7c1d95737a7b62f0ab9ac42925361b8c27393ed17955cceb619578a41b103428c920d2e495cc61ba9378aa9b19fcaa657258a065c92b97c6030b115cb633e877da94e483a3bcc6610baa1de434e830f05ea1df417b47798fc21f6c99287790af2115c0ec810905f55cae28a9506ae53494c265477d8212076422b877d0af15c9e14f81d925295c9628c9336ae4709940c182f2ae432cc42818b2ea8e715b4a395299a5325c7e2e38658a5330b4494c571da8de19620c3c03d007e061ab8dc50728cd5b0628396c0ab6b56d46f257198bf61ee2b8bc693088a440ab8ac05300aa1632b89c5e90c1d5c3e283970eae23021c0ff570f8a664cdab79c4292de55c3633f82c5088d1f1e4d48c7b03ea1f1ab85c5e90cf61602b84d37505315c1e078810a87531dcc3b183a8ae0b19ec34a533b805e00c499d55d9abb2183ab81c4390cb15c062f987b4a41f198490756c78cc25b1a907c67d241d5bfe041859aadfb1754306553daa7a1832b7dc75109ce5be62d6930a8e83162c3a0858cadef048425856ab85a25aaab7ac6030d1a162a8b5c0f9023d3dfe352878d0f264c2c97685af0669111e3308446889b11347bf916aade70fbc27356f1a1ba3b7c0d98fd4ad5708e4b5556ef8b76173c13656ed808200f413256ebaa0e1642b74c5d517a95b9e017816eadcb040c0b756e384ca05dc17954818cfe5202993c691264d3c0605c85331e01509e07180b48e53509cb6b929b0e513b667e781b31db15b867688fc7036642ba8b4c39707f111368b5844d08a245a2b6fcedb1fa206cc86c567dadba59f480a56dd833a066478554d5a9aa5b727bfcf7f08963e0ab6ed0a31f8a06cc76754d5a9aa401c0d08e9cadb7) (ReplayFast.packedGroup 6 0xb7429793d709ae1b643be8ab306264f9432586db192219842d6950728ca3234b5d8a3e8b5b0b7429791ed02ca4f5c26b86d90efa2acc18993e50c961b6c64885ad05ae500c3308729147e1de4b5d8c8c947b181c974477d8b5a135c16e852f27ca192c36d93d723da500c557950728ca1b5c2da85e726fa1df493b934d2c260e323bec77d0cc20a7c1c3928b18da2ac451e8c1506263c026e1c5d70d652abe16e852f27ae135c9f2864b0db616b439486d928060b5c8f6815d02ca1de43be85152e6e1fbc3f48795257e519c6f1493987be10823d7c06f023d1df6330850729762a9c518877d18d91de630194db0a86110cb99849500f201dc42c83250626144cbb4472985ba14bc8f681650b5a135c9f286db05ae08eca018607055a0a5414c94cf0e52487c13247298c0e0ab414c96ed0a864dd4b61978a8b5b0b7496e852f89ae1b645e582dd0a5e16b495985c509ae0d0432586d70a2a0b0c36c877908860a24a16867f0cc21a7ca2086b30e5210a49074729a68e14be16e84d70db21de422182890a2650b4297833f068614540ae8bcb0cc21a7ca2086b30fde1fa495f971b154e26941898dd1069e18ccb8645ad8ef250b426b86d902ba16b44d98a3f18de3244150822d06ce1ca460b45ad82ba50b429784d70cc21a7c9a384290a0e4fb43d789391b86175c35987ef0fd24afcb8d96c10a2a16b4a8394812f722aba6e1cab11362379c1a783671b8524e6214866113a224e48fb8de70fd216b495f96c0a68f1a7c3bc852f154e2694518831323ee0d3c1b395489bc72a9cb4a8c688ef3135c36c8bcb09ae0b740b483412566171432b85cf09fa1404ab2852f2e6e1fbc3ca978715025a5462b452f85ba5d04a1c942d02c20b7426b86d908860a240ae8de324ae1714167942f0cc22edc21497350a5e1ebc3bc82dd059e5d8492b82470b8a50bca0184d70d1e5ccca0d4a2d864207aa297d3470a2a14bc36b868f145950b636d84d6a8374d0c5e24de385ba495c2e2942f09ae1b6433084430c761b6c36b851528364d1c2f797a105122edcb9a8de30f825e8a6f1c443136654846f15347947e4d1c518541b992231b49a3c5071bc749b4bbe44d789ae2f3247cc07d0581139e94d842909ce16b4b5c44d7a8364d1c47c84d70a0250b416e86611bc60d0416184290cfe198450485f90a6a5d426f1c42902ba2a041628de2a85b23e49a3941b09ae140416e84290cc20d0c9e6815d0586378e29a8de289af0b7436e84290d4219fc330966d240a05741b585350d8a1ff43fd929b09c613a42d885a10b5216b426b948105862ac455693792f49506e9a382dd11f21984a0d942d0a1e2a9c636943b862619fc1b5969ea85b59b4902816918d22a9ca9b89a4a8371b7447c534785ba23e433f9741285e59aca1c850102ba2edc2148a092e5a1fec94d853509c537461a7943b1ba25eca640c56b28364f6a47ccbcd11f24d1c640867f0cc25d0c5598a3f190e0b14b96856b2e994d1e16e93cd05860d0c0ae88f90852135433f866108860a24ba193471bc7510c2714c8191f20b74167834102ba135433f836b2e864d1c3628c598ff64a6cb6b8c16989b134c25648f991f2110c26582dd0cc231646408c7118d23134a2b856b096e378c55383132a9a1f64b634de3989a50bca1c8a31256a0da4a164c5985ba1984ba0816923da0d041a182c318b2325c6448ab5136a317c2b584271bcd31663508443099619fc540831314120da4b968de312f21ff4b868c59069e3172b96c3692e9d23e616e88f9179a0b7432b867f176e05a463592b3068614042e7974709fe145436097198ff61b8cb9b8bcaad470aecb514c6b82d25d8c95948f9a80619fc9bc91f106821714123816902c231c447c8a3106d617e494187ff0f664d0c63586912e651df618996ba8657109c3be42dd85ba0cac36c8bcc85bb2b5459882dd2aab2edc33c86612f751ed611b97748c735c64ac342dd8c722c1c3da863916162cc4195979b0baa19e4330979d05ba0b0c5308673273118b6189835f059219e435295550c5a5c3231cc7b516620d7c31c8bc72b0e0b745e1463996620d7c16487b50c725caab5bc67306be0b2433c850f2ee21af4b5b85bb045e5c5ab95cab12b562ab231ccb3106be0b243da832b0c725dc4b5b4639865619cc598835f059219e43528661045e143c35e85bb2e2e109421c8de30c721f3497687fb066a5eac978571786be0b2427b84fd0a2a0574bdf86c4ad6f26c44d795abaf3a561aa39c1dd21e1515e21484271899378e22184cb0ad6378c25b8c56a7bb19fc3d887952e160c0434a53afaea62d1297fc53b29291ed636e832b86562dac3da520f8fde1fa498592bf28ad2dae1ae8ad48f6b4bfc36d8b6f25fe2dac5b08ac50cfe1a7c3da947296d72b143308b6b16b6109c36d8b6d2d6e541c28a944b0ed21f649074b6baebe5594bcb86db13ea180c2808b6d16d6175c35993098efe4d0a97fcb71158a0dac19552ad8f8a4c249a14de78d3e5ed2195c32b16611f9e1a793bc8d6317ac9ee432b97960cac35887e698b31984be047e78fce2b5433f8bcd2e6e1fa48f392830bee2e1a358c32b0fce1b7c6f38ad515fe19fc352866108861ac42658bcd1752109c25b8de326161ff49468b868d631404352843912f24bfc5e6976b14125d1c9788233299a1f743fd86b102ba)) (q (ReplayFast.packedGroup 6 0x4cc29dec6dd178d4ebe28d92f10ff64a6c8fc9430934f200c4d39215257b1b745cf52158cfe19844db4d918d4a17e411987b8934f1b7495e48df8cbe0b2418981dd2a8e0d2439487509007200c1af867f05921a946c892152b0e1ffc3fe93250f2a237c338851108fe178c4d38c258ad6197c3e793ae934f561c3fd91f9134e08bc31c83351552057408e93310312195c1c482f691c337445c248df86be0b245dc95ab11be23846125331823a503423e83e1031206340e39012a42b200c36e8bba9b23200c1af8d910bd6561c3ff87fb23f2485423f85d30bc631a49f689a4a42b200c0c38c2c9b23200c36e8c6c9a3b198cb414c2586be561c3ff93250ffa19fc16486a50ad6197ca9f969f2a4a440c98580d7062e0c542088393273d26de16486a50a06146c214970e90071b74287867f100619c423f84330b76178c2c997170a2a08bc97887ff0ffa4c943ca89b7275e25ea4dbc67f08665c5c11789b70cbe30944a8952f09661a4a612d695136d200e36e850f06be48542f5958728361ffc3fe8783277a057468e8d910b76174c2f184fd09f625cc21284390a2a200c998867f286630926c8d5870ffa1e5428794f114f65a545cd4d1d8a1e4b641af95870ffa1e54a0d86a70cfe0b243528661097a56ac34b830f06262a0c339977129e254cc2dd84fd09f6109432b843926165ca417a812f1a3a492c1828d90a77b0d7cac387fb23f21ff43ca850f05920cd411793bd12e6178cbb886bd14f6196cb4153bd86be561c3fe87950cfe4bd290ac6dd173e1b7495e850f0cfe0b24352921502ba50ac2dd84fd09f6109428a92f1277a1ff2a15c4bd0cc2143c33f94f10d7a190427c851528564bc290ac6610a1e19fc90a85bb0bc650b4117897ca85b0d7c16486a5066a1f74b8b87510b4a1f3a90ac4bd0cc2143c1af867f29e248542d5928328571ff43ca869706262a1290ac35f0592485419a541b830e2e629f6c65f27975ad4ac553bd8cc24c2c2b58bd0a75f440c9b483a3096611d29b4c65f0d254d1e2068b88900708bcac593cb25da17ac401920f18714cc632f96b4a6070f8423e52ff866a16ac2d89368a5d32624aa38a8ea5cf0e8c23e52bd830e30e2939c23704cd48569768803241f14a49784f7fa5da200c3aa8791085614b436485a909d13c06255869124bd378e33f8de29bcf4fc40874de38cba1de26e8c525081a157a3bcc2c906be4c0c35a87790f5d321e03f807d06492d9e07c96c4930f15b4a759342907b17e4b2b45b386d616ca3f6c18715a90c2e189830a8f5f4c0c9de47798fd216ac90892728de70424179434589ea05aa195d44d130d0b761648334830f0b741958371179a0d1419582dd06de061c3798a09178615ac21486a10cfe1984b9687fd29024c2c54082c30ce62f1c2ea9398830f0d1419582dd08862edc2878383030d1bce36e834585ba0cac1b88bcd068a19fcba18bca868b0cac16e836f06e20e0c3bc8bb7179a110c0c3867f190e1404379418782d2061c1a287af0316007c03696a901691de616e838306560dbc1b8867f0ef22f340b4867f05ba0d64330844316ce0b6c3d785010fda4a7c41e972d18af1ff43ca9682907b28fc41f883d0bb65d9c94b47af82d2061c0c4834500421eba5b3cb67059e2a023bccc6f0ef231c25b3c16927824af494f8b670a022f343f6c1690cfe0b741ac86610fda5c64b9647ed947e20fc41e85db2ece1fb25b3c169030e062c1a2806d016918d616486a302be3dfcb7d8b668c5b03fc097444988920cb22d7c34d2856112697386ba8657112436c832b0c5a19fc33085af242a14cc60b45af865610a462b862d05921a9416e867f06b219842838bc70bae1acc3f787e9261648442d7432b86562eda316c4490656315c5b6862d16c2198431a4c578db611262248bcc955f047c04181ec88930cacaaa844906560b741ac8b7116da2d84b9095870ff64a6c9d7444988920cac55786dd18ad324610f927698af0b2433f82dd06b21984a3d8c96955f1b745b749afaf6e167c2d295350d651de6357844305121bceb9b87e923ce5cb4504444986562f3433f8bb72e924f3a195c32b08921bca195c4490ef22cc4164832b0cfe0b741ac866117965dc45e38bcd2e560c4cb4f432b88920cac379c6d9179518b636c8b6e865711243bc8b310d4a0b244d7862d0de6317c1958c888de70b741ac95872f3a1ff43c192ff18ad18b64d782c90d4a19fc3308c91192618b462d842525fe1bcc3c0856b0f9926be5e684390c5a0b2416e83592b0e5e7464389af2d6e18e4b95462d9922324c4d896b715620d24316477988921b745e545b3a5fe14ec3c197768893112416e877906e62cc416485b3155d2bfeb9196a4955f2f0c34f856b2ab116ce5e38a09178617bc11985d70a7e10e4164869f0cfe15ac3be85012cbe13e41f6815d0b664bb43e2477d8bae1a7c33086b319021fc43f793250f2a52723bcc4490d5e1b7a2d6c53d1829112636d8449166216b45e647298e6e0b9a2d6c67f0cc25344540452f92d647dc538444988921b6c5e6444985ba1afc1bb82b508925cdc3f491e7289a2e1a224c2dd0d7e0ddc300869f0cfe1984280852f046e1784998826726a62f0c59881d903ca15ac2ed82c92d5a1454a4187ff0ffa4c9498584490af514be16e8359166225e41648afe89af143c9dc42dd95aa) (q (ReplayFast.packedGroup 6 0x16be2ef85aea693061c2b383150cfe2f5c5f5933da42a4f6a2b3c6dd0acd4ce604093eea66314245f5456786ba159a984c5d516134da4aa888de8acf2c240c384bd062a19fc16486a50ace1c9c5eb456797ae12f42ea93690ace2e4a97fd2110f892c2618a8be4865f175c19748df8bda103430647df86b6276231ac8df0db6237c31a84430db20a22393c66116121f7a31ac6610cfe061c39386350bae485435952f18f2a4bd231ac635177548569c992f4a41f4c249ed4727a41e4852202c5ef081a149c05c87270abe07cc3ce858d0ee21012393c5270172157c13f87270f2d4ba633f97b925ab4e6c97a52158c6a2efa907c6d911bd159e3ca840d0acd378e354868f0cb212c492a879b829a56022b3c7c30f361d442af860d0ace16ac0cb83348c6b18d428187ec8c6b10a4330867f06ba18d24d7c2c92671237e18a8bc1030e0c5433f82c90cc24bd43ed96b90ad62f5a3efc56b294e4da23e7c5ed081a5bf239dc73b0611164ea07859289bf4c8c35944dd985a12e4610432ba3f24a6c9984315862a0cac18b84dd0f9e0b241af87fb23f226bc11784dd062e0c543ef8bbe89bb0cac90784dd062e0c5446f86a505921ff490a856b0cfe197c98587fb23f21e543ff831706560c544d785dd09be4bd45d149af89ba0c5c18a898089bf197c26e8317062a0d7c33f850d135e137c2fb92e898af17ac30644df8d4a109431984df0f7120f6128955a89bb0c5c18a883d09b9137e2d884de89bb0cac9078c5709ba0cac6f19215135e483c18b832b062a19fc3fe879525aa2e8a4d7c67f05921a9428684332a5e047433a847d07c20eb4b0c843f2e2e14542d189af25e1485618b831517a9378e18b83151511137618b831509ba20f632f8bd489bb137418b8315177e4ebc19547cfa6924bc226ec315062e2efc18a832b0512140418b835f0cfe0b2435283270a364bc45ea88c3118a1ff42b593bd0f2a4c2c5f184dd0576178441e8a11286e5a0c54443178f9e0c5c195835f0cfe378c28092150cba517429289709bc71f3c18b92150cba0cac1af867f28360b2433f832b0cba0c5c6f1834b0f9e2504352850912f625cc4d7920ea42b176c4bd4aff8a0a25da4d7c675023a15ac3ff87fd264a1e549858425281a11f425983a32429241e9e4855e90071f6c3ec86e323ce52aa3e7c67f06be0cac32e93ed0bb61f3c280941a8f9f241c9f685db0ad61974195831506be19fc16486a515fe26bc97892ff0ffe1ff43e78802935f14542928b810a12548c4d787e9084a479c90884f925060574bde52ff8cfe0d7c19593ed120e19749e585db25e251743ff8509264a5a1c5cf8a030bc208dca43826695ff19742ed942b05122bfa483c67f06be0cac32e93ed0bb650ac48385010a1a2bfea2e85251709241e57f811d0cea19fc1af832b0cba4fb42ed942b0ad64f2c48384332a5e11f425983a307c20eb421f851525e21ffc3fe93250f2a48562bd869703b24cf2483c11d05921a9419388ad115e2eec15d85e1286e281cb9689070ffa071c985842525fe079c90a5437846e09ac13380b30162079c0f292ab25fd4fb69f6865d065619fc5cd84bd17125584a26543382ba062a9f6d4330a1a2ee41af867f27da0caaa19caff27961974195835f0cfe4fb408e867506be19fc5dc86ab086654bc23e84b307c25504b8b85ab04664a0c3fe87950d2e0c3c17b865517a25a645054affa796378c1a5865d065619fca1985db15fe0d7c53d850928ba149453c54339bc60d2c5414aff86be2a0c2b585db28562bfaa16c50d2c512bfe57f850d14fd2bfe5428a7f08662bfc4e4972d10061ffa57fc5e1057608dc1358aff04cd50ae28d850528b9506e294945ca7db057ca6053cb8d7e0c546c853bdab0e1ff43ca95250aae4da2195c3150d7e0cac6c8c6090dbd2fe61f78bf891bf08bc4c0432b978e36446f1834b11be0d7c33f8327065613549de82bb0bc25bb49e58237150222d4133826b03ce079405980b125564bfc29a815f0a0250da9e5c32b02be20f450453bd9b220c5c4bc5331a8fe13a2195c32b176d4bfe08e8675281a11f41f08089075a07140179782a42b0e241794907ae5a20f43fd815d0dc655bc0c4432b91be0cac15d85e10d5610cc28689070c0208dc133826b299e2bfc14b8675023a54bc90f847d07c255042b7969895ff08dc30094cf05fa0a5a483c8df1b22378c1a5850d086619741af86bf0cfe0c9c1bb8a810cea0474a97847d09660e8c1f0974725061ffc3fe93250f2a1a5c1878aff071a07640f381c7038a241c2ed857a865736446f1834b062e197446f867f134a252ca9784b32ac20caa4a3c125128d364618a8bca984b196408182d8934f0eb423e48df8fda2e62401c2331b22137e1f69716862f0d346f1431586be19fc16486a51006237cac387ff0ffa4c9418a86710a2211fc2f1831712f6561c3fd91f92de50c5e3ca8c24862b200ca0d92150a360d7c46f95870ff647e43fe87950cfe0b244d38b9b2a4a4da4208855725fe197c1af95252a7e035cac387ff264a440c2ea856b0ffa19fc16486a52d3e4c2c18b83150e661cbc26f8d91054d269e5cd865f06be561c3fd91f90ffe17ac2ec93ca91bf200c1af867f05921a944d386710a2211fc36e85e3277a146c97887fd0ff647e45e8897d0ad6197c46f822f26162a1419a842502ba) (ReplayFast.packedGroup 6 0x5b8a118d70b0cea50bc50193b70c864f04009926d0cf24edc9eb83590d8a1fec371934125361ffc3fe96a902ba0c9c2fc824b24da004c2ed86790d4215ac33a82db0cb62e5c1a8875b159e228c45382310f72136c1f883f326160b2c16642318b6208c411a84e9085a10bc00a53b7adca19d44c8942f24da004c2ed96e50ad619d432096f70a02289c33c86a10bf208b436087ff0f720fb49db56f7a85e004c2ed86a10ad619d4b7b8a0328ee08b43ff96f917015bde33a8b9697eb5be45fa56e5adca5bdcb8b86730cea140414488a511524ee2b8bd6e52dee5c2cb86c6730cea2e8ab85d26d0cf2004c33a865b0bb64f6ca2e87e906da479cbc7942f14295bdeb7b96e5285e5c2c93686792e1a5c3e97886c4ae1b19cc1b689eaae1749b433c8013242b4854b6356fd8cf25ec4a3a9368adf746ac0cf8f32adef49b433c92f129055b9693680130ce65b94a4183150ff61b8cb7b96c716755bde93696e5062a5bce33a8b2aadcb5b94b74c675159d5b96b7287fb0dc6004cb63867315bd5b9693686790d8a5e3c1b28ac28c630d94318565786b250e2a1fc52928ed49b6a1f8bc92cae004c2ed926d2a461fa48f3852929062b72b6bd27d0d8d49b69368be8ad8f176ca9156bd869a1de289fd13f1e1209d488c56a593d20d7c4fd46318d8e1b142d58630a4db1b6c93655d78c8218ecb5e84a6861b0c341da96f6936f1a144db54bf8bd61b1aa4bc4290a0e55a23fbc22f069a1fda3f5c40d2a461fac903526d8ce62f9c936943f8cea2e82936cbc917c2004c2ed95230fe21e9c46f8b8ea42749b4a9151eb8d3e15ac28396f90fe24f6a009c01317a516763428778862f4afc90891ea8027004c33a8b9a8027484c50596a500261fb4a1f95230b3a0c5c33c92f10d8150fe0098679242a1fb2909c0130cf25a943f685090cb6484c1b6801298eb17e4bd44c0186b2495a3bbc3dd29c5004e00987ec8753175ca914013abae5a945eb8c010fd2548c2eb8c752d4a30043f485090cb61e5c3bb8327097a0ea45eb82db0852115ca1f85150ac2157c09d80129803300428a8bd7075250fe1b8950698034afc25e96a50a120ea45eb86030cb6190c1b883410db64f5c0ae977d28ce1fbc3f98c752f0e1b942af840d181655946004741aa86079c3a04ae986b25d021d4cbcf15d21fb41d48bd70bea19ecbd4867b25e34bc43fe53fba87e4aa29b7c1710719484e40192f4a3d300dc01d8458859b0b3400a4c73aa4614749364b138cf24f3a1d4c3a90fd9114e2b0855f0282035437543a98752114c1938b1288a70ea40c384bd2d4a142432d96b716210ea625e96a50a12196c1d484532d6e31cc59a4453897a5a94284845318e7196c31d837124ae1b6c9eb85c52efa1b5c3f98515292d0ea625e96a50a12196c1d48c732d6e2ccc63ac6db2d8231d2639cb3518e62dce1b897408ff30dc492b85c50dad114e36d8b728753147425e96a50a120b6c32d86430ff21e649b780d5037e004c3f483a9257e5adcb8d8b3502ba4fea009c4290a1252fca29921306a21e343ad877b0e061d8c22b845302160f4400943a988521fbc3f4877b257e114c99591e907a2105c1f883a8ad835d0436a8b478c8619040b4929f0b9e13fa574ca0b285e575a18bd6a50a4a50bc5a3831715d15ade33d85d72acd2c4e36d8b73030e2c4a3bfc5d72e161dfc35956b5aa860bcab52c67317a95a1e09b86eaad07036c05d566b8bee14c4360474d87de1d32b2bc67317cd584e1b2836b158d575e599818715ad52de33c94b72f61562e58c818716ed55be2f685ef144555ae59e9559830e2b82aaaca292e7a2d4aaa8c2bb2f19552623a817f08f554d6334936caa4b5a14b725493a92653a2a75c09b02dd534636d8546a97714f495d474d8bee1d32a55c5210d064b22a53c40d0bae157c3f586b2a93b19e436054878a0a4f6a9e7c51b279d49861049260a90b0b5c1a34de7827e03c46f347298e521fbaa40c0d12c1551fe08e867527f951ee215852b26554c8eb57932327b54c7698e95d6a8af1e9c3a9544b81de1bbaa21c6552ef550de28d956a8b071a042c1541b8bae5ba29f7c5dd29094f2e1f49388a75f073cb0953998cbe4e623bec3210ef949ce1569272a693144499ec5e323c9315609d86ee8f771a34b97477d84420bca393c15d0309159e36a9032880b0d244e14187880a061c28484bd0ace19fc16486a50db61b645f1872717a9167e1be82f4880b4d2436d87bb0b3e109c202867f05922ebc3be8baa83a3074410247bb880a167c21393ae8b3f4e6c3dd8c550cfe19842cf956698ab19843dd867f0d4a0b249a484050f9a1e040c38c550cc24c2c3f786b30bae387e36d8bae8f774e6c0c384050886132c9e5933d26921a9470f85150daa1eea70fc5231c3d4cf60c386610cfe0b24352933ca7db14549f953cb880a4ebe5d986d926914e6e25e87eca67b1f343c08c558a46512a31ac429084e3152202c5670db618d42b3853f080a1404b2f83f7267a1b640608187083214245c88a1117c602e4293840d1e554cf62b38635080a4ba628083732f2d10162b386db080a19fc0c392e917a21014998c1870cfe4cf2974c5d7242a548a202c5670db618d42b3853f0db21a3c9f9818717c6159c3478a1106ba08cc9748bdd0c0612f45f18b9125d210145ee4567a6920c542b39331030d))))) (q (q (q (ReplayFast.packedGroup 6 0x49b411587ed0462004c33982db0cb610bc0c38aef030e221444381c10db62c7a217d26d04561fb411880130ce60b6c32d842f110e221436d8b5f163d10be936822b046219cc379842f132d114e33f92d5268510be4c2926d04561fb4229842f04e208c433986430c761b6c3fc8371188614fcb598367017231f42818f14930b08c433986db18351bce936867f04564e6c3f6842f0462004c33985d50bde2c249b487e10f4e183c1508bef06e24f5c4c444538de610bc115823124da004c33994a9131e576463285d50bde0dc43f692f527ae1f844d087a72f4510be4c2822b046249b4229842f030e1b6c57c442f88a6261411886db085d114e57e8985046218ec229853f27e6279a4f8c3f315b1279e1188013045649b43f6921513e22ba44f349f1846208ac93681872d821b6c4fc445395fa2614115926d1466114c4f889e1030e27ca4f8c013045649b43f696c70fd24afcb9289df045649b40c389f088a7004c115926d0fda08c416d865b0c764fb42294a3384625cf4009822b24da1fb4b6387e9257e5764519972514392bf64c282310ce62dcc36d8a4c931f263c57e4b73846208ac93686732e7a265e36d8b1f030e2de24c2c22b24da004c33982db0cb61bcc4c2942f132e221c44287ed16bf070457749978baa19fc0c387ed27362c245a649858fda4e6c2ea89eb130a28824c7c18716bd261633f8b088de7196c009926d0de608aa3dbc00703bd1a7602592608ceb0e942bb41c18a4e12f40e0422b845608c433a966a84575c3434e80130bb608ac28293db0fe21e9c46f87b6845719d45cb89850d3a08c411586072e1a004c2ed8675131e1fc43d388df17da264e1b99564931f4f6c9748b94930b1a7493680130cea19f425c930917011c360af94690c6e138a34ec675173108aeb8680130ce619d4115870d17e2196c33a8673002649b4b86822b0e1a08c414493db0fe21fbc99287b30f2a440c9388a0315d22e743b7869c8e1b176c5cc88df0f821b8c14493da845719d4009926d2e1a08ac3db85db0d3e08c45cc8a0315d22e7446f82330cf61f043df970126121b8c1f684b927b61c345ca47b78cea2e02386c5012cbd08ae11596f288131024ad741b982be0fbc0dc870d253647e4274863724d517ce33e83b70be6555a115c22b2d8208c2115c2312e7a004c2b586730cea57644c786a3130a311451585d50bde0dc492b93d70456265c150860f0f822fe43db4985931e5764118973d064e19d432d837124ae4f5c11589852aaa289c9b68a14930b004c2ed86a30ad619d432d89851872264c282945317ea1fc24c2c6750cb62dcc4c8936d13092dce33986750cb62dca4c7d5d904625cf433986750cb630cc6178a2506e24f5c4c78b7385122dcaaecc6db046319d411895d9174949c633e9270aaf3061c1a689648f9317f4abc469d8cf617d42bf42af8bc20aba0e0c5d511be10343e187c90ed61e5437285770af21a742b283a5042206fc0e086eaabb3004caec823124da0fcc5ef96578fda485633d9214abb308c43398beaaad70bcc8f4c1cd04911bce9cd87ed0bb6548c28487f10fde4c943bd87952d5e4bd434e81d90c5e0c3c37984569827061c5784c018a4e304a1f9c23124da19d41f98ae92ad62e92574d26d15d21fb433a8b9915d32ba41f980130ce619d48f48b2b2bb2595c1448b9727b6057c3f492bf1801595e33a91e924da2ba400985db2cae2e5433e84b917022c24b35c6db173d595e320867523d2576431d853f17024fcc36d8a03173e106405c840d1e565e4406055d98a4e2e028f4d1e90a4e0fccb2b926ca3d32ba4284926d097a004cb6387f30dca57642af44538a1212f4b6387ef0ef647a43f986e50f2a1fc499285db25ea15dcb57869d0c5e19fc1d2821108ae114c002951aabb349b41f995d92caf2ca40c38accabb349b4206928b030e4cc636d8b36a5171b6c56d51eb830e2b42574d26d0cea19cc5d183f31676061c56f43f38ce62ba48f58bbf07e619d45d1823117d6004c32186db285e0dc45f18a1106824f5ca8385d50bde05744c0851528ce0a84aec51eb8ce62ba411896c117d50fce320850107e619cc33a828895d319cc33a8ae9051219042164ae984622ba433a8ba524da004c9988ae096e717bc150928a95d3004c5b98ae906e2541c28a93db0fd24afc8f5971a95d30dc45b98ae924da004c33986752a0e4f6c3f797872e822e9c9cd8513234a4eac24a86db27512dce33a965716e62e5ab2bc0130cea0dc4a83851527b61fa495f965695d308c4009867506b22ba45d2950727b61fa495f85152e822e5cb2bcc0123d70574a1c4c0189ca2d1e1f78b8095d30d64936801315d22d1ca83851527b61fa43f992bf0dca595c0ae971b0fda4e6c5c2855f081a1b6c5dd4b4784622f0460082310026176c1158241142647ac5c94231a4da08c45a385290fd92d0e33c966a95cb2b9418a8b42acd75a2c9b44bef8ce62d325a3c2310cea2fbc118851524da19d429e8ae3062a2d1c59f53c78a6a30b29dbcb51062a2bca5f7c5350a7a2fba5aed2bf278d229eb92841f883e59aa451c6731721136e1239427031510be517942f16b910b628083f382d25d8ca2343f18282070c967831c846349b4b7287ed04610b3618a8ada85970c544ad4231a4da08c418a96e884635bcc33a867304622e8a11ac30f03b2) (ReplayFast.packedGroup 6 0x15bc90f82f7046216fc2e48327186a03e4947809b052e0ddc9b74c3585de195431f82f718ca33ac69782ef0ade18fc32a82f5243e293c0af82f70462047469885b70c7e312c61a850f0d7934c61778a4f02be061c63f931d0a1e2faa697c34d130533ae31f82ef0caa0bd40ec85c90b6e26f4525826a949f34bc68383051a61292e32a82310c7e4b524dec3550ade0a7c15682bb148a295452785db149626f2423c56f243e16fc2e4857300e2013c42381eb055a0a5a4ded6cd2d5d255e17b9443124f3194a024925a43e5de2416c1dd1add1606abc856f0ae609c410289bd124a17d40fa8d8907020e0c6a6882d16ee2dfc5be8b71241e15642c0482d9b0e360c2e48655253e33ac4938cb104a220b2493cd8705de361432a85730c7e249c0bb82f703de255c1268d6a99d719542e4929f05de36142db824b2bb609ac49386550b924a7c177863f2ce605dc9fe492782ee33aa492d5790ade249c49289991669501668883051b0d326e2e48655280926f62b7857304e208141aa86dd0b22365c6f781f5070226f4bd68c9aaaf309c42b7957903ea2f7aabcc3270ade15cc10283771b1155ce1ad8b3503ea27fa177c6550b920df48f885bf070e328414a82ef1b2e376c6d58def04e627fc4f68329060e3524aaad3911a515286a508e24a7db0f3c7124ff18ae2567a650c56f0ae655f264fc56f0ae20f1264cc25104a635b2620c88b124e07d44234b57ab4e339a4e1d3ed1b4526662e486552aa91f7e3ef8a7688a72c9c534834b15950bbe2b78573044e08042df85c90caa16442cb92a51fe201cc03d808507d20c9436e838707120df48f8829508a60bbc94c94b5193e55cc4cc927503b24c8c64c958b188126664e0896f2af22662177c6dd0ca615bc31f847508f6140417792751385114e32994350ade4a64a5a8c9f069a2b2c4ff8b3516fa114c5ab4c9f8ade327c5938ca114aa114c625571995c22e945f481871679270e4e189b9137a24ec9078964ae2f4fbcbcc9546ae2b0fa4112c22513cd5c362b992eaae17353c1268d52a63f5c2c98f52758b9216dc93a570b869e0d3453b4ff18ade089c7f856738b7e171c32a85b714ee21b4b398956ae07512464b5671908a211cb3857019a5206446a456f9995a353c1278d4a905b20b44159670adef09ac0f556f384ea3532b74cd07199a066469556e59a96354416f8d52ad830fa44f356bf842e4a82aecc5b70b92099caec8daaad17020403f89e6acaf35c46cd824f196d59466d28d7b049e330ab1ecd991ade093c65a562b8422084c6b655f3874611eaaecc63f0caa0bd46e08d811bb60b7c126895689cb0fbc27255898ade15c424d83c6aae7140498e8288aae314245d2556d89de151a987c46d261d555e1a7932eaaab59c494f54cb82fa05c49af54b59b9e354aa54cd8105be376aa4ec655046217242db85730c7e0bd4a99898f251e02c4135546985c6546aa31c6550c7e0bdaa24cbc10a0a2f3298ec5730ae24c72525c5ef0bd2292a26fc4df0aed508e06983f0a7db33b42278d9ca7af16dc31f81810d794e762b785712c794c76ac492d8a61f0f84b314c798a2e31e2975c21d03d54ba632985710c7e0f8423c83b0a5af355c65d8d39019a04ec98e52d5aa6602c494752cf81fa57ca2c0c67b0cbe4e742c0510185c20b8c8805299a5322f22952c3e713cd4a8e009976128c54a663f68c3ca5270f94269526d8fda2f22471c7ed11c5485633c851b0a0619849cd8b5d2ad9429e9cd86969eff10aca5a4efba3a23ccc1fe91c6992b1974b5b4c7d8d1e10e44954bf580de01cc26884d30d1e10c44954bf18bee5272486c6030d1a5c522d6c0412c55160e2c1890d0b5924ae0288055096116b649585290b5924ae28a892b12522fd25a4c64b2d7d160e4868b7b0a7a2d22186c68103ea4aa41b487ff0ffa1ecc39f830d0b05243663e837118fa24340b48bee921f1544859490d921a149c29c8c5a921b24342918c02921b1454486890f17e131f65a4852716d9319e1b2947d23f649aa632c0f72891313602a9650988b04a46264c3381b630be643838c98370dac1b689e897f314742948c7e97eb05a4b684bf182d24e825f7d7650b8655925c5c14b291d2de63ff8b73a64a4fba5afd47f023a50e41bd8188963f0d3411783630c4b17e431247e78bbe1f9a584c35d25ad2bf605d939728450cd60c98f16865714b42158f7f06560cd43fd85ab0d912be695192930fad2ba61ec83c695b30b1c3348448946718ac35a49f980261aac2e383f72e3913fe355971f09fd27ce00986ab087214fc34792992ec927c62ef87f689cb14cc27246e78dce0cca4f3c56f0b2d1b0e96781c28c4b1b0c312862b2995189694186250d8526861af9572932f175c35a4885846e22124c7c22103d5261616a8245068d228e78290a70332402a443cefb03323ff22cfc0130b3d221630392ea8de7025401946738bb64a92217c6ab2e050fce9cd8c95096a319a118c013008200fc17c422b80260b3cbb0957083834c54987405b8aaa4672009c05b24da08ac00983f31146595c5c5405b802649b411581c100b608c43f6405b8cb649b411581c1096e17cc33983f317b90056381801500b6042a118d6c72f0e1fba0e0d26d002608ac3f681c12d8e1fbc3ca865b273608c433f86928463004c936822b0fda070490a89f08383)) (q (ReplayFast.packedGroup 6 0x2ae46b94a4f92ae293c1bd8abf1ae60e146ab813b00162ae61298dc892af03344ab4a4f85b6565452749bd850e4e5a0aac9bd1aae0dec9838d3902aa32ec55c83851b392ae60678ab92ba926f669c813b164d055669c89bd164236740aa8b279b9203c41bd86f502160b6c17295951ae505560aa892701ca00f41bd871b027e04cc6fa8d1507ca48cc9828d8b043e35cc6e4824d2bbd2c86493803d01e20dec37a82231642042c09f81331bea34541f29304964315cca0e8a4f9ae60b946e449bd9aae34e4a67819319ad249e1bd871b006e32846c5804b14aa293c6ce820b1642355c09d89bd04e209d466b95bf164e2c846508d8b149e3674105804b124e00dc65d8ab925ad2c9e5278d9d1942362c01b804b06f61c6c52a820b1642355c09d89bd04ea335c138937c937b26f4493937a9643293c6ce837b0e3632846c58a55260e0424329863f164232ec0b993d7030237dc23e92d905112c860578ab98ae6092c12794c31ae5293e1bd871b1942362c52a9307149e335c5908cbb011a02a4125970d157235ca590c573283a35cc6508d8b06f61c6c37a8dc905ca577c1259427012a34e4078810b0276255a527c37b0e3632846c58a55157e293a58cc2e502152afe027822306f64c1c2b980412b2a07aca0e82db049632ec00595d5026634e49678d14949f0dec38d8ca11b1635cc5278cbb1573372412995de949f52f45278dc894ab37cc2b980d7019603446ce8cd719765074a5e8dc91ae6293e12595de924f0f24493437b99420dea4abc3851aad249e2b7895686f7249c6ee837b06f236721bdc9271bba293c069837a949f362c10589271bba362c02580370ade293c37483c92c2237f2527c13b06f70dec6ab4957ac225782493cd8b124e362c39683871b3a082c4ab8df301ae0aa44dec56f0c1216446fe49578ade48846fe492784e60e1c6ce49258f8237f2435d5891be120b632a863f05ee531a3e0c56f2bb908961e482252bc117d6106830503ed1606a548dc088a7031c0698cd285df00fca6542318b0206440c98cca821f043c22985f504620d642e485b706ba0d9c4ff82ef0f820ab413347c1821e08c42fa845306ba29dc416831316f917d608783590b9219548f842ef8b7e17242b7921f298e0a52118c7c10ade15cc102810f08a60bbc18083031a1601442fa82311b0d17d62298367021d0bbe43581d90b92043c1ac92570ade15cc3e0820505de114c6c295730bea26f4b8645f58f8215bc08784530ae6081417785f50ade1f042b9820505de3614620949c90d70bbc32a863f05e91f06087835905de16fc2e486550ade18fc3e08295243e0bd2433c24f2ab51f06087835905de0ab43e0482d92de2ddc177857303de20b453b47c18b7e172432a863f28860bd4b8682948beb37041808d9688a70bbc32a863f10ce114c1aa89652e1a326c17a886b15960d245344453964e219c64d8acb08a62c8415d89652e1a0d34435445390ce326c2b78b1d124a27b42fa8b19164e176c14f82ef0caa18fc30787c30f821dac37196af2682076417a8452924b219c17786550c7e0ab44b2970d19360bd4229886b96320bbc32a863f05ea249a433c56f124a2c9c433886b1b56043c1ac85bf0b920a546cb827313d9219e90f8866924b21ac087835905de16fc2e4856f06aa1b744b28b211b560a844f68295243e5762435c56f124a508459343f1abee3552087c10f10d62c9c2b78b2507e25774492c92510cf2c6417785c90caa16dc31f8866924f4cbc534492591160bbca4e95a887e315bc0878b1d0cf62c644358b270cca222444582ef1bde37041c08383149e376c6d58d6903b2084c06996af26464c943f0869313321564565834b07e121ae08782ef0caa16dc2b785730c7e0d5436e89650b222c3c6f783810706293c35e8c351bb636ac6b481eb05ee094404395d31992267cae0486784ce0bd44b2955714d1211e2b78573042e08022c0cd09034a333a188c03f0ae615c404d80f900650a0e2b7857304360802087c58105de211c6e2810f06aa30d46d686550c7e255a087c2ef1b5a24940878283267e2662141c2ef050636b4492886913310a0e32a8dad0ade18fc17a82f7243e249a087c2ef0caa18fc1888d11021e319417b410f8702366c08780c9019e3354a678cb6821f0bbc6d68283062234441c08d9b04262afc55c85db0cca29dc087872f2eda0a9a087c2ef1b5a0e046cd821318ca33c409e886b10ce1d1c38186ed063e376c1e4818713ce043c04180ed02510c461778dad0ade15cc1828d870402086c6ed428385de36b4492856f0ae60c4452a8d87040208141478283243e020c66a8d9b1ae257b49ca8d11034a34ccac78cb7049e0234aad4a5585de36b416d8573060a344452a81290106051c0f695ce94ab0b6c1778dad01ee573cad48dda924b01440299404908f211c2c085bf0b9216dc2b78c35189634b452a82ad124a099a52ac5c90caa29544ec834b16fe27fa625c5c90caa10149e68b7face24a7a202d31f16fe101455f4a4f85de293a61ac2ef0ade15cc1aa86dd03de1644527cdef07025762423c58105de195431f82f5108e08c62b9863f05de195417a8ceb131e5c3461a856f0c7e0bbc32a82f5243e0bdc11885bf0b922664a9989ff251e0a5c14a809b18ca293c6948191070635a261ac63f05de195417a8ceb2e1a) (q (ReplayFast.packedGroup 6 0x497c100874707fa34ec6c78da11b9a32fc048820b04a209d4aad4747808e32f47008cf71b1a35d43a38dcb006a0f5409f82e504a649824c4c57107c20eb24b4ce1707fa38224abcff10021249e2ee834d25c12496182951a90d71494ba447158ade497c6ac83fd0e291d1e2b7925f1bfd029600880a50e8d0bbe0bf82ee8e8f1bc47f88e168e3704cca25437f83560dfc65c461f8ade187a38ac5712b3e356a30fc61f245d1bce3798010814b004405286f39ad21bc62b8954a814b029400846bb9c36121c6904675869a1aea052c5c7016e032c02380430b9219542db85730ae218fc37982ef2b4605d40bf80a5253e0ec41d6851100e6021c1f1803301da19d4696871504d519d622186550ade15cc0f594c50cea1bc46bc960b04024cb2378c6f11bb519d66538cf119d2094c33a8989069625a238ac38505ed1bce0c0817d09bd1bc6172867594da2a3c1a6894289bf194c2b8863f07620eb41f0847885df15c41d883ad00e64ba408a82ee89132ff498944858cca176c26f44839c0a122424184851a2d122670084891a3d0aa602880fd0de503ce1ed95888023004467a8c650cea03cc07a86530b6e18fc68a86f10e2a37dc23a871a81eb191c329805100aa12b2079c0f300e201cc4f38dfc81e719d407984991a2a1bc46fb801119ea16dc31f87150e8e04741548d5702fa32ec6968dc90d7a03d43d1c98115fe25e2154c67501e6126415447478cea03cc24c8d150e2a1bc46fb872f8b6e18fc38d47218b6e18fc35e4675802233d4b168d150de21c8496c81710ce91c862a180f28e371af414442a985523452378c0110de233d238ac01119ea00fc98e86f182fe19d61548d56878f013ca2a437b8c4253fa1abc3e52ba50c460a996268553004467a8191033234e40ef8cd681ef03dc94741e18c361642079c0f30b6e18fc35e85c701e60aa465d8df91bee078469c84d90ca613dc0088cf50ae60a2408e831103de35cc1ab8dc904a62bfc4d5435798d22a9c0ee89a48623004467a811d1a5a0aa66fc80f31bee078469c84d90b8e194c27b801119ea172432a85b70c7e05f46ab8dc9253e1af42a788fb16c231bc1a58329069a2a9c6ee89a506fa292a0f0c01119ea077c66b8df902e206846ab41df809e0c420aac56f0ae22ba2079c01119ea03cc0bf8d5681e737e407981971a7103d612982511ae65c346ce40f3802205e467a4011802205546d98109042608446ce882d1ae500460798df302aa36cc09e80111a2a03bc1bd810b0e0a03d438f867481eb03bc0248df302aa36cc09e80370ade15c437f87050e164b441e495e1079a37c41e38481024e0c141418d8a802303cc6f981551b6604f401b805103c20aa438286f106ae335c02386e90e3603d46b982e32c0e042c69c80ed0022077c3798ab919751bce2b98571007a1bca07ac1550212195431f82f701e90d5e154870500a205546d9813d0e2a35cc02092cf1a7203c41ab810a8e2b0aa438287151b3a03cc6f986f103c201440aa8db3027a00dc1719607021634e40028011259e1ba401e871b1976093c0ef471580a205546d9813d021220b46b982e32c0e042c69c80ed259e01dc09446f181ae03546ce838b1aad0aa60798df30e3e0aa433ac0d7019629546ce8cd71b160c7610b828525410aa60798df303c205546d9813d006e4b440268df105520f746fe42a9806e03cc6f981e102aa36cc09e92d1009a327c6f841e187920f541e6886b1be903ce0aa831d01e634e407881551b66078409e80370ae20dec08587050e6219d46ab89251b3a034c0cb8191032637e468a8cd729ae4dc406f80bd1be209c4013804d055204a493792d10c1256349f646758716367433a8d7301e634e407881551b6604f41bd810b0e0a1c7c378824d1b911bc6a288d8b050637f233ac0f31a7203c40aa8db3027a0dec08587070e96042441682fd1b3a362c9188301070637722b4c08f019e02a21bdc15506ae36ca079c1551b660d5c0aa81090caa18fc0798cbb06f635cc17c8dc91a5a094c4a0437b81e6055408485c90b6e15cc416837b04d607ba079c0f302e6355a079c0f3018e293a079c1551b660784079835785c237220f0c56f040e084c6fe8d9d0c3e0f9c2ca40f382aa36cc09e80f312ae37740e181e10dee1d6c39785690702055408486550c7e0be46b98db3027a194c6ce86750de232ec0bd8df708fa372412683570a122512378c037049e02a40058807001a1c8437446758b9216dc133456982aa04242b9882d1b3a0dec0f782fd04964d3c6c582a704e209d49cb8cd686f7055418ec10928c507860aa8db3027a1d1c381831f0216044425e80ef1bea57f468a40f382aa36cc651856903c235cc07a82db01e503d6ad48dfc81e705546d981090ad2328c0f08d73105a367410987150e8e1c4c37a813d006e042c088831f063a001407a80f30cfe198437687cd097e1f6c34941e18e2a1d1c389871b0dea04f401b821105c65384085831f063a001400880f501e619fc33086ed03be078437885dd0f4619d20aac92702aa0dec6ab837d1bba255e0cf8a4e86f7255c6ce8155124e0dec98381731b9232ec12880cf01520234527ce4319ad255e0aa837b0dea15cc4ab8cbb007a0254a0e8d731b920b940b98d570276042c07680ef251e014468a495786f64c1c4ab8a4f19ae0234054824b2e1a) (ReplayFast.packedGroup 6 0xa1e14383872dc90a1e53f850714f5018607b815500be077c0be806083bf055402f817701ee05f432985c7030613f46a780c9199e072408a811303be56a46b441df8b6e18fc35e8d610b92099c6a5970b2a41017e0aa80f7050e05cc02f8d4f0192533c667405f81ee017c0ef8cce850f055407b86530caa041c0e482870ca6195408381550b8e06049eb84fd05de0dfc0d28d4086ff002c1d1863f0ca611f414442ef8ca6171c0c084fd00160e8c31f847d27ae07241448cde850f08c469541df819657a2030c61f1ad1017e2b98155283a03dc02f80610186194c32a81c9020e05cc9cb828705dd072601e85730ae20f1a0aac0f700be002c1d186530c7e072406783e70896077c0aa84531b3e353c6868da3090e55241bf817f19da270c077870886ff002c1bf8da488a7112c30f80f7071635a20efc6470ca6077c256444b889607221f3c1c907ce112e06880f71ab6033c1c58da087cf560c1f281c9019e03dc0618d4f0c4210821bfc44b1729077e1ec95ac8393077c65e8ca901ee32b400583a30b8e194c31f81c902fe05c466184fd19561cbc23a95a1035233121bcc3db0789077e0ef81c9995207246528379197e035c659831d1962329c07780f7195a01841c2882d196a57b4492437983923294b3a83e71991072606580c9197e072465941df9952077c07b8cad01860de465f80d7071632ca0efc1df197e035c65980f7071632b20efc0f7195a077c65280c9196605c41bf8caa83bf03dc65683b50186191c32986550c7e077c6558453198a12c427f817f00160e8c329863f1986560c26c8cc108ea112c6104453809e00fc323865302fe106c98e83e505510de65278cbd090e1ef466040f7819a03dc22995cd0393187c66440f788a603540618a8d129a013c049831d1b9a363c07b81c91a7626240ca8dde839315cca0e8d772b1e33e4aef824b016903de06a8a8d0ae6114ca0e8d77129a0c746c781c9009e00f4049928f01da017c03080c30e321c7c38280f71a32544455f83051bbe0de46da40f79b9a00f407b8b1919f12afe03080c3060e5442546c0c7299e114c30f8ce4949f15bc2b894fc93130a1c05d461f87ce187a379c11508f9114e37994cf08a507862b781e092d315cc103820f03da35ea008c0d30385002e008898900151bc60ce8d28898b0f349684473850e56fa052c1110dea58ba005c0110de2002a048c5732b7a507499640658b9216dc2b996f71ad9002e26280a500ca0184103896900223fc404885732b823414239959503d60b6c1258a4f1992002cb1749bd81ba26f2527c969014a11cc2b9941d194256f2262c0a512d2570c239cca1265902960528e24855312b42a1410d99421aea052c0110ade497c0088571076202440a18011014a3fc4ae082a91992385c06a94a11c12013401a86e90dea25a42218473098a34142408715021a052c076812a855338240268091002202947f88e1701aa57040a194a10ae2571c68283b1006e110c1544969802202947f894a1012215c44b48a8d149e389470b8cc92b820354ae38d0507620eb401b844307ae382402682a9898a1ba438a86f5055253646a44ab981e21bba546c2070ade15cc6e0820d0402365a527ca4f012203344b48011014a3fc4a508a8d088611ccb078d04951b02440668035002258e4b278e08949f02440088ff12b81292e10782131b02570c6e040f780a203da3d4c66d0f51029600885712a960292104c2091b0502960088ff101491bce06980cd1965053e0a181351a3d029604880a5029e33945468d490332555235dc04d009636322c0c6bb1c05029600885710762013c04881bd0022010c329863f08f204540ef80a5251d053e0088a4b0b021bcc0a74a4b810e491a2c0c6530ae615c452581ec829f33942c0814e92d3050c26fc1411b71053e26f8091002217242db8571151a293c0bb826d029e0eb41eb896914f12a360c9809094ab081c950932c949f06646328d0689bf137c008494d81aa57aa379c011248e1bcc974474797921fb454946f3802215c437983b08e2b3894afd8e088de7077c04881bd009e15c42b980110086045401980a58126062a048c0110ade1bcc3a380910e2a0e2492f894d09be05f45278573029e07bc1c185810149293e32985711a5a292ea0683b0829f194c32a85730c7e503417a9663010e07aa052c4df02fa253432985c90b6e15cc1c5826b014a07ac0f78087281a598a052c38b0c8e253431f85b709be1af40be814f0086013c98e80db0b7e194c32a82f514960f7c0448207149e1b5c25386df2c5a02942418a8c949f53442104a4ba94238946e08ddb1c12385c6d58cc9028a084c02680d704a247fa4abc2132a35253606d930f10d702f4433c0930136063238ac6f3002214043a38573030205fc923808707160e24a3181ed10ce36ac6648dc11bb6360412887151a09219e2db857108fe0ec2048c747012233923a3c6f100211c562e486550b6e18fc0ec82e305f209a44aa848512990bbe6aa8d4b063a35340e480ed012603646738d09060e54446a986ff1631029605e80bf011609c436d810f0a8e21ac6628d7d10ce369a048c011014a1c5400880912cc60f7c2b7925f0ae258344b44091802202dc4ab82ef0ca615c431f898908f205d40c083ad010e0e2c04880c5019632fa048c5730b6e172413581eb0ade)))) (q (q (ReplayFast.packedGroup 6 0xba617485010e374f6c45b42e9916200fc021847709660b9c45f8679116e4c2444f42e7802e00f402082e705d222ec41a884d101e1cdc1b1871a8e6f22dc2ed8017106a00f402094790e371f4444642e985ce1c6c17446258466189238dc03d00821f4c38d880885d30b9c38d888085cf0b9c00b87290e6e2104419882f0cca0ba239bc8b7124e2232173c871002e214445f884d23ee0b14189834f0fde1fa439b91e705ce4aa40ee884090a319743348862903319e463a477980264822394c01326651c6e009803f007a010438d8315241220343e988988e3700f40208be10fa62092318d2c924fa370a239d21123ce14a4318444b9ec63e6c2ae8f9e888f1ffc3d38c5685d31a14b5e405d8bd6183a02bc0490e35005e00b844b00ae11cc32e805d05d2111c43c8315112650bc42991f7069e077418982c50e51111e43882e90ad6017400b805708e619e43508315088e2064425834302d21de240cd42f002e11cc18a888c8ef3215c9e28850888f47dc1a78313058a5cfa174c05d002e015c239865d0cf2112c3508077008601e43bc87ef0f2a206419288e710fe216c189834f0d2e1cdc18982c5088e0ba42278db0903311cc225942f11ce21fc0c388968ef3015c02e85df08e6197435a834d0ef2015c239865d00ba177c35991f70896216442983430a0e05a442b4779a85e223202ec44b0ef2017440b47798ef2017400b805708e619e41a181692e8620623bcc473002e01744068315101111ce239805d104911ce02b844b11d6199c00b847311061a143bc889b10ea4b7c48048759106015c22588eb002e1a149e288d688e7015c1a7834d10c650bc44d4057918611cc02b880e88e7230c45b844b117e21d4452884d0cbe005c33c85dd007e00f4020807900f61b7417984730b360c3c2f5953b2d2209341278e7a88e71b74a17847290eb22fc225887b10ea21e243dc1dd05b622fc225807700f20c9403b803f008201ec269939b1eda43fc17090f490eb239c02e9537102d21668fb86b5069a212a40dc29924d20a4a225c8b1117e22dc00b8871062a2234a17884d0896230c40d850525be22b240dc5db0cbe1acc3f787952d29205629288d69023146cbd8444b8ce2112a145c52517e1005e1458017118d1ade03b803f008601ec35b47099f0e0b948af46b788ee54e423e444b80ee00fc021807b0d6e10c422546b7807e010c26c45af84a243aa26cc51108f9112e268851108ed00762eb86b8802f005c36c88c2802f1abc2258709007e010c23b8077007a006400b801d00f601749f986db09a210c429f847d0c7e17941fc92c302de0632225c03f007a006400b80430a1a13642d7844b030a05bc1ba973d26f2190c32b847b0d6e12cc19f85152e7a140402e86db117e310c32e94a710a20d3c40a46b790b201741a7881a889722c445f85010a1a13642d7881106ea4de432594650a2a00fc02186570c8611ec2598077003204a4b9e8075002e01e432e83250d6e1b6c3f98c43017a1b94a5385610896221a408c03f007a006400b977e8b5f144446144d98a22230c280805d02ea0d0c45f865d09b2225440d85af10f5136628684d90a2a148c28e93f30d1e23c226cc5010a1a01740ba8343117e13643f49211257e22b4446870d28620d34404470da5ca16c438644d98cba13623f5c1ad034a3f4a3d7cedd03523a5a397d07905ca426a38cc65708f91c2601f80430c2b18ec324847c8a7b195c23d44e7a086323c7e442918bae14f2145c29109ce0a2a2c3c1411f05139e452829109ce22340c3887089cf0a4427345858d1e52e2273c89b1106244446b86db17c201dc03a807b081a134c210837306ba139a29ec51f0fd5139e01f8043233246742278f9089b3514c40744739132061c440444d84a62012148c44d0521114e2ed85df1039113636c834302d2144c1a18075007e00f40c793752cc9112e43a88d706262142148c889125e23bca178869062601e403b8325007e010c03d829109a61132148c8ef068605a4482815d125e1984a17888910d20c4c162867f0a02139c3ed90a685172224477892f030e227204fd39b2d6d017615696ec80b30d94163834b0f5d015e11b85e32bb5005629a853d1199001e0258feb00b2001c02b924b1fba00547238811049e3fe430a903a80af012c7f580572a110166003804b1fd654242f0805780ae40ea00ac015008e56fc756405784360f742c28594802b40540258feb008e3ab41428ff9002a011c756824b04a252f47234015808e3ab40258feb050a3fe4138800300ba556ca678e4680130f5ca694007808e3ab40258feb2a12349c692800705160a442e896032075001e003807f00963faca8482030b0a40ea003c0471d5a012c7f595091a4e112c04f400580ae0024003800500060164172801529b9027e05d802b0052027404f85872e220f12225c0471d5a012c7f58d271a4a3cfc05e43e7806a011cad943c784ea0a9a1bfc2e31f1d0bbe3448986850f0c4c9c2415582aa46dc1fe91b282ab10041ff91b080bf03dc329865502aa017c684817d02e6041c0e48ccb1a52017c06580c91a32187c68641df862a29ba030d5d119a6032c6d0405f82aa03dc2e386530b9219542db85730c7e017c0be8177030634ac6b086bd09fa354c94f81df283a01846ad80cb199e072408a8113050e2cec19484731aa9) (ReplayFast.packedGroup 6 0x470a29bc71b0ff61b8c9ed86dd118910ae21588c10966197c29b43ed91420fb405c86250029100e0cf81b11f990fb645a88a10a4a17dc00a871b0ffe1dc420185b107da599c439815d0fba05a4447471ba89a21ca384c20b27020f1a35bc3832341189641b92df111e21cc18a88c08a6f19e4ab0978e885710e402a8051277e18ec25640158a8e232400a853711f6233c1f786250aee1adc95d87fd0ff61e5494d842b00aa01440cc862fa04e0ff4816442b91f60154029804f00a23bac756819109d218a4317842b11e612a42598bc9282e21f235bc04f00a21a660cf819b1d59189602a8053009e0e2c1c18fcb05260db441f45378c4a005402a8053009e14dc0278051119a236c2828f33206e06640d890d9070646aa312c0150dba189434c88d90cf22354038807311a2166c9de91dc8d330dac43b462580aa014c02785378a6e18942bb838b07060a4c7e5836b06da20c2312c04f00a2156c7958199205915de02a804f219e3b741fe90c68ad3155c867453780aa013c77d42f980260be2252c499282111660a58129025a1294080445584a215a2229c3d1007603540a086e888a30e4422883a6889b3e4c74681b31e810dee1f2837a88930f448da43858a6e5bf217ac67d09724da2173c7951a3909ee13b8275223d01ee77a8ee904e63c5203cc01305e901de09a81411d3901d61e983a68087004c16982fa808311643148454807f0df49f2403d9d9e420413a908c8037005c0289200803300ec1e8939e802f0064009801705865d8200bc44d003619942ed801700ea00f401f882f0466112401f8075008211341a68805101100fe03a844d007e0d3403c403f80822014407403d80ea010400c844d002600fc021850100ee0d34bb0865708fa00f42848708807b010c01f801900265d8432b847d007a205c0c783852dd901de03a801b089a4d043f4921100ed01e603a801b089a4d043f4921100f21fbc3ca8041061e1994b404079802e210c4d7888280ef140400c844d0026005c35b87090a1221e44d7883a80eb01d403b8501089a006c2ed87290032004c01f80432ec2195c23e88932a46225203bc0750e36113203ac0190e5221bc44d867f00820c3c226801b0cca176c2b5869f002600fc02187f10fde4c943ca930b084a15dc34c8445096611ec4494041a8b6006200dc729111a0064173801700ee01d401f803d0036010403c807b0c4a114c49096ed03fa21fc17987d3053e0d6c187969b12365bd42f7827b122d114e4078453089a0d34312887f135e4bb43fa86b50cba2472229c45308991ca6394801890333a2c7b982791eed113622688c2902b3be48a482792221203605c83611e31006600c88bb117e203422685d71185203644f884d1162237c3e187951a3a21c2402c03d00820e1c13247d18cd2370a39cc5d72f011cde1ad94788d13067c0d88fc284f71a2413d47278606448a00cc03d00821f4c226801700ee006400d80790e4e218c412892d069e07f41928883123a077409487388e4f0b9c39386db10d11c9e36d803d00821f4c393444986c21122393c2e7105611341738931069e01dc03a804100f201ec4448325062643bc0ee8920889b1b64226470991c62442226c2e7123e24bc32f86dd1252175400b88450bde01e403d859b007e1134434872710565bb414f83870c1e1f0c3b5857906ff0dfc3844727802e01d4020807904960a840ee82c121d91136173891f125e197c36e89290baa005c42285ef007e010439b82f310560c3c44482a10cfe5a420aac1551e3a3c7c1fd8f1a85cf0b9c393844d0bc6576c11d889b179218941b1891d10322f842ea96ed053e17e4a9687ff102a52fa393c44d104a189440c8727089a0a845f047278e4e1134431844d104a189440c844d123a01d400b8079058200fc02081dd1ece439c17090e506fa1f42226c7271032189400b807700ea00f40208079089a0c9440682c1100a246c40e885b05420c4c89a90e504a639a2402c8190c4a197c419882105425a34402482180f201dc192803d0082218441081dd062643bc1288e589067206431292a90ffa1e541b486792a7e2184189938c901b113418a862506d21c9c17385e32dda576c14f823b108254fc44b444d85ce203422685e3265111364198079103201ec2cd86790e4e18942fc801700ea0b0441a887f007a010432f85d521da5a44738914305be113241ac819110120ce40c8881053e5bb431282a11011203603c881900f6166c33c87270c4a00fc0208841106a0a7c15096ed103a2034402865f06c620ccb4f82df10970b847b848418cf20b9c40c8625007e00f448d889910c215ac32f8363058e20ccba783490ff620848fc934924d623a40ae96b9031a143c47e48358e4e21fc03c881900f6166c33c86250bf200fc32f85d52a7e183cb4883630f86212c3b5837f0af11c9e40c86250bf200fc02087370e520bcc18787270cf220d4440887f1012197c2ea82a12d2120d640c862506d20c5444c880d24f2225a393c041007e0bcc39487370c4a17e401e88251106226c11687dd07121c9a173c2e7118520ce16394cc90330b9c36e88c28fa30db48744737807e0104b76838705e50dfe16f837e85cf0b9c4584625802e20d2174c3630c490b9e17382e90e6e1fec37183a911491cde00b943f10690ba600b82e90fd2479c41a8819117d)) (q (ReplayFast.packedGroup 6 0x5d42565c053043602224dbc66b136d073e0e781ee85bb08bc16e485b90b62b2a50dc5ef0bda17a450d4aab8a5a267254fcaab0a36148454f4aab954e14b45504aa5956a2aac28b8aa495db39e42d7c5af049a094c73745af8b5e3982361c6c3063d2ba6040808705812b9e59b8ad9966210345944acba1fa093c73b4a8d95b60dac1ae849116f5070629481c0938b0dac1b689c4937f27fc546493b937e24ea55fc03b007200d472e49f593ea2dc4587835b148127d655f89f506d22b1255fc36306be278a4ffc36706c20db456549db93fe0dac4ed4a8d92660d741b589fe92672714499834913b528f6342830893f316fc6f149f38a4e148c60349c18a522ffa244d315091100c6017803105b125967de81991d8d122624481c118e10a3614693590ba124d61b68934927725941ad893a937f0d8c1af8932814f029ca1949b980260b3cb34459d8cd20d2c2ce49afa1f645641718f8893330c4c3e9498b85a207aa4c4c43910a1239e1fa88e6930f196423a894d8746002a3c9c5bd08fd12462488792901339040cc8e328923124436c86dd15162fa4a1782cf0cfe2534a7894f30ba620224a6c6d909222a2ca1786dd17ca2fa433f82cf1262260c2ec880892630b3cb54803f112f05e4415480997ae2f9450989830f961f0c48047d38cc2429a3e5c65f0ed61e542bc869503b20c3c03c47a98476482a2d4c3130cfe1a5a248c6d917ae16ac2b585a90bc6124436c847f15c22f045d286a308521f4a3c9c6d915c116a636c86dd0b5226fc4dc89c112ca5a544da87e10f4e1f3c4c545a98b521c4636c8bd68b531b642d48be88b571b645f445a98b521b7436c8be48b534fbc99287e10ed61f0c36c9695161e1f3c57844918db2232426b448d810a4ffa231c49108c616a424684250a022b8459e82c90f522f5a248c48d0a222faa231c48d1192226440487cb0b521234286845b08c210c42318657084a14042a285ab112e47c40ae817b06b224c428b84e315c21e343c981250f061c447a390331c8e408c24881bb2a16540cb2a4931960a04942919033097231fa404c48d17991f2e2468431176916a62468431176a12343458ae0891b12345e485a9091a10c42868501177a2ec4a1b929d171d16a62888be7091b14342888931084a10c45d987cb0a0212343fe87fb10021e0c94d86e50b5251ec5df47cb8a4214b463745a9979612e42b08c1110121f2a246d28d182e4a342808c110cf2148436085a90d8a12e45ae84e10f2e1e342b0878303361232498c50d086224c45d3850d0a0225343fd86e327b62ee24a6c65d0cf2109428089870a42253436087e9293d261e946850d181125363b4865d0cf212e4290848d27924ddc36249318a0210949ef492fa60611e2496d47f12530df492b4927a9662adc3378c3e924b17c42f5944e8fbf1f7c1af8369138d24860789468923f03bcaf2491d8cf2146c36045b1869616c22d2c5a90b4a5e7a48dd5052c6d235e0b488d6922f014c0e588b092231e7c28d93c28f3f146c40086c50a36200436385f70d0a146c40094bf12221e7c576491190021fcc28d850529191e7e400851b0d8e1b74400851b0bee1e7c5774905813202d2480c2a12d95177629d8125254e1772392c0e30581177629d921685d70b1c2ee4041807600dc9cd804084ab0bac392825491fb210c9ba48f18a1a2272477d5df05ca1c7c3828018802f005c4cc48eb802e4c72474c01713e5239e00b89f891c7005c62648d7802e4e82463c0172e65230e00b96d089af005c26b4345802e0d1245fc0172ead22ee00b97ae9173005cb6148b7802e5b22458c0172d5922b600b96a6914b005ca37489f802e48aa44ec017277113ae00b84ea9137005ca984899802e4f5244bc01727a5225600b92969127005ca2c488d802e4d82444c01726e505ae00b816a910f005c9b14885802e4d72441c01726c9220600b935e90ff005c97d487b802e478243cc01723e921d600b930090e3005c955486f802e4a3a434c0172465218e00b923890c3005c9144033802e00ca044c0170111216e128824d1cbd2166b52836906c62b1a051c0a307f1215e32992e70015214e00b899910491f4e68e87d30fb12146354976e8b57194c324864f0c8255fa2d1c5a30b565b5c359484d8c0e180c0ff4845802e0f94977484381ba30ca262c04d09890f1e06483c690830b3c951483f86962b62195c683065520ee32b8b4883730d840dc469d80721a722f9c65f0be520de3f693b6901f199ca4b47a98cca203a2eec5dd0f5119d62ef86748eff19743bf466d869219b241ac013244900660998018906703c4af2400584a600122c2c53f0b0920c61b98884905f17acab7462586e61892415c01327f9209600993e29043004ca9942fb80260bea17bc01305ed001e0248006903b14fc63e481780264e62407c69f1901202634193ac900b004cb5847f5819a589226ed39b09b91cd632f8ae68cdb19b439a47dd8b765dca3e9c6632a991dc632f953a8e53198cb46471b8076557a279c51b09e5189611b8a3c803303bc08540038e661bdc0558003001e0062262c0d5098916c637191f9058e54a42d1832c8a6f005c0b484eb274110ae0c98eaa87db5ec49a29102802b232445a88a107da103445e8073004a0eb445c8525002a01bc02a804f0a6e155c36e88c50a1222a4215854909a2) (q (ReplayFast.packedGroup 6 0x34c0a0812924de021403e940d2a5e3e840bd842302de38fc7ce809b006a09441ea87091d2520f60c88f508e97066c7ca4743801a501c029811d05e64994325921f0b1216e43a195428b7304740c785b903111d0e14f86090a2217d2391c4a3025d17d61c683730dbd16e632b811d002605ec04a847d072a2292006c1f70019085608e8013030224bcb21940c83ef014c08e81c7038a501c179921f0c96195c93282150b12022447183d7286900362dc829f18e2047422185f51f0e445c8af800d0706459a006d4e90dfe1c8c183827303ee069c006906102e639cc12880cf0f1d17d62dc829f18e20b6c22185f50b820c0c1828383224517d608e85b9053e31c416d8f751f1e17d41c18f948beb04dc18292310e861c8c13985f5001a069c7a88173107a38fa2dcc11d0b723d24327c149104204a22e0c13d2a3204422dcc443038a20840948fed2012405c1c1961d060240822c7cf6500ae3f5224dc58f093616e42aa864f19f605e40cb8d3c8b73126c2c786ab0d4e3854681855d0ab6388c63e8e288937163c2e0849b0b7238542ae8e2315720df4693819b1bd916e62a985551c1a2ae454f449b8b1e126c6df85551b6d126e24d89350936163c70a855d0ab6388c71481090ca20bdc2dc94111a4d16e66ec82e1027617342dc891f033606640c887071bda338c6a3874b137a05ec6d4826b198e09444a392308937163c09d85c10d521ab42408aa51c2a1574711849b1a4e03bc6ec95e50dfe1c2c0cd8199024e37b4671830506ee0a3c6ca4aa58aa61554706849b153f067468d4645953e2a922c7c58f0c8a359a55cc3db093624860a684d08c9f15542a78e108b831704322c52918fd17064908ae50b1e1aa43538d671c2a156c71485c11c5e187436f45c19c2a381c1e6804d0d52193c32285cd0b8216e43538da9191e36fc0ac86df09a6574c26886231a0624ac113813b01122ae4105820f1b2a35fc627924a991f381c1e6804d0d561a9c10981410a262ae606a844308d211946818dfb1572000c6a3817b198d248657285c10d5216e435383e91242327a640c37707192486572858f1902131c1c08921191e1aac3538d5d0a9a144c6b14c8f8aaa068c6f04c8195ca0fa49888e2e95cb163c3278645094e4c446b38e150aba388a2c7c58f19020e2c1c1838915ca388c6ec85571c5205d40c0817f1949163e2c794fb0d5217042dc86a707d2596c36f4ae58b1e24d635586a90381248649086ab0d4e0a2471449218d561a9c289458f8b1e32041c18dd91942371c0ba81af1a69163e490858f01fa326c09449218d521a9c36f86511946193c322892b19360e2c49a838905ee0e0c35485cd0b8216e435686a70c46329c0709317040e0884133840515ca36fc6a38d031bda35fc647892095cb1aac356851b0a4a2b92653c65105ee1aa42e685b90d5a1a9c13584050a523292572cae5181d32966638da91b7e351c6818ded04a20b8409e8c16994731942c749358d5217042dc86a7126a327e31186de926b193c32283e907ba129a2c7c38b0b1e327c0c0864f0c8a12ac2588c9b0d521a9c1c183891269163e6518c9f0c9e191425584b119361aa42e085b90c7a1a9c1c4838b038e238c652847d0dbe497c2c78622994b194417b86ab0d4e32940b982891a4638a40d48d42994b1aac35485cd0b721ab4353826b051210142948e289947327c3278645095612c464d86a90d4e05f41c18389071624d60e386df0b9a16e413583db0d5219442e086ad0d4e188c26985ad1596501c14a84050a5237b45768934993f320464f8ca19bb215346ea4c9f82ea376468981a91a69326e32786450292055c2554c8f86060c046938d9502922b2a640ce150a52385463fc6ab0d52300628e8c0098fb11a42894c75809a012c8424c7198e231d4105911698eb44e4638c20d04264442626d08b041a4292625ce4d041a3942620c2e105ca43c261ac2e106a130ce10b81fd055a492a610c21703f9305eb8383290e0e1d7c1a84c118a5249b49e34c098252052c0a4838c8bbb109c34185dc980f10a490a4bff85ae20ea5f9c36d06d62772571d26d187123e647c8a84922310a448847c796062f843e38a34942b2fcc5718bf72f7228525fed26d17312fc65f0840d171d2efe34884ac96ff52fcbd88c1a923b146ca2f891c96f70c4c0fa8a3c96ef3b4482081a51f8d2dce7d8904303323aea519ca33035606540d38e969467139c0c981911d411fae3d787eb0322065c75647af94661fac3d74a339d623ea40d990488f7306cc844478fa92602a2319c13d0ddd189e1e880028bf71694ba8422d8bbe08b434f83ef0bf6189c3dc878f0fe24cac31494528c4f18cc3139568865b0d3411785df14660cb25b0d1f716e61fc25a4c165048e4acc1c1818a963f177c58f4b2787be53fa0f4c1cd03d12c86321865708e92c6609f8143028a3d62582c09b01420a6257bc0372b952aaeb3b954a927737448fe828a91f32b6c1898be08fd7064c3f547cd810623e23c0ceb5207a06647d5448b876e1f343c0848a85b300a416c4935927624d24d6c1d3040126764af81251339048609093350322066476249a5827a050479d49a38d7e266c55589a49337268c28d85211335268e4d68517134525be34286810d062bda49ac93512dd2bfe0ea824905b3009c16c41b98a3a06e2578c2c50d0a) (ReplayFast.packedGroup 6 0x47430482f3044253b4304800d023a0bcca038657054a1434110882128fe0f5ca1a954b004a00ac30281c72efd18161f1860501110a9e95c82a68e131c247a14605838a5dfa1ebc00d07ae1824a7783d70c12003438586048e974504504470b81025a6a302c60907ae00343028511023a1b7c191870b05f65804009847b044e1654039874b01620794438474b816a00a4a62474981923b5a385c6570dff50d434dc3e32d351816a778599823a503423b86572c020bea2cac599121a02221e1c11d05e60884a76811d05e6501c32b82a50302088432a865128fe0f0a1ebc00d023a1824179822129da1824006811d05e6501c32b82a503021944110865528fe0a7c1e1d43507c62aacb0c859504b6098c2e886030c0a3202152c11d0026580423e414b802650d44a68658824f0f348e2401980aa0f5c044400d99520474093818502960f0c0938019001a592c08e82db088632cc7b2904b1faa04cc0c490b108ca49041be805721760a9460b414b8786049c006801902b20474304814b0a221b7c190837d153e013c06c94bd01124eacadf883108a326b490f82fa878700640a5851108b60034304829f06fa1b7c0098c0905a65044252849d10a216fc36b41cb86522b9a0a5d203024f0064b25800d023a182409395fd0296063c28884650dbe49040e542ed83363e420a5c127003200340ac84b32c960c3c08e82db088618240a585010a22119422d86df06fa1aa4afe828f05da134434783c30e9210345f88b91159a19fc32e869b2726370a1e1c0d31f1e3d2471f8d051f2e0944024813505e20f447b8820f23fd0bb606983c90e9604ec08887050df20bb402b819b054a32aa176ce49202e0944a35428fa05e066c8d1414ba802049e00c800d029604740bd815908863d9486d95fd1faa04cc07794e90dfe1c14385876705da13442408127051e06c41838edf2116036443442ed87920f6c1f090c908a24302147c37d2175052e0bd800d2c960b6c221939102960a3c1be87490ab640e40cd91ac851f40bc0cd837d2345052e006811d06fa1d2a00cc14b023a0614304800d051e144436f8c9f0296592c08e8019249e072e00982db088632cc7b2878f0b1e0f0c027809b246a0bb490f81cb10e2489a00cc6090dbe0b6c22180d31936006438286f9196a1d242ae91931d0209440574cb5a39e40bc3a485530336475436a91a299373e747c78fa11c7e326c128855d00221c4c9839366993f00340a58c7f823a4e440c2428fa802052e63f964b001a047400984430c12480c28886df0d520a3c0a5956308621a3ca1a83a300165602147ccb305b632d465d90b1249e412c7ea8c9f0b1e083c91a82a520fe305caa1828f217532ee09d837d0e922a7c8d494bd0aba092c838918d182e468a65acf651ea206447a44c7f823a05ec04a940d086a10dc652964b19665034218811d08ee4ec400682db08862e2c65a8c7e997332e42ad855d23b132e68e98559239d32d61be8cb5235215742ac91d2996b0df43a4874a994b014c6524cb381a6035c868474b9eca1d2c7a440198222006409f90349963011c75243c39cae033c1e14cab815e39f21e1d07f1faa395c107824f0df6015a1ced3b107860e7423e4ca9871200323c7cfd521623b7c72b80c904a202343c74ca1994e32847984ca78342066481d4ca5914a00cc0e582fa994706840cc8f469943154c79b4c9f827e04cc7e74c9b826a050c7a24c8f8332067c7a0485382de500c438885298ff48d486b90c9079e163a63ecae51e32066c7574ae58332067c8104aa5ad5602c44384a9f94662dcc0cf8ec8907b039c986811d01ce24e423b43c7907a05641f29539078d20f608e940d08ee10d4acf47498276044492d8010814b04ec05247438e860c0c182838322391d0e7f3830107064062398c1c7084624e457247099e9e069c7c845b983363a322c5c821280e192c08e81890a220bcc36f838d0bea1b5436995430b162a7a1e3c11d0026063c3ea847c851f0a3c0d28ede801b0034a3f811d05b6110c3048821078e42947c380d30276044437a8713038616e4804819d032206648be90611e06390c04d917102de156c277917a8b7349bc0949177091a15748b843c79042501c006947f023a0b6c22182130e861c241e385b90b820c14845819120a116e641e8f64878f084c08e82db088618242dc850d02f60f1c2e094e9060a1c14845911b1cce1be406982510152022c0b743c7826e012410986091eea3d947c78aa51c7e0c140698251006a48c43758749079210443988f9d078e108c06f8e928b7304dc1098657023a004c16d8443031e11f42dc87d518fa00dc2e094e9060a1c148459127098a44aa63ecf651f3a3e942ad8aa584263dd47b2830528451c263a1800d0c121c2455244538dea114a627c99f0faa2b961f2847a954b04740c48511030a501c410829f071a17d436f96f50daa56fc54f8eaf1f7e064c7ea4a9f8cae49bc097943524be20ea384c00d053e1824384811d031e143428894070cae2084a3f838d0dbe1b540b7802b013626f47ea903b03423aba4ded5fd025250d44a3c08507591c2616d8213001a18243a18709027a110c0888705006e501c32b811d002605eca06847d0b7257f47ea9029098a1f5481749358daa22c4bc145b980aa16e2384d4070cae2084a3f811d1eea3d247b28f8f0096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c16d8443018a0f9c12582ad04be0024aa18853014a54940b7802b075a552c04281290dbe1b446504853818a430c63a88530222161c3828c4b0df202a40468ecb041a3b3a429cb19027a42822c3c0372b910f9e08e8cf513150b4e09682d310a10b0658c8586815f182420c80af01c20034160885307ce27b41c4800d01c202bc160885307ce27b408e9095030a57f47fa819b129927b608e850d28fe20843c781750c9e415c7fa81a7070645124a6c37d2289214e4a68389129a1824a7782c107ce04740c2809b129a0c8c190804f015e03842868511001a18241be86df0d5227b414d868f00cb214c00980430206076403249ed91c61eec2289173272d25361f382c1009e0384286811d28fe2084179878f038a071c4a683e9044202224a6c11d01c2143416083e728fe20844f6878e90cf015c7fd480981a2104c7348e631cd60c0456a478fa9d606121f3d4cf058302bc08e80e1001a0f9c43383210f1e0e2477880eb212a061416088088f1f1e3c77848679de2208443381750c9e33ec82b4867a12a49bc404c1991fe91e3e0c0817b10ce42521f3c60907ce53bc3c783e7064202bc08e800d05b6110c1c4837d030a03ac160894d10121c1437c8aa512e23be2552ce4f2caa3b323c7c3e701c205ec057800d0c120df4a1c878e93f327e436b43e7823a0384288860905e60f9c0e281c7154a08845b9c3e90b2a1b7a552c3e701c227b60ba8383015e51fc00686090f1f2b9c82d9143065245221f3c609023a0bcc1f3841d87d2538a1f3c44305b60474006860901c202bc4f68ce9104249bc3c782f308ca144420e85f51ef6550c5558133014a31c4382841107ce3be24f6d47f0a2206040bd838d0786162c2fa825b06ed02be30495e3070e02ba49ac02910d700b40b746eb841a1baa057d40705a20474179882128fe0384286838b283a0614a75811d19ea0bcca0382d1015e0ae40f540af8716182408e8cf505e6501c168941d030a0b04a7680ae858301440a6948f098e0222057c38b0c120b6c08e80e119ea0bcca03864b05a20e04a0e8185104251fc232850d0a22110c552886b098e1b7c5b9838b018a0e043048133126a3b7c4f680af058104ce09e813b02663f12552c38b0c120b6c08e80e119ea0bcca03864b05a20e04a0e8185104251fc232850d0a22110c26486df154a2dce2dc8f64954b04c41c580c50702182449a8edf13da1f34057c24b015d27b60b780a10c0e30cc14e493595ca011c08886f5006e4904374893503fa313249ac54327e521aeb0f816e901353a4088813b1f851e3e4048e4e84b71e3c36a8cb4800704dc00140af8276044438286f9015e096a433c19320ad20f60298088883b33a484a9093248242347ab92511c9e04f4001425b9c7206640d0819f1c8e1b54722421594662dcc0cf819b1d29038608e80e1042a503443586571a0e063a10ac609042a0f9420e825a8b330d744f6425b842a04740708609031e02cc9864215823a0384652825b023a004c1c48d03280e063432b847d125e5a3c10a425b81c204740c780b3194a20f40f28aa52692004c304825b10ce24bc65d815928fe24d212dc00d01c2166408e8ca5031e02cc5528cb3107a096c0f2934905b6110c304892d126a0df464f8ca8926b0474009940710420e3432b847d125e0eb401289350dbd32960f3832105e5219e027886710e12a9608e825d107921ae058811d281a11dc21a8437194a0eb40398aa4907b004c17d82f30cae05641e3c47d125e5a3c04440e1878e038406d811d10d503861e38609107a0f1c070838b19f2503432b8d078712501a67cc11d031a57f467c8d03838e071408e801307120e0ca3f94071042195c49780892c3e00540b7979729f533e62cc800d023a0b6c22183211ce233e477c4cfb834a3fd267cd6550dee1c0c5558f7a99eb087411182f2955753a4088813d1fdd103e209840f170d03861e380e1038a2aac1c4811d0026501c32b892f2c3e02d2555c11d0026021c5558657202611f2674cce9019a03547364ce99c9e034484a40c599d233d40624cd399a63b5a67ac0d1019638c2062ce53018a3b5a674c0cd01aa031c71b43c799d20f1a675d13706064512302c7eb0c0933a603f811d11090f1e08e83c7031d338e0d990ce99af331c2aa855b1e65334e20190b2999706640ce8ef6998f3a9c0ce8f2a997b050409a8f3c9977013c06c8088996b1fac3c043c7a97a1df464f8599191e047400682db088618241be8387078e32cc654cca9195532cea5294a31de132ae84c80a51ef532a684c89711de2156c77a4c9f823a326eafe81888f4b3b347e181b10f49323e08e898b85e6262ca0345b9991e16e47424aab8642501a54fcecd1f8606cc84b49718d1206647f9494d9eae323c745478f94661e023bed40d023a1bfe23b86ff0102221237fc435075903be8299059209a3d3482b8fab1c96012c10680ef29011666304859907d204743be859a87af0b4416988a511720e82153c979081a25c2152c213027a0a9a006c00d054a1824a778609053e00341eb82a50dfe047400985990a221b7c34d847b0cae192417d95430b221ddca3046ff823a1bfc218878f031e16641f494fa8f1f10cc21b8435023a118cb9e860706fa0e240c294eb160a329414946ffa9de1bfa385c13d2a2e0c7a302ce871e96066479c42a5801a) (ReplayFast.packedGroup 6 0x624426803109a21a3c42897970962040c368849502de533c16a8625118e3f841e38205040e04c60988ae51d5d04c609a8131006e53a40cd81990e0a3c3c2628f10826319441764031801a11b4232845d07c211ac01e8609109a02c4059824b0faa00641d1800b0d52110c041813102b20e344a682ad04ba09641309515075a0024b0c93a90ba207fc36586d10cb202ec018832710a621a4049870729aa1d7c61a901690d319447a1485390a653a438394d52dba1d7c61a484d83120e8c00586d32c322132049c093022112c6347950709611d2609d8cbc8963497c2584117822e332c0d08ff8807b1174006803d01c60a6c617868f0daa0024258403d88ca11b4442401980320a7c1d1800b08d61174232846d0c121b643a49601007a02cca7b818924ee21341c68159044e2dca426c6a90daa0dc4367897109ee549201ec6090e92580436c80190746002c354800d0bca21a44828c87109a003435483a30016182436c87490bca11742358869120a0a6c4288c8700321f54a5e83972c020a7c232846d088606241c685f50daa262c0e9803d08173f346718ed6807b52f414f874b007a0a8434e841108162e1a434c6030b211d2600c829f07c200343a4820f246a494483f81592af602cc43447498c121f5400c829f0746002c23583e108ba1194236800d08861d2405980b1031254544c5838d02b221a441896f50176497c1cb858f8b1e43424c5c6a906e21b3c61247498c121f5400c846508da52f4442845d08da110c004874892e31aa42da85bb0dae13dc1b8818902065e0a426c20f042641e23a4c29b0d1e0e5c25886d50b1e334a209d6210cb10e5e06b874880330034304841300324264b0090770422543c8464019840e0e8c00583e108ca11b435480e3070e253400c9515031222dc626806f012a0ab412c8261109a59042e8839700651c0e02b8f588d3b1a7479d8093134a0f9a34ec13700ae3d4c057869d1ea9104e209846d001a110c30487d50e063d5c7e190952132015cb00841112e241da381c6090faa0f84232846d0886038c4a688852a2a092c15682b704ba00249d481ff0b1e219a209c7030c125804061930d08da00344a68f57212a41dc209897195020b94847494d87c24032433cfcd1ebe42a483e88ef210d1c0e304840f0e0520f6399883d001d1e9610782130f4a43e2007c03b0dda1bdc055800f273d20f637b95128f1f1e943c7458f8b1e0f348644819ad0a00ca404c1cf03de1eb62b986588f4b0bf4638478f842243b23a1c3d126351c2e170870a8e5f490402b8fcc8e071f54868458b809a012c7f244618096011c74c42d385a6114607790a485a707dc203825fa482163a0edc55b15022f0c0ed90f883ef034472b414b88262a02077c21120fd0386a63821d29cd024e0498fd705ca3ff206cc72f05c20b8c83d40af8f5a3d6416f8f52813708447ef81991dc5024e17082e31fb1019677e819b1d390066103883d18990036006801901c214342c594cf18fe0362006c0e10c12118420c825f015e0384006811d05b6110c3048065030205d41c18389280e0bcc32b94352c0207dc63880ef01263de489b80f10e86546a049c11d04be00344048f7b04be31c4006844301260f54433409384be02bc006915280cb047400c825f015e03842868511001a0b6c2218609012605ec67480d906fa019432586490d9a0beca1a960121320b4c655406581b20c8404d811d0d52013c03240d9823a51fc410878e81270474354804f030a036404994bd194a0b4419180890e0656fc418845103f621c4a1a894d02951c0e08e864b0c920beca1a810703ca262a34dc6090c9f2fc45e442d18bea56fa12dc25b20aa06c47d5401980320b442c5c3890c9d118628886de8787478caa542d181c200640ba818104be02bc006811d0026110c30483830712501c1798657286a1cc4b0081f701de3be412dc1ab034a3fca00cc6090832006208bce9b1996066c36a8eee803304740578019022e004c23d84310cae501c191812b001a097c65982db08860df43d2858b0b7202944b8855d1de5006607085110c121b7c12d811d04be03ac304801905a20e34a7a83230d362c9a168c37d06e65ad200cc6a904b6047412f83a300160384230800d196602bc286801305b6110c30482d1071a53d41918c7f0d3642642c583c30d9a006432c43c385261d2c1e180a510310066075801919660b6c221864b095a32ac2a189ec85a31aa412d811d030a05741d1800b01c21184006825f19661434288801305b6110c304835906fa1b3c36a83730da60dc4a03882105e654940b782c32c0200ac04596f50bca26f450d8e710496426405486f70e062aac1688f78964f00643dd8450954b103445049ed8786162e4b88ef085a70f0c169914a878715542ae915085a7154c8a6425b81c21184006825f0a2218240bd86df0746002c1e1832306fa096c00982d318110f0e1e1858b04b5097e1c3825e93170eac019494d875622921f3c0570b0e011c74b425f8716097a168c60915ce1d2c93587530e56328ca4c425f8c120384057811d280e0bcc1688657286a5074593850d28fe20840c294eb0702097c1f382ad2a86214caa5802b02dd214e7ce86518e963e5474982791ee9097e08e860901c214440579463280e0bcc1688657286a50740c28b270c961944410947f0a1a)) (q (ReplayFast.packedGroup 6 0x15bc2c88d688e8704dc41e41f799d2035c0678e52822f00642218609022e541c2c883cd03ee11a4232838d06f61d0c1c686092a0e1644572828f25a603543a494d51e4238e404d86268e87110c16990b3219e06d47e641f78c12045c0fb86f1abc60e3201cc037007200d471d41f7822e07dc1c6445d80565b9a0fbc117079a00640fb42b395b22a0433186930fc21f6c3d386e32e26596464641f783ee1824a838591001a2b9414786092a0e164422e82b3099e13d679b819d1d5d0ace159937515021d0ca6a82df1dc511762ad8555235611260cd903683ef063c23686092a0e16443029241157e42ec86890b120fe3f5485281f705be01241819686879b00641e6846903090f3600c818a85db0bb48ea854f23a5045e36c811685db15542ad91dc822f1b3c36980190d520034304838106e20dcc13282ed08d2062c1e683e90b3601fcb0a93970892535408b860b08ba216c4a082df1dc206647ed444984ca112454f43cd88be11bc1e6856f2dea489c0e9898a879b11b435483710d9e117c237894d02a60f341f2884d06210f3655f838104ca0dcc1b886cf08860c94040808707b64e5c10184e718e20f341e480c50892182ca6a885b0b5a1ba44a0845d05be44243b28e5e88bb5b7480844498c16102a1e6c11721310c9642684d085db063c0c2850d08ce1794a92856f0b2238b43788d6885b3067481042598032075e2368465031d052e10f832482630f6c9b5401983ae006412c80b30262218ca6786d518fa0982098c019070e096430481d70daa05643af86d10d9a00342218831029656fc16c84d1092a08540bb8325040e04c417642d982b20a8e043832484c33f5476f81b12175096600c81d7001a09640bb817b190e221212cd4bd0545052e0ac93cb2c7612542c64019a99e0062057c3cd0891006622e84c9010602140eb86d50d9a006416c817702f60e3441f86d10d52182427a824b04ba096413082ad06f6174491e80af2752080a057c17702f618242c6922f0296490405744f582ee05ec45b838c898b45ec108910c88bb533c30481d70daa1d7c16c838d01c600640bb817b082220fc36886d90d52215c434824b04ba096413082b727ca17444718b7309ea1eec90d886b079202bc0a5c45d0e92110c2dc80930dea1c4c57281c31e5a156c79a40af82ee003422180af0c0a219c7ea814b098921aeb11978290d305dc0bd88b690af075c36a82d9071a05dc0bd82ad116d214eadf8214907f18fc42b42d9a99e0b62383c70722c24064182911c8e332c0458b8b11072e2c52383c70720020c047f3470786060c1c889469d86060c1c88a45f586060c1c84043978a0a325216cc1d705471b5410ac215072d075e00c800d05b205dc0bd861503ae05641c3837d0dae321c1928c911109075e00c82d902ee05ec208861527e6025430482a32a0e0e3436b80e30b8a170c05d91f107f213dc0b7802d283a4c34208921b23e222dc12581d68823190c38c41d78c120fe423e864303ae17d420888668beb18242c88ad90e960d8485d8ca71e310a8e304875f05450f9e43582488547182436c838105a20a8c2058cc70332068481642a385b205ec00c817706e2182436c838105a20d6430a93f3001a110ca51941b0c122b643a5823329aa0f9c3a48117054617d41f4859b0436118434e840d0ab62e4441f8a788d3b018c2c58ca31d1d17d66538e9319ae018a208c591040a1a721f3d4d529465b64b708a9f02660b841518a8108220f9a1fcc43708665e0a16cc2d906fa0fe21e2c45b08ce0f122c7c45f08de0f16a8381590d520c9404384d10d1e0f1216cc6d90032182416c818302a6214c1c685f505a20dc43af800d0f5e1c1c2c748619c1e153c7094707a9aa1fac65a87030282084c38383e90c1602cc56584610b1615542ad90728c17182c56c874b05422604bc0894090a70e041fcd4cf07f11f567608ea703523caa1e2d4df129a0f12302c6090b2211422d6c13502824002229c21122150b660c4846708b61f541c686cf0c121b6416882d90166313c00c84430f5e214c1f488690992537c56588610b5a1184103858f0e9253543f5860508a61c0a477c10710dd214e3f587068fab0e0416c82ad2b7e0fe610a87ae85b30034354818908ce116c30480190db2313c3ea838d0d9e0dc44a686d30bea52f428684430f5e12c43a48853098e537c1e2856f244e2bfc16c83f92769114e229809290a7214c477494d8ae24cea477d4bd0d520a6c05a802905b2489c32c82052bc2334468295bd03de57b42c34869adfe58ea429c29b2a0202d416c92268fab0e04a13950700561f54263868f109b0f14a6f47d581c617943ea8ae90f9a13423eac6a90c0e4fcc32389048ebf0f944cf4743994e3c32383cca71d9102be0bb80ae8b1f163c0c881972059018e0e187130dea53a40318110812753a4049446180921182381cebd03323eca365c1a11d29100e753840320311a766538eed1d263abc77188ef1e19163e837819d1f6d162e01d80d50e85139e024858a898b05dc34e87028963034c659445d81aa031c79643c78c0e4e0a1cbc4e714663ac40d88fa885db040c2c741ff86023f02081c397196502be06c80ae80c70b84031960e807b06440cd819d20d500c680381971f59006600c83a3001611ac1f0845d08ca11b435484430c121f5401e80b30162) (q (ReplayFast.packedGroup 6 0x58ec0fb860908ce116c398817503024d2401686a9001a110ca7d838b07061894043826523da550c05786cd051e453c383840b05a258747ce41f78006055cb1d802d096653eca57838b070618941f093ab010e080c638841127ca286c9a481bd001a110c273817328360a3c38381db03ee10cc26cc4d909f107de1478543056607da273c087040610449f28a1b0c2a4d24006826503da0734135941b051e16d438386d703b6136628a85650f3a1e9c30644c5951229fc2828a8088d7415c67d8ef088cb1254a83445399d63fd220ecb0712be2d84586441390fa103443b426384c6594a205d011231606cc78343cd831a0994696845f022a104a192cff520ae06a48a6405786fe3dc402b8fde805b1294016428186fe3dc487c961d21d909665f3834b167100b6001838327c2071c24e93f3017e3194a83805102ae131c044860908421b641c58591005906e649b81b9128500b69f0849d0dae1714a838ab902ae003422182810c86196c8f88259025200b410242d381de3e748b8961d231909661478207045257f40ec81f704b20acc168831305a60d9c1ae89c685a7419c8d081ad1e210b468be8eff035a4172159c0ef1f3a58748b84259a8360acc12c8ab713aa1e8455d425984b227ec1a58a5084b3096459a87a116e90ace5638b2314ca5e044f4428fa83618241e28ae70e962034bc08b9085031b5c2df84311bc509661b091a283ef418c8c581ad1e0d06e6150894b127e06e44a4414d8542259c1a58361135626cc28e91a081df3de489e913705c21702030c0dd0c160a02001c00301de01840018ab9029a319409695fd06fa0624218849d08ce27e20ebc03310e20e8208bc74b22ce44e413b8f0280c3000c03080ef89325824b1685430a1a062203bc505177901860018c65000600340778117093a4fcc2638ab90db21aa4221860900ee075c1c08c9b083a57f4aa18c71030a49bc233899f05a203b408095e1003235a40308c551a09075e001800d01de045c263814d00a2075c0f7802d025101de001800d01de045c24e84c70862053402886a908d601dc0eb8808822f0534268808703da00b409540ef81de0fa4001860915723f82077c00318ca000c55c800d0c12326c233845b2822378caf68419078a385a06cc0d91ea63d6416f8f5a81c303bc0704049822e01247c582e321f9075e43f838c822f012417082df1ed503be1bf884b21f103861bf910481bb175c2ec898080ef0e8c005846b0d521b3c3cd4049a1e63e04172915a8033013402580471dcd000e0068049000605640a5400380921aa400680030daa1b3403b846f08be006203bc00d0d52012400186d50d9a01dc233845b003303841c6400381ba0e3408b80dd02a611a422f846f001a096402486092a0e03bc17e80190d5212cc221829f043a0384af181ed03e219dc347802928064d2414d84d107920ab400181d7051d076e5308ac5161a0d2c8c641d7a83600340eb4003989a02ec001840a83af0bb41598bc8822f03740248019022e0f32098c2b70719045e1c6800d043a07b40c78029005a500c286816e81df0fa496640dd8092006400680dd08de117c08a86cf0d5220241b88d2d082500d601b803b006a38f206ec6cf00921aa4006860900ee119c22d837106e62534aa1841d0d525bd4057808701060c92057c1ed29ca1eb203bc019031d01ae33884d88093182420c800d009200640578469030a026c08b80490c1253bc03b806a815f01ac00c800d0092045c30494ef031601dc04dcc8726e901de36a8c7c80d701240ac8387022e04c436680190d52110c304806b08d2119c22d846529de1d7c3dd81f70cb208644d6406b801a01240ac8387022e04c436886cd0daa00643548609031e062c132846f08be045436c94ef0ebe17943dd86592d0a01ac26381d7067a321c90e8295107901ae0ac800d05461342024c1170daa182437881170daa006406e846d08d2054c0c5886701de0e34098860904be01ac36a800d08864b4c024406b815e47041e591b880932afc024806b08a645c2035c4c50136076a024c0490b1e16b403586ed0ec22b9437b8f1d0fea38da024c04915ca01da024c04910c64c6c572855b1d550126024931b15ca066c2ad8f14850b066c0cc8f1081df006408b80dd08da11a40c5886702a604c42218609217a03bc12f87bb0c0a000a077d0bf1ca6427c7e680ef0e850a061e28ad9109a0d241a5898081df427c108907c81bb045c36a80190c12097c0c2818f08ca219c07785110886037424a9631031d03763a4838d0d52182463e80dd099e4d5415682850bca139c14082252bda4cb42c38d0481df182412f844305a63d9484f80ef0e5d219e06193750189218e0268cb0826704cc79d81371eb1215e42b819503223fca42bd05503363eaa426c3c515b21d2c16385ef0466183ca2b83328b1f01340249024878b2a042068a7884bf0fa42cd8fe1010604c2001c40f2182395c7ea80032149075e29f816e822f006400684430c12045c0eb825f2a0e4f2c1c3858f08d20f1419f8c8725c64c3457e82d903ef48dc0fb458f8c12541c9e5800d031e163c19f8c8725c62bf441e82d9994e0b6479b483d8c121064868874b21764264139908a84bf0df408b41f783ee097a3d2c6090b221d9216cc1a305b11e3e1d1800b2c324ed23b2c7a522721e943c7475f8c12) (ReplayFast.packedGroup 6 0xf94b3a472f80160f2c704471b8cf2198cb3d831328511c6618a8b0c8e1b49b461d47098cc6198454d47038a3a149c60646278a06189a30ac615147d1bc6b808d688d972f342068b9288cf5b7c233903703323cca258c1ad1da5096e12d84b08d130c544f146518ca23afc0cc8fb48ca3064c0c88ea48c6717643d78965033a1b2a313c5190f11185664b8b6f15661d5c646460b81a2189a302d67d2dc10f6e33883da858304ec16045e58a0624422ecc15d0fd5170629489f28b5b1764480458f8bae237a2c6c81d11d1159601b8de6813f198404f44f58a3a1c3202cc66900b1139e34888c689b337ac6a281951ac912c67778e9b034e3ad2237d75d0d123a6c0cd8ecc88d70db41b289da88cf06740d08eaa885710acba44465adf6436222fd7490a523002210c421144e28ac2828a2488b719744cb4453979220dc94c442b8856149428d8a16885728e428c8a2286070c0c1808fe8884310842818509146d10865188507147d1076a9e85788827268c4cd89b486b721642098b7d06b62c92209c85914a5104648494ad18f23222207c3151601102e2da85bd052910064bb82a1140d035620080d501a64532200d09701ae433a063c0d5018e3caa1edd3eb29790f361a7834916750f1e19c8376872f3e347c282df1edd0a661cb8299032e06747dd4397a08e3f440d490d886ff037c9cb42eb85d646fa12fc25f2de10a3614691de864b2a7c66596d51ff10bae2008f2885a7002c98d858b079637fa118c2312dd10b46b798cce820712c4081413382663edc76081b120cd04ce16881331d4d0b460d581a520310ace039806f09a108a676a87030326064475141b98f0206e40c981911d3506e676681a51f8504860dc812108564cd2099c1a71e2101ee099807b0452451a14cd073032240da147cfd103623b6a140d091034e40f213dc0030995097e65384f484b3025405a424389de144a11fc58d29b6074c913422984f2443a0fbc6550ca623ba0ebc1e5006506e60908fba831b002c67b8cef02821c6a0a6d23f1aa218cc673413384f601ea08bc14124c503be10b89ac81c316dc2e4826c81bb10cc21f89a681774d1c5e1409d8b6e172413540978b76504a030c5b52f25015e3a48132805b175432f955d26d1000e00183890006055c304802d00ae10c403085110a1a11a4233818102ea1cc41c58383038e025c04e82810d1e131c21886a9096600344048443029a03841e2409d8502003422191ed04ca1e9417e8831017e0a3c159406180060e0c304809700ae000c030817102fa0454236846f02121a3c218802d0d520034304828101ba0e2c36c81c7261a02741a0834325662bf494085c50dae202424a82d105a61c1c235885b1015027634784310d52202414097970d1e1aa425986090bca02ec077860727e6125408b80bd26aa027470b85d0822f0a4c14c80530b9e08fc12181d681df02fc235885b126e468c13b8f2c817702ec1e240dd8d5247b41c583cc80c3000c304838300c2025e12f96ea80c318240018057098e055c01681c707061084bcb86d9071620fc0de86a9001a045c140806101de0634a67846b012e55ec383829304b20c9400680dc812f18240e38421001a012411480b50052025c1028607053103be304842102ae06f4259800d088605cc9ba814d2af631c4383829301de096417580dd81ba24cc150896303725e044ac414d809208a40298089040e03bc42d8955129e252c4a4839712a503be22980ee80c3045c00181c70db20e0c1c5883f0d520534030818d03ee0c9695985bd0b8a24120fbc0030716045c006814d2af60e0c36c81c700c20634a6781f680c30034abd815d26ea0184175d40303dd0186149806083ef0a4c0fb414d800600b41c1838b02990b4e20986090c9e0f143a58aa50626198cb5d890a850311943dd414d801a110c0a683c4822f000c0168057098e0e2c1c18117050218240e38421001a110c175818d299e0b4a175c1170502182426381c708420034221937505a70bf463882b38e0e0acc12c42818c12131c0e3842102ae00342218265009205cca6787090452014c04482070502102c8d142818b82400477f81a520b908a611487071092022208bc6d9001a045c0c691ed299e18941474117838e1b64347800d02e64dd41329585051e4d349f2816502c20b542da88c7243e0f143a581170ca220541708f0d04ee461212cd0111e0e06c48bf40bb81760964189906122ce069c804425984b244145e981dd12fd02ee20e871912b62b0456f834f05d5015e02b800305360e0c1c594fb2756021c05d41db869a253a0a6c14d06fe3f7c87c8303220d05361bf8281220902ee05f80bd0c0e00a404e959a80af000c0ab86d907060e2ca7d93ab07c20f6c0438073295e02ecb1d802d037a003402b817f08be04540be817105a258ec25983c704060a3c3838a1b01ba29640ed918d126613642a1814d06490b465a494032566173c0eb41f78e96182c40a4057a9f64eac1e48087295e0f1c0068443040631c402b8c710e0e0b4a02bc3c5081e07c402b40bb8006055cb1d81f702e205f422f846f269200b4354800d053653eca57838b0706021c13291ed05fa07b4057883100521b3405d828f0faa468c0d5907083ef000c0fb94fb010e4eac06d82d0881745c4181902e85a302fc05e8831005208020fbc00302ae)))) (q (q (ReplayFast.packedGroup 6 0x1c5c8ca4331802604741fc432b81f6034c196854909120ecc8ca9703166213141638b3102ba0d94198832a88bb308c61e852d1859034e196854901f6034c04a84890512475c5e4929924da1c3426e8f7f1845034e19684890a9203ec22e8289232a475c06987ab115a5e0c7d180fd089e40dc8de84872c72471a22ec32d08ba1b7a456c0f929d6075a41ed70316621314163836506960caa22ec93508ba0aec456927700c207b40bb808728150cb619686de8f5731745ad834b15411b9e5738a8106962f2a196c0fb065a114a2b4c53b18450cb60ae854901f615a4a97852f065a2f22297c9c118be14e460c432d87661b9c1d9832d0a5d15a63d585c30b7610fc15d809702ee15a423b46399792231c33883f9277e04241d18901107a5ec43ff932511d2440c556897b06ca18e2480cb6d156226c43368c8491df197c2f597b1296e1ffc18787a72a8a0e32463cbc90fda2d4494c8365118d23a64b58a7123e62da2463cbc90fda2d4494c8ae3132218e45494743a67a114a147c743051e5cea434cb31179a0c5456a48678c320e3241ecb71136a2ad43368c888dcf1b9c5b8432d86ca0cb2195cc6f065631721d9c83d07660d3c990483d956629c41a6894a876726cc1a48b6e87630ecc1d880872bfd1c5e936870d16a20d344c8432d8cf20cb2069cc3b16a20d2c54940118022034c38b40fb91d210dc07d86dd0831170609c85c089bb137461845c1828a3f121bfc141026a400a07dc37f01f658b40c443079ac60c1c708437f81f6062ca67837e8ab341240d38fd286ff03ec4748632860f157470e41c1a0620c1c89640fb907a23a421b85c1031e070407d81652c8e075a07dc8e9107a10dc2e0818f01f203eca7588e9107a10dc2e081c1031e075eb168466838320f447484370b82063c0eb80fb05121e8c08e886702ca0704b16855904a20dfcb23886886ff0e041b7837f0649156672a85591cfd219e4338b3b06922a2241ec0fb107a231a434c54b10d2203241ec41901f620f446348e981f6150241ec0fb0a8a186c41e82890382477241ec0fb118e106407d883d118f150421b483d81f60aec2f088c7047609ac0bb883c87f30fe423c48c785761844456483d907a063a456c5e108ba15a423b817701f209ac11e816e90b3503cb19454b8a962162223c447297d1e863658be481f703ec3d0455792da0d3c539414b8296231c2ab8559216521e665c90d121b6155c86b48698e8615640cd819f1d5103ee07d84188a9721a42a9854b216d21a68d2854f2169206681b8307226116662cc89da8fbf27143ef8a68902b55c45f545c181ca096227bc1371f9d0f7e33386650cd22a521eccae929fd03ee44e80fa849309041b7965c83ab47a412481d500f108e633c84bd120d07ee1ef83d9074105461a6834f14dd03ee07d87a08297231c8ce855b216903ee0fd814b03161aac40a96050bc20aec308887901f64f4445640fb8312047c07d881882971e840a5816303f61aac11c85490b82188430d8815031e0544576898d23b508e60a5816702c607ec35595770a92581421f88b10c42184440a818f023e229403c8917039a1e6c9ac84f68297052c3d040eb816603aa0a5c869057617842a4960511624f4411c814b04cd21a63d082bb0c220e342f0816702c615244588239248a099c9ac891709ed212e59d8be7062a2b7a0fdc1fb0c421e862a4843683f707ec42444f7852e0dda0fdc1632a5e212c21986dd0a92170427b81d7086e22c42e785c326b21014b02812b10d24bf414b835903e607ec4b786c50ffe1ecc43387d70f4121a621984f7086e075c202935908ce219c4348c8106fa42e42ac91a6918f46948cf855d216d21a61b2886890d71974a45486986da27f2433c86714d60d3c4b3486786960d344a047a1966a26ec55e87a11939218e52289e513ee0c54521485b8cf254ac34a484b8576152421984f709f210dc04b8177107b593423b4569aa96567c3114437886e15a221ac4351079075e0eb884a90b342e48d3855923550fce1f98c2b097212d4624484ba31e42b42a99194907b463c856855d231115a62b4884b0aa615548e54569a1a643642a890cc886f20f42b441d7886e075a40ac611102910d621a85590ab6461a426c2390065212e8e8855d23ad212621988198a9213e22b4c8190ad2435241ec54b0a9e153486548198ab2156c8e648158c2e039448244378a96153c8554435a156155c85441d7a15e15648c84095a81a04749018657086e10d40c782fb012a075a3c3c78716e11c6638c8b6e901b3b740d88fd28f3718443cd480b862a061c62348098aaa156c8d547f59a8a35940c98ce08fd714949f4828a8fab32245b48315160d1c6638c8c968f77324c5b6831516151ebe54089792a8e2cc213bc7af04e609dc75947af9d7609d482742e385c6093c4a047ad961a0c4c55947a59742140c5de47a18a520d943ce45fb8a36140c2fd479daa8e47eca4845fb885217ea3cdc6170ba11e2649a845d01fa20623c0ca070a0a28423b0cfad1d6e066481f475782be31ba373cc97156a1b9c4da452f96de25ac5ac8b44865b1b143fd91f90dc614bc3ab85b1065a252a3abcab32a8e26ca297c52f16dd1d261f483e50c451b9e32e85df058e08bc37347438e86066c0cc8f148e8740740cf8eaa88db084c8be43e182a60f8423684d28e63) (ReplayFast.packedGroup 6 0x108a0dcc65103721d84114821310ae00ec9bd493f8996004249cd223042914b62df85b70a5924d6039807113cd04de49a8d51026e342249ac1350282343a3bec43327ce1df22c7c65d0b1d24ce106821121c5242e23484ca8ca308a41e983cb0ca2431242bc14110ad14b624c890a89431284296447990e211e2490c6ab2459245e9f583832c2d24461ea927a90af04dc0a28fce8503215c1408fc292171d2449047618ec2242c76781a51f89242e0c981911d39242684e83052105241e25c875692033c6457290ba8547021415148ef9f5e066475c43fb97c2318c1fd48e98daa0e32425c3cb07a638022e0c84b17d5049e1ea812689ef13240ad437f8b820dfc27b90a08bff17fc2a348c78862537c456c8e3095518f633f863c85a30b446a74833a32a44fc2154475895a002423a469d886211f2181c69d060640121ffc6790d0a0ffa3f2c439095212ac34887e48f0f195c2564743886212b231ec67b1639026627d847b0c7a0262340d4b10f0e1d0a320c63b0c8212aa1ffc68116350fee3f68c3885d70bac1fd83ff1e491ebe41987af239d216645c820490670f5441942c185822c6442c45c182861702322c645169d226649f894512a6061c49e4859a14220f609e81411ec120ce1e891ba902f550c932927e8f5f0f4c8dc47ad97922ad4530831514e107fe0ff8fc485bf31047b482df1ef9025e1aa80968f5744648c082791e111e1e2a985512151025e11d85e300c2025c2e8477d886611e23abcb83081a2eba250c4b50941163e6e192890b1d1d0e8c5855d215d16a633185a8883b175420e468b8d061a2a38bc65d1b851a2e342868a85970b2c4bf470d971e0c5456646ffa3d62e52375c65d0d251a2e33c8afa881f103c63b466d97d255645d24645983e304c5fd463997620c5456840a38736028a2c9d2571132209226ec64709b915a634582c9261507e60fc951e865b27d48c1408d865a023485c4559819a410c0da8fa88a5b2fb425e8c048a0f00dc9f8883289f718fc32995f3001513ae27584fc89bb18fc32a8653130d12865fb84b917d90f7e1ef977c88db1954b8682fa88bb03642ae80488893029c22443e78c4224e2050c0a107cd11265ca84bd1761108669584138356333a208c411097a12d45514411952212e454c430185c20c0437543f987f2104480d81a51e2510460d381ab1d510f6e1ed832b034e3ab211bc2372b310cde0678213066907360e692ea820f547419b8247020e00ca1fccec320d206c47dc43db83560caa19ac251094211520ebc0f103ad0cc62369156865b02342ac432b9e2e41ac0d2901e86330c644624325819e032471a43198a1222a214cc139027e3d0212ac04b008e3baa0ebc2e112ad03ee07d8195066903ee835819f1d8d023604680fa820b0ad426740fb807a3ef40d18fb081a716f42e28622819b06a40d78fc8814f12e425a8ba0811b06540c8901e80af064c0c88e9e8053328c74840118052004432a863f0ca6193432389870b6e1af424485450512389a014c8eb0023004407d8bc90fda00a42a480cd08ba47942e9933d0826104432f80570efa02343c38645021208bc1a482c703ba19b40538254819b2f243f685930ad24a62014c0fb00222f2401487ed173212445e486dd267a03348f285d31792124436e8bc711de2f0a066c35906de2f1c5e1953f14120a844bc40298022152407d8029031606245e487ed2c5a2e64054c3db0c65023637f92b0805303ec5e487ed173200a407d80110e860234084815d17921b748f283310ba62f3448097b10ff647e406680a911dd03365b4897b2f4e2ab2054c3590f5d0236bc181052562114a014c0fb00221d0c36e85490052216427d88c70b7653c2014c549116200a421f80fb00221d0c5e487ed0dba057431c94f12a5e22942e98b51253230a45718c3706ca17ac40b86c88023034c0088057913a1222008c0d30a9200441a18189031658b4adf86328023034c2a480fb0022475c86c814300ae05dcb168e83206e03340e18713260e02341b7819b2355023686c8e83019a58b481b9195011a26740eb8251099e4552046ce83049602a4046937d1e65098e11d955080af436402b836f2356507c2244057831e56fc95a84668023034c44e801100ae0474144405781a60044b16889d0a9203ec02b9703098a25e45e5834f215e40540cd918306de5a5c50440959e2e407c0cc90b880af00440bb80d30476554436f401181a622742a480570022063c95a82890c0a4b049e695be80af034c44e854901f650bc4158b8b24da015c3be84212532308c579836d024a0df480f4057812a0a22008c0d3113a152407d82630022548402b8c5d192e0a641b7941f161a0dac95b429981f6548402b8c3b192e31743418c6f02ba108462c947c80af0d3c55385071525004607d80d304c6063c2a492c1279a56fc0b28161113a0964262942700fa04ac1928bc90dbe1824643805729aa1eb418c82e1069e00447b14263831e034c0b2889d0a9202cc95a828908ee4b049e6939722d21ab436f96a304c617f4b1f825e81a703ec29780d30312152414c832d20ca42bcb16819120290a6607d854901a60cac0c4920305120a62196c0d3031215241968299ac5a0a62196c0fb0a92034c1958b31098a0d2c3ab883c865758a422940d3865a122419580d3065a152407d83310512)) (q (ReplayFast.packedGroup 6 0x35a46ed8dc11b02341466480f70f6e0844129800523fd047e02681cb03da060c0bc811f298e5c3441082b9055a02fc440411f809a005c0e581ed02f2060c3e0865500f20e04070890b2ba6054c23484990102047c01380bd046103860708d690caa01e46ed83b312ca0c741f841ed8f82011c0c28d6904861edc2218847041a266a023c82d0702002c1d1822502f607b4ad08047041109be01394268413376c6b48dc11b0234146a480f70f6e084428341ed83da0fc44c38d6883db195441682f72bda13ec3a341cb870e01320a1c0e907ca227a026c4130099043632a807901e3499c378409dab8636ac6ed898b06fa37bc1948d48809b02740bf809d0b7e171c2db8179009a242cae984690e92144cbb286de809b02740c1896f0b9216dc1358179002e14042b981ed01e2293c425810d09be0be4304804d03de07ac08980872cea2202026c00b007636ac0a78ddb131649ec0268e08821b140404e8183002e05e40f680f1149e212c4b7800b0076570c0868d691b56292c6ed898b08321824155927b0e5a050c9838d3f08aa3302078c5bf0b6e188c17c85b70b7e188c2e4826b2b8635a46d58ddb1496262c36f86d5041203c40a18d3f1c16072c6f242098ade012c4118829103e1dfc41341ed8ade164430d85c90b6e060c1358573131e15bc2c881790a0219540f684df00f2053c078804b071a1b6c1ac810f15f219cc59a881f2e2e24620f6c56f0b6e17240c1826b0ae6263c0bc961107ba04340ed80f118ca04e20edc573131e0a0c10440f1929e25bc005803b0dd2250c98394b512ca32644b6409d882603c4ad086470b7e194c2e486550c9a16dc2b785730c7e02740ab801702ea0604135818d0e9214b4137805f2b62220ca6280db0e6207bc0448623129a5434103821b07061b6caf6891f052a1f7c6798d371b5e04f4283418d8b9216dc0c0826b0caa15bc2c88151826e0bec6d58ddb13160e24af68940826f19542b989a503dd0276078809d0b6e16fc09b86230e92565c0f68184813b03c417c815112aa0274058817b094a07da0a8c0f1026e17242db826702a206146d58ddb13161b7c121800312f905460bd85c90b6e099c07882f902b2054424c829b297a02d4013898c82a305eca5e8230826f03c4ad0856f07d216444f396110a5a081ca0c822100be04dcad884432bda07844a68587031a339a078c5150b9219542db857309f6005c0788175030209ac0a8838905ee07bcaf68747021636ac6ed83831c4a34146c08d49150e37bc261824d182d05462e485b704d606f427d85010caa15bc2b9838905ee07bcaf6874702a2376c1c18411080e158c3cc87970dc6479c1ef86db021e4b6c59a81db15790f7e27d800b07be3894682844f153510463a385bf0b6e188c36f85132aca104471241518ae617242db826b0caa0bdc0f795ed0ade164448f8a8907061b6c087828309f6002c1d185bf0b920a5444c89c52b6a0542078c0f10827143c36c8546821715bca1040f182160be407881ed89de5342078c5b70b7e03c408582f90c46061407281ed297a02d401382312c0a04a20f6c10b05f206142db85bf01e2188c32a82f70ae649d40f680872b2d0be647486de821713ec12180f10eba06141be810b149e212c086841908262554aca824b05b6490ca6795bd05f2354c67389a71a55104e2e485b704ce52f497e8a5505f234ac2098d5485f31d74005803b074603dc37484210dea33cc69b95b529b1042e078818506fa13ec2df86550b6e188c36f810b05f62554058851303ee5594ab1410b8b6e06141be85c92b2a099c27d94bd13662ff2078c75d09f6002c1d1865503c2253c4a9824308a60bdcad495ed029e0be43a3810b1b9e260432895f1049a03c44e188550ddd114e2b78591002e1b6c1be81e10eba13ec32a857313460b6c17d898f08a6092ca5a865113560fc24d1c185002e0df40f085c90b6e56a413394bd0b9216dc13389a3076626ce21083f09357305c4c38d2a884310840ca819f19991946adc8ce68acb34cc0cb8dd6841319441048d6c85f3195417c95930ac9269e60b8d54934b255417b49a39aa634cc0c98cd4933b002c01d80f72635266e0058e170c1633222c0c8c5263222ba18cc0f500aa014445588b506321602194c32912cd247e32a82f71a5a366c6788d71196e0b8c6d648659b4a364c13a8cde90bf01446948dc11bb6247c682420d9b8208346cb485d8a52043a339c56f10ca2174339885e932f002c01d80f70f6e315493d8cec931b04ac118498b849a0944657494d80160f2c1e88dfe8f6f04ec0a08cee863b57c44c0832904a6259a023c047063a1aea38fcd190aba347a085c94f001600ec07b95b92be22604078810b0e0a1bd438f87b7042257ba3dbc7b70dd1159627d8d5f19ce34ac4a688550ac9261e0ca95f0928b01444a249819af215746bb497180e601b420d496f81ee353c0678cac92db57549b38d3a92cb57e46564957999e336c2ae8cdc92ab15cca61495381ee356c06b8d4e928b013c118484b9096002a4a1c00b00761ba498d93071ab634acb248cac829f250cb15820f1add04e60a7813889bf251426f8d5e808f01340238cd8929f002c1e883d31c151d7667e875c929b002c1d18b569297088403c4945828a050c6a84943ac56366209ccd5f02723422328c20f041635aa114c07300da) (q (ReplayFast.packedGroup 6 0x17242db856f0ae615c40268d691ab65c54b4583e92d822b2c1e889532c22081c1108d4d1aa2352c02588eb022a00cc0458091195a5be4134800f015a0c6c4bf4091800a16dc31f80b10d7a5c2c3d1404d800a20fc221800b074615bc2b985710122578470b855b022a0474019808b009a332448d839106f23822026c0050b6e18fc05886bd009a376a048c0f7000a20fc0a98443001615bcb8a85912d160fa4b608acb2c22081c1108115023a0274057855b10c2363c6da8cbf2b42012c0a08090815f17242db826900162f244598bc312f22a04b1e831b03ba162c6bb409d8ae615c4019800511d616fc2db85c90c7e072405886bd002e0a5c36d809d0ab61e8c6d08d77049a373204ec10f0c7e00142db86bd001615bc1d98bc31662282430a8d710aea0ba2048c94d001d017e01d804726725064b608d6900be1ef470b405f8ab62ff2026c017076500ee0028047009a20fc0a98e2b000a358407b800b007615bcb8a85912d160fa4b608da50c1258445658207044236ec6c981410096017c93d937b2ca209c4adf886480bf001400583cb07a2380c5278e0e809b001402394192d8238aa023c0470c9a001426e8e2b11d60a240028720808f0784326800509ba56745fe4005800a011c0ba817f126a01c42df85c90caa16dc2b9929f03020e2c1c4838326a609ac0c694630db607ac6f795ed0fbd011e002806f00e6011c026851109a50136002893500aa014407a87151155011e002806d00e6106c2db85bf000a24d4026804700e6574c02f8623070e07b202fc06f00e6134c36f80031179011e002804700be1b6c114405f800a013407a805f09de150202fc9450009011e002893500e216fc2e486550b6e15cc023862300be060c0bc929f05760e1c1c081eb01c1017e2db85bf000a24d4023862300a204e402680550e5e017c0298045001600ec27d8243030a02449688705070e217a023c005009a013c0288047013a0e1c0f68179046102760288139126a015402f8053008a013c005803b2b7a1d7c169871f0332255a026c93500aa0144323865312560acc241810b11e5011e07a893500aa014438a88f4800b191c32986550ade18fc0238005013a05e40bf84ff009a0d54288970d2bba38b46b480af070e0d5c03c86d924ce12ac24440af9c5a2ff42aa8e16809b011c323809d0b7e013432a863f0ca6011c323800502f213fc0bf818301da144c08e8d2c809b1884026409d800a05fc0578355000a011c0788511030605e400b809d06ae042c5fe409d92de002c1d185732bc2027408681eb2496081ca0c8e2109be56ec4a1410babea35a2078c10b015f00140bf80af000a011c32386530b9219542db85730c7e05e4135801709fe03b41ab80f1023e07bca628512823f17242db826b0caa15cc6b48dab1bb6262cafa8bc90fda0ecca62899081e302bc2e485b704d60784076c6550c7e194c0238647000a05e427f80170a2611a408e8e21076615946a940af83060016057838b000902be0028655015e0d540c08151021602be00280470c8e194c2e486550b6e18fc057826b01da04dc6d582fb1bb6262c716801702ea0ecc27f83892bda14744a440ed8b9216dc057826b000a011c32a856f0ae616444c782fb0712247c00b83b30db6043c2948d011b4e35f46de82e3198902be0c08005808e001407680af06aa5c3423683872bda2a0436c811e815f02bc023800501da191c2df818501e220b46b487b727f235a400583a30dbe041415a86212d7e29541128cd1133a047e42e8e2c81e30e1c00240edae2a187c27d8e2117f902be023800502f61f047168d69032e3522026d3f90dbd00162e485b7009a02bc135896f026e35a46d58ddb131625ec4c5800b1b0234146648c61041e001409d8af7074a1bea057c04d008e191c32986550c9a18fc07882f70eca047c09b80af05fa092c1aa808702f602c427f851310de07dc22184fb01da03cc39786bb029a18244cb8d68829b1cbc27d844300160e8c36f899f0006254c4cb814c823f013431f80f10caa011c32385bf0ca616dc0bd84ff023e188c07286dd0a261ef427d411fabda17242db82670caa0bdc00583a3208a36ac6ed8d810412093440340f1808e191c2df86530caa16dc31f817b09fe047c09b821f06aa02c4059851303ee13ec00d874901e1047e32a863f0ca6011c323817b09fe01342df85c90b6e099c08f862301ca02d4a5e80270dba144c27d926f0461047e023864702f616fc1be86d7021e1b7c2888bfd0a521362078c6df06fa1b5a026c0470a0215bc2c881e1002e03c436e86550ae617242db826b131e0bec2b785910c12002c01d804d123e57b40a783b30db60e3442e810f06b235946d38e130b5e19cc3db83d12b5d03c602386470ca619542b785730c7e05ec27f80f1131e08841aa85970a260fa427d40f18ade164436e865505f617242db82670c7e194c023864702f613fc0f0856f0b2214042df804d2bda053c36d838d021e0d6433980f109f60fa4a5e89e704364e7414b894d023e3594168842a823f1edc4ce85290fe903c632a863f0ca6011c323817b09fe144a026c5c90b6e099c4a9800b00760e8c2b7950d2c221d7427d8e2103b60f7493688e505a656da023c04d2bce01341c5804d0caa15bc08f83550a225c34aee81cb00f2011c0bc80f0808f002c1d18225008e) (ReplayFast.packedGroup 6 0x29e28880d7014e083e36c8ba4814f09a42888bfd014e1824287820f177a193c3138b8e841f14445fe850f04d2083c28f85171709083e134851117fa029c06b820f0e2219f49b487d90ed25252107c2690cfa14445fe850f15a60a6c90687e305ea2e2206bc2690d060ba417880d717424d245e486dd12fe2f4c2908be1001a4b24091cb79150d035e06b86dd062a2cdc5cf847f178e16f425c892d0e362a1206bc0d709722f0c5fe9349001a25e4a9b8a8081af1a0c06b8bc30a424b243fe87950b522e6c0068a8281af17ac34183850e6a175401696fd26d214843f087d90f4e1da462b860f07a2035c10784150ee61d8c39983a702460e4c1c8848e85e32b7456a86dd15ae148425c96fd15b50ba6134868305d22b7425b86dd15ae2b6c9b4947505e10ba613482e90b661b745f042f9966e22f426b8bba85e352ac3f642e984d2110c17480a717f90ba613485eb0bb90a6e25a850305350b8e0ae85e485a71f6c68e426984d21b6413482d30dba2eba169cbb517522eac5688bb10a525ec43fe879506d62d0cb4a8449001a29f2159c52906ca0d2c23985b10fd21fec3a7426b8a0a13d2134cbb315a209ac1598bb504d20d7459692df05a3150c19f426995a209ac5d982b3176a2ec433f826914fa0c4c162866905a22cb41a585b10e7a0c240f9883112ea177cbb642d197662ea45d8826914fa4b7c5d386db0a0a2ebc3e882e70fdd0ace5688ba90c720dac3428b2d25be0b441a1426b95a228141b382b3176a18e43428b2d04d622ac0b48549118509ae5d48bb3176a28141348a7d0a525a5c4ba82d307020e0c11d8669174e1514a60942b02ba174c9c5826b0c5a56fc2ec42d3a3da4b74168c15d29822e9a159cad1140a2ecc1348a7d17521b6c5d785d70e6e2cb41b88bb105ce1fbc8fb87d112ea141496e8ba684d30acc5da8e1f17620acc5da8ba9001a1124168837104d10b465d98ba9172a142464a8bad0cba541c28a94a717050ace5d98bb117520acc502943f0ff61b8c94d87fd0f2a14a433c865d05a22e5431c8b2d28fe0c3c34b84b32a5e2e9c282929128a60574b54897485a35b1c5d542b3a85e18e459642ab8a0a1e2a090c18b031256fc6328120854b19e4b87429b8f221b943c295a50ac206449654297977610345c2423d847a213214ac1790c650a3632e95668433509c0c240cf843245ca046c9ff0b3100f604680cf00790a0e11d938b02f65e32134c6ff165905062f0814081f70db407d42578bbe25da118cacf062a2caa114c67f06150896165896681e303c45f0421b8cce199461f42118e1a2ca2106c40f16c500160028920841300142c941f7800a1e6a0f7c0050f1107b6002828c83c300144c441db800a24120ebc00508b1073600288508397001421741c9800a378a0e1c0052d09065e0029698831b0014b37417d800a20920abc00505e10546002948882030014080414f800a477a0a6c005093d051600292528283001491d413d800a174209dc0050cb104e62ef8982826f14cc40741358a62107c99b411fa4fa52fa087c19f1ffd043677e8ee5060a3a82085c20b041e438207dc36b13c103de3348665150503d609292b51fa503b633d80ec81e74e8c272402980525b62078caf510162d4a076c5e90afd03a60748ed90342067475440e9a7ee435204ec6bf08d500f6046809d0ab200f47d840e195de2a3c1898c1c819f068c2ac40cd819a033c0d781a3036e3ac2067c0cd01f641240d58edc819b033406784b12085033e0cb81a11d75033607d90b8815f05741ed40ad89d64b1201dc2c5007502ae3168804813b065c066409181d20f9a047c523255d022e33c863c80eb051441e40678cba1c22031c2570399017e09e8062809b1afc546400f801e5d42023c65707ad00ee1b48b7a802f0b84152400f8b4e1692005c7811411001631f85b7000a003c005807300de005c269883f007605c435e80468077001400589351c55005e00285b70c7e1af4005864d000a137418c400b800a1c8400288eb0076002c0078289107e04740be8d2d002e1e8c26283cd1bb500ee00285b70076003c0ab9645107e05f400b863f0d7a047469688eb2d820884b8a800b098a1e8c1e6965680770014390800b000a23ac32684dd0511002e002800b1c56003c0ab80050ade1644b8a83e92c8a18246d29611107e36ec0b8817d1ba6350419b8cc2801700144758e2b000a386c32684dd001e17242db856f0c7e1644304800b02e205f435e8dd31a82330c047804d1c1e0344b1b86f70dfa1d8c3ba95dd00763694135939b04a225fa026c0051ba615bc2c886090c3e4a946d28207019e0cd2005c0051c36193426e800b0b6e15bc67f844f027e013466181e12bba383c6d2860b173625a410794f126462e8a026c00519fe15bc2c8800f02e635046e995dd1b4a0e241c186db1b7637a4087836b03ad00ee00583d317fa2e6c5d08b97174601d420b85510cbe176c1c99568801f003c49a803b1ad1011e96c85808077003c49a8051009e34a40cc8ce4801f00ec0238005001615cc2b8805f088620fc02683e5062202446b480f7022a00cc0459597199202ac37b93070ec61c4c033809d0a9e38b41bd95a1093236ac39795b11496003a04ec0f70385019e0058067026a0e9c694839101e63822048c1e1009b011c002805f107e054c221803b0016))))) (q (q (q (ReplayFast.packedGroup 6 0x14e45cc80591702022c5d28ba117461974240827b06e61824206844908324674a5381cb16560d74567408b8116280c5d0817d285e08c20becba114f6198c02c943b159d022e567808b16560c545d0408b8116016430482cf159e1a1495487fd17365a4c3e58ba08117016453d8acf0e522e8202cd2bd174259ac5d28231173201645ce8ba31742022cb358ba50a524b6c3fd86e30ffe1ecc32e867b02fa2e5c14484f323de514c212863702ba25cc9c583430c962b3c5018547061905f632e8059173a2e7c21c817d12e6098c56794cf04924d0c501417da3ee514c2168a7a81172e645d08b9f172a05f432e805907a62e7202ccb9f01162e6436d8ba514f60f5c501805917350f5e5d082b50dba2e8c1598b2b04820dbc56792c7058a0c4c1b5967b03e61ff439f8a3c80b31b6c5d28ba114f61b74294836d0bf219e45d180590bb621ac59581cb8a0207fc144408b973e022c36e8ba281172e840458b2b0db60f5c5d2408b87b62e84045817d8db62e92045c69100260b3c0e58b9702fa109404586790a6a511c92b815d06b21b143fd929b168e13a21edcacf1736176c5ca86db174a14ec5d0867d062a520c59587fd059e1f2a1ebc315159d0de61c4838306f10f5639f870e87a71484938947525b50f4633186790fcd0f2e1ea91c0829f17142de80df029d005600a83ca863b005418e43b7802a23c211ec0150479050e00a8142875f005449f4377802a11e2104c0150411041e00a8106815b00540564011802a00420f7c01503dd011e00a804686ab005446b4345802a14da19bc01510890cd600a88e684570054115430b802a135a178c01511850bae00a8344852b00543ee4293802a22fa11cc015116107fe00a889c8373005444d416f802a22520b5c0151119055600a8888820700540b5408b802a221a044c01510fd01ce00a887a80e3005443a406f802a21c2036c015249900ce00a803280b700540444055802a2102029c0530bea2422029c1ff1f91014619a833722dd013e02791a70aba4682027c55300b501168cf8809216d00960d88fbc8047067476940218cce142411c401f8a525a5a00ac9711182014c00f8015117a1abc36f88b50daa01bc036807100e61654552804f00a2468c79681b1205d005600f80230db6009400a806f00aa0084039816f0682192c32b85470a92143462240258db60094464402380a6008c00f402587ba223a011c37d07020e0c36d8023002a013c081860900de0154022802500a201cc1bb82710a8e143427784d3075e06e2011c0550046013c12481550cee1f24045415582de005428083590cba1454149945d1006177c14a82cf0a920554259869710e60c4c4274295802a0a0c4094293809e0144038888b0ec20c4c43682cf037b5a7403c416faada00520aac05500a2192c3c340f5af6219e497840e9ad4208ec1c0826d02f647b2029c8c5003e1b6400a850f0a8d007e0aa890d07ae013c0298051037a236c46988cf052618cc00f889102d2233428e8877067e20e40fa8eeb06163faa00fc051009e18cc467806f0042007c039832702de2074465852310ee049407a902d0aba13440744293921a234c037806d00a6013c038807307060e2c36d829311b2165446a8877107219741e841bd82aa06f414a890d00aa013c29382eb1e4e3cac20686db07a60edc49142eb809e01540288355033206c42bb83831f950a5602a804f00a223ec40e88f30a720d54092887c837b0554037805500a201cc0de85190a5623cc34782f129be134a0dec15500aa013c0de8bf5238506f60aa81bd00aa014425984a904d106f645a8055009e2fd48e184b9118105564508155037a0a5446441bd9192228413482eb037a005417884b30a0222d43f588c085d7055445080150a02013c02885f707de22d446085d912390a563a68501002905561eb829512060f6c45088ed1226055400a4295852a0baa1efc36529750bae45483db115d0a564508055009e22d428482eb02ab110c037802500e60ebc0aa84d305e105560aa85250a3e23da0aac07300de110c2668055009e01440aa817f05290f7618a887287b7143400a43d78dba1b641eb88dd119e14a402a88d911aa0144038807311a2166c81d96fd07da47249cd84870edd0f5e1ed88b500e201cc29283d687b701c403989150a4e0f5e2cd8055009e472479b83fd23a90f4e47a881d11fd0f46029805103ea5aec3938fec86af26541ab847685d70bac77d419183162d9c0c74031adb600c40ce819120bd08fe346823e879b20acab543cb8026229409d43a7aa524e4c2d443a58a46481a18bc51d062d0e4e49e834d14cd0e46164868518cd0c6e254864108623c049d3428599a60a14201408181020214043831a842714449d3409d8426183a046c09d01190e168369021034a3c620c9d0911dde064c82a437b886211d2080c101093a50421bcc82b02e250e21abc009094d05260a492f8846f09940308236822f161c25e811686ab18bc75643378aba45d219ac5550aa645b2194c2d702c24e2a18ec0131176224c1ac82e282ab05547cc844f23850c6e09488c68633076c0c54311823613da185c1990f710c2609282288467147428282c90466437c314851d0a0a057c18b926b0fd21d5435987910b424b92080c10124dd0bd632e936c85e301449a842e9820204ba14dc00d0f75) (ReplayFast.packedGroup 6 0x20c02f80a909220ffc2f586c10ffa1e5456b8bcf27f63474505942f150502a629a80a880bf1b6422f804d0922017c33883ed0746084a035c49101f604c2026c08309220ffc36e806b01862f64026942f17c2197c2f888f910b5013636e8be1092217c456d804d0d921ffc3fe87b30f2a4d0cb3c8d1d061e51fc4e9406b8dba2f4202fc08309220ffc36e85910ce21a9c259810100d6192c24b93cd124a017c5f08bd915b6013406186c90ffe1ff43d9879517a2197c3eb94172075030e29a852918d9017e36e8491010601ac32593cd124a12cc1ff805f0a6a003c07d92830ffe1cac3e38b43015314a4634405f8d4e19c4080806b092e192c9e680830dba164402f846923ca16f48f883832d66097a02fc0a9001e1b740418591088614441c0838306fa0cc4442841901863e9c8be90dd05da017a054c79323e101ae353867108621b6409d82d700d6151c41d406b8d4e19c4218813b020212540aa833900d611a41c180a9031501ae218800900d5055600486a70ce210c409d82d50992131c041817d06860554035846902e247941c6957d081505f624a86dd0106164424886d908be2fcc8d7413f848e0594959408381ae020c353867108621a4409d82d705aa003c23f851107160e042dd88b7240a31940b2837b006622e41f083a081071a9c33880d708621a4409d82d705aa1b7423f85110b6a020c09f8085098e04a41bd408388fe16d406b86910ce210c4353851102760b5c16a86d900fe020c0be812909ce151c05f8165240a0e0c319417d86de09040fc413f8d22166ca1e858903fa22e41b78b050685035e06b8490826b0b3c17b8a2d0ef104c6ac387ff264a175432f953f0af20a7c0ec9295080104beac387ff264a297c58086630baa4fbca9f895d2e4e15e2074c4392f22005206ac6690cba2a1c0068be0805f58b4a08812f025a11dc017894680bb149ca534043891a10da016c4270ada1a1c245400f8bc60174a7880430306509402e9349011603540ec82330bc653c402181792d521404bb8800f17fa03a433c939b005a24ec5c440e995ba2f4c59c82c9026103562f1805d29e2010c0c1826501aa195c09a40d58bc60174a7880430306046413286d9022609b411e96ef02f25aa4bb89349011203541d083bb077a035c07440d58bc60174a7880430306099408c80d5001e0e0415c86d9105e0a7c0bc96a907460f0c09f835b2d9e218c119836906c62b0209fc6090832468c3d0864f2a7e02ea09ac38700f103a6045863501162b845eb8bc1167a2f7c509866b05921a8c177404380ba010c41586d926925c649a48bfd00ba4d2404597710bc653c4280800f008620ac17b82f301d219ac35082c303b204c456985fb0cf22b72098c66b0baa15ac35086850bf62cbc4d087ff0ffa2004992930b0dca15ec22288e081d3022c5e18ad717721a144538b88804f00ac01380b10371010e007805d0bc653c402180e912624ebc0f281d92ee2004c9a486a702fa04c40b5843b087a02c41c381b88263022c187813b0cee2ff40988c0715ba2ce44db8bd2826308343b88bbc81d34d242f1805d29e2132c02193af0db21404bb8801305b6003c304824b0d5e1a9c20c84890a8203a47cd918b17fa473409f81312b8a0442098c54109124e6c25a844f236e0e6409d867709420fcc09a8c5281d3182406b87a0814f1034566404380ba178ca78800f014e017417d86570bc60e1ca7b804304ce08f419180d504ca02cc02d919b0c96004c35383bb24aa075c25640d580ba329402e85e329e2079c0c182b704c9025e632818480bb1b6402e8263041e178c074405d84c6083c2f1823306520c2c007860926920bf41d8854702620d641b7805d27165474a6494e5275e2abc6088383070256fc1039419044253e48cb8fa722fa41d412a80d505821ebc283405d84c608cc0079349041e0c2c353815d02f6092404b829f00b904c69f291ed29ca4ebc0ba813084c7083c2f1934917fa0ca4185800f0c124fac48b966d075e0e04b5085472bae106422f877705da4372124c5d50492022c2f28bc280bb17ac02e87bf23ce117c36342498baa2ee2119c491041f083c0bec6d917d2083c36c8b3d0db2083caac817c846317b420e420fa692003c1078bfd0c122f4c2ea8b390a520d945f88446841f05f4007934917fa14a407a400fa692003c5fe41eda342202485c405180a2428484f85512145003e36e86d917c2003c5f282cd05f1003e36c800e8397061c56d400f82fa003c281842917ca5d5459b400f82fa140c214849117c219e4603851b15b6198400782c305fe0b8c9c5417da692022a06fc0df03d9022e0e58b2b00b2022c5d286d91746175c5d0865d1732083c134868f02fa280c304978106c229ec118838106fa1b4c56782330fee2e5c4b9858d2dc605743a092ad173908c60e58b2b02fa280c1b0808b174a1b645d18ba10cba2e64107826900b218245c08419081a149c9b691a10a7e2e5a0e5c08b174a1b645d18ba1173201640e5858f1701083e02c8481041e2e8c5cc85231742112432e82311656072ca538b808463083c5d1808b174a2e64240844900b2148c2eb827b02fa280cbc0836114f62b3c2408125015702ac2b3901a841f022c107417d846205f45ca423181162e945d0837300b25d7c36c8b81172e2e6417a8ba282fb022c5d286d91702)) (q (ReplayFast.packedGroup 6 0x3ad2032c0650332043a063cc6501ae00ba018c0c7219e032c76e400f822605f4107800f0d7e00c44348119044a14a4a4887ff264a048c53593ef1665048e18a879d14b104661b583651581044e0be86dd001e1afc0188113053620da089c6dd02262cdc0078031166608341084113801e1b74018831515b62b5c1068acc801f1b64007410786ba0c22007cbd70db21b7400784910062041c32f898317ca2a2c0ee8b930d9608c2083cbe5001a5c62018c5ab0062003c4bf40318062143c0be9613020e00c45e486d90dba14a42a4850b075e193c20c86b6820f05f4b0986dd17c22f2429494bf0ff647e40be8107150e551c59c41078062143c21c817d29e216ec27e815d15ba0b7459c40318b56041c0189612820f1b645f48bbd001e041c5e4879f0f225c945c741078dba2f845e4851b297e25fc36e8be1011600340918bd2820726d45e4895f062a25aa073ca370a322882072c277209a09e475a40df93de1a24520408787ee00ca030c3790dba1b6c04380610022039441580df01ca55dc36d8061010e004430b861101ce0bc4278810281cf1b6c043854881cb1b6c030808700221b74167803f06fa0c84a019741059e037c0f582fa810f1b6c1678087253e495c07280610d5a50bc97c86110c36185c1be81f700f2550c993935709520bac2a340878c42039c1c182cf0476091400980e7010e1b7419d824702d6173c03086ad2d12062c0c280df18ca047408987e500660534b9c83a0810f021c0f5859e81cf0394a1c92f90482053c122824702d6173c030810702d2058401981fb00b6039c2a384a9072a50d436e82890a260a3a083d439059e53d40b88835043e0bda072c323023220aa06fc11d0a2501861f282cf02a60bdc0ac82fb043e016c072814300261ab4949961b09a2051406f8061044e091c1229677020e00cc0b09438844f0b3c49482f6835f089c4a5415382a60474949408f811e06d40db81af1d2909260db81b51d5508fe8d581b31e2908f613b9054819f01fc0674233a20243dc172915c83db018411d817307064aca0cecfa305c245e2030c23b2f1a01843d486de80c301841b881ec80535b646518e85033a00a20f6d75b27c90426a248bea802b0054117962d056a0e2c1c086db0a920424297819181060252084c2bd02a60cdc15a8015045e1b6c2a48381070e58b4119838b008a0234a018c2100a62fcc57040158466054c03882bd057e0ad415d838b070e0e0430986db0c32132c5fe8153066e238c00a85cb0b9e042424b84930a8e0cd40ed8190821301140468bff23e1011602281ed0a9a153c859401582a60cdc00a849b18ca04f40ed81911042018c0848078802b054c24b84930a8e466c355966702ce00548b5423382f20e2c6328381042908be26484c700e1014e02987070ab603ea027c04f216a243c85c40a981523ffa115c22f069a14740af921904d60ccc3c8862b0fe619d2110d2190fd24afc13542138cba5582106c28b250e1f3a104d62d291e0612103c93322cd07f6352856881d31aac07441f98c0608fa0f3c34518d507961e783ca829f17340a741cd8bae51120dcc04b0601041e19d8106835b059401941a9830a090c0c7418382d2151a0aac1830d5e05541a7834b12b1060e4b18ac90692299a0bec30b006105561c98a5682a310c426383bf177d04be0a4812e826b0dac1ae8a7681f70c0c07d41318c8614f2097c34105ae4fd2096c2df135d042632b864b115a20ea080c1b5036e3a7a07fc129025a10f407f81cc81f7447c181901d060a458a07ac15909a1037e24e815081af10c41ab40c3a306402c0d98f04815345940d98efc813b0cac047c08f035a06a4750408f9d7606cc7d8408381060dac1b38a408107278c1b68b0e80d70dc4104405f801a022a026d3a724be1d0a018c04d011649b402f84910db200c4041939b011e01ac9e682c3013a297c554836b2b5502769cd809d08be5bf204ec71b160101ae02f849101f601ac097871b1551023e29a80f4810700c4248805f0bd6013435086d917f22a1c49380830d821ffc3fd87a725362ef421485030bf6519c57882c302ba4f3494f89e9047616b44b040838062124402f804d0d0a2c0c041849080631244167809d006219dc342868b063a2c0a018c04d092250bc04e8c1b0152023c2f2815d2a3a5aa4167943906fa01e40f59419026a31941c1929f0b8a16f43d2805f0db22fe45bf87fb253610a427085a10ffe1e9c16d85eb064e151c018408fa85e124402f86d9013a2fe45bf87fd0f061ffc3d98b03146a4d0c0478c7b18a608ac1be809d00be50bc24886d917f22dfc3ff87b3146a2c0c9a18c7b0ffa1e0c0478c5300260b3c44b82928153013404e87a5285e124402f86d917f253cc4dc815d01510276a17849100be19e49cd80c30ffa1e549b4809d0a062ee204ed39b0cf224ec04e40c38cf24a1440880fa813b4e6c330877b0f2a4da43e9830f1056042422b8429181500c635786a70c6600c406f809d10ae1a0418f83530eb21d12054c5eb01ea1b043ff87fb0f4e4a6ca3389a90b5a28d2041c51b0a0610a42f58a87124e2bc456e405f8dba020c02f849117c2030c33c8bbb0852140c5ae87d925e9020e0268bfc80bf022c026c0d7010612441ff86dd0db201342f5805f17922fe436087ff0f4e2f4c2ea85eb0c9e183202fc491009a) (q (ReplayFast.packedGroup 6 0x1dc12e411985220464570429186ba02ca016ca2f148e28740168a2880af2ddc02b88ee847f08fc80e42478a1a212211ecbef02ea5e5a0f2c0b914f1047e08f83a881bf2f2406f82cd02062b1458f8b0e83a30e2c49c41ab84ba01dc5e44193946a54d450f412780a61fe4ba0854281f74e44a42938e8197049c0f291ce816b064c065903d0326032c0d58ecc80a7014c05a868d0d1e192c1b893cd23e2507c0e88ad5141212bc5e2405380a603ec05a823d09722b7211ec0b50a46192cb98868f0d9a1b3c8d38341283e40cc0cd81b121aa55d479741c18a0a2b4a07dc68f04f64a2c029c68f0c960dc41a081690a86192c1b883410c76192434780b5047a098c9e6941f28061a3410291f10b9e091c36d805302ea14040b4815d01f60354a2086b308320b7c3f492bf2b4a0a5c14240fb86e2192434794030c9647c412383410b9e18ec05a823d04c64f34a0f868d040a1b6c02980f582d205ba029d40302c200cc0b4805301ea0e2421b854b03f603ec0e08b970a2e141414841c1896a14240e040fba81a321c211405382d2500c07d85050a122e5c029817127ce0dda029c38d07b2014a148c819235508f6366823c81eb466c07a423d8db602d4347864b0d9e4f34a0f8523024a407c1b3823d04a209ec25c903284c70dc49f2421185be4df41a3407f80fe0ac4b8441d9a23e310c89040b58d1e09a2059c0271581021e059955080bb151c04b402784c6017459e868505d62cdc17682111652009c4b385df00ba2cf459c8b3105161c043fe87fb165e1e54371952301160a44a974027856a004c2f093d124e6009c59981d916722cc402e8b3d0422176c33282af01660a2c38087ff0ff62cbc99286e3016a15eca9193db010e0a541d1808b0a021bca176c05d167a2ca42fb821114d619a459c83131662149442d42eb85d6003453582110cd2017459e943b16710bae02e8b3d04222ca4342808b1662199c29285090c61098e02e8b3d13de0da459485f70d0a084459892830ff61b8c131808b2d8e2cca131c05d167a27bc1b48685165217dc94187fd0f2a098c148c4b304221bac59c426380ba2cf44f783690d0a2ca42fb821116624a0c3fd86e30ffa1e545998b39290e3474597952f14d50176598805d04d20844594826301160a44998426396522ce402e82690972148c108865d1582049413182eb005e140436d94a7166d0bae36d8ae7083240aa131c05d04f64cc202ecb392662084432e805d165e2cc49b68b2880bb084436d8b3704c6597c280850d1662022c3338b3927360174594426385d62ff4175808b04c608443048ae70a120ea43f986e50abe4e6c59c426385d6149c2918263167e2d041d4868f08721fbc19a8ac30f2a2d2c536939b0b510bae30485c305da27bc594899305d50bb617982ed16510bce3048b4505d614fc28682ef8006031c18d42ed87ee09c4060860908322b9c17580b90a4e14fc79542eb84d209ec20c8ae71662147c59c84b9239a13b4560802f024a40aa172c9852da64acc1a085c5048e0b5c27342e38e0631b42998c1484570b2c5e641b3978e2eec2828228814b1414115406980d20b8438584c10149008e0d9802285bf09049ec41a787822efa073c38501ce3b240d38eae81cf06c40d58fbe801f003c07341a9801e06a2070c00f01c10b7600785c0859b003c38c42cb801e2052164c00f0765019e00780668573003c3d1400b801e002a084c00f0211090e0078242856f003c3c742a5801e131214dc00f08090a4e007941a8513003c1444277801e1b7a136c00f146d09ae0078a4884cf003c4eb4263801e2d3212ec00f17cd094e00789ea84a3003c528424f801e2f2a126c00f147d09160078a20847b003c5264233801e2faa118c00f172108a60078be2844f003c5084225801e2b7a10fc00f151108460078b3a841f003c5ee40ad801e2f52039c073130a02b41a383f507ee083616b803283ef003c3734155801e1a040278155080907ae21a84ef0d0102d635581970169025e06694cf012e00f20f1c1770c65021e1cf8441010d077e009811d0a1a1df40c441c3801e364209ac00f03862a1c0338bfd01164e6c53a850903be04d453941df801e29d402e8a6c8387003c543808b27362ff4033818714ce14240e18a6300ba296a0e1ca87026b04d436d81c2826b2a1c09a81df14b904d654381e314ae1afc09a8bfd0a520a920f1c6bf150e070c543831514b1070e53b8a69030e2a720ccc233072d06563098619038505f60be81951cd6093472d419584a60944874417da1f644ec1278e7482ab0dac0aa416f801e144a0acc90717e1053e10e94e4815f0edc0a787e92422479c5c78b3907be2fa429f979724b202bc1ac815d150e0d2c9bf414f82b2053a0b5c53f015d05663218013150e47dc0ac93c112fd056659c8013150e54a40a9c5db17a5053e35584310d3a24bc5e4954101ba597c27e851502ba05a45f4814f001a2b74b098be116720e4492482cb032e283a0a7ca87029e0acc5ba414f950e176ca948b38829b07fc9e0816909da05ba072c0e504790516282815f0a3a0c5c3f48dc30c5218aca3884e280cb01947e28ecf036242720a1c3e31fc1048e12e872481d7099c07581e300b5044e08e943508c611da057c68f087e03a204ec5b10e7a08a2012c0af013a0094763410f8c0e49fa065c19f032a) (ReplayFast.packedGroup 6 0xe7401581f91915009e01b8027007a00b2013c27717760174114850d00b6013c2198be10cba00dc56d8269004e2e3425c89f1074e25f45428013023a077c5e8892f02ba17cc1ce802b03f22f62034c05300d50176114801b173200dc1fd84cb184e2f8456d81250a4601740788b5306ba02740558a9680bb006c0348b9680b701a45dd40318d1e10c41b98625106200c406d8201038a4fd40a8805a806f00dc5dd404586e6106414b917e806f09dc347853f27e6011402e806d07021434a16816302d6597c11c841926fa02042dd85cf070600dc0638584806f08a426495fd01d600dc302406d8a1a5e5a02ec01b00b1011629f837106a900f6291803c8037006c5e3822915b6011429486670a120d9402792f280a35104114404f839a08a2022cadb008a013c00dc01b17c9013e1148bc70d0a4f3c5dd404580d202ca00dcbe10396006c059402d8a4e300a00dd39b08860c9c00d8adb008a132c0168c4303fe150a016c05306e208a433384430d3e4fcca8387f9234e0d9c01682c513a50116029832700362b6c02793f306e20154034804518a1013e1b8805300aa14fc5dd804584522f1c1438a84807b14e460a40378aae0d2c1a6895080631aa431282ad299e0e3411b815704c900ae1ae81250c4a20c405b81f303760f54584401b8b060b8a00ac2930c1e1f0c3b587b10af203b4641400980a64e1a003c0f900065b12002d18d2326157485840018702001c310800117fa001435f82bb056a0afc1c58afd001222dc0f380150a8e10da004c007056a0afc1c08afd00020aec1c5816f01ea05b4a13801b0309001e310800117fa001435f82bb056a0afc1c0838b000e09642678009048606a400a808d0295002615a80050d7e0234003862100022ff424d81950c32184c1c382bb056a0e041c5804502de05e4278813d079a47a40968134800f0e041c580970c4200045fe82bb057e0e2c015816f051217fc45b80070316005430c80088057000415d82b5057e0e041c586ab0c2618640c681db0352006e6328214800b00041c080050a2a1b6c00d835517fa149c322401b800a145400082bb056a0afc1c58bfd02de22dc3108437017e0052002c001056a0e041c586db17fa0b2c002816f29a2040c2324009860e076a002c6190576184c15f86ab03b60e0415a838b000a00240c240058c320afc15a86ab017e184c00083810db62ff4165838b003604f400284f108c9006e0b381690c320aec30982bf0d56076c30e8621070e00045fe86db056a0e2c0ea829b03d600540d49196801331940e8400785760e2ca5e810480030e04003822f0002006c015803129360d040044031870200c4309838b10ce000436d82bb057e151c355850d063100c600d81d3054500ae00d81d305460e0430e838b2aee006c00080070db608bc15d82b5057e00ac0c595bf019a128c1f5925d2c6a151a015c50d00b9006e0008007045e10c415d82bd057e0e041c580710062006c0a388670c260614a13802b075a0262018c071057a0afc018806d00020e0415a838b10a60612018c00707160c42004c3810716074c1519577000e1b6c11782bb056a00f406f4001856a0afc9cb838703de0e0400386db045e074c15d82b5071655dc00081690a1a00240f589bf029500261c0861d071655dc36d82bb056a0b2485880310012128c04188a28063068cbca400982aa067c785400187021874309838b10ce55dc0f780070db608bc0e982bb056a00042a3845f00620024a01816102ca403c01988b92b220eec12a80710236020c01b40098592064430240018db6151c1c0861d0c260e2c433957703de001c11781d308860aec15e8437093601440bc817b032a0314051813d03d200e4004812b0f5e190407e838b00ea0e0402786810db60aec15a845f0142112ca0182e1022206e445c87052b221be43b39129224a3994000912e83df1b6c310838b000e08bc0e982bb056a0e040f8820303de05e40a589bf086907be0f783b70a8d080e1c082bb03a6001c117861d070e03e408d807107d60eac06f9403035907c60f7854709de0aec15f838b110907be003822f0862074c15d82b5057a0e041c584a9094e18ec348967f0406006430e80cb18ca502428682c12812110c0bd80c503e2117c01b80830896014434082e11266161a01bc2c1234e460c8b290b9040e00dc7c9412ba74e05e49a54105820a062a003c381000e1b6c15a82bf0716504430e812b076e2bf42a2825e82570ad415f80bf28220e2c1c0861d0db60ad40468900800f1b6c0038071023604ac1c0838b00e20e1ca0f815a8257085c28681d30912151431082b507020e2c15d812a83230b240668dd903dd055602782c9230504ae0aa82c9065900f634089bf009d001e15d838b010a001c095826f0411001e30e8621070e0aec0e9935b0792085c2868443056a0e041c5821d0912040c3028191020600c4003837f00a209e42258179007909e6170858705b2114210ec2170a1a150210bc38b0db600420e9c2bb057a0e1c64741179eba3d5413c8e8880535354170802880d307fc0b48c4305e100de170803700d212fc25d86c2806f00dc08b931a8247087409140d1842e03f432581d3184226b439193ba8003034400042919fc609d475041fb83f653fa081d37d012d037e3d6810317920ad44fa80df26b61f54189947280ef)))) (q (q (ReplayFast.packedGroup 6 0x1ab49e092dd03fe053416183590a1a00ac0248ae10116284c00c867f06262f7c3e981f50e7501ae00181c280d31a64406406598ca078a031c23f04923ccc0d8903680c3030c080901503623c2a02ec023034606dc74b401d8a3a088400e405b886654bca169635048e125c19a4059802610cc286811d015e24bc2a480dc808b177c97940038c12000a00dc60900890006000801a80ab021c00d40538c1207da028c60902b1013e030801a809b182406a40498282006a021c283003500e630487568067034c00d4031aaa2006a016d6a3003500ae0cb801a804f180400d40198bfa006a007c5e10035002e36d801a8013099c4ec89cd1626273a002c6db00070dc400496eb0006006c002800f0032009c29f800a804f0dc409f80030182001400d80270a8500661b8805300a100260018371000a014c00d80090056150c02a80188057006c002800300120dc409f80c10a7e009e0b4874b0832507c0994019803600140018009001e002e01882270bae197400589cb142e141435986e305a6277a005c00b0b1d003e1b8824d14322ff45e489e30bae19742f68069076e27442a18313005a28ecb8287e10f4e1d2c306400986e2009c1aa800902ba002c00c800f049a28645e48a310cba03ca007d507006200ac122826b04ce09b4007866309ca46bc9ee878c805719746e187ef0f2a163c0154031950e064c128402b9a3a272a00cc9e304a6277c2c789e880070dc4b6980032cc25992001c371027e50bc00c973106e20b5c32196d304820cfc303802b053a000c07f872301a202147f04003ae62181c1208371053a00ac077813f002a5b4c0b4833f0036150c0188033000605bc14740338036000c1444019908602f200ac2d50419001ea678236800b013c1c38371000a0b3c92b806300f1001600c8005000e013c1b8813f01ea005200cc005000e013c1b8813f280609c4610838707160c9c0ff818f031256fc091816100660a2445b81990f56092c1a8875b0e3a308400c95dd201a0ef4a6d40199f4a4434aef9132800b001c0278371027e0e2c00d8003000a063c0c492c101c6098c12c4005800e0dc4027801502c2013c1b88007002a05ec1c38271099e0e2c00d80030582110ca018c21064e00cc1c780430496098c09883ab01220e540a18089018a0064065814f02b600e4a0f8481009a00141038933033e3c0a002c0cb0582006c37686e126361d6c3b6804906a20012024c049025a117420683b9033e3c8a026cc4d01b2161c08b404386e2013ca018033000e00540bd838704e2133c1c5801b00060b042218c210f9a2ba480783d9025200e40628461008611c480687af00ca24cc9688705012616e408b404384e2013c5748371000e0054267940300de006c001838b00a61ab409d847b067a0e540a182b70da2097a00ac38b23da0862003c04f06e20e2c1388c65000e010c368801502f2016200ac371009e0e2c00a91ed09b64aca00ac0070086046c08a801b00060edc0278c6506e2500c1388165099e0174019806f009e0e2c1b8829f003617bc02985430e86013414783b507360eec32d81fb011248bc14282b9054a193c05d887903ba0052021c1150036000c0278c6506e2500c1c5827100a61b5c04b92230b8a05940bc91f10066190c59092f70286097a003c04f07160dc400d8bfd00b6025c0bc8007008645aa02dc04f18ca0dc4138838b0da20164267816902f20a2414740598d5a4acc10a85bd0319013e00d805900b60dc4a01804f054209c40e38afd00da541c1aa8009040a05d4035406d86e2016413881c715fa04bca01801b009e0a840368071274a039a038c01b009e0a8402c806d06e209c40e38afd025e016c4ad838901ca0d9c08681a5052101b61b88271038e2bf402d940302d205d402e820500d70ae403d405d82d200b42a1405b86e209c413191ed02e255d40b98265102e05d496e807b0512000c960405986e2016402d80530dae171407d838c80b70164356838d03ae190c9c8834080b3016410a804f00a605940b4816128060e3402d86d104e2150c02a84e7054608149c482611202066c0cf82731d31016e0139507071a0a8c9c4825e80b309c40298afd1086014602a8126809f0dc4027805108de02d49c8838c80a3013c138805126fa0a02028c211017e190c03e80fe809f09c402780db15f9013e029801b00a2013c001812f04b605940b0817502e2500c960847700de00cc8f883950b8a0aa436b405182d208f4a0f825a809f013c097825a809f05240ba82891dea3fdc0d89146807b088c0674023836a008a018c43b034d00ae1ba810e804f014c3fc401b803601641148adb039a2f1c015802704521414018822901aa1aca01bd48700631fa495f9211286100ae015802709aa06ca015c037005602cc00d8059004e135401882d106e200c401384d52f0a00f2018c04f06e208a45f0865d2806009c303973104820d0c03f82d702ba00c402886b30fd24afca0a404f86e200b401eca0d280600f45ec402da806536c17283c1005900f656d83670afa07d410281d8805700ac5f24037804e1354171402d82c206b2015cbc7004e14d456d94830ff61b8c114948717a1009e13b805b004e2db401b8c5b15b62f84114835d1776017401e8125182a1434219865d13e202744d88ab100260474a0681df190a24bc259815d0be6) (ReplayFast.packedGroup 6 0x1434005853f05dd007e059800b002e022c0068a81069609a45e4845b0fde1cfc011401788862ff43338003001614241d487f30dca0e94134868f087214fc9f99791002e149ca53964b01824e6c79580b9141d005e001800b07521fcc37283a504d21a3c29f93f30a12110c2eb80b3002e29e4bc08a00802f10e429f97910d1e4fcc005801301d20cd40f081c9072a011c0128b8e802b175c6394009802e00240088005179900260088015000a2f041db808b002200140378ae1001204e45f4867f097a0a3200ac01f002a004400280091305007e00880051425005600280110a3a14141168b92802300d40048011006a009c00b8031002a28244bc8a81179217e41e84015802200d400a816902ba005c018852900720aac0188a0712ee5a5c53f4011806a004400a833b02d205740138031125a022c1448bfd0cce14a42f28ad304ae4bca00ac021000200d40088015009e0b3ca23803306fa06bc0de4015806200d400a8501004e005c00f8a09139224dc4ee85290cd2011200fc03100762b544ad801f14b100ee01880150a024aa43fd86e327b625ec280803101ee514a01cc035002e51dca4189dc802b00d400a8017006207fc0c58189024252f4632805705720a241a78b5f0549008601d80210a525d2a010c031007200d401394bf0ff61b8c6e1803b05120034010403b806a009c018803902d207fc1db82f10a02022c28a86b1023e2b5201cc66700be03da010c0310bae17ac01a8009004206ac15c83d1054900b60168a80806b00e40598031006a167418a8a86807300d4059803114b20acc56a4035806a2b7456a803b0fb2479c01c403b806200d456e865d0cf22b5435f92f50d26022c25981132a5e2b5c1d181c1090900e61458acc806b02cc18a835f0d0a00c435f8039179200ec5e986650bb600d4a2e403b9792016403b40398062022c01c850917f900e6018866701660c541af868524da00d40a9945c806b14945c74031849e089434286bf04ba0b7400b822725521ff43ca8031043e00441be947f25ea022a018c22525520b9c3fe40298f9e197caa9401786de0042001c00b005200c400b800b0d36000c56c81870a1a022a018c00b17fa00c400683c48063002c0018ad9049e0d2c2eb82db00621fbc39f97810e962f245fe850d06e65e5c1348023820e2b5200bc00b002e022c00683c50016008c206823100062b642eb869b00a20e9c01440238016103411885d7002e022c219800315b25e5c0b5853f06b20f1427c80f702ba4eca00bc00b00062b642218035004610e40b5853f078a13e4337815d002e103411885d72765008e2218022806b0d64bcb802397fa002c0018ad904f6103401c808b046212d421383a90a12199c70c87ef03fa00a200bc3c5058e2e6412780530cde0cba00ac383002300140118015000a005c01a838d27220044a17937c806b005447e8017002a00141c693910021005e00a8027000a05241c4816902ea05c41bc96610a8e0184054844d00c60b841524015800a0d0c09f803b2d0604bc00b801500e6151a00ac343027e00ecb41838b025e096c0e3834105ae0054a1c898523da009c002817f03020c9401e8395006a073c0be80170a92216424a83bb08c2042c1fc841b053204cc1538910807b00ec0978343027e5a0c00b92b30b9e0d0432b8015000a0e8407385470a1a553a01dd2b30b8a16f41a082d7068647b4356803b030a56fc10a812900fa076a01dd2b318ca0b7c10a401183060042013c005004e2fcc509836715c1009e013806b0001009e1ac83430482001401d803d0386009c03f403da8060d0c1209661103500eea018343285e09041c6809b071a00f440d403181ee1ad2016c00d17f900a60538ad4804b1c5c3f887b3142a061c04f8aea80332f2412e800300322d945a585d7026e4db40268b54803309742eb80190a3a14140af9213003a0d2c543800d17ee00949b64019981e01dc014825d0bae0d2c543800d172e00641d4402984ba175c35c80198fe21e9c46f401180320042012c65d0435008e0e18000804303dc359401980ba008c75081a11f91005e0478024802301a404a4009801201ac16796a9047600c40bb803f10550026002801100d601c4036824b17fa14a400492dd03fe05341ac85010092179c00c86c707fe1ffc3fe872b0f2a005c016802104ba03dc2d1827f17b607d456e402187fe2ff429486c70ffa1e5401680170e7e008410f82250076083a010c06717fa14a436387fd0ef61ffc39585a304fa09fc045804b04160104a938021005206fc204402d941e00b44e440178ffa1e5400b80290172283c016c08b13322772014cb8f0ffa1e545c0939b0fa6084c070401783ca2722004c06d00222ff4294806b005a01c4aa1823b00aa02fc01880010652092c0b782890a8e20cc0f680652262455479980751f46067413a80c922f2002400b401180d60edc01485470d5a08ec02a8071017e00c4058800103da0194008804302f6190c3258015026218cc1ca8bff05d1004606b801080eb4e3c034837d012900a61db845f076e08ec035805500e202fc0188001065249bc2a381ed00d218cc3028065012a05ec1e3803f00520a94233406d80da08ca038c00f00e101be28081ff021101b60358a8b17d201b40848a8b17d22b8403782d280e3009c1b787b480df1b8c9ed8bd680db)) (q (ReplayFast.packedGroup 3 0x560088be90cba001c5e086ab000202cc08c8ae10cda27c42868983001e0054545805b27a205740b18bd7052a4f6c01587e925fe284a00ac34b062646041be915c800f00445e680b300221414570803717ad000e00480b3002e057c001800b003202942828145002a0074045834b001a25044e4860706e60ab4003946c8033175c0af8019005a19745b593b2802f000c059800b15a6005c53f800d0116061c00c4017976e2b4c1ae834b0e72006c50340038166002c001801701161434b258021003e09ec134800d005e008c36a802515ba296425c834b230d00961ae81252031008e29191cd205a12e40928adc8043) (q (ReplayFast.packedGroup 2 0x61c33f808b001a087c1898231005202b2000c0090006070c0088015045614045f4865d000e2f0400080b302322b8433f89f11306003c54585b106261f6c34a400f801e19fc219865d00221aac009805b2a5e04749e8815d02c612cc5eb847d052a176c1d1802b14261f143a98751264a1e542bd82350d2d) (ReplayFast.packedGroup 0 0x440008233001600440008233000a02cc112824f04ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34538 : (runProg 6 (evenMask 217) (s34538,get4 s34538 0) p34538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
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
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h38 h52 h64 h78 h91 h94 h96 h102 h103 h112 h114 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34538 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,Z7242,(R u1 Z4 1)⟩,⟨(R Z967 u91 91),(R (R (R Z5247 u38 38) u102 102) u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1995,(R (R Z5719 u103 103) u114 114),Z1995,Z1995⟩,⟨(R u117 Z2836 117),Z6634,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4354 u91 91),Z7412,(R u68 Z170 68)⟩,⟨Z1158,(R (R (R Z5356 u38 38) u102 102) u112 112),Z1158,Z1158⟩,⟨Z2189,Z5837,Z2189,Z2189⟩,⟨(R u57 Z3010 57),(R Z6876 u52 52),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4638 u124 124),(R Z7527 u94 94),(R u65 Z428 65)⟩,⟨Z1346,(R (R Z5482 u91 91) u114 114),Z1346,Z1346⟩,⟨Z2348,Z6158,Z2348,Z2348⟩,⟨Z3413,Z6989,Z3413,Z3413⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z5136 u38 38) u102 102),(R Z7737 u94 94),(R u78 Z693 78)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R (R Z5653 u38 38) u102 102) u103 103),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2635 u52 52),(R Z6394 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3718,Z7122,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4174,(R Z7263 u52 52),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R Z5266 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2081 u103 103) u112 112),Z5753,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u128 Z2905 128),Z6678,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4472 u38 38) u102 102) u103 103),Z7439,(R u65 Z218 65)⟩,⟨Z1186,(R Z5383 u112 112),Z1186,Z1186⟩,⟨Z2232,(R Z5872 u124 124),Z2232,Z2232⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6908,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z493,(R Z4692 u114 114),Z7602,Z493⟩,⟨(R u96 Z1431 96),(R Z5505 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2407,Z6218,Z2407,Z2407⟩,⟨Z3495,(R Z7014 u52 52),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z714 15),Z5163,Z7784,(R u15 Z714 15)⟩,⟨Z1706,(R (R (R Z5669 u38 38) u102 102) u124 124),Z1706,Z1706⟩,⟨(R u53 Z2724 53),Z6470,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3763,(R Z7165 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4230 u114 114),(R Z7297 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5297 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2128 121),(R Z5778 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2933 121),Z6752,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R (R Z4504 u38 38) u102 102) u124 124),(R Z7466 u52 52),(R (R Z333 u79 79) u103 103)⟩,⟨Z1231,(R (R (R Z5419 u38 38) u91 91) u102 102),Z1231,Z1231⟩,⟨Z2259,Z6010,Z2259,Z2259⟩,⟨(R Z3232 u64 64),Z6926,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5076 u38 38) u102 102),(R Z7649 u94 94),(R u4 Z563 4)⟩,⟨(R Z1496 u94 94),(R Z5533 u103 103),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6278,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3577,Z7044,Z3577,Z3577⟩⟩,⟨⟨(R u15 Z767 15),(R Z5191 u124 124),(R Z7821 u52 52),(R u15 Z767 15)⟩,⟨Z1805,(R (R Z5686 u38 38) u102 102),Z1805,Z1805⟩,⟨(R u117 Z2743 117),(R Z6526 u52 52),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3827,Z7189,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4298,(R Z7351 u52 52),(R u4 Z153 4)⟩,⟨Z1118,(R (R Z5320 u91 91) u112 112),Z1118,Z1118⟩,⟨Z2167,(R Z5806 u114 114),Z2167,Z2167⟩,⟨(R u57 Z2949 57),Z6803,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4559,Z7492,(R u68 Z371 68)⟩,⟨Z1300,(R (R (R Z5453 u38 38) u91 91) u102 102),Z1300,Z1300⟩,⟨Z2316,Z6090,Z2316,Z2316⟩,⟨Z3321,Z6953,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5099 u91 91) u124 124),Z7699,(R u78 Z631 78)⟩,⟨(R u15 Z1567 15),(R Z5559 u112 112),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2477 u64 64),Z6334,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3613,Z7077,Z3613,Z3613⟩⟩,⟨⟨Z888,(R Z5214 u91 91),Z888,Z888⟩,⟨(R u68 Z1859 68),(R (R (R Z5702 u38 38) u102 102) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2783 117),Z6580,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3862,(R Z7217 u94 94),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4130 u91 91),(R Z7246 u52 52),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R (R (R Z5251 u38 38) u102 102) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2035,(R (R Z5725 u103 103) u112 112),Z2035,Z2035⟩,⟨Z2859,(R Z6646 u52 52),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z174 68),(R Z4366 u91 91),Z7420,(R u68 Z174 68)⟩,⟨Z1165,(R (R Z5361 u38 38) u102 102),Z1165,Z1165⟩,⟨Z2207,(R (R Z5842 u112 112) u114 114),Z2207,Z2207⟩,⟨(R u57 Z3014 57),Z6886,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z440,(R (R Z4652 u112 112) u114 114),Z7540,Z440⟩,⟨Z1363,(R (R Z5489 u91 91) u112 112),Z1363,Z1363⟩,⟨Z2360,Z6174,Z2360,Z2360⟩,⟨Z3420,(R Z6997 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5146 u103 103),(R Z7755 u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R (R (R Z5657 u38 38) u102 102) u103 103) u114 114),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2660,Z6414,Z2660,Z2660⟩,⟨Z3733,(R Z7128 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4183,(R Z7276 u52 52),(R u65 Z29 65)⟩,⟨Z1018,Z5273,Z1018,Z1018⟩,⟨(R u57 Z2089 57),(R Z5758 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2917 57),Z6692,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4476 u38 38) u102 102),(R Z7447 u94 94),(R Z249 u14 14)⟩,⟨(R Z1207 u32 32),(R Z5391 u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2237,Z5962,Z2237,Z2237⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6912,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4718,Z7620,(R (R Z540 u79 79) u91 91)⟩,⟨Z1450,(R (R (R Z5521 u38 38) u102 102) u103 103),Z1450,Z1450⟩,⟨(R u15 Z2411 15),(R Z6226 u52 52),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3538,Z7023,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z718 15),(R Z5169 u124 124),(R Z7789 u52 52),(R u15 Z718 15)⟩,⟨(R Z1735 u38 38),(R (R (R Z5673 u38 38) u102 102) u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u53 Z2728 53),Z6484,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3780,Z7173,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4256 u91 91),Z7304,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,Z5305,Z1070,Z1070⟩,⟨Z2141,(R Z5787 u124 124),Z2141,Z2141⟩,⟨(R u121 Z2937 121),(R Z6762 u52 52),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4512 u38 38) u102 102),(R Z7472 u52 52),(R u4 Z340 4)⟩,⟨(R u57 Z1248 57),(R Z5429 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2272,(R Z6022 u52 52),Z2272,Z2272⟩,⟨Z3237,(R Z6930 u52 52),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z577 68),Z5080,(R Z7658 u52 52),(R u68 Z577 68)⟩,⟨Z1505,(R Z5538 u103 103),Z1505,Z1505⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z6286 u52 52),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3585,(R Z7051 u52 52),Z3585,Z3585⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5196 u38 38) u102 102),(R Z7830 u52 52),(R u1 Z814 1)⟩,⟨Z1818,(R (R (R (R Z5690 u38 38) u102 102) u112 112) u124 124),Z1818,Z1818⟩,⟨(R u117 Z2748 117),(R Z6538 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3831,Z7193,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4310,Z7365,(R u4 Z157 4)⟩,⟨Z1125,(R Z5326 u91 91),Z1125,Z1125⟩,⟨Z2175,(R (R Z5817 u112 112) u114 114),Z2175,Z2175⟩,⟨(R u57 Z2953 57),Z6818,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4574,Z7503,(R u68 Z379 68)⟩,⟨Z1311,(R (R (R Z5458 u91 91) u103 103) u114 114),Z1311,Z1311⟩,⟨Z2321,Z6114,Z2321,Z2321⟩,⟨Z3351,Z6967,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z635 78),(R Z5104 u103 103),Z7707,(R u78 Z635 78)⟩,⟨Z1571,(R (R Z5566 u112 112) u114 114),Z1571,Z1571⟩,⟨Z2507,(R Z6342 u52 52),Z2507,Z2507⟩,⟨Z3637,Z7086,Z3637,Z3637⟩⟩,⟨⟨Z911,(R (R Z5219 u91 91) u124 124),Z911,Z911⟩,⟨(R u68 Z1864 68),(R (R (R Z5706 u38 38) u102 102) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2807 53),Z6586,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3873,Z7223,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4143 u38 38) u102 102),(R Z7251 u94 94),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R (R Z5256 u38 38) u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2047,(R Z5730 u103 103),Z2047,Z2047⟩,⟨(R u128 Z2893 128),Z6660,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4380 u103 103),Z7425,(R u1 Z186 1)⟩,⟨Z1174,Z5373,Z1174,Z1174⟩,⟨Z2215,(R Z5848 u112 112),Z2215,Z2215⟩,⟨(R u121 Z3039 121),Z6898,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4662 u112 112) u124 124),(R Z7576 u52 52),(R Z466 u14 14)⟩,⟨Z1396,(R (R Z5494 u91 91) u114 114),Z1396,Z1396⟩,⟨(R u78 Z2393 78),(R Z6194 u94 94),(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3467,Z7003,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z706 15),(R Z5150 u112 112),(R Z7760 u94 94),(R u15 Z706 15)⟩,⟨(R u1 Z1663 1),(R (R (R Z5661 u38 38) u102 102) u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2713 u114 114) u124 124),Z6429,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3739,Z7139,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4196 u91 91),Z7283,(R u65 Z33 65)⟩,⟨(R u53 Z1036 53),(R Z5285 u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u121 Z2112 121),(R Z5765 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2922 57),Z6716,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z262 78),(R (R (R Z4486 u38 38) u102 102) u112 112),(R (R Z7451 u52 52) u94 94),(R u78 Z262 78)⟩,⟨(R u96 Z1213 96),(R Z5399 u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2241,Z5978,Z2241,Z2241⟩,⟨Z3178,Z6917,Z3178,Z3178⟩⟩,⟨⟨Z546,Z4730,Z7627,Z546⟩,⟨Z1471,(R (R (R Z5525 u38 38) u102 102) u112 112),Z1471,Z1471⟩,⟨Z2415,Z6250,Z2415,Z2415⟩,⟨Z3548,(R Z7029 u52 52),Z3548,Z3548⟩⟩,⟨⟨(R u15 Z722 15),(R Z5174 u112 112),Z7797,(R u15 Z722 15)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R (R Z5677 u38 38) u102 102) u124 124),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u53 Z2735 53),Z6501,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3787,Z7179,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4270 u103 103),(R Z7330 u52 52),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1090,(R Z5310 u124 124),Z1090,Z1090⟩,⟨Z2154,Z5792,Z2154,Z2154⟩,⟨(R u121 Z2941 121),Z6782,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4532 u103 103) u114 114),(R Z7477 u52 52),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5445 u38 38) u91 91) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6050,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u128 Z3245 128),(R Z6936 u94 94),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u68 Z586 68),Z5084,Z7679,(R u68 Z586 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5544 u112 112),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2459,Z6306,Z2459,Z2459⟩,⟨Z3593,(R Z7066 u52 52),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z849 65),(R Z5201 u112 112),Z7837,(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),(R (R (R Z5694 u38 38) u102 102) u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),(R Z6553 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3839,Z7198,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4322 u38 38) u91 91) u102 102),(R Z7386 u52 52),(R u68 Z162 68)⟩,⟨Z1129,(R Z5333 u112 112),Z1129,Z1129⟩,⟨Z2179,(R Z5822 u112 112),Z2179,Z2179⟩,⟨(R u121 Z2978 121),(R Z6827 u52 52),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4590,Z7513,(R u1 Z392 1)⟩,⟨Z1329,(R (R Z5463 u91 91) u103 103),Z1329,Z1329⟩,⟨Z2330,(R Z6130 u94 94),Z2330,Z2330⟩,⟨Z3357,Z6976,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5127 u38 38) u102 102) u103 103),(R Z7721 u52 52),(R u78 Z679 78)⟩,⟨(R u96 Z1583 96),(R Z5571 u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6362 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3684,(R Z7093 u52 52),Z3684,Z3684⟩⟩,⟨⟨(R Z916 u114 114),(R Z5224 u103 103),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u53 Z1888 53),(R (R Z5710 u103 103) u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2817 53),Z6602,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3877,(R Z7228 u94 94),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4158,Z7259,(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R (R Z5261 u103 103) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R Z5737 u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u128 Z2900 128),Z6673,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u65 Z208 65),Z4406,(R Z7432 u52 52),(R u65 Z208 65)⟩,⟨Z1179,(R Z5379 u124 124),Z1179,Z1179⟩,⟨Z2222,(R (R Z5861 u114 114) u124 124),Z2222,Z2222⟩,⟨(R Z3076 u52 52),Z6904,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4675 u114 114),(R Z7593 u94 94),(R u78 Z478 78)⟩,⟨Z1409,(R (R Z5498 u91 91) u114 114),Z1409,Z1409⟩,⟨Z2403,Z6210,Z2403,Z2403⟩,⟨Z3488,(R Z7007 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z710 15),Z5156,Z7770,(R u15 Z710 15)⟩,⟨(R u65 Z1694 65),(R (R (R Z5665 u38 38) u102 102) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2717 u124 124),Z6450,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3759,Z7155,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4212 u103 103),(R Z7288 u52 52),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),Z5291,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2121 121),(R Z5770 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2929 57),(R Z6729 u52 52),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z301 15),(R (R (R Z4492 u38 38) u102 102) u114 114),Z7458,(R u15 Z301 15)⟩,⟨(R u96 Z1222 96),(R Z5407 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2248,Z5994,Z2248,Z2248⟩,⟨(R Z3182 u64 64),(R Z6922 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z5066 u112 112),(R Z7641 u52 52),(R u4 Z555 4)⟩,⟨Z1485,(R (R (R Z5529 u38 38) u102 102) u124 124),Z1485,Z1485⟩,⟨(R u15 Z2419 15),Z6262,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3568,Z7037,Z3568,Z3568⟩⟩,⟨⟨(R u15 Z729 15),(R Z5182 u114 114),(R Z7806 u52 52),(R u15 Z729 15)⟩,⟨Z1787,(R (R (R Z5681 u38 38) u102 102) u114 114),Z1787,Z1787⟩,⟨(R u117 Z2739 117),Z6514,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3806,Z7183,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4286 u112 112),Z7338,(R u4 Z144 4)⟩,⟨Z1105,(R (R (R Z5315 u38 38) u91 91) u102 102),Z1105,Z1105⟩,⟨Z2162,(R Z5797 u112 112),Z2162,Z2162⟩,⟨(R u121 Z2945 121),Z6795,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4544 u103 103) u124 124),Z7483,(R u68 Z361 68)⟩,⟨(R Z1282 u91 91),(R (R (R Z5449 u38 38) u91 91) u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2299,Z6074,Z2299,Z2299⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6941,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z5088 u91 91),(R Z7688 u94 94),(R u68 Z592 68)⟩,⟨Z1553,Z5551,Z1553,Z1553⟩,⟨Z2467,Z6322,Z2467,Z2467⟩,⟨Z3599,Z7071,Z3599,Z3599⟩⟩,⟨⟨Z864,Z5207,(R Z7844 u52 52),Z864⟩,⟨(R u68 Z1851 68),(R (R Z5698 u38 38) u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2757 53),(R Z6560 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3858,(R Z7205 u94 94),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4330 u91 91),Z7400,(R u68 Z166 68)⟩,⟨Z1146,(R (R (R Z5352 u38 38) u102 102) u103 103),Z1146,Z1146⟩,⟨Z2185,(R Z5827 u114 114),Z2185,Z2185⟩,⟨(R u57 Z3000 57),(R Z6845 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4622 u112 112),(R Z7520 u52 52),(R u65 Z418 65)⟩,⟨Z1338,(R Z5477 u91 91),Z1338,Z1338⟩,⟨Z2344,Z6146,Z2344,Z2344⟩,⟨Z3376,(R Z6980 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z685 78),(R (R (R Z5131 u38 38) u102 102) u112 112),Z7727,(R u78 Z685 78)⟩,⟨(R u96 Z1637 96),Z5582,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2582 u52 52),Z6382,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3708,Z7112,Z3708,Z3708⟩⟩,⟨⟨Z950,Z5231,Z950,Z950⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5715 u103 103),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2821 53),Z6618,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3881,Z7235,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3886,Z7243,(R u1 Z8 1)⟩,⟨(R Z968 u91 91),(R (R Z5248 u38 38) u102 102),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2001,(R Z5721 u103 103),Z2001,Z2001⟩,⟨(R u117 Z2843 117),Z6638,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4358 u91 91) u124 124),Z7414,(R u68 Z171 68)⟩,⟨Z1160,(R (R (R Z5357 u38 38) u102 102) u114 114),Z1160,Z1160⟩,⟨Z2194,(R (R Z5838 u112 112) u114 114),Z2194,Z2194⟩,⟨(R u57 Z3011 57),Z6878,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4644,(R Z7528 u94 94),(R u65 Z430 65)⟩,⟨Z1347,(R (R Z5485 u91 91) u124 124),Z1347,Z1347⟩,⟨Z2349,Z6160,Z2349,Z2349⟩,⟨Z3415,(R Z6990 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5137 u38 38) u102 102),(R Z7738 u94 94),(R u78 Z696 78)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R (R Z5654 u38 38) u102 102) u103 103),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2639,Z6402,Z2639,Z2639⟩,⟨Z3719,Z7123,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4175,Z7269,(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R Z5267 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z5754 u112 112),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z2908,Z6680,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4473 u38 38) u102 102),Z7441,(R u65 Z219 65)⟩,⟨Z1189,(R Z5387 u124 124),Z1189,Z1189⟩,⟨Z2233,Z5923,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6909,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z503,Z4696,(R Z7603 u52 52),Z503⟩,⟨(R u96 Z1432 96),(R (R Z5506 u91 91) u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u15 Z2408 15),Z6220,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3498,Z7017,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z715 15),Z5164,(R Z7785 u52 52),(R u15 Z715 15)⟩,⟨Z1712,(R (R Z5670 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u53 Z2725 53),Z6474,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3775,Z7167,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4242 u124 124),Z7298,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5300 u114 114) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2136,(R Z5783 u124 124),Z2136,Z2136⟩,⟨(R u121 Z2934 121),(R Z6754 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z334,(R (R Z4506 u38 38) u102 102),Z7468,Z334⟩,⟨Z1235,(R (R Z5420 u91 91) u103 103),Z1235,Z1235⟩,⟨Z2261,Z6014,Z2261,Z2261⟩,⟨(R Z3233 u64 64),Z6927,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z5077 u103 103),(R (R Z7650 u52 52) u94 94),(R u4 Z564 4)⟩,⟨(R Z1497 u94 94),(R Z5534 u103 103),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6280,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3581,Z7047,Z3581,Z3581⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5192,Z7824,(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1813 u103 103),(R (R (R (R Z5687 u38 38) u102 102) u112 112) u114 114),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2744 117),(R Z6533 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3828,Z7190,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4302 u124 124),(R Z7356 u94 94),(R u4 Z154 4)⟩,⟨Z1121,(R Z5323 u91 91),Z1121,Z1121⟩,⟨Z2169,(R Z5811 u124 124),Z2169,Z2169⟩,⟨(R u57 Z2950 57),Z6806,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4562 u112 112),(R Z7499 u52 52),(R u68 Z372 68)⟩,⟨Z1302,(R (R Z5454 u91 91) u103 103),Z1302,Z1302⟩,⟨Z2318,Z6092,Z2318,Z2318⟩,⟨Z3331,(R Z6957 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z632 78),(R Z5100 u91 91),Z7701,(R u78 Z632 78)⟩,⟨Z1568,(R Z5560 u114 114),Z1568,Z1568⟩,⟨(R Z2478 u64 64),Z6336,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3620,Z7079,Z3620,Z3620⟩⟩,⟨⟨Z891,(R (R Z5215 u91 91) u112 112),Z891,Z891⟩,⟨(R u68 Z1860 68),(R (R Z5703 u38 38) u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2788 117),Z6581,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3863,Z7218,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4132 u91 91),(R Z7248 u94 94),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R (R (R Z5252 u38 38) u102 102) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2036,(R (R Z5726 u103 103) u114 114),Z2036,Z2036⟩,⟨Z2875,Z6654,Z2875,Z2875⟩⟩,⟨⟨Z175,(R Z4368 u91 91),(R Z7421 u52 52),Z175⟩,⟨Z1167,(R (R Z5362 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2210,(R Z5843 u112 112),Z2210,Z2210⟩,⟨(R u57 Z3015 57),Z6889,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4656 u112 112),(R Z7555 u52 52),(R Z461 u14 14)⟩,⟨Z1364,(R (R Z5490 u91 91) u112 112),Z1364,Z1364⟩,⟨Z2380,Z6182,Z2380,Z2380⟩,⟨Z3422,(R Z6998 u94 94),Z3422,Z3422⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5147 u103 103),(R Z7756 u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R Z5658 u38 38) u102 102) u103 103),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2661,Z6418,Z2661,Z2661⟩,⟨Z3735,(R Z7131 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4186,Z7278,(R u65 Z30 65)⟩,⟨Z1023,Z5275,Z1023,Z1023⟩,⟨(R u57 Z2095 57),Z5760,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),(R Z6694 u52 52),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z4480 u38 38) u102 102),(R Z7448 u94 94),(R (R Z250 u14 14) u38 38)⟩,⟨(R Z1208 u32 32),Z5396,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2238,Z5966,Z2238,Z2238⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6913,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4720,(R Z7621 u52 52),(R Z543 u91 91)⟩,⟨Z1464,(R (R Z5522 u38 38) u102 102),Z1464,Z1464⟩,⟨Z2412,Z6234,Z2412,Z2412⟩,⟨Z3540,Z7024,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z719 15),Z5170,Z7791,(R u15 Z719 15)⟩,⟨Z1740,(R (R (R Z5674 u38 38) u102 102) u114 114),Z1740,Z1740⟩,⟨(R u53 Z2729 53),(R Z6486 u52 52),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3782,Z7176,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4258,(R Z7305 u52 52),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,Z5306,Z1076,Z1076⟩,⟨Z2147,Z5788,Z2147,Z2147⟩,⟨(R u121 Z2938 121),Z6767,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4520 u103 103),Z7474,(R u4 Z341 4)⟩,⟨(R u57 Z1250 57),(R Z5430 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2289 u112 112) u124 124),Z6034,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R u128 Z3242 128),Z6933,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z5081 u112 112),Z7673,(R u68 Z580 68)⟩,⟨Z1507,(R (R Z5539 u103 103) u124 124),Z1507,Z1507⟩,⟨Z2455,Z6294,Z2455,Z2455⟩,⟨Z3586,Z7053,Z3586,Z3586⟩⟩,⟨⟨(R u65 Z840 65),(R Z5197 u103 103),Z7833,(R u65 Z840 65)⟩,⟨(R u4 Z1822 4),(R (R (R Z5691 u38 38) u102 102) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2749 117),(R Z6542 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3833,Z7194,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4311,Z7367,(R u4 Z158 4)⟩,⟨(R Z1126 u94 94),(R (R Z5328 u38 38) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2176,(R Z5818 u112 112),Z2176,Z2176⟩,⟨(R u57 Z2954 57),Z6820,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z384,(R Z4578 u124 124),Z7509,Z384⟩,⟨Z1313,(R (R Z5459 u91 91) u103 103),Z1313,Z1313⟩,⟨Z2322,Z6118,Z2322,Z2322⟩,⟨Z3352,Z6968,Z3352,Z3352⟩⟩,⟨⟨Z644,(R Z5108 u112 112),Z7708,Z644⟩,⟨(R u15 Z1572 15),(R Z5567 u112 112),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6350,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3641,Z7089,Z3641,Z3641⟩⟩,⟨⟨(R Z913 u114 114),(R Z5220 u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1865,(R (R Z5707 u38 38) u102 102),Z1865,Z1865⟩,⟨(R u53 Z2808 53),Z6590,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3874,Z7224,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4144 u38 38) u102 102),(R Z7252 u94 94),(R u1 Z16 1)⟩,⟨(R u4 Z987 4),(R (R Z5257 u38 38) u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2050,(R Z5731 u103 103),Z2050,Z2050⟩,⟨(R u128 Z2894 128),Z6662,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u65 Z202 65),Z4382,Z7426,(R u65 Z202 65)⟩,⟨Z1176,(R Z5375 u112 112),Z1176,Z1176⟩,⟨Z2216,(R Z5849 u112 112),Z2216,Z2216⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z6899 u52 52),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4668 u112 112),Z7582,(R u78 Z472 78)⟩,⟨Z1398,(R (R Z5495 u91 91) u114 114),Z1398,Z1398⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6196 u94 94),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3470,Z7004,Z3470,Z3470⟩⟩,⟨⟨(R u15 Z707 15),Z5153,(R (R Z7761 u52 52) u94 94),(R u15 Z707 15)⟩,⟨(R u1 Z1668 1),(R (R (R Z5662 u38 38) u102 102) u103 103),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6434,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3741,Z7142,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4198,Z7284,(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),Z5288,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2115 121),Z5766,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2926 57),Z6719,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z268 78),(R (R (R Z4487 u38 38) u102 102) u112 112),Z7455,(R u78 Z268 78)⟩,⟨(R u96 Z1216 96),(R Z5401 u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2242,Z5982,Z2242,Z2242⟩,⟨(R Z3179 u64 64),Z6919,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z5058 u91 91),(R Z7628 u52 52),(R u4 Z548 4)⟩,⟨Z1472,(R (R (R Z5526 u38 38) u102 102) u114 114),Z1472,Z1472⟩,⟨(R u15 Z2416 15),(R Z6254 u94 94),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3550,Z7031,Z3550,Z3550⟩⟩,⟨⟨(R u15 Z723 15),(R Z5176 u112 112),Z7800,(R u15 Z723 15)⟩,⟨(R (R Z1764 u102 102) u114 114),(R (R Z5678 u38 38) u102 102),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u53 Z2736 53),Z6502,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3789,Z7180,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4274,Z7332,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,(R Z5311 u124 124),Z1093,Z1093⟩,⟨Z2157,(R Z5793 u124 124),Z2157,Z2157⟩,⟨(R u121 Z2942 121),Z6787,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4536 u103 103),Z7479,(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5446 u38 38) u91 91) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6054,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R u128 Z3246 128),Z6937,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u68 Z587 68),(R Z5085 u124 124),(R Z7680 u52 52),(R u68 Z587 68)⟩,⟨(R (R Z1523 u14 14) u32 32),Z5547,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2461,(R Z6310 u94 94),Z2461,Z2461⟩,⟨Z3594,Z7068,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z851 65),Z5204,(R Z7838 u52 52),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),(R (R (R (R Z5695 u38 38) u102 102) u114 114) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,(R Z6554 u94 94),Z2753,Z2753⟩,⟨Z3840,Z7199,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4324 u38 38) u91 91) u102 102),Z7392,(R u68 Z163 68)⟩,⟨Z1134,Z5336,Z1134,Z1134⟩,⟨Z2180,(R Z5823 u114 114),Z2180,Z2180⟩,⟨(R u121 Z2979 121),(R Z6837 u52 52),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4596 u112 112),Z7516,(R u1 Z395 1)⟩,⟨(R Z1335 u94 94),(R (R Z5466 u91 91) u112 112),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2334,Z6134,Z2334,Z2334⟩,⟨Z3359,Z6977,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5128 u38 38) u102 102),Z7723,(R u78 Z680 78)⟩,⟨(R u96 Z1588 96),(R Z5573 u114 114),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6370,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3691,Z7095,Z3691,Z3691⟩⟩,⟨⟨Z917,Z5227,Z917,Z917⟩,⟨(R u53 Z1891 53),(R Z5712 u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2818 53),Z6606,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3878,Z7229,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4162 u112 112),Z7260,(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R Z5263 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R Z5748 u103 103),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u128 Z2902 128),Z6674,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4410 u124 124),(R Z7434 u94 94),(R u65 Z212 65)⟩,⟨Z1180,Z5380,Z1180,Z1180⟩,⟨Z2224,Z5865,Z2224,Z2224⟩,⟨(R (R Z3077 u52 52) u64 64),Z6905,(R (R Z3077 u52 52) u64 64),(R (R Z3077 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4678 u114 114),(R (R Z7595 u52 52) u94 94),(R u78 Z479 78)⟩,⟨Z1410,(R (R Z5500 u91 91) u124 124),Z1410,Z1410⟩,⟨Z2404,Z6212,Z2404,Z2404⟩,⟨Z3489,Z7009,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z711 15),Z5157,Z7779,(R u15 Z711 15)⟩,⟨(R u65 Z1698 65),(R (R (R Z5666 u38 38) u102 102) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z6454 u94 94),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3760,Z7160,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4214,(R Z7290 u52 52),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5293 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2123 121),(R Z5772 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),Z6734,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4498 u38 38) u102 102),(R Z7459 u52 52),(R Z328 u79 79)⟩,⟨(R u96 Z1223 96),(R Z5409 u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2253,Z5998,Z2253,Z2253⟩,⟨Z3183,Z6923,Z3183,Z3183⟩⟩,⟨⟨(R u4 Z557 4),Z5072,(R Z7643 u94 94),(R u4 Z557 4)⟩,⟨Z1487,(R (R Z5530 u38 38) u102 102),Z1487,Z1487⟩,⟨(R u15 Z2420 15),Z6270,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3572,Z7038,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z731 15),Z5185,(R Z7810 u52 52),(R u15 Z731 15)⟩,⟨Z1793,(R (R Z5683 u38 38) u102 102),Z1793,Z1793⟩,⟨(R u117 Z2740 117),Z6518,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3809,Z7184,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4290 u114 114),(R Z7341 u52 52),(R u4 Z145 4)⟩,⟨Z1108,(R (R Z5316 u91 91) u103 103),Z1108,Z1108⟩,⟨Z2163,(R Z5798 u112 112),Z2163,Z2163⟩,⟨Z2946,Z6797,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z365 68),(R Z4548 u103 103),(R Z7484 u52 52),(R u68 Z365 68)⟩,⟨Z1288,(R (R (R Z5450 u38 38) u91 91) u102 102),Z1288,Z1288⟩,⟨Z2300,Z6078,Z2300,Z2300⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6942,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z595,(R (R (R Z5090 u38 38) u91 91) u102 102),(R Z7691 u94 94),Z595⟩,⟨Z1564,(R Z5552 u112 112),Z1564,Z1564⟩,⟨Z2469,Z6326,Z2469,Z2469⟩,⟨Z3601,(R Z7072 u94 94),Z3601,Z3601⟩⟩,⟨⟨Z879,(R Z5208 u91 91),(R Z7846 u52 52),Z879⟩,⟨(R u68 Z1853 68),(R (R (R Z5699 u38 38) u102 102) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2758 53),(R (R Z6562 u52 52) u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3859,Z7209,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4342 u91 91) u112 112),(R Z7401 u94 94),(R u68 Z167 68)⟩,⟨Z1151,(R (R Z5353 u38 38) u102 102),Z1151,Z1151⟩,⟨Z2186,(R Z5829 u124 124),Z2186,Z2186⟩,⟨(R u57 Z3001 57),(R (R Z6846 u52 52) u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4624 u112 112),(R Z7522 u94 94),(R u65 Z422 65)⟩,⟨(R Z1339 u94 94),(R (R Z5478 u91 91) u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2345,Z6148,Z2345,Z2345⟩,⟨Z3378,(R Z6982 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5132 u38 38) u102 102) u114 114),(R Z7728 u52 52),(R u78 Z687 78)⟩,⟨(R u96 Z1638 96),Z5583,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2585,Z6386,Z2585,Z2585⟩,⟨Z3710,(R Z7116 u52 52),Z3710,Z3710⟩⟩,⟨⟨Z956,(R Z5232 u124 124),Z956,Z956⟩,⟨Z1982,(R Z5716 u103 103),Z1982,Z1982⟩,⟨(R u53 Z2822 53),Z6620,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3882,(R Z7236 u52 52),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4126,Z7244,(R u1 Z9 1)⟩,⟨(R Z969 u91 91),(R (R Z5249 u38 38) u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2002,(R (R Z5722 u103 103) u124 124),Z2002,Z2002⟩,⟨(R u117 Z2845 117),Z6642,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4361 u91 91),Z7416,(R u68 Z172 68)⟩,⟨Z1161,(R (R Z5359 u38 38) u102 102),Z1161,Z1161⟩,⟨Z2196,(R (R Z5839 u112 112) u114 114),Z2196,Z2196⟩,⟨(R u57 Z3012 57),Z6884,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4646,(R (R Z7529 u52 52) u94 94),(R u65 Z431 65)⟩,⟨Z1349,(R Z5487 u91 91),Z1349,Z1349⟩,⟨Z2351,(R Z6162 u52 52),Z2351,Z2351⟩,⟨Z3417,(R Z6992 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5138 u103 103),(R (R Z7739 u52 52) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 Z1649 96),(R (R (R Z5655 u38 38) u102 102) u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2649,Z6406,Z2649,Z2649⟩,⟨Z3722,Z7124,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4178 u124 124),Z7272,(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),Z5269,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2083,(R Z5755 u114 114),Z2083,Z2083⟩,⟨(R u57 Z2914 57),(R Z6682 u52 52),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z225,(R (R Z4474 u38 38) u102 102),(R Z7442 u52 52),Z225⟩,⟨Z1195,Z5389,Z1195,Z1195⟩,⟨Z2234,Z5954,Z2234,Z2234⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6910,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4706,Z7609,(R u15 Z512 15)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5507 u91 91) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2409,Z6222,Z2409,Z2409⟩,⟨Z3531,Z7018,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z716 15),(R Z5165 u112 112),Z7787,(R u15 Z716 15)⟩,⟨Z1726,(R (R Z5671 u38 38) u102 102),Z1726,Z1726⟩,⟨(R u53 Z2726 53),Z6478,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3776,(R Z7168 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z88,Z4250,Z7299,Z88⟩,⟨(R u117 Z1067 117),(R Z5302 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2138,Z5784,Z2138,Z2138⟩,⟨(R u121 Z2935 121),Z6755,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4508 u38 38) u102 102),Z7469,(R u4 Z335 4)⟩,⟨(R u57 Z1239 57),(R (R Z5424 u91 91) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2264,Z6018,Z2264,Z2264⟩,⟨(R Z3234 u64 64),Z6928,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z5078,Z7654,(R u4 Z566 4)⟩,⟨(R Z1498 u94 94),(R (R Z5535 u103 103) u112 112),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6282,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3582,Z7048,Z3582,Z3582⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5193 u91 91),(R Z7825 u52 52),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1814 u103 103),(R (R (R Z5688 u38 38) u102 102) u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2745 117),(R Z6534 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3829,Z7191,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4307,(R Z7359 u94 94),(R u4 Z155 4)⟩,⟨(R Z1123 u94 94),(R (R Z5324 u91 91) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2173,Z5812,Z2173,Z2173⟩,⟨(R u57 Z2951 57),Z6815,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4563 u112 112),Z7501,(R u68 Z373 68)⟩,⟨Z1305,(R (R Z5456 u91 91) u103 103),Z1305,Z1305⟩,⟨Z2319,(R Z6094 u52 52),Z2319,Z2319⟩,⟨Z3337,Z6962,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z633 78),(R Z5101 u91 91),Z7702,(R u78 Z633 78)⟩,⟨(R u15 Z1569 15),(R Z5563 u124 124),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2479 u64 64),Z6338,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3633,(R Z7080 u52 52),Z3633,Z3633⟩⟩,⟨⟨Z895,(R (R Z5216 u91 91) u114 114),Z895,Z895⟩,⟨(R u68 Z1862 68),(R (R Z5704 u38 38) u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2805 u102 102) u114 114),Z6582,(R (R Z2805 u102 102) u114 114),(R (R Z2805 u102 102) u114 114)⟩,⟨Z3866,Z7220,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4134,(R Z7249 u94 94),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R (R Z5254 u38 38) u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2038,(R Z5728 u103 103),Z2038,Z2038⟩,⟨(R (R Z2880 u52 52) u64 64),Z6656,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4374 u38 38) u102 102),Z7423,(R u1 Z176 1)⟩,⟨Z1169,(R Z5364 u103 103),Z1169,Z1169⟩,⟨Z2212,(R Z5845 u112 112),Z2212,Z2212⟩,⟨(R u121 Z3036 121),Z6892,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4658 u112 112),(R Z7562 u52 52),(R Z462 u14 14)⟩,⟨Z1367,(R (R Z5492 u91 91) u112 112),Z1367,Z1367⟩,⟨(R u78 Z2381 78),Z6186,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3462,(R (R Z6999 u52 52) u94 94),Z3462,Z3462⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5148,(R (R Z7757 u52 52) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5659 u38 38) u102 102) u103 103),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2665,Z6422,Z2665,Z2665⟩,⟨Z3737,(R Z7133 u94 94),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4188,Z7280,(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R Z5278 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u57 Z2100 57),(R Z5761 u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2920 57),(R Z6702 u52 52),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R (R Z4482 u38 38) u102 102),(R Z7449 u94 94),(R (R Z253 u14 14) u38 38)⟩,⟨(R u96 Z1210 96),(R (R Z5397 u112 112) u114 114),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2239,Z5970,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6914,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4722 u124 124),Z7623,(R (R Z544 u79 79) u91 91)⟩,⟨Z1469,(R (R Z5523 u38 38) u102 102),Z1469,Z1469⟩,⟨Z2413,Z6238,Z2413,Z2413⟩,⟨Z3546,(R Z7025 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z720 15),Z5171,(R Z7792 u52 52),(R u15 Z720 15)⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z5675 u38 38) u102 102),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u53 Z2731 53),(R Z6494 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3784,Z7177,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4266 u38 38) u102 102),Z7320,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1087,Z5308,Z1087,Z1087⟩,⟨Z2149,(R Z5789 u112 112),Z2149,Z2149⟩,⟨(R u121 Z2939 121),Z6780,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4524 u103 103),Z7475,(R u4 Z345 4)⟩,⟨(R u57 Z1251 57),(R (R (R (R Z5443 u38 38) u91 91) u102 102) u103 103),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2290 u112 112),Z6038,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R u128 Z3243 128),Z6934,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z5082 u114 114),Z7675,(R u68 Z581 68)⟩,⟨Z1509,(R Z5540 u103 103),Z1509,Z1509⟩,⟨Z2456,Z6298,Z2456,Z2456⟩,⟨Z3589,Z7056,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z843 65),Z5198,Z7834,(R u65 Z843 65)⟩,⟨(R u4 Z1825 4),(R (R (R Z5692 u38 38) u102 102) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2750 117),(R Z6546 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3835,Z7196,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4312,(R Z7368 u52 52),(R u68 Z160 68)⟩,⟨(R Z1127 u94 94),(R Z5329 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2177,(R Z5819 u112 112),Z2177,Z2177⟩,⟨(R u57 Z2955 57),Z6823,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z387,Z4584,(R Z7510 u52 52),Z387⟩,⟨Z1316,(R (R Z5460 u91 91) u103 103),Z1316,Z1316⟩,⟨Z2323,Z6122,Z2323,Z2323⟩,⟨Z3353,(R Z6969 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z645,Z5111,Z7718,Z645⟩,⟨(R u15 Z1573 15),(R Z5568 u112 112),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6354,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3642,Z7090,Z3642,Z3642⟩⟩,⟨⟨(R Z914 u114 114),(R Z5221 u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1871,(R Z5708 u103 103),Z1871,Z1871⟩,⟨(R u53 Z2809 53),Z6592,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3875,(R Z7225 u52 52),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4146 u103 103),(R Z7254 u94 94),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R Z5258 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2052 u38 38),(R (R Z5734 u103 103) u112 112),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2898,Z6664,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z206 65),(R Z4394 u112 112),Z7428,(R u65 Z206 65)⟩,⟨Z1177,(R Z5376 u114 114),Z1177,Z1177⟩,⟨Z2220,(R (R Z5851 u112 112) u124 124),Z2220,Z2220⟩,⟨(R (R Z3074 u52 52) u64 64),Z6901,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4672 u112 112),Z7584,(R u78 Z473 78)⟩,⟨Z1403,(R (R (R Z5496 u91 91) u114 114) u124 124),Z1403,Z1403⟩,⟨Z2401,Z6202,Z2401,Z2401⟩,⟨Z3471,Z7005,Z3471,Z3471⟩⟩,⟨⟨(R u15 Z708 15),(R Z5154 u124 124),(R Z7763 u94 94),(R u15 Z708 15)⟩,⟨(R u65 Z1689 65),(R (R Z5663 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2715 u114 114),Z6440,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3756,(R Z7143 u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4206 u38 38) u102 102),(R Z7285 u52 52),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1039 53),(R Z5289 u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u121 Z2117 121),Z5767,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2927 57),Z6722,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z277 u102 102),(R (R (R Z4488 u38 38) u102 102) u112 112),Z7456,(R Z277 u102 102)⟩,⟨(R u96 Z1217 96),(R Z5402 u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2243,Z5986,Z2243,Z2243⟩,⟨(R Z3180 u64 64),Z6920,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z5059,(R Z7633 u94 94),(R u4 Z551 4)⟩,⟨Z1473,(R (R Z5527 u38 38) u102 102),Z1473,Z1473⟩,⟨(R u15 Z2417 15),(R Z6256 u94 94),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3563,(R Z7032 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z724 15),(R Z5177 u112 112),(R Z7801 u52 52),(R u15 Z724 15)⟩,⟨Z1765,(R (R Z5679 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u117 Z2737 117),Z6510,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3801,Z7181,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4275,Z7334,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,Z5312,Z1101,Z1101⟩,⟨Z2158,Z5795,Z2158,Z2158⟩,⟨(R u121 Z2943 121),Z6790,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4540 u103 103),Z7480,(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5447 u38 38) u91 91) u102 102) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z6062 u94 94),Z2295,Z2295⟩,⟨(R u128 Z3247 128),Z6938,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u68 Z589 68),Z5086,Z7682,(R u68 Z589 68)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5548 u124 124),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2463,Z6314,Z2463,Z2463⟩,⟨Z3595,Z7069,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z854 65),(R Z5205 u124 124),(R Z7840 u52 52),(R u65 Z854 65)⟩,⟨(R u4 Z1836 4),(R (R (R Z5696 u38 38) u102 102) u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2754 53),(R Z6556 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3841,(R Z7200 u52 52),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4326 u91 91) u103 103),(R Z7395 u52 52),(R u68 Z164 68)⟩,⟨Z1135,Z5338,Z1135,Z1135⟩,⟨Z2183,(R Z5824 u114 114),Z2183,Z2183⟩,⟨(R u121 Z2982 121),(R Z6839 u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4608,Z7517,(R u1 Z396 1)⟩,⟨(R Z1336 u94 94),(R Z5469 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2336,Z6138,Z2336,Z2336⟩,⟨Z3373,Z6978,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z5129 u38 38) u102 102),Z7724,(R u78 Z682 78)⟩,⟨Z1594,(R (R Z5574 u114 114) u124 124),Z1594,Z1594⟩,⟨Z2579,Z6374,Z2579,Z2579⟩,⟨Z3696,(R Z7105 u52 52),Z3696,Z3696⟩⟩,⟨⟨Z935,(R Z5228 u112 112),Z935,Z935⟩,⟨(R u117 Z1914 117),(R Z5713 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2819 53),Z6610,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3879,Z7232,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4166 u114 114),Z7261,(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R Z5264 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R Z5750 u103 103) u124 124),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u128 Z2903 128),Z6676,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u65 Z213 65),Z4418,Z7435,(R u65 Z213 65)⟩,⟨Z1181,Z5381,Z1181,Z1181⟩,⟨Z2225,(R Z5866 u124 124),Z2225,Z2225⟩,⟨(R (R Z3078 u52 52) u64 64),Z6906,(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4682 u114 114) u124 124),Z7599,(R u78 Z485 78)⟩,⟨(R Z1415 u32 32),(R Z5502 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u15 Z2405 15),Z6213,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3491,Z7010,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z712 15),(R Z5158 u112 112),Z7782,(R u15 Z712 15)⟩,⟨(R u65 Z1700 65),(R (R Z5667 u38 38) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2721 53),Z6462,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3761,(R Z7161 u52 52),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4226 u112 112),Z7295,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5294 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2125 121),(R Z5773 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2931 121),Z6740,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4500 u38 38) u102 102),Z7461,(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1226 96),Z5410,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2254,Z6002,Z2254,Z2254⟩,⟨(R Z3209 u94 94),Z6924,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u4 Z560 4),(R Z5073 u91 91),(R Z7646 u94 94),(R u4 Z560 4)⟩,⟨Z1490,(R (R Z5531 u38 38) u102 102),Z1490,Z1490⟩,⟨(R u15 Z2421 15),Z6272,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3574,Z7042,Z3574,Z3574⟩⟩,⟨⟨Z758,Z5186,Z7812,Z758⟩,⟨Z1794,(R (R (R Z5684 u38 38) u102 102) u124 124),Z1794,Z1794⟩,⟨(R u117 Z2741 117),Z6522,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3823,Z7185,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4291 u114 114),Z7347,(R u4 Z146 4)⟩,⟨Z1114,(R Z5317 u91 91),Z1114,Z1114⟩,⟨Z2164,(R Z5800 u112 112),Z2164,Z2164⟩,⟨(R u57 Z2947 57),Z6798,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4552 u103 103),(R Z7486 u52 52),(R u68 Z366 68)⟩,⟨Z1290,(R (R (R (R Z5451 u38 38) u91 91) u102 102) u124 124),Z1290,Z1290⟩,⟨Z2302,Z6082,Z2302,Z2302⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6943,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨Z599,(R Z5094 u91 91),(R Z7693 u94 94),Z599⟩,⟨(R u15 Z1565 15),Z5555,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2472,Z6328,Z2472,Z2472⟩,⟨Z3602,Z7073,Z3602,Z3602⟩⟩,⟨⟨Z882,(R (R (R Z5210 u38 38) u91 91) u102 102),(R Z7849 u52 52),Z882⟩,⟨(R u68 Z1854 68),(R (R Z5700 u38 38) u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2760 53),Z6570,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3860,Z7212,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4344 u91 91) u112 112),Z7405,(R u68 Z168 68)⟩,⟨Z1153,(R (R Z5354 u38 38) u102 102),Z1153,Z1153⟩,⟨Z2187,Z5833,Z2187,Z2187⟩,⟨(R u57 Z3002 57),(R Z6854 u52 52),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4634,(R Z7525 u94 94),(R u65 Z424 65)⟩,⟨(R Z1340 u94 94),(R Z5479 u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2346,Z6150,Z2346,Z2346⟩,⟨Z3380,Z6983,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5134 u38 38) u102 102),(R Z7730 u52 52),(R u78 Z689 78)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5585 u124 124),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2613,Z6390,Z2613,Z2613⟩,⟨Z3713,Z7119,Z3713,Z3713⟩⟩,⟨⟨(R Z964 u91 91),Z5233,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1984,(R Z5717 u103 103),Z1984,Z1984⟩,⟨(R u117 Z2833 117),(R Z6622 u52 52),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3883,(R Z7238 u94 94),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4127,Z7245,(R u1 Z10 1)⟩,⟨Z970,(R (R Z5250 u38 38) u102 102),Z970,Z970⟩,⟨Z2030,(R Z5724 u103 103),Z2030,Z2030⟩,⟨(R u117 Z2847 117),Z6644,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4363 u91 91),Z7417,(R u68 Z173 68)⟩,⟨Z1163,(R (R (R Z5360 u38 38) u102 102) u124 124),Z1163,Z1163⟩,⟨Z2198,(R (R Z5841 u112 112) u114 114),Z2198,Z2198⟩,⟨(R u57 Z3013 57),Z6885,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z436,(R (R Z4650 u112 112) u114 114),(R Z7537 u52 52),Z436⟩,⟨Z1358,(R (R (R Z5488 u91 91) u112 112) u114 114),Z1358,Z1358⟩,⟨Z2354,Z6170,Z2354,Z2354⟩,⟨Z3418,(R Z6995 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z5141 u103 103) u112 112),(R Z7754 u94 94),(R u78 Z700 78)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R (R (R Z5656 u38 38) u102 102) u103 103) u112 112),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2658,(R Z6410 u94 94),Z2658,Z2658⟩,⟨Z3729,(R Z7126 u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4179 u124 124),Z7275,(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R Z5270 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2086 57),Z5757,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2916 57),Z6690,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z228,(R (R Z4475 u38 38) u102 102),(R Z7444 u94 94),Z228⟩,⟨(R Z1203 u32 32),(R Z5390 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2236,Z5958,Z2236,Z2236⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6911,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z517,Z4708,(R Z7616 u52 52),Z517⟩,⟨Z1447,(R Z5508 u91 91),Z1447,Z1447⟩,⟨(R u15 Z2410 15),Z6224,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3536,Z7019,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z717 15),(R Z5166 u114 114),Z7788,(R u15 Z717 15)⟩,⟨(R Z1734 u38 38),(R (R Z5672 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u53 Z2727 53),Z6482,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3778,(R Z7170 u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4252,Z7303,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),Z5303,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2140,Z5785,Z2140,Z2140⟩,⟨(R u121 Z2936 121),Z6761,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4510 u38 38) u102 102),Z7471,(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),(R (R Z5428 u91 91) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2270,Z6020,Z2270,Z2270⟩,⟨(R Z3235 u64 64),Z6929,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z5079,Z7656,(R u68 Z574 68)⟩,⟨Z1499,(R (R Z5536 u103 103) u114 114),Z1499,Z1499⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6284,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3583,Z7050,Z3583,Z3583⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5194,Z7827,(R u96 (R u78 Z798 78) 96)⟩,⟨Z1815,(R (R (R Z5689 u38 38) u102 102) u112 112),Z1815,Z1815⟩,⟨(R u117 Z2747 117),(R Z6536 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3830,(R Z7192 u94 94),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4309,Z7364,(R u4 Z156 4)⟩,⟨(R Z1124 u94 94),(R Z5325 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2174,(R Z5815 u124 124),Z2174,Z2174⟩,⟨(R u57 Z2952 57),(R Z6816 u52 52),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4566 u114 114),(R Z7502 u94 94),(R u68 Z378 68)⟩,⟨Z1310,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1310,Z1310⟩,⟨Z2320,Z6110,Z2320,Z2320⟩,⟨Z3341,Z6964,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z5103 u38 38) u102 102),(R Z7703 u52 52),(R u78 Z634 78)⟩,⟨(R u15 Z1570 15),Z5564,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2480 u64 64),Z6340,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3635,Z7083,Z3635,Z3635⟩⟩,⟨⟨Z901,(R Z5217 u91 91),Z901,Z901⟩,⟨(R u68 Z1863 68),(R (R (R Z5705 u38 38) u102 102) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2806,Z6585,Z2806,Z2806⟩,⟨Z3868,Z7221,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4142 u38 38) u102 102),(R Z7250 u94 94),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R (R (R Z5255 u38 38) u102 102) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2040,(R (R Z5729 u103 103) u124 124),Z2040,Z2040⟩,⟨(R (R Z2881 u52 52) u64 64),Z6658,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4376 u38 38) u102 102),(R Z7424 u94 94),(R u1 Z180 1)⟩,⟨Z1172,(R Z5371 u103 103),Z1172,Z1172⟩,⟨Z2213,(R (R Z5847 u112 112) u124 124),Z2213,Z2213⟩,⟨(R u121 Z3037 121),Z6893,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z464,(R Z4660 u112 112),Z7574,Z464⟩,⟨Z1394,(R (R Z5493 u91 91) u112 112),Z1394,Z1394⟩,⟨(R u78 Z2384 78),Z6190,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3463,Z7002,Z3463,Z3463⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5149,(R Z7759 u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1659,(R (R (R (R Z5660 u38 38) u102 102) u103 103) u124 124),Z1659,Z1659⟩,⟨Z2699,Z6426,Z2699,Z2699⟩,⟨Z3738,(R (R Z7135 u52 52) u94 94),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4194 u91 91),(R Z7281 u52 52),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),Z5281,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2102 57),Z5764,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2921 57),(R Z6704 u52 52),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R Z4484 u38 38) u102 102),(R Z7450 u94 94),(R (R Z254 u14 14) u38 38)⟩,⟨Z1212,(R Z5398 u112 112),Z1212,Z1212⟩,⟨Z2240,Z5974,Z2240,Z2240⟩,⟨Z3158,(R Z6915 u52 52),Z3158,Z3158⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4726 u124 124),Z7624,(R (R Z545 u79 79) u91 91)⟩,⟨Z1470,(R (R Z5524 u38 38) u102 102),Z1470,Z1470⟩,⟨(R u15 Z2414 15),Z6242,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3547,Z7028,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z5172 u112 112) u114 114),(R Z7794 u52 52),(R u15 Z721 15)⟩,⟨(R Z1762 u114 114),(R (R Z5676 u38 38) u102 102),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2732 53),Z6498,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3786,(R Z7178 u94 94),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4268 u38 38) u102 102),Z7323,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,Z5309,Z1088,Z1088⟩,⟨Z2151,(R Z5790 u114 114),Z2151,Z2151⟩,⟨(R u121 Z2940 121),Z6781,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4528 u103 103) u112 112),Z7476,(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z5444 u38 38) u91 91) u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2291 u112 112) u124 124),Z6042,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨(R u128 Z3244 128),Z6935,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u68 Z583 68),Z5083,(R Z7676 u52 52),(R u68 Z583 68)⟩,⟨Z1518,(R Z5541 u103 103),Z1518,Z1518⟩,⟨Z2458,Z6302,Z2458,Z2458⟩,⟨Z3591,Z7062,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z845 65),Z5200,(R Z7835 u52 52),(R u65 Z845 65)⟩,⟨(R u4 Z1827 4),(R (R (R Z5693 u38 38) u102 102) u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2751 117),(R Z6550 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3837,Z7197,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4314 u91 91),Z7385,(R u68 Z161 68)⟩,⟨(R Z1128 u94 94),Z5330,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2178,(R Z5821 u112 112),Z2178,Z2178⟩,⟨(R u57 Z2956 57),Z6826,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4586,(R Z7512 u94 94),(R u1 Z389 1)⟩,⟨Z1328,(R (R Z5462 u91 91) u103 103),Z1328,Z1328⟩,⟨Z2325,Z6126,Z2325,Z2325⟩,⟨Z3355,Z6973,Z3355,Z3355⟩⟩,⟨⟨(R Z651 u79 79),Z5114,Z7720,(R Z651 u79 79)⟩,⟨(R u96 Z1581 96),(R Z5570 u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6358,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3644,Z7091,Z3644,Z3644⟩⟩,⟨⟨(R Z915 u114 114),(R (R Z5223 u38 38) u102 102),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u53 Z1885 53),(R Z5709 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2810 53),(R Z6594 u52 52),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3876,Z7227,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4150,(R (R Z7255 u52 52) u94 94),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R Z5260 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2053 u38 38),(R (R Z5736 u103 103) u112 112),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u128 Z2899 128),(R Z6666 u52 52),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4398 u114 114),Z7431,(R u65 Z207 65)⟩,⟨Z1178,Z5378,Z1178,Z1178⟩,⟨Z2221,(R Z5852 u112 112),Z2221,Z2221⟩,⟨(R Z3075 u64 64),Z6902,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z476,(R Z4674 u114 114),(R Z7586 u52 52),Z476⟩,⟨Z1404,(R (R Z5497 u91 91) u114 114),Z1404,Z1404⟩,⟨Z2402,Z6206,Z2402,Z2402⟩,⟨Z3472,Z7006,Z3472,Z3472⟩⟩,⟨⟨(R u15 Z709 15),Z5155,(R (R Z7766 u52 52) u94 94),(R u15 Z709 15)⟩,⟨(R u65 Z1692 65),(R (R Z5664 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z6442 u52 52),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3758,(R Z7150 u52 52),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4208 u38 38) u102 102),Z7287,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),Z5290,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2119 121),(R (R Z5768 u112 112) u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2928 57),Z6725,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z281,(R (R (R Z4490 u38 38) u102 102) u114 114),Z7457,Z281⟩,⟨(R u96 Z1219 96),(R (R Z5405 u114 114) u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2245,(R Z5990 u94 94),Z2245,Z2245⟩,⟨(R Z3181 u64 64),Z6921,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5061 u38 38) u102 102),Z7637,(R u4 Z554 4)⟩,⟨Z1484,(R (R Z5528 u38 38) u102 102),Z1484,Z1484⟩,⟨Z2418,Z6258,Z2418,Z2418⟩,⟨Z3566,(R Z7034 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z725 15),(R Z5179 u114 114),Z7805,(R u15 Z725 15)⟩,⟨Z1782,(R (R (R Z5680 u38 38) u102 102) u112 112),Z1782,Z1782⟩,⟨(R u117 Z2738 117),Z6512,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3803,Z7182,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4282,Z7337,(R u4 Z143 4)⟩,⟨Z1103,(R Z5313 u91 91),Z1103,Z1103⟩,⟨Z2159,(R (R Z5796 u112 112) u114 114),Z2159,Z2159⟩,⟨(R u121 Z2944 121),(R Z6791 u52 52),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4542 u103 103) u124 124),(R Z7481 u52 52),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5448 u38 38) u91 91) u102 102) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2297,Z6070,Z2297,Z2297⟩,⟨Z3263,Z6940,Z3263,Z3263⟩⟩,⟨⟨(R u68 Z590 68),Z5087,(R Z7685 u52 52),(R u68 Z590 68)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5550,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2465,Z6318,Z2465,Z2465⟩,⟨Z3596,Z7070,Z3596,Z3596⟩⟩,⟨⟨Z859,Z5206,Z7843,Z859⟩,⟨(R u68 Z1848 68),(R (R (R Z5697 u38 38) u102 102) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),(R Z6558 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3854,Z7204,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4328 u91 91) u103 103),Z7399,(R u68 Z165 68)⟩,⟨Z1137,Z5339,Z1137,Z1137⟩,⟨Z2184,(R (R Z5825 u114 114) u124 124),Z2184,Z2184⟩,⟨Z2999,(R Z6842 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z415 65),Z4620,Z7518,(R u65 Z415 65)⟩,⟨(R Z1337 u94 94),(R Z5476 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2342,Z6142,Z2342,Z2342⟩,⟨Z3375,Z6979,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5130 u38 38) u102 102),(R Z7725 u52 52),(R u78 Z683 78)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5576 u114 114),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R Z2581 u52 52),Z6378,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3707,Z7109,Z3707,Z3707⟩⟩,⟨⟨Z938,(R Z5229 u114 114),Z938,Z938⟩,⟨(R u117 Z1917 117),(R (R Z5714 u103 103) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2820 53),Z6614,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3880,Z7234,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4171,Z7262,(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R (R Z5265 u103 103) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R Z5751 u103 103) u124 124),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨Z2904,Z6677,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4470 u38 38) u102 102) u103 103),Z7438,(R u65 Z214 65)⟩,⟨Z1182,Z5382,Z1182,Z1182⟩,⟨Z2226,Z5868,Z2226,Z2226⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6907 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z490,(R Z4690 u114 114),Z7601,Z490⟩,⟨(R Z1420 u32 32),(R Z5504 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2406,Z6214,Z2406,Z2406⟩,⟨Z3493,Z7013,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z713 15),(R Z5162 u124 124),Z7783,(R u15 Z713 15)⟩,⟨(R u65 Z1703 65),(R (R Z5668 u38 38) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2722 53),Z6466,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3762,Z7164,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4228 u112 112),Z7296,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5296 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2126 121),(R (R Z5776 u114 114) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2932 121),(R Z6746 u52 52),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R (R Z4502 u38 38) u102 102) u124 124),Z7462,(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1228 96),Z5417,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2256,Z6006,Z2256,Z2256⟩,⟨Z3211,Z6925,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z561 4),Z5074,(R Z7648 u94 94),(R u4 Z561 4)⟩,⟨(R Z1495 u94 94),(R Z5532 u103 103),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2439,Z6274,Z2439,Z2439⟩,⟨Z3575,(R Z7043 u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z765 15),Z5189,Z7819,(R u15 Z765 15)⟩,⟨Z1799,(R (R Z5685 u38 38) u102 102),Z1799,Z1799⟩,⟨(R u117 Z2742 117),Z6524,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3826,(R Z7186 u52 52),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4295,Z7350,(R u4 Z152 4)⟩,⟨Z1115,(R Z5319 u91 91),Z1115,Z1115⟩,⟨Z2166,(R Z5801 u112 112),Z2166,Z2166⟩,⟨(R u57 Z2948 57),Z6800,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4557,(R Z7491 u94 94),(R u68 Z367 68)⟩,⟨Z1299,(R (R (R Z5452 u38 38) u91 91) u102 102),Z1299,Z1299⟩,⟨Z2313,Z6086,Z2313,Z2313⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),(R Z6944 u52 52),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z5095 u91 91) u112 112),(R (R Z7695 u52 52) u94 94),(R u15 Z615 15)⟩,⟨Z1566,Z5557,Z1566,Z1566⟩,⟨(R Z2475 u64 64),Z6330,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3603,Z7076,Z3603,Z3603⟩⟩,⟨⟨Z885,(R (R Z5211 u91 91) u103 103),Z885,Z885⟩,⟨(R u68 Z1857 68),(R (R Z5701 u38 38) u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),Z6578,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3861,(R Z7213 u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4346 u91 91) u114 114),(R Z7409 u52 52),(R u68 Z169 68)⟩,⟨Z1155,(R (R Z5355 u38 38) u102 102),Z1155,Z1155⟩,⟨Z2188,(R Z5836 u124 124),Z2188,Z2188⟩,⟨(R u57 Z3003 57),Z6875,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4636,(R Z7526 u94 94),(R u65 Z427 65)⟩,⟨Z1342,(R (R Z5481 u91 91) u112 112),Z1342,Z1342⟩,⟨Z2347,Z6154,Z2347,Z2347⟩,⟨Z3412,Z6986,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z691 78),(R (R (R Z5135 u38 38) u102 102) u124 124),(R Z7735 u94 94),(R u78 Z691 78)⟩,⟨(R u96 Z1640 96),Z5586,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2634 u52 52),Z6392,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3716,Z7120,Z3716,Z3716⟩⟩,⟨⟨Z966,Z5234,Z966,Z966⟩,⟨Z1986,(R (R Z5718 u103 103) u112 112),Z1986,Z1986⟩,⟨(R u117 Z2834 117),Z6630,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3884,Z7239,Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34538 ok34538)
