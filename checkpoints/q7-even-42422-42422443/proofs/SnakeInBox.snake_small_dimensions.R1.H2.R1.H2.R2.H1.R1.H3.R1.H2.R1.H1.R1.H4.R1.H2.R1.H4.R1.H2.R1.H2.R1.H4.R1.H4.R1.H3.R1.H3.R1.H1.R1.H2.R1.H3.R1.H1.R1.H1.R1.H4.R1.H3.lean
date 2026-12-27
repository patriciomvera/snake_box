import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s32220 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293529) (lf 999903580410855438) (lf 90117)) (node (lf 15369412773) (lf 139654083887111) (lf 990896383974686776) (lf 15369412773)) (node (lf 118210990497987) (lf 1135006070465986612) (lf 118210990497987) (lf 118210990497987)) (node (lf 811051) (lf 1022431474152505358) (lf 811051) (lf 811051))) (node (node (lf 1253521) (lf 5234720773) (lf 990906277163565076) (lf 1253521)) (node (lf 846773498378748044) (lf 123151745400860) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 6107619411) (lf 1135026961187029046) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 1044959919260631078) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 1135006071204577332) (lf 999890387479085088) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 1144001175226859550) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769417) (lf 9372080998813587701818) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980353213) (lf 5903624713299868942348) (lf 16980353213) (lf 16980353213))) (node (node (lf 18143888187405) (lf 138547525812302) (lf 7969930278730879074340) (lf 18143888187405)) (node (lf 16980091067) (lf 1144009971319881774) (lf 16980091067) (lf 16980091067)) (node (lf 827491) (lf 1080989269525037146) (lf 827491) (lf 827491)) (node (lf 3227941) (lf 5534689832924518449166) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204359) (lf 3391845) (lf 990874391325884436) (lf 1204359)) (node (lf 2751782949) (lf 1144001175226662940) (lf 990899682778054716) (lf 2751782949)) (node (lf 7047028805) (lf 8412724202890844700724) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 124809334915092) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1400971) (lf 810734803405406238) (lf 6936723451720333836310) (lf 1400971)) (node (lf 105015240155303) (lf 1026943867054456860) (lf 105015240155303) (lf 105015240155303)) (node (lf 14832787653) (lf 16107110454) (lf 14832787653) (lf 14832787653)) (node (lf 2072821) (lf 138003474743352) (lf 2072821) (lf 2072821))) (node (node (lf 30238650327059) (lf 16107233334) (lf 7674692299359418548256) (lf 30238650327059)) (node (lf 9002857884217955877012) (lf 1144001175227039774) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558312547387064394) (lf 1135032458745249868) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 16980517089) (lf 999881590043754508) (lf 16980517089) (lf 16980517089))) (node (node (lf 10805829783) (lf 131956026171482) (lf 7969840207837843128358) (lf 10805829783)) (node (lf 11732412989545260630046) (lf 1135002771931119662) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9003074085041039229092) (lf 131956428701792) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408183) (lf 6789077437138304417806) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1351813) (lf 3252619) (lf 7010510426915794632724) (lf 1351813)) (node (lf 15637749925) (lf 1135006070465789980) (lf 999917877283455038) (lf 15637749925)) (node (lf 5302231115) (lf 9372080995515052818484) (lf 5302231115) (lf 5302231115)) (node (lf 16175194343) (lf 1022408385615937568) (lf 16175194343) (lf 16175194343))) (node (node (lf 6420178585566483398790) (lf 837765197128482862) (lf 990893083158052886) (lf 6420178585566483398790)) (node (lf 167129056133136) (lf 139654083887132) (lf 167129056133136) (lf 167129056133136)) (node (lf 1098999269451923604) (lf 1008908577555464250) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17114783975) (lf 124809469476926) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410071) (lf 1035930175722176519) (lf 999906880153747488) (lf 3825410071)) (node (lf 66524279119913) (lf 1080987066475216926) (lf 66524279119913) (lf 66524279119913)) (node (lf 140202833862815) (lf 119854821228622) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260681) (lf 7010555458514021908492) (lf 3260681) (lf 3260681))) (node (node (lf 18144022470673) (lf 1135030260460388448) (lf 7674692308155511570480) (lf 18144022470673)) (node (lf 1564849) (lf 9371972905825460846638) (lf 1564849) (lf 1564849)) (node (lf 9076870068535266394278) (lf 1144040757646000230) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195197) (lf 7305649321597894688782) (lf 3195197) (lf 3195197)))) (node (node (node (lf 139269) (lf 3359103) (lf 7969840197942238478356) (lf 139269)) (node (lf 12550758563) (lf 963872580610506780) (lf 1044957172629045318) (lf 12550758563)) (node (lf 1712209) (lf 123151745400886) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 1022420480512458788) (lf 974965) (lf 974965))) (node (node (lf 9731956877) (lf 1144009971319816199) (lf 999913476552523798) (lf 9731956877)) (node (lf 3959873587) (lf 6862999530218191224862) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 1080987068354265146) (lf 135804250415255) (lf 135804250415255)) (node (lf 1040507) (lf 1044959922616074328) (lf 1040507) (lf 1040507))) (node (node (lf 14563942553) (lf 16106749959) (lf 1044957170078908448) (lf 14563942553)) (node (lf 12685107379) (lf 9372080983420424912926) (lf 12685107379) (lf 12685107379)) (node (lf 1585320401054597152) (lf 9298140915524447191126) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277079) (lf 7674701295563557027852) (lf 3277079) (lf 3277079))) (node (node (lf 11476967587) (lf 131956831477862) (lf 8560181059691454447664) (lf 11476967587)) (node (lf 13624729795) (lf 1144013269854765108) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404841) (lf 1022425976460066828) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457357) (lf 7969786151448175050766) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 155655) (lf 3440987) (lf 7969930266636251168782) (lf 155655)) (node (lf 88858040197222780681601030) (lf 139646433427461) (lf 7969930289725995352120) (lf 88858040197222780681601030)) (node (lf 963880284776317062) (lf 98964100202548) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941731) (lf 1022399588717477908) (lf 1941731) (lf 1941731))) (node (node (lf 1646745) (lf 125353386082332) (lf 122060555845652) (lf 1646745)) (node (lf 1062952877562298508) (lf 8053702684) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 6107586579) (lf 131956428505142) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 1022425978875985968) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 102258474139653) (lf 7010555469509138186272) (lf 14161207443)) (node (lf 103915996995733) (lf 8486340030305348829214) (lf 103915996995733) (lf 103915996995733)) (node (lf 12691900407449987383320) (lf 131955757334604) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14093884496544902529086) (lf 7010429357724455305228) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1279039888305586188) (lf 1008923973335646294) (lf 122060555976740) (lf 1279039888305586188)) (node (lf 16980091061) (lf 8412553062806469427246) (lf 16980091061) (lf 16980091061)) (node (lf 1892579) (lf 1135039062123446362) (lf 1892579) (lf 1892579)) (node (lf 3227943) (lf 6789068429939049660430) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3408231) (lf 6493974571253223391252) (lf 1335435)) (node (lf 3288670245) (lf 1008901980485435420) (lf 999913479102660668) (lf 3288670245)) (node (lf 13490512069) (lf 9298167918430513791028) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 1022408384944848918) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887580933094851559428) (lf 963857190736281630) (lf 7969741119849947774998) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 1135030259721961500) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832836757) (lf 139646433427510) (lf 14832836757) (lf 14832836757)) (node (lf 2007221) (lf 1022424880169648188) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546404981246148614) (lf 138547525812278) (lf 8560136014899087638560) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 1144001175227056158) (lf 34638441930791) (lf 34638441930791)) (node (lf 14967070931) (lf 138554572243020) (lf 14967070931) (lf 14967070931)) (node (lf 139654890127584) (lf 7674566187574735667212) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 122606352326807) (lf 1035951066443415557) (lf 990896382766727206) (lf 122606352326807)) (node (lf 17114325179) (lf 9371909855430677545006) (lf 17114325179) (lf 17114325179)) (node (lf 57731273252903) (lf 1144037459111116896) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178809) (lf 990874390923231246) (lf 3178809) (lf 3178809)))) (node (node (node (lf 188423) (lf 3449251) (lf 7010555462912068419604) (lf 188423)) (node (lf 8560118009301034123428) (lf 5234933788) (lf 8560181070686570725444) (lf 8560118009301034123428)) (node (lf 14698504331) (lf 1026922976333217846) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 1022421579755667488) (lf 16040911023) (lf 16040911023))) (node (node (lf 783713206178758790) (lf 963865986829303854) (lf 7969840199041750106134) (lf 783713206178758790)) (node (lf 16174686383) (lf 6641611579735509680158) (lf 16174686383) (lf 16174686383)) (node (lf 48934106488855) (lf 1135009369000886330) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440295481) (lf 1022431477910601798) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5972893717) (lf 102263642062906) (lf 990900780410650656) (lf 5972893717)) (node (lf 11511308765289750265880) (lf 1080989265498505246) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 140202699579551) (lf 1135030259721961550) (lf 140202699579551) (lf 140202699579551)) (node (lf 3244301) (lf 999895883695128588) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777241) (lf 1035953265466703877) (lf 7969849220534656024624) (lf 53328528777241)) (node (lf 1548465) (lf 1135039059170656302) (lf 1548465) (lf 1548465)) (node (lf 1908841) (lf 1144052859924365436) (lf 1908841) (lf 1908841)) (node (lf 3244351) (lf 6789149494732342476814) (lf 3244351) (lf 3244351)))) (node (node (node (lf 598033) (lf 3473791) (lf 7674701299961603538964) (lf 598033)) (node (lf 12684976293) (lf 131953878056988) (lf 1044956073788506192) (lf 12684976293)) (node (lf 53331750412305) (lf 138546787237942) (lf 53331750412305) (lf 53331750412305)) (node (lf 974931) (lf 124809335046180) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 98965106819124) (lf 1044956069896192022) (lf 10805715085)) (node (lf 12550824099) (lf 810734802398773278) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 8486529196882861523002) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 138004280344680) (lf 2089211) (lf 2089211))) (node (node (lf 14698143891) (lf 139647037456460) (lf 7010591500505180471332) (lf 14698143891)) (node (lf 1548349) (lf 8412526041208705155118) (lf 1548349) (lf 1548349)) (node (lf 123710025113761) (lf 1080989269256601686) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490077) (lf 7969876222341210996748) (lf 3490077) (lf 3490077))) (node (node (lf 12013887651) (lf 1135033558995271782) (lf 8560226095687728234544) (lf 12013887651)) (node (lf 11953832472922519257092) (lf 8264979113515059462196) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1080992019110461608) (lf 124809469067276) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490127) (lf 7010591488410552565774) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 990910674807488526) (lf 286739)) (node (lf 127005338443943) (lf 1144052852877934716) (lf 990910677626060856) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 1080981570393391156) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958115) (lf 1022413882368851988) (lf 1958115) (lf 1958115))) (node (node (lf 1006739467) (lf 16107233308) (lf 6789122477532624715798) (lf 1006739467)) (node (lf 26941189316623) (lf 131955757334556) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728707) (lf 1035953265466703926) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 124809469362224) (lf 2007157) (lf 2007157))) (node (node (lf 83417800140907063963435012) (lf 9060335670) (lf 999895885037305888) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 9371783745845017919518) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509721) (lf 131956025802828) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783967) (lf 990873291277369356) (lf 17114783967) (lf 17114783967))) (node (node (lf 1302559) (lf 131955757736022) (lf 999895885439959078) (lf 1302559)) (node (lf 69823216705591) (lf 9297996778346138517550) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 9372081016405773746266) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178801) (lf 7674512145478718750734) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3228009) (lf 990879888884105236) (lf 1597603)) (node (lf 7046832169) (lf 1135002771930857500) (lf 1044956072446328892) (lf 7046832169)) (node (lf 14027399365) (lf 9371972909123995729972) (lf 14027399365) (lf 14027399365)) (node (lf 1941733) (lf 1022431474689376278) (lf 1941733) (lf 1941733))) (node (node (lf 79174300680324) (lf 131951998779399) (lf 7010555464011580047382) (lf 79174300680324)) (node (lf 8781505959783715651750) (lf 1135032458745249820) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16443482309) (lf 1008908577555447866) (lf 16443482309) (lf 16443482309)) (node (lf 8121147479) (lf 1022435875286089788) (lf 8121147479) (lf 8121147479))) (node (node (lf 711652314142883974) (lf 139647037456438) (lf 7969849211738563002400) (lf 711652314142883974)) (node (lf 93696104730989123407855654) (lf 8412697169198452523038) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353243) (lf 1144052852273938508) (lf 16980353243) (lf 16980353243)) (node (lf 3326211) (lf 8560009903114404757516) (lf 3326211) (lf 3326211))) (node (node (lf 14966579351) (lf 131956428505095) (lf 990906278371524646) (lf 14966579351)) (node (lf 140200551866543) (lf 8486511175887282241582) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563297027211302) (lf 9371981942711529554020) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309881) (lf 6789122473134578204686) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1237127) (lf 3219847) (lf 6936804515414115024916) (lf 1237127)) (node (lf 3959775243) (lf 125351036895260) (lf 8560262135479863541828) (lf 3959775243)) (node (lf 12249124497688531386380) (lf 1144016568389681206) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175194321) (lf 1022435873407041568) (lf 16175194321) (lf 16175194321))) (node (node (lf 3288473615) (lf 1035923578652311557) (lf 990896381692985366) (lf 3288473615)) (node (lf 1450153) (lf 8043564129339985739806) (lf 1450153) (lf 1450153)) (node (lf 12618104419007622332438) (lf 1080981570796044346) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 66527500640313) (lf 1044959921408114758) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268893333) (lf 1144016568994218042) (lf 990906277968871456) (lf 10268893333)) (node (lf 101716906541208) (lf 1080990365010149406) (lf 101716906541208) (lf 101716906541208)) (node (lf 1144037465621479582) (lf 16107110478) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244303) (lf 7969822179145682452492) (lf 3244303) (lf 3244303))) (node (node (lf 10625756950164884619280) (lf 125353252028516) (lf 7674728336952530599984) (lf 10625756950164884619280)) (node (lf 1515681) (lf 9372080992216517935150) (lf 1515681) (lf 1515681)) (node (lf 66527500738633) (lf 1022399588180606988) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195205) (lf 7674593210272011567118) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1187975) (lf 16107216903) (lf 7305793440084505690132) (lf 1187975)) (node (lf 11879620749) (lf 117653516156956) (lf 1044957173837004888) (lf 11879620749)) (node (lf 12396644407632502259728) (lf 1035945568885194806) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023669) (lf 1022418281623388198) (lf 2023669) (lf 2023669))) (node (node (lf 14027202705) (lf 1008905279020367879) (lf 7231862355198526914592) (lf 14027202705)) (node (lf 33538930286643) (lf 86866519310366) (lf 33538930286643) (lf 33538930286643)) (node (lf 8191327264458147414166) (lf 1035930176930496570) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436586065756268) (lf 6124958620587021942796) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14698373267) (lf 123154228576334) (lf 7010609514903689986084) (lf 14698373267)) (node (lf 68723570810909) (lf 837765192095285294) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101305041) (lf 1135039061855010902) (lf 15101305041) (lf 15101305041)) (node (lf 3490079) (lf 7969885229540465754124) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414891845003001860) (lf 1144040758250029158) (lf 1044956071641022512) (lf 88255274414891845003001860)) (node (lf 15369543875) (lf 837768494790950964) (lf 15369543875) (lf 15369543875)) (node (lf 1080992018976014504) (lf 1022405085873045518) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3342673) (lf 999900281875922958) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1044957168870948878) (lf 1204357)) (node (lf 1035920284480454790) (lf 1008893184392282140) (lf 1044957171689521208) (lf 1035920284480454790)) (node (lf 5973286983) (lf 1080983769416679476) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 1022425976996937748) (lf 1859787) (lf 1859787))) (node (node (lf 13624254603) (lf 138547525812252) (lf 999887088273063958) (lf 13624254603)) (node (lf 34637770711055) (lf 1008926169741606940) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 1144039658134208566) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 1022425979412856888) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147925139) (lf 125351036895237) (lf 7969822190140798730272) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 1026907583170576414) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1794139) (lf 123153356161100) (lf 1794139) (lf 1794139)) (node (lf 9408965512754617893054) (lf 6789077436038792790028) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 34636696838159) (lf 1008926172224684122) (lf 990893084231794726) (lf 34636696838159)) (node (lf 34638307647519) (lf 1008901980485697582) (lf 34638307647519) (lf 34638307647519)) (node (lf 134705812644005) (lf 1080990369439334496) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309873) (lf 5903633721598635327502) (lf 3309873) (lf 3309873)))) (node (node (node (lf 303109) (lf 3285391) (lf 7010501419716539875348) (lf 303109)) (node (lf 12416524455) (lf 1008905279020367900) (lf 7969930293024530235454) (lf 12416524455)) (node (lf 15638077641) (lf 1135039059573309492) (lf 15638077641) (lf 15638077641)) (node (lf 7449927727) (lf 124809469149206) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723237347941498886) (lf 1144001175697211422) (lf 6936804516513626652694) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 1135033558256893980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269854691524) (lf 102262635069498) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8523800631) (lf 936853182742134846) (lf 8523800631) (lf 8523800631))) (node (node (lf 963857191810515078) (lf 981886982274367546) (lf 7305793446681575456800) (lf 963857191810515078)) (node (lf 1515577) (lf 9298140884738121613342) (lf 1515577) (lf 1515577)) (node (lf 140202833862875) (lf 117655797940302) (lf 140202833862875) (lf 140202833862875)) (node (lf 3383707) (lf 7010510422517748121612) (lf 3383707) (lf 3383707))) (node (node (lf 122606218043535) (lf 123153356161031) (lf 1044956070969933862) (lf 122606218043535)) (node (lf 1564861) (lf 9371954891426951331886) (lf 1564861) (lf 1564861)) (node (lf 135805726941383) (lf 1144039658134372452) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440955) (lf 7969714093854136991758) (lf 3440955) (lf 3440955)))) (node (node (node (lf 139271) (lf 3441021) (lf 990893083023835156) (lf 139271)) (node (lf 1400971) (lf 138546787041308) (lf 8560226107782356140102) (lf 1400971)) (node (lf 12322785372643846045710) (lf 16106750006) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16175145137) (lf 1044959918857977888) (lf 16175145137) (lf 16175145137))) (node (node (lf 5435957261) (lf 1135002772535476270) (lf 999906879482658838) (lf 5435957261)) (node (lf 16174686353) (lf 783713204634501150) (lf 16174686353) (lf 16174686353)) (node (lf 135804653084887) (lf 8265123232001670463546) (lf 135804653084887) (lf 135804653084887)) (node (lf 113643491687329514818043960) (lf 1044959922079203408) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10805780629) (lf 125353251864652) (lf 999917875270189088) (lf 10805780629)) (node (lf 11585104751533025091626) (lf 1135039058096914462) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 53332287299617) (lf 139646433427534) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277077) (lf 7969840193544191967244) (lf 3277077) (lf 3277077))) (node (node (lf 15100813471) (lf 1144039658134208519) (lf 8560172052492199690288) (lf 15100813471)) (node (lf 5570601027) (lf 1026919677798301748) (lf 5570601027) (lf 5570601027)) (node (lf 13282196222757367775272) (lf 1022413881831981068) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3211591) (lf 6789194530728616263694) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1187973) (lf 3624108039) (lf 7674737328758622568468) (lf 1187973)) (node (lf 12684927117) (lf 138546787221532) (lf 12684927117) (lf 12684927117)) (node (lf 131956429430928) (lf 1144031961552699446) (lf 131956429430928) (lf 131956429430928)) (node (lf 2007219) (lf 1022431475763118118) (lf 2007219) (lf 2007219))) (node (node (lf 3422740499) (lf 131953476018228) (lf 6789149504627947126816) (lf 3422740499)) (node (lf 33538661720085) (lf 1026907583170396190) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 1135039059975962682) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675347516) (lf 7674485122781442850828) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 119859250970770) (lf 16106766343) (lf 990896382632509476) (lf 119859250970770)) (node (lf 1548475) (lf 1026916379263418414) (lf 1548475) (lf 1548475)) (node (lf 123709622460577) (lf 9372081014206750490710) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244321) (lf 999913475881435148) (lf 3244321) (lf 3244321))) (node (node (lf 15369281699) (lf 138554572316796) (lf 7969840217733447778360) (lf 15369281699)) (node (lf 56630687948871) (lf 963869282075770932) (lf 56630687948871) (lf 56630687948871)) (node (lf 909411) (lf 1022418280012775438) (lf 909411) (lf 909411)) (node (lf 3178841) (lf 990895281644470286) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 155653) (lf 3342681) (lf 999906878945787918) (lf 155653)) (node (lf 8412526037914533249156) (lf 139654083960958) (lf 999903583229427768) (lf 8412526037914533249156)) (node (lf 127007083520195) (lf 1144013269854945332) (lf 127007083520195) (lf 127007083520195)) (node (lf 614443) (lf 1022435872199081998) (lf 614443) (lf 614443))) (node (node (lf 1384593) (lf 9060335644) (lf 999913476418306068) (lf 1384593)) (node (lf 1062952877965000868) (lf 125351037091868) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 5839151171) (lf 1144034160575987766) (lf 5839151171) (lf 5839151171)) (node (lf 2056419) (lf 1022418282294476848) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 1144013269854748677) (lf 8560036935707285307424) (lf 14161191059)) (node (lf 101716973740197) (lf 837756397344473118) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792317210438467608) (lf 16106766412) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9335178535360133824700) (lf 6051198665889813790732) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537319477269) (lf 139646433083399) (lf 990906278237306916) (lf 33537319477269)) (node (lf 1548469) (lf 837765193303277614) (lf 1548469) (lf 1548469)) (node (lf 843875) (lf 9298185953719744233562) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 5903624714399380570126) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335431) (lf 3424613) (lf 999881590580625428) (lf 1335431)) (node (lf 3288670247) (lf 95661135872028) (lf 990900782289698876) (lf 3288670247)) (node (lf 5973352521) (lf 8486511179185817124916) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 124809469132820) (lf 1941613) (lf 1941613))) (node (node (lf 1663115) (lf 86870478733342) (lf 7231871356900223533078) (lf 1663115)) (node (lf 97318524477583) (lf 1035951066443415580) (lf 97318524477583) (lf 97318524477583)) (node (lf 14161584277) (lf 138554572242998) (lf 14161584277) (lf 14161584277)) (node (lf 16980549813) (lf 124809469427768) (lf 16980549813) (lf 16980549813))) (node (node (lf 47832447049751) (lf 8926462006) (lf 7969840204539308245024) (lf 47832447049751)) (node (lf 9002857885867424645268) (lf 131951999172638) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967087323) (lf 131956831207500) (lf 14967087323) (lf 14967087323)) (node (lf 2072817) (lf 6493974566855176880140) (lf 2072817) (lf 2072817))) (node (node (lf 10805829775) (lf 119855693889626) (lf 990895283255083046) (lf 10805829775)) (node (lf 11732696719070564040734) (lf 1144009971320078382) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 8707908163813707907236) (lf 1135039062526099552) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424567) (lf 7010438366023221690382) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1613957) (lf 3375481) (lf 7674593213570546450452) (lf 1613957)) (node (lf 12416589993) (lf 1144013269854748700) (lf 122060556189758) (lf 12416589993)) (node (lf 6107537483) (lf 102259682132022) (lf 6107537483) (lf 6107537483)) (node (lf 17114734831) (lf 1022413883174158368) (lf 17114734831) (lf 17114734831))) (node (node (lf 711647915559436422) (lf 837765197262700590) (lf 999900282412793878) (lf 711647915559436422)) (node (lf 1369121227842846736) (lf 138546787581980) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1098999269854576788) (lf 1035930175722340410) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 17114783959) (lf 1044959920871243838) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972893719) (lf 131953878671418) (lf 8560172043696106668064) (lf 5972893719)) (node (lf 66524279119897) (lf 1008893186003435550) (lf 66524279119897) (lf 66524279119897)) (node (lf 140202699612375) (lf 1144034160575987790) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293449) (lf 7674638245168773726220) (lf 3293449) (lf 3293449))) (node (node (lf 53328528793629) (lf 1144037459110920197) (lf 7969840213335401267248) (lf 53328528793629)) (node (lf 1564833) (lf 1080990366083891246) (lf 1564833) (lf 1564833)) (node (lf 8781695141208057757862) (lf 9372081023002843512934) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277117) (lf 7674584203072756809742) (lf 3277117) (lf 3277117)))) (node (node (node (lf 335877) (lf 3383707) (lf 990895282047123476) (lf 335877)) (node (lf 12550758539) (lf 1008908577555300380) (lf 999917878491414608) (lf 12550758539)) (node (lf 44535523156041) (lf 125351037091894) (lf 44535523156041) (lf 44535523156041)) (node (lf 958547) (lf 1022421580024102948) (lf 958547) (lf 958547))) (node (node (lf 10805715087) (lf 1144009971924451374) (lf 990910675344359446) (lf 10805715087)) (node (lf 12550840499) (lf 810734799445983262) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 1008908579166224442) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007707) (lf 15235530972) (lf 1007707) (lf 1007707))) (node (node (lf 14564139161) (lf 16107233356) (lf 6789194542823244169252) (lf 14564139161)) (node (lf 12819325107) (lf 810743594062610478) (lf 12819325107) (lf 12819325107)) (node (lf 15101321437) (lf 1080987070233313366) (lf 15101321437) (lf 15101321437)) (node (lf 3293463) (lf 990896381021896716) (lf 3293463) (lf 3293463))) (node (node (lf 12013838499) (lf 126451891093509) (lf 7969930285327948841008) (lf 12013838499)) (node (lf 14161600707) (lf 837768491838160948) (lf 14161600707) (lf 14161600707)) (node (lf 132506789388489) (lf 1022431474018287628) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359055) (lf 990888684574605326) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 286727) (lf 3473755) (lf 990906276760911886) (lf 286727)) (node (lf 88859811084653856798556166) (lf 139646433427463) (lf 990906279579484216) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 1135006070466002996) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056429) (lf 1022405086275698708) (lf 2056429) (lf 2056429))) (node (node (lf 1646761) (lf 126450682527749) (lf 1044956069761974292) (lf 1646761)) (node (lf 1062952877964951692) (lf 138546787237916) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 12470404365078690807826) (lf 123153356161078) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1859763) (lf 936845486160740400) (lf 1859763) (lf 1859763))) (node (node (lf 1466515) (lf 102263507337270) (lf 7674638256163890004000) (lf 1466515)) (node (lf 99517816152213) (lf 1080966175753977886) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272279) (lf 117655797940300) (lf 15101272279) (lf 15101272279)) (node (lf 1720444884832141374) (lf 7231790286609372577804) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1279055281669775380) (lf 1026938371845161046) (lf 6789194543922755797030) (lf 1279055281669775380)) (node (lf 1564735) (lf 8486340039101441851438) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 1144046261378203738) (lf 1859779) (lf 1859779)) (node (lf 3260711) (lf 6936642382528994508814) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3424615) (lf 6789122476433113088020) (lf 1597579)) (node (lf 3825541157) (lf 1026916379263352860) (lf 990910677894496316) (lf 3825541157)) (node (lf 14027399367) (lf 9371954894725486215220) (lf 14027399367) (lf 14027399367)) (node (lf 16175177957) (lf 1022418280549646358) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000833945388945089052676) (lf 1035914782559158277) (lf 990883187553255446) (lf 81000833945388945089052676)) (node (lf 105015105872015) (lf 1144037459110920220) (lf 105015105872015) (lf 105015105872015)) (node (lf 16443449541) (lf 1144052852273938486) (lf 16443449541) (lf 16443449541)) (node (lf 2023543) (lf 1022425979681292348) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279848181766) (lf 139646432886789) (lf 7231979448788838760480) (lf 84023517546408279848181766)) (node (lf 34638441930775) (lf 1080981568916996126) (lf 34638441930775) (lf 34638441930775)) (node (lf 14967070923) (lf 139654083887180) (lf 14967070923) (lf 14967070923)) (node (lf 3162371) (lf 7969714092754625363980) (lf 3162371) (lf 3162371))) (node (node (lf 122606352326799) (lf 1035951068658057312) (lf 999903582021468198) (lf 122606352326799)) (node (lf 12819226783) (lf 8265123225404600696878) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563847118798918) (lf 9372081019704308629600) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211577) (lf 999881590177972238) (lf 3211577) (lf 3211577)))) (node (node (node (lf 319495) (lf 3473785) (lf 7674638249566820237332) (lf 319495)) (node (lf 1400875) (lf 117653515976732) (lf 7969930296323065118788) (lf 1400875)) (node (lf 44535388872717) (lf 131953878057014) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 1022424878290599968) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 1008901980485435397) (lf 990895282181341206) (lf 1187857)) (node (lf 11879702697) (lf 783713200205316126) (lf 11879702697) (lf 11879702697)) (node (lf 12618104419557713788998) (lf 1144016568389845050) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66528306077785) (lf 1022435875957178438) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3825475609) (lf 1135009369605242938) (lf 999907979665391648) (lf 3825475609)) (node (lf 11511308765289616048152) (lf 1026907584512950302) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1144037465621479638) (lf 1144037459110920270) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260685) (lf 6936804511016068513804) (lf 3260685) (lf 3260685))) (node (node (lf 53328528777233) (lf 1035953267681312868) (lf 990896383437815856) (lf 53328528777233)) (node (lf 1548449) (lf 1144046258425413678) (lf 1548449) (lf 1548449)) (node (lf 66527500755045) (lf 1144052852273938552) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277119) (lf 6936723447322287325198) (lf 3277119) (lf 3277119)))) (node (node (node (lf 335897) (lf 3506559) (lf 990896381558767636) (lf 335897)) (node (lf 11476967565) (lf 102262634922012) (lf 1044957173300133968) (lf 11476967565)) (node (lf 53331750395977) (lf 139646433083446) (lf 53331750395977) (lf 53331750395977)) (node (lf 974899) (lf 124809469263908) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 98961281417221) (lf 1044957169407819798) (lf 11879456909)) (node (lf 12550824083) (lf 9297969747952281223198) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 1080989267377553466) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056411) (lf 127558584352872) (lf 2056411) (lf 2056411))) (node (node (lf 12550660235) (lf 117656670355534) (lf 7674674287159932289060) (lf 12550660235)) (node (lf 33539064504349) (lf 1080962878292787246) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101321377) (lf 1026938370838528086) (lf 15101321377) (lf 15101321377)) (node (lf 3522845) (lf 999906878811570188) (lf 3522845) (lf 3522845))) (node (node (lf 1351717) (lf 1144040757645852677) (lf 990910677089189936) (lf 1351717)) (node (lf 11953940559313576148996) (lf 8412553066105004310580) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8855486620552901755048) (lf 1044959917515800588) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3539279) (lf 7305739393590442262542) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 999917874062229518) (lf 548883)) (node (lf 127005338427555) (lf 86865042718748) (lf 999917876880801848) (lf 127005338427555)) (node (lf 1646665) (lf 963869284357554228) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 1022418280415428628) (lf 2056431) (lf 2056431))) (node (node (lf 9597722763) (lf 8053293061) (lf 7010483406417541988374) (lf 9597722763)) (node (lf 61026184060967) (lf 117655797940252) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728659) (lf 131956696973366) (lf 1728659) (lf 1728659)) (node (lf 8389599349) (lf 1044959919931719728) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182728842672787832836) (lf 119855693643830) (lf 8560081971703559094304) (lf 10182728842672787832836)) (node (lf 134702591025317) (lf 86866653708318) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272265) (lf 1144034160575987788) (lf 15101272265) (lf 15101272265)) (node (lf 17114718431) (lf 999880490532110348) (lf 17114718431) (lf 17114718431))) (node (node (lf 18144022421519) (lf 117656670634070) (lf 8560081975002093977638) (lf 18144022421519)) (node (lf 34638576082975) (lf 9371783754641110941742) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076773038304280644) (lf 1080989269927690336) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211569) (lf 7969660050658608447502) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 999887088138846228) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 1144009971319816220) (lf 999906882167013438) (lf 7046897705)) (node (lf 14564270277) (lf 1080990366486544436) (lf 14564270277) (lf 14564270277)) (node (lf 2072813) (lf 1022435872735952918) (lf 2072813) (lf 2072813))) (node (node (lf 1171471) (lf 131951999639582) (lf 7674638250666331865110) (lf 1171471)) (node (lf 8781442908838841073806) (lf 1144039658134208540) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832672917) (lf 1026922976333365306) (lf 14832672917) (lf 14832672917)) (node (lf 8121147447) (lf 124809335242812) (lf 8121147447) (lf 8121147447))) (node (node (lf 7895918115861830975622) (lf 102263507484730) (lf 990896382364074016) (lf 7895918115861830975622)) (node (lf 93696104730989123407855638) (lf 8486484145493424947230) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980386013) (lf 1026938369496236110) (lf 16980386013) (lf 16980386013)) (node (lf 3416479) (lf 7231862344203410636812) (lf 3416479) (lf 3416479))) (node (node (lf 12819095695) (lf 131956428824672) (lf 999913477626265638) (lf 12819095695)) (node (lf 140200551866527) (lf 1080987067548958766) (lf 140200551866527) (lf 140200551866527)) (node (lf 135805726957799) (lf 131956697137252) (lf 135805726957799) (lf 135805726957799)) (node (lf 3326265) (lf 6936696425724523053070) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1368199) (lf 3375485) (lf 7010591491709087449108) (lf 1368199)) (node (lf 1433771) (lf 126450682740764) (lf 1044957172494827588) (lf 1433771)) (node (lf 12249124496039062568972) (lf 117653516156982) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177961) (lf 124809335013408) (lf 16175177961) (lf 16175177961))) (node (node (lf 5435957263) (lf 131953073365038) (lf 999903580947726358) (lf 5435957263)) (node (lf 1450129) (lf 8264925058224903012382) (lf 1450129) (lf 1450129)) (node (lf 122610110882003) (lf 963872582892437562) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543863466164312) (lf 1022435876628267088) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805780631) (lf 9060335692) (lf 999913477223612448) (lf 10805780631)) (node (lf 1531963) (lf 9298194927933650157598) (lf 1531963) (lf 1531963)) (node (lf 1144037465621446814) (lf 138554572243022) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3293455) (lf 990893082486964236) (lf 3293455) (lf 3293455))) (node (node (lf 10625756950164750401552) (lf 125352379449351) (lf 7969876242132420296752) (lf 10625756950164750401552)) (node (lf 1450145) (lf 837768490630168628) (lf 1450145) (lf 1450145)) (node (lf 66527500738601) (lf 1022405085738827788) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293509) (lf 7969741115451901263886) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1253511) (lf 139646903238663) (lf 7674728321559367811092) (lf 1253511)) (node (lf 15906250917) (lf 123151745384476) (lf 127558248792168) (lf 15906250917)) (node (lf 131956429430984) (lf 131955757334582) (lf 131956429430984) (lf 131956429430984)) (node (lf 2056437) (lf 1022420480646676518) (lf 2056437) (lf 2056437))) (node (node (lf 7674638256168252850316) (lf 1008905281637974068) (lf 990882088712699936) (lf 7674638256168252850316)) (node (lf 33538930286629) (lf 86866653528094) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571222) (lf 9298194943326812946490) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020088513050675347516) (lf 6493893502061884063756) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698373259) (lf 123154362794062) (lf 7674692301558441803812) (lf 14698373259)) (node (lf 1423205656064114716) (lf 95662612332590) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 123709890896033) (lf 1144046261109768278) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522847) (lf 990900779068473356) (lf 3522847) (lf 3522847))) (node (node (lf 10773348927599102173188) (lf 16107217016) (lf 1044957171152650288) (lf 10773348927599102173188)) (node (lf 15369576645) (lf 9297996781644673400884) (lf 15369576645) (lf 15369576645)) (node (lf 909421) (lf 1022407284896333838) (lf 909421) (lf 909421)) (node (lf 3342675) (lf 7010609502809062080526) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 5903633724897170210836) (lf 1335429)) (node (lf 1035923583082487942) (lf 131951998779420) (lf 7674701321951836094524) (lf 1035923583082487942)) (node (lf 7047028807) (lf 981883682867068980) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 936830092997951508) (lf 1859755) (lf 1859755))) (node (node (lf 1171595) (lf 139646432673797) (lf 990882088041611286) (lf 1171595)) (node (lf 91277957943850287122169870) (lf 131956025802780) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569923) (lf 131956831207478) (lf 14698569923) (lf 14698569923)) (node (lf 8389566517) (lf 1022431476971077688) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147957909) (lf 125351036895239) (lf 990893083829141536) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 131951999156254) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558312547387064394) (lf 1135030259721961548) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2089213) (lf 7010438364923710062604) (lf 2089213) (lf 2089213))) (node (node (lf 1288063580436160534) (lf 1035947767908483077) (lf 8560118003799113007142) (lf 1288063580436160534)) (node (lf 69823216672815) (lf 1035923578652573742) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108474179749) (lf 1035951067651424352) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326257) (lf 6051207674188580175886) (lf 3326257) (lf 3326257)))) (node (node (node (lf 565253) (lf 3482023) (lf 7231862348601457147924) (lf 565253)) (node (lf 15637749927) (lf 1026919677798285340) (lf 990906279982137406) (lf 15637749927)) (node (lf 15638143177) (lf 1144046258828066868) (lf 15638143177) (lf 15638143177)) (node (lf 8523735119) (lf 138003608682518) (lf 8523735119) (lf 8523735119))) (node (node (lf 81605370723245044590043142) (lf 1144001175831429150) (lf 7010591492808599076886) (lf 81605370723245044590043142)) (node (lf 1450033) (lf 1144040757645852700) (lf 1450033) (lf 1450033)) (node (lf 990910679371776148) (lf 1135009369000869946) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986798679) (lf 1022431477373730878) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253401) (lf 1008908577555300359) (lf 7674728328156437577760) (lf 1253401)) (node (lf 66524279136309) (lf 9371927861033094037534) (lf 66524279136309) (lf 66524279136309)) (node (lf 123710025195679) (lf 1135024762163740750) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178761) (lf 7969741114352389636108) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843072142) (lf 123154362990688) (lf 990893084902883376) (lf 8191210140627843072142)) (node (lf 12819308721) (lf 1080989266572247086) (lf 12819308721) (lf 12819308721)) (node (lf 131407143297191) (lf 131956831354982) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473723) (lf 990879888481452046) (lf 3473723) (lf 3473723)))) (node (node (node (lf 204807) (lf 3473789) (lf 999900282278576148) (lf 204807)) (node (lf 11745452195) (lf 139646432886812) (lf 999917877820325958) (lf 11745452195)) (node (lf 12322920481182758551566) (lf 138546787221558) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132506789224625) (lf 1022408385884373028) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288604689) (lf 1135002772669693998) (lf 990900779739562006) (lf 3288604689)) (node (lf 1466419) (lf 9297942726354516951070) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 1080983769819332666) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543862660726840) (lf 124809335472216) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12416393365) (lf 126450682920965) (lf 8560262115688654241824) (lf 12416393365)) (node (lf 11585104750433446281258) (lf 1144046257351671838) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 193520556769360) (lf 1144052852273938510) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162391) (lf 990895281510252556) (lf 3162391) (lf 3162391))) (node (node (lf 1008894837821472912) (lf 1144039658738401380) (lf 7674737344151785357360) (lf 1008894837821472912)) (node (lf 5033746499) (lf 131953475371060) (lf 5033746499) (lf 5033746499)) (node (lf 13282196222757233557544) (lf 1022418279878557708) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3293511) (lf 6936768483318561112078) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1253509) (lf 9060139036) (lf 7969885233938512265236) (lf 1253509)) (node (lf 15906349221) (lf 139646433067036) (lf 15906349221) (lf 15906349221)) (node (lf 1080987069898621072) (lf 1008926169741606966) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2056439) (lf 1022435873809694758) (lf 2056439) (lf 2056439))) (node (node (lf 5570224147) (lf 131953475354631) (lf 7010510433512864399392) (lf 5570224147)) (node (lf 93091568025198314593337380) (lf 131951998976030) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 1144046259230720058) (lf 1777753) (lf 1777753)) (node (lf 16980549853) (lf 7969633027961332547596) (lf 16980549853) (lf 16980549853))) (node (node (lf 119859250970762) (lf 16107233358) (lf 999903581887250468) (lf 119859250970762)) (node (lf 16980091067) (lf 131953072717870) (lf 16980091067) (lf 16980091067)) (node (lf 15101272225) (lf 1080987070501748826) (lf 15101272225) (lf 15101272225)) (node (lf 3277089) (lf 8560226075896518934540) (lf 3277089) (lf 3277089))) (node (node (lf 125906229436579) (lf 138554572242951) (lf 990895284463042616) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 1008905279020564532) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909387) (lf 1022420479036063758) (lf 909387) (lf 909387)) (node (lf 3211609) (lf 999902480899211278) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 990900779202691086) (lf 286725)) (node (lf 1368103) (lf 138547391594616) (lf 7674728341350577111096) (lf 1368103)) (node (lf 127008023060679) (lf 963869282075787316) (lf 127008023060679) (lf 127008023060679)) (node (lf 109412288176133264657432618) (lf 124809334865934) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646737) (lf 117656804573212) (lf 8560226080294565445652) (lf 1646737)) (node (lf 1062946280492531852) (lf 126450682937372) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 5839151123) (lf 1026943867054456886) (lf 5839151123) (lf 5839151123)) (node (lf 2056403) (lf 1022420481317765168) (lf 2056403) (lf 2056403))) (node (node (lf 1237139) (lf 1144013270325116980) (lf 6789194540624220913696) (lf 1237139)) (node (lf 101716973740181) (lf 8043618172535514284062) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691900403601495359512) (lf 139646433083468) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089087) (lf 6493920523659648335884) (lf 2089087) (lf 2089087))) (node (node (lf 33537319477261) (lf 139647037456462) (lf 999913477492047908) (lf 33537319477261)) (node (lf 16980091061) (lf 837765193437495342) (lf 16980091061) (lf 16980091061)) (node (lf 811075) (lf 1080990369036681306) (lf 811075) (lf 811075)) (node (lf 3162407) (lf 6051198666989325418510) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3457381) (lf 6051252713483388846100) (lf 1597575)) (node (lf 3825541159) (lf 95662612267036) (lf 999907981544439868) (lf 3825541159)) (node (lf 7047094345) (lf 1080987067951611956) (lf 7047094345) (lf 7047094345)) (node (lf 8389501029) (lf 1044959918052671508) (lf 8389501029) (lf 8389501029))) (node (node (lf 1155085) (lf 86870478913566) (lf 7305658333195195957270) (lf 1155085)) (node (lf 105015240155279) (lf 131956428505116) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832836805) (lf 139654083887158) (lf 14832836805) (lf 14832836805)) (node (lf 2007269) (lf 1044959920468590648) (lf 2007269) (lf 2007269))) (node (node (lf 84022336846697872777953286) (lf 8053506055) (lf 990895282852429856) (lf 84022336846697872777953286)) (node (lf 34638441930803) (lf 86869472296990) (lf 34638441930803) (lf 34638441930803)) (node (lf 14832853203) (lf 1135033558256894028) (lf 14832853203) (lf 14832853203)) (node (lf 2072801) (lf 6789122472035066576908) (lf 2072801) (lf 2072801))) (node (node (lf 12819112095) (lf 1026943869269082208) (lf 999902482509824038) (lf 12819112095)) (node (lf 12819325103) (lf 1080981569990737966) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 1144046261780856928) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473719) (lf 7305586271203111387150) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1105927) (lf 3408249) (lf 999890386673778708) (lf 1105927)) (node (lf 15637815465) (lf 102258474139676) (lf 7674737355146901635140) (lf 15637815465)) (node (lf 6107553867) (lf 102259816349750) (lf 6107553867) (lf 6107553867)) (node (lf 16175194287) (lf 1022418281220735008) (lf 16175194287) (lf 16175194287))) (node (node (lf 783705509597364358) (lf 95666437718062) (lf 7010609507207108591638) (lf 783705509597364358)) (node (lf 167129056083984) (lf 139646433427484) (lf 167129056083984) (lf 167129056083984)) (node (lf 1761367) (lf 131953878220858) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 124809335308356) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797333) (lf 131953878056967) (lf 7674737335355692335136) (lf 2214797333)) (node (lf 11511025036863824265240) (lf 9298167906335885885470) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610245099679) (lf 131956428505166) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326217) (lf 7969786150348663422988) (lf 3326217) (lf 3326217))) (node (node (lf 53328528793625) (lf 1144037459110920199) (lf 990895283926171696) (lf 53328528793625)) (node (lf 12685090977) (lf 9371981913024715604014) (lf 12685090977) (lf 12685090977)) (node (lf 9076843046387410583718) (lf 138554572243064) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309885) (lf 999889286759481358) (lf 3309885) (lf 3309885)))) (node (node (node (lf 204817) (lf 3408255) (lf 999902481301864468) (lf 204817)) (node (lf 11879669925) (lf 1026922976333217820) (lf 8560262142076933308496) (lf 11879669925)) (node (lf 53331750412365) (lf 16106766390) (lf 53331750412365) (lf 53331750412365)) (node (lf 958515) (lf 936838889090973732) (lf 958515) (lf 958515))) (node (node (lf 11879456911) (lf 98959670804485) (lf 999917874599100438) (lf 11879456911)) (node (lf 12148170915) (lf 8264952079822667284510) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 9298167921729048674362) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007675) (lf 16846143708) (lf 1007675) (lf 1007675))) (node (node (lf 7969822190145161576596) (lf 138546787221509) (lf 990888686051000356) (lf 7969822190145161576596)) (node (lf 12819325099) (lf 6862999539014284247086) (lf 12819325099) (lf 12819325099)) (node (lf 123710025212065) (lf 1008923972329013334) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326231) (lf 999903580276637708) (lf 3326231) (lf 3326231))) (node (node (lf 11476983971) (lf 126451891093511) (lf 990906279042613296) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 837768491972378676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789388457) (lf 1022435872064864268) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440975) (lf 999895883829346318) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 999913476015652878) (lf 155659)) (node (lf 88859811120682653817520134) (lf 139647037456504) (lf 999913478834225208) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 1144013269854961716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 1022407285298987028) (lf 1941707) (lf 1941707))) (node (node (lf 7379454317793767374980) (lf 126452897726492) (lf 6125039690877872898070) (lf 7379454317793767374980)) (node (lf 1433647) (lf 139646433083420) (lf 1433647) (lf 1433647)) (node (lf 1761491) (lf 1135030259721961526) (lf 1761491) (lf 1761491)) (node (lf 1728691) (lf 1022431476434206768) (lf 1728691) (lf 1728691))) (node (node (lf 1728659) (lf 102263641554998) (lf 7969786161343779700768) (lf 1728659)) (node (lf 103916265447589) (lf 837756400163045406) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384969) (lf 1135024762163740748) (lf 14564384969) (lf 14564384969)) (node (lf 1720444884832075838) (lf 7674512144379207122956) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1279055281669775372) (lf 1035945571099918422) (lf 6936768496512700645414) (lf 1279055281669775372)) (node (lf 34638576148527) (lf 1080966176827719726) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859747) (lf 1135026961187274842) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 7010429358823966933006) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3457383) (lf 7674566191972782178324) (lf 1335443)) (node (lf 7046766629) (lf 131953072652316) (lf 999917877149237308) (lf 7046766629)) (node (lf 14564270279) (lf 1080989266974900276) (lf 14564270279) (lf 14564270279)) (node (lf 1974509) (lf 1022420479572934678) (lf 1974509) (lf 1974509))) (node (node (lf 9887797105876965343236) (lf 131951998779397) (lf 999890386807996438) (lf 9887797105876965343236)) (node (lf 131403384938639) (lf 131956696973340) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564237461) (lf 102259816497210) (lf 14564237461) (lf 14564237461)) (node (lf 8523817079) (lf 936852083230507068) (lf 8523817079) (lf 8523817079))) (node (node (lf 118208171548823) (lf 139646903238710) (lf 7305766425083811184672) (lf 118208171548823)) (node (lf 31339772698647) (lf 963857189729648670) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 138546787582028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 990879888347234316) (lf 3195139) (lf 3195139))) (node (node (lf 10671546511) (lf 131956428505093) (lf 999906880556400678) (lf 10671546511)) (node (lf 17114325167) (lf 1080983769014026286) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798886) (lf 1080990369707769956) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227961) (lf 6125039686479826386958) (lf 3227961) (lf 3227961)))) (node (node (node (lf 581639) (lf 3506553) (lf 990888684977258516) (lf 581639)) (node (lf 3959808043) (lf 119852807667740) (lf 999913479639531588) (lf 3959808043)) (node (lf 12249124497688531386436) (lf 102262634922038) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1144046262788341934) (lf 1022425977802244128) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1140973581) (lf 1008901980485435399) (lf 999902481436082198) (lf 1140973581)) (node (lf 11879702673) (lf 6862972508620426952734) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713788950) (lf 8265105217603160948794) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528306077753) (lf 124809335324742) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5972959257) (lf 1135009369739460666) (lf 8560181050895361425440) (lf 5972959257)) (node (lf 12416622761) (lf 9298185920734395400222) (lf 12416622761) (lf 12416622761)) (node (lf 1008928926708973726) (lf 131956696973390) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162383) (lf 7010591487311040937996) (lf 3162383) (lf 3162383))) (node (node (lf 10625473221738958618640) (lf 131956697243748) (lf 999903582692556848) (lf 10625473221738958618640)) (node (lf 12416589985) (lf 1135002771931463726) (lf 12416589985) (lf 12416589985)) (node (lf 57731273498697) (lf 1022395190134030348) (lf 57731273498697) (lf 57731273498697)) (node (lf 3350935) (lf 7010510423617259749390) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598057) (lf 3539327) (lf 999903580813508628) (lf 598057)) (node (lf 12684976269) (lf 1135009369000722460) (lf 122060556402776) (lf 12684976269)) (node (lf 53331750395921) (lf 1008923970718318646) (lf 53331750395921) (lf 53331750395921)) (node (lf 679987) (lf 1044959919126413348) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 98961281417223) (lf 6493992592248802672672) (lf 14026940557)) (node (lf 837768498751226002) (lf 9371756724247253647390) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804116066455) (lf 9371972912422530613306) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056379) (lf 5460875833932270125068) (lf 2056379) (lf 2056379))) (node (node (lf 14698143883) (lf 117656804573262) (lf 990893084097576996) (lf 14698143883)) (node (lf 68723570860085) (lf 9297969756748374245422) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890961617) (lf 1080990368768245846) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408159) (lf 8560172032700990390284) (lf 3408159) (lf 3408159))) (node (node (lf 10773132748219717271556) (lf 1144040758115811430) (lf 999917876343930928) (lf 10773132748219717271556)) (node (lf 11953940561512800755716) (lf 8486340042399976734772) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1049465172316979368) (lf 1022398488803180558) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211601) (lf 7674674275065304383502) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 122060555796494) (lf 77978150488493595035746308)) (node (lf 783718705347707014) (lf 86866519113756) (lf 122060556140600) (lf 783718705347707014)) (node (lf 4899528773) (lf 9298122882434240004148) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 1022420479438716948) (lf 1958091) (lf 1958091))) (node (node (lf 1155211) (lf 8053293063) (lf 7969714098252183502870) (lf 1155211)) (node (lf 34637904994319) (lf 1135024762163740700) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698602707) (lf 125352379449398) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 1022420481854636088) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182836929063844724740) (lf 123151745204229) (lf 6936804522011184791584) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 963857187447865374) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272217) (lf 1026943867054456908) (lf 15101272217) (lf 15101272217)) (node (lf 17114718399) (lf 8559955859918876213260) (lf 17114718399) (lf 17114718399))) (node (node (lf 34636831121431) (lf 117656804851798) (lf 6936804525309719674918) (lf 34636831121431)) (node (lf 69823216705583) (lf 131953072898094) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280612) (lf 9298185957018279116896) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244337) (lf 990873291411587086) (lf 3244337) (lf 3244337)))) (node (node (node (lf 106501) (lf 3359083) (lf 8560009907512451268628) (lf 106501)) (node (lf 11342766245) (lf 98961147199516) (lf 990900782423916606) (lf 11342766245)) (node (lf 15638012101) (lf 9371981916323250487348) (lf 15638012101) (lf 15638012101)) (node (lf 8523735143) (lf 124809334931478) (lf 8523735143) (lf 8523735143))) (node (node (lf 43433863667727) (lf 86870479274014) (lf 990888685111476246) (lf 43433863667727)) (node (lf 8781505959783715651726) (lf 131956831207452) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16443482261) (lf 1035930175722324026) (lf 16443482261) (lf 16443482261)) (node (lf 8523800679) (lf 124809469460540) (lf 8523800679) (lf 8523800679))) (node (node (lf 963853893275631750) (lf 102259816349703) (lf 999903581618815008) (lf 963853893275631750)) (node (lf 93696104703966975552176150) (lf 1080983767940284446) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 138553499295962) (lf 1035945568885194830) (lf 138553499295962) (lf 138553499295962)) (node (lf 3482023) (lf 7969732107153134878732) (lf 3482023) (lf 3482023))) (node (node (lf 14966579343) (lf 123153356161029) (lf 990910676418101286) (lf 14966579343)) (node (lf 140200551768223) (lf 1008901982096457774) (lf 140200551768223) (lf 140200551768223)) (node (lf 131407277777095) (lf 1135039062794535012) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359035) (lf 7010483402019495477262) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1630343) (lf 3391869) (lf 7674674278363839266836) (lf 1630343)) (node (lf 1400995) (lf 16106569756) (lf 7969930297422576746566) (lf 1400995)) (node (lf 44535523106831) (lf 123151745384502) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177937) (lf 124809469231136) (lf 16175177937) (lf 16175177937))) (node (node (lf 2214731789) (lf 131953073381422) (lf 7305793441184017317910) (lf 2214731789)) (node (lf 1974449) (lf 8412499010814847860766) (lf 1974449) (lf 1974449)) (node (lf 119311441748167) (lf 9298122885732774887482) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466164280) (lf 124809335406672) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393367) (lf 123151745384453) (lf 8560226086891635212320) (lf 12416393367)) (node (lf 94905178124558541550665770) (lf 9371981904228622581790) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1144036915530088606) (lf 139654083887182) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3195157) (lf 999900281741705228) (lf 3195157) (lf 3195157))) (node (node (lf 10805829785) (lf 1144039658134208517) (lf 990899681972748336) (lf 10805829785)) (node (lf 855787295642878112) (lf 98961281433652) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 13282128667113555558440) (lf 1022407284762116108) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342661) (lf 990883187016384526) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384583) (lf 86870478536732) (lf 990899680093700116) (lf 1384583)) (node (lf 12685025421) (lf 16106749980) (lf 12685025421) (lf 12685025421)) (node (lf 123159329702032) (lf 117655797940278) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007267) (lf 1022421580158320678) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 1026919680013271092) (lf 999889287967440928) (lf 1204243)) (node (lf 33538930286613) (lf 981871586225602590) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076770979996205891734) (lf 9371981919621785370682) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436586065756220) (lf 6789041407241773760524) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 102265185779850) (lf 126450682937349) (lf 990895283120865316) (lf 102265185779850)) (node (lf 1423205656064065564) (lf 95662746550318) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 15101304993) (lf 1135024762164019286) (lf 15101304993) (lf 15101304993)) (node (lf 3178785) (lf 7969930265536739541004) (lf 3178785) (lf 3178785))) (node (node (lf 99517145063587) (lf 16107233400) (lf 7010609525898806263864) (lf 99517145063587)) (node (lf 1026930679425286276) (lf 9371783757939645825076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893003) (lf 1022408384407977998) (lf 893003) (lf 893003)) (node (lf 3424599) (lf 7674692289463813898254) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 6789077440436839301140) (lf 1597573)) (node (lf 1035923583015338118) (lf 86869471903772) (lf 990896384243122236) (lf 1035923583015338118)) (node (lf 5436416069) (lf 9298140896832749518900) (lf 5436416069) (lf 5436416069)) (node (lf 2056363) (lf 1022431474555158548) (lf 2056363) (lf 2056363))) (node (node (lf 11476787339) (lf 139646432673799) (lf 999889287296352278) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 119854821228572) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14564352197) (lf 126451891093558) (lf 14564352197) (lf 14564352197)) (node (lf 7852564533) (lf 1022435875017654328) (lf 7852564533) (lf 7852564533))) (node (node (lf 810731505810817156) (lf 16107216950) (lf 999900283083882528) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 86869472280606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 190223699632210) (lf 1144037459110920268) (lf 190223699632210) (lf 190223699632210)) (node (lf 2089201) (lf 7969669056758351577100) (lf 2089201) (lf 2089201))) (node (node (lf 1288063580436160526) (lf 131956026155098) (lf 7010609516003201613862) (lf 1288063580436160526)) (node (lf 69823216672799) (lf 131953072914478) (lf 69823216672799) (lf 69823216672799)) (node (lf 130307497435301) (lf 9298194964217533874272) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424565) (lf 6124994650483552600078) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155205) (lf 3424627) (lf 7674584206371291693076) (lf 1155205)) (node (lf 11879653541) (lf 131953475354652) (lf 999913479236878398) (lf 11879653541)) (node (lf 8560262142083443769540) (lf 1135006070466347060) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735087) (lf 1044959918186889238) (lf 8523735087) (lf 8523735087))) (node (node (lf 96217938927759) (lf 810743599364210734) (lf 7674674279463350894614) (lf 96217938927759)) (node (lf 1369121227842846736) (lf 16107110428) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1098999269854691476) (lf 1144016568389828666) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7986798647) (lf 124809335259198) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910037) (lf 1008908580172857402) (lf 7969876233336327274528) (lf 1677910037)) (node (lf 66524279136297) (lf 8412724190796216795166) (lf 66524279136297) (lf 66524279136297)) (node (lf 140202833862871) (lf 1144031961552699470) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211529) (lf 999890386136907788) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 1135030259721961477) (lf 8560118009296671146032) (lf 1318945)) (node (lf 12819308705) (lf 1026916380605972526) (lf 12819308705) (lf 12819308705)) (node (lf 135805189808295) (lf 1135039062928752742) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506491) (lf 999887087736193038) (lf 3506491) (lf 3506491)))) (node (node (node (lf 335879) (lf 3506557) (lf 7010609506107596963860) (lf 335879)) (node (lf 12550791339) (lf 102259682131996) (lf 8560262136579375169606) (lf 12550791339)) (node (lf 12322920481182758518798) (lf 139646433067062) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16174948529) (lf 1022413883442593828) (lf 16174948529) (lf 16174948529))) (node (node (lf 5436088337) (lf 1144009971319816197) (lf 999907978994302998) (lf 5436088337)) (node (lf 3691421747) (lf 9371729702649489375262) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 8412724206189379584058) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496542763149099064) (lf 138003475005528) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14563877013) (lf 126452897726540) (lf 122060555943968) (lf 14563877013)) (node (lf 11585104751532957909034) (lf 1134993975838441502) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 193520556769312) (lf 1080983771698380886) (lf 193520556769312) (lf 193520556769312)) (node (lf 3211543) (lf 999902480764993548) (lf 3211543) (lf 3211543))) (node (node (lf 2617548835) (lf 131956831207429) (lf 990900781484392496) (lf 2617548835)) (node (lf 13356277955) (lf 98964100005940) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404901) (lf 1022420478901846028) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342663) (lf 7010555459613533536270) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384581) (lf 102263641554972) (lf 990900779605344276) (lf 1384581)) (node (lf 15906152589) (lf 117653516173340) (lf 15906152589) (lf 15906152589)) (node (lf 1080987069898621072) (lf 1026940568519524406) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023651) (lf 124809335062566) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 98965107179572) (lf 7969741125347505913888) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 86869472100382) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348809) (lf 1135009369001230394) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549821) (lf 990869992742436876) (lf 16980549821) (lf 16980549821))) (node (node (lf 119859250872458) (lf 8926462030) (lf 7674728330355460833316) (lf 119859250872458)) (node (lf 12685107381) (lf 95665565122606) (lf 12685107381) (lf 12685107381)) (node (lf 15101206689) (lf 1008926171352268890) (lf 15101206689) (lf 15101206689)) (node (lf 3178789) (lf 122060555780108) (lf 3178789) (lf 3178789))) (node (node (lf 12148088997) (lf 138554572333180) (lf 999902483717783608) (lf 12148088997)) (node (lf 98531217785703672605851654) (lf 131953475551284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909355) (lf 1022421578547707918) (lf 909355) (lf 909355)) (node (lf 3227993) (lf 7231979438893234110478) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 999907978457432078) (lf 90119)) (node (lf 56628540203047) (lf 138547525812344) (lf 990900782021263416) (lf 56628540203047)) (node (lf 127008023044291) (lf 131953475567668) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 1044959917650018318) (lf 1958125) (lf 1958125))) (node (node (lf 1384601) (lf 119855827861532) (lf 999917874464882708) (lf 1384601)) (node (lf 1062952877965000844) (lf 16106766364) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 6107586627) (lf 1035951066443415606) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 1022421580829409328) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 1144013269854748679) (lf 6936768493214165762080) (lf 12013723795)) (node (lf 103915996995749) (lf 8264979101420431556638) (lf 103915996995749) (lf 103915996995749)) (node (lf 103972048137830297584074776) (lf 1026938369496236108) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1720444884832141422) (lf 6789068428839538032652) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 33537050976269) (lf 1008923973201428566) (lf 8560226089090658467876) (lf 33537050976269)) (node (lf 2072765) (lf 8264979110216524578862) (lf 2072765) (lf 2072765)) (node (lf 1876195) (lf 131956026048602) (lf 1876195) (lf 1876195)) (node (lf 3211559) (lf 6124985643284297842702) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3359079) (lf 6125039689778361270292) (lf 1204363)) (node (lf 7046766631) (lf 95662746484764) (lf 990906279847919676) (lf 7046766631)) (node (lf 7047159881) (lf 1008905280631341108) (lf 7047159881) (lf 7047159881)) (node (lf 7315693645) (lf 1022405086409916438) (lf 7315693645) (lf 7315693645))) (node (node (lf 42333143965709) (lf 86870478929950) (lf 7674593214670058078230) (lf 42333143965709)) (node (lf 131403519221903) (lf 123153356161052) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443482329) (lf 138546787582006) (lf 16443482329) (lf 16443482329)) (node (lf 16443547829) (lf 1022421581634715708) (lf 16443547829) (lf 16443547829))) (node (node (lf 84023517438318590189256710) (lf 138546787041285) (lf 999902482107170848) (lf 84023517438318590189256710)) (node (lf 31339772796951) (lf 1134993975838097438) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832853195) (lf 16107110476) (lf 14832853195) (lf 14832853195)) (node (lf 1974497) (lf 7010483400919983849484) (lf 1974497) (lf 1974497))) (node (node (lf 14966595743) (lf 1026943869403299936) (lf 7674701309857208188966) (lf 14966595743)) (node (lf 12819325087) (lf 963865985822670894) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 1135030259722158176) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 7674521152677973508110) (lf 3522871) (lf 3522871)))) (node (node (node (lf 122887) (lf 3424633) (lf 6936768486617095995412) (lf 122887)) (node (lf 15637881001) (lf 5100716060) (lf 999907982081310788) (lf 15637881001)) (node (lf 14698504387) (lf 1008908577555300406) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 1022420480244023328) (lf 17114718439) (lf 17114718439))) (node (node (lf 783713206245908614) (lf 95666571952174) (lf 7674692293861860409366) (lf 783713206245908614)) (node (lf 1450159) (lf 1144052852273938460) (lf 1450159) (lf 1450159)) (node (lf 48934106587159) (lf 102262635085882) (lf 48934106587159) (lf 48934106587159)) (node (lf 139654554501334) (lf 124809469526084) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 3825410069) (lf 131953878687802) (lf 7969885240535582031904) (lf 3825410069)) (node (lf 94300641405253634983526424) (lf 9371954882630858309662) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 140202699612319) (lf 123153356161102) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195149) (lf 990888684440387596) (lf 3195149) (lf 3195149))) (node (node (lf 53328528793617) (lf 1144037459715145824) (lf 999902483180912688) (lf 53328528793617)) (node (lf 1548473) (lf 131953073258542) (lf 1548473) (lf 1548473)) (node (lf 9076870067985174806694) (lf 139654083887224) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211583) (lf 6494001589552452780046) (lf 3211583) (lf 3211583)))) (node (node (node (lf 335889) (lf 3441023) (lf 8560136008302017871892) (lf 335889)) (node (lf 11879669901) (lf 1035930175722176540) (lf 122060556337232) (lf 11879669901)) (node (lf 53331750412361) (lf 8053702710) (lf 53331750412361) (lf 53331750412361)) (node (lf 974947) (lf 1022431475628900388) (lf 974947) (lf 974947))) (node (node (lf 14026940559) (lf 98964972601396) (lf 122060555862038) (lf 14026940559)) (node (lf 12148170899) (lf 1080962877219045406) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 9371954898024021098554) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072827) (lf 127558584336488) (lf 2072827) (lf 2072827))) (node (node (lf 12550660243) (lf 138547525812300) (lf 8560081973902582349860) (lf 12550660243)) (node (lf 9224227824150620029098) (lf 8264952088618760306734) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101321433) (lf 9371954913417183887446) (lf 15101321433) (lf 15101321433)) (node (lf 3391773) (lf 8560145011103226118156) (lf 3391773) (lf 3391773))) (node (node (lf 12013854883) (lf 1135033558256893957) (lf 999913478297354288) (lf 12013854883)) (node (lf 1613893) (lf 7896044232040197341236) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461640) (lf 124809334849548) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457359) (lf 6936804512115580141582) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 286731) (lf 3539291) (lf 8560226076996030562318) (lf 286731)) (node (lf 88859811120685952419553286) (lf 1144052852743716988) (lf 8560226100085774745656) (lf 88859811120685952419553286)) (node (lf 1035945575462789254) (lf 8043744285419708792884) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941675) (lf 1022408384810631188) (lf 1941675) (lf 1941675))) (node (node (lf 1138699) (lf 16107216924) (lf 6493974572352735019030) (lf 1138699)) (node (lf 34637904994343) (lf 1008923970718318620) (lf 34637904994343) (lf 34637904994343)) (node (lf 1794259) (lf 1144037459110920246) (lf 1794259) (lf 1794259)) (node (lf 9224480056518695862450) (lf 124809335144496) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 5234933767) (lf 990888685782564896) (lf 1220629)) (node (lf 103916265447573) (lf 9297996769550045495326) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384921) (lf 1144031961552699468) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529086) (lf 7969660049559096819724) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1279055281468375052) (lf 131955757719638) (lf 990888686185218086) (lf 1279055281468375052)) (node (lf 34638576148511) (lf 837765196256067630) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 1144034160576233562) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 7305577264003856629774) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 3178857) (lf 7969714097152671875092) (lf 1597587)) (node (lf 3825606697) (lf 95665565057052) (lf 122060556173372) (lf 3825606697)) (node (lf 15638012103) (lf 1026919679140855860) (lf 15638012103) (lf 15638012103)) (node (lf 16980484325) (lf 1022425977131155478) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731940491) (lf 131951999623198) (lf 8560036930209727168534) (lf 9731940491)) (node (lf 7010555477762724118670) (lf 125352379449372) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16443449493) (lf 963872580610654266) (lf 16443449493) (lf 16443449493)) (node (lf 8121147495) (lf 1022431477239513148) (lf 8121147495) (lf 8121147495))) (node (node (lf 118208171532435) (lf 139646432886791) (lf 7674701306558673305632) (lf 118208171532435)) (node (lf 34638307581975) (lf 9371909846634584522782) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 139646433427532) (lf 15101305051) (lf 15101305051)) (node (lf 3227907) (lf 999887087601975308) (lf 3227907) (lf 3227907))) (node (node (lf 12819095703) (lf 131956428808288) (lf 999907980068044838) (lf 12819095703)) (node (lf 17114325151) (lf 8412724199592309817390) (lf 17114325151) (lf 17114325151)) (node (lf 108203214755541699262988326) (lf 1035953266674679908) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3277113) (lf 6493974567954688507918) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1171591) (lf 3187075) (lf 999895884231999508) (lf 1171591)) (node (lf 3959775267) (lf 123151745204252) (lf 8560226106682844512324) (lf 3959775267)) (node (lf 12248998395249496195084) (lf 1135009369000722486) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175194345) (lf 1022431475360464928) (lf 16175194345) (lf 16175194345))) (node (node (lf 2214731791) (lf 1026916381612605486) (lf 7674701301061115166742) (lf 2214731791)) (node (lf 16174686383) (lf 783713201815928862) (lf 16174686383) (lf 16174686383)) (node (lf 12618104419557713690646) (lf 8486466146488078221370) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66528305946681) (lf 124809469542470) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5973155865) (lf 1144016568860000314) (lf 7969930276531855818784) (lf 5973155865)) (node (lf 12416622745) (lf 9371972897029367824414) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194654) (lf 131956831207502) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3211535) (lf 7231952416195958210572) (lf 3211535) (lf 3211535))) (node (node (lf 87046200935750735069642768) (lf 125352379449349) (lf 7305793455477668479024) (lf 87046200935750735069642768)) (node (lf 1515697) (lf 1144009971320422446) (lf 1515697) (lf 1515697)) (node (lf 66527500755017) (lf 1022398488668962828) (lf 66527500755017) (lf 66527500755017)) (node (lf 3547567) (lf 7305658328797149446158) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014184452) (lf 8926117895) (lf 8560145015501272629268) (lf 79791760605869320014184452)) (node (lf 12685025445) (lf 1144016568389681180) (lf 1044956074325377112) (lf 12685025445)) (node (lf 12396576851988690042896) (lf 1026938369496236086) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 111830139851395718072385586) (lf 1022413883576811558) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027071633) (lf 98965106835508) (lf 7010501426313609642016) (lf 14027071633)) (node (lf 1482805) (lf 837756396002263070) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 1080990366889197626) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 5903597691702104670220) (lf 2072701) (lf 2072701))) (node (node (lf 14698373279) (lf 119855693643854) (lf 8560118002699601379364) (lf 14698373279)) (node (lf 68723570860061) (lf 9371756733043346669614) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101305049) (lf 131955757613142) (lf 15101305049) (lf 15101305049)) (node (lf 3440927) (lf 7674737324360576057356) (lf 3440927) (lf 3440927))) (node (node (lf 10773348921001831055364) (lf 1144040757645852679) (lf 122060556075056) (lf 10773348921001831055364)) (node (lf 13490495683) (lf 1080966177230372916) (lf 13490495683) (lf 13490495683)) (node (lf 1080992019110232232) (lf 1022399588314824718) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3244369) (lf 990893082621181966) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1044956069359321102) (lf 1138821)) (node (lf 8486285992611741450374) (lf 86866653331484) (lf 1044956072177893432) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 9371909858729212428340) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 1022421578950361108) (lf 1958059) (lf 1958059))) (node (node (lf 11476770955) (lf 9060679708) (lf 990879889018322966) (lf 11476770955)) (node (lf 34637770743823) (lf 1144031961552699420) (lf 34637770743823) (lf 34637770743823)) (node (lf 14430134467) (lf 1135032458745249846) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 1022421581366280248) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182836931263069331460) (lf 123154362794038) (lf 7010591498306157215776) (lf 10182836931263069331460)) (node (lf 134702322458773) (lf 1008893184392658974) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905540248) (lf 131956428505164) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114587327) (lf 6493929530858903093260) (lf 17114587327) (lf 17114587327))) (node (node (lf 34636831121423) (lf 1135024762902249558) (lf 7674674288259443916838) (lf 34636831121423)) (node (lf 69823216705567) (lf 1135002771931103278) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076771388835266596) (lf 9371972933313251541088) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260721) (lf 999880490666328078) (lf 3260721) (lf 3260721)))) (node (node (node (lf 172037) (lf 3457387) (lf 6493992585651732906004) (lf 172037)) (node (lf 11879653543) (lf 98961281417244) (lf 999907981678657598) (lf 11879653543)) (node (lf 14564335817) (lf 131953475911732) (lf 14564335817) (lf 14564335817)) (node (lf 7449927759) (lf 138003474464790) (lf 7449927759) (lf 7449927759))) (node (node (lf 81604190059559036492267526) (lf 1134993976576671774) (lf 999895884366217238) (lf 81604190059559036492267526)) (node (lf 8781505959783715618958) (lf 126451891093532) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443285653) (lf 131953878204474) (lf 16443285653) (lf 16443285653)) (node (lf 8523800663) (lf 1044959920737026108) (lf 8523800663) (lf 8523800663))) (node (node (lf 963857191877664902) (lf 102263641718842) (lf 8560145022098342395936) (lf 963857191877664902)) (node (lf 93696104730988573316399126) (lf 981871588239163422) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123710025195735) (lf 131955757334606) (lf 123710025195735) (lf 123710025195735)) (node (lf 3514795) (lf 6789149493632830849036) (lf 3514795) (lf 3514795))) (node (node (lf 14966841503) (lf 123154228772960) (lf 122060555993126) (lf 14966841503)) (node (lf 1144019321196232862) (lf 9298167915131978907694) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108608413863) (lf 1144046262049292388) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391803) (lf 7674566188674247294990) (lf 3391803) (lf 3391803)))) (node (node (node (lf 57349) (lf 3416479) (lf 7969822183543728963604) (lf 57349)) (node (lf 1532075) (lf 8053506076) (lf 999913479773749318) (lf 1532075)) (node (lf 12322920481182758551622) (lf 125351037075510) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175145169) (lf 138003608764448) (lf 16175145169) (lf 16175145169))) (node (node (lf 3288473613) (lf 95665565057029) (lf 990899680227917846) (lf 3288473613)) (node (lf 16174686377) (lf 1080959578684112926) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881991) (lf 9371909862027747311674) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466033208) (lf 124809469624400) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563877015) (lf 123154362794060) (lf 990910676015448096) (lf 14563877015)) (node (lf 11585104751533025091634) (lf 131951999516702) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1843297) (lf 138546787582030) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 7674692288364302270476) (lf 3227925) (lf 3227925))) (node (node (lf 10805829777) (lf 1144039658604183652) (lf 999906881227489328) (lf 10805829777)) (node (lf 4765294659) (lf 1008905279020384308) (lf 4765294659) (lf 4765294659)) (node (lf 108807751456828358694338600) (lf 1022408384273760268) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162439) (lf 999890386271125518) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646727) (lf 3624108037) (lf 999906879348441108) (lf 1646727)) (node (lf 15906250893) (lf 8053686300) (lf 15906250893) (lf 15906250893)) (node (lf 131955422724240) (lf 1135024762163740726) (lf 131955422724240) (lf 131955422724240)) (node (lf 2007251) (lf 1022425978204897318) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 1035926877187244037) (lf 8560027928508030550048) (lf 1543675923)) (node (lf 31339638464533) (lf 1008893184392478750) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 131953878564922) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436586065690684) (lf 7010402336126691033100) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 119857371824266) (lf 16107216974) (lf 7674701308757696561188) (lf 119857371824266)) (node (lf 12685107381) (lf 1008901980485500974) (lf 12685107381) (lf 12685107381)) (node (lf 15101272273) (lf 1144031961552978006) (lf 15101272273) (lf 15101272273)) (node (lf 3211553) (lf 990906276626694156) (lf 3211553) (lf 3211553))) (node (node (lf 12148056227) (lf 138554572242949) (lf 7674692312553558081592) (lf 12148056227)) (node (lf 1630279) (lf 98961281613876) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 1022413881966198798) (lf 892971) (lf 892971)) (node (lf 3473751) (lf 7969840194643703595022) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 6936651393026784149524) (lf 1138823)) (node (lf 1384489) (lf 1134993975837704220) (lf 999903583497863228) (lf 1384489)) (node (lf 5973286981) (lf 9371927873127721943092) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 1022435872601735188) (lf 1663147) (lf 1663147))) (node (node (lf 13624270987) (lf 139647037456412) (lf 6789149499130388987926) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 1144034160575987740) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564352149) (lf 1144040757645852726) (lf 14564352149) (lf 14564352149)) (node (lf 16980549861) (lf 124809335210040) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 16106569735) (lf 7010609512704666730528) (lf 1237015)) (node (lf 9002839869819446395028) (lf 1134993975838081054) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 190223699632202) (lf 131956696973388) (lf 190223699632202) (lf 190223699632202)) (node (lf 2089185) (lf 990874390789013516) (lf 2089185) (lf 2089185))) (node (node (lf 1288063580368977934) (lf 131956025802759) (lf 7674692302657953431590) (lf 1288063580368977934)) (node (lf 69823216607263) (lf 95665565319214) (lf 69823216607263) (lf 69823216607263)) (node (lf 9003074085041039229124) (lf 9371981940512506298464) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522869) (lf 6493929531958414721038) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1220741) (lf 3506547) (lf 6936723450620822208532) (lf 1220741)) (node (lf 12416524453) (lf 98964099989532) (lf 990910678028714046) (lf 12416524453)) (node (lf 1663051) (lf 1144013269855305780) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 1022407286104293408) (lf 7449731119) (lf 7449731119))) (node (node (lf 96217938911371) (lf 95666571755566) (lf 7969822184643240591382) (lf 96217938911371)) (node (lf 167129056133160) (lf 138554572242972) (lf 167129056133160) (lf 167129056133160)) (node (lf 1098997070428668052) (lf 963872580610670650) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7986667575) (lf 138003474792510) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797335) (lf 1035930175722176517) (lf 990899680899006496) (lf 2214797335)) (node (lf 66524279136281) (lf 8486511167091189219358) (lf 66524279136281) (lf 66524279136281)) (node (lf 123710025162911) (lf 131956025802830) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227913) (lf 6936768482219049484300) (lf 3227913) (lf 3227913))) (node (node (lf 18144022470681) (lf 1135030259721961479) (lf 7010609521500759752752) (lf 18144022470681)) (node (lf 1564857) (lf 9298185929530488422446) (lf 1564857) (lf 1564857)) (node (lf 9076870068535266394310) (lf 1144046262183510118) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522875) (lf 8560009904213916385294) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598023) (lf 3539325) (lf 7674692292762348781588) (lf 598023)) (node (lf 11745452171) (lf 102259816349724) (lf 122060556255302) (lf 11745452171)) (node (lf 12322920480632667160590) (lf 117653516173366) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8892402629997261095088) (lf 1022418281489170468) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5436219409) (lf 1144009971790233646) (lf 990906277297782806) (lf 5436219409)) (node (lf 3959857203) (lf 810734797969588254) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 8486511182484352008250) (lf 119311441649815) (lf 119311441649815)) (node (lf 1024123) (lf 124809469689944) (lf 1024123) (lf 1024123))) (node (node (lf 12416458905) (lf 16107216972) (lf 1044956070567280672) (lf 12416458905)) (node (lf 12819341499) (lf 1144001175227400222) (lf 12819341499) (lf 12819341499)) (node (lf 193520556703776) (lf 981902374564741206) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227927) (lf 8560136003903971360780) (lf 3227927) (lf 3227927))) (node (node (lf 11208532131) (lf 131956831207431) (lf 999907980739133488) (lf 11208532131)) (node (lf 13624713411) (lf 1135006070465806388) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404873) (lf 1022424876948422668) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391821) (lf 7674638246268285353998) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1646725) (lf 9060319260) (lf 999907978860085268) (lf 1646725)) (node (lf 15906349197) (lf 119852807864348) (lf 15906349197) (lf 15906349197)) (node (lf 1728595) (lf 131956025802806) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 124809469280294) (lf 2023635) (lf 2023635))) (node (node (lf 1220755) (lf 1135006071070359604) (lf 990883188224344096) (lf 1220755)) (node (lf 93091568007182266614972436) (lf 1134993975837900830) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526963769431) (lf 1144016568390189114) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980484317) (lf 999877191997177868) (lf 16980484317) (lf 16980484317))) (node (node (lf 981886983952547978) (lf 9060679758) (lf 7969876235535350530084) (lf 981886983952547978)) (node (lf 139100906021045) (lf 1135002771930923054) (lf 139100906021045) (lf 139100906021045)) (node (lf 8302034753247350751392) (lf 9371954915616207143002) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195173) (lf 1044956069225103372) (lf 3195173) (lf 3195173))) (node (node (lf 15369314469) (lf 139654083944574) (lf 7674701319752812838968) (lf 15369314469)) (node (lf 98531217821732469624815622) (lf 98964100186164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811083) (lf 1022425976594284558) (lf 811083) (lf 811083)) (node (lf 3277145) (lf 990896381156114446) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p32220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5e216bc2d905ae02329b6c2c926d7191415a44c38282053c26644bb897619dc26153698386157a1f1c3e307ba12e29b3c7bf0f9e203a9b2c6e50722206a94dc55f253620129a9c6bf26a51fd642487f4a4eb123c93a52b38dca4aca9b1c7cf0f7d4d8616382b0a5ef0b1c15a482d907620b2430c6e507224bda384c8610f6a1b84384866b06a94d7e6d68852a6bb1b9428f535ba61a18829acc85710294c9e9938c3e8fc7214c43187e2a5f3160c97c53398c5a30da998d33126714d5e35a86350e0d4ce63709338a6ab0394061535382460cda9a8c3f90b554c3e378930ea69f10d4046451b8902146a9a6c77b26971d0403747ad90821eb23d8c8110f614d1624084cc906f142c9a247398e721c1a302c8370c094d2632282b0a56f126c01947338e66215239cc6e310c2219439c873310a6201c95b53078dc6110c3149306a68f09743105345891a13ca9a1c6790d1a12f29a0c6ed04ba0ec432583670d021c6299fc86310094c3e371851f0a3a17ec987470d8dc21c3299ec0850112076a99dc3c324854ce640d8bdca66f18ec3865335a5361f8a999c0b52001206e35c870a8de31b7c43088650e721ccc42988070de11cde39b881aa5cf01bc973834a8de3147c28e85f50cc61bc2998c39d17b94cbe0828138a65b081c8d5532b8e0a1ca2994c6a109794c9e38e8c3689271244249803289ef1bb41d9871889e313dc33f84f0a64b18f437086b907361c22991c6e10de24bf4990c6e10d6a18d438445b18b0616c298fc23b046a168298ec5890b1a085a41ac739106a181237cc6f90c0a214c4318834901b1cdc406531b8c524c6637093170de24a8e4298739100a21849515317888a18ec37086610cc61c1c23c851aa62b215c4035313814605c4223803288f311e44035311805e05da97dd2fb10cd4c3e3348706a61b162c2c68032a6171adc38347e190761f82984c233045a45a2983c8650e66201c430873910a61bc4331851aa60b1b8438453038b0e1a7c31785a0a603079c10e52ff8b0e18c496b52fda5de218297dc84910554be61fc85b0a54f4a9c38752f785c20d5297ac24d05c20d72979c6df0de11c1e3708706a5e32014977c86310a50a76370870f25da0a723c7c83b0f1d4bb63c7883b10d14bae10a864904314ba602982150c924b02973c7af0e8320e43a052e587ba102a191c041046a077c1014319863219e4191410381aa0732080c10302021a3a971c2e306cd456e2158476a28f1a0434684ee89a7134c26c868ea28b45148a38417229d45568aa915b084a453a8aac427084645528a2c419084645122ddc5890b761882970c6a906394b7e2c3858b07e94b7696b86210dd605fa96cc237046a0a0a8a1d2d9228610748aa52dba5b6105c20a913aa5b7451420e9138a5b31094210913aa5af1bb412b8620a5ab088c1189102a5a7014c11c808ca5a303fc08e52cf845e0d12966c17502ee0d942958620a58703fc0ad811c89cf08a4007800103da4b0c15e44e389ce138c34752cb80aa10bc04652c9807a4b12963c10d091e05da962c0ff06220472961c7930eff21443bf52c1846a014c0ef821885430a8495fc053046e086a3ebc84f0fad4af61ae819f0f6f1edc42b876ca5771ce442986f8a5731b7c3da87bd0e721cdc429880d256f147428f86630bea1be295ac393016a0672959c35b0cda1482950c6e10d720e74387527f907a21243dc527d82d205b40194dad90c61ed222bd27d1b0a36b45a884571b7d1cd637082e10d720d74948870888af353c31d816f19de155c691847308ca110493f81b10a464a842a290df10c221a46b687390e6a204c3f3855b0992115a93fcd2308ca499c298927ea537218c409527f8c762ad43708dbd253649fc42a870708f31ccc432447388e6021423c52b188ca1104228529b86de4a6a957c4650abd4ab637087b70f7a1ccc39b8865101a1c1c2fd851ea55718cc1c38286a5531b841ca863d049a1c34953d29106b14a9617183208b3f161c2cf52a38dc218ec22287070cd2146a950c6e10a8a35b46a786b70c761c1a94fd283102536b66d68dbaa53b048c0cd529b8dee18a469152978dc21c2c38686610be61bca945c6e125161ce442986f50cc21994385835725232194947c8570f6d4a2e37087b510c20d5c335870aa4f30b7c1aa4dad9b7e4a3c6df86ad0dc21c2c93c8cef252e36b46de86e70d424a2c94852979b5a0dec6de52799b5a36f46df86ad0dc20e5c38588650e661edc93c836906ae0b7c1c48c32a4f34a5c6df86ad0dc20e5c38588650e661edc93c8356a53311942ad52979b7e1ab437083970e1636b46de928b252a30cc1b58ab4a517219439988070a62348c9458d84a52b1a8c949c6e7252318cc3814dad9b7e1ab43708dad10a61ce4430870b251f0e7464d4dad8d2636fc37086f10dea188c3128dad251e33bc1b78ab4a51f095c947836906c62ad41b88c330d4e080414183bb06354a3e376836906ce0b8c55a837118654a363708805100e1ce4399885310ca1bc42f98706a517110c28f52898dda095c1b3527da4fa348a943c6930c521bca942c2e904314a0e4318860a5031a84381527f8d5a36ea93ecdbf08861b8c93e88650e66201c28f527d99361ae4383863b1a9d49ee39b886aa4f30b8464d527787c2104293ac5310a5917a622083f908ad179e2f3808b0bd1) (ReplayFast.packedGroup 6 0x4f6e9ed851ea7cb026c06453e3820204729f0c0db27bf1cf49eec79905854f6e97886f2a7b304a49ebc75b0e614f56352859ea7a71a7c2cf535581364d529e8c09b01850b36082817485970b34165808ca79f123c29653cd8c524bca9e5d2f10de917a623285e8a78b09349e253c98d264f1e314939b25e24bca9e2c36f0de64f0e9af8358a78303bc0ed53b989ae145a9d6c7370ab54e6e24093918886148237cc6df049a0dbc37c45eb848a17aa9c7c4450a414e0e16982d101194d460828130a5eb110c28f52ed8e7a1e6416252cd8c524c8a962c537257b125429652bb89fe1b4a339c24d06b9168e2c3859f0b4619cc1328620a56709142f7528b81ca031a93cc3dd081941be0db92cc90c701349dc48578dbe4e3a428c6e52579213e2c393ac9093110c959429d8c7a0a72423c39925d9210635d9350907f0dbc945473587221cd22f4c6370bd11c3e2c1870e90771b9493c483980924e0a419c583272120c6316939a904f18b495d48218dc241ba28dc6e30a3520761c692f490371b8440d481182b64b122d7c5830b5d0d6637283588b2716042c94111806e04422d5c5830b5507be01c81ee83e300e40f841ed807207b21f4c03b07d10fae01d83ea815b00d405640a9806a02a2055c035015504a60248128824f0124093412b809204aa092c0490249045601b8114816f011c05b40b9808e02e205dc0470175082e025820a841b012c10642098096082208bc037022d0fb601d83ec83e700e40f9420f8096083a089c03702250ff602683fc87ff01341ff43fb809a0fea385c6e10e1516b62c185ac8ecf215c3b347df90ae1f7a401c85710411fce43188268f1720e43c5474b90721d2a3cbc8390f2d1cbe420872e8f9f2104418478990821e223afc8410ebd1d5e42087568f4f1f3c3d3479f8f9e1e7a3b9c7cf0ee51dae3e7876a8ee320743b84769903a1da2302c83b0c091f3642488468f3b21243ce448b8f9a122a3eac7cd0fa91fc63e688028fbb1f343f847d18f9a1f723e2c81110651f0640887c48f3320443cc478d90221e323c1c8110f051cb6428872c8f0b21443e8474590a21f02395c84f0e551d0e42787848cdf20fc337448b8fe6122a037c74500dd1cf63a1806e8e771cf403747318e7601ba00ac73100291cbe39780148e5b1cb400a53bf872a4a9e31e86e1049a4a9a3dfc7bf0f9e21b4982480790ca215c4038520a66f1b8499b43558dca0d521aec6e506b90d5e372835686b71b941ad46f78dbe1bda943c6df250d147e371851e8a3b1b8c28e45218dc614822cac5810b29165e2c08596a76b01549da53a58b164e929c0c05127014d5602793549057162441553bd84a64db2980c05326014ba611a92e8a5d7014c97552818dce4a0298fc587263d4b9602a92e4a65f014499753bb8c764c2a971c6ed25c54b0e01f92c2a5a300fc96852c982b64b2210ac0530429085e02982168433014c10c421d80a60872206c0550819104602a841088170154205440980aa1022207c055081d49de02a92768e331ba438c421b80a6086a942c053250914b6375852ca4eb1bac93a40b1807a02c21f2c58b07c9047601f811c818b013c06240c9809e03222e3c5890b8d04ce0288132826b014409a413980a204e209bc051026d031e02780c68183013c06040c3809e030a098c051026116862c385a08b8b16242e245c38b12170a2e0c5890b8116fe2c485be8407010410143f580860fd21b3c6ed06cd168e2c385a28b4b161c2d247038dce1c0a9d9c04f2765364636f8d908047010401153958c5a4e5298ec05326394b7e02192de8e571cac00a53b981be105c3f753b7813e188293dc52302f11fa630d826304c21a3c24bc497093200ca387c6350b59116e370863b08b61c3c93d87e8a767039c9d953b587c2102a9d9c09f01854ec6027805305654bb631e80b525424bb414f4d918dc61b846c853af80aa13c29d6c58d0c36080c14253ab8882119422d53a9891a12fa9d3cf6320d6060489953a5885a10cc1f253a3a11206047be402380ea008c101507fa1063e5c22a907ea743400491e8455246d4e7e00f802102ed1ed636f87b4925b0e541c6892ca6b3160c31c86bd273d21569ac8854a73f081c2d6539d807a01041b4939b85aa0a2a384c6df0e114bbe34c86250de71b7c37952bb85aa095c14246f58dbe1bd293cc24d24f141be240851c8e131bcc97787088fcf20ec3f34f67a0de3d9c0c091368f6b4aec3da44d589aa1a3a9ccc2ed0d1d4e5e372824d071a0d529cac03d00820b241298284a4ff49fc337539384423a02415c6410b81201640288631026156a3f2c82b10921f92412c83b10494e4631a85aa8e7f210439f806e8fdf11c43f7806ea71f1a643128581063e0c740f583690b2a1bcc411c823109221629c6c4d709be06ea9bcc1d126f2141a3adc84f0eb54e2e22a9389899225b29bbd3770ebd1fee3fd875590a21d529c3c77903a54e163cc88110ea54e0e07b8126a703055c098537f8f5a1e529bec39b17214dbe627936f19551e8e42487a2907b212441e866e8ffb21043fe537b8eea1d36427874ca6f31ff49bbc8410ef14dd641687baa6e70e34655474790a21d1a9b8c39126df0e545bf49dba51e1e824ebc5090e8301bc3a087fe8fdf1cfc42087ee8f0321043c042d993ae276c046417b82c602320bcc17b004e)) (q (ReplayFast.packedGroup 6 0x82aaa7c6310b4155360aa823906a11d0e3ad8743024a08240c8828d0181552e06a8035009203dc39d87552a93060408947658fa21d92aa3c08101615516026804921b9550e3238718aa8317bca9fc0870a2d03c6078847caa7b03b423d553b824a004410455398ce219fc25e553782c2145aa9ac105270154ce20d873eaa63183430f8282aa5f0d341ea44ab8d461c0a24ec49d09561a3aa94c0f7022554860f18202a26f0c2c08e4317848200b4080831722631664101512b846a0852877c59b0be101b689990ef225601b4252913082230444896c00d015143be8999521226901b620f912b083244b41ee8423225e109c89b841307ea01b47da80e72a5101b62139137083e44ac20c912d07ba104c1fa859b21de163c211912f00da102ca9485a70b6e03c487d910903ba0a44105952703dd54b604a80b0aa5702840bb55298816177423b55278e861df23a7c7470e9d54962bb847a8173024405c5521883a44bc20f91310ada1054896841309ae548423d95238102145aa90c41d225e108432b9136aa3f024c07080c2aa3b4c14a8dd29106a9546604b951781da02c2a8ac23d04054d3e021934eaa271ac427f84caaa231aa424984beaa1f208c2c9466b8cd60d52a86c0d1019e442aa85c0dd01a63eba8e9c423083a474a81dc037007600e481d550988463b62425cecb1cf616a477045db8e7a1f142ed45ab8d5e1a4c36a884b108a20b439985ab0be61bca8f5d10f23d615648f25321892e13ca419c6b526424bec41955078d021a342795279885249e2a82c7cd10cd540e0ee81ecaa031a6499154a38a46528aa7fd2fd291153f697e86f4a9f7038c06354df8eaa1d72a51c5632946537aa7cc09502ed53de31e9304a9471c6ca5154f588ca3422a51c523294553ce34986f488a7110c22954f18d5a1c2aa77c6290ded53b62fd8520a9d70b7419954e990d62174386870b0be6198497954e7998a119465b54e58d5a5302a71c6a90d1d538628f880d10d6537457d54df83221542a6ec39d1035536e16e883ca9b30e7c38554d5873e5352a6bc36d1075535631e870ca9a70de494454d184a60a1aa67c2530569533632583b10e31532e1008320a9932ff42328c068fd30b8c3f492e286c30d8434754c7a7ca4ccaa62c7950f5a0d2aa61c62929834bcca5fd2fd0e1552f60e1911ca8e70dbca3954bb86de2b02a5cc6c50d1d52de2ff8520a96b18a468b54b387324cb2a58c093006551263259448a95f1af43598dbaa95b18f45e1548b874a522a9fac69b27e952ae1f38452a9531ae43598dc6a94f18f45ce54a58c764a82a51c5630a69528634d9416a93f0544098549d84021682a4dd2fb26b152661c78cfaa92f1bc43855495888a110c68154938a3e11146625491888a147aa47d425184952361c782e106de0d5aa45c25d283952261b894878d361bd2a42c7cd0dad520e05a863f0535520606e934da69a0732a3fc2e126a551f61ee84bea8f702d431f93aaa8f31a4c9e654778c3e0a1aa3ac2e106ad51ce95c8356a8e3055c09b546f87320e3c5c6546da8da30e41b58cf8a8db0dc41b78beea8d711bc3f68747015951a611c821aa8cf020c04381daa8cb147c2228d50a84f17242d0535b82e605c41b2935aa81302141fa4afba812509c57d92750a621834a31c38725012bee57d8c7ea8ab18cc9404afba8121c94644871b194a2bec62c84430a3e202c406933f0fce21ac4099454a8c31a94a2fc42907e9517625e84bb0d4a0fd2a2dc48d09795106978851ea813328ca208ca10d261c7c65286ad18b23194314863b281151661e08366a8af1ab4a0b5441a8821ca2a2ad43f18c951066518afb1912316452a944119424a1c42e873726d21194632545385c60c72a28c3c10e31513e87281932025513613d8620a897054c0985449875a1c62a1fc63b266e1194a1f93aaa88f080431885a4a8830dbc1b88c4b17b650b61d49424a84f50b43929427285a328429b8c730a72329463293bb10ca1ccc6518693288150de16f835aa85b322457d942d1942295465286ad0386319431d8707286e21aaa1cd29f0ab950b6a1c942ca88b13040b084330a2d50e6377942728721ca2a21c397107d51069e68c58a87f065c2af543d8bee0d72a1dc2e30d1d50e62a18c6518e63224650869309fe4eb462c54378e6e157c2328c58a86b2034435870aa8671ab4349928ca84f31fca13871f194a32843568c65286318ec2228707285750ac4325427a84e1542a17c6250d324bcaa13d427285b1c6c651542ba62a147aa13cca10d2631fc38b942718c950a604e80c8a84f111452a851f101a217437a837106de2f6c625942584ae5072a11c26104c6124aa10c1f70505507ea09855ca83b0ddc971541b874a4f9a946d28d0a4217d42fd9408a8334bf43835417a51a4c3aa0ac4ff0ab9504e40a88130e664a0ca08d2f30be61c1aa07d2830a4217ec383540d80520bb2a05c80d0a39502638388650e664bcaa03c48f0971501697e86f2a8070f7420453ada79a11949d6885ca8031bcc9ffd35f06ad4ff632386c1085a10ec2df53fb8c8e1b042e385bf047617c29fcc48d09714fde11d8214a7eb0dc437953f386720c6a337c80d0cdd4f4e31793d2a7e31ccc42246f988821be29f7c10527db055409853eb8d2a172c36a53e989961fd4404415b82b604729f3c25d06cd) (ReplayFast.packedGroup 6 0xdd475296030e422ad21bac3751d6e3ac455a86d10e421974b0d8aa68e97010401e82888a67586415d87c10c6619d41c387030c361a2c2c3858d00ee01fc042808b082657d4708952d0512080c177831d01fe4c3429984a9011e0dd475b8ab52c0e1974b0d43758dde0dd43e1874b25be37ac06a80a8ac073a9474e8ab52c0e19742ac8e9a9c23384475b8e952a5a4b9e0a582330c36161c2c682892c06377410180ff006a0354177930d0952026c7588dfb0da2011c9734e118c36161c2c681852a5a0a247088deb1bb6080c07f823302960bbc98684b30952026c6ef8de51b9a589601d86d1008e033c97355f58c361a2c2c3858d0cea0a1c14187d52be9588e9a586d10f5e0d2a96fc72315690aee3e086330cea0e1c15d87032c46186c34584a9063a545414480eb25bd54562c3858d2a29588e2c386330cea0e1c38182bb09521a2c3e0831d0c361634143828304065886041952ca5bf186ca9682889c97037c0688e00857718cc33a83870e060aec3e08e4b25be0f4c72252df8c660e1c33a87030f820aec725861b0d16161c2c692df051212cc11e95f5863a080a96fc68b070e18cc33a87030f820aec725827109660c6c730872307a658847284e4b8c361a2c2c3858d0cea0a0c25992df063a022c10142bb8c660e1c30d82bb07a60a1c3d9c0e92a590aee1c387c10b12161c31986750e46179c72c8e4b1c8a394436895f5008208cc20f803b029e1a242c684bf2c4e0bbc0fe811b02320d2c3d987f10a0a131415d8e43058e085c09a96228577186c15d82872c2e5892b13c5872b720c8cb11562585de04641a5930d0f5e024c6f8804701a24d2ab11ce411c8a389c1968ca0ac4316242c385e71c8a3964b0fc6d1186d39867308e1505e63832730c2f505ee3982b0ece7305ea383aaface471c8a1a2c2c386751c7e0c6c17995f4ac373abc2ac8eb08f831f04b0cc5890b0e583e39185e69cb708b41138e5a8f830f4439187c0ac17035406e8de2ac0f2a8455341118eaa04423e0c633070e186c3e083cf05051f063198675070e1c0c3e096058ae211ca3e0c3cf0f81580e7088ddd03023852708c1832c151f06551831105de08fcb0783870b12163439282190b121bbc3e08e591c9a39042d4871b08ad1f06b0485892c0e581402587c11c32389470885a9082e2ad44ee8d99039257ba3e0c04b01ba00dc0a287c1156a10940c192ed1d091f060a2803701ba3b44b0184170f821cf2b0bc01f00e202c2b0ac3111545584e76c85591dc1583e319861b070e0f3c14380952c1d58167398e812c0a383ab08c04b008e37d2b07c5890b16102c04280b0ac1b024c06252d9a5b20862b05c1851b9d5826b048e9304463a02b04c231044e39bab01d6031d6d577621695dcac0f3abc76c8e1d2c0b060c55a560383060dd2b00ced70ab23b7aaffce1f0ab23872704ce1909923822afec5891ad957ee08e84bc956b2ad455e55f9985a30ce2e58c32abef4b4403987d4abeb164461755b982a256e2af9c74d016d2a8e2c3858d2b992a862c385891546172c55055f18b96364a717c04d009238baaf7c0db25d957b60588027023957ae33e86890b12162c20584f4abd310ec2f64ab58b0e1624556cab50b962ab2af3ced50ab23b6aaf2c6030a41578e2c3858d0482080aaf0c0952a8d577e240851cabbb16242c584d70819576e14893deabb310c41fa55c7865a389a3eac03f2b8d0fb603787d507d9575e218953cabab219494783569c43394c6f381812b4e3882adbc73f2b6d574e19182b0aba303b423a55cf82da05a498655cd847e080aae5c69d0b220beaae4cecf1dbe132471c55c781fe571604a930cab871a7c381549d8d4e52723a0c7410a05570639e87b1259d56fe303860f056956f619195bb8c62167aadcc0fd023913b6368859113a5139627284ed0d1d56de3bc81d0ab6b08e410c55b381fa054409a518d85324632a89c4812a252da634d869916d156c6101832304821702ad7c2e904c20d9aad6c159023956ae2e393f70b7d56a62d282410b3d179630b860f0bca197aad3c15d25a156967de9099033244d2abcd3bb2aef219439993cca56f187c13092b70a595216a428866aaeb048c8734a2d8d724c12512ca2d146655d4abb8a2514615586ab08842aaeb214c9419574944b55e49e68a24ab4718942e593f2ab43162436294e2aaeb28bc35695750e0d538e24694e2a51b1adc240928cab3f5014383559d8902566a420c583108128b638e8a2cab374bcc978938eab331ac427f9597a5e64fc69f886d2ab2b00b410a55938a861c62ac8c1232131563e0aa81368fe71fcc429558d892a13ba9c3c73f270d562e3188286ab1314c4940558790ce56163e686d2ab07214c6d6835aab03035c15e80a92aff1d1c3c9557da60a17f41aa5505aa0a4c12abdc43507e955e65178693146255de3918a2caaeb18ec51355738d5a1c1aab8c283051255be16980b0a53b0e7494e53f390d2219c41287cd0b2a1b540f593f2aadb1a0418d556b8a6e13ba0cdc771033555a610086310505200e4018844aacf12cc18c556585160a1c0fb82590065558e1b786f6aac34a0c383555f8d360db4379549d8c6252723f4c6ed0fd1115e22b8d98aabb0bdc0f641098212041c347555b84b6084caacc6490561555e0ba948b018155563a18730aaa703dc08a55518b52))) (q (q (ReplayFast.packedGroup 6 0xabab7bc2872c7e533ab7ac051009e06eab79d1472de34e0427c55a9ab5217bc2cf56ef905a16c2403d30b0902201ab76c42f0be15bae3c787a4aadb19c4ab6542184aa5082b74c25d25c55b9e07e8132adcb563c09b815106395b8e31286990b295b860b98171092a4c34a1d56df889200cab6ec49b088e14b2b6dc443288250bab5dc03300aa5aeab6cc6890c415b5e947835cadab18b4b69c25705055b462e59358ad9f191412982c90c5a0ac41918282ad9b094c3168620ad9710bc204567b8c7a02d4b3d9304ad9300a40168176a7b7110c9ed56c780520954ab85405a80a4c12a6bd55f26be535ab3ac2df2ce95b1619d86b30da900260a28008a6b71bb49ad5461891a5182b0cc2272c314ade13192b6abeb1824afa56a1884e5a82b01c13f2c0559c63569670aa071824a81554b827e552aa4fc0fd293d550621d9540909f182442756bb8c8e5aea284c4270a1102b606980acac43069cb104533844214ca973c03d25cd55260a29548aaa3089caa856c3845655729f5c6af27d55aae36096aa826b055c09a44b7848212da2cdc2410b351676218859c8d470dfc3515131848244c2b1dc1612c75544608c9510ac6708fcb1950ef848243bab1ac5792c6939b63048e6c908318dc42040b9819a02e2a86c0d32a19542e06f950a8e1f1ad43874839827a20e240ec6e51039204601f8810ad830344b5fc2c32be757cc3c8560d81c25832aa1c6c12a85511e3539446ad7b10ac9da52e983be4ba2972c42925c95aee36095aaad73064c7f8568f85ce5a3ab5bc18120a11fee21381490ff5534616494d0ad6b4d8c42f86f4ad67147cb58c479260917ce2f985f72a395abe05a863f073e4c14434878f0fce5ab614f860308bd5aae2a49542ad53328c67c838d179105ee121817aacab09142f8413589c204d225bc4352ca9128e25184b70d1d5a9e0d693d083df089c2c881dd03dd4ede12f82ad276d5a9607396a3836a4f422cdc59b04055a86119814f0e7d5a7e316865e8a13053c3688508ad3b03b4a96569ba7f6179ab4cc6070c2e0a0ab4bc7970ef55a5607380c4ad27028c0508620ad234c7c10c568f85ca00ca2cec59d07e944ae0ef912aad1b039c23a5461aa7212f425d946109e95a2e0b88032889b18a4221844c93b70b8419b89db06a950ee376943aad13110422655c38856102aa91c4bb09721aa496842b7810a548a157c2b70c2e0aba381c62f2b851a8e97186a30c1e1c0ab43c253058e56fc143568590da1c32b41d0130992401ab40c85b104a165ab3dd67b033959fe07193d0acfb12542a1852ca53b537494e967b8ee221aab3cc6710d020c72b3bc02b005e05d2b3ac36b06ad59ce1e9865eace31a4cacf525ba026498c22a925aacdf19042df566d834e14b2b35c545257954a609e95288a0f4d2c3ff8506acd318ac2d056678da20bdc609426b84d61882b32c1dd0411598e216808cacc357c422b565f8af6076ab2ec04d270d0a2e07380c2841f16a410742818502183c145565b81020d42a88c02700420064016951094cb10d4532412982521d941ff565982160434347552582c25492b2bc2e725c159562cd85ecaca7068ca8f56518302593e0e981110eed59360b18350ac9756ec101564981d202c21fdc41707f50d260a08233024a0d243b1c7b10ec5591e0d08136ac8b10b42045643836a547ab20c105026958fe04980e1016158f612092ca917322ec45c808cac7710dc2bc8516aa670134a99563980320084046563783c60bb2189c017003e0232181c31306061a3a089c1b1022504463a38110ac6b10dc077847487bf0f7c1fa56338606080ab18c2470bd958be086848f02f958b618792c28133025c04c86208227136ca384009806e074c3bb87790eaa1cfc004811294cb166c1fa42bb806e0aea51dca6514760db4558562b8366031a056c091089602b2b14c48d09f1549601e80e9011951ae20e80d308960244a355295886e54923ecc7850fb10e261c49294ac4f06c409b4e11844a3842b12c42f0b6e4ed2877c43521dd58862b281da8b331664191561b8e7a1ec41a256198096106c2d4873d2c0f1e3410647fb82261fec281560384560cac1a241f1844207740f855b781b656daa01c4292805571601d841f2695540e30d85870b1a39b4058808301d6080c1415459899238f29c9c09b26194b9eb0b95c49cdb186c73652df9cc2397c74a82f91c253aa60678e009cdb0a24a8a82869cb704f407b81249c230ca41a24c2d8b0e30b23e0ce5b272639b232cc01103d914ce17c950286eb19642f34347829a051470f42bba6961d6408940c181c2024c060423d870e186c31982bb068e0a2411e8286868f588415dc2bb00e254b4010801f0c6619d41c387030c361a2c143853128b205f215dc58b0b0e18cc33a83870e0614cc1fa961905761f0430d874b0d161634afa834701ca03ac144820305de0c7407f930d0952023c1ba87c30296377c75b8eb1084e4b9a1a3c633070e14cc30d874b011a54b409d8633070e1f04afa858b0b0e19d429983f52c320aec30d874b0d1616242c6828904060bbc18e80ff02a20574986808f01360dd43e18ddf1d6e3aa46ee8eb11bf638b4213823300760354368804703261cc49a5874d0f5e02dc1a3828d065a085c7394ddf830a37ac6ef8de51b9a109c11996248f873a540c28dda86eb) (ReplayFast.packedGroup 6 0x1b942c08695107a5f542458b5905c20e4435997e910ca4a3c55f835d049e094430185f706a6354c31d95d528da219c3d188690fc2209429789fb13ee5f9c69498050a6e35c4241848502464a743968333037e07040c2833d0e76118c228448b8f460e4417081d907565efa00ad81700290f66432928f2d65005635983912ffa1c9c31697a310ce1e74434882d05aa5f9c1708aa9002a36541ec8bb704a65e741418c2903d60cec34b836b05f50f66170951d06d630a4a4e85c90bba4d646ce40158d665ff439397e70d2a1b9417083910c5a5e8c4338581107a219494787a310d2209416a89bf137a346c3139821176e1914129971d050e0a0c1d5963f03d62d141598597040a0f641ae833726a6094412780fb09160052c10c60508823522bd1d7a32609607eb2c82ec8c0b1b9431e824d0c09607634b96c4b03307dcb63580f90ca4a3c1c89674aacf0804ab39446affb605cc0797e70e4634443928d7b0d66606443587372ffa157cc0dc4651a7d5ff6c0c8865251e2a6c0e18b352ffa20745d6581987226044982581787221accc0ac2e1255b4ab4b59581384624f7ac08c63b1a7d603ebf3980d8a625152c05d6cd076d602621984c0aecf5d9cbf256b386ba17f430196b2b00f046c04658058d52123c4fc89fd0a5a183430f84492ae20d740f581f7040217dcb6f8db501fe1a542cb980387ce1302c00c6950c4e1652bffd42b2fc95ff61d597aeaff7094c14157f9a5ca13d2bfbc4270e7d5fd6129864505920ac2a76d36310da1ef4406848129da4c12bf9c6c525c95fc61d582b0afdf123428584f109e619c436297eda5ca12fabf5c6b30d265f4215fc223057d5fa6982863b1aa55f9e1b4839126ca21949479474afcb18ec98257dd8c7a5f72be9c1af09f15f4617083910be61bccbe897d2afc7094c15957e186d62db2befc6c50c921702b2dc0832cb5099613282730c415f7631d8ba08b8719042e157dba806170abecc5df0d8a190420285beaf7f0b1cbd5825307aa181c15883392f7d5f5e3ca82bcafab1cd45e4558b84ae562abd6c4950dd61b14a5c97ad09dd5e9e04097a6a7870dbc9e19776a9d70ceca7557d38be65012be8c8530bfa36b443057cf8a564d6aa5cc58929715f361f39688af97190436285dd0b7d5f264328733285d5f1e2f994050bfa5f0abe2c2e106b9041e0838138af871ed41aa57c18c2a0acabdfc20506615ef638e8da2a5ef192c97b57bba5820a0227bc61b0c2e1bb427b86c32cb254aabdcc1b1265d5ede42c9488af6b18ec6a257b382be076abd8c2c72f395ebe31997aaaf5b0b94203927ca9731254a5c4735849a18f439a57ab858e5c72948c39105c24a4438557a9840e1ee43d18330af4f04b40ea9760addf00b40ba47f7adde1fdabd2c85325064eec66047bf8f7e0d729bac81d26ea4d62bd1c63b1a914ffe1b793ff2eed3f3610380b51f995e861268834af3f4b04158579d84a655a2b9bc5432e6d5bde38e8aaaabcb57941ae54b790b2214c41e933f296d4a46948835ca4ff1914b7b45ff8c0617fc93f835cae2b0e3c170971488f3208423c930aaf375a4c0be579985be0c02bcbc2df0d5a54761ca863d049a5472bcad69302e957561cb95d526095e4e41e88090a415e46ac986152cf920d631f844110695d062229740af1f0b3c1575377a6ee04aabc6c617050d5e2e31e9670af1318ac2cf57878c5a0a12b6fd6dd2dbe14b2bc2c63b0e0d5e0e2e5870eaf0318b414357298b065ca2bbfc6350b615df642e9488aef70b7cbbcc24d06b5570611795c0aeef0dbc37a5775850218c4101575f86da5d7abb9c61f088e11243a58032aee31b0c34757338dd61b0cb3e861908925cca183c3070d1d5dbe2a28495035e13cabb6c041007e0c82b73c64b2b271b0cac950b182a25b9a7eed1092162064c7ee576b8d021c62b7bc2c92ded5da610385b0aecf11e49c757658f72219cabe576381660a7abb0c1bb01360312bafd6b5107553f6a7e9304a68f19149a356cd8c8a5b32baec67709f15d6e2ee865e89ef1b0c2a484f6aeb33ffc8688193226534563148d14a84f07ac34f9426a7af4f5c0935723ad265c8ababd6fb2b555d5632385beae9b1b0c325974caea7152438c574d8a925d32ba8c6c309dd5d3e325974d876a1c62ba5c6b318a11e7e3cf885e8a0f109c2835749ad1e1a3aba3c4250e7d5d162208604ae871e2410646f98c5218fc37c57418c7e1812b9fc05300aa171ab9ec61f05090826104878b0ec15cee0458216ae73077c10b57378d865632b9acce9293a2fb2b8dc5832e354e66017803127315cceb2c8174ae631124223968f00665cbe0fb831aae5b1904b4f572b892a1a3ab94c63710695c9e290860306b15c9604a817cae4759640be5721adba49f2b8fc5210bfe20f2b8ec2532df25bdc9748282addb1704b7685c6ae371aec41e5719823e13e2b8bc6470d821702b8ac6e51012203c41e93630c020d72a65c041007a0a020bfc02f02fd1a9e35394caa9b71acca6d482b8d8a20aab89d0631eb606048925711830e4492b87d0cd03263feab86d11d2e175ae486157099e5e061c81957079b8a36d42e58dbc9e2b060c0c28f14ae0b02640585703830606147835701aae2025414456ff9ff244940c990caa62300ac98856fd8b9207ac2d056fb80aa101c01956d9adb214b2b7cc2872c7e)) (q (ReplayFast.packedGroup 6 0x2fb42ad855d01ba5eb44218853285e33c434986d30dae1bd42e484250466052cb9a837126995eb667797ad19e92fb65f69412af7f215497957b1891e14bc29657ada5062e2c66793bb19852e2e5c58ce919e55ea61c39588971732d45c58cf519df1c746774b8b971633c4356941928f1168635285a0af471c9c6774ce98e4633ba5f6c69319e11f7e3ef87332d125224a1783e719d2511c5f64b8b99de5e8c5c5863d0e3a33d2bd1d74d19ea18ec661579d805200b40be54358a3e0e2ca1a577f8fce117aa9dc75f0f1254eabbbc091016d5d9634796590a4a05f2badc4330086013c072817aac330774b0c5755adfa60721c0c38128a95d16297857f27370564968466f8dc64e6c240866eae3b13fc9d6571189024e3ab71d6e31047208ca1756d1aa3e0a129a3c6ed268d5b3e0c09710a65718ac99556c587065ec2b59c6b72fc952e637594b8ac671ad4bbf41e383c658caaaac04b2aa9568e34c95a29bbf052c6ef53f38d2a4fcaaf2c2c72ff5575604185f08b3f172c2cf93eaab77172c6db47b58f6a2d32a13d76101ca06ea36cc79d0f9a0beca1386d8a7474e8c8ae54c385c25ea440154ab871e2b72a1ec43708e94e5e36097548f6f070c40e87b725691806404880f107a4d8c300835a98231c7460853658e3a28f2956c71d18714a462a38d88a4ff1c746b85275875e550a6cec64105aa197a6c1d3150a35349600a8d729a4350bc4298dad1039346e1c68ad698031c7438d8abe977f020423a44ab870a12aa5d0c4652d112e5e1b7977716db4d7c4014b4d85c20e3c1ab4ab9802a2b02558c38d16dd1fcea1787f32da12a561d796aa92cb1ba4361868f09f2451c0ab81090261200e17093968ecf09341aa45d3a4ea1834940459f900660022cac3dd07e9113e94793152bc9062635295ba81f702cc9d54015831249fcbfe83910d665accbf3929105aa18b4170839110ca4a3c43488250312113c93f97fd0b2a005407d8735172d11fe2a297ac81f760040f5828304960d7200ac6e505c2219c35997fd002a49fc22781890b2a160434a883d25220b541c885cb0ba617442cf847f12ca349432080fa88ff167cbfe801524fe113c0c487670b2903ee2e4969f08c21acc43387a31a3621ac39b847f0abe156c19981c90386072c27f80fb27ad1d9e17083910c4e1d9c53cc73517411d9e43487e125621194435873710ca4a3c2af818506ad167ebfe927f089e06242ca8869146229e419e84411515165639a8bbe831306249b2447f8b921b446ce969e83130b1cbf3825305c21acc1c897fd002a49fc2ca844f1572219c3d18ab10c5a0a0c0f586e50d2a160441e847f0b3e3004435873710ca1d9c94788690fc220942ab86a9152a60040c48a7895734ab46c14a958d660b1c12982872c7e1914159820506620ce414192c103fa585c35494cb0b922a54b4f867b0d0e03b42df831d0856601a558d2ad1b112a561638253050e0a0c38285c916da1ca22cad365152a1aa455882e1072221ac39b88650ece4a3c43487e1104a123c227927f002a5ff4bf38ab9031218b43828db483130b1c129828705065eac05281eb075606246908695287a16520c4d801169a070c0c4855d06ba043c27d85f70c0652ac25f4ab9957218b49484db58aae1ca255cc5c90dd60b1c129844f24fe0054bfe97e7050e0a0c5b68d29058e094c14380a515712db6b1f86450cbe0acc07692c10162162404c4ab99b6a189c9588d52952b2a5422794c2956321a43f088252fce0b1c129844f24fe5ff45588ab914f2600455f81eb0c5a0a0a55ccab10dd60b1c12985c90b962ae455f85890c9218b432f96cd050e29e4230843f014a189c2284a95a6ca167e34b833b089e49fc00a97fd07221acc17088670f461f3419896c50dae08142e484ff301e2a5455897df27d62ae2227c59f2d9e5754435873710d249fc00a97fd0d662db4a2383e70fc20e44170873514622e5c5d0846508825a24227855f030a17ca5b6c73516d95b3e93f97fd07221accb59d7dd2609575634b833b24fe0054bfe83910d660b8443387a30f9a0cc4b6286d7040a172427f980f152a28c41038ab910562afa600d2ad1839167ebf397b10c6249fc00a97fd07221acc2cf8c0b0c764c14435873714825eac60083ab08ca4da4575459f8c625f9cbd8927f2ffa0e4435982e10b3e219cbb2930506d618ec545459f8d2e0cecbf38253058e0a0c0f5828724fe00542ab97fd07221acc170879d0f461f3417d82ff1a360ccc19896c50dae0dac01b81432a52089c28097ab0eb24d2c1d580cb0b3e2afaa61c2c704a649fcbfe97e7187218b432296cf05060a1c1d5832325394cae320975aa53b547c1595291802a155cbfe932aa4ff1a4c1c886b3252217dca604d9d88c2156a6cad6970399346e0258049066d27de0c19020802b27dc00a97eb06de1a4c1c886b3298629d24fdc095006527de00a87270d660e4434994c32fd60dbc539459f84a61914316951f05664b0419185dd0d4a167cb4f83f308e9181604c95168917094c316927e87b34f3453941c18c525d1200ad7fd002a07046d1433d8b02189c30241c1affa07046c483910d660b841ec97e883831acc1c897fd2fd2219c3ce97e705c20d4c55f81c11b6a18c4bea82c704a65e741418c3928da07ac19d869705f50706bfe86b307225fa443397e705c2) (q (ReplayFast.packedGroup 6 0xb841c6881d0f761ee441687a3066e550c6cd83f7075e2f1c650881d0f7a1dc43dd87e70f1e0e346a88b5727ca02d4b5692b5077e067c19696b89b371b0c24a973709f2351e0d79534866f26dc6c384951b7652bc103833693eb27d465047d98e2e094c3ec92f693eb26dc6c38d470a8635bc291871713ea2d5c1c78123265e43426a3cd5106b227d45ab855719420e3c693847308ca0eb491e49f59aa226dc6c385472e9a0ed46b7954313e72af46dd89f31aa226dc6c383590aae349c239846524ce14c44fa8dc493e70d6442d87e70bd2349a4dbc9b70e3626dc6e28d47075227cc67b4d479b8a351c67b9465101a217455e9489284a30da6a3d465101a2174613cabd13eb0dbc6a349f3957a0dbc4db83ad19422f1c95c8802936f3284a5489b710ca4c54a3249b793e6371a49fd33f261d20fe97284f08e73042c0bb4359837e0d6455e444f8c7a1c221acc93f107e1ce467b836f06b20e4465043598e7233dc227880f101a4d8c42e835906ae17dc613444f889e51946c34739927e32844db87251b8a1ae42278d87157a1ce46a849f3af0a35424dbc93f107e2f1c650839b0d72113c6c389b70cc65d9c6a849b7978e328499288650e664f34693444f8a5e113a49fc71f1b8d113e227883f8e4a3712227c71f1b8e113c29d8b57107e33dca218abc907f1c7c6e3844f0a6e14ec55e81731a4e35bc6a88b57269a219439989b7186e522c650932f178e032449f444f8e3e366c5ab8abd0e4a371c6e2883f186e27cca7f844e93e70e74650483f907e0e7c1cb94a5178d20fe35496dd13ea27cc41f8cf702e605c495b837705c600cca0e83bf2e5d366eb6e89f513e605bc93e8cf719421c7c6e394a92f621cd45e3825b05c20e4455e860d1aa218ec9828865251e0d5c1b4836b2e0207dc61b4d479a8e1bda5d0c38f28fd1f666e2809b0186039c071808127ca2d5c6a880b31a4e11043148d9b07161c7c0df84651b421314b738d870a3e5b6c40587e10fce2e849d58459082a0f5c1f586370fb20ffa6d0cda122a604dc0ca90e09b431534b13852321be06548a84d9b81ce366c38f81be9b37349c5ab8465075a48f4a51923a8e7318eca458c3706e21ce26a3c6291a4d113e40d8ca086bb1204a76844f06ba21942fe9304937718ccbd441bf9b4206fc6a3440d885610323b2c6bb137506fe3b281be9afb1aa4375861908925d226b2c6bd2985351e3918da69a33214c37b4ce3849a5d3a553c5890b0e17b20dfc1bf0c5234620dfc1bf19c65d045534c8bafd6214a553cda9037e338cacd8da9037e338c55385fd191621849b1885f0ded2a9e6d48aa710a64a0cc1393048e131c246a386652a35351e98286610e112a9e55381bf2ac6338a674c6b92af9309e33286f2936b094c4da4bb58d5244ac10a823906352d0e1f884c0937718dc97c49b9888e0f920dfc1bf2c66369a4dbc62927e926d63259360837f2a9c64587651b521ae40df8c2706e21a6c37a885325065e146a347658e3a36820dfcda1284a1d9417186ed037e26ec316837d136e33a46be8d191aca110ca1a9424837f2a9c3218da90c82366c35a8d470c8a2ed44da8d7d02de2d0c05a94d910d220b46458207037e4d624dac6431b5219046cd86b51a8e50941c584452ffd1d961d48da88b631894a80429d86fa1d920dfc63d29b221a441685b1083621ac3b8839f137226d414e819d046206fcaf74d658d6a1adc6cd95a11ac9609e35c8c8aae571bacb9556338e4636823f2d6330fca117aac1d5830de54d1604d81ba99e3171c67885c08ecb1aa4171976d19d10c9e265934507fa0c9c3b28124b04b1c746c458238e3a354ab56c63f016a5ab2c10d52f042907b611482bd0f2a1e0439f800b03d9605e1b797c2b0230d6c336851cb01f4d7c977476d888a4ad43b69315251e14843368672b00f07acb71580586de500295dc6b125755ff632095aaa9a318b4a6857a18dca5e82411c1c5038e586a2c9c6251046164a674cce92849144629f86770ce2144409684f2acff068cb3f57fb8e3a32daa0ac5c907ee4e5a66ac1c3282931de66a801518ed317e00a8c5eaf07216c42c882d0f9a5e0c19493eaafd74a0c99257e9af924c92a07d33f281d5f9e664801518d15f96429928330221c1abefccf92fab00546514c5b802a316ab57c39f0736284a2dfc641105616fc10296aeaad719dc338956aafa3005452c433d88820cf2bd6c01515fd5abe1fb96aeaf474bf4386574f87260d62ba0c36f154d5cd60bc952d04ae0a1ab8ccb7d07222e3ab78c0eb2a5928be517932514ad1fbe21280d90fdd19ae386870b0bfa19aab76c5472e9d5ac612697408fef19dc33896f109dd0cde2d8833707ee5c62268c7f709a1566e1c88c8aa94b522c67b535ba64a31d29a6d4a519412146091885099eb1894acd4cf38d725f42678c42f048217c2677d12b03fa5bb2674c36526b65c040fb931299bf0ea4a0e86170e3128ae5c4836f1455330e32282cf0cbd2086b588820996b0e746264b0981360b32533c3ad2dcd24fe09180b51f511f7e65a8cc32f46337c2328ce919e618a4533893f16124da43ef8814999f026c0ba4bed85aa5e025c5c693282d25069ef822f04621b5242ac8550abd1fae3d387ea927f33a4bd18cdf1716333c49f84ff19e124fe67997a319be33bc67a8b8b199e1adc0c88941127e) (ReplayFast.packedGroup 6 0x51c48389030b0e1d5c739873f1d6e104c5538115010e03d46e04e73920630c42e6873e854303f44988e950d16161c2c4858d0cea012419681411ce6086410e82ab05424b0410f823b1bf63a1418d8eb701a2240c6188e618b9a4f7a07ec9310b12163417780fd1ce60864960808725a24b7a07ec9311d2a0bbc2c3858d065a38b407e8dc1010e05441018e6081fb0bbc4988e950b0e16242c6858b01fa3984af182031d6e022c2d4840b1d5537060d7813093b327642e7868b047a3704a0d8dfd9b8631045fa836f1485370e6e1837106d634026e1cac706da29ba6e0cbd116de0dc45194db99d860f04a3249d98b9e24c43458675063627644f84db18c22186cbf84a0b958e28263918ac093e319d4498868b063607f44f695f493df2f445c9836f146527b616382d5179527662c492c10c22186c02788e3058e0aca4ead5c71c8120a62c4823d1b86173c5e288291d4e0eac2c486110c3618241638283050e4b0494e48298b121a2ca0d89d50fbd1f0e74a8e4503061f0c3ea8e128b9f173c2c4858d051a08742c3882913b2081c73a83c107860ee472089ed19da34043f98cfe93db0e9c30d8e73126239c4304828713da27bc0c18e0f293e1f54714804f1176064c6fa49ef926219d45219453113e1f524f6c2ef2bee58724ecc8290b9e16242c6828d043a24c430d85870c12162c4f88db113da1f7c6e189ef13b228241dc8abb285e21643ce8283050e57d40f5809503fa56b40198c35020a0b741b895cb1c5a0cb47394a098d16534a4f7c61b0d160f041e4836693b320a42c48dc30b9e1f7c34594d30b12161c6d8861b0c120ee4b7181eb050520a62c4858d051a08742c387232b76179c74082071b7d173e2c485cf13b21c8c6df45cf8b9e093417093592dae20a24ecc2e10b12161c6d88dc313b2603c3b349d98b1227561b78aba8b9f16242c6828d043a24c42c395bb0e4637f47388e7504660f041e18e6f1c82036c0a589ef0b9e28246dc8a0b0b9a4bb22e7c5cb0b9e27544ec92ec93df161c2c489eb13de36c46e085d125d937f612682e1051a161c2c482072cc636c46e186950c4a605c95a4931ab360efcb3d94ed12620e346fe8e74926324c430883cf0c36566c1df82b12d03161c2c48bc51782172c5e754ed92621a2c1e3861b077e0d9c2c3858919da1f7c2e58cfe9bfb0efc2c48611079e186cacd82b10d160f1c1b394ed2cf655f474382911bfa1824b068286acf724c42c385891932327c2e58ca8aafb0e3471e54ed926218441e7861b2b360efc15885870b122f145e085cb2cc538f63ef8207172524c61e3861b077e18441e7959b05620f44a7685891d023adc7498e591d8624c41478b8111be0cbc71e8105261a0254abe8a32acc737046548207179d58f6b1e8ec8ac6758cc72655bb8b0e16241ac95bb1b7d5426a848427084a3b4aa84d5091dc159262c3858b2bb158f676c85a91cf158ce72085a91cb156b631286992d0250baacdc5890b1a56d2ac3c5890b16102a498c93113e2081c471557d830a37aaab5c16702d64c32558cab117e954066558be106da3142a76c589048e161c2f385ed29da022421d8351078e1a2433a84bf06225402a8dc43b048a2a9aa80c61b0c120b5414154ed8b0e162412384350bd9530e1868286a953080c14254a588762a9aa3fc23726395196304861b050550d60428083154d50ce115822f1cb94fd61f384be9c2f398c74b82f71c2d4d3611780db05894ca635d85aca5f30b7c1b682fa9cd339a42c88ec4a56f04149c9517585ea0bdc8ba52b5958a2acc2e58aba8fd31aa4bb687e8a52712349945263890250ca8adc17902ea123c01496de9ec7499c80a845524bd371e36184951a4d371603b80730a2d36ee35695871b6718ecab94da98c8e1b04b9f4807888a201a6d3c193229211548a8479f88aa3ea2180c37129121e7c1804d87808258f26a8c63103f25b1a693c05100aa13e2650c6812de50f7e247852f2f62142c65084bd09761a941ef4cf7858e0a12650c50b2b724b44ba284f10102456a1efc50b092a0f7c044842925a255ac25e4bc7a61a1bac354848f0d1d2d5e1cf967a95b302c43168098957b0154b3149b7acb60f523ecc7d9073a0e6c56c47d996fa0e7c57e43599a4e0cde19b8cf7136e361c1ac8d51284a328455e816f06f2534c5ab817302e219e40e187d9178e528c89a921f2c9256b46d0cf65030e41b25e3c33719ee2af4a128c37243a0dc49498dc48fb30cdc67b94d30d0226dc6c3816f16ae0e741cc8dc7178e1c6c3ec94489b3748747b1818720d5354619b8cf71b3626dc6c38ca106b205bc38d83a516ae371ca548bc729b221a43f3947b1aa1366e650838b066e33dc12b8dc50c520de41d48dc72952530434c869b1b6630dc3188d6f84025c0219bcd6f136e361c2988336984f08bcaf743379a4e2af461383371b8e26dc6c383590aae3544239846524ce15145ab8397038648ec1e191509adf0cdc6cd4c27984e37141c389b7301a361a613cd6f10ca1ccc6134d6f866e371c6b793bb1aa1366e6da835893eb155c232847324c527ce9a996eb053d0cde4fa8bc7049a26dc6c383370a8635bc2a38b570726366c6a843379aa20cdc6b789f31aa20cdc6b789f5178e0934aa1838b24ea2d5c6cdc0b5194221461708850866f27d45e38d510c7e26dc6c386c31942))))) (q (q (q (ReplayFast.packedGroup 6 0x1154768487d8b0e162c21983f490f721f444b801510f529f604896c0944f59245b745699bd20ae62b48db88567162497285870b16393422a8d34848b34cc15c8b6f0b124b942c38b6f14fa10d42c485ed0166184430d824504763a2473b82b30522289a53ece951da2161c2c48a851506172c54442b996de29f47498e852c920fdc30880b30c3616241e18ebb1d56241cb1e8e7905720a645cd4eab9d7602cc308861b0c12197c74682b5052a2e722f5c5870b1217aa749c5870b1634d6aec8e4e8bd7196c2f54a7d9a66118453e8b6f07ee161c2c5957b0b122a1430886092c662a1c483865e94fb2dbc69983f71a6a129453e81a71d2649ea53ec67d0d1213bc0a995c914f934d62c3858b1a6a0fd40428ee3034e2a1c39381da9d4f1a242c3858b0cea0fd421984bc9cc7184430496729a6b161c2c5808907e934ce7318ea71dc62dbc2c4964925ca34cc76b84551d9d34ce5b784a50b124b94344867d09de054cae48d331a6d164e34c85929a67162469a85871a6634e434a85cb0b261c8c69d415382a6591a753ce631ca93a5e2c3858b1cff0254a0480b093e3014408289f09cc72dbcb248e629ce705840ed4e639cc62dbc73f8e729d2b10a4ac34e938c361a2c1e183cb06cd39fe2c3858b1cfe0fd2743c0e903b539fe3448675010a02242199621097939ce5b78e73094a394a739ce4f1ca239cc5b7867d0d12161c2c492e51c9a115473f89f1020a13d471384c91a6634d47428e590b9634e2742c5870b1655ea73fce631c16374c0c38e471ca6148c73ac5631cdf1c0429a4e6396de12cc7318e6f1ca539ce7278e5100a201547308e2727163932737c5870b160fd40d3856b2679398e2598ee29b7305640d393c08e9f1d3c0544b6f9d8a2dbc6dc4e618cfa1a24028805509e938f602794b081e319740784e2d852a5b0270bc15d1bbb10dc28b4db99d8e36e42918ec49b7336e4762871b0a6936e66dc823d0e5136e639185351d891e2e3c587ae9b2b10e423d4ced8cae179a61ac71d06b130c619595c0978b013c739440d8b12162c2064b6f8ac63b1a4fdc161097d27c62c6858b007a27ea4f7c23713db0a8c98e49d98cbe0d624a0c61b0c120a12498c2a52c5524be0d993e491c3012c113873a91bb1a2c33a826f063a54522e6c2b9120e0ad22d7c0db1b2a0af22d6c0cf01b637da0dcc5cb06b103f62d680fd071624c434585890b1a534c2e6821d0b5e2e4c71e8e71065638a44ec81b88b5f03f42d685cd071a23842d7838b0d16534c558823d17a20db42c388dd25de21643e6981d179d23862e6968091bb33b41c68bc08b9b03f41c585af0c22186c30485cd058e533cb1f828490af013c02982b88b9b184430d85892582545415845af8b1216342d7821d126208f42d680fd0716186c2c3941d125e250419583291c52276473781b9178a23745e088e117a217342d785890b1a087430d80fd071650742d6894106520cac714805113b206e44f845cd845e1a2c33a83150796383c42b8e41028e17349f041b99cde16b407e838d07320a545888df5037239fa4ecc5ad01fa0b544f6838d19f525062c485af0b1a08744988e710c3603f41c5941d0b5a55f411e838313de3a52497c67512621a2c1c1831a8b5f03f41c589310c22186c34585890cea0b1c9d882b1056a4b0471645ad8b5a0b5465245ad8b5a162464f892b125e161c64c89310b1a173c65586991952172c3578ea51d262764102821d25820a34a32836907964bbc72c885b10b2052c06d882d0f9a25042d784190da527662d68e9301fa0e2c308861b05623a041478b808b9f1c8c65245ad8b0e16242d6960f195516b62e485ad0b9d27562c385890e4e179a2d6c58719321a6430880fd0716186c15082b11702162464f86390b920da41e592ef10b6216441687cd13aa1c9c32b8c8f19521abc36985ad051e3a342ac8e4293ab16242c385e68b9f2754a3240fd8b0e03f464c823d19561a642c48c9f1952172c35785cf06ea179c3938657191e2754a32836907720f2c9778e491d7621642ac958493ab161cc038c988b9f162407e8c9f0b0e32642e5823d19563b0c1dc98071b7103f607e83c90b9d241e2c4858d046e0862414c9d51c89173e6ee89d901fa173c4988e1710523a5c7438b6f1cc64c2401c83cb1c92052c06d83830b0e162461a8c31120e3982716ce73063d20a607e89d9074a377441483690b0e0e0c5fa8c3105c2189434c94009c2f184430d858925820ee4158482981fa2764716823d1bba31044ec861b0c224ec4498868b0b1219d47398829063d377630d861113b24ec449885891bba0eac15882b5258239cc70b4ddd8c3618444ec93b101fa377470a8e73807e16342c5809b01fe00ca6eec9d901fa3774716c6110c3638561dc82b49bbb186c30889d9276203f44988ddd1c2a01049c94e159c2e0d7c6674dddaa3e0bbc00c80270186020c4274829a58220a41584dc18c4a36da5b7c6110c360ac41508ec293b3173c07e838316de0b741bc8b93047a2f442c38bc10c4a1a641b4940092071c8c61d4829877203f2150c5890b1a08ec10c40fd8b9e20a44ec8ea712621a2c33a82a11c5a03f418e8757835e527a07ec0fd16de0eac1e08e850eae034406b8dfb2a3e37723abc9311d2a03f41508e2d07823a1411797d712623a545b783c11d0a08bc1d5949f1c2a) (ReplayFast.packedGroup 6 0x9be2c4858b2b85082621c85ea839f0824092413381b603742d68d331d1a045e0499516822308c4119822d039e3a0a004cb6f10fa0022055c65d08f501ae20d934a80132dbc74280088027186c3048aa704820a12004c009002601ac77082272b3639ea035c013001204cc00980ab044e045c0048b6f2c9204441378e790ab201aa137d59b0011073e30d86091cba530c551406b80d6019cacd8e0f1bae1f0455182ef2ca102ae08b801300d6019c0048b6f2c920444b098e2501562a8c177830d1d6e060c0e7964f1bd5073e0048013026702ac138959b2c11045e00980092c2a02aeacd87c080272dbc3ff84b3022e2dbc282811702222dbcb249509068e387c76980dd001237ec4e780370e761d547708ecb2a661de400981812a9655240e78e3301ea06449f64013822e2dbc3ff96492a1204442c49601185a3794009927909d212cc719954b2bfd004e0048339185a274c08b8de516de5924a8489cf1d9604445b787ff2c92580476980dd0b0e162c1fa84b301120d1caff873b00de0604aa587470fa20aec719800d0026589c05584c508ca0fea08bcb6f2c9204441378111026615640048b6f2c9254246fd89cf029a161c2c58509006e1cec03787550fa20fd40428749022e54b46f141179d920604aa4954b022e004c71882ef07fe5534b1e4509822204cc5b787ff2c9212ccaff413380122dbc3ff96492a1237ec4e781330222053419c85870b160fd425980890a1230b44e98741098a275c70496271c45275e4e7814d0672274c4eb87410112131455081811bc213246e896271bd12a8655a8727154130b674b8b6e93cb0394b5149d3806e00e401a8e0d1b9d273eacd8c328e9313145b796491d92132476b8e3102aa589a284cb6f2c920444137c0cb14c2582c04980b082672dbc2c492e5022205345b787ff2c92584c1378deb1c323b6406e95091da2013401a873f0ef2073c0c8873b0eaa002425987411c4a1314122954902aa03d4099426f9da201340888b6f0ffe592476c80dd2c260534a8484b31c4a00dc3a4400996de1ffcb2495090222161c2c58c2d04de00242848ee11db237acb0980dd096638941fa803708523b4402687498e8227c4122450996de1ffc1378009022230b4b2495090b0e162c25985091d3a3a6c6ed8e130ab2037401b83f508523a640268741099227c4715450996de1ffcb2484b3139e09bc0048111185a5424284804713a61d242ac8de32c7e3802284cb6f0a0a2dbcb2481110a12156474b8de28a132dbcb2481110a120374530963f1bc5273e30885870c12162401b8a271c3e2374368865f139d274e13780090b0e162402387490da206fc4e989e50e4e06e23a4cde52c7e380a284cb6f00de1fc428485059d2e3792137c61b0c1216242c68505046208cc11682271d06397c738826f25b1141610f85890b1a3a9411282191d010026282811101aa2dbc3ff96492a121d2470c84b30012389270cc11116de06042598e248e931ffc0888b6f0e9238640c084b31c2538665b796490e92141408880d5006a30b4a848e952cba3a623a4c505022230b45b787ff2c9254243a48e190966387a70cc11101aa00d45b785870b161b44a2f84b313ae013470c47498a0a044406a8035185a2dbcb24950903023a543a486d1112a4e1a3a4c7491d9514160888c2d16de5924a8485892c02584c71f95ff0a0a3a7411987491d9649e4274954b1c651d2611981110302035401a804d2a661cec3a48755225a5522282c11116de1ffcb2496131c7e57fc0c096010aae035401a8c2d2a12156474d86d10466148c7238ec9009a1cec03787550fe254a42828e31098a06c42a64e4782222dbc2c4927909d2552c7184e3f96de12cc3ff4e0b8da208cc4eb49cf93c606e44e74ced8b0e162467647ff8b0e162c5b795d90ffd37ee74a8b6e8fff3b6c0888ed501ba2dbc2c3858b1bf60fd421484131d4e579c0a68e0b0a061ffc3fe87791c7e391c6f38ecd006a06140268eb3269658b41198e9e9c8f03740e94e3f96de161c2c583f5086a3b9a705cb6f0b0e162c1fa84290112382a706cdd52c2a376a705cecd098a132477196271c6937ee3448675097a37b6b0b87d49b7313242814d35ad2e0af2699c0db01aa376261bc14d027e38ca619c04d009639da616c14d150b052c74e4a6181ba3aa2513c03700723832122cee128b23b42088c111048a0f2c0d183d30c361824a8f828693b3292c00a8a60863b16246168c33186d09164ec8111048a2dbc5138e05094a59247018ded1c0e184434586090cea0f2c1e983d11bf60c7432f8df905ea587a513c4b31c0927667428b6e82232dbc1228df11d0a59245e28e591c9e1094705963f1ba603644ec8111028e0524722975b1ca104460888e3f13de39040ee8e59045a00e402189ef1c820394027858d0b16026c95b80331c4e03d4aaa89ed865e24c472449d9ac7e04444a048e19c9238fc4f78e4103ba03d404980e11c16389c19782750e86391c3be85328223394c72c81111c8a59242528e510da223845e288dc91c3184430489d882233964b248e4f047e2a8cb0a82ef061a382c43e8e51029258fc01b8e47084a186c3048dd3050e03640c3811111c227b472042b3862a578a122cb6f1a6609141598b6f0b0e162c51383f50b124b9421a8a849737088c1489580950b398c55a8a839db2)) (q (ReplayFast.packedGroup 6 0x25bc27f86b109024aeca89851b099a157436b883d0ba2172c1ed813f01f20c9a061c6250e3a030c4ce420d8e3a22ba104c019041a08249ca88ae841b01ec03f8a670a2d082601f8043091e5bb433884be818756744c740198322192c03c8017075a082412e80190792030c15a40198412064401f8019002e010ca0d934102ee19e43468523098101661bc8058841306440f6c019002e05d2099c71d13f103969ae86033021027e31493da80af0e1c02b409d8296415a02fc6932b31017604880cd0e9e5dda02dc40b09f1016616394ca80af094c319874a800f001c790809d2a8a18b402c805712c1016604e86310c5a011c7d595450b2a436402c90e101ce11da02cc09d0c5a001c790844b12c1001e00380472c1a3eaa02bc42b0852438422590d8800f011c7d5804b215a0a8c04f92c1000e58fc1404007809642b40238fab054642dc146809d000e017413f8f2100ae083415590990322560404d813306f205d202bc04b215a027c960909d008e3eac15190b7051a015c02c805b00be0394104909881cb155c04e827f1e42039402590ad013e4b0484e80471f560a8c85b828d00ae001c02c805b00be01740f6958105de060481190e725a212a4044808121ca11f42ac90e08557011c7d5804b215a0a8c85b828d00b2016c02e820d21320aa669a81d0841b012c856809f258242740238fab054642dc146805700b2016c02f820987060f140f690c305ee4e6c81140e5813a183471d8e392d99027e04e860d1c7638e4b66809e81c310a42ca409faa8a012c85685b721d6011c7d582ab2a86169c86982a3216e0a3402c805f00ba011c025804d123e28041c8839d0d720b0c4a288b10f2a522c0b787cf12f223ec4cf85d90c760b74222833b08be1fac19a409d808e3eac02590ad2a8a38ec71c809d010a0394073809f05520aac15680bd21a61884b1293b50cbe550c57d8a01073a22c204fc0471f56027407080e50106012c856821522560794142409d808e3eac02590ad2a8a38ec10480c5005600a404e809f0b765cec2054209808e3eac02590ad2a8a01140268e3b1c720aa415182ab055a4edc8698621018610fcb1283e10412197c230842b2d7a10242de82132a8608344c1887308b24c843f384fb0aee20642ad89c4841b5514106890f10de0e44b7d816712690836023804d08b218ec3f388690e0e36cc35c8924841355141f0843f008a21c44bc820d057649dc1099543123e082401942bb808e012c02684052e9a277c50086370fc9083643883e1276a102410995432df6247c104ca010722059c4a241f185220af20d5c42527bd04ce0c080ff204504a697594cf042902ae24f84af0d1d01a69268455248d019e00483e70d1219d425c401180225a7403483d300cd01a603380112ca6392c6fb80d31d19019e008809300ca019c06580ab1c9e034c06f8df11c8601a45e2827112622382055d69d002101a601e858d0b1638f2008c1330022035c0668df70126390c06581a327a1004609980cd0126032c0f88011120e0f347138df113da3902008c1f102660334049801113de0f346f8401183e206ac10480ab02f61034049806500d2019c004820d079a394472096331c9a0f5c26483ff02521f6c0089606841b07c404983cd1c4d07c60d58209015605ec2068093120e07c41e98e450b12394472c96330da232720f8c90707a620a20bdc67d0d1205ec27a41ab835604ca055c133015606ae06c80931c9e035c1e98e8c815707c409980d7019a032c21b80ab041a37dc13781610cfa1a24a9b84f90356076a106c3d3015710dc0f8813301ae024c06580ab1c8507c6099809303e208342bc856d1ca5083606c80930af6393a0f8c13301b2024c33e868903e213d4279826f0ad6393a0f8c133012607c4106830d0576389c2b98e34861b39442b98eda8577155c06b80cd0126019403480090afa37c47218e4d041227bc1eb84c92c660ffc3eb87f90a05083609980d90126393c76a85651dad07c62c4858b082105ee21595ea826704cc6f080931ba609bc0bd415f82b2076a099c1330126374c6f4815f1b9a06ac10681f10aca379a106c00907ce1a2433a89fa83e3024c6e980cb03b5057e6f481331ba2024c6e980d301a2378c6ec81f102be08346f3415f841237ac6e7868b0cea02240af81612bd623746ed831f1bca599c6ea420d8126374c065962083e337a40498dd30012032c1f386890cea13246f281612c4213020bdcde301be0f4c6ec41338266378c06f8dd901260f4c6e94133812615a46e9409381aa033c049960b1b9a5a946f44093826603740bd8a6104ea013c4f78eaf1cf2024c1388e670faa14cc70e409381ba05ec09982711cce29844f78e7903ba013c01e8093261a03d4032806701961df44f88e310e8607c41968ebb07763a6a0f8c06500ce032c197874282f704cc48380cf057605ec1378dff001204cc1048e0704e237cc2c88df50b520f3c7018e070b0e16246fc86d11b5d05ee06782bb04de37fc00481330412381c2c382711be6164401e80cb0b1210dc0f88def120e37d42d489cb02f637e41968c9083e310dc00480cf057609bc6ff83d70266082470382711be6164401e8069019601440ab817b011a37e411b8df50b5207c43e983ea83e3077403480670f1a1e0c3e2820d03e20cec2eb42bb8266024c06582c70189) (ReplayFast.packedGroup 6 0x17ae1bd894911fa0e5c99b8865251e59d444b45d786fe165403980210bae229c4c088ef0d3e1c0c1b4866f0c6e13fc2f5896c8c6f0da448886970c5e1ab431b466f8d2e18bc35684fb122218dea6e833b05ba1b6443345d78d5a36cc43387cd0bae22dc450869f0d2e18dc27d866e8c6f228434b837f1b66219c3e686ad0b2a18dc337c6d70676228a31bc073004213fc45485eb892a57ea2ebc37f1b66219c3e687a30d5a1654039805500a201d42eb89010bd6125431b84f50d8a24a41a889e9073a0cecc0e82dd066216a490346378d2e13ec36b833b125117ae0398055009e01dc2a989970a2e13fc92d45d7937616521bfc5950dd625cc2b4855312ae175c4d385870d4a06fc356978510ce2194399837f09f6134c16d82bb138218bc3818369071223cc34b86d90676245a1bfc1bf12ae00940289461122e005449e8073004204741bf947913810dfe1bf87028bb305340a586d68baf009403b858f07ea16f427d81bf0d2a26cc6dd805500a617242e585c3135516f624a805500a2501c33884f48b2b15442ca45bba1ba115487045ad809e01442d2c197032a3eaa2cac569009e0144453901521ce064c0cc933b22b915f602a804f0af3454c7de8455229515a602a804f1ec50c7e354831e89d70554098813709d604222b2c5651eea10647b74565882e108c7b84541836a154a29ed33d0a2d14ce0a382f70689026605882770131148604a852302ed142637682e32b4114161fc951289d3021404185ee899b48d47ff8455247503c621b80f0895f1074212924888bf00dc01a8f0082571d8c0954459852a0a448d443db9fc63f541478ffe866f0b1ca6782af25d25a620e0c02b005e05f2099c6a906fa0c6a03fc1430282484203ecb4715ee0e44583407b8f7a4d8c406885f0a4217d437b4079877e534a034cfb121f20a44882404381a6115405d40418656396a01fd00b053246c200bc459002d00f630386170511005e00b8041007e0e0c18c401d90064d7c943401b8d260d6200ccfbf0522440a00bc01700f6257a00bc07b12ee006403d88d3066e04cc03d83db13f21a6c0e08465135e117c1c5801b002e14f429c898f278e267200bc07900fe01ec23b8337002e0064062803d003a010caa1840b00d2112c77f401b87160cdc03d80190036007403e807f016a115414c88af0a82550c10b840b235d117e03d81c108ca26bc1ed89f90c520cdc099803d0086535c4a1845f016a22bc2a083b31eca112c919445f866e005c03c8019018a0ea401e80431ffa112c77b41c180f604cc03c807f08ee005c00c80c5007e070422f8f9105f20bdc7fa83c71fd9117e0e0807b07b627e431481330d361b7c03c807f08ee02d4457845f052a0a5c257883510a64bca257c133007e386c74582f907923ab222fc07b07b627e4314807900fe11dc19b813329ae250c1d9888f06e20de490d41c180f60f6c4fc862902661a6c36f863f00f201fc23b8337002e006406280411cca3f0c05a88af279a216c42981c12f420a5c4a183b322ed116601e8041078e0f3c140433780f60cdc4ff444f871a535a1e2c1970332423a16cc2f721d904ce47c807b878a0de4227833700f601e403e807f02661c7416c444f866e0064227871d11bd113e22783db066e1c74507894f0c4a24b4a6b444f866e1c7448243db8e360f6a1fdc6b10cdd0f6e19b872313fd01a60349002877741247a0818122110cde1fd8359066e0eec31983870e96095c35683fb07b6250c47c840d06d6223a1ddc3bb07f627e221cc6a92549103616f951c87f70f141dd8723140a0eec01e804107f6209c4a543fb8d5a0da41ed83bb2a3a0b7c1c188fe87d7149c0be43db80320eec46c872311a50f361ca83cc87770eec1ac869307f64f3442992831b6625da1ddc3db007a01041dd836910610eee1dd840d0c7a0fac1fd8629280a1ab435c892287771a6434d83ba881b0fac1fd8019117a1a6c3168629007a010441382d5273a230414282df04965f0a1f5c62d07f618a400c803d00820fac1ca88bd06da0b7caaf82d510a60a146d6824b06b50fae00c803d00820fac41388c087d70e6c1f5890a87f7006401e8041066e257c46288e7081a0e541fd440d826625643128019118a00f402094d707f7209c49943eb807a01044134337866e0f6e1c183c4879b093422743c5807a01044184337866e24721ddc13311e90cde354803f007a010419b801507064a944188942866f00f40208359070620c2156cdad25060e5c33541eda066420c2ac908680b31a649e64057856a4bac1574019a72a0cdc1568057007a01041298059058e0a1430681ed00320836247852f0a7614b200cc01912720054489405780ae0eec00c89f92636083219bd395066e0eee9ca895e868f12fc2478534864f0cec16e82fa861b01249ec42bb9b664bf4a3c42ad80321c149ca80570e510aae94c929f1b6508369ca8976841318ecacf401980324e544ff41338082010c35280f98c56169200cc71f00f600fc021807f0e36082400c848d0a2e14d425d40c389fe1ac436b40198186006403d803f008601fc25f85172e9a0832061c2090e3604cc00c86910d4a0834ba682ab0186264c4be89d101f2268a155c987133225c44d280f9890233d2061c20d2e9a030c9ca89cc81871b7c2c0942f10b2214c42e87f50f9a4cfc39b80c312d6))) (q (q (ReplayFast.packedGroup 6 0x44540c0832f130656e485c498f85de0cec4c789931e9a3c9419781831e3256e47834993830e061481591172b720cbc848498f9e6e061487c498784ae0dec17792ab2a5a1ecc4db4983a0ba4144194903e92ef0cec35986d68b9f061c79243fb8e3625dc4ba871b0b9e0fec0f5869d8c66095c1bd970087f725f419d82dd0d3a18cc12b82ef06f65c04191858113761c6c07e86e70e4a1a843918d2b1b4a0fec2cf8d731b7e1234362868f1aaa11cc175952103c611940438241241a04742e2895301c212fa4bec9bb0e361c8c6c549778e4636da4bac72306b125c61d297aa92df4c7c10a496b8e3628224b3c7231a55258ec0484bc8c6b18d4a56495fa1de12dc32785c6861f0c3cadc44e781a2139a4aecab107220e6c5b2495b81a208a414a82bd09cf139caf94959848608fc140494f87ea1a9425e47e9828610646dc435586da0d522fcc5fb0bf25e4a26dd40b0e19073e1bb87e8835708c40d5400d844654ec3a880b7001a003c0e741a989b606a4858470d90d61c2c435870d0c761ae4a74894f18c9255e215968c92a7135c2a5494f90d61c34391886b0c76206c634494d8cda0d5a4a5c71f1b31252611a9738928b1a8425f494383ae0754046493d87e20464019493989260f9249ac03500763db47a786d11ed10c0634d8300911718a44454597807200ec312859691ef18d498548d1812a05d2455c43108ed22861cd88a091471c9c1ac488b806a00ec229470986de338a180c039006e0db4bcc406180c2279c39189dc80c718c412b837d1add018644580630fbe018401c803b006e56b44e496c511ee1a6c16f830080c701841638039006e0de4a4583a527ce23dc19b82db2cfe1a6c1ea833905fe1e7442c93cd12b501864ba803512b618a403089a925621f8442d947913c50186030871f13d501864ad862900c225d4468863f2636266c0b787df049a0e5449c870880c3234445589e313ba1c744f5839f12ea02d431f800500c2018c6d988690f1e228c125825705360a7c3ef82c5002a5d0c3ca48a38d2600e401d888b28861f7cad688a306f224d44e447e3a8f21f8ca3d45978d32165a49cc36f111524d616a888b2ad20dc447b493381fe06d40ba49318436087404580310815005e00b92b6925b005cab54929802e2f1a492c0171af9248e00b8abc923f005c8ad491d802e5c8248bc0172ead11fe00b847e9227005cbe74911802e49f2485c0172dbd241600b97309203005cb7d48ff802e5aea47dc0172dc123e600b968e91eb005cb4548f3802e573a477c0172ac9239e00b942291c3005c9904497802e125a165c0170595213e00b884e91bf005c9c142d7802e0b5a46ec0172625124e00b849291b3005c98648d3802e4b4a462c017259500ce00b8032811b005c04648c18dda1bac0bc48bd802e18b4ab248218c7a208245dcf4723ca112c8ea48a1840e228245bc223045e3f2245ac28704b2095c0ba48b1ae320e6c1ca8c4c915f1a24c0180089153189434a942f2f064c8a452c6e92ee1228e35694fc91431d9497d96b2911f070c8ae487f856e4a5243ec5f70bfa5e8c979487382820492428c38f10a114f60b0853c83e303440f847e985c61fa21aec6b706b90f7e29b83de90e31a34650476d87261db2410c6b710411b8e37196b090df1a6c97c4829871a3592099c2e3026508861109664904f0eb44da4819819a5dda2dec3ad0b791ffe35494528ff31aa4a1d431b8d520c6a190c6a90641001e02480068fd7068ca7d47e58a86371a3edc6a922611f4e16a83792da91f4635495a28f8b1aa49f9479f84a65be23c6d69320dd1df637194b68e9f1aa4b72474b873e4cca3a4c69b2ebd1cee30697728db31a5ca6d45d78dd65b622dec25325ed1666354859886ab1ccc94782df2abe17dc1aa459599164f322b4c89910fe51e444b44ab8d8a5cfa1bfc37f130a22ec4e3874912d10dfe255837f0b2a009403b85d70db222941fa85690aa616f427d82ab11691b662eb873b0db2015402780510f3e436a36cc74b06fe175c0398071009e076c43f81c30db23eea39dc73b0bad1d2e1bf85d70e93119439d47438446576a39dc04f00a21d222ebc4ab06fe009403b83f512a6229c039807103b6220cb0b81c31e5a4544225913e895712ac2eb873b114e23bc34d874310ca1ccc9e689528e875374488473b8e76175c25585690e86154a3a4d0df0db2402a3a1c8e900aa258cbe5895d26ae2194399948910fd1cee1bf85d70956013c028846521be402c36c88a10d364f3442992831b6622d236cc0550db2369a2ebc5d70cdd1b6602a804f00a21cec22a86d921b51cee02a804f00a2437c36cc19907861332337c0210c6f007c0ba45d786fe01cc0388055009e175c4a988a503b621fc0e18637229211547dd45d785c612ac2c3859500a218a42eb88a70cde154c4b690e702462442337c6a92e562444355839d29821a4c4bf463780e601c4027805121be402c0c981db22a1175e1bf807300e20154027805108ca437c80581db2c2e0ddc6d391511eee489c0c288748957161c1bf8595009e175c35484ab130222dc31b82e312ce1194220948b11b60e7c05a900d08b6154c355972a8c6f175c25585eb929a24a400a8a06895718bc25545d78bae22d42eb85eb0e06281a2f5c5d712fe17ac480863706f2253231bc397266e219494796751131) (ReplayFast.packedGroup 6 0x1a94aa74ec39d923b0a767d0b923ea0cbc8ca426b84fa09aa765c60d2e79268e4d18f90927324e40194ec98842106c9224ec7ac961a941014927816e0a4414a91a69213249c484905f05ee45ca0abc1572c813b16907918705ee421216cd02905b24412493c90905ea0bcc81e4909a2d6415417c91f691cb013402580471f9d0c06493890906022392757c037007600d47854e7bac96548473d4e399c723aba761d259082a493a6fdc04d1bf53aee20b841d21a93926724901b028240aa6f7cdef20313ade10f821b13ad3a1673b8e849c73036c71c4eaf9c72037c06b8f289d5b00dc01c80351e0505fe015817e9c6338c48884eab885a4ee2257c417095d22be33a88ae9d533aa48ff90cf065a469a754cea9217a0ca48534ea986560cbc8cb4ea786560cbc8cc4e9d86560cbc87c4e99806e00ec8394e958b164e62749c1890645398e0248e629ccb01247324e2581b63892746c329211938367068e249d171b0caa18e8a9c57051471541cd827e4ddc0e64e8ba5ca13e2718ce31216d383606f8e0c9cef08c4114822f1cf245ba71fce771c7d3a2674491d9082a4782744c4210836473a742ce790b2139ee2c6868e9cf356f44eb4e77883a10948ec4591845608cc8b343ed808e00e42c8842107d93996026804b2149398e02580471f39392e0248e4a9cbb3fa40ca8fa09cb7011c7d44e4f877e0eb489583189c9b15648f646598cb213d2725c0471f31376e1198dda813b299c04e4e49828e051409e90909c8f032c719804f01193906029808c9c7f47a421091d09c7b26a45c04e3b83fa0d3418c4e399c72035406e8f429c733c8c06c910a9c3f387c7d780cd1e4538ce7198e3901b2034c7774e399e5203347db4e3381aa03740678ef880d747a403591da9c63064c7f24e2b829604fc80e4e25aa1a542c7ef4e1f81aa033c7794e1b8876145a70cc2e505ce23e448083e49c274bbc34c950e91ff1ba4323969311fd383ea6282bc9c1b03447db4e09882e4972214c05508520232700c145039937fe934855924dd37ee0238fa49bef034406b8eee9beb109c003934a9bdf064c8754deb8326408a6f1c1931e413786213841b20f501ae026806a9bb7109cb114dd9851e0a547c34dd7835e4cba6eac8191f7d374612695829b9f20e4a6f95289b9b155c77286eb0dce14d26e3c6e90dd6153a6ddc6a906161a3a6dcc04b008e3eb26d7cdaf237608a48b64daf845608bc8b249d793ae36bc1188223233536be4eb918b044e46f24ebc225046608bc8c9487185ea0be48b447a9839a4dec05b476384665d1a32cc1b109dd08de11b8214824b08ac19596030f521eac3ad877f0cb20492020c13d065601043b18344905f05ac01947a7941228f2175c2eb10e118be326862089431b1427a445793ae0dec38185310e461c94317871b07f6163c60c8d7b06b231fc34b82dd0d5a0cec4b88bad07364c94433886d0f4e1e743e68d4b134a0cccc0e86d708ae089c08f85c909f613fc28085d526064f4c6ae882f03d61284362875b05fe13cca5188389adf50acab94d4b8676081c4d249d79a960fec3918d6f13ae1c344068d7da92a147a6b7c3fb12ea359635694309a970dec31789709a6b56bc1d396c8801b0a4400649a3a0f241cc4d19042900b13fc40297109a6700541ac40ed81da2b6267aca6d0e4629a240dd7c910351e9610383f90f4933a609689ee99c710c423e4ca1af5618b43198728993b18b4648c3832f55322e1c78a5a98671c7450d49b982fa26e40194c2d89024fa4b884bc784a62dc62c386310c412dbe6d6928305c20e446744abd8dea1a4c0df43078d520c1a558d49b26492a8e246850d097d27ce07f94f88f4b02d431f935313e61e94301977e954319e434684b894cf05240a6814f2055298604d80a10569283e07f815925a250944684a0995f60cec1ac4a078d7e296a502d17924020bdc83541e783ce08624ffc38d14b527ee8c282f7241927e6044811d12c51ad635c86b50d6e31c24f5c2df13d527be0ea816493db4d140be49eb85ba311a4f4c053047602324f3d6590d1e50340be49e3830e061481940e781ce06cc06383a502f1116e05a845a93bf119454349dd873628924e4cf5d20ca0604893407d80fa0e5c4e449d7973a0e6c63249cd95f60e6c4e649d3a9ce33824e6c9cd15ad274663083911a95273e64383911b3d273657d839d071e0fec67d49c9991e0e3c67348578c1e181c42b49c5938a2d8c1cf8ade938b0e6c1ce8ac8938300ec01c80351e6526d64da8ce7191e0e345dc49b5936a2e1c1cd8c46936b0e541c88b76935f269c628839f15dd26ae5c98acd073a2dc24d4c3912955269e1ca838d07262c024d2c6b90661268e20a874286270c4cb1c817c8bb7164421085da933f1a6c1b68cf2933b0dac206499ba2e247d417b905c9333125445249978192031c014808304292496223892493271b0ca24497da5ca5d42481c68f09720f9c00443fb8e4a0fec38d890312fa263e1d3942492fb1c6c4b3897d0e461c6c2218da516b62b044c3898388ca355234fc6392ed10fee1bd871b07f61c94391869f074e0efc1e18982930f070c94d851e93071c0c652835906762b046d28b5b294652f24b7c25725551a7e1bd83fb0d3e1c8c31782ef0e3656bc4ba8987079e0f4cbd582d312de54b45608ca50676263c7a5919523ea)) (q (ReplayFast.packedGroup 6 0x1a4419196992d3e172456c8f4d19fa0dac61e4ad98d5a558436a43178c5a1bac30a84472a623c0456c860501025a7c5329407097619c435483170239462e6a8918b0065464e89682552a3220c44ac881104061aa425e51798dd614b45df861522f128c651897e117212c3e5878b5ca31f55ecaec865e99571f344bb8caaa3171a941f89406a30f540c04a8e6ca2fb1adc35c8c6c80ff40b403f9096a24b48ac8928559244d2efe8be915c927b02245df45db83f624f2116c22d0bb5461612a8032a2fb499c2ac926ca2f31814780517781fe5e528b9d317251945c60db9424a2d7046408d803305ae5082876d0ed19c945a67de8199213144b6328912c9c331aa424a8e18961f5eb458745cd8c3618242c4858d043a4b04b6885cca2cf12dc18f4d0197a24dcc6804ab995720d628b1d4391b653db67b6904e9ebb3d7484b515ba01a479c90691b31f4a438255cca691572295276cced91f7544fe00a8a4c9c0342248f7921522ba3804b4b934ca0bb4d3406d905ca26f365c66e801519092b1ebe88ac69053339c6158c8f1b3e20a45dc50eda1da36aa898cce519ce1f7c62388a919b9277e4ef8a74a25f1b14bfe50459b4a338400a8c88a083005457b4f8d95563ce6527801514c5260e4c18d2a9de33ce414782951de13ce679c8ef69bb3376482082911f19408e8118f97208a416a646cc8d067630a2896c6550c413896070932b25c90c1e17683071c4944a6765828504b224e2885cce513523372883c43b086e197a881d103032a064c7ff5103a1a2065c7d44f4781b603547a44f2d9e8e443c06b8f2c9e8f036c06a8f469ebf12bc7af4ed18012108420a8ed0a1f30e4c3a450ef8d5a1a5ca6e833b290920a619d8828a1db005464650eb980e2e74662844f18c943769b19684a1ab336c5d6880318fd433e32280bd299d29e66648a7918d11cd66728bb70e6a3232861d283266d42f698b92a30de941167d2904494fb0a5453e50b980525bba852cb1b08ca2c8a02dc5c100b50a9e153928aa11b45748738193202924ce499839b1355386670c94b8a11700545bb5087920258a280eca8d1512297c00a8a48860f0c1cb1b4f999f320a448464fdd8fae0ffa7cfc22d0466275c19191629c271364c0f84d28157384c0554edbae1e449a709c6791db50ba6a34901c828b059c174409d828a02724d4c6251c2524ce1c689a887d7028c1f54533813624ca115c22b0a6507c611181f09d9304f4aa945cd8c22173271dc4251d912d0e2488b428b2308bc2c84cf7870638ea078c57701e1005e027801699df0804677474380961d0a3e8c25319ed16fe36285be83571abc3e840df81be06aa48bc6c5122d2416354890491f71aa447d447f8d5211fa1e2cfdd078a3e7c0ca8faea0fb0e7c1cb89aaa0f706ecb7a8105006540160268047200941e63619752a0e719c4bae4e85852a02ee06880bb270a0af22dbc5b7126139e673c8e84a0df136427081ba86c31bb41b05027865a409a835c32b065242aa79cc2911e713b6e343868b1db5419e06780db1fc5419602a803309260f742604ca99162419467f838d195141964588bce9e4b3c9483e487b90f6227a82ed69703a14156303860f0561414682880dd01b6479a828d11101be454a824c1ff1dad40f606e80cf201940b60a5813f21814076895821d05ca0c6a0f4d63705da07a41414acd828a4162565cacd13522b2a48fc0ff02f918de31b891ea03710ecad485e6a03333941b58c289eff3dfc8af4e1f9d5e1d8a6f7cdef22c137de6fb8e1e9ffb3ff4b8491269ffb27240c281831bd63bb27f6c8f906413dbe30b8607050a3dbcb1b42e982d60ba401947a587321e9279fcf3f225d3fa60f282149bef036c6fb4e2584aa0a12706ce251c1911668f2845901a2402a7eac0d100193f0e01d803922f911667ea91e487b711641ed8fc323953dde8a8908103023dda7b0d09703323eea79fcf61030241a2791cf231e7e3c140c290469e47441c791818720513f7eb6e93109fab437c90591b120163e560a08fa49e7f06040c18f3e83cf4b040f3831e9eff422c0c08f7e9e2b3f548874e499e2a392276cced91f293f567a3818120993f3e8a89227030a3dda2e6c61b0b993f0e14c918e9f7f148c29a4fb791f24b82638c6b10d661abc6384fa5865a00327cec3b90e3137ee0248dfa9f0f0b9418f4f439e8606048254f5f9d9249a2493c091124d3a167428e7722c608b48de4a839506381a794d02d030e3ca278acf151ebe06048334f0d830606147864f7586d60dc46274f73811654fa7b7c6070c2e184418382849edb06047a44edb9db602aa7b4c6312b513b6e1848eda9ebb3c7c0c090209e9f28e4554836d14c53d365618a6b06da28fa22cc45907b53d0697182029e6f1cfc3ca82bd051e0a547d64f338af614f2792c1811ee504061408f1102013c66304861b05113c46304861b050d04060ae8101226e02aa785d15f1efe06149184f07a2be48c40c1908a9e074b847634f018c1a51da77ec6072f193be677e8ef920613bf6b89818503063c4277cd6cf1e593bce1d981ba9c9344a481a81871e6138ae7158e489ddf10b42074ee584d2513276dc15d27c530c6aa1864b2f3d1b760a08c308db7094ca1446618db6198436e4ed983023bf212fd6410375096e15782b500a6187c12d825f12712d0e3528b429daf) (q (ReplayFast.packedGroup 6 0x2da69548bb716d22d9c68a82df2ce217f4ac151978b2a311a808d011154941161c39454a0231ca47118381056e1ca4a9684a91c4605bc808469da9a61a74a1284572a4140465cd854b232135fe8088d7e9c4741140df421184225562707c22f1c1d37a672a8e23030237a28cacf6d2221464e7bc90830302454a8c8d3a30e0227264e489e31e5e060c78947358e6a36aa6eccdd903023bc25cdc3c3173546267fd91fd219a471c7ca91a4973758ec5cd516fa002480c8e690d323563e560688f9498e30a5414c919097372e6c38e8b9b18e2059c0b5910382c20f4c1e58e1b1fae56bca9b8dc5085a10cc49c4c7182c2386c5cd9537086606fc0d384fb07a60f2c3918f8d2d3e181c32093d521da44dca1788590f9a1a4c63891310da60dbc2e589cf243d2e6e88181a709f6550c8b7816f173545be67081a72a6e10b4aa18d991ac62a946a283f907961c6c6d1836f244945361b88c24a2070f2c0d387290ba636946b18d7b2f6a11e22e9c5310ba516460b68169123a12944dc42318b2208c48b78229237943ceb3081be985b1bac30686152e092e6e6b18d7b1a8a366435d83f9185902460488b9aa1e307843ed4f9f8cea1a249fa8008846308c47cf50bfa23640c417b90f29b773c446dd8280920719d43458689120541260709049085142c6840920b05ea489a0bfc7ff02fe3eda84ecbc704a6574a7ebc60d0c2a197a700c4bb086251726f5c43513d126fe213842324d126be1cc89ae9277012c0238fd691e30a3c11193de919b10647004749937e23c449d874911992a3e77e969e8ffb183c30b865e8baf0cac43943179bd63e5a067c0a9019e152c77140cf8152186c30c86090c22175c2c5858d1222154a054d455062e033c054915d0ffa2a3c858922f04ae50941d389f3213942c607f81732dba00cc0fb87d30e512a3e91787ff202e06fc527854102de2a3a3fed15d245e095c3fe92d1010254b484ecf7d17da061455247fda45e422480b8aa91472293c17a82f9242a462411f8a8f074e56bc92182030ffa18c44b84a8f951e563caba8a18a12b095c5f64de39e5e378c77f500ba002434c0c9913497d71bb41d282c728360f541408f011dfa2f1c0f14317819e48bc18b80cf01522fac2a081be97d7457480b818501fe5c947be491f812a247a18bc0cf0e520c5c9e740cf819e2fac2a540cf8152033c0df8723208928a687681be8a832aa45558a8f24c62a62067c5412f72154c067882182de152a3fec7fd10420e6c8058aaa904328a41b88b668ffb293c1b88bd68fd30e6c41040cf8152154c0db8337032226d491f913321a23ffc90e80cf029a3d3c0e886a90ef21ff43f492350a96500ca034f61a2063d84bac50198d3253027a7cf4f20323d3c1b7837117d134563128d14a023005463d431785aa0c5a62accb11a3a005462a407d80fa339c583839d188d25661ea895906a1402e1b88c2a9c7b1a6c16f95828f53050c3d44e01884e45326fac2332a651ea60a790908eef00ec01c90f08a9f38f48868fb9223242547ca90fc899b052c09f90be82070a541478fd281cf402c80840d5a1c60cbc8da40a9899a02a40738bbf2d3a4cbc0d6819101ce375c9218f7d01aa56cc77c40d5977e45749369015029a035404887a9052a11cc32e91ee81cf06c42a740a9899a1ddc84e8bbf2d3a48bc7be80350152490c23990e722ba49b432b865d027e06540c280d5020649cc8f7877b046237d2054cf7d177e03fc1df83c101ce47bc8588e01074e05f404780a9030a4572054cf2d0152457490a957f2699380646081772a564574051912d030a286a3bbc4cd213a464c77c8f7d21ce4574844813f1c02490c0ca81030eee1d54a944e019efa457406a8bbf077e0f04073908d1c01464e84e969d177d4276266854aa017402c2ac8fba9f8b3f1484e819321e942c60c890b12119462e33f84b89eeb02247ba5179873a0e5c5225017a2ba060c84444cd937613324ecc9d91525316e51296af18b5292e35b86b914953e967d290169eeb020423d4cc986d633226e1d5011eea2f4c1ca8b6297eb370c5fa836f18812f4e7ba8bd2a2bf51b451e8abf06da29a2266c4cd0e51455e04295d4a02f2beca4c8b5a9f4b2bec1c88fa49fc3106c92a4dff9bfe457a7d2c39d16153d367a88f1d065a3cea71ece3d01b6033c7f04e3da21a03447dc49ab9c7a26aa4e2c9c512ba2f826edc14f1bb52ef60a090948bb7457c8f892172372405c87481931f491336266816f0bb62ef262dca210732296a5f5c16f0aa5176e266816f0aa6176a5e0c25d074a4db25dec553177d2e266e18a42958f10c421583e483eb07d418d4a79a2ae438c0c9901094db32ec62d8d2c929f29b45638ac28bb7123cb6e852d0cae112449e9523086257644a786a52cd2176c9684a3ba47e48ec2ac913294571a4ca72459397822de45c4801517791336247862d05aa45e42a986eb062e5b340db816d02d206d41ea918b2326449416a83d50c5a123c39184cd14761aa4a10952f280e12f410a83e710220f6cb4c969f0b92164c5154a3ba58612ec1f38a792d3e17242c98a3b06de0dc45f54a799dfa1a46b2d952c899b0b543168723099a370c5e88c4107b65084c1044cd85aa0f54316848f0e465f7434886a9284254bca03821514f2500c1ed84cd16fe0e445c8469186724b0c51884bd07b6) (ReplayFast.packedGroup 6 0x317c69c401d857e1c9c00e49b397be005461e483d96fe00545e647c796d236ca19fc6ad29ed08365d18b9f002a2dd200ec2bf0e3e00746b989b3003b1f1c6e487c71aaa33ec1b78359107a0afc00e87c71aaa36fc1fc8cfb06b20dbc0c8852f041a49dc91183c70792076490391dd194a452419f905c8f8f1f1c67c8b6fafaa0d62514c6291a211f1e514836f06b21f1c9dd8b6990ca1ccca794ab187222dea450cd8518fe22845d6401d803a35cc4d9ccd11a6631ca4cecd0b002a314a1aec3910d720d7200ec01d057d2536bf38d568f8f0054632435d85c20dbc473401d86ba37241ae8cfb06ba0074652836f071651d49b1885f2ac618a4695435d803a0eac1ae89b31a660eac5c68359196e14ee349859486bb328c625836f0d6e4efc5bd401d8f8e267400e8dc919f2076400a82e107220d746c6853b226a0e0c90f818503063d9483695b32c7e06ea00ec94d19f625341b782e10d7e0d64349801d1b1653cc429933f10b21b7c240971e929b1afc4a68a2986b21a4c66293bb10ca1ccc9e68cb691cf2dbc473499d8f8e26746e489b39a6633e24cec7c7133a33ec3e3899d06de1afc1ac8d55187600746c5821389021f74b88401d940614ec297820d123a187c30a8d2b003a2f2c1099360933b26744d993bb10ca1ccc1ac915f250e32da4d9ccc5133b1afc4a6c2e106de2dbc1c888e78be63462420cc3d133a2f323e3cca30f8e329241ec6931b164f2cb8847c78f8e31149dd88650e663134a3c8c428f8f1adc1b783590d26319431d959f0c52316236cc37106de2f92360c36f17a50afe15f871d013e2a922c1c2c9277a5fd4b66963f25823b2a04fc09f0e360afa04fc2bf0e3a027a28ec94d2e4d0ece28e85f50a3d027e15f809f076605bc0df8d631b4635ec24086c11b32523c2c186df0902322436c97b68f371204514938e8d83368c0b78d7b13660ecc2c486c11a8a1cb49c78a2918491cb6a0e88e70ff1161639687c68a3b1bcc429933f0a3e1474301866d2b0515062c284831079027e04f8da319c20dbc15f8547296a15040df86930de6216c41692751ac636646a288410b925274af845418a82027e04f81be8a830afc0df8f4f0a8e0ebcaa185411ac633846d18c251b323514a5a955f10b620b43cd87648a8315045f48c2917f62d9c00e8bd68a832ecc6708da3191252d422742bf95621c8c15f8540957b0eac19b4ab1857e2a92514c80d2ef9240e316825702de28a21e6c3f1097d0afe4818723079a240c0b782bf04ae18b4514c2d506f20a1c29a96170f66033a481c3cd0e5221fe1d3869d01060b44a96896e8d4f511c25986a6879b388c39183cc8fbb0b7c34b86018dca18023e5c67d12050f363e58729079a0da4263c3ab059e433ca9694d0879b1f2c1e684c7199a06fcb628ce519ce1f7489b44c7879a2fa44f58ce50d36311c6668ce70e5206fc19d87dd19ba18ac35284c710b21e743e6975505f51f76bd292ee8f970f345c38ce519ce311c0df86930b2a3152263c1bf250e31521e6ca29098e0f341d587cb037d131e1e68c8f1ace0dbc39481bf0f96131c6cb86a5157a21643ce87cd0fba5b1461547dd8676607443785c903d659a2263c6930d7e0b841b786e50b024bbc42c87a30f9a20f42638c9d1855131e35f833b12ee131c3ee83348f971a4c5dc89b5049a4f0a1e6c7cb22fa0f341b781bf002a1a4c630863b2b3e5b1468a47cba2fa0dbc0df80150d2631b45eb82df2f8e1f2c1b786f310a64a0c9dd89d08fbb0814bfa43cd86de06fc00a8b77079a1f2e3148c548efb56e425f42c18b922ac215fc2bf05821c7455242bf857e1c6c160472f9e4a452215fc2c1075e0afc0b7871d1ac6368c6bd9425229a06fc34984810d620de494482db0efa53ca15fc2c1037e0afc38e809f9b4633846bd869306de027c68b42bf85820ebc15b81bf1736151c38e952d2a86358c6d18ce110fe345caa08d990d2652d41b786f310b62164429885d105a36b43b482bf0e5e043c25684a9031e48842258fce8e5f3be472484a5031257c215fc3af2a8636642c18da319c20dbc34986df0d6226b44d88383184a569c16f93a3107a0d6c2528483090a17f41268251049e06243978bb32be21e5416391f3057e4ca23cdc205104d0b06160872320210b061608541837e15040b78f8c8f2f190436346f98b061be22fcc69327e253ca23cc3d502c6145c70d84371fae4e92160d0111ee62e6c16a84790e460b041d394250f2d11e61c38379058111c62fc84788583404416a8b69056e2e6c160952d08e11e5eb2683d488e318b477c8efd02ba441c28b42c186d20ee41c195a720220b545b482b7037e2e6c27d81912a5a3c549d384711b56339c68e8c2b0d2653cc796862905be2164ac187cd049a25dc1d182c10f2e1f2a238d01105aa06fc356847119ca32c466086930c520822238d5a716d22e6c15b952d202250f47bb8e39274e3c540df84fb072a0b043cd87dd08e22edc32294cf036a4e8a238c69329e61ab442c88530f9a4a0c36984251b6611c25b4cb6920220adc0df952d29a22fb412590ed18aa26d434993c319ce465c5c34b6987060da425284a7202237140df85350dd623cc29396cd23362da46d58ce718562ee43498d1505be37428cdd78901f2193c7724b699b8a14d4479852720221bacb6681bf16d233945c38d152f15)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6140c18f792106133ea96808125a111b61fd8c1706d6335a234c0fb0e4a027a228d4f51a6d084e07d872306b203ec39180fb0e361ad42348213074211444c18451100a307a234c0fb0e360c041ac86b50aae0e842a5830101f6084c239845107f633ec1b58b9f08ca499c380922888a318ec40384ff055634421d0c9bb01f50c0639180fa85e313fc4bb421381f61c6c07d82130d6a0c0407d89750d621a5c43f83a105e218043918cc487431ac4240851919962f7c1b587dc868313fc1ac430181f61c8c4dd8d3e84271c8c60340fb81f6084c608821301f64ab410980fb02ae0c0438e83590d2613fc9d68bfc864b48a42ac91268603084c07d871d180d017e95d805f108a17d46c1421381f6084c93f80fb04260c04192948910a64cfca484325864a1c746ae4325875e151c38e95431ada31cca4488590f9a1e741ac816f19a20cecc0e886f27d617240f58ed71ad10c0638e8d36842703ec192830106820e8438e8cf928da084c1ac43a1874260940ab85570a8e1c746de835907f213fc2398d2908ca27d4777925687430ebcaa1871d25210d060ab83412e2220243fa87cd07421c746de850506b10e8638e83590d2e544ca0a92ba868305bcc12430182ae03ec1928451060252244298859267e5c443e683a08603522442c885d0e6e1f343fa879d10b620b434d83af0322151c38e954306b21ac427f93ad0ab6157436b89771a46119c23481c906820fe43b284cb099e012c24288730ec20c049a5445182ae5224429933f2e2221643e6816f07431a6c38e835909fe25dc63f432581f6608c07d869b02ae522442c87cd0e3a2f9217dc5c907ee4e5c3ef40fb81f60bec6028c15182e0c9407d82fb180a305c31d816f181e1144609432597ce0dbc3e38c1285f703ec17d8c0b064a2fcc4d98c40864b31049dd8865262a5c440b78c1c85f7055c07d8557064a11b49dd886910ca21ac3f087330e6e0bec5ff88e90f8e0dbc5fe83a117c511b66018c3f07fb1a4cb8e43258dbe303447588ed17ee302435b862928f21a4c27f8a2b10b2214ca09855b0aba1fd43e6928308da11ac0e492bb0dae4d5c119961b0e620c9419587d70a820ff426742fb8c520bea23cd2af030a4ac217dd2b129de061495740fb81f60bec6bc8d7518ee34ec6bc8d750c7605bc6b08451888a35ba17dc0fb05f61144a448853250611e45bf8cbe88a3055ca448d3d19ae35dc42c879d10b61f846878465088218a422880a51b6a18b42cb8ba90fa207ac437833b18f1165e16f948910a636b462f44798c76171217dc2fb2912214c941837108f242f46d9816f1abd11e60ab855712da0e846da42fba91235cc6bb88590f3a0dc434d8c7903970b7419d82fb03d61f4a07dc157039603ec23c894d277621a43f3859709fe0aac53645978c761adc4208d2d07564eac05993bd06b111e60ab81cb01f611e49dd8865262a5c442cb86972776219c3e684ff12ee219498a971102de32022cbc16f1b1911e66a9898102ae155c1d0c3a706f2534c48182d502ce05ac0a2868d056e50f48818478839703ec6e58d5b02ae34c427f869708ca156c655881681f7055c34d837101f61adc94694132912216442987cd250636b49dd93570e0e1c2c2fe863d03960e8427f8977286e31121d0ccc719e6319a0e5c69b291221643e6885b104a06441a98bef09fe4aec36b89770aba156c1a083430742072c21287c90f9e17542cb890f0e7d2fbe0b78d4097cb0d6427f897718c903ee0ab948910b21f345f78bfb17ca1a6c07d84ff12ee4eb462e4c5f86e25de207dd48910a636b442d87e706e233fc16f977906ae0d6c5e7838b049617f4167936b01f634ba5fdc15717ca1a6ca44885910a61f3499f971102de363c27f897719052fbe6da815697cb1a6ca4488590f9a356427f897718d51d9e1ca90dd0ecd2f7eaef8d4297a711946944bcda8da2fbc5b58bdb10064d7ca794ba38d2e25da178c6b70902503c42186e109fe1a5c1784471979a336a178c6d705e211c2300c48105be180241ec83d172121064208cfc96cb28c41b8836f16c927e61bc87d31a6a080a300c6012bbd26de0c883c1036606bc1dc83bf1ff2432c8fd88f7a38a3e548d1444f9b92370467d8dc918762f2c2278ca48b8b171438348a1a0b2446c0c08f528d6b0afc39281568c933d2cb5b91148be30d7c9d345c58d6e2e8a0abc2bf0e3e00740ab82be8a77192415a440386b234445d68d891b1614ec63f4157874e0764a128379079a055ca968bea82af07641d3942506f20f34a69816f0e4e055c2b185670d1a1a0433c816b2b5e059c0588ef925a22a844fc808700e6500c10a814507e217c42e28f0b2e0e100c6b98d5d0d6a18d43cdc6f10e0d100e1ac840327921e6a1e6c2d3136d055e393815702de35c46b98d5d1a124c6c69b41578e4e07641d394d32dea051434082db06f256bc0b78d91284a2f4c0ab83cd06b2100c240879b27222024406886b11425c6c47b86931b9122866de8dbf2636353a3cdcd291a061e6c5fe44039b16228469f43cd86f256ac20183e125fe56c414082d12caa08542e041578d1a19e477e803d05a2509ca9095b302ae0f325e9d63f2a5a020412f4bcd802a31fa00ec2bf0e4a00725d1c6ad0d7231d2109c6b104252e7e3588d051a26084c6014b9ba6e234025c3c6930da52ac61ca8ab096ff) (ReplayFast.packedGroup 6 0x3cc04e824904f6100c89582891b0e275c8248eaf05523abc71f878285530aa46dc915525d9100ea6792e9055d0a26214864d091a3e7c277867b2f35092604e80a101e65e7471c80fb098a0644756848d050a18c4adf82490d8a196420280e10626087c2d182890b6e100c22782a91e85113e6dc914f2276107c22744038806474c3c1c44f0096011c7e344039c720aa46dc8783089e100c03647839b721f7487e42899c720a241dd8ca91eda1a1688686d122250a261ac905d1d5a4554976804700160a241d045a3813a201c23180470e821f7420f920488c73bd47c481811f610926756809d01e638e407d84c5032208742f3823104920234209844f0096011c6dc8fc705533764154409d813a299c5ea444f9c721cfc3a0877903a24562214c6c5091a13ba201c04b051e0ca44788b7508c62dca144c5030da2200487b90350f065572132cbd701f604b4028859f0e5215bc15581af12b2237c13286c5080a123432c426597ae03ec09682ab2b7206bc4ac82d1025e05f405083cd035a5a1c1f5979d0b3e099421488c50c9a0a2413985a30405099615580fb17ae04b4adc81af12b204bc0be80a1035a5a1c1f58e6d0b3e1ca42b7864d0512099433d86850cb10a2614486230c62179c724970728da100c22790bd21d527d627880550d8a27d25eec6c508152f5e2cf87290ade0c045eb80fa8f5305343d44bdb806200b4205808902392f5e27881c1130720dc36297ef0816022496842ab8f660aac2cf85750e520f4c4b7446d8d8a421a155d39b0b3e15d439486fb03ae03ec155848d252a338c25f42ab8342068c9cd859f0aea1ca437d86ff0dce0f2c1e183d307a2075c0ea81bd060203ec955823d2d0e3bf405097232f3619fc362802105024b042cf87290df61bfc07d819108da13ec4cc88f71d52388c2b088132506260c1b58c4318a231341558c44933326643b2446d89e212fc236904893eb02544fa4bd5a232051c0a5902e87433bec1d08fb8979b1074212925097535b0c7e04b9f90723c5c0c0908e96ff107c213924e930326048e14b67806e00ec83b49039206448a4fad79d11c204bc0be43a183023e4a180c0fb0a7e0e840db81a70a6a1d9473a847313ea243c18049f581f614fc29a86ff0dce39d41d081b1034e06dc96192d101fe0f54043887f08e61d94bce8bdb1d52241c975979a92ef25dc1ea49e7837e30ac5eb801517d1260e5f08bd51b662f72476ce8d2121234e6d983588c6b167c39443a19cea06dc0d3890f036206d40d381b701f614fc29a86fb08e639d41d088d3095218d2469c0fb0a7e14d473a86fb036e069c0da81b107421bfc37388d325a203fc044887f01f6167c24681c111da162433e840b0cb123b624689e72f361b14163864c91a703ec29f81b7034e06d40d883a108e618d6180887f0b3e0b1c4cc43a188e6167c07d83d501e60ce4961830106b223b434b86ad074213ec286850f0dae234c42182af250636cca5387068743167c23983d525860c04476835901f612343738f9f097e260c4fa84571a6a059c0b580e10066196425083ef0d0258c49f38e490c6a43cc1d094951add27d6bce89e713321b14ada82ae86030c047868f2891ef47dc86391c111ee3fd24ccc35911da274c356836b081a00545bd45cf8b9e40aa4bbc97729a5260e03a807306a126068fc90c91fee3e548d0487190e240e4179905292fb3fcc8628f95233923ae14a8fca8603417c475830092ef078cb694597847a165a481d06103023d6247bcf95233d23b64c18da491d706047ab459f8e3a167a2eacff911ee432a2e2d017245d167e2cf80fb2e9a1c6c2e2816f18722f341ac459f81f61b0c2a483af0e32181cba697a70e361c7c54a85d50b8a05bc8af92d112060f1c1e4859f2a5a09e427485a108e60d64476897d11d625dc5e997071d8925f65ca8b9d17862eec23285cb1d89167e0b48549091a1b0c38c86110c2e181cba686e91ede0a144cc81eb0d4a179c1ac859f12ee5c1cb548f6692ef52244298dad2ef61f7c62587f319d5167e5ca8b7b17862eec19d859e92070ebc2ea890f01f61524ba683af2f4e4b442ea89c88b8b03ec2ea8549075e5d34bd38a95120625dc1e383c925a20de407d85490b8a143424686c30e321844ba686e903220704bce89e70816087435290730bce04bc0d68eb702fa023c04a8ed91e2a0f6cb60497781f615241d7974d2f4e4b4477c890f879a54b2481c71b0e3e14d22d5cbb716ee2ec419d85aa91db368c6448bb312961fcc6c948eb98ca353c6a987f31a9923a624697ed2ea121ce88e81811ea921beadc8841895213ca40bc04d008e3faa403d11920ae06047a847dd88461d023e7c04b008e3f223e4d5af2f391d96a648c248c031b6460545f5837e30845b38bd718461fcc61445d5878606841e580fb0a925d34bd3871b0e3e1b0c38c86170baa05bc0b38367023a19e43468e8b0a6a13022eac0fb0d86152438c86152d561ba4246962909e610b42058e95094e59f40e045c5891a25f425d459784ae18cc77e8f010c41152e24784bc8a8346347ed4493abf20d62236c28705020784249859b097d11a68848fb521f64b54aed43a1b0363442180d1510e024482109d367292103ee180846906b203ec10983a10e3611442ab854b0aae11cc9338701245211b42a0855f10264a0c6d98d368a83)) (q (ReplayFast.packedGroup 6 0x10eb4e86610a4e05b40b480fb0a8a05bc24a86eb01aa167c97396172a5a18b4b6680850106139c25380430c9e1884135825501f2164448085ec8087035407d862d0a8a58fc24a86eb03224f543fe80432ae239ec83784e1077e1bf20c6c9e713d61bea021c0d501f618b46ce84fb2c7e38342a280a502de1c9c391859f03220da41dc83c704f24e348378e7920765cac10d82db11ca1bec0c681c90086479c76195ee8087239425795ef0e7e47348ef8fe50ea231c402146fb837e26d439a9131226e1a5468a940089cf54b404186eb02d24b9cb66963f1c1a15140b784950e4e1c8c2628191097e596c281809d035e243c13c827f20761904327821b04ca3adc27386fb136a1d24adb874123911bf67068e2b1b3a086c8c484290306408c827436b81aa1c8c2cf80fb03220f541c581af036613c48c483f717ea20cc3ef836b06de26ca0c6c18d0ed6207c2ae44e784ca027470686fb05b21bf4180923923c64604804920902060b1417b84e68dfb3e448259069008e16da37dc265013a38346dc814508d11b667b5818120ed1b0616292ed0f2a105c20e8ebb0ebe20e4838422b8022002416292ed0f2a10743d68ea91c3a3a6c1158e668b5706fc4f389b5105244c435692a70b55198606a87270e4614d231acca90cc22114421873325061804a79948912ba1b02317c81510261ccc94186f50c034dbc5cd8d01264a2e422dbc29527bd168e01b803500023c247768e2d1e0901be0df89e7136a20a4885873513d61a5cbe3406b91ca37dc04e806b08be4514037430193f6483449d8ddb24d50b662ac92411c9a1564081893b27bd035606a80fb060259ac306946305b218d22bbc427083e494a288c427084244f224cc6d9199218021efc5591c9a404c742924086030b6406a859f0a621ca216cc0fb07be03520a2d03b1c1a027413d8db9028a1cf416c91050f6225741a2427f84da09fc31041459b723cda06ac30127360c040d380d5028a0c042cf849907961ca438183c301f61444246850d25021a8430784c107ea0384b14868106ce070206ac0fb028a12642cf80d48a23068418045038ce219dc279449983b20c021f1d1cb1ffe48048688f9523510c06180849925a23dd424c92d101f6569cadc81450a7e144427883e3130512660a2849906025a7477c44998602126428185079eea4b42281c59f09321ca41bd979d0dfa1b9c07d83012d3a05142818e211c264e8a281c59f09321ca407d86fd028a516a24cc3b90602051407d853f0aee5bd424c95b9106e03fc9a284f10ce21b141f18bdb0065126607d83010aee051424c945a89ab4e9c0c8907b1db2023c14a96be89330c040a285770cee0de40e08e00889f515439440d5a5261ca2006c09d1c1a1164227855923d628ec07390e3236a0354006444f855e0f6c5db8b99175642f45dc4301860205142cf872928aa0c042cf83870e51100e45784d287c3137426a430181f614fc0a2850b0afd0aae4fb90ca847f3eec87f909722363e54887415b806e00e48124041a12e42fc88d9031008244ca0a2d605028a0aac11f830102b60f0438083e1139256e407f89ec87c321fc0a2415b847e0514155830102b64b0c8c8415b847e0aac0a2830102b612a48c8415b8556051438083d5035e03ec0ad830109e2070411f89c925a212340448bdd10dd056e11f81450e020aac18083a702ce0f540ad9190847f5bc40a286ff0e020aac18080fb047e0f841df824887c30f8407d82ab028a1c0437f823f0df61b9cb9284a50216126411e868f0d8a406c15581450e020f540d980fb0dfe08fc1f081af2e4a042c37d86e709321c9411e868f09ba37ecbce83ab0d8a087407a8e0d094a12a4715859f098a064473c89991d3223dc20192db1d12060c4d143e18556051438086ff047e247c155830101f60f842788055028a1c0437f823f13ea0254bce849725ca2512214d099222244748808f951f79100e7318e9926961d840938fa721661d0c85343e1835e03ec15581450e021bfc11f8301049358fc0dd812f2e4908fe22b83a712ed051615583010b3e03ec394856f04920e9cb7a814507c204bc096823f079234d404a94d311be00cc200914687c30e9cb7a934506f2534c69a868111c109ce368850684cb09945bf92650842492a11fc6910851051612482ab06020e9cb7a892d0dda167c394856f01f6113c11f94d304ae0b1c1398145228e0f84203862e847f113c12483a70556100c1e3823f1a6a562c101446383a21de439f804b0092427c85790a90da24de2144cb9f205101ae4eb88e5013a38e40e887750ef21dec3a684630e7e0a242b2806b124e0aa2231c037006a3c4a037c06f0fe2140c8ac444f84920e9c2cf8729060203ec22783c908c656e441b86812511118e12483a7089e0f240b38d35079e0aac18096f50b3e1ca42b780fb02d600cc23184f113de1004165942688c7113c1e480fb060209241d3859f0e5215bc23191472511118e155844f079203ec0968249074e059c69a83012dea05ac019840111bd113e12482ab08520f1c1404429874e100e1bc83d485530e8423196a1201d0a26212842324e1092607d8bd7025e5c94124427b84f6453c20f913a84f7108c20e913c84cb108c5e6424997ae56e407d812d025e01442cf87290ade155c1558301098a064413283c707920ee471c81ad02fa) (ReplayFast.packedGroup 6 0x3cb41dc822f274e135416281ad01361e547ae817d0ebe03d42eb402381f6003c0068023025e0e9c1e383d1121d04be0e48379025d051e0a3814b1599051e88d8147206104be0b383a7091a025469a83d50342534c33c868120ca13e2011c0fb01aa003c00681c92e4a04bc0f2850f00460d441e883bf2cb608e4bfa9760804703ecb92812f001e00340e481e509f608ec01183cb0491008e06a800f001a1c9c2cf83d5037a068c9de8023245d08ee07d84c5078607a680b83b9075606448fd9063219626dc41c912b0eba45d43aa8ec883cb140ca2d41c9ab72569c076c48d09e2140c27997f3097102ee6ec8fac801b00341bc823a811f3f8c8ea91f122ca22ec1f64041a3d6039c2ac90e3236a3e54908400d81aa069c0db81b50362003c2cf819104760da41e393bd001a010478a88a1274e3d7476c822f065632a414a80bb03ca4dba020d79d25a203fc043817d042a023c0f483e3233246ec7f782231c5900362cf80fb0a7e03540da81b704764ef41e383692f3a069c0d8800f0322247cb9282791c5603d46d780410002419c006865701da254c897821d03d20f8c8cc85db218245b4903832f2c3103b632b81c901d900369de90671c5609540f4800d1cc60f8c22c91bb1fde13ec2db84250c6909569fb972d043908ee0d381b7001e0f54961965b2a5a3be20bdc83d17a103b6328817b01d907a61f183db20d601ac654936f16ea07963e38b80839338dc76e8ebf1dd23a8419586d1069104d632497030269063680f903f1f163e54823415b90e6416a09ac5cf2229040e24684f4801f035407d87230e4e003c0ea81d702b614d424a85450206193c329823b13d237ac46291072b1a13c4338877c8207035439387230a6a03ec007815b0a4e05b40b481a12736014c47985450dd6040c1e5818d225a07942368134831b003c06a810307962a3a037c9b500de157a0adc00f078606340ad8103001e035439387230a6a068407d854502de03541e583d103ae07540de87270e46167c0c881a3039246220f0c6af193d0726011883109f6361c278418d83460aba0adc0fb01aa1c9c00783cb020620ac0d3939b03421c8c29a8135892a2a3cb1a81350a0612fa0a2c28f11d504d6252883e8207003c0eb952c81f347d44be91be80d732a40358dc2813b06fc2fa8371191901be409862f19524a0c349860080d70cec4ae404386e228c2011cf4f17ea12642ae9163102632a48614019864a48b2007c0d501f6198437584950a8a05bc293800f09524b4496184b510de12cc0448087010219f4362952d0032172432786530bda18845e38fe923360daa00cc08701f60354b6697a7077220c45f681e12c95003e33085270086003c00c84a5094e03ec06a86530c9e05a42a289c90a8a05bc37583b92dea23cc3108ee504aa44a417683e08033035400786530cae193c2e487270e46010c330852702da05a407d854502de1254375859f03223e7c31096cd04aa4fdc48b82ed00320f9c25880b70b365d942788ead10621aac028812d035a06bc1b483c7122203cc04e83f1269e01bc10f919511ca38e497682c5228a15943c88dd905b206043a688191f21006612a93f701aa195c71c85c90e4e1c8c2cf80fb03223abc25f86710d4a140c87884ef035a06bc41883f7085e0da41e385ab0bda027449d821f00324bb40e481450775006613d82d92325003e06a80430cc2149c07d806b001e129425381890a1e18b40b681690a8a1bac393801900460ee4b7a81bb11e6255c49c82552259008e31681690a8a05bc24a86eb10622fb473681e903c2008c1f08590803305a40b784950dd601440d7813511e62564183972a801f0354035865100861984293816d02d203ec2a2816f092a1bac7cf912d2d9a095448b800f096202dc278812d035e00641e38958816f01541ee8910803303ec75b809d19d20f9c0b4854502de0bb410e8f9f0dd60354391859f032201440d681af09ca24446fb85a312b20fc41b480f911ca0b1497687910e9a00646ec8593016e3784213841b03023dc205bcf6713522e6c5c84019919a01b41d08f2b02062062007c255043a167c07d8191097e140c09681ad035e37dc4ac83c704d23adc07c893b013a3abc16292ed0f2a1e443c0874d003237642bb83a1100e02dc40c800f1e1e5b0c79a40198a223cc400c8dd480d703540218a8f078e198403584a5094e39e431687fd050a3a4c757969f0c2238e40b6816901f615140b786eb098a0644b1b83e12eca13847328e2b02b638fc398875b1eda0a220adceaf25da1b048a18e3b1ef60604842406b81aa2a3c1e383b92d3e190431687fd050a330c07d854502de12542cf84c503223adc895815b1c4a13c40d6806b01f223942d1809d1c720b1497687950f2245142b282d90e9a376440c82a882b7035431687fd050a330c895969f0c822a3c1e38eb7013a0ee471c859f01f63abc13284bf0a0606b449d92ed01f30eec7b680f88087198429380fb0a8a05bc37580d50e4e1c8c2cf81912d3a010c74b952d2c7e020c06584a509625b34712958d09e2596c36281af013a086c48788e506d209e413f864f2a9e3adc0c6815b0002072416c830124aa106c9324301884e0c0484242d988ce0f7a000c0370072000481b90391c5a3e120e4d5ef05b2479a0adc8e5013a056c8a292ed08d203e688286851951))) (q (q (ReplayFast.packedGroup 6 0x4a404a92c70d1e1a944fc8203122600c4320840b2dfe17d404e83711fde43046d38d4884db127427a42679dfa0a0478092ff040508c611886b30d722d7a118cafd0d5a2c02020c26700821a2ca69800a80830004020852305363efc020c129008208c41e9967f00160f0c000946704da09749f382af0a764a12136c001001609b41fd871b27360f0c4e68d9a84db0004a33800b07861ca438994d305023c0497f95208083002c1c0800b02523be496182310e521c4cadc871104ce01042838fcf2b5e4b4404380892b4e03fc5f594d3042a1a34550826d1e165c5cbfc800b000215343b2852b25fe5c1c1b882a884db5954959863107e223fa133c00b04620f0438b836525561ca2118c129212a002a10cc64f0ca61e32097c6510caa1e32094c379001503d688b832d21f5002e000812901fe05d405083010dd64b4404380890a5642e4b3b800b079e0f0407a95b9058e0b544dd87290a861c4c2048b7127f6085c16c412980160f4c005830101ea04a437580010a56148c138826705aa0f3c09785430e2609dc5b8858925be0dd418e8f06825f0b544dd87288253148c77c40f58792002a047c08901160d42005c08f0d22002a047c00b00024b0c93d812e80872824573400b8602010c2a180012cee002c99e81530812023c07a83c30e361c44389967f02524e5c00094670b7a0bb2094c001267a519c85c85ef0252171a047c3cb0017010c005871707a9002e00083010a4614ac02186eb01ea002c1a488d12a3e0414715808f07721c4c13c826d04fe2dc433a858900123a3c51385cd0bce0f9c73b8e630455023ea9e95d7086e12ea005c36b1c7203d400090b90602148c29596770086150c37583b90e26002cadc95a725a203fc29987cb0112021c09d97951dca10243188dfb2d360fd49fd823104ca270410c83431c72023a1a1c3db27bd002e71c80011e2a22847bb822f06b21d941a1800b1efe0b143ca83c50ec626c44bc846512c10f164d688ad0386117a005c8a1045e002c0428089082610bc21a93d12c4e3abc6fd92ec80172284117967708121cbcb4d84170b0e2dc431886db00150dae23980f58e3a010e02183010a4603d42274113a14a2d02026c37106de2b82021c0430f660132037ca6d1a61010e18085290a460004b3b804d06d6010c1e58a8f05022fb453290f10981010e02683010a561bac0009467109e5b343f5862d0a4606f41b5846101ea1c8c45a83c32b2a366c03789c507b6010a07ac3cb0099002ebca8ee5020a3ab4715800a809b0c041b58523009a03d477c83b9274e00047d240f5809a1ca418085230002154c1b586eb11a2042c35084032525013618085230a5600042a9849506d61bac0268ef9077218b49d38f15114208bc77c83690002154c45796cd27ca37dc16287950f0203d432b86511efe5e5477281051d5a0f8c76b8e2b1952271497685d10d920cec6248b79081a326207ac62d000259dc1bf80f5020a044c0ba945d097600a4050808b07e652a207ac0f31eee3c54450822f1bee0b143ca862d1c560f7ca3084d70a1a37ec04680f51d5a0a1400586170bca107420b918f1e4a44e207ac24103fe3dfc1fa8e1e809b5a741b580010aa6234408283010a4622bc71580f5005a547c2959677098a1bac706804d077209e49de827f04aa193c73189d71dae518473f84d720760f147af800a878b0f1485a8e8927ad01361b583010a4614ac37583d5000222bcc05400b858a4bb43ca8781009a011c005881717523e3a1f1c049008e002c7c08f9b2d863e821f0c425084638221efc50f02c90dae07f83010dd6569c29192d1010e14ac9cd95b9127a0dac822872886d700040ba809b00521f2cb668001042a0edc7b083b706d50eee3d484cd177a44621d0c083010e57b21b5c3db001a2b4a1a4c0ff11a10c963218550860f03a4bd9427784ee03ac6e39704860300040bc42ed84360b66000946d0553035457d429b8e3615420a2c1450a810a3e2469629124613ca144c6ad2a0a1b5a05dc295051e02ea13dd06d030244d2134cb77176e2ec45dc88a9175d0926b2c972483c31acc0f0423f836e0d9a11dc18320b5035606a8ecf218a0cb48ce4239a0be3d5c0c09120841b1234281947d09e1082e33c848d2fda451a0f4c223052207c410587890f29079631e829a801f003c90a41c9841a2e120a3c50125d903ee246886e81ab3b3c19583292141000606a82d50001010677c92c307a9000606a87230001003e80a91ef21ce3e548db400d88b2010411f4001801e03ec006966b0002051c1e58f00828f003c00080fb01aa00342a28727274656e496895a7127a13c42818e25280d000606a8727001e03ec006966b0c32167c616963f2d3a1ecc040965b25a207241dc8279277a05bc2a28191028e36bc00081e9177e4e3480281e483d3279c4da8a0483cb45748f7926724be105caf741c981f6003c006966b0c3230b404092d10a8a596c3d983cd035e03ec26281e880d73a9c83590c08047416488d818323f50036006800f01f606440e48023025e01ac1d382390796068c6cd81e52112061c7be4239801e03ec00681c900464e8a097c3c707a23be2035c59f01aa008c07d800f001a07240c8812f07860f2c0d18d9b03ca5344035921483cb47ec8e28ff91eb608bc53e412f83825e7407d800f039206444508ef91e2a) (ReplayFast.packedGroup 6 0xd1402a80510cfa1a242c385891a4e3714ae48995131626342e58eea81d3011c009807300e201d403b861b0d160104291823f01d1050e730834500aa01442c38589110a225c444888d0b96091200bc04f00aa0d142c38589112e22244468017110503a62918312808f15c4009804f00aa158c344867d1a4e0d1402885870b1215bcae48995131626344b680178b962a0a009c23d0026011c00b80e88027004c0a8814327360e0c78841518286186c304828702a2004c0da8315063a074e04392d0836b004c0a8804709520f1c134814305362f14004803b1dd639ac7518edf07421b4411641518286186c30482870286004c30d860905660a120a1c7d50027004c1e981430c36182414387b30025050e1e58013802e011c009823d01d30b5433e861128a21ca2009c61b0c1203a4143868b01d2004c97091868027004c02380170cfa1844304823d2d3a197c39483bf0e3103a6009815107720c7411a861b0c220ac402380170e0203a438e86090cbe5a746f481b511e6050a0dac0171cdd054638086090c22004c00b804701d2197cb4e861b050903a633e86111f3a1ca2009c0130c36182414394352a59004e0748f9f0876004a074c279078e0ee4074414398b63b02074c24919da011c004803b13e238ac150820f04563a42023c23d1f7e005e2b8856f0aea0ad407481430ac63e7cadc82ef02a209fc2ab800907ce161c2c4858b1e223c641ba961504d2005c7198eb5008e3bac55a94d105ae51fc21e961106a210442628218808f09a4004803b07ce06d43e18ddf1be239640238e0a8287158c7cf82b501d21a2433e84f30286004413f8557001200ec30d85870c1216242c6858b1e223c641ba961525b2083c1a8873f0ef21044ae48e5503a63bac0da82730f850ad62ab85870b12158c0748f9f056a0c3cadc8315178a38cc1b583752b6613141c089070f810e06134827f070208641d0c0090b0e011c7018df909da37ca10cc27f001200ec10c4381801200ec7708e07008e1d021b5c31512810ad67cf856304fe155c004803b0cfa1844344861b0b1216342c58011028613cc1e383b913aa0f243938bc5056a104475b821d1c5e572472a84632e1637bc139884b2bf903a63ea8f9e815f058430d860901d202c4a9283a1004e02bc141435186a208cc1138e7086a33a941128e80815f3c440fe9617011a02bc46c431d80120f9c33e86890d06161c33a83831cf50c1603b807108e90a6e0498e4301ae374a124c249286608a472f4143986e050a134c269150a394213fc009083a107c769424184820c6a0dac1b51ca108fe11f939e84ef4dbc5cd937c84d3053c0a68e44849350cc74142198e823b7a0a1ce510286389a107c04b009238a20dacde5030a3ac20d8c5570a7e0072097c00d03620034020800b0d520e04376949f09d61ffa054c10511a1003638e800c80ff2c9413f8af2801b002c0549171025e0254ab7812f015206d4020800d25925b52006c00b025e02a40da89f30d52154c020850929161c8c07f8521012a1bb417184d32a2e138c26285290ff2590c1ea956d0716086417489d71c1a37ec100807f23d637fc16287950f12003407381c3212e43fc8a4911b05220cb4107407f837e275c706807f063a09a42ed8a79137e1d04365891512aa270c2ca89bc836b010400581638ffe0b8c03c40a9825e0e041a882d502c6247c2a2809f0dd6002c04a962f036a06dc02086a90e460f54182868f04ee1aac363932b049202a4a038a3b00a65fd41b583db1192233c4638ca90b92236c47193bb0c4a1f12124c2b70161058e16a804100160254b1786a90982545c25e81b5036e0f540b182491d56182c309861d0cf61a1c375865f056a0c84bce93f712bd092604a962f00161aa425e89630536058c34085170a8a09221c0c12f012a010400586a9118249ec0bc81752cee0d24294802105ce3edc14dc4bd12c6058c14d412f85aa04ba1b5c0cf00aa170c36384a2825f0dac020812f07aa204441842778ca2195432b80ff0082002c35482772f36501c2a284a32806033c36380530b8504be020836b01fe06dc4608219025e2a3a1b5c0411df20d463918fbe868b01dc03a8aa6868744ac7c38214864b123ca22854a863b06fc58b8b47168a18a451542eda9be3b2216cc03b00723f0c3bb855922fd0aa602580471b723f442ac8fd28537134c28b427f96060054594412b825651bc57d427789a6385a136c6170c3a183c8bb412b95f6346c5854129845e0b0c9bf8344813b04ac96740418706002a011c68702165e6a005c00b0252461a005c0410f66008c38d80010016148c2a8400b80460e0400540238082002c011872907520de448740239f7e0104094890f0082000404a80232a8e4d42011c04100021c742a9952d01024b4401184d92a71008e1df80412a5a02049688e2b00161bb4000951f17821f4c8958e6306c60b54b4e8e0d0e3a154c0948277064a190432785291d6e3c1c136809d04fe008c22c85d5084a060c826907500764bb204ec00b0dda1f4c16a80010e3a154c020969d06c609dc192852904da547c5e0864f077e54b404092d11c5644ac04e81c304fd09b6712826c84ff38348a1903121fe3eec88780370e8509de316969f0f1a00b43ed9658813b0efc020952d0106021400586ed0002547c5e087d306c61c74b4e837f0c5a)) (q (ReplayFast.packedGroup 6 0x122608281a12895121e2dd8faa88e31564909446f89b61c34334866d101a147c30185fb0f7d11a61c886b93029118e870920d065a46ca147c131051d0d061a08da288b7048c1ff410982124e02176c2ed10711166a0d82c7074a298439c445786f25b4a227c051275d11362a482be8897018c22b425584aa1c9c68442ad814e15fa12ac44f04aa05bc657845b05590956538844f00021134686853504aa32bc1b78383245e112c684425594e20954227cb15089e2fe422c8d0f08b71c746844459889a3434538948910a64a0ca6e8c52889f2c54538844d1a1a113c6879443195e5094031838b18a6206c68344538c4a4062227cb1514e21134686844f18a650b4657836f2d6a2d32227c44d1a1a1a4c685444d8e463422201c3c122210ab64ce8d0e828b0e5c1b682ad06aa214c432929681f30b9420140d580a603e406a88be81f305141e880f88897069c09784438e42092221eca4b140e2a5a0dccbbb03722f0a21dc259230910de04180c6886b1a4cacb44218f460ffa20fc415146627fc537441593ba29141ca8a2281fb26ac4d380fd1621104631486251a3d0b5e31682d6841f083c1cb8cb5161910261a293b32779100e0fb831a87ff1acca75410f821e2972053c725014d0fce04d9694873f0e7c22d40238db24502004c009004509b6004826c801b0024006412f801204ba1f6c00927c50fa6004872c87c700242c143df801244b2055c00901550f5e0049794878b0024b8243a180125e6a1c0c0090c090266004809886eb0024452436b801225921b0c009268d0d460049692868b0024b66432180121fe218ec0092cb10c0e0048302862f0024a7141098012042218ac00909c50c3e00484d285af002496b42b580124b72159c0090f190a86004862085370024347427f86de1ed213dc3e7089909ce11195ee814f1c7c053426f8c5229d2134c7271571083689f8a9c821f291c00a8a76814f14bc053810e82d71ab435c8a56821f1c9c08740a78e3e14bc053816b0e4e37245b7872719f105ae39381650e4e228c349816b03170dbc078416b996e18a4134416583160d62078d4f310a64cfc1d940a7814e12cc2b181650aae03c4000815705c650941be832102ce05ac0d781f7041a00ca078c72716b203c40b18b5b16362b9c1ac8afb15ae1a5c2ca42498aae14fc0ab41658e4e059429781911b1234a46e48443049109ae1c7947282cb029c2978164847f0ddc3ff41658966158c0b28d11047e362a0b2c26b06b20594695426b87ce110c314851f101620343f0885d08a6278ca7740178cda005a122c197217508f6ad7882e83a30d7c7fd41658d5a2e2a053c727014d046e08d8164814f1c7c29780a7021f2a6c53a8245157d029e1ac823d0aae00040ab86a92752043c0538dc9194600544c78cf8814f0d6429782550316029c695818f98b2005465b418b88e2362a053c693279a21743b488531b5a4cfc42c87cd10b61f8431481910aae222c134836f272221240c7818b0912121c1278251014e19a42ec81d10eea1cac500931912f109a667d9319198909564c78000847b14bc11e8d891a52110c124871f1b910926a708b58848b2b0498d8a86847b14bc11e8d11047e1c7c6c5423f86b21a4c35697e5279908f638f83590d2608f4a2b8d2a847b0d6434993cd10a64cfc98794911aa908d618b9032845b29ac1c88a568457376ca279158844f026caab42198e0a41f2078c3a529160de448780f082c70ddc0b1420f961a0e4457e41e1934e2bba0dac27b1ec906a6004852506c106566458a6e82a300241354143846e0952092c36d1c79044631e8766808f0b740234045827e0112083c1070e9d03f60c889ae81e30de45f540e98d5a0782057c3792129024e171892880970ee472740478736352a022c1950249005e35d84d0802741543cf401186f225c2004c0130096011c00b88af1b8a13141a280551da201440088053008a002401d83e70b0e162471a8e7d1d9a3b9c11383d70b52272c1ff8e690fae585439881411d3d019e79c81be8097012c00b816109f6011c0de80130c2218240338ee707a608f404991070cbe118407793c107a20f2c046871d078624b474f9465046a03f475e8e7d1b6226d445883290ac21ab4366941326dd024e02583d3047a004c74788af156a0024210804b002600ec33e86110b0e1624394970707a20f0c1e58e9f1d7a1c6475995dd03520dc40088e351c5e1b72033c013002e22bc025861b0c12546c21d83cb015e0a1a025c0131ca6012c023868300261f2c6e284c5068a015476880510022014c0228013001200ec71a8e7d1d9a3b9c09f822707ae16a47ee87308097005c0238067086e03c4ae880130012005c457815d01d23b9c2108e53012600ec74781111282585474f814b028608d473e804b25d9050e00988af0b0e18242c6858b0406046418a88ee80cf004c00b88af00263b540ae80e91ca6002477195dd1d9a050c00483d700263b54773842101261844304806707d2197c3c287ed08de11544f28e048287112c6f68de681d3004c7298093001200ec2c385892a3650d421d94a51d1e58c44f4821f1d3e39f40a5804b25da004c0048415083a3b341378ed480cf16242c38d1f0372348a023c0170026159c771401780ce004e0098071008e05440a180e9287a005a0a1c013008e0544074814282a3) (q (ReplayFast.packedGroup 6 0x1dca128312804312ac0118001049206c40db85630d45007e008800d1166007c29f84e2803f008400f81630fca05f40b180d5009e014401185491de5058e006801111660d64501897b124236cc00a8865128e4c540b7949113410356039807103b6069c00680d502c61f94394416381aa12ac039807103b60004354800d00ea01dc0d2831306ee4b8c27b872881ab113c255807300e2076c00083850ba601cc255807103b6000403a8077034a0c4c35184a902c50096006807100ee11da011c011001a22ca008c0d500221c5c012807300e2064401181db0042007ca128225023a02c40e840d58322008c06a837f044b00440c88523273d03560118304804b064433740238022159c0118011032201cc0388021003e009403b856301aa05d429480b103a20474a91806307e903561128011098a03540c8855483a30644010801f03a205d2112c19100224e7c006853713210746255804f00a23be41af8f6081ab004429c80d482af00344c884db12f5008e2b5801180e201dc006801108f601cc255819103b60154028802309e2139c0e1898903a225ca008c02303220034038807708ee00442bf852f273d004603b800d00e211dc0ab81d1003e008c0c880530042013c02883c309da08947d590ad02ea0a644638857002108960118055009e0664b4141d18046064402a8021003e013c028925b090e13240919007016a06642768175074a22fa0abc00d00aa014401184f1132103560c8939e80470644039807700464e7c0ab85170fca03520abc56f032201440278023211903560068071003e02c40c8830d09521362011c07100e6597a006c727001a0f2c00683d1001a0f0c281871d004612ac0398071001a076c000819100a6013c02884e501aa0dbc16a942512a2230c486839b22dd0356039807100a2076c0c8804f07a60352011c07300e200340d381da801b008c255801f004200340bb807100e601d403b8313074e04bcb7a40238956003400f802102ee140c377855708850036006802309c6008c2ab96170a061bbc2558021003e055c0578174804701d4b0b807700e601c400681d108ea391c260850309560154029804f00a213bc2be8f63090e13ac26284f1094a12a475780232326272483f841d078e060407b815b044a3cf2275c4ab00e601dc283851709d513be25588a712fe05bcb7a8693126e0e2c43e93c289d712ac02a804f00a2496c24385591ef2495c0c284c90f8e2652273c05500a2452c84c91590afa4e220e8c00d00e2013c028908d09d654b42558021003e06440ba807100aa013c028807709b2378c259847509de121c2be84e7032606140e844ef80e201dc23a84ab009e25cc0e18fbd228251ac8a944eb8a4e5ec226cc4ab0042007c0c88175009e01446f18235139206041af95a4801b1c9c00684aa89831c7427784eb273e130438e84ef138e12ac039807500e201dc27588b9038625a44c2847509b113ae28896f507161c7428f816f12a212ac0c8850312d218a45068693278a13aa28fc4ab000201c4039807500ee0c4c8b8807100e601d403b8313074e5bd2288c4ab09de0036028800c89df155c28186ef095613bc221c44309c6055a277c71d009e4e7c039807500e201dc45c805109de14bc7b044ef80e2007c058871d09de02bc1db4507813e072a281c5032c2e02ba281c7230e3a17ac50844f58d5a5f1a277c253059219149d844ed80aa014491b90d309924902112c141044913ae039807100ea01dc45c83ab11c5139e0278051201616b42be44e580a6013cbc744db87f2278226cc46522a512ae44884ab0e462262255c8910956136444f86ef0042007c027887502ea225c5e086ad144a136ca6c44e38a16113a255c6ef09b2227c255888d26ae136e43287330ad112ae26c889f0c8221ec44b84ab0d262214946816f110d130629184c089b31c7444844d7aa72516c25d84ef0d4a038226ac6bd0d3d134e0008a54899b1334a2344d196da1bd214dc6a911f20a6a14fc36f16da558a14bc00114d1047e1c686391006276c3dd811f0f1e5d8c0dd405d8c5218ec36f93cd10b6214c42e87e10fce4a0c39b92b127564cdca1f870700ba0a5c333883484e702d431f948304e60a7a0ffc1ff18364c9c51f800109a2219498a92f517fd07fe99c8c35187e134c42981ff187a14c49408a3f00022ba439281bf00160f2c44744d389a628fa0ffca3f285e30bc352933911fa2ffc31494ef2ac60da45f88d5104ae05cc0b8970111ba00cc0ff92ff07e23b1c49c864f0b6a10bc7b444d380024a0c268d33115d10a3e8a0900303264362045c0850112022c1474219843203f2266c3f108751306182837e897b026c76d44b9873a293a084c10909c251c21b0c7231549072e0e58b470e3a2d020e5cb41037e072c8208b06839706fc50c81cb00c62b9434b8723168a0dc437a885b10a620b494183610979072e59e8af70972072cbf48ad2839728640e583710981072e0df869525de21643ce948b03962b92260d48b15c912f625e8ad286c318ac1b0864504ba0e945e082cf27660ac4661932b040a17243878b3e897b4c9457b44b98e462d1225ac2bf143111f6338918a861b01c403b847d06fd0896112832d0619053e211814f0e790c26184829a8963000451244af80022b020a6c14d2fed128e1778000893b0a0477e8f012139) (ReplayFast.packedGroup 6 0x3bdc78d81931e4d039656294f32572214c99f80e4889b0e4417086b911cd108e2118a410e4628f2211c1ff26ca290c51b863b0d5a1a4ca0c93cd1469106e2e396cb0b8110667cc908e880b126c1f2427784ee34021fcc07d03690f5e2f88ef8864f0e1cbd740eb91820f5a04cc0eb0131086634b83268293064410c4115829204521f4c6ed0b2d0f6620c8422876706b458443138ada1322080c62d062502ae055810087470dbc1d9436b9b1233e43b68d5286c3121c1b7817a844f12342868405094103f649980fc80d701ac113433f90e2266a17fcda1243d0b6ea4f965728950b3e653836f18990136026841c84d71ab41ca8b6929ed093e1c180008473330c3944227a35201ac868832d2401038e0718226824307bca939550823f0ca4708878b044102fe805951f1ec902f603380bd0e3602fc08f848d0d8605e498883210016550c108949f0241084624684f309f2143420541218d8612340bc83210016550c374810502ee025409086790212082a090c6c3091a05e4190800b0e32185c1b383cb0a6a4e8a08fc3a9017a05e405fc543091a1b0c37481210e32181c30b80bf023e5bc4a9680950f660f54ab883030799047e3618543024202f408f812d00ce02fc4e487190c0e185c1e98286825b1234a4f8840817f0de4090871d017a1c6c05f81cb2cee04b46d18c2521f23382096c5432a86123436186e9025904861dc8120825b1aa418e812d06d5048605e83c30a860ea4b3b83c10d861c7424681bf0e3602fc14686e927ca04847a786a905360c741b5809501163bf41408cef081504860e58121293e3b6a09ad737020a04b6045840a82430ea41c5828d03961ba49f28edb020a4fb438a8473051a072c03393e51db60414054953507ae04d448182390c461b3c4e993c51b45047e2a180bd091a1c6c05f828d03961b0cbc8852d03b64f9407683a907860ee47a795351db502fe08f8543017e02f40e586c30dd2019c005848d062e0c8416d871d1af632241358ce0823f264c38e8bb2817f1c6cbde40bd80ce5d3438e8bb32e9a2a5400086e90d861c6c2a483172602337c38e83af1b46252c6448ce10d7a081c126836f071a047c1e5919c80cf2a94b7b80bd097206fc0338a63017e28e40909337150104861278693017a219c3ce87a30f9a1f4c52781eb05ba0cec1ff981d17460bfc09081230ff502fe0338a63291602fc512406786a6019a05ec3611532072c05e8a81089a2aac12781bf1b664c1c53940bd949e1c7455580bd144a277405fc24f037e1a4c19f88650e660f6205ec3a303960e9c25a8645178209740b382cf017e02f415883e92fb2556c2368211025a39021f4d2c10fa50e8e0df871d1f190d86b7b81cb02de019a1a3c3470975005e3d2812307f2005a128c99f1491093e1b08aa8824b0494127841a824b1a4c27f86b1024a094436b412589fe1ac40928b8704a32114399947914f50496092824f8c5229ea092c33909022a7c24184850cda130c20e816f14de1a4c377889d1136290c5c4833b07d20494a0083a3049e09442c244c38b9210742408a9f02de29bc0b486eb293a0e0c55981571582296c1a28d211449106e34992f30d6213fc42c87f509961a4c97986b109fe10d442c87cd0dae08cc42e87370fea227444d841b09fe1ac42ae84c32902156a1f4c16f07d229ba26bc9d9152e1c74548423d82ce08f2266c173012503b624680ed2b72135a264c573014d0b2616482532f0d13061a98519032205e222cc37908b1115e0008a9a88971434287805486f7112c1bd872310fe18cc2608d3507820efc22b896f06c64c44b9a89f31cfe020c8ab8f02898318cc43f837b0d3a020c1689734895711942f493350ab5121e5c684870e462e42243c4871719125e285848d0a6e14bc076949f09ad121e243871d1725121e5c7848710ca1ccca3c8b82890f2e3c6d98b8488ff0c744684025804a447223dc7a30edd11de1ce94c088e30414019443b9e8e444406b8f2e8847108c2139258883b284c21d8a1f1866288420e885325061ae4383863b142d113e1d2948b058e0cdca8f849c8887158c2b885750ade0ab221dc7231435107650a94791439017e349805e87d30934092400d801a133214dc00d0535073e00681ce855b003415643b5801a10ea053c00d014d08f6006823c870b00344a1437f801a0fa20bfc00d02fd0c4e006916a861b003470c40cf801a033a182c00d1f6d0b2e0068fec853b003449c4249801a26e2112c00d1179024e006809283b7003449241d1801a24720d8c00d05390696006847e82fb003439d4163801a242a0abc00d120903d600688fa81ab003447c408d801a23d203bc00d11dd01d6006934e80e7003424b4071801a0b2a02ac00d11bd00ce006803280a70034046405180a23a7407a405191da424a027ce4d23cd0096238920c804749042ac923c80431ba43618316803f1a6c9e3871d16350046429933f1b5a1472006c00d0e36058a006c01f0022003425588b3132227f44bd802114061adc8b993bb13422194490816f0e66251cab182e106de0e442f94021809e01540128021001a25ec0288487002222cc00f80531b52055c4f08921235e0cbc10393a1076a2352010c02300e601c4010801f104101ce038800d00e6280c0068d33124101ce006894680e312ac01180010e2e01c403980750a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x34ab442b982f20ace1d58326844f2c2c05a8cc4819b1c6c4b3409d93be019a04bc1a7013a025c00083d107860f2c0ec81d5044e0acc43f80cc8567122c55c4227813a025c00082b303aa07641e583c307a2025c04e80cd000206e40d083d30322068c9cd841f067e44ac8b740cd8372059c0b7811d0a6a033204ec3c307960f4c0eb90790c0e185c113809c853b01ac52a428387a60382113c6c307861524aa181a10056084204bc3c3079606841e981d7012e1524aa190790d86181c30b8211005602760588286812f025c04e41d3956211ba04bc3cb0e461b9c1e181a107a6075c31997ab03a602c404b83c5050607f432682270709074e31983cb07a650841c486a907a24aac780828104b207f4100838503a60464259807708020a720e9caa307de074a159c72310fe2ae204ec1a705660f0c0ec82ef07a213140d083d3032214d404e41f585ca07d2159c1d90e520acc1c283cb07a606840ea81d70f66143427888c508562a3a159c1a1092a0acc0ed84f30a5a12a467b42b387960f440fe956c813b439c921921523de0cac0a0809c83d3121c8458bb881bb037415e8c9681bb0bb464c8c950d5a1a4c06e941718f9037664982b901ba07a40b78c4883d329441b780dd0002324c1c18c9504d6131c5bc40dd95f2037462482ed1932510c52840dd95f2324c06e8c7d05da326437894d516f2191422c40dd95f207a464982b90566321406e8c6f092a29440e1837117b20c84a458c630d562d5c5bc41e98566321457c8c9318ae53bc42d885310ba1f9c941873703d20ae638e8c9883d350fc63140dd857a325c15c82ed1932294435b89191236325434984ff03d2504c2ad941f0f9a33542ec80dd0da61b5c57c842504660004177961a85db1c7464942bd8e46324a15ccc8505671c9c64942a18c9e194c15042ab830608d213ec34f069a014a133c0a72589098e32a86510dda0e040574261877e4b8a123c2350306061c79742418c3e098c130829c8453091c1204195a2f206520fbd1fd030a3d520f9c3212cee0a6a0f4c85910ce50420e9c281060a080a0dcc001084505de17684a31b9d03863d98012819b48bc84482f52429031e1dd854f130206147a68f451e3a3bec7ea8f3a8027031c07087ff019a095c009868106ce0e9ca4f948b2f020fa4ac5835915f605dc9f283c30e52110c846417795ae2d240dc8b1a818f095c009868106ce03341409781050e0fa41d380c70e52043c0bb41b996b62d6434a859482ef4e6cad38fdf08fa167415640c784ae004c3408367074e506c1c5867f019a5e041f48f012b160a0408783c30a5a07a41eb8d350d8a10741018dd70106031c846401382ee004c06682572f020fa478092d1010e1ca413397b11a6905de0dc8013019a095cbc083e91dfa562c14086ed284a07dc190822929160e9ca4f8cef0bce1aa418e817701361ca422183c31e1637bc20e41b984ae5e0477e958b050206e46788323291644aa0dcd58b04ae5e040e9849306421bb4354831d002603341f48729050207dc11482e3284a033412b978107d2562ca4583a703e606e2114c173011a1494b6e41f382ee026c3ab838b2e0e07cc1188b5b29ee0d645a881ab169107ce22183c32119074e12b97812b160fa400980cd05023c0417787292f6234d40e9820280270a04ac58efd04ae5e0407087ff064633c40f485e7019a0fa40f9801303721fac1e1810f07b507ce087927280270e9400941e984ae5e04ac585e701c21ffc06683e907aa043c1c583a707ae07a43d3921883d32ab41ac410f88861ca2070c2572b160a040f183bf06cd033677e83a901735dac94440adab5e42e2049c03301fe0c12011c023226901c603883d48123043c53d4005800a08a40b7800526aa05bc71b80052a3e07ca002ce371f520014868809103d202e49449425212e3d8433c868105560334af083ec812300140b790cb012202b484b8f61083a0614b788f1e812300140b783d3212e3d84155841c800b0f040488005216a0acc81083631f52432c155842305f2038484d4091800a3ea41e192d1212e02041d2952d0121001600290b51f521ffc21c83a5077a44ac84b90ab05560a4451240058786425c7d483a5000a024686590b51e3e0a040c28091225642aa002c3c3212e00141df902c800b3ea485a83a9077e54b4041808502e605c404980630d520bbc068836506c6055c099827d000a4f3a159c3c3212d08a60b78173074a03220f9d4252b5e127421b826683d305bc20e80b91ec10386a0d8a2522560382002c0ff1c6e5c04159881121824ba4855829103e2383c3ca80051c6e1b1c2f6830f21d21b4487140058b4e16cc2dc81e921d2436c0028df481c703fc1a488b481c30a4485540b9815a40843d98fa9216a434414a90cb1e3e3bf40c394cf144902b69cd80ff07a642d407080e307a642d40708fa9015a02e486040ad878643447d482950f663c7c06b822f057a02b486f82b921cd03861e187b31e3e434406b939b05de06440d18fa912b60a54070909a819b3c7c06690b505020a54070c811103243043a9822f27b902b63c987470f3200d47d48485015a053c86b84ad21c502e69cd82ef07a642d40688811077a426c8688a0f04520a5478f82bd21ce1e543c8879305721e043a6874721be07cc05c80ad08aa163c86b80e121b512160248e5a8907) (ReplayFast.packedGroup 6 0x2ae21edc35510ca0db4335935f252d0f665178ac487631aa408440419526010461a844c80830d640208727037d010659684310082334ca21847680830f6c5d3855707b20ec402043d987c2219422983d887b72cb41ed88532506535423bcc351aed0f6e23b83db19a511de2188477291207fa23bc4770861120616094cc80830b04a6680412dd2002a229d48b086207fc1b88a9287b31ccc1ec843087c32cb41f08d76889b10c46bb845319a60dbc2268c7488a70004218845310ca1ccc23bd42f00c635aa229cd7726b6522c5d343e1a9ba31d21edc43106de0f66a778254834717740d142fb86de1072156c3e1055a0f649324017870e2bec1c4836306f6005c19342ed87320d8a160c6810752534a12dc1df1885090e34986b908ed077e52e81df05da090c1b88be30fbe5fec65e82ed197222a465996c5293a0b0424341df996e29740ef97fb197a1ae4176824306d20dc45f1848b2d8a0e2c2298cb284875fec65e8cad05da1f1c65c41fb8d4a090a0efccb72ff632f4243839b0d7232b431d82ed260a219439981fb0bba077a0fdd7fb197a121c1cd86b9195a18ec176930510ca1ccc0d181dfa85e32ca0d1c6410c561a94bc485a1225620acbed4017840e18e400b405f89024e3c40487f500be544c28282fa82b31c9c38f8cfb06b20cfc34995771b66331204fc09f0af60ada04fc57b013e019c0ac871d08062a441ac8a8702bf0ff453a4159ac76057c04f849f07960f4c1e181590a2e12a470d82a3087a019c0c884fb037a3f5c9d2966d047a135c2ae881510264c5494181250e0e4eec2fd851b14fd049650581251589045e2018a7515220ff454340ab9a8a36645d987a51ac5027e1e987b30786027c2bd8e72813f59fc1e584ad0002027c24f84a92cda111cb2281190c2a096c3068449006607ec88381db03420f44ab681df00d701ac1ed8b7a813f068c00084a90796027c0d083d1034e1f2407081c12c76373435480ab2d0e1a045da9645022d027e2bd809e822f3d8c08b44c79e42066477f4221867e0b841c0400d801a088211cc00d0471043e006810e86c300341b042cf801a0b3a1a3c00d068d0dae006836a868300341a044c3801a253a25ec00d129912e600697de896b00346fe406f801a01ba251c00d16c912660068498894300345e9417b801a05ea24bc00d0e6909de0068276892700348764485801a2c3a23fc00d22bd11f60068f4e88df0034b544459801a313a22ac00d164d10ee0068ada8873003457f4437801a2b0a218c00d1ae910ae0068b5c884f00346d14425801a2962210c00d1515100e0068abe87ff003459c43fb801a30e21f9c00d18510fb60068b6087d3003463443d7801a33921e2c00d16a50ef60068bb6871300345ac4387801a35c21c0c00d19450dee0068d5286c700345e4435b801a372219fc00d19f10cbe0068d88864f00346de4309801a2baa180c00d1a510bce0068b1e85db003465d42bd801a14d215cc47f1df10ace375831d02ea148c25e42ad884a109c7f042a7a24a148c00c421faa3e0a9c77e4039a58224c410d92bf28d2480c10f93a10322402c869923d22f648dc8e69467028200e42ab8862854b23444e442998a2a144c02a422b84565c3213dcae700c62d220bfc3bf02fd064e4338193084109d6a178b3084e3018c5a740a78a160ab4053846104f64fe2133c09728cd066e3de81230386066a068c0d121223ec40cc9116848b002c0e1912684871f343ce981d2dfa086210ac371083907ee01481fb04fa05741824139874a0de419b4137826e04e4043802f005a085420d4221afbe37220f7c4970e4e142c38f853702de025c0538267055a2ae4b6e81d10c1a00040d281ee83f7014c13e81f483df1aa4a0395d9115607ec27485a080f71bd437b86630cca17dc03d835a83bb40342ac901283a705b414d41558d525cca08fc2e1071e047a090c3550f420ffa08fc4810bfe146c2409714822f0f6c0358b7481b3134c57d40d3a39a3f940cb911081a339740c9824481331914b4f406580ca0554069910101b20264303960d1f7a0344888827104ea5b1c11b40d383a6045c06c80d31f7a0344888827121ea07748b080cb03de44d414c811f085610c48a58121228107be0698fbd01a2100a0e9c0d31f7a034488881d305320f0489a41d381a63ef4068911101b209c408b916121ea08843c3877f03a607bc8a041d383a6032c45541d381a63ef4068865d222105560698fbd01a20b1c888409981a63ef4068911101b2395c04c411f8652047c88e824300a5036679780d922a6074c0aa42a3801a1ca20aacf2f01b2454c239843b1e5e036432e9152823f0cbc194909902aa447208bc0650196045c7de80d12222047c0e9c31322b9047e32d8d94822f0194069c0d3022e10ea069c2c707e60196032915320a2034c06c8f2f05660a3415182a5220244d4138827521ea449c0e9911d05e6047a159d15301b23cbcb0680d3a07a454c0698fbc83a70f3c82841858d520c22027c04f2221033688881851e91003606682b912ea003400a872315f626ec15981d318fd0ae64dd800d0e4625d415c8d6519890ae6006870502c903364dd837a801b25ac39183fb070e18ccac4830107f61c6c67d83870c660334ac48d8b28aa00346db85810c4e0ae46528bcb103a1eec3718d54801b1a9cab382e7079e)) (q (ReplayFast.packedGroup 6 0xac2138389038600e419f83a507520d8c1ad86b916ae0dea01cc4030056109c1c481c3002e0cbc1c0835308d20d6c1d6836b06c500ae38f835b06b212e438f835b005600e41c4839d070100e6015838b08061c7c1ad81e700020e04b74839b06c500ae38f835b049e219498a8017065e4bd4180401780aa0d6c015803906c601541ad837b0c76005c1c48afb254221ac3b8800d03de109c1ce8403038606740598138807300340f7842700aa0d6c00b8afb0d720dec1c4803916ad015602a833f002e2bec00681ef084e1b0c2a1944906c60e241bd87b70805015600b8389001a1b0c2a1944906c62bec1cc83a9298e0dea00bc4030002005c1ad816f005712e41ac40178dd6003424a86a90a8a05bc361974d06ea0cfc110831d06c611bc0b682e50ce61eec41680170c8e245a00bc363070200341939301040e13548d583f72fa500361c0800d00560d6a006c38700e60cbc00687e906c5003600680170712522c02a4073801a005c0b7838880ab0004201400d805600341ac402b802e0e241c383af0e3e109c01595430a8e0d64197837b09422012015c37b070e1c7c2138327068212ac18040178322005c19f805506b1005e039835b0e3e005c05c8480802f064400b8363073201cc1ad83870246191c1b182c103220dec09b80b501823eac06489970056106a060c1910e2e4f947d14073873a0e1c1ac807307f6116c3d18867049d01ce0398359291612e2039c38706c61afca6c886b0ee20e740918073033d02e6a45800b0805015657d838906a60e1c006805506c609344288073816a0dea02ac38f024616f441380b3040a067c23d8ba08073070c201402d95f600e41cc93e5005900e638f8bb300aa2e72016c71f2a8600b457d803900aa2e749968d4e807335145d98fcd1b3100b623092bf1292087410d8281005a56bc04380c1025604c401c811280ab1194aa18055017201cc19b8827058e547cbdd40738256531c5ca40558c2e192c10f805525c601cc90f9001016a0d8c5b58371144901ce02a861725c60364325871f07320bb45b58a2506e20a0c1224055843e192c02a8487044e04ac8004055843e192c095921f200202d41b1836f144900f68938ffb032e487a014c0290dd21b0c38c86070c2e1234a9696f12e020f3418183d480531b0c38c95431dfa00f402a802b00520b4436186e9091a112cba892e5081610bc76386a9062e0c2c47440558d861c6477e82d1007a192c30b86e9018a0154039848d09e604140ba95af1e8101ce361871908963bf202ac6c30e323bf401e861503f2043c287807305a20b4c02a8923274a11c427c410f80e61b0c38c86072a8613ccba8810525ca00cc20092b327a9031677e97a700aa1234286865908020a6c000803f821e1c7c14c816f057a0f0414c8167047a043c16382d50e3e11cc04e8a25078248ec01582c12b5e0dfc211829d023a020411b80c5007d0a769139081168642c417c95cd23050a6608782d5024210c4ba68a2508060d64137869325e6214c6d6881d14a9043e16a8ab905aa0a8c14c810f058e0f3c1e095af29a6263c11b93432b720a721f6c19703b90c9676d970d05ea08d2176c2ed070107ce04b812083c359e40f940fd81fa07841f64007864a001c1f8813101025a9a1f8c105000d0c960d680068563064493d8f60849f53c41ac41e7849e100a0d3c379049e04820d0c4930d261f7c0748d9f139e5f1a0a0c1010bda2a3a04fc3d3034e0382035c3d1013e01ac090823f0af60f4c0b095371ee614f46ee8e1b074e0f2c2198423047a56bc24893a51d8e3f5c04e890880d73ccc0eb857b02c250f40358e1b0af6075c1e982a307961ff4a968bec80d73ccc000809f0af60f4c1e883af00d6192ca9b8f7327fa079c12982b080d71c7479981a100020ebc2bd86a9013e0f4c1e895371ee610cc216834300d60c94247852702da0f941e5830480d70af4b3f806a827b050409e905a87db0524565406f84b60dbc037417f87e20fb2057c0af131e509404a89f302fd115630f97c083630c843cb81b0887b1a4cabc43f18e3a0e22109c2132f8901fe59184550e3a01fc59443b786ba1072165c727164501fe5928b230e0a2bcc03f82cb159e2f04a8f80ae85971a4c2ca8b1284d343348fe832b243d08b6987807ba5e201ea0afc6b50243135c08fc49f0e4e019c116815f024a064456282d50c5a282c34984c5087a10c43728a5b032a048c08f8121153e108c3758383284209a41df83b7068a1124223809284d3041c2a990d283f707ec52d422d893e10c41168a25072a1adc31e930510ca057c261835508460e0c16a8733020250bc06e8015155d0406a4e9447040255a42f183f104b20404165422d82be130c11686b702be10c4134870b07b6219c43284230f461ccc1c184770546107412982c702be10c432297812a3e5f8c1028ba114ae51e40484477886208b4134806707b6108c1c186b70e1621a43f3815f157a4074059863b27560242116c47704d2019c218839102be08b452483fd0121127e134815f054509a60af826888ef057c26144538fc629d20afc71d150e1c7c0338c0102be0d62226c01514a910c653484310e3a29ba218ccf514d6297c15d8a5c87c3100c1ac869307c205bc5348a870886019c1d7826f14ea027423992f307fa3ae442984d72f425b9c51243e182de) (q (ReplayFast.packedGroup 6 0x74006800506b236cc43293150d264c6c12d83a30899007638f8cfb003a0084a5d800c803b1c7c2ab801d1581008638f802110b61f840ec8005001a14fc02186a9014e34aa021c71f095d008600694ef1a55006638f80178032007c15180212e9a005c1c184b08043007c1518019001a005c1b4837907060d6400086930862134452a401f8042007c021404ba17a01fa021c00d000a1bd4429933f292201fa010c01f0086214c0108b5b001a012c17d8b0a80970034a16821515cd010e00693cd16350086006893f0009007e00d800c80330064595801f083a2c2c006800506de008200fc00d000a0064595801f16b64a3434d869904f5007e00c8b2b000a0034a16801f15cd008603d95de80330a8c15f802102420d64021800d0d26001400c80f080870014006804319a100661ac8005001a0dbc00c804380be3312010c2a3285a0afc1ac800500022a44543809d10090066000800d06de263c6684005800a016c01080190242003402183590d260014979885d0e6e214c6d68073291a33546684005800a008400c81210096010c00683590d2601cc0e5827f19c10086006802100860d6400c805b00aa0d6400c811680ab1a4cbdf805480b7012c1ac801901822c6a02accd508a24da2010c04b0042123c002801900e6072c02a8da505820c8461282dd0752019c00584812a8602aa02ac0050096072c021835900e6090c006404b800a006415f804300420064025805510b61f8404682550116151c69b8121034e0ebc958805b014a0b1c1298c310501023600282a3001a0d64349805510b21f34061833900e60bc402580210032151c09081b900b65bb41d682c704a630c434081a706350156025800d00860d64349801900e651e4379805503bd016e006804306b201cc04680b900b60a7c0ef408d801a010c00c807319a20a7c5d2405b801a010c1ac807301720ff414f8cc4809705bc0104043804200343148043163605bc006862900862c6c00c862306b21a4c03981df031e34ac1d781a702425eac5cb8b9480870034314801904aa001406480730086012c0ef4043801a18a400280c90032095420883590d2601cc0318bfd05e2213402d826e804300646ae8359000a35ec0068d1107fa34fa002c021000a155c00c8042804300340028d110c521c7c6c5807306b2090c59a400580421c7c0b7800d06b2006400282cb16562d6c21e8b1a800b01cc00c80210e3e02346b9812302de14bc9978379000902360398359001a1a4c00c94dd10ca1ccc9e6825500e600841ce812302de14bc00c932f21a20064010816f265e14bc1af80048043155c00c815f00e61c7c7d2835900420054062402180e600341ac8693003233ec17080210241022e1ac801900e63494668404b871e012a02dc73719a901561b78120809704840cd948c80871ad454d40298f421e8c947886710c217f451640198032010c59a802900e6012c54d80550d861c7c1d4800b2d92550ca248d85043a52cc5d6405580e60d64359800d0032012c60c8a9b06e21a6c0218b351b160e74a5f810e809700640218b3500521234006837706421424171948b0d561b0c6c28bad1b160d64a6c81ab00c63602021c0290032263c22b4017875e025c00b40298032336c014800d06de2a6a014c01901b2214c6d68a9b0032336c006836f005201cc86a948d2e9a2cd2014c165003300640394021801a34ac67d8629300900660f782a3005200842a186c3289204ac02a801902aa03b423f83bf07720f0c4978d47008647f200cc02106b21acc01485430d861bac09681ef001a02f4b3b9449025601541ac849508e6022c3238f9d07860efc056801923fa13ec286808d0bf2172402d804b132e010e76d8042815b11fc67783188117150cb3b86c3289204ac0458054811b129c084408b8a861b0c1088d47026901562a186c303de550c23980bd2cee084408293810912008a010c54300521b0ca2481ef152a11cc02a8297090e274c3ef8021040e4c048d94055801a0d6434983af2f22025c2a186c32892015451280010706005a02ac00d049a0e349e183e0805300342a183590d260ea4aa194af02e605c4ac986170c0e1b0c66f979101f605bc045802906d20154056836725e6023433c82eb041621641ee84fb0f9a56a421a8ba32bf100a61d481710a8605bc01483d128960f2c134402983de1b0c2a183a908e605bca2493e502e202f4aa1979119be00a41e381a9094e1fdc01280231262010c19483ed220101ce0398c7f02262bea08ec00d144a114c5434113822605bc006974d152a0d64349800d14aa31646258c6516f61be464d411382de00346528a5518b2312c1b794ef10a64a0c4698c6480e701cc63f410f801a28a437940d9801a53bc68840c9a96a0032039c07315f503160ac825a8183003459583fd00fd02e60068b9d07fa2e52039c16f024201cc2ab801c80e731cc644800d18b231941fe835880ab0034314826f06e22ff201cc2ab1db500ae1bc844e802f1524014400d880600e402a835b070200341bd80730712005c361802b071e0e6419f83630902073c0054017802e0cbc0159491101e1dcc21381c3033a02cc05a85bd06c501ce006837b0d86005c19780012e9a0e040e78363067e11bc126821280ab00ac38282a28073005c197838100720e9c1d7833f08d20d6a01cc4030702) (ReplayFast.packedGroup 6 0x11c0a2815f158a1a6c375843105be00840ca8a5b06aa1acc19d87a1108a0cc436a80c5040a17242248455051604aa01fc39709e900a6000802903720da402d803f144a0eac218811f0192130c80e820500962164429879d0f464a0c0268a5b1b66295a026c69b05be33cc56286b306760cd400e82fc8097521c261403f80f6130c218828d083e20ec9b1886d10be1ee41ec92ef2f2e07ec55940298096000401f802900e6019a025c001037210c41b6804780b6130a014c05b0002130c02381b90d3600042188a5b0096000402381f307560f540008029203a155c047965b14f611d42329228808f06e4014800108620b7c4cf811107b628941c591c70002047c0c881f307aa449c06d81cd219a55340d682ae8053000421881b9024215242a28029151a0944210402983e610c416f8191008e282c02683d50672044421283910d7200a419989a5223e46fc09f82230b5d01361d58425144a1ae4206404b89a22892023c047153e1114a209486808f42f44cf8a4c804301cc02d80471602012c576804d00c6008434d8047083a0dc407e8b1109a22b7403d95e480c7012c02381eb15da008434d806325e621643ce80471602012c576802116be085410c4063804218a4590404d8096011c5768b0100420da420e948910b21e7402681eb04322d7a026c0210096011c5768b0106f22c441b4869b09a22b740468047160200841bc8b1106d2012c576869b09a22b7412983c91c2a011c580802106f22c441b4804b15da1a6c2688add2a3e05da025c05b008e00840258b1116be08c434980b110b21f34026804700b6012c58880af05c62c0403194d281630084a17827080c708fc1bb8173008e522c56e8b5f004204641b2806300f6055c15a8b4f01161fcc5aa40af808e016c0258b1100ff0ddc057404d8316057c19c83bf0daa0474a0e404b8042011c02d8b5f0d2608c458082e1083a0dbca7984d110a62b7499f8dad00f6012c59d851d07163242025c021083a011c5af836f29e6214c6d683530dd6012c11c835707160562025c6eb011a072c010804716be53cc42c87cd0d2617242fc86d5257613ec19c8b2f01d6042c08c95112b42459a023c07f02be012c023804d07060402026c0210e0a08c417d802101ba1a64312804c80ff012c1db80208097008403f813100964c944328733285e2d2ca3c8b18809704c4023804b0172123c19086ab2916008456a80b1285d04c60238063017101fe0108afd00fe2bc205ccb0d04b6008403fc2bb00fd02ce05c949c8163214c9418130809704e405880470042012c0108b0515ea522c568932510ca1ccc97780b28273008409c83b715e904e6058822d004102c601082fb06d2011c01080b1160a2bd459b948b0316057c568932510ca1ccc09c8b3301b209d209cc02129162b4499282e3035602ce0318b3081631c1411880b1262e01fa058d41700410136104807e808f0084023869b01621bd44299283009a01fc3e3820f266d02c60108215008d0136010804703961074a4488532506216c3f3804d027202cc03f863b1b664eac58e404d8042011c20e948910a64a0c03f93371b661f62023c1cb00420134564804715be4c94435873710d21f8420e8ae30c5202c2026c047004200ac026404783fe00843e3807e8043008402382f282635e1403f40b188f201fa023c17f087200ac21d839b0d7253dc432931510ce1e8c039815f06f2095c03d82872da644ac02383bf078601fc0e5843908ca025497a83ff02e21074058969d025e02040988462808f057c1bc807b2da6095c143843b085610e40bf942529a60c243d9804707aa0f140c781e2823b172408e4141840a4b0438785c92a9d00160a08004815f02bc002419b836200120c7c1a300090406080800481330264002418b84c600120c2c2a1000905de164800482cf0b5c0024165a69200120afc2d5000905662048004825f04bc0024143828600120aac48b0009052ebc08004826f59bc002413587c60012096ca8f000904ae7eb8004823b1ff40024117a6d60012089c3df0009043e5f680048213389400240fd8fa6001207dc225000903c6bec800481db16fc00240d9a6560012064d7f5000903161a2800481835a7c00240bd9062001205dd3bd000902e62ee8004815b178400240ab8bbe0012053c6570009027e3288004813b193c002408d8c8a0012045c641000901ee316800480e71c9c002405f8d261a6c0ff405b8e3a001202ac023052a07747de4029872200a2015c6ed0055010e0a480fc805b0c4cae84021890a05fa00fc379013d00760c881768037111c2024007800e24ea00cc14b184d005e1c580ba801b06146dd4005802e00341ac94f310a64cfc6be8004802f006400284c1002d006600d801914d20d6438f86e9002e0644033802b0239006600d80191581006e00d800d06e20da43768019002e0644002802b003a30ec38f83a9001630940168c07088a261a00ec00500320034a1680631b6e5b6c695401b800a006c429933f2925006e006825b00364f3200cc01703222bec35c839d000a525c0064017803e005c000898f0031005e00b8a868033006400b8cc480330064002800d06b21a4c0c58ab8802f005c002800d0e3e0074010871f0086263c2574043800a003498d898f000229d200ec0170e3e0014006801d00432d6c98d8b1a803b)))) (q (q (ReplayFast.packedGroup 6 0x4aec06182330ab615742358053067206441778377020e08fc41184a90246148c872402d80261bac003802900be17240af803f293a4ad436295a1011603c409b82e70182101c01680fa80bf2b14003802914b61acc009807300ce29eca3c88590f9a216c3f088250c521a4c36a8339007e559c559980103d602f405292b11519014e02984228027017454681ef00ce12545628693002629ec31493cd08ca216c3f0968907ce017c03884fb275901c65df893d2a45017e5468067037a017a009cac50d2601740f78a8d00ce004c0de8a7b00bf4f342328854802714ac02e854503de2b1454680670dd601c402f8a7b00421a4c9d687e309f60614512825d014209b4166801280e30174562869303de2a34033849508c229ec49e8629279a4eb442d84fb0fc25f34a91405f80ba2a340f7806700e2017c8a8407180ba15140108ac50d2607bc546806702be227444d81c5038e01c453d93ad0fc647949348501302501c602e81ef151a019c02fc46514f50176003812080a72e8c52d404786ca09b2004c02900120e8407f92e0807302b40558052806f0074813402ba0560074848401f8d5a5d2a00cc3cb07a20b6a009d5390976040c1ee94608017011c805400782be01c400c8001007e00ac039800b01c2004ca8f80fd2256133c00580070002008400f8fbd206601948889101006e0a4411181f10f325a748a9803927de54d488e814f22b100e6023900b21320efcb868325065a2d8a00fc021007257849a8401980e600fc12b810f0f66095c038842300b6007c0158a2501fa44ac01f810f2a3e01d40af8c5b0042019c03c805d00323ebc7d98fad05ea3e0cadc8f99065a10945248a570fc6291a00cca2500e2108c0e28019067610dc44983d9158a2254544805f10d205ac3c7887d108e09cc1038467156e0e7c045843f02cd00660e281c7084a292443c887714ae296c02f863f02d6535443488670f1e1f9c3e6801910fa079200cd34d00321e5428084670da637d422e405d80e2108c033805b003e008401f82570056316c512815f01fa44ac087951f00ea01e41a987cf1fb23ec47f88fc91fce22dc0e381c50aa60a4c16287930e8a0dcc02f805d10ee295c52d92ed0a020a2202ec07100be0a4c211820700fe2b14544805d14ed01fe0e382c50f2a071403f87e314f61acc0e390ef15b217240a680ed00c101fe4408a8d25da14048774079816a29245468a89067653540c9806880eb01c4b2d803f04ae01d200fc03f00e2095c1d3801f079a01d6a96810e80e301fc0b884cd0cfe05cc4c7802104ae0df497183c100b6522c17186a905de1bb403c83c30ffe04cc07c8157293e44ac019807b033601cc0c5810f030a547c4eb8e631c1a01c4291812f062a0c3c5128067055a0eec07391eb25da02d4440407180423f7c6f784a9045613c401d83dd051d018e02383bf201500fe1c1803e809b0b0c3ca93df009a49ac92b8df52419013606f841724c1011e2d29168808b0eac038403f86f200a201ec02f03ae075403d815f00520e0c67b92e1070a1a3417387b31e0204b403b842f00ea0f92017c029070600f4017830725c20b9c468402f807a00a41c1933d021e096401780ef04fa59dc182402f80f600a41c1815f1dfa043c05e820104b200f4a33933d2842030402d83d10786010c2f6830505fe00bc48b8552807b00a40af838300f6038a006c61d001900a601e83c3007a0f2c01e803f009a00f41e980291182011c02287eb2ca61272023c03d005259dc85c81791182054c08280a9092a0ed40be816300c6110c1334045808a00fc24c8045007e00a40108047200202d40464047808a00fc01e83d107a64e6c0148047216e3eac14a808d8176128a023c021033204f47cb8fe51fe2061c17a80f70656405426392cf08863a1c3d581610eaa04548094045807a00a4010967f008a487c86681991ff50116244803d807e023c014809d011a4f9402d8047008a00fc010803d096a12643a584a2813b00fc0478047008a00a4460803f004200f403d815f06a2038c166807308fa070c89a89c92a3e45a201ec021007a333ca8f80ff1391018e77e80630501011e023803f011f01cc005404787820114014803f0042023c1a480a92a3e3b6c7188235006e060c1df908d1c965c341928e2b08865a7411780471c1a454c24c846725d9023e1e08045007e023c4e44047808e0fca047c045005242e496880872eea038a031cb710405012e0bc88c10cee19fc29282b8808b011401490b9007e01ec0af80730016012c96880ff04da021c0758637050a080c04e84b327a9012e014804b27ca00a41dc815f00f6011485c88c10fa2023406481590182166419180d92d21012e047803f00e6002c1dc80450052008405d8063046a070c0c0804b008e0ef41c98482811f00fc039800b00b60ee40af807b005259dc0108105076603ac1da8117013e54d40a48023008e125a031d1690369011601482792a3e02a41a480a500420f1c1dc80d10562008405f82351f8a0bdc8b48197008a3eaa026c56b0015012e1eb804780b600a401f80470d36012c16f807d27fd012e0108ce729fe5374623404780422fa4a218c2a807f00a4010843108460b7c025805b008e1a6c1b6803f028a039201fca9d007e2a7a025c05b0862108c01480470042012c87c8a248097108c01480210862) (ReplayFast.packedGroup 6 0x1cc09781bb0756000417480151d6e057c0058191018e398c1dd8073025e06ec1d58df700220004177807b00ee0f7400f8017003205ea00ac229085e12dca2385ec801b002c039812f02be000400a80cf0a4a008405380f3001a1b1c08d8038804301cc0af812f002a033c1dd800b03760eac6fb801100020bbc0c884b3017a44ac73180c713ae007c020801709fa235c9ef401f926a051a00ac4a902ba385c70d812b279d002e0398007003e002c1dc83bf0029002e003801f01fe333ca4f802100e604bc005401f80e604bc003801f004600a4460803300960efc01d40338772007e00f80210046002ca8f8052803f001c0bc80210046002ca8f80292cee026c06a86a905de01cc715815b063e057c00881c3222208bc019828d003e0194094838f073a0144ac88cd729724b0200fc15f00424444005951f08be02fc036909301ae012400f403380460084005951f000e010c0da4023800e54d41d982cd014602840198007118201cc0af81170022044c021802280670ee40038105054900be000807b07563242016c073005233dc30e861f018a096401f802f070a0f4401e92e1060a1a345634019890e2f3c1ae8b7c801b00340a54017818e275c1dd801703ee01a200bcdf71cc60d2c3d795c5235a43648eb8f952005005601482ef0042005c0af812f03860f5402388c12cee42e41a480ff199e527c0198de31c9637dc84680a3006a12a40c2802c8023005c010805b037e124c349801119ce323c1b784d117720eac01f8ca0802301140df801906de53cc429933f002a016c008803713a1011600b8507005206fc00c802106de09ac02d81e907561bac0af804d026900660df80170a0e1a4c12d93cd10b6214c00c8029188e1654010848707563304220882d0c52016c354815f008a0136aad8058808b311c37087df2e5222a412591370282059200cc25b19b24c6c660401780520644022801903222304022949f00521aa4097815f02f242e4b3b810507620b341d980a9091e058c1f58347014237dc0c2811302124d44044808702760d3c1fa80d90132085c47289d700ae0ee4069804d002e3bc49d08f671e7e00d43f7404d9196013202bc191054901160c888c10052011402b81792cee123c1e183bf02be0ee401d8349023203ea02bc045078604ba022c0450f660644b3b90b907a600a41e583d10126009e01380fa808b016c09781910016333c07f963f07f100460df849306de35fc00894f2806f524463d402d845637ba015c02100e6004c2a2816f005205b42098385228609941dc83ab07820ebc0d98305068638fcb6e801d11ee060c1b0904305223e4200ec01d005a025c035401d8a4612a400e82b72a5a004c01f89c8803f057c01593df220a0f1c791401d805a148c25284a90a4a149c00f803f003900aeb0d93df22120cac847401b89c2137c00d8060803b057c0b7802902da0c34287850d098a004c0b4805b08c2001402283d505d206cc0d78e2b288e33dcaf489d7003a47f411d802a803b057c2628191006e063400e90cc806f398c230815f1c1a1314037836108ca11ac02e803703062d9c976904e806f00dc20c400582be00a41df834d0a1a00a403d8005303258fc02f402d807e019c24a852300b61bac254805707a20f4c003802903c20f0c01640578a46019c2548013092a54d402b80632a3e2722031c0630041015e375803b00ad019e291853d056e12a4a9689c90025007e291805b0952004c033803f003e0adca9689c8803f007c02bc0070051007e03380750a4e12a4252801f0a120c34362802700ad007e375806700ea123c25483b10076149c252801f02e203d426e824104c1007e00981bf003e124c038836f288e339c62388a9226d01d600984a5037e13ec00082bf02de315424986290a4e05b418680e900e201d42e485cb031244da03ac1bf086a124a038c49300e20dbc3ef401f804206fc62a84930c521a4c3798853250636b403c801f00e901e60df84930e1203140f4407599ce5e1466040718342321c17087de80cf0f2c035801309521ecc04b800700fa0f0c17f40618dd614940e9403b8042004c0f0809501363ff2001c2c50f2a1d7c15492ed0076000c0308127040e428a02fd38d049101761f4836f188900b685c80210026028404a802d02920bfa02bc0290d52004c0108ccf11a254d412382b2805b008404a809b005a519c02b4053878e2722016c1910026002ca4f89c88027016c00980070985004e02e802d00a6004c0b5870500be5e1480e405f80261c14983809080a700b4009816b00a6108ca458a250c7a1e6a029c02d002605aca50402d800e00b40098431041a00a4218815f002601ec01f942100b2017c0808067002a014c529406780262adc2d88aae80bf0e2c0aa841480b3125437586a901161b14a5c81db05ce05b4062891680a7004c3498705259a0242016c013004200b4003802922f205ac38588650e66014ca1780dc80a700fc0af8100805b004c01094dd10ca1ccc0168007086100b6009815f0e0a0d4c00a8029007e024402c8101155d004e02d8007005200b455d80b3156650bc429933f00262a7ca488a8c805b057c01f80070052040400384310b4e2acc95a9807007e01ecaf28a2526ea296a009c01300e6019c44e889b158a1a4c53d947910b221743e68737005a048454b812509fe)) (q (ReplayFast.packedGroup 4 0xeec976800312560b3c00780dc800b0024039812f0b8a0004b4e815f00f600a4a10800900b6002c0178143032201cc097952d0196020c042963f012a0bbc15e8525020205a4006801d094a0adc74c8249003611b49c68e630bda00140158e2b13ae4d2c976875920963b24859400d801200a4000969d00f6057c039963f025e0af402d800b0a4a508401781430322004435484bf054e013c0f680b7030615e40e48055035e0efc21440018012005400689c9002a002402d800b0eae06cc00040158012057c1ea8015102202f200ac00900e604bc4e4400d836e0032004c7b3079600a40af80092cee23040138014801300a40af87b300f600fc05e814b1dfa07f430e802d002e0c44004401782d20f2c3d9815f005203ec1c283cb02da05a40ea81d70f66057c018844709362b1c1f78249118a04b200ac02902ea043407f83d103c1003e0078277072a50bc42992831b663112007c6ad0c7a4c144328733285e18f4356930508b21ab49df8869097a0cf4037400d825e1c7c005400180e604bc00581bb077e01cc097815f0002003406691c6800303fc005815f0002070407d400d81fe002c039812f03760eac0af80010322003424a801509524af40e881db03ea1b1410d800e802b01cc097800b03760004bb781a52a0e13c4ab6815f0016) (q (ReplayFast.packedGroup 2 0x247c0be81d1091e12a425982a7009e0aa4124806f0006590412f840f077e022c1dd802502a208bc16c92ed08d6456a001c0012d3a002401480730022057c03d942100b6002c01781432c7e0014097891f03a212a4154804f054e54b425981010322032c0418085098a01641b085ed00aa09940d783bf13ae) (ReplayFast.packedGroup 1 0x98007007e00240af802900020254b1f952d2d3a01ec0399421010a0204065805b002204bc0058dcd032200bc0a1800501fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32220 : (runProg 6 (evenMask 217) (s32220,get4 s32220 0) p32220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h56 h64 h77 h78 h86 h91 h96 h102 h103 h106 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32220 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3730,(R Z7006 u47 47),(R u1 Z4 1)⟩,⟨(R u86 Z908 86),(R Z4719 u56 56),(R Z7701 u46 46),(R u86 Z908 86)⟩,⟨Z1793,(R Z5361 u102 102),Z1793,Z1793⟩,⟨(R u53 Z2732 53),Z6078,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z168 68),(R (R Z4005 u78 78) u103 103),(R Z7159 u46 46),(R u68 Z168 68)⟩,⟨(R u86 Z1123 86),(R (R Z4852 u78 78) u103 103),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u57 Z2095 57),(R Z5486 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),Z6442,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4308,(R Z7420 u47 47),(R u65 Z421 65)⟩,⟨Z1313,(R Z4965 u91 91),Z1313,Z1313⟩,⟨Z2259,Z5586,Z2259,Z2259⟩,⟨(R u128 Z3200 128),Z6733,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z663,(R Z4548 u103 103),Z7552,Z663⟩,⟨(R u86 Z1535 86),(R Z5221 u91 91),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5824 u56 56),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3491,Z6884,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3776,(R Z7049 u46 46),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),(R Z4750 u78 78),(R Z7744 u46 46),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),Z5397,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),(R Z6154 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z4060,Z7217,(R u77 (R u65 Z218 65) 77)⟩,⟨Z1160,(R Z4883 u78 78),Z1160,Z1160⟩,⟨(R u106 Z2167 106),(R (R (R Z5503 u56 56) u91 91) u124 124),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6520 u46 46),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z505,(R (R Z4356 u56 56) u91 91),Z7447,Z505⟩,⟨Z1339,(R Z5001 u102 102),Z1339,Z1339⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z5696 u102 102),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨(R u128 Z3304 128),(R Z6761 u47 47),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u77 Z732 77),(R Z4636 u56 56),Z7592,(R u77 Z732 77)⟩,⟨(R Z1574 u32 32),(R Z5266 u103 103),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2608,(R (R Z5847 u56 56) u124 124),Z2608,Z2608⟩,⟨Z3574,Z6906,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3854,Z7098,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4797 u78 78),(R Z7788 u47 47),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),Z5417,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2833 117),Z6298,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z328,Z4198,(R Z7244 u46 46),Z328⟩,⟨(R (R (R Z1206 u22 22) u32 32) u56 56),(R (R Z4900 u56 56) u78 78),(R (R (R Z1206 u22 22) u32 32) u56 56),(R (R (R Z1206 u22 22) u32 32) u56 56)⟩,⟨(R u106 Z2187 106),(R Z5535 u103 103),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z3036 121),(R Z6590 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4403,(R Z7465 u47 47),(R u4 Z554 4)⟩,⟨Z1409,(R Z5038 u56 56),Z1409,Z1409⟩,⟨Z2437,(R (R Z5729 u103 103) u124 124),Z2437,Z2437⟩,⟨Z3355,Z6820,Z3355,Z3355⟩⟩,⟨⟨Z760,Z4668,Z7646,Z760⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5302,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2661,(R Z5867 u124 124),Z2661,Z2661⟩,⟨Z3599,Z6952,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3880,Z7132,(R u4 Z148 4)⟩,⟨(R u117 Z1067 117),(R Z4817 u78 78),(R Z7830 u47 47),(R u117 Z1067 117)⟩,⟨Z2030,(R (R Z5457 u91 91) u103 103),Z2030,Z2030⟩,⟨(R u57 Z2914 57),Z6362,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4251,(R Z7280 u47 47),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),Z4938,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,(R Z5568 u56 56),Z2225,Z2225⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6682,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4499 u56 56) u102 102),(R Z7486 u47 47),(R u68 Z590 68)⟩,⟨(R u77 Z1479 77),Z5056,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5794,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3427,Z6850,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z843 65),(R Z4696 u56 56),Z7671,(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R Z5326 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2699,Z6002,Z2699,Z2699⟩,⟨Z3675,Z6977,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3737,Z7022,(R u1 Z9 1)⟩,⟨Z938,(R Z4725 u124 124),Z7718,Z938⟩,⟨(R Z1813 u103 103),(R (R Z5370 u103 103) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2738 117),Z6102,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4028 u78 78),(R (R Z7167 u46 46) u47 47),(R u68 Z172 68)⟩,⟨(R u86 Z1127 86),(R (R (R Z4856 u78 78) u103 103) u124 124),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u57 Z2102 57),(R (R Z5490 u56 56) u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2942 121),Z6466,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4313 u91 91),Z7425,(R u65 Z428 65)⟩,⟨Z1320,Z4974,Z1320,Z1320⟩,⟨(R Z2268 u42 42),(R (R Z5676 u56 56) u102 102),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3233 u64 64),Z6739,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z674 u13 13) u46 46),Z4596,(R (R Z7561 u46 46) u47 47),(R (R Z674 u13 13) u46 46)⟩,⟨(R u86 Z1544 86),Z5229,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5833 u56 56),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3501,Z6890,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,Z7070,(R u65 Z29 65)⟩,⟨(R u4 Z982 4),(R Z4777 u78 78),(R Z7756 u47 47),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),Z5401,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2761 53),Z6182,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z249 u22 22),Z4088,Z7222,(R Z249 u22 22)⟩,⟨Z1167,(R Z4887 u78 78),Z1167,Z1167⟩,⟨(R u106 Z2175 106),(R (R Z5507 u91 91) u124 124),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6538,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z517,(R Z4364 u91 91),Z7451,Z517⟩,⟨Z1346,(R Z5011 u103 103),Z1346,Z1346⟩,⟨(R u77 Z2334 77),(R (R Z5703 u56 56) u102 102),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z6787,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨Z738,Z4653,(R Z7601 u46 46),Z738⟩,⟨(R u96 Z1583 96),Z5284,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2623,(R Z5851 u124 124),Z2623,Z2623⟩,⟨Z3581,(R Z6913 u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3861,Z7109,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1018,(R (R (R Z4802 u78 78) u91 91) u103 103),Z7801,Z1018⟩,⟨(R u117 Z1917 117),(R Z5425 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2845 117),Z6314,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z333 u103 103),Z4220,Z7252,(R Z333 u103 103)⟩,⟨(R u86 Z1212 86),Z4921,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2198,(R Z5540 u103 103),Z2198,Z2198⟩,⟨Z3061,Z6630,Z3061,Z3061⟩⟩,⟨⟨(R u4 Z561 4),(R Z4412 u124 124),(R Z7470 u46 46),(R u4 Z561 4)⟩,⟨(R Z1419 u32 32),(R Z5043 u56 56),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2446,(R Z5736 u103 103),Z2446,Z2446⟩,⟨Z3375,(R Z6826 u47 47),Z3375,Z3375⟩⟩,⟨⟨Z771,Z4673,Z7655,Z771⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5308 u56 56),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2666,(R Z5871 u56 56),Z2666,Z2666⟩,⟨Z3609,Z6960,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3884,Z7139,(R u4 Z154 4)⟩,⟨(R u86 Z1107 86),(R (R Z4822 u56 56) u78 78),(R Z7838 u46 46),(R u86 Z1107 86)⟩,⟨Z2039,(R (R Z5462 u91 91) u103 103),Z2039,Z2039⟩,⟨(R u57 Z2921 57),(R Z6386 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4268 u102 102),(R Z7288 u46 46),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R Z4949 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,Z5572,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6696 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u77 Z638 77),(R Z4512 u102 102),Z7513,(R u77 Z638 77)⟩,⟨Z1500,Z5202,Z1500,Z1500⟩,⟨Z2489,(R Z5803 u56 56),Z2489,Z2489⟩,⟨Z3456,Z6858,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z854 65),Z4704,Z7676,(R u65 Z854 65)⟩,⟨(R Z1734 u42 42),Z5333,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2714 u124 124),(R Z6018 u47 47),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3686,Z6983,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R Z7027 u46 46),(R u1 Z15 1)⟩,⟨Z950,Z4732,(R Z7723 u46 46),Z950⟩,⟨(R Z1817 u103 103),(R Z5386 u56 56),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2742 117),Z6122,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4036 u56 56) u78 78),Z7191,(R u1 Z176 1)⟩,⟨Z1135,(R (R Z4872 u56 56) u78 78),Z1135,Z1135⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5494 u91 91),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2946,(R Z6482 u47 47),Z2946,Z2946⟩⟩,⟨⟨Z461,(R (R Z4328 u91 91) u103 103),(R Z7431 u47 47),Z461⟩,⟨Z1328,Z4978,Z1328,Z1328⟩,⟨Z2275,(R (R Z5683 u56 56) u102 102),Z2275,Z2275⟩,⟨(R u128 Z3243 128),(R Z6744 u46 46),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z705,(R Z4608 u56 56),(R Z7575 u47 47),Z705⟩,⟨Z1566,Z5233,Z1566,Z1566⟩,⟨Z2576,Z5837,Z2576,Z2576⟩,⟨Z3545,Z6895,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3795,(R Z7078 u46 46),(R u65 Z33 65)⟩,⟨(R u4 Z989 4),(R Z4782 u78 78),(R Z7764 u46 46),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),Z5407,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6210,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4107 u56 56),Z7229,(R (R Z276 u78 78) u102 102)⟩,⟨Z1177,(R Z4892 u78 78),Z1177,Z1177⟩,⟨(R u106 Z2179 106),(R Z5525 u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z3002 57),Z6550,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4368 u91 91),Z7456,(R Z540 u91 91)⟩,⟨Z1363,Z5030,Z1363,Z1363⟩,⟨(R u106 Z2380 106),(R Z5707 u102 102),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3327,Z6791,Z3327,Z3327⟩⟩,⟨⟨(R u77 Z744 77),(R Z4659 u56 56),(R Z7619 u46 46),(R u77 Z744 77)⟩,⟨Z1594,Z5293,Z1594,Z1594⟩,⟨Z2639,Z5856,Z2639,Z2639⟩,⟨Z3586,Z6935,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3868,Z7118,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4807 u78 78) u91 91),Z7810,(R u53 Z1043 53)⟩,⟨(R Z1948 u46 46),(R Z5430 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u128 Z2893 128),Z6330,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z340 4),Z4233,(R Z7261 u46 46),(R u4 Z340 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z4929,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R Z2215 u47 47),(R Z5555 u56 56),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3072,Z6646,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z574 68),Z4420,(R Z7475 u46 46),(R u68 Z574 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5047 u56 56),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2451 u103 103),(R (R (R Z5747 u56 56) u103 103) u124 124),(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3385,Z6834,Z3385,Z3385⟩⟩,⟨⟨(R Z783 u32 32),(R Z4682 u124 124),Z7661,(R Z783 u32 32)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5312,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2680,Z5962,Z2680,Z2680⟩,⟨Z3633,Z6965,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3959 u56 56),Z7145,(R u68 Z160 68)⟩,⟨(R u86 Z1114 86),(R (R Z4840 u78 78) u102 102),(R Z7846 u47 47),(R u86 Z1114 86)⟩,⟨(R Z2055 u56 56),(R Z5476 u91 91),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2930 121),Z6406,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4287,Z7403,(R u68 Z379 68)⟩,⟨Z1289,(R (R Z4954 u91 91) u102 102),Z1289,Z1289⟩,⟨Z2237,(R Z5578 u124 124),Z2237,Z2237⟩,⟨(R (R Z3179 u46 46) u64 64),Z6718,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u77 Z644 77),(R Z4526 u103 103),Z7522,(R u77 Z644 77)⟩,⟨Z1519,(R Z5208 u91 91),Z1519,Z1519⟩,⟨(R u128 Z2494 128),(R Z5812 u56 56),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3465,Z6864,Z3465,Z3465⟩⟩,⟨⟨Z888,Z4708,(R Z7683 u46 46),Z888⟩,⟨(R u106 Z1746 106),(R Z5337 u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2718 u124 124),Z6042,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3696,(R Z6989 u47 47),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R Z7034 u47 47),(R u65 Z21 65)⟩,⟨(R Z967 u91 91),(R Z4744 u78 78),(R Z7730 u47 47),(R Z967 u91 91)⟩,⟨(R u4 Z1827 4),(R Z5393 u56 56),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),Z6142,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4044 u78 78),(R Z7199 u47 47),(R u65 Z208 65)⟩,⟨Z1146,(R Z4876 u78 78),Z1146,Z1146⟩,⟨(R u121 Z2125 121),(R Z5498 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),Z6506,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4345 u91 91),Z7439,(R u106 Z476 106)⟩,⟨Z1335,(R Z4996 u102 102),Z1335,Z1335⟩,⟨Z2295,(R (R Z5690 u102 102) u124 124),Z2295,Z2295⟩,⟨Z3263,Z6753,Z3263,Z3263⟩⟩,⟨⟨Z722,Z4622,(R Z7584 u46 46),Z722⟩,⟨Z1570,(R Z5261 u103 103),Z1570,Z1570⟩,⟨Z2601,(R Z5843 u56 56),Z2601,Z2601⟩,⟨Z3550,Z6902,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,Z7086,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4792 u78 78),Z7782,(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),(R Z5413 u56 56),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2819 53),(R Z6222 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z304,Z4118,Z7238,Z304⟩,⟨Z1181,(R Z4896 u78 78),Z1181,Z1181⟩,⟨(R u106 Z2183 106),(R (R Z5529 u102 102) u124 124),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3012 57),Z6577,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4390,Z7461,(R Z545 u91 91)⟩,⟨Z1394,Z5034,Z1394,Z1394⟩,⟨Z2430,(R (R Z5722 u103 103) u124 124),Z2430,Z2430⟩,⟨Z3341,Z6809,Z3341,Z3341⟩⟩,⟨⟨Z749,(R Z4663 u124 124),(R Z7628 u46 46),Z749⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5297,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2656,(R Z5861 u124 124),Z2656,Z2656⟩,⟨Z3593,Z6941,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3876,(R Z7124 u46 46),(R u4 Z144 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4811 u78 78) u91 91),Z7821,(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z1999 u47 47),(R (R (R Z5450 u56 56) u91 91) u102 102),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u128 Z2903 128),Z6342,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z347 4),Z4246,(R Z7269 u47 47),(R u4 Z347 4)⟩,⟨(R u96 Z1228 96),(R Z4934 u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2221,Z5559,Z2221,Z2221⟩,⟨Z3076,Z6666,Z3076,Z3076⟩⟩,⟨⟨(R u68 Z583 68),(R Z4490 u102 102),(R Z7480 u47 47),(R u68 Z583 68)⟩,⟨(R Z1471 u13 13),(R Z5052 u56 56),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2472,(R (R Z5751 u103 103) u124 124),Z2472,Z2472⟩,⟨Z3417,Z6843,Z3417,Z3417⟩⟩,⟨⟨(R u96 Z794 96),Z4691,Z7665,(R u96 Z794 96)⟩,⟨(R u1 Z1668 1),(R Z5321 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2691 u56 56),Z5982,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3644,Z6971,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z3991 u78 78) u91 91),Z7152,(R u68 Z164 68)⟩,⟨(R u86 Z1119 86),(R (R Z4847 u78 78) u102 102),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z5480 u91 91),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u121 Z2934 121),Z6426,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4298 u56 56),Z7412,(R u1 Z401 1)⟩,⟨Z1305,(R Z4960 u91 91),Z1305,Z1305⟩,⟨Z2241,(R Z5582 u56 56),Z2241,Z2241⟩,⟨(R Z3183 u46 46),Z6725,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R (R Z4539 u56 56) u103 103),(R Z7535 u46 46),(R (R u77 Z648 77) u78 78)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5216 u91 91),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2498,Z5816,Z2498,Z2498⟩,⟨Z3471,(R Z6871 u47 47),Z3471,Z3471⟩⟩,⟨⟨(R u86 Z897 86),(R Z4714 u56 56),Z7692,(R u86 Z897 86)⟩,⟨Z1782,(R Z5354 u102 102),Z1782,Z1782⟩,⟨(R u53 Z2726 53),Z6058,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3725,(R Z6997 u46 46),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,(R Z7013 u47 47),(R u1 Z5 1)⟩,⟨Z914,(R Z4720 u56 56),(R Z7702 u47 47),Z914⟩,⟨Z1794,(R Z5362 u102 102),Z1794,Z1794⟩,⟨(R u53 Z2735 53),Z6082,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4008 u78 78) u103 103),(R Z7160 u47 47),(R u68 Z169 68)⟩,⟨(R u86 Z1124 86),(R (R Z4853 u78 78) u103 103),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u57 Z2097 57),(R Z5487 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2939 121),Z6450,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4309,Z7421,(R u65 Z422 65)⟩,⟨Z1316,(R Z4968 u103 103),Z1316,Z1316⟩,⟨(R Z2264 u42 42),(R (R (R Z5659 u56 56) u102 102) u103 103),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3209,Z6734,Z3209,Z3209⟩⟩,⟨⟨Z664,(R Z4551 u103 103),(R Z7553 u46 46),Z664⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5223 u102 102),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5826,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,Z6886,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3778,(R Z7050 u47 47),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),(R (R Z4769 u78 78) u91 91),(R Z7750 u46 46),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),Z5398,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,(R Z6158 u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R Z4064 u91 91),Z7219,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1161,(R Z4884 u78 78),Z1161,Z1161⟩,⟨(R u106 Z2171 106),(R (R Z5504 u56 56) u91 91),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2979 121),(R Z6522 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z512,(R (R Z4358 u91 91) u124 124),Z7448,Z512⟩,⟨Z1340,(R (R Z5008 u56 56) u103 103),Z1340,Z1340⟩,⟨(R u77 Z2325 77),(R (R Z5698 u56 56) u102 102),(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6781,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u77 Z733 77),(R Z4638 u124 124),(R Z7593 u46 46),(R u77 Z733 77)⟩,⟨(R Z1578 u32 32),(R Z5267 u103 103),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2609,(R Z5848 u56 56),Z2609,Z2609⟩,⟨Z3575,Z6908,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3858,Z7101,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4798 u78 78),(R (R Z7791 u46 46) u47 47),(R u68 Z1013 68)⟩,⟨(R u53 Z1879 53),(R (R Z5419 u91 91) u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2834 117),Z6302,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z329 u103 103),Z4200,(R Z7245 u47 47),(R Z329 u103 103)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z4901 u78 78) u124 124),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 Z2188 106),(R Z5537 u103 103),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z3037 121),Z6594,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4406 u56 56),Z7466,(R u4 Z555 4)⟩,⟨Z1410,(R Z5039 u124 124),Z1410,Z1410⟩,⟨Z2439,(R Z5731 u103 103),Z2439,Z2439⟩,⟨Z3357,Z6823,Z3357,Z3357⟩⟩,⟨⟨Z762,Z4669,Z7647,Z762⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5303 u56 56),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2662,Z5868,Z2662,Z2662⟩,⟨Z3602,Z6953,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3881,(R Z7133 u46 46),(R u4 Z150 4)⟩,⟨(R u117 Z1069 117),(R Z4819 u78 78),(R Z7834 u47 47),(R u117 Z1069 117)⟩,⟨Z2031,(R (R Z5458 u91 91) u103 103),Z2031,Z2031⟩,⟨(R u57 Z2917 57),Z6366,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4252,(R Z7283 u46 46),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R Z4940 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,(R Z5569 u124 124),Z2226,Z2226⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6690 u46 46) u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4500 u56 56) u102 102),Z7501,(R u68 Z592 68)⟩,⟨(R u77 Z1485 77),(R Z5193 u91 91),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u128 Z2483 128),(R Z5798 u56 56),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3428,(R Z6852 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z845 65),(R Z4697 u124 124),Z7673,(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R Z5328 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2704,Z6006,Z2704,Z2704⟩,⟨Z3680,(R Z6978 u46 46),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3738,(R Z7023 u46 46),(R u1 Z10 1)⟩,⟨Z940,(R Z4727 u124 124),(R Z7719 u46 46),Z940⟩,⟨(R Z1814 u103 103),(R Z5371 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2739 117),Z6110,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4029 u78 78),(R Z7168 u46 46),(R u68 Z173 68)⟩,⟨(R u86 Z1128 86),(R (R Z4857 u78 78) u103 103),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z2105 u42 42),(R (R Z5491 u91 91) u124 124),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u121 Z2943 121),Z6469,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4314 u91 91),Z7428,(R u77 (R u65 Z430 65) 77)⟩,⟨Z1322,(R Z4975 u56 56),Z1322,Z1322⟩,⟨(R u106 Z2269 106),(R (R Z5677 u102 102) u124 124),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6740,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),Z4600,Z7567,(R (R Z675 u13 13) u46 46)⟩,⟨Z1553,Z5230,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5834 u56 56),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3503,Z6891,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,Z7071,(R u65 Z30 65)⟩,⟨(R u4 Z984 4),(R Z4778 u78 78),(R Z7759 u46 46),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),Z5402,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2780 117),Z6190,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z250,Z4101,(R Z7223 u46 46),Z250⟩,⟨Z1172,(R Z4888 u78 78),Z1172,Z1172⟩,⟨(R u106 Z2176 106),(R Z5508 u91 91),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2999,Z6542,Z2999,Z2999⟩⟩,⟨⟨Z518,(R Z4365 u91 91),Z7453,Z518⟩,⟨Z1347,(R Z5025 u56 56),Z1347,Z1347⟩,⟨(R u77 Z2336 77),(R (R Z5704 u56 56) u102 102),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3317,Z6788,Z3317,Z3317⟩⟩,⟨⟨Z740,Z4656,(R Z7602 u47 47),Z740⟩,⟨(R u96 Z1587 96),Z5285,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2634,Z5852,Z2634,Z2634⟩,⟨Z3582,(R Z6914 u47 47),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3862,Z7112,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,(R (R Z4804 u78 78) u91 91),Z7803,Z1023⟩,⟨Z1937,(R (R Z5427 u56 56) u91 91),Z1937,Z1937⟩,⟨(R u117 Z2847 117),Z6318,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z334,Z4225,(R Z7253 u46 46),Z334⟩,⟨(R u96 Z1213 96),(R Z4922 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2210 u47 47),(R Z5541 u103 103),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3066,Z6634,Z3066,Z3066⟩⟩,⟨⟨(R u4 Z563 4),Z4414,(R Z7471 u47 47),(R u4 Z563 4)⟩,⟨(R Z1420 u32 32),(R Z5044 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2448 u103 103),(R Z5737 u103 103),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3376,Z6829,Z3376,Z3376⟩⟩,⟨⟨Z773,Z4676,(R Z7656 u46 46),Z773⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5309 u56 56),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2668,(R Z5872 u124 124),Z2668,Z2668⟩,⟨Z3610,Z6961,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3885,(R Z7141 u46 46),(R u4 Z155 4)⟩,⟨(R u86 Z1108 86),(R (R Z4823 u78 78) u124 124),(R Z7840 u47 47),(R u86 Z1108 86)⟩,⟨Z2041,(R (R Z5463 u91 91) u103 103),Z2041,Z2041⟩,⟨(R u57 Z2922 57),(R Z6390 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4269 u103 103),(R Z7290 u47 47),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),Z4950,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,(R Z5573 u56 56),Z2234,Z2234⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6702 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u77 Z639 77),(R Z4518 u103 103),Z7516,(R u77 Z639 77)⟩,⟨Z1506,(R Z5204 u56 56),Z1506,Z1506⟩,⟨(R u128 Z2490 128),(R Z5804 u124 124),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3458,(R Z6860 u47 47),Z3458,Z3458⟩⟩,⟨⟨Z864,Z4705,(R Z7678 u46 46),Z864⟩,⟨(R Z1736 u42 42),Z5334,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2715,Z6022,Z2715,Z2715⟩,⟨Z3688,Z6985,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R Z7028 u47 47),(R u1 Z16 1)⟩,⟨Z956,(R (R Z4736 u78 78) u91 91),(R Z7724 u47 47),Z956⟩,⟨Z1818,(R Z5387 u124 124),Z1818,Z1818⟩,⟨(R u117 Z2743 117),Z6126,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4037 u78 78) u124 124),Z7193,(R u65 Z202 65)⟩,⟨Z1136,(R (R Z4873 u78 78) u124 124),Z1136,Z1136⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5495 u56 56) u91 91),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2947 57),Z6486,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4338 u91 91),Z7432,(R Z462 u42 42)⟩,⟨Z1329,(R (R Z4991 u102 102) u103 103),Z1329,Z1329⟩,⟨(R u106 Z2279 106),(R Z5686 u102 102),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u128 Z3245 128),(R Z6745 u47 47),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z710,(R Z4610 u124 124),Z7576,Z710⟩,⟨Z1567,Z5234,Z1567,Z1567⟩,⟨Z2581,(R Z5839 u56 56),Z2581,Z2581⟩,⟨Z3546,Z6896,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R Z7079 u47 47),(R u65 Z34 65)⟩,⟨(R u4 Z990 4),(R Z4783 u78 78),(R Z7773 u47 47),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),(R Z5408 u56 56),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6214,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z281,(R Z4108 u56 56),Z7232,Z281⟩,⟨Z1178,(R Z4893 u78 78),Z1178,Z1178⟩,⟨(R u106 Z2180 106),(R Z5526 u102 102),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3003 57),(R Z6554 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z541,(R Z4374 u102 102),(R Z7457 u46 46),Z541⟩,⟨Z1364,Z5031,Z1364,Z1364⟩,⟨(R u106 Z2386 106),(R Z5719 u103 103),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3331,Z6798,Z3331,Z3331⟩⟩,⟨⟨(R u77 Z745 77),(R Z4660 u56 56),(R Z7620 u47 47),(R u77 Z745 77)⟩,⟨Z1595,(R Z5294 u56 56),Z1595,Z1595⟩,⟨Z2644,(R (R Z5857 u56 56) u124 124),Z2644,Z2644⟩,⟨Z3587,Z6936,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3873,Z7119,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4808 u78 78) u91 91),(R Z7815 u47 47),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z1949 u46 46),(R (R Z5445 u91 91) u102 102),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u128 Z2896 128),(R Z6334 u46 46),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4238 u56 56),(R Z7262 u47 47),(R u4 Z341 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z4930,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2216,(R Z5556 u124 124),Z2216,Z2216⟩,⟨(R Z3073 u64 64),Z6654,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4472 u102 102) u103 103),(R Z7476 u47 47),(R u68 Z577 68)⟩,⟨Z1447,Z5049,Z1447,Z1447⟩,⟨(R Z2452 u103 103),(R (R Z5748 u56 56) u103 103),(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3388,(R Z6835 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R Z784 u32 32),(R Z4683 u124 124),Z7662,(R Z784 u32 32)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5313 u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2681,Z5970,Z2681,Z2681⟩,⟨Z3639,Z6966,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3971,Z7146,(R u68 Z161 68)⟩,⟨(R u86 Z1115 86),(R (R Z4842 u78 78) u102 102),(R (R Z7849 u46 46) u47 47),(R u86 Z1115 86)⟩,⟨(R (R Z2077 u102 102) u103 103),(R (R Z5477 u56 56) u91 91),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u121 Z2931 121),Z6410,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z384,Z4288,(R Z7407 u46 46),Z384⟩,⟨Z1299,(R (R Z4955 u91 91) u103 103),Z1299,Z1299⟩,⟨Z2238,Z5579,Z2238,Z2238⟩,⟨(R Z3180 u64 64),Z6719,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u77 Z645 77),(R Z4528 u103 103),Z7525,(R u77 Z645 77)⟩,⟨(R (R Z1524 u22 22) u32 32),(R (R Z5210 u91 91) u102 102),(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨Z2495,(R Z5813 u56 56),Z2495,Z2495⟩,⟨Z3467,(R Z6865 u46 46),Z3467,Z3467⟩⟩,⟨⟨(R Z890 u22 22),(R (R Z4710 u56 56) u124 124),(R Z7685 u47 47),(R Z890 u22 22)⟩,⟨(R u106 Z1752 106),Z5338,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2721 53),Z6046,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3706,Z6992,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,Z7038,(R u65 Z22 65)⟩,⟨(R Z968 u91 91),(R (R Z4747 u56 56) u78 78),Z7735,(R Z968 u91 91)⟩,⟨(R u4 Z1828 4),(R Z5394 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),Z6145,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z4045 u78 78),(R Z7211 u46 46),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1153,(R (R Z4879 u56 56) u78 78),Z1153,Z1153⟩,⟨(R u121 Z2126 121),(R (R Z5499 u56 56) u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2953 57),Z6510,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4347 u91 91),(R Z7440 u46 46),(R u106 Z482 106)⟩,⟨Z1336,(R (R Z4998 u56 56) u102 102),Z1336,Z1336⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5691 u102 102),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6755,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R (R Z728 u13 13) u47 47),Z4629,Z7586,(R (R Z728 u13 13) u47 47)⟩,⟨Z1571,(R Z5263 u103 103),Z1571,Z1571⟩,⟨Z2602,(R Z5844 u124 124),Z2602,Z2602⟩,⟨Z3551,Z6903,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,Z7087,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4793 u78 78),(R Z7783 u46 46),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),(R Z5414 u56 56),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2820 53),(R Z6224 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z306,Z4120,Z7239,Z306⟩,⟨Z1182,(R Z4897 u78 78),Z1182,Z1182⟩,⟨(R u106 Z2184 106),(R Z5530 u102 102),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3013 57),Z6578,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z546,Z4395,Z7462,Z546⟩,⟨Z1398,Z5035,Z1398,Z1398⟩,⟨Z2431,(R Z5723 u103 103),Z2431,Z2431⟩,⟨Z3351,Z6813,Z3351,Z3351⟩⟩,⟨⟨Z756,(R Z4664 u124 124),(R Z7639 u46 46),Z756⟩,⟨(R u96 Z1637 96),(R Z5299 u56 56),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2658,(R (R Z5863 u56 56) u124 124),Z2658,Z2658⟩,⟨Z3594,(R Z6942 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3877,(R Z7125 u47 47),(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),(R (R Z4812 u78 78) u91 91),(R Z7824 u47 47),(R u117 Z1062 117)⟩,⟨(R Z2001 u47 47),(R (R Z5452 u91 91) u102 102),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2904,Z6350,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z351 4),Z4248,(R Z7274 u46 46),(R u4 Z351 4)⟩,⟨Z1235,Z4935,Z1235,Z1235⟩,⟨Z2222,(R Z5562 u56 56),Z2222,Z2222⟩,⟨(R Z3077 u64 64),(R Z6674 u46 46),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4493 u102 102),Z7481,(R u68 Z586 68)⟩,⟨(R Z1472 u13 13),(R Z5053 u56 56),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5752 u103 103),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3422,(R Z6844 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R Z806 u78 78),Z4692,Z7667,(R Z806 u78 78)⟩,⟨(R u1 Z1672 1),(R (R Z5323 u56 56) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2692 u56 56),Z5986,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3649,Z6972,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3992 u78 78) u91 91),Z7153,(R u68 Z165 68)⟩,⟨(R u86 Z1120 86),(R (R Z4848 u78 78) u102 102),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z2081 u103 103),(R Z5481 u91 91),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2935 121),Z6430,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4299 u56 56),Z7414,(R u1 Z402 1)⟩,⟨Z1310,(R (R Z4962 u56 56) u91 91),Z1310,Z1310⟩,⟨Z2242,(R Z5583 u56 56),Z2242,Z2242⟩,⟨(R u128 Z3196 128),Z6726,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R (R Z4540 u56 56) u103 103),(R Z7536 u47 47),(R (R u77 Z649 77) u78 78)⟩,⟨(R u96 Z1530 96),(R (R Z5218 u56 56) u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u128 Z2499 128),(R Z5819 u56 56),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3472,Z6872,Z3472,Z3472⟩⟩,⟨⟨Z899,(R Z4715 u56 56),(R Z7693 u46 46),Z899⟩,⟨Z1787,(R Z5356 u102 102),Z1787,Z1787⟩,⟨(R u53 Z2728 53),Z6062,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3726,(R Z6998 u47 47),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R Z7018 u46 46),(R u1 Z6 1)⟩,⟨Z917,(R Z4722 u124 124),Z7706,Z917⟩,⟨Z1799,(R Z5364 u103 103),Z1799,Z1799⟩,⟨(R u53 Z2736 53),(R Z6086 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4016 u78 78),Z7161,(R u68 Z170 68)⟩,⟨(R u86 Z1125 86),(R (R Z4854 u78 78) u103 103),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u57 Z2099 57),(R Z5488 u91 91),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2940 121),Z6454,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4310,Z7423,(R u77 (R u65 Z424 65) 77)⟩,⟨Z1317,Z4971,Z1317,Z1317⟩,⟨(R Z2266 u42 42),(R (R Z5662 u102 102) u103 103),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3211,Z6736,Z3211,Z3211⟩⟩,⟨⟨Z666,(R Z4552 u103 103),(R Z7554 u47 47),Z666⟩,⟨(R u96 Z1539 96),(R Z5224 u103 103),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5828 u56 56),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3498,Z6887,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,Z7068,(R u65 Z27 65)⟩,⟨(R u4 Z978 4),(R (R Z4772 u78 78) u102 102),(R Z7751 u47 47),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),(R Z5399 u56 56),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2758 53),Z6162,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z228,(R Z4076 u102 102),Z7220,Z228⟩,⟨Z1163,(R (R Z4885 u56 56) u78 78),Z1163,Z1163⟩,⟨(R u106 Z2173 106),(R (R Z5505 u56 56) u91 91),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6526,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z514,(R (R Z4359 u91 91) u124 124),(R Z7449 u46 46),Z514⟩,⟨Z1342,(R (R Z5009 u103 103) u124 124),Z1342,Z1342⟩,⟨(R u77 Z2328 77),(R Z5700 u102 102),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6782,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u77 Z734 77),Z4650,(R Z7594 u47 47),(R u77 Z734 77)⟩,⟨(R u96 Z1581 96),(R Z5281 u56 56),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2611,(R Z5849 u56 56),Z2611,Z2611⟩,⟨Z3577,Z6910,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z88,Z3859,(R Z7104 u47 47),Z88⟩,⟨(R u68 Z1015 68),(R (R Z4799 u78 78) u91 91),Z7797,(R u68 Z1015 68)⟩,⟨(R u53 Z1885 53),(R (R Z5420 u91 91) u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2836 117),Z6306,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4206 u102 102),Z7248,(R Z330 u103 103)⟩,⟨(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R Z4902 u78 78) u124 124),(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,⟨Z2189,(R (R Z5538 u56 56) u103 103),Z2189,Z2189⟩,⟨(R u121 Z3039 121),(R Z6614 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4407 u56 56),Z7468,(R u4 Z557 4)⟩,⟨(R Z1415 u32 32),Z5040,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2440,(R (R Z5734 u56 56) u103 103),Z2440,Z2440⟩,⟨Z3359,Z6824,Z3359,Z3359⟩⟩,⟨⟨Z765,Z4671,(R Z7648 u46 46),Z765⟩,⟨(R u96 Z1644 96),Z5306,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2663,(R (R Z5869 u56 56) u124 124),Z2663,Z2663⟩,⟨Z3603,(R Z6956 u47 47),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3882,(R Z7134 u47 47),(R u4 Z152 4)⟩,⟨(R u86 Z1103 86),(R Z4820 u78 78),Z7835,(R u86 Z1103 86)⟩,⟨Z2032,(R (R (R Z5460 u56 56) u91 91) u103 103),Z2032,Z2032⟩,⟨(R u57 Z2918 57),Z6377,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4253 u91 91),(R Z7284 u47 47),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),Z4945,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,Z5570,Z2230,Z2230⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6692 u46 46) u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z595,(R Z4505 u102 102),(R Z7508 u46 46),Z595⟩,⟨(R u77 Z1487 77),Z5194,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2484,(R Z5799 u124 124),Z2484,Z2484⟩,⟨Z3430,(R Z6853 u47 47),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z849 65),(R Z4699 u124 124),(R Z7674 u46 46),(R u65 Z849 65)⟩,⟨Z1706,(R Z5329 u103 103),Z1706,Z1706⟩,⟨Z2705,Z6010,Z2705,Z2705⟩,⟨Z3683,(R Z6979 u47 47),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R Z7024 u47 47),(R u1 Z12 1)⟩,⟨Z941,(R Z4728 u124 124),(R Z7720 u47 47),Z941⟩,⟨Z1815,(R Z5372 u103 103),Z1815,Z1815⟩,⟨(R u117 Z2740 117),Z6114,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4032 u78 78),Z7189,(R u68 Z174 68)⟩,⟨Z1129,(R (R Z4858 u78 78) u103 103),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5492 u91 91),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2944 121),Z6470,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4316 u91 91),Z7429,(R u77 (R u65 Z431 65) 77)⟩,⟨Z1325,(R Z4976 u124 124),Z1325,Z1325⟩,⟨(R u106 Z2270 106),(R Z5678 u102 102),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6742,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),Z4604,Z7568,(R (R Z676 u13 13) u46 46)⟩,⟨Z1564,(R Z5231 u56 56),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5835 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,Z6892,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,Z7076,(R u65 Z31 65)⟩,⟨(R u4 Z986 4),(R (R Z4780 u56 56) u78 78),(R Z7760 u47 47),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),(R Z5404 u56 56),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6194,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4105 u56 56),(R Z7224 u47 47),(R Z251 u22 22)⟩,⟨Z1174,(R (R Z4890 u56 56) u78 78),Z1174,Z1174⟩,⟨(R u106 Z2177 106),(R (R Z5521 u102 102) u103 103),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3000 57),Z6545,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z526,(R Z4366 u91 91),Z7454,Z526⟩,⟨Z1349,(R Z5026 u124 124),Z1349,Z1349⟩,⟨Z2342,(R (R Z5705 u102 102) u124 124),Z2342,Z2342⟩,⟨Z3319,(R Z6789 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u77 Z742 77),(R Z4657 u56 56),(R Z7609 u47 47),(R u77 Z742 77)⟩,⟨(R u96 Z1588 96),(R Z5288 u56 56),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2635,(R Z5853 u56 56),Z2635,Z2635⟩,⟨Z3583,Z6933,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3863,(R Z7114 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4805 u78 78) u91 91),(R Z7805 u47 47),(R u53 Z1038 53)⟩,⟨(R Z1945 u46 46),(R (R Z5428 u91 91) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2857 u103 103),Z6322,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z335 4),Z4227,(R Z7254 u47 47),(R u4 Z335 4)⟩,⟨(R u96 Z1216 96),Z4923,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2212 u47 47),Z5552,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3067,(R Z6638 u46 46),Z3067,Z3067⟩⟩,⟨⟨(R u4 Z564 4),Z4416,Z7472,(R u4 Z564 4)⟩,⟨(R u96 Z1431 96),Z5045,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2449 u103 103),(R (R Z5739 u56 56) u103 103),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3382,Z6830,Z3382,Z3382⟩⟩,⟨⟨(R Z779 u32 32),(R Z4678 u56 56),(R Z7657 u47 47),(R Z779 u32 32)⟩,⟨(R u96 Z1649 96),(R Z5310 u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2669,Z5954,Z2669,Z2669⟩,⟨Z3613,Z6962,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3886,(R Z7142 u47 47),(R u4 Z157 4)⟩,⟨(R u86 Z1110 86),(R Z4824 u78 78),(R (R Z7843 u46 46) u47 47),(R u86 Z1110 86)⟩,⟨Z2045,(R Z5474 u91 91),Z2045,Z2045⟩,⟨(R u57 Z2928 57),Z6394,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4271 u103 103),Z7399,(R u68 Z373 68)⟩,⟨(R Z1282 u91 91),Z4951,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2235,Z5576,Z2235,Z2235⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6713,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u77 Z640 77),(R Z4520 u103 103),(R Z7518 u46 46),(R u77 Z640 77)⟩,⟨Z1507,Z5206,Z1507,Z1507⟩,⟨Z2491,(R Z5807 u56 56),Z2491,Z2491⟩,⟨Z3462,Z6861,Z3462,Z3462⟩⟩,⟨⟨(R Z885 u22 22),Z4706,(R Z7679 u47 47),(R Z885 u22 22)⟩,⟨(R Z1738 u42 42),Z5335,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2716 u124 124),Z6030,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3690,Z6986,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R (R Z7031 u46 46) u47 47),(R u1 Z18 1)⟩,⟨(R Z964 u91 91),(R (R Z4739 u78 78) u102 102),(R (R Z7727 u46 46) u47 47),(R Z964 u91 91)⟩,⟨(R u4 Z1822 4),Z5388,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),Z6130,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R (R Z4039 u78 78) u124 124),Z7197,(R u77 (R u65 Z206 65) 77)⟩,⟨Z1137,(R Z4874 u78 78),Z1137,Z1137⟩,⟨(R u121 Z2121 121),(R (R Z5496 u91 91) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2948 57),Z6494,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4341 u91 91),Z7434,(R Z464 u42 42)⟩,⟨Z1331,(R Z4993 u102 102),Z1331,Z1331⟩,⟨(R u106 Z2281 106),(R Z5687 u102 102),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u128 Z3246 128),Z6746,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z711,(R Z4612 u124 124),Z7578,Z711⟩,⟨Z1568,(R (R Z5254 u56 56) u102 102),Z1568,Z1568⟩,⟨Z2582,Z5841,Z2582,Z2582⟩,⟨Z3547,(R Z6897 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,Z7080,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4787 u78 78) u102 102),(R Z7778 u46 46),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),Z5411,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2817 53),(R Z6218 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z301,(R Z4112 u124 124),(R Z7234 u46 46),Z301⟩,⟨Z1179,(R (R Z4894 u56 56) u78 78),Z1179,Z1179⟩,⟨(R u106 Z2181 106),(R Z5527 u102 102),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3010 57),(R Z6558 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4379 u103 103),(R Z7458 u47 47),(R Z543 u91 91)⟩,⟨Z1365,(R Z5032 u56 56),Z1365,Z1365⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z5720 u103 103),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3335,Z6801,Z3335,Z3335⟩⟩,⟨⟨(R u77 Z746 77),(R Z4661 u124 124),(R Z7623 u46 46),(R u77 Z746 77)⟩,⟨Z1599,(R Z5295 u124 124),Z1599,Z1599⟩,⟨Z2645,(R Z5858 u56 56),Z2645,Z2645⟩,⟨Z3589,Z6937,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3874,Z7122,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R (R Z4809 u56 56) u78 78) u91 91),Z7818,(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1984,(R (R Z5447 u91 91) u102 102),Z1984,Z1984⟩,⟨(R u128 Z2899 128),(R Z6338 u47 47),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4240 u56 56),Z7265,(R u4 Z345 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z4931,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2217,Z5557,Z2217,Z2217⟩,⟨(R Z3074 u64 64),(R Z6658 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4485 u102 102),Z7477,(R u68 Z580 68)⟩,⟨Z1469,Z5050,Z1469,Z1469⟩,⟨(R Z2453 u103 103),(R (R Z5749 u56 56) u103 103),(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3413,(R Z6836 u47 47),Z3413,Z3413⟩⟩,⟨⟨(R u96 Z790 96),Z4689,(R Z7663 u46 46),(R u96 Z790 96)⟩,⟨(R u96 Z1653 96),(R (R Z5316 u91 91) u103 103),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2689 u56 56),Z5974,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3641,(R Z6967 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3976 u78 78),(R Z7148 u46 46),(R u68 Z162 68)⟩,⟨(R u86 Z1116 86),(R (R (R Z4845 u56 56) u78 78) u102 102),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R Z5478 u91 91) u124 124),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u121 Z2932 121),Z6414,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z387,Z4290,(R Z7408 u47 47),Z387⟩,⟨Z1300,(R Z4958 u91 91),Z1300,Z1300⟩,⟨Z2239,Z5580,Z2239,Z2239⟩,⟨(R (R Z3181 u46 46) u64 64),Z6720,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z4533 u103 103),(R Z7527 u46 46),(R (R u77 Z646 77) u78 78)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R Z5211 u91 91) u103 103),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u128 Z2496 128),(R Z5814 u124 124),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3469,Z6869,Z3469,Z3469⟩⟩,⟨⟨Z892,(R (R Z4712 u56 56) u124 124),Z7688,Z892⟩,⟨(R Z1761 u102 102),Z5339,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2724 53),Z6050,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3719,Z6995,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z7042,(R u65 Z23 65)⟩,⟨(R Z969 u91 91),(R (R Z4748 u78 78) u124 124),(R Z7737 u46 46),(R Z969 u91 91)⟩,⟨(R u4 Z1831 4),Z5395,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2750 117),Z6146,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4047 u78 78),(R Z7212 u47 47),(R u65 Z213 65)⟩,⟨Z1154,(R (R Z4880 u78 78) u124 124),Z1154,Z1154⟩,⟨(R u106 Z2164 106),(R (R Z5500 u91 91) u124 124),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2955 57),Z6514,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4354 u56 56) u91 91),(R Z7441 u47 47),(R Z487 u78 78)⟩,⟨Z1337,(R (R Z4999 u102 102) u124 124),Z1337,Z1337⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),(R Z5692 u102 102),(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6759,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R (R Z729 u13 13) u47 47),(R Z4634 u56 56),Z7588,(R (R Z729 u13 13) u47 47)⟩,⟨Z1572,(R (R Z5264 u56 56) u103 103),Z1572,Z1572⟩,⟨Z2605,Z5845,Z2605,Z2605⟩,⟨Z3566,Z6904,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3837,Z7089,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4795 u56 56) u78 78),(R Z7784 u47 47),(R u68 Z1008 68)⟩,⟨Z1865,(R Z5415 u124 124),Z1865,Z1865⟩,⟨(R u53 Z2821 53),Z6226,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z315,Z4190,Z7242,Z315⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R (R Z4898 u56 56) u78 78) u124 124),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u106 Z2185 106),(R Z5531 u102 102),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z3014 57),(R Z6586 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4396,Z7463,(R u4 Z548 4)⟩,⟨Z1403,Z5036,Z1403,Z1403⟩,⟨Z2433,(R Z5724 u103 103),Z2433,Z2433⟩,⟨Z3352,(R Z6815 u47 47),Z3352,Z3352⟩⟩,⟨⟨Z758,Z4665,Z7641,Z758⟩,⟨(R u96 Z1638 96),(R Z5300 u124 124),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2659,(R Z5864 u56 56),Z2659,Z2659⟩,⟨Z3595,(R Z6943 u47 47),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3878,Z7128,(R u4 Z146 4)⟩,⟨(R u117 Z1064 117),(R (R Z4814 u78 78) u102 102),Z7825,(R u117 Z1064 117)⟩,⟨(R Z2002 u47 47),(R (R Z5453 u91 91) u102 102),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u128 Z2905 128),Z6354,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4249,(R Z7275 u47 47),(R u4 Z352 4)⟩,⟨(R u57 Z1239 57),Z4936,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,Z5566,Z2223,Z2223⟩,⟨(R Z3078 u64 64),(R Z6676 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4496 u102 102),(R (R Z7483 u46 46) u47 47),(R u68 Z587 68)⟩,⟨(R Z1473 u13 13),(R Z5054 u124 124),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5792 u56 56),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3424,(R Z6845 u47 47),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z814 1),(R Z4693 u56 56),(R Z7669 u46 46),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R (R Z5324 u91 91) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2693,Z5990,Z2693,Z2693⟩,⟨Z3651,Z6973,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3996 u78 78),(R Z7154 u46 46),(R u68 Z166 68)⟩,⟨(R u86 Z1121 86),(R (R Z4850 u78 78) u103 103),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2082 u102 102),(R Z5482 u91 91),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z2936 121),(R Z6434 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4304 u124 124),Z7418,(R u65 Z415 65)⟩,⟨Z1311,(R (R Z4963 u91 91) u124 124),Z1311,Z1311⟩,⟨Z2247,(R Z5584 u124 124),Z2247,Z2247⟩,⟨(R u128 Z3197 128),(R Z6727 u46 46),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R Z4542 u103 103) u124 124),Z7540,(R (R u77 Z650 77) u78 78)⟩,⟨(R u86 Z1531 86),(R (R Z5219 u91 91) u124 124),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u128 Z2500 128),(R Z5820 u124 124),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3488,(R (R Z6878 u46 46) u47 47),Z3488,Z3488⟩⟩,⟨⟨(R u86 Z901 86),(R Z4716 u56 56),(R Z7694 u47 47),(R u86 Z901 86)⟩,⟨Z1788,(R (R Z5359 u56 56) u102 102),Z1788,Z1788⟩,⟨(R u53 Z2729 53),Z6066,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3727,Z7001,Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R Z7019 u47 47),(R u1 Z8 1)⟩,⟨Z935,(R Z4724 u124 124),(R Z7714 u46 46),Z935⟩,⟨Z1805,(R (R Z5369 u56 56) u103 103),Z1805,Z1805⟩,⟨(R u117 Z2737 117),Z6094,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4020 u78 78),(R Z7164 u47 47),(R u68 Z171 68)⟩,⟨(R u86 Z1126 86),(R (R (R Z4855 u56 56) u78 78) u103 103),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u57 Z2100 57),(R Z5489 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2941 121),Z6458,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4311,Z7424,(R u65 Z427 65)⟩,⟨Z1319,Z4972,Z1319,Z1319⟩,⟨Z2267,(R Z5674 u102 102),Z2267,Z2267⟩,⟨(R (R Z3232 u47 47) u64 64),Z6737,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z669,Z4594,Z7555,Z669⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5228,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5832 u56 56) u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3500,Z6888,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,Z7069,(R u65 Z28 65)⟩,⟨(R u4 Z980 4),(R (R Z4773 u78 78) u103 103),(R Z7755 u46 46),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),(R Z5400 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2759 53),Z6174,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z243,(R Z4080 u103 103),Z7221,Z243⟩,⟨Z1165,(R (R Z4886 u78 78) u124 124),Z1165,Z1165⟩,⟨(R u106 Z2174 106),(R (R Z5506 u91 91) u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2981 121),Z6534,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z515,(R Z4361 u91 91),(R Z7450 u47 47),Z515⟩,⟨Z1344,(R Z5010 u103 103),Z1344,Z1344⟩,⟨(R u77 Z2330 77),(R (R (R Z5702 u56 56) u102 102) u124 124),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6784,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u77 Z735 77),Z4652,Z7599,(R u77 Z735 77)⟩,⟨(R u96 Z1582 96),(R Z5282 u124 124),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2613,(R Z5850 u124 124),Z2613,Z2613⟩,⟨Z3579,Z6911,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3860,Z7108,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z4801 u78 78) u91 91) u102 102),(R Z7800 u47 47),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),(R Z5424 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2843 117),Z6310,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4212 u103 103),Z7251,(R Z332 u103 103)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z4903 u78 78),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2193,(R (R Z5539 u103 103) u124 124),Z2193,Z2193⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6618 u47 47),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4408 u56 56),Z7469,(R u4 Z560 4)⟩,⟨Z1418,Z5041,Z1418,Z1418⟩,⟨Z2443,(R (R Z5735 u103 103) u124 124),Z2443,Z2443⟩,⟨Z3373,(R Z6825 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z767,Z4672,(R Z7649 u47 47),Z767⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5307 u56 56) u124 124),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2665,(R (R Z5870 u56 56) u124 124),Z2665,Z2665⟩,⟨Z3608,Z6959,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3883,Z7135,(R u4 Z153 4)⟩,⟨(R u86 Z1105 86),(R Z4821 u78 78),(R (R Z7837 u46 46) u47 47),(R u86 Z1105 86)⟩,⟨Z2035,(R (R (R Z5461 u91 91) u103 103) u124 124),Z2035,Z2035⟩,⟨(R u57 Z2920 57),Z6378,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4266 u102 102),(R (R Z7287 u46 46) u47 47),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R Z4948 u56 56),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2232,Z5571,Z2232,Z2232⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6694 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u77 Z637 77),(R Z4508 u102 102),Z7510,(R u77 Z637 77)⟩,⟨Z1495,Z5201,Z1495,Z1495⟩,⟨(R u128 Z2486 128),Z5801,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3452,Z6854,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z851 65),Z4701,(R Z7675 u47 47),(R u65 Z851 65)⟩,⟨Z1712,Z5331,Z1712,Z1712⟩,⟨(R Z2713 u124 124),(R Z6014 u46 46),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3684,Z6982,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,Z7025,(R u1 Z13 1)⟩,⟨Z942,Z4730,Z7721,Z942⟩,⟨(R Z1816 u103 103),Z5382,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2741 117),Z6118,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z175,(R (R Z4034 u56 56) u78 78),Z7190,Z175⟩,⟨Z1134,(R Z4869 u78 78),Z1134,Z1134⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5493 u91 91),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2945 121),(R Z6478 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z440,(R (R Z4327 u91 91) u103 103),(R Z7430 u46 46),Z440⟩,⟨Z1326,Z4977,Z1326,Z1326⟩,⟨(R u106 Z2272 106),(R Z5679 u102 102),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3237 u47 47),Z6743,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R Z4606 u56 56),(R Z7574 u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨Z1565,(R Z5232 u124 124),Z1565,Z1565⟩,⟨Z2560,(R Z5836 u124 124),Z2560,Z2560⟩,⟨Z3540,Z6894,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,Z7077,(R u65 Z32 65)⟩,⟨(R u4 Z987 4),(R (R Z4781 u78 78) u124 124),(R (R Z7763 u46 46) u47 47),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),(R Z5405 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2784 117),Z6206,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u86 Z257 86),(R Z4106 u56 56),Z7225,(R u86 Z257 86)⟩,⟨Z1176,(R (R Z4891 u78 78) u124 124),Z1176,Z1176⟩,⟨(R u106 Z2178 106),(R Z5523 u102 102),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3001 57),Z6546,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z532,(R Z4367 u91 91),Z7455,Z532⟩,⟨Z1358,Z5028,Z1358,Z1358⟩,⟨(R u106 Z2375 106),(R (R Z5706 u102 102) u124 124),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3321,(R Z6790 u47 47),Z3321,Z3321⟩⟩,⟨⟨(R u77 Z743 77),(R Z4658 u56 56),(R Z7615 u47 47),(R u77 Z743 77)⟩,⟨(R u96 Z1589 96),Z5292,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2637,(R Z5854 u124 124),Z2637,Z2637⟩,⟨Z3585,Z6934,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3866,(R Z7115 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z4806 u78 78) u91 91),Z7806,(R u53 Z1041 53)⟩,⟨(R Z1946 u46 46),(R Z5429 u91 91),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u128 Z2890 128),Z6326,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u4 Z339 4),Z4232,Z7259,(R u4 Z339 4)⟩,⟨(R u96 Z1217 96),(R Z4926 u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2214 u47 47),Z5554,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3068,(R Z6642 u47 47),Z3068,Z3068⟩⟩,⟨⟨(R u4 Z566 4),Z4418,Z7474,(R u4 Z566 4)⟩,⟨(R u96 Z1432 96),Z5046,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2450,(R (R Z5743 u56 56) u103 103),Z2450,Z2450⟩,⟨Z3384,Z6831,Z3384,Z3384⟩⟩,⟨⟨Z780,(R Z4681 u124 124),Z7660,Z780⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5311 u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2674,Z5958,Z2674,Z2674⟩,⟨Z3620,Z6964,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3931 u103 103),Z7143,(R u4 Z158 4)⟩,⟨(R u86 Z1113 86),(R Z4825 u78 78),(R Z7844 u46 46),(R u86 Z1113 86)⟩,⟨(R Z2053 u56 56),(R Z5475 u91 91),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2929 57),Z6402,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4272 u103 103),Z7402,(R u68 Z378 68)⟩,⟨Z1288,(R Z4952 u91 91),Z1288,Z1288⟩,⟨Z2236,(R Z5577 u56 56),Z2236,Z2236⟩,⟨Z3158,Z6716,Z3158,Z3158⟩⟩,⟨⟨(R u77 Z641 77),(R Z4522 u103 103),Z7520,(R u77 Z641 77)⟩,⟨Z1510,Z5207,Z1510,Z1510⟩,⟨(R u128 Z2492 128),(R (R Z5811 u56 56) u124 124),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3463,Z6863,Z3463,Z3463⟩⟩,⟨⟨(R Z887 u22 22),Z4707,(R (R Z7682 u46 46) u47 47),(R Z887 u22 22)⟩,⟨(R u106 Z1740 106),(R Z5336 u56 56),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2717 u124 124),Z6034,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3691,(R Z6988 u46 46),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R Z7032 u46 46),(R u65 Z20 65)⟩,⟨Z966,(R (R Z4740 u78 78) u103 103),(R Z7728 u46 46),Z966⟩,⟨(R u4 Z1825 4),Z5389,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),Z6134,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4040 u78 78) u124 124),(R Z7198 u46 46),(R u65 Z207 65)⟩,⟨Z1143,(R Z4875 u78 78),Z1143,Z1143⟩,⟨(R u121 Z2123 121),(R Z5497 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),Z6498,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4344 u91 91),Z7435,(R Z466 u42 42)⟩,⟨Z1334,(R Z4995 u102 102),Z1334,Z1334⟩,⟨(R Z2293 u124 124),(R (R Z5689 u56 56) u102 102),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u128 Z3247 128),Z6752,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z713,Z4616,Z7582,Z713⟩,⟨Z1569,(R Z5256 u102 102),Z1569,Z1569⟩,⟨Z2585,Z5842,Z2585,Z2585⟩,⟨Z3548,(R Z6898 u47 47),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3806,Z7083,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4788 u78 78) u103 103),(R Z7779 u47 47),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),(R (R Z5412 u56 56) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2818 53),(R Z6220 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z302,Z4116,(R Z7235 u47 47),Z302⟩,⟨Z1180,(R (R Z4895 u78 78) u124 124),Z1180,Z1180⟩,⟨(R u106 Z2182 106),(R (R Z5528 u56 56) u102 102),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3011 57),Z6562,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4380 u103 103),Z7459,(R Z544 u91 91)⟩,⟨Z1367,(R Z5033 u124 124),Z1367,Z1367⟩,⟨Z2428,(R (R Z5721 u56 56) u103 103),Z2428,Z2428⟩,⟨Z3337,Z6807,Z3337,Z3337⟩⟩,⟨⟨(R u77 Z747 77),(R Z4662 u124 124),(R (R Z7627 u46 46) u47 47),(R u77 Z747 77)⟩,⟨(R Z1605 u91 91),Z5296,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2649,(R Z5859 u56 56),Z2649,Z2649⟩,⟨Z3591,Z6940,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3875,Z7123,(R u4 Z143 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R (R Z4810 u78 78) u91 91) u124 124),(R Z7820 u47 47),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z1998 u47 47),(R (R Z5448 u91 91) u102 102),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u128 Z2902 128),(R Z6340 u47 47),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4241 u124 124),(R Z7268 u46 46),(R u4 Z346 4)⟩,⟨(R u96 Z1226 96),(R Z4933 u56 56),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2220,Z5558,Z2220,Z2220⟩,⟨(R Z3075 u64 64),(R Z6662 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4488 u102 102),(R Z7479 u46 46),(R u68 Z581 68)⟩,⟨(R Z1470 u13 13),(R (R Z5051 u56 56) u124 124),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2454,(R (R Z5750 u103 103) u124 124),Z2454,Z2454⟩,⟨Z3415,Z6842,Z3415,Z3415⟩⟩,⟨⟨(R u96 Z792 96),Z4690,(R Z7664 u47 47),(R u96 Z792 96)⟩,⟨(R u1 Z1663 1),(R Z5320 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2690,Z5978,Z2690,Z2690⟩,⟨Z3642,(R Z6968 u47 47),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z3989 u78 78) u91 91),(R Z7149 u47 47),(R u68 Z163 68)⟩,⟨(R u86 Z1118 86),(R (R (R Z4846 u78 78) u102 102) u124 124),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z5479 u91 91),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u121 Z2933 121),Z6422,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4293,Z7409,(R u1 Z389 1)⟩,⟨Z1302,(R Z4959 u91 91),Z1302,Z1302⟩,⟨Z2240,(R (R Z5581 u56 56) u124 124),Z2240,Z2240⟩,⟨(R (R Z3182 u46 46) u64 64),Z6722,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R (R Z4538 u56 56) u103 103),Z7533,(R (R u77 Z647 77) u78 78)⟩,⟨(R u96 Z1527 96),(R Z5215 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u128 Z2497 128),(R Z5815 u124 124),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3470,(R Z6870 u46 46),Z3470,Z3470⟩⟩,⟨⟨(R u86 Z895 86),(R Z4713 u56 56),Z7691,(R u86 Z895 86)⟩,⟨Z1765,(R (R Z5352 u102 102) u103 103),Z1765,Z1765⟩,⟨(R u53 Z2725 53),Z6054,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3721,Z6996,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,Z7043,(R u65 Z24 65)⟩,⟨Z970,(R Z4749 u78 78),(R Z7738 u47 47),Z970⟩,⟨(R u4 Z1833 4),Z5396,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),Z6150,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4048 u78 78),Z7216,(R u65 Z214 65)⟩,⟨Z1155,(R Z4882 u78 78),Z1155,Z1155⟩,⟨(R u106 Z2166 106),(R Z5502 u91 91),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2977 121),(R Z6518 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z493,(R (R Z4355 u56 56) u91 91),Z7444,Z493⟩,⟨Z1338,(R Z5000 u102 102),Z1338,Z1338⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R Z5694 u56 56) u102 102),(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z6760 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R (R Z731 u13 13) u47 47),(R Z4635 u56 56),Z7591,(R (R Z731 u13 13) u47 47)⟩,⟨Z1573,(R (R Z5265 u103 103) u124 124),Z1573,Z1573⟩,⟨Z2607,Z5846,Z2607,Z2607⟩,⟨Z3570,Z6905,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3840,Z7097,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4796 u78 78) u124 124),(R Z7787 u46 46),(R u68 Z1010 68)⟩,⟨Z1871,(R Z5416 u124 124),Z1871,Z1871⟩,⟨(R u53 Z2822 53),Z6294,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z321,(R Z4196 u91 91),Z7243,Z321⟩,⟨(R (R (R Z1204 u22 22) u32 32) u56 56),(R (R Z4899 u56 56) u78 78),(R (R (R Z1204 u22 22) u32 32) u56 56),(R (R (R Z1204 u22 22) u32 32) u56 56)⟩,⟨(R u106 Z2186 106),(R Z5533 u103 103),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3015 57),(R Z6588 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4401,(R Z7464 u46 46),(R u4 Z551 4)⟩,⟨Z1404,Z5037,Z1404,Z1404⟩,⟨Z2434,(R (R Z5728 u56 56) u103 103),Z2434,Z2434⟩,⟨Z3353,Z6819,Z3353,Z3353⟩⟩,⟨⟨Z759,Z4667,Z7643,Z759⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5301,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2660,(R Z5865 u56 56),Z2660,Z2660⟩,⟨Z3596,Z6944,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3879,Z7131,(R u4 Z147 4)⟩,⟨(R u117 Z1065 117),(R (R Z4815 u78 78) u103 103),(R (R Z7827 u46 46) u47 47),(R u117 Z1065 117)⟩,⟨(R Z2003 u47 47),(R (R Z5455 u91 91) u103 103),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2908,Z6358,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z353 4),Z4250,(R Z7279 u46 46),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),(R Z4937 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z5567,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6678 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4498 u56 56) u102 102),(R Z7484 u46 46),(R u68 Z589 68)⟩,⟨(R u77 Z1476 77),(R Z5055 u124 124),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5793 u124 124),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3425,Z6846,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z840 65),(R Z4695 u56 56),(R Z7670 u47 47),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z5325 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2698,Z5998,Z2698,Z2698⟩,⟨Z3672,Z6976,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4004 u78 78) u102 102),(R Z7155 u47 47),(R u68 Z167 68)⟩,⟨(R u86 Z1122 86),(R (R Z4851 u78 78) u103 103),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2083,(R (R Z5484 u56 56) u91 91),Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R Z6438 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4306,(R Z7419 u46 46),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1312,(R Z4964 u91 91),Z1312,Z1312⟩,⟨Z2248,(R Z5585 u124 124),Z2248,Z2248⟩,⟨(R u128 Z3198 128),(R Z6728 u47 47),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u77 Z651 77),(R (R Z4544 u103 103) u124 124),Z7541,(R u77 Z651 77)⟩,⟨Z1533,(R Z5220 u91 91),Z1533,Z1533⟩,⟨Z2502,Z5822,Z2502,Z2502⟩,⟨Z3489,(R Z6879 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u86 Z903 86),(R Z4718 u56 56),Z7699,(R u86 Z903 86)⟩,⟨Z1789,(R (R Z5360 u102 102) u124 124),Z1789,Z1789⟩,⟨(R u53 Z2731 53),Z6074,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3729,(R Z7005 u46 46),Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32220 ok32220)
