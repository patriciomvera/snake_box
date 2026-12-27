import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s29018 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 90117) (lf 90117)) (node (lf 10625473221738958618640) (lf 1080966172666970140) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 98531217821732469624815622) (lf 1022431474555158548) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133264657432618) (lf 84672461881366) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646761) (lf 3391869) (lf 1646761) (lf 1646761)) (node (lf 1532075) (lf 9298086841542593069086) (lf 1532075) (lf 1532075)) (node (lf 114912858267791) (lf 124809335242844) (lf 114912858267791) (lf 114912858267791)) (node (lf 1085498367919390896) (lf 103364831199264) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161191059) (lf 98964972601396) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 126455917625396) (lf 12550840499) (lf 12550840499)) (node (lf 9003002017000365523092) (lf 846767998806310924) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 15638143161) (lf 107764488110136) (lf 15638143161) (lf 15638143161))) (node (node (lf 10404224882845128286226) (lf 14362402902) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 138551150198964) (lf 8486466157483194499150) (lf 138551150198964) (lf 138551150198964)) (node (lf 14765654176) (lf 107761669537806) (lf 14765654176) (lf 14765654176)) (lf 3277077))) (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 10773348927599102173188) (lf 963886874261880860) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5436416069) (lf 1022405086678351898) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 104463671476246) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 8925921308) (lf 1155085) (lf 1155085)) (node (lf 15906349221) (lf 9372026940224896368670) (lf 15906349221) (lf 15906349221)) (node (lf 12396716465226405969936) (lf 1022435875957178438) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007267) (lf 101166076067876) (lf 2007267) (lf 2007267))) (node (node (lf 954846693886673028) (lf 116557158711350) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996995733) (lf 14362001462) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415255) (lf 104463000387596) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436586065756268) (lf 14497054808) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 51129237069837) (lf 16912523388) (lf 51129237069837) (lf 51129237069837)) (node (lf 69823216705583) (lf 9371972926716181774420) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229124) (lf 8117243013746342936596) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490079))) (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (node (lf 783718705347707014) (lf 1135033558256893980) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8560262142083443769540) (lf 1130507970812559392) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584210991) (lf 87971265249306) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600770206283894702214) (lf 783713205506916382) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91277957943849737030778894) (lf 7896134300734210031662) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134467) (lf 1859678) (lf 14430134467) (lf 14430134467)) (node (lf 7852564565) (lf 12617826342) (lf 7852564565) (lf 7852564565))) (node (node (lf 7895918115861830975622) (lf 1035930177937129530) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407855654) (lf 9371900854828492554298) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777879) (lf 8117243010447808053262) (lf 1777879) (lf 1777879)) (node (lf 140204511772910) (lf 8560181070686570725444) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 52229017165839) (lf 1135039056419192944) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228325409) (lf 139653412798566) (lf 4228325409) (lf 4228325409)) (node (lf 8781695141208057757862) (lf 720657310548230164) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359023))) (node (node (node (lf 598057) (lf 3375473) (lf 598057) (lf 598057)) (node (lf 11342766245) (lf 837756396002263070) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947084) (lf 1022425978204897318) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040714415) (lf 120956614574106) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715087) (lf 95666437718062) (lf 10805715087) (lf 10805715087)) (node (lf 3288719377) (lf 9371981913024715604014) (lf 3288719377) (lf 3288719377)) (node (lf 119311307530437) (lf 6493929530858903093260) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800631) (lf 104465416306736) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780631) (lf 1080977169192976462) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124557991190806554) (lf 1144030862041055308) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16913244372) (lf 91268994875406) (lf 16913244372) (lf 16913244372)) (node (lf 3293449) (lf 13288325190) (lf 3293449) (lf 3293449))) (node (node (lf 88521357615247) (lf 11677319196) (lf 88521357615247) (lf 88521357615247)) (node (lf 46734412128323) (lf 1022413881966198798) (lf 46734412128323) (lf 46734412128323)) (node (lf 132506789388489) (lf 855765299369590804) (lf 132506789388489) (lf 132506789388489)) (lf 3440955)))) (node (node (node (node (lf 155655) (lf 3359055) (lf 155655) (lf 155655)) (node (lf 1335331) (lf 117653516156956) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 16845537300) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941707) (lf 8117288050842128351254) (lf 1941707) (lf 1941707))) (node (node (lf 1812045835) (lf 3506557) (lf 1812045835) (lf 1812045835)) (node (lf 11745452171) (lf 9371900839435329765406) (lf 11745452171) (lf 11745452171)) (node (lf 936862535504150670) (lf 2056380) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 958563) (lf 107762877497376) (lf 958563) (lf 958563))) (node (node (lf 12013756563) (lf 12080021509) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 9372026952319524274228) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 7674638245168773726220) (lf 52232775720983) (lf 52232775720983)) (node (lf 1108019664322756792) (lf 12348801080) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 102815008776331) (lf 1135024762768031830) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228341791) (lf 138552290541646) (lf 4228341791) (lf 4228341791)) (node (lf 843875) (lf 108861181181966) (lf 843875) (lf 843875)) (lf 3211543))) (node (node (node (lf 1597579) (lf 3178841) (lf 1597579) (lf 1597579)) (node (lf 15369314469) (lf 1144030862041055260) (lf 15369314469) (lf 15369314469)) (node (lf 7047094345) (lf 1022413882771505178) (lf 7047094345) (lf 7047094345)) (node (lf 8389501029) (lf 114359276273686) (lf 8389501029) (lf 8389501029))) (node (node (lf 79174300680324) (lf 116557158711324) (lf 79174300680324) (lf 79174300680324)) (node (lf 1062952877965000844) (lf 927837185984872494) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14027448465) (lf 16845946950) (lf 14027448465) (lf 14027448465)) (node (lf 2023651) (lf 7674737337554715590692) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 1105974) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 15435874358) (lf 134702591025317) (lf 134702591025317)) (node (lf 972895731106496662) (lf 114358605185036) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139104127525053) (lf 15570796648) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129237020685) (lf 17046683655) (lf 51129237020685) (lf 51129237020685)) (node (lf 69823216672799) (lf 126458199326806) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892455) (lf 7010456383720266088468) (lf 1892455) (lf 1892455)) (lf 3277089))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 1035923583015338118) (lf 6862972508620426952734) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167996939) (lf 15235022880) (lf 5167996939) (lf 5167996939)) (node (lf 8523735119) (lf 101165404979226) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 927828393717252126) (lf 1187857) (lf 1187857)) (node (lf 131404458762415) (lf 9371900848231422787630) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132995624981) (lf 5903597691702104670220) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007269) (lf 107763280150566) (lf 2007269) (lf 2007269))) (node (node (lf 1253401) (lf 116557158711372) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 125356808634426) (lf 3825655861) (lf 3825655861)) (node (lf 1777877) (lf 8117261024846317568014) (lf 1777877) (lf 1777877)) (node (lf 1148555360443678910) (lf 118760409858116) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 52228882915351) (lf 783713199668314140) (lf 52228882915351) (lf 52228882915351)) (node (lf 175926021652512) (lf 9371981942711529554020) (lf 175926021652512) (lf 175926021652512)) (node (lf 62129454243941) (lf 846767999343181844) (lf 62129454243941) (lf 62129454243941)) (lf 3375413))) (node (node (node (lf 1253511) (lf 3506545) (lf 1253511) (lf 1253511)) (node (lf 11879653541) (lf 1144001175226859550) (lf 11879653541) (lf 11879653541)) (node (lf 44535523139599) (lf 124807187660848) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488510992432) (lf 90170691190816) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456909) (lf 11677319173) (lf 11879456909) (lf 11879456909)) (node (lf 11879702673) (lf 102266661453876) (lf 11879702673) (lf 11879702673)) (node (lf 117112149942421) (lf 7010456379322219577356) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089207) (lf 108863462883376) (lf 2089207) (lf 2089207))) (node (node (lf 12416393365) (lf 963886877416013908) (lf 12416393365) (lf 12416393365)) (node (lf 103916399648923) (lf 16107044940) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364353055) (lf 792711606051405838) (lf 69825364353055) (lf 69825364353055)) (node (lf 3244301) (lf 120960238452816) (lf 3244301) (lf 3244301))) (node (node (lf 105014166282383) (lf 113254932594716) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377215173) (lf 1022431474152505358) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175145161) (lf 891794096388620308) (lf 16175145161) (lf 16175145161)) (lf 3350935)))) (node (node (node (node (lf 548875) (lf 3178833) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 131948912148508) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 124807187447830) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958091) (lf 91269531746326) (lf 1958091) (lf 1958091))) (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 12684976293) (lf 125354929586206) (lf 12684976293) (lf 12684976293)) (node (lf 1071970524325265550) (lf 15235268670) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974931) (lf 10738188320) (lf 974931) (lf 974931))) (node (node (lf 46732801155093) (lf 1035926879268028468) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 1135009369000722486) (lf 31339638464533) (lf 31339638464533)) (node (lf 65427317907479) (lf 101164465455116) (lf 65427317907479) (lf 65427317907479)) (node (lf 1024123) (lf 972885284268736580) (lf 1024123) (lf 1024123))) (node (node (lf 102265185853578) (lf 15301910628) (lf 102265185853578) (lf 102265185853578)) (node (lf 8523341879) (lf 117661971955796) (lf 8523341879) (lf 8523341879)) (node (lf 1859747) (lf 118756785979406) (lf 1859747) (lf 1859747)) (lf 3326231))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1135024762163740700) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 1130507970409906202) (lf 14564270279) (lf 14564270279)) (node (lf 16980517101) (lf 127553416003606) (lf 16980517101) (lf 16980517101))) (node (node (lf 81605370651179753903570950) (lf 229383) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637904994343) (lf 1144009971319881774) (lf 34637904994343) (lf 34637904994343)) (node (lf 1080978823360086160) (lf 15235416144) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056403) (lf 8117360117232259432486) (lf 2056403) (lf 2056403))) (node (node (lf 84022336846697872777953286) (lf 138547391594550) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424759956) (lf 1144052852273938486) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 9396011020) (lf 1777753) (lf 1777753)) (node (lf 1139548160517701820) (lf 114361960628286) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 18144022454295) (lf 1080989263820882020) (lf 18144022454295) (lf 18144022454295)) (node (lf 140200551866527) (lf 8855464093750886432854) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563297027211302) (lf 84672327663636) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227941))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (node (lf 3825541159) (lf 810734797969588254) (lf 3825541159) (lf 3825541159)) (node (lf 44535388921925) (lf 1022421580024102948) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114734831) (lf 7231979445490303877146) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957263) (lf 10604306462) (lf 5435957263) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 125356003328046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972254741) (lf 846758103201513484) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549845) (lf 990883183795601446) (lf 16980549845) (lf 16980549845))) (node (node (lf 5972893719) (lf 126452763508812) (lf 5972893719) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 139650460008506) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810525) (lf 8117288046444081840142) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 7969930297422576746566) (lf 3416479) (lf 3416479))) (node (node (lf 34636696838159) (lf 927828389891653660) (lf 34636696838159) (lf 34636696838159)) (node (lf 13356277955) (lf 1022401787203895308) (lf 13356277955) (lf 13356277955)) (node (lf 13282160193960214593576) (lf 96766955749396) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3522869))) (node (node (node (lf 1253509) (lf 3473779) (lf 1253509) (lf 1253509)) (node (lf 15637815465) (lf 8855274911780210950174) (lf 15637815465) (lf 15637815465)) (node (lf 52232104501263) (lf 11812167728) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507192074417) (lf 846773497706709024) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027202705) (lf 1035923580733145134) (lf 14027202705) (lf 14027202705)) (node (lf 16174686377) (lf 7896134304032744914996) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771093) (lf 84671790792716) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783959) (lf 990888681353740336) (lf 17114783959) (lf 17114783959))) (node (node (lf 14564139161) (lf 14228185172) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029082) (lf 1144039658134208588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12913288357382309134366) (lf 103363623239694) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3162383) (lf 120960775323736) (lf 3162383) (lf 3162383))) (node (node (lf 105014031999119) (lf 126450682740764) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026937276495052932) (lf 16845488142) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 893027) (lf 990873288190951444) (lf 893027) (lf 893027)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 55528894308389) (lf 1026933971449659420) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899528773) (lf 1022438071759241238) (lf 4899528773) (lf 4899528773)) (node (lf 2056395) (lf 990895282181603350) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 12685025421) (lf 139648580960286) (lf 12685025421) (lf 12685025421)) (node (lf 62127843434569) (lf 124807723860036) (lf 62127843434569) (lf 62127843434569)) (node (lf 679987) (lf 91270471270436) (lf 679987) (lf 679987))) (node (node (lf 83418980840614172431630340) (lf 102263507337270) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363716797751741415444) (lf 13825065014) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 119311441748167) (lf 990895281510514700) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089211) (lf 990900782289879110) (lf 2089211) (lf 2089211))) (node (node (lf 18143888236557) (lf 15436144742) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576148527) (lf 131955623329876) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280612) (lf 127552879132686) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277083))) (node (node (node (lf 303109) (lf 3162463) (lf 303109) (lf 303109)) (node (lf 88859811084653856798556166) (lf 16912449564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 15234973722) (lf 15638012101) (lf 15638012101)) (node (lf 2072813) (lf 7674566195271317061658) (lf 2072813) (lf 2072813))) (node (node (lf 113811198713999) (lf 126450682527751) (lf 113811198713999) (lf 113811198713999)) (node (lf 91276186993368266130636814) (lf 9371783754641110941742) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5839151123) (lf 16846094424) (lf 5839151123) (lf 5839151123)) (node (lf 9224480056518695862450) (lf 8560118003799113007142) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118207768879251) (lf 102263507484730) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638441930791) (lf 113262180548666) (lf 34638441930791) (lf 34638441930791)) (node (lf 1549287205720621080) (lf 5903633721598635327502) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 14093884496544902529086) (lf 120959030493246) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18144022421519) (lf 1135033558861054054) (lf 18144022421519) (lf 18144022421519)) (node (lf 139650796044446) (lf 138553766936676) (lf 139650796044446) (lf 139650796044446)) (node (lf 131407143297191) (lf 7231844334202947633172) (lf 131407143297191) (lf 131407143297191)) (lf 3162407))) (node (node (node (lf 139269) (lf 3309929) (lf 139269) (lf 139269)) (node (lf 7046766629) (lf 7896017198347805163550) (lf 7046766629) (lf 7046766629)) (node (lf 51132458639373) (lf 1022413883576811558) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911055) (lf 882790195668746266) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 810743599364210734) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 139649654702126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632852) (lf 8117234002149041668108) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443416757) (lf 101166881374256) (lf 16443416757) (lf 16443416757))) (node (node (lf 3825475609) (lf 963883579015348302) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 963883575726948428) (lf 1531963) (lf 1531963)) (node (lf 68725718491165) (lf 7305658328797149446158) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178761) (lf 114362497499206) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572614550798358) (lf 1035914782559158300) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14161600707) (lf 124803965763596) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404841) (lf 972880883537870868) (lf 132506789404841) (lf 132506789404841)) (lf 3522871))) (node (node (node (lf 1384593) (lf 3449251) (lf 1384593) (lf 1384593)) (node (lf 3959775267) (lf 1144001175227039774) (lf 3959775267) (lf 3959775267)) (node (lf 100949364644899552838074382) (lf 1044959920468590648) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132506789224625) (lf 101165807632416) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812127763) (lf 1144009971790233646) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 116560312827956) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406084) (lf 7674566187574735667212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577667257) (lf 855787295641944120) (lf 16577667257) (lf 16577667257))) (node (node (lf 32437539397651) (lf 1080980467727859796) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685107381) (lf 8486457150283939741774) (lf 12685107381) (lf 12685107381)) (node (lf 14564335777) (lf 104463134605326) (lf 14564335777) (lf 14564335777)) (node (lf 3326223) (lf 127558113624156) (lf 3326223) (lf 3326223))) (node (node (lf 855771900802154638) (lf 102259682131996) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 47834057990211) (lf 124807187431444) (lf 47834057990211) (lf 47834057990211)) (node (lf 909411) (lf 5903651740395191353366) (lf 909411) (lf 909411)) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 155653) (lf 155653)) (node (lf 10805829785) (lf 1135009369000722460) (lf 10805829785) (lf 10805829785)) (node (lf 98531217821735768226848774) (lf 1022438071625023508) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958125) (lf 6789122477532624715798) (lf 1958125) (lf 1958125))) (node (node (lf 7379454317793767374980) (lf 3416479) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1400971) (lf 116558836432926) (lf 1400971) (lf 1400971)) (node (lf 131405666967695) (lf 1540195) (lf 131405666967695) (lf 131405666967695)) (node (lf 1085498367650955440) (lf 12617777184) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10403111059) (lf 927840488210939956) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 131953475846196) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834291348) (lf 91268860657676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135256306680024) (lf 114361557975096) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10404224882845128286218) (lf 1026938371845161046) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564735) (lf 125358150811726) (lf 1564735) (lf 1564735)) (node (lf 14497218720) (lf 7969885230639977381902) (lf 14497218720) (lf 14497218720)) (lf 3293461))) (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 12148056227) (lf 14227767324) (lf 12148056227) (lf 12148056227)) (node (lf 5973286981) (lf 1130491477735243802) (lf 5973286981) (lf 5973286981)) (node (lf 7584194661) (lf 7674737329858134196246) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887580933094851559428) (lf 8926101532) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 846773498378748044) (lf 9372080983420424912926) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14027448521) (lf 1022438074980466758) (lf 14027448521) (lf 14027448521)) (node (lf 2007251) (lf 990895283121127460) (lf 2007251) (lf 2007251))) (node (node (lf 7822230218758660702340) (lf 117656670355510) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447589) (lf 1035945568885194806) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 107761535320076) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436586065756252) (lf 14765490268) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 18143888187405) (lf 16912539772) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705567) (lf 9371981933915436531796) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003074085041039229092) (lf 82473304375316) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178785))) (node (node (node (lf 1613957) (lf 3342687) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 1144040757645852700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 1022438072430329888) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 91269800181786) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600842263877932630150) (lf 810734803271188510) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155303) (lf 113261375242286) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 2056286) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 7231979452087373643814) (lf 7852564533) (lf 7852564533))) (node (node (lf 963853893275631750) (lf 1080966174076698682) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855638) (lf 117660227125306) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384921) (lf 675618015739559950) (lf 14564384921) (lf 14564384921)) (node (lf 1148555360443678910) (lf 936856480941473860) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 52231030448159) (lf 1144046255673950320) (lf 52231030448159) (lf 52231030448159)) (node (lf 4228259873) (lf 138554572243056) (lf 4228259873) (lf 4228259873)) (node (lf 9076843046387410583718) (lf 87970862596116) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408175))) (node (node (node (lf 79791760605869320014184452) (lf 3408241) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879653543) (lf 963857187447685150) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939107644646129676) (lf 1022435873809694758) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1974385) (lf 10335535130) (lf 1974385) (lf 1974385))) (node (node (lf 11879456911) (lf 927837189676056622) (lf 11879456911) (lf 11879456911)) (node (lf 7583703087) (lf 9372080992216517935150) (lf 7583703087) (lf 7583703087)) (node (lf 119311307530389) (lf 8117243009348296425484) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798679) (lf 107763951239216) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393367) (lf 1135020364721520718) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559987) (lf 14362001484) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825364418639) (lf 7305703364793423233038) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326217) (lf 127556637229126) (lf 3326217) (lf 3326217))) (node (node (lf 105014166282395) (lf 1035923578652311580) (lf 105014166282395) (lf 105014166282395)) (node (lf 55531042086981) (lf 1022418280012775438) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789388457) (lf 104463537258516) (lf 132506789388457) (lf 132506789388457)) (lf 3473723)))) (node (node (node (node (lf 548871) (lf 3440975) (lf 548871) (lf 548871)) (node (lf 2617548835) (lf 622620) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 1022401787874983958) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941675) (lf 720658410059857942) (lf 1941675) (lf 1941675))) (node (node (lf 1812062219) (lf 3539325) (lf 1812062219) (lf 1812062219)) (node (lf 12550758563) (lf 117658348077086) (lf 12550758563) (lf 12550758563)) (node (lf 8781587041621250719886) (lf 124807321206846) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958547) (lf 114359947362336) (lf 958547) (lf 958547))) (node (node (lf 14161240211) (lf 12080685108) (lf 14161240211) (lf 14161240211)) (node (lf 837768498751226002) (lf 954865381221548086) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106488855) (lf 792710506539778060) (lf 48934106488855) (lf 48934106488855)) (node (lf 135255501242552) (lf 127555697705016) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 837756402512576650) (lf 1135024762902249558) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341883) (lf 139651802185806) (lf 8523341883) (lf 8523341883)) (node (lf 1876195) (lf 8117504219226196017166) (lf 1876195) (lf 1876195)) (lf 3227927))) (node (node (node (lf 1335443) (lf 3211609) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 14362001436) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047159881) (lf 1022418280818081818) (lf 7047159881) (lf 7047159881)) (node (lf 7315693645) (lf 990874387702579222) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 117656804573212) (lf 1171471) (lf 1171471)) (node (lf 1062952877562298508) (lf 11677384750) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 132505178595473) (lf 1022435876628267088) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023635) (lf 120957285662756) (lf 2023635) (lf 2023635))) (node (node (lf 47832447000599) (lf 125353251864630) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702591025301) (lf 16107044918) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270019068054) (lf 118756651761676) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1139548161054703836) (lf 882809986878046270) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10478164982626875818004) (lf 17046757502) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 69823216607263) (lf 131955757547606) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731273252903) (lf 7674539170375017906196) (lf 57731273252903) (lf 57731273252903)) (lf 3326241))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 7600842271570151194654) (lf 1384489) (lf 1384489)) (node (lf 13893198019) (lf 16845635616) (lf 13893198019) (lf 13893198019)) (node (lf 8523735087) (lf 855787293628678170) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973581) (lf 963857190736281630) (lf 1140973581) (lf 1140973581)) (node (lf 105015105904783) (lf 117659421818926) (lf 105015105904783) (lf 105015105904783)) (node (lf 46734814781461) (lf 6493893502061884063756) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007253) (lf 891803991993270310) (lf 2007253) (lf 2007253))) (node (node (lf 1677910037) (lf 622597) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813353) (lf 126456320278586) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564368537) (lf 84671925010446) (lf 14564368537) (lf 14564368537)) (node (lf 3162371) (lf 120959433146436) (lf 3162371) (lf 3162371))) (node (node (lf 34636696870927) (lf 810734797835190300) (lf 34636696870927) (lf 34636696870927)) (node (lf 175926021586976) (lf 9372026978707803340900) (lf 175926021586976) (lf 175926021586976)) (node (lf 62129454243913) (lf 91269397528596) (lf 62129454243913) (lf 62129454243913)) (lf 3424565))) (node (node (node (lf 1384583) (lf 3359091) (lf 1384583) (lf 1384583)) (node (lf 12416524453) (lf 7600896314765679738910) (lf 12416524453) (lf 12416524453)) (node (lf 52232238784583) (lf 1022431476434206768) (lf 52232238784583) (lf 52232238784583)) (node (lf 111225344864161882050265136) (lf 6789149504627947126816) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14026940557) (lf 11678031918) (lf 14026940557) (lf 14026940557)) (node (lf 16174686383) (lf 927840484519936052) (lf 16174686383) (lf 16174686383)) (node (lf 121510599237829) (lf 7674539165976971395084) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023655) (lf 936845485825196080) (lf 2023655) (lf 2023655))) (node (node (lf 14563877013) (lf 963886877550231636) (lf 14563877013) (lf 14563877013)) (node (lf 103916399583387) (lf 16912449612) (lf 103916399583387) (lf 103916399583387)) (node (lf 1576312102153994270) (lf 96766553096206) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3260685) (lf 13959413840) (lf 3260685) (lf 3260685))) (node (node (lf 87421577519247) (lf 116553870131228) (lf 87421577519247) (lf 87421577519247)) (node (lf 954873085387358340) (lf 1022438071222370318) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16175145129) (lf 936830092662407188) (lf 16175145129) (lf 16175145129)) (lf 3375425)))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 139646433067036) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489772093574) (lf 1130507970141470742) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958059) (lf 96767089967126) (lf 1958059) (lf 1958059))) (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (node (lf 12685025445) (lf 126454441230366) (lf 12685025445) (lf 12685025445)) (node (lf 1712209) (lf 16845881406) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 127554087092256) (lf 974899) (lf 974899))) (node (node (lf 46732801187861) (lf 1080962875541815348) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716797751741530148) (lf 1144016568389681206) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103367511432038939215151174) (lf 855787292689154060) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040507) (lf 990899682778251332) (lf 1040507) (lf 1040507))) (node (node (lf 102264984453258) (lf 15301927012) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228243487) (lf 8412679184486756958292) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 990869989656068110) (lf 1876069) (lf 1876069)) (lf 3162395))) (node (node (node (lf 1089541) (lf 3178845) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 15301640220) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638012103) (lf 1022438072027676698) (lf 15638012103) (lf 15638012103)) (node (lf 1974509) (lf 846764701210902554) (lf 1974509) (lf 1974509))) (node (node (lf 81605370723245044590043142) (lf 1105948) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 26941189316623) (lf 7600896323561772761134) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 16846028880) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 8560081975002093977638) (lf 1859795) (lf 1859795))) (node (node (lf 84023517438318590189256710) (lf 138547525812278) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002839869819446395028) (lf 12482871354) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691760790363645214744) (lf 127552744914956) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9335178535360133824700) (lf 972881979425620030) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 18144022454287) (lf 1135032459349426276) (lf 18144022454287) (lf 18144022454287)) (node (lf 140200551768223) (lf 9371981935014948159574) (lf 140200551768223) (lf 140200551768223)) (node (lf 131407277777095) (lf 6789122476433113088020) (lf 131407277777095) (lf 131407277777095)) (lf 3260709))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 7046766631) (lf 6862999530218191224862) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140421) (lf 124805576376356) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194319) (lf 7674701303260138422298) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731789) (lf 1035914784774340638) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 126455514972206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132995510293) (lf 7010429357724455305228) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549813) (lf 120957419880486) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214797333) (lf 131950321729612) (lf 2214797333) (lf 2214797333)) (node (lf 12416622761) (lf 9298194943326812946490) (lf 12416622761) (lf 12416622761)) (node (lf 68725718556749) (lf 720654012013346830) (lf 68725718556749) (lf 68725718556749)) (node (lf 3514795) (lf 8117504250012521594950) (lf 3514795) (lf 3514795))) (node (node (lf 52228882882575) (lf 963857187447488540) (lf 52228882882575) (lf 52228882882575)) (node (lf 13624713411) (lf 1022405085738827788) (lf 13624713411) (lf 13624713411)) (node (lf 15638257893) (lf 101165002326036) (lf 15638257893) (lf 15638257893)) (lf 3408183))) (node (node (node (lf 1384581) (lf 3506547) (lf 1384581) (lf 1384581)) (node (lf 15637881001) (lf 9371783745845017919518) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644900102929465414) (lf 16845766704) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507191877809) (lf 7674638256163890004000) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 1080959577006932014) (lf 1204243) (lf 1204243)) (node (lf 16174686353) (lf 113261777895476) (lf 16174686353) (lf 16174686353)) (node (lf 121510330671253) (lf 6493974566855176880140) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 120958090969136) (lf 16577781975) (lf 16577781975))) (node (node (lf 7969822190145161576596) (lf 1026937272199315540) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150619963546) (lf 7896161339924160348238) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832836817) (lf 12617629710) (lf 14832836817) (lf 14832836817)) (node (lf 3211535) (lf 14496284760) (lf 3211535) (lf 3211535))) (node (node (lf 720663361889681550) (lf 131948911968284) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1026937276696404100) (lf 1022401787740766228) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1007725) (lf 120956211920916) (lf 1007725) (lf 1007725)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 10773132748219717271556) (lf 1080977167783411740) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5436416071) (lf 124804636852246) (lf 5436416071) (lf 5436416071)) (node (lf 2056363) (lf 103364160110614) (lf 2056363) (lf 2056363))) (node (node (lf 11476885643) (lf 98964972404743) (lf 11476885643) (lf 11476885643)) (node (lf 15906349233) (lf 8855464062964560855070) (lf 15906349233) (lf 15906349233)) (node (lf 62127843434513) (lf 15235317828) (lf 62127843434513) (lf 62127843434513)) (node (lf 111830139851395718072385586) (lf 8117360116132747804708) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83418980840616371656237060) (lf 8926101558) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916265447603) (lf 1035941170838618166) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748119) (lf 103363489021964) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056379) (lf 13289095238) (lf 2056379) (lf 2056379))) (node (node (lf 51129505521691) (lf 16107044869) (lf 51129505521691) (lf 51129505521691)) (node (lf 34638576148511) (lf 138552693194836) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678076771388835266596) (lf 5903633724897170210836) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440925))) (node (node (node (lf 565253) (lf 3211615) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 17046683676) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564335817) (lf 16845586458) (lf 14564335817) (lf 14564335817)) (node (lf 7584211047) (lf 7969714100451206758426) (lf 7584211047) (lf 7584211047))) (node (node (lf 113811198697611) (lf 126452897726492) (lf 113811198697611) (lf 113811198697611)) (node (lf 91277957943850287122169894) (lf 11677564974) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430150867) (lf 124809334472796) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 101166210285606) (lf 8389566565) (lf 8389566565))) (node (node (lf 118208171548823) (lf 954865384510095418) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638441930775) (lf 7896161328929044070458) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384981) (lf 6124994650483552600078) (lf 14564384981) (lf 14564384981)) (node (lf 14093884496544902398014) (lf 12751454270) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 34636831121431) (lf 1135033558995271782) (lf 34636831121431) (lf 34636831121431)) (node (lf 1144019321196232862) (lf 139653278580836) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 135805189808295) (lf 7674566191972782178324) (lf 135805189808295) (lf 135805189808295)) (lf 3227943))) (node (node (node (lf 204817) (lf 3359083) (lf 204817) (lf 204817)) (node (lf 3825606697) (lf 98966650126366) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939109294114947140) (lf 124807187578918) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911023) (lf 114359544709146) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436088337) (lf 95666437537838) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 9371972905825460846638) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974708232082422267924) (lf 666609716973174796) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 990895283926433840) (lf 2023543) (lf 2023543))) (node (node (lf 5972959257) (lf 13825064965) (lf 5972959257) (lf 5972959257)) (node (lf 11585104751532957909034) (lf 13825065036) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1567303803253391388) (lf 7674593210272011567118) (lf 1567303803253391388) (lf 1567303803253391388)) (node (lf 3211529) (lf 972886377472131142) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614550798350) (lf 1134993975837704220) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14161633475) (lf 15234859020) (lf 14161633475) (lf 14161633475)) (node (lf 15638257865) (lf 990895282047385620) (lf 15638257865) (lf 15638257865)) (lf 3309881))) (node (node (node (lf 1646737) (lf 3187075) (lf 1646737) (lf 1646737)) (node (lf 3959775243) (lf 7896134291938117009438) (lf 3959775243) (lf 3959775243)) (node (lf 114912858300615) (lf 15235219512) (lf 114912858300615) (lf 114912858300615)) (node (lf 1085498367919587536) (lf 882808891795603488) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10134659219) (lf 1144009971924451374) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 117659824472116) (lf 3959873587) (lf 3959873587)) (node (lf 8117540287063797563540) (lf 720652912501719052) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443580633) (lf 12617973816) (lf 16443580633) (lf 16443580633))) (node (node (lf 32437539397643) (lf 1135023663256404052) (lf 32437539397643) (lf 32437539397643)) (node (lf 139100906021045) (lf 9371900865823608832078) (lf 139100906021045) (lf 139100906021045)) (node (lf 14765719760) (lf 7305793436785970806798) (lf 14765719760) (lf 14765719760)) (node (lf 3178773) (lf 15570108510) (lf 3178773) (lf 3178773))) (node (node (lf 855771350710796430) (lf 927843783054671900) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 56630687948871) (lf 1022421578950361108) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 846761402407534614) (lf 909355) (lf 909355)) (lf 3162439))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 548869) (lf 548869)) (node (lf 10805829777) (lf 1144016568389681180) (lf 10805829777) (lf 10805829777)) (node (lf 118211393167559) (lf 124804502634516) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941731) (lf 846764700942467094) (lf 1941731) (lf 1941731))) (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 11745452195) (lf 8855392005370522796062) (lf 11745452195) (lf 11745452195)) (node (lf 113813078204559) (lf 1859772) (lf 113813078204559) (lf 113813078204559)) (node (lf 1085497268139327664) (lf 8117423164328507850784) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12013723795) (lf 954862085975212084) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 138550545711156) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 846773496364531724) (lf 1761367) (lf 1761367)) (node (lf 135256306679992) (lf 990893079400251448) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10404224882845061103626) (lf 1035945570965700694) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4228341815) (lf 126457662455886) (lf 4228341815) (lf 4228341815)) (node (lf 120960776274080) (lf 8117459183229922230286) (lf 120960776274080) (lf 120960776274080)) (lf 3326229))) (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 15369281699) (lf 1026937269984591900) (lf 15369281699) (lf 15369281699)) (node (lf 7047028805) (lf 1022407285701640218) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 891795195900248086) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000833945388945089052676) (lf 9060319260) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062952877965000868) (lf 98967723868206) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 132505178595529) (lf 124807858077766) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007219) (lf 103365099634724) (lf 2007219) (lf 2007219))) (node (node (lf 954862087049461892) (lf 1089590) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916265447573) (lf 1144031961552699446) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 7674737324360576057356) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436586065690716) (lf 127555966140510) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 51129505521685) (lf 17046683653) (lf 51129505521685) (lf 51129505521685)) (node (lf 34638307647519) (lf 9372026969911710318676) (lf 34638307647519) (lf 34638307647519)) (node (lf 9003056068993060733092) (lf 5903651739295679725588) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211553))) (node (node (node (lf 122887) (lf 3514795) (lf 122887) (lf 122887)) (node (lf 1035920284480454790) (lf 1144046255204073500) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302231115) (lf 124805307940896) (lf 5302231115) (lf 5302231115)) (node (lf 7449927759) (lf 96767358402586) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842271574581174406) (lf 86870344515614) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131403519221927) (lf 9371873826633658515502) (lf 131403519221927) (lf 131403519221927)) (node (lf 963886882651390098) (lf 15571116136) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7852433461) (lf 8117423167627042734118) (lf 7852433461) (lf 7852433461))) (node (node (lf 963857191877664902) (lf 1135009369605242938) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93696104730988573316399126) (lf 8855401027962940342330) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384921) (lf 82472901722126) (lf 14564384921) (lf 14564384921)) (node (lf 140204511772862) (lf 8560226106682844512324) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 17044242358287) (lf 1144052852743716988) (lf 17044242358287) (lf 17044242358287)) (node (lf 3825606689) (lf 139654083887216) (lf 3825606689) (lf 3825606689)) (node (lf 9076870067985174806694) (lf 7231862348601457147924) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440943))) (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 12416524455) (lf 10603642910) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114897932) (lf 15235072038) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129454063665) (lf 127553684439066) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940559) (lf 954858787440328750) (lf 14026940559) (lf 14026940559)) (node (lf 7583703057) (lf 12080037940) (lf 7583703057) (lf 7583703057)) (node (lf 121510330785989) (lf 82472767504396) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986798647) (lf 7674737344151785357360) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877015) (lf 1135020364855738446) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559979) (lf 15301640268) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232641437727) (lf 7674638246268285353998) (lf 52232641437727) (lf 52232641437727)) (node (lf 3178765) (lf 972891875030270032) (lf 3178765) (lf 3178765))) (node (node (lf 88521357582479) (lf 12080021532) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926090784102505085681668) (lf 124807187382286) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241481) (lf 8117450179329202356244) (lf 15638241481) (lf 15638241481)) (lf 3506491)))) (node (node (node (node (lf 155659) (lf 3457359) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 125351037075484) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 1130488178931875862) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958115) (lf 87970996813846) (lf 1958115) (lf 1958115))) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 12550758539) (lf 8855401012569777553438) (lf 12550758539) (lf 12550758539)) (node (lf 1071971074416656526) (lf 138001460740158) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 958515) (lf 990879885260718112) (lf 958515) (lf 958515))) (node (node (lf 7748434236364146507923) (lf 1026919680013271092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 963872580610506806) (lf 1482805) (lf 1482805)) (node (lf 52232641470487) (lf 96766418878476) (lf 52232641470487) (lf 52232641470487)) (node (lf 134155989614776) (lf 990896384243367998) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 86871821664394) (lf 1144031962157006934) (lf 86871821664394) (lf 86871821664394)) (node (lf 4228309039) (lf 9371981930616901648462) (lf 4228309039) (lf 4228309039)) (node (lf 1892579) (lf 114358739402766) (lf 1892579) (lf 1892579)) (lf 3277079))) (node (node (node (lf 1597587) (lf 3227993) (lf 1597587) (lf 1597587)) (node (lf 15369412773) (lf 1026938369496236060) (lf 15369412773) (lf 15369412773)) (node (lf 13490512069) (lf 124807187480602) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 120956346138646) (lf 8389501005) (lf 8389501005))) (node (node (lf 43433863667727) (lf 229381) (lf 43433863667727) (lf 43433863667727)) (node (lf 1062952877964951692) (lf 1035923578652377134) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 16174948553) (lf 1022438075651555408) (lf 16174948553) (lf 16174948553)) (node (lf 2023603) (lf 11006623780) (lf 2023603) (lf 2023603))) (node (node (lf 30238650327059) (lf 126452763508790) (lf 30238650327059) (lf 30238650327059)) (node (lf 6936804533563976614036) (lf 16912449590) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 990868890144440332) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1139548161054703804) (lf 891817186132803646) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10478164982626875768844) (lf 1035953267547095140) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 105015911243935) (lf 138552827412566) (lf 105015911243935) (lf 105015911243935)) (node (lf 108203214782563847118798918) (lf 8117261028144852451348) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178789))) (node (node (node (lf 1171591) (lf 3506533) (lf 1171591) (lf 1171591)) (node (lf 2751782949) (lf 95668115193886) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 1022408385884373028) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 103364428546074) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731791) (lf 10603446277) (lf 2214731791) (lf 2214731791)) (node (lf 105015105872015) (lf 8855401021365870575662) (lf 105015105872015) (lf 105015105872015)) (node (lf 51133264076869) (lf 7674485122781442850828) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007221) (lf 108862791794726) (lf 2007221) (lf 2007221))) (node (node (lf 2214797335) (lf 1089612) (lf 2214797335) (lf 2214797335)) (node (lf 3825655849) (lf 131953878499386) (lf 3825655849) (lf 3825655849)) (node (lf 1777865) (lf 6493974567954688507918) (lf 1777865) (lf 1777865)) (node (lf 3195139) (lf 13154107460) (lf 3195139) (lf 3195139))) (node (node (lf 52228882915343) (lf 86865042718748) (lf 52228882915343) (lf 52228882915343)) (node (lf 1597507) (lf 9372081023002843512934) (lf 1597507) (lf 1597507)) (node (lf 62129454243881) (lf 846773496901402644) (lf 62129454243881) (lf 62129454243881)) (lf 3473717))) (node (node (node (lf 1646727) (lf 3391859) (lf 1646727) (lf 1646727)) (node (lf 15637749925) (lf 7822257243650597011486) (lf 15637749925) (lf 15637749925)) (node (lf 44535523106831) (lf 11811971120) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510795824) (lf 846768000148488224) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879587985) (lf 11678048302) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849705) (lf 12080218164) (lf 132503030849705) (lf 132503030849705)) (node (lf 121510599237781) (lf 8117261023746805940236) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023639) (lf 114361021104176) (lf 2023639) (lf 2023639))) (node (node (lf 12416458905) (lf 14227767301) (lf 12416458905) (lf 12416458905)) (node (lf 105015911276699) (lf 17046683724) (lf 105015911276699) (lf 105015911276699)) (node (lf 1576329145188270110) (lf 101164599672846) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 3293453) (lf 127557308317776) (lf 3293453) (lf 3293453))) (node (node (lf 105014032031895) (lf 117653515976732) (lf 105014032031895) (lf 105014032031895)) (node (lf 1026930679425286276) (lf 124804099981326) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8855486620552901755048) (lf 114359142055956) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408193)))) (node (node (node (node (lf 548883) (lf 3244369) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 963883575726948380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 1022425977131155478) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859787) (lf 101165136543766) (lf 1859787) (lf 1859787))) (node (node (lf 10403045515) (lf 3473791) (lf 10403045515) (lf 10403045515)) (node (lf 11879620749) (lf 131951999451166) (lf 11879620749) (lf 11879620749)) (node (lf 62127843434573) (lf 1022425980218163268) (lf 62127843434573) (lf 62127843434573)) (node (lf 811091) (lf 6789149506826970382372) (lf 811091) (lf 811091))) (node (node (lf 83417800140907063963435012) (lf 1135006071070359604) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363716797751741530132) (lf 622646) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103367511432038939215151126) (lf 882808890453426188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007675) (lf 107764756758596) (lf 1007675) (lf 1007675))) (node (node (lf 837756402512576650) (lf 15435874309) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341871) (lf 125358553464916) (lf 8523341871) (lf 8523341871)) (node (lf 57731139018789) (lf 120955809267726) (lf 57731139018789) (lf 57731139018789)) (lf 3195163))) (node (node (node (lf 106501) (lf 3244381) (lf 106501) (lf 106501)) (node (lf 56628540203047) (lf 15435874332) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 124804905287706) (lf 14027399365) (lf 14027399365)) (node (lf 16980484325) (lf 7010483408616565243930) (lf 16980484325) (lf 16980484325))) (node (node (lf 81605370723245044522893318) (lf 125353251864604) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 34637904994319) (lf 102266258800686) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839167571) (lf 124809066037336) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 96768163708966) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546404981246148614) (lf 139646903238710) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 1026922976333365306) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691760790363645214744) (lf 666610816484802574) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089087) (lf 118760007204926) (lf 2089087) (lf 2089087))) (node (node (lf 34636831121435) (lf 1144039658604183652) (lf 34636831121435) (lf 34636831121435)) (node (lf 105015844126878) (lf 126459138850916) (lf 105015844126878) (lf 105015844126878)) (node (lf 131407277777063) (lf 846764700808249364) (lf 131407277777063) (lf 131407277777063)) (lf 3309861))) (node (node (node (lf 204807) (lf 3539303) (lf 204807) (lf 204807)) (node (lf 3288670245) (lf 810734799445983262) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 15235055652) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 104463939911706) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473613) (lf 1080950781048127518) (lf 3288473613) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 131953073193006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726248130400632900) (lf 7231790286609372577804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 8117396151526836600880) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825410069) (lf 138547391594572) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 9372026955618059157562) (lf 12416622745) (lf 12416622745)) (node (lf 51132995575837) (lf 87970459942926) (lf 51132995575837) (lf 51132995575837)) (node (lf 3547567) (lf 936857580453101638) (lf 3547567) (lf 3547567))) (node (node (lf 52231030431767) (lf 10603446300) (lf 52231030431767) (lf 52231030431767)) (node (lf 14161584323) (lf 124807187365900) (lf 14161584323) (lf 14161584323)) (node (lf 128108608659625) (lf 855787293226024980) (lf 128108608659625) (lf 128108608659625)) (lf 3424567))) (node (node (node (lf 1646725) (lf 3539315) (lf 1646725) (lf 1646725)) (node (lf 1400875) (lf 10603823134) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 124807187726392) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057856721) (lf 96767761055776) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1543675923) (lf 1135002772535476270) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026295952) (lf 8412643138097551884340) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 134705007206549) (lf 846764700271378444) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577798361) (lf 11811930160) (lf 16577798361) (lf 16577798361))) (node (node (lf 1269787) (lf 1026937269984591879) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 116562057658446) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832836769) (lf 8117423154432903200782) (lf 14832836769) (lf 14832836769)) (node (lf 3244303) (lf 1044956066809102428) (lf 3244303) (lf 3244303))) (node (node (lf 855771900802187414) (lf 138546787041308) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1630279) (lf 1022405086275698708) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 9932881940) (lf 893003) (lf 893003)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 10773348921001831055364) (lf 1135020364117164060) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973286983) (lf 137998776385558) (lf 5973286983) (lf 5973286983)) (node (lf 1663147) (lf 12617695254) (lf 1663147) (lf 1663147))) (node (node (lf 13624369291) (lf 95666437472284) (lf 13624369291) (lf 13624369291)) (node (lf 15906250893) (lf 9371972897029367824414) (lf 15906250893) (lf 15906250893)) (node (lf 12396576851988690042896) (lf 16845930564) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023669) (lf 96768029491236) (lf 2023669) (lf 2023669))) (node (node (lf 117110136316053) (lf 113258623778870) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740197) (lf 14227767350) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 12617613324) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 13960183888) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 16107217008) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 139652204838996) (lf 69823216705591) (lf 69823216705591)) (node (lf 130307766132933) (lf 6789077440436839301140) (lf 130307766132933) (lf 130307766132933)) (lf 3490077))) (node (node (node (lf 1155205) (lf 3244383) (lf 1155205) (lf 1155205)) (node (lf 127005338443943) (lf 1144039658134208540) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638077641) (lf 1022418281220735008) (lf 15638077641) (lf 15638077641)) (node (lf 8523751535) (lf 8117288053041151606810) (lf 8523751535) (lf 8523751535))) (node (node (lf 113811198828687) (lf 131950321729564) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122169870) (lf 1144009971320061998) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916739) (lf 15235514460) (lf 14295916739) (lf 14295916739)) (node (lf 8389566549) (lf 855787294433984550) (lf 8389566549) (lf 8389566549))) (node (node (lf 118208171532435) (lf 12482723845) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772698647) (lf 116560715481146) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384981) (lf 846759202847375374) (lf 14564384981) (lf 14564384981)) (node (lf 14093884496544365527102) (lf 7674737355146901635140) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 52229017165847) (lf 1144040758115811430) (lf 52229017165847) (lf 52229017165847)) (node (lf 139650795946142) (lf 131956831289446) (lf 139650795946142) (lf 139650795946142)) (node (lf 9076870068535266394310) (lf 7969714097152671875092) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260711))) (node (node (node (lf 598033) (lf 3457387) (lf 598033) (lf 598033)) (node (lf 7046832169) (lf 9297969747952281223198) (lf 7046832169) (lf 7046832169)) (node (lf 100344237589254090412032012) (lf 1130507971215212582) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718415) (lf 118757591285786) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219409) (lf 95666571755566) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 8855473078959908634670) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 81373255860236) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800679) (lf 12617908272) (lf 8523800679) (lf 8523800679))) (node (node (lf 5973155865) (lf 13825515598) (lf 5973155865) (lf 5973155865)) (node (lf 11585104751532957909018) (lf 963886874261880908) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1567320846287667228) (lf 8117315068041846112270) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3227913) (lf 990900775981645894) (lf 3227913) (lf 3227913))) (node (node (lf 86441664369572614550765582) (lf 1144001175226662940) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8338874188302428700867) (lf 16845471756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257833) (lf 12617678868) (lf 15638257833) (lf 15638257833)) (lf 3359035))) (node (node (node (lf 1384601) (lf 3219847) (lf 1384601) (lf 1384601)) (node (lf 1433771) (lf 113260301500446) (lf 1433771) (lf 1433771)) (node (lf 114912858300559) (lf 16845832248) (lf 114912858300559) (lf 114912858300559)) (node (lf 1085498367919587504) (lf 972880884343177248) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403094675) (lf 98964972421172) (lf 10403094675) (lf 10403094675)) (node (lf 3959840803) (lf 8855401024664405458996) (lf 3959840803) (lf 3959840803)) (node (lf 9003002018649834406036) (lf 87970325725196) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443580601) (lf 104465953177656) (lf 16443580601) (lf 16443580601))) (node (node (lf 85231410240267290920763402) (lf 1144030862511161428) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16980091067) (lf 117661569302606) (lf 16980091067) (lf 16980091067)) (node (lf 120960776274080) (lf 7674728318260832927758) (lf 120960776274080) (lf 120960776274080)) (lf 3195157)) (node (node (lf 1318945) (lf 963872580610506780) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 1022424877485293588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811051) (lf 7231817313704694988822) (lf 811051) (lf 811051)) (lf 3227975))))) (node (node (node (node (node (lf 90119) (lf 3490125) (lf 90119) (lf 90119)) (node (lf 88521290481808) (lf 113254932774940) (lf 88521290481808) (lf 88521290481808)) (node (lf 127007486189767) (lf 15234924564) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056429) (lf 7969714098252183502870) (lf 2056429) (lf 2056429))) (node (node (lf 1006739467) (lf 3473789) (lf 1006739467) (lf 1006739467)) (node (lf 12550791339) (lf 9298113863140357341214) (lf 12550791339) (lf 12550791339)) (node (lf 1071971074416656582) (lf 1540219) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 974965) (lf 104464342564896) (lf 974965) (lf 974965))) (node (node (lf 14161207443) (lf 954862082686615559) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 139650057355316) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 7305703363693911605260) (lf 52232775721031) (lf 52232775721031)) (node (lf 135256306548920) (lf 120958627840056) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 102815008776339) (lf 1080981567239487574) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341807) (lf 131955220676686) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 891790797853736974) (lf 827491) (lf 827491)) (lf 3162391))) (node (node (node (lf 1335435) (lf 3473751) (lf 1335435) (lf 1335435)) (node (lf 12148088997) (lf 1135023662652096540) (lf 12148088997) (lf 12148088997)) (node (lf 5973352521) (lf 1022408385213284378) (lf 5973352521) (lf 5973352521)) (node (lf 7584194637) (lf 936831192174034966) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887797112474236461060) (lf 113258757996572) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1062946280492531852) (lf 837765192095285294) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 16174948559) (lf 15235334214) (lf 16174948559) (lf 16174948559)) (node (lf 2056439) (lf 12617809956) (lf 2056439) (lf 2056439))) (node (node (lf 954862087250813060) (lf 442375) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973625493) (lf 15301640246) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068102) (lf 936825694615896076) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14020088513050675347548) (lf 1540190) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 51129505521677) (lf 17046741118) (lf 51129505521677) (lf 51129505521677)) (node (lf 69823216672815) (lf 125358687682646) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074083391570215076) (lf 846761402273316884) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244321))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (node (lf 1035923583082487942) (lf 1144052852273938460) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5167996995) (lf 137999447474208) (lf 5167996995) (lf 5167996995)) (node (lf 7449927727) (lf 8117396139432208695322) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842271574514024582) (lf 86870478913566) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015240155279) (lf 116559910174766) (lf 105015240155279) (lf 105015240155279)) (node (lf 1744981) (lf 16846225512) (lf 1744981) (lf 1744981)) (node (lf 2072821) (lf 104464745218086) (lf 2072821) (lf 2072821))) (node (node (lf 963857191810515078) (lf 1144016568860000314) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1515577) (lf 9371909862027747311674) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 5903651735997144842254) (lf 14564368585) (lf 14564368585)) (node (lf 140204511707326) (lf 114362363281476) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 34636696870935) (lf 1144052852877934716) (lf 34636696870935) (lf 34636696870935)) (node (lf 175926021652528) (lf 139654889193596) (lf 175926021652528) (lf 175926021652528)) (node (lf 1908841) (lf 90169885884436) (lf 1908841) (lf 1908841)) (lf 3457327))) (node (node (node (lf 1187975) (lf 3482023) (lf 1187975) (lf 1187975)) (node (lf 15637749927) (lf 1035914782559354910) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 16845684774) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992464) (lf 8117306070738196004896) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715085) (lf 963865986829303854) (lf 10805715085) (lf 10805715085)) (node (lf 11879702697) (lf 7896044232040197341236) (lf 11879702697) (lf 11879702697)) (node (lf 121510330785941) (lf 846761401736445964) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986667575) (lf 891809489551409200) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780629) (lf 1144027564110495822) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559963) (lf 15435874380) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418591) (lf 8117360104038119899150) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195149) (lf 990906273539784784) (lf 3195149) (lf 3195149))) (node (node (lf 105014166282391) (lf 102258474139676) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926681115941660810297348) (lf 1130507969604599822) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241449) (lf 107762072190996) (lf 15638241449) (lf 15638241449)) (lf 3522875)))) (node (node (node (node (lf 286731) (lf 3490127) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 126450682920988) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 1022408384944848918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056431) (lf 7305658333195195957270) (lf 2056431) (lf 2056431))) (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 11879669925) (lf 9371909846634584522782) (lf 11879669925) (lf 11879669925)) (node (lf 1071971074416623758) (lf 1044959920871243838) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 974947) (lf 120957017227296) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 1026919677798285319) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 12482723894) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641372183) (lf 7231952416195958210572) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056315) (lf 12752224318) (lf 2056315) (lf 2056315))) (node (node (lf 102265185853586) (lf 15301640197) (lf 102265185853586) (lf 102265185853586)) (node (lf 4228309023) (lf 9372026966613175435342) (lf 4228309023) (lf 4228309023)) (node (lf 1859779) (lf 972855591146553358) (lf 1859779) (lf 1859779)) (lf 3293463))) (node (node (node (lf 1597603) (lf 3277145) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 1080981565829988380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 1022421579353014298) (lf 14027399367) (lf 14027399367)) (node (lf 16175177957) (lf 10067099670) (lf 16175177957) (lf 16175177957))) (node (node (lf 81604190059559036492267526) (lf 1089564) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 1080959575597170734) (lf 1433647) (lf 1433647)) (node (lf 16174948497) (lf 124808529166416) (lf 16174948497) (lf 16174948497)) (node (lf 2056419) (lf 6789194543922755797030) (lf 2056419) (lf 2056419))) (node (node (lf 47832447049751) (lf 131950321729590) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759972) (lf 17046683702) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270018969750) (lf 120955675049996) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1139548161054572732) (lf 936853182406590526) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1302559) (lf 1035953267681312868) (lf 1302559) (lf 1302559)) (node (lf 140200551866543) (lf 139652339056726) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798886) (lf 693635712783958036) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195173))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (node (lf 3288670247) (lf 9371729702649489375262) (lf 3288670247) (lf 3288670247)) (node (lf 113263322349706) (lf 124807187562532) (lf 113263322349706) (lf 113263322349706)) (node (lf 16175194343) (lf 12617728026) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473615) (lf 10604290078) (lf 3288473615) (lf 3288473615)) (node (lf 131404458745999) (lf 9371909855430677545006) (lf 131404458745999) (lf 131404458745999)) (node (lf 51133264076821) (lf 6493920523659648335884) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980549861) (lf 936839988267057190) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410071) (lf 125353251864652) (lf 3825410071) (lf 3825410071)) (node (lf 3825655833) (lf 138550948364346) (lf 3825655833) (lf 3825655833)) (node (lf 1777817) (lf 7674566188674247294990) (lf 1777817) (lf 1777817)) (node (lf 3293443) (lf 127556503011396) (lf 3293443) (lf 3293443))) (node (node (lf 52231030431771) (lf 837756396002066460) (lf 52231030431771) (lf 52231030431771)) (node (lf 4765294659) (lf 1022398488668962828) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227529) (lf 8117360107336654782484) (lf 62129454227529) (lf 62129454227529)) (lf 3506485))) (node (node (node (lf 1187973) (lf 3424627) (lf 1187973) (lf 1187973)) (node (lf 12416589993) (lf 102265185058846) (lf 12416589993) (lf 12416589993)) (node (lf 52232238784527) (lf 15235153968) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507192074449) (lf 91270202834976) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027071633) (lf 1026916381478387758) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849681) (lf 7822347327737772490804) (lf 132503030849681) (lf 132503030849681)) (node (lf 119311307415701) (lf 693631314737446924) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783975) (lf 118759067680816) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563942553) (lf 14228168788) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150620029098) (lf 1035953265466703948) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1576329145188204574) (lf 855787292823371790) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3326221) (lf 990910671586295896) (lf 3326221) (lf 3326221))) (node (node (lf 105014032031887) (lf 442396) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670170696942895236) (lf 15234875406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 909421) (lf 118757188632596) (lf 909421) (lf 909421)) (lf 3473729)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 13825064988) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1022435872735952918) (lf 1646665) (lf 1646665)) (node (lf 1859755) (lf 855787293360242710) (lf 1859755) (lf 1859755))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 15906250917) (lf 138549069316126) (lf 15906250917) (lf 15906250917)) (node (lf 44535523155985) (lf 1022431477776384068) (lf 44535523155985) (lf 44535523155985)) (node (lf 811059) (lf 7010510435711887654948) (lf 811059) (lf 811059))) (node (node (lf 83418980732527781374738436) (lf 1144013270325116980) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363716796102272647188) (lf 954876376337989686) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103367511432038389123694614) (lf 972880883000999948) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072827) (lf 13154877508) (lf 2072827) (lf 2072827))) (node (node (lf 18143888236565) (lf 15436128358) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341855) (lf 126458065109076) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076773038304280644) (lf 9530228750) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244315))) (node (node (node (lf 172037) (lf 3342685) (lf 172037) (lf 172037)) (node (lf 88858040197222780681601030) (lf 16107044892) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 137999044821018) (lf 14564270277) (lf 14564270277)) (node (lf 1941733) (lf 7231844337501482516506) (lf 1941733) (lf 1941733))) (node (node (lf 96217938927759) (lf 126452763508764) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637770711055) (lf 9297996778346138517550) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839151171) (lf 15235481688) (lf 5839151171) (lf 5839151171)) (node (lf 1728691) (lf 7231952430489609371686) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279848181766) (lf 139647037456438) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857885867424645268) (lf 7822347331036307374138) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549287205854838808) (lf 81373390077966) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 14093884496544902529118) (lf 990896377935134782) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 52229017165851) (lf 1144039658738401380) (lf 52229017165851) (lf 52229017165851)) (node (lf 139650796044462) (lf 131956697071716) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108608413863) (lf 7010483405318030360596) (lf 128108608413863) (lf 128108608413863)) (lf 3326245))) (node (node (node (lf 598023) (lf 3211625) (lf 598023) (lf 598023)) (node (lf 3825541157) (lf 7822230222052832739358) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140365) (lf 16845668388) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114718439) (lf 7305793443383040573466) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 1134993976576671774) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 138550143057966) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762089264516544363790356) (lf 7674512144379207122956) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547829) (lf 8560118009296671146032) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972893717) (lf 954876379626373198) (lf 5972893717) (lf 5972893717)) (node (lf 101716906541208) (lf 9372080998813587701818) (lf 101716906541208) (lf 101716906541208)) (node (lf 68725718556701) (lf 90169483231246) (lf 68725718556701) (lf 68725718556701)) (node (lf 3383707) (lf 8560226107782356140102) (lf 3383707) (lf 3383707))) (node (node (lf 52231030431759) (lf 1026907583170199580) (lf 52231030431759) (lf 52231030431759)) (node (lf 13624729795) (lf 1022438071088152588) (lf 13624729795) (lf 13624729795)) (node (lf 16175145191) (lf 882808890990297108) (lf 16175145191) (lf 16175145191)) (lf 3473719))) (node (node (node (lf 1253521) (lf 3252619) (lf 1253521) (lf 1253521)) (node (lf 3959808043) (lf 1080950779504328734) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929432590) (lf 1022421581366280248) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057856689) (lf 8117396142730743578656) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812111379) (lf 1135002772669693998) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 7896161325630509187124) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 7010483400919983849484) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577798329) (lf 127555160834096) (lf 16577798329) (lf 16577798329))) (node (node (lf 32437673631771) (lf 1035944471454072916) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227823600260169882) (lf 8412670173988967317582) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832771233) (lf 855762000834707470) (lf 14832771233) (lf 14832771233)) (node (lf 3260687) (lf 14764720220) (lf 3260687) (lf 3260687))) (node (node (lf 855771900802187406) (lf 139646432886812) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 56630687899719) (lf 1022408384810631188) (lf 56630687899719) (lf 56630687899719)) (node (lf 892971) (lf 127553281785876) (lf 892971) (lf 892971)) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 1144027563506122780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 16845553686) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023323630321834) (lf 8117423158830949711894) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7453250302387237781643) (lf 98964972404764) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12684927117) (lf 9371981904228622581790) (lf 12684927117) (lf 12684927117)) (node (lf 12396716465226540187664) (lf 1022431477910601798) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056437) (lf 7231952429390097743908) (lf 2056437) (lf 2056437))) (node (node (lf 810731505810817156) (lf 113254932594695) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740181) (lf 1144030862041055286) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 8117423153333391573004) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675347548) (lf 990910677894529112) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 51129237069845) (lf 16912449541) (lf 51129237069845) (lf 51129237069845)) (node (lf 34638576082975) (lf 8486529211176512684116) (lf 34638576082975) (lf 34638576082975)) (node (lf 128108474179749) (lf 7969669061156398088212) (lf 128108474179749) (lf 128108474179749)) (lf 3440927))) (node (node (node (lf 1220741) (lf 3277151) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 1080990361923141660) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143177) (lf 124807187529760) (lf 15638143177) (lf 15638143177)) (node (lf 7584211023) (lf 720660609083113498) (lf 7584211023) (lf 7584211023))) (node (node (lf 6420178585566483398790) (lf 138547391594524) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122137102) (lf 7822347324439237607470) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916691) (lf 16846127196) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 103365233852454) (lf 8389566517) (lf 8389566517))) (node (node (lf 711652314142883974) (lf 12483338298) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638307581975) (lf 8412670162993851039802) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384969) (lf 7305586271203111387150) (lf 14564384969) (lf 14564384969)) (node (lf 115457101795695841518534718) (lf 891820484667686980) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 34636831121423) (lf 1144040758250029158) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228325425) (lf 138553901154406) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394278) (lf 8117288049742616723476) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309863))) (node (node (node (lf 598041) (lf 3285391) (lf 598041) (lf 598041)) (node (lf 7046897705) (lf 9371756724247253647390) (lf 7046897705) (lf 7046897705)) (node (lf 100344827885064449117683724) (lf 1022424878693253158) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718383) (lf 990876586725834778) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956877) (lf 837765197128482862) (lf 9731956877) (lf 9731956877)) (node (lf 3288719401) (lf 9298194936729743179822) (lf 3288719401) (lf 3288719401)) (node (lf 102762974726248130400518164) (lf 5903633720499123699724) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800663) (lf 8117423173124600873008) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268893333) (lf 1026933973798649934) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751532957843482) (lf 14227767372) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980353237) (lf 747675609777618958) (lf 16980353237) (lf 16980353237)) (node (lf 3260681) (lf 120959567364166) (lf 3260681) (lf 3260681))) (node (node (lf 88521357615255) (lf 95661135872028) (lf 88521357615255) (lf 88521357615255)) (node (lf 1613893) (lf 1130488178395004942) (lf 1613893) (lf 1613893)) (node (lf 16175145189) (lf 8117423157731438084116) (lf 16175145189) (lf 16175145189)) (lf 3391803))) (node (node (node (lf 1646745) (lf 3375485) (lf 1646745) (lf 1646745)) (node (lf 1400995) (lf 8486430102297896402974) (lf 1400995) (lf 1400995)) (node (lf 131405666967751) (lf 124807321976894) (lf 131405666967751) (lf 131405666967751)) (node (lf 8892402629997261095088) (lf 990895282852692000) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013707411) (lf 837768495663366196) (lf 12013707411) (lf 12013707411)) (node (lf 3959840787) (lf 9371909858729212428340) (lf 3959840787) (lf 3959840787)) (node (lf 9002984002601856041108) (lf 90169349013516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443449529) (lf 8117450199120411656248) (lf 16443449529) (lf 16443449529))) (node (node (lf 10404098780955983101962) (lf 14362386518) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16980091061) (lf 8412679181188222074958) (lf 16980091061) (lf 16980091061)) (node (lf 14765719712) (lf 882783598598979598) (lf 14765719712) (lf 14765719712)) (lf 3227925)) (node (node (lf 2214846493) (lf 12482723868) (lf 2214846493) (lf 2214846493)) (node (lf 98531217785703672605851654) (lf 1022425976996937748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 614443) (lf 8117261029244364079126) (lf 614443) (lf 614443)) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p29018 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e7e0b7894181da020a3d7c22113261abc353860f0d3e19f433d87050f5e09bc07889411742020c7e480530b7e2e7c4dd494192822e860208043198e315c2ca8c9c928303c434f86a70e0a09bc16e87af01063f2430786af0d4e16fc02986bb0c521a7c38283470e321c3c38d8b9f128226fc1c583c7205a1c825cfccc718ce16ac65449af846a31724c9c6a70c1e1a7c2f4867b130710ec381495f81de020a110c22119111ebe353869f0e0605c438242218d3e1a9c11087050bae17a42f5870720d6183c5cf89930d0215043d786190c1e2e840418fbd009a26bc4c18ca909160fec4af4ba19966186430780e317e2330c246846f1705264e2f485eb095e264a5cfc69f0d4e08842a787069327264c4c8808290af08d438c871b076e215a59fc063043a2cd67da875a90af091c62e42218442175c8358857166a31cc175829318ae09347d78c66966b093c12a8c6718ae0c8c19b485784421c0465c85d70bd241ac5dc860f0e36215c3408b3f18962e7c59a85770d621a7c27e8b94967f32e459f8b9f898e1c6c59a8c0909a232741f9c04307e52cfe63980d91972056c38c870f0e3641d42a88b3520ee2cfc5d08b9f07863e5c80e5077981200dc358869f09fe010c65c83ed07a232a4025841d16dd41d6358871b0d3e2e5427e8b35864a0e0242bc29920d6088433c87af0e0232e465982dd0bae17a41a38bdd10ae2cd25b8cb710eb941ce4168b7190ee205242bc0d7006a109c1f983ed098e0f44654804b10ae115c65f84f31812055c5b7c0630ebe217c417853890af1c6438d8856966b2f7465987190e36327422a885796de2cd45b8838b20ce40723d7ccb3008600f464e8bdd08aa253a110c6a70c1e1a7c331867d0cf61c0c13780f1087605c4663829905262f7462b803504b241cc2e8885710fa1ebc110830d06ad41ce20f8425195232740298043010541c630d860f1f92020c02682daa0df011401a8087019602bc10f906d8eea1ec643b87b0936f26d44db8082a0d71abc307869f0bbe19f414985a2a0d3039404150679efe0f1a832c89520b241120c8c1710105063e0c88025031d418e175865505ad140e0a7815d0a2913ee27d86a30a0541861ec83d109f1405e38c865f202d411e37390469fdb1c5c7f6505f90f2209282ec17104de03c404147e78fe61f9a82dc7d720b3219c4294ff18e2a0e747f85057881616f23eec88d0fba415638987390d260d6a829cf9910fd414638a83851fe1413e1fd8ca6a09b1c6c39686a506dd202643f888f10113fce2c48ff2a0971b743218736a0930b741e55047825e0d12822c3fb0b59410e2e48668a08310e4041503f8f461e4e43d87929fc73f8c03147db90821f6a819c53b2065217632a86808c032174300503d8ca21d0281dc65505a540e6378874083bb07fc09780ad03b9220638886df0e751d463a88880a06f125433647578d761d5c43f8720a06b02f42465033897614aa39ec7130e7940c6324873ca05f19443a3502d9102220c3f6502b8dc21cea814c103028d409e25e84bf00611f0638d83b10e9114be7f487c08a5314bc3558528a04b192c38986e1074e1ce2811c44d089600c2810c7130e3e407e7fc901d8e261b743218738a03716242d850198b1a196420586f30b89405e1d78742a02b099c13085a2a02716342c8824290b71d5c42d8600a02300b40c643db813a0f6c0858030a01f0df431c82a4a01b3fdc449500b8b1e164401850098dbe158c39b5007910e20164338804a00b22044418862a0073df443050018c7a3ffe38987389ffb3a1c6f181a31a413fee05e8287075a0b5a7fccfe911193fde43c88509feb09dc15d4ff387f616c27f8c2fb06b50d8613b82fb06c13fbe25a85128e6f1c4c39b4fed8abe1b443954feb84ee0b8c15d4fe9911e21fa3e3c8670f8d3f9e120865b04893f9602882410cb63eca7f1c85f0ebd3f861e8840e8b6b01442da82c504850cde0208261041a08ba196c32d0d4a0cda7efc77d030721f43d24181830600340c04fdd820203fc35c4fdb86020dba7ecc03f0d961b340934fd7885e11fc25846b78d5a1adc2934fd5807e05a40414fd38b6e10cc7e04fd18d9a0cc27e7c58b0b1e0fb27e6c26304c20a927e5c71b0502187a000c0110002134c1f24fc180a23f027e4c05104ca020a7e3c0fd023d3f161da865f07713f0e07e8169023d3f06122802f08213efe0b682069f7b014c21980829d273a4c3328e8a9f771c6c1dc4fb986460d5a7dbc0e7040d3ed643e87ae9f6301447d84fb384c2014410682449f63091400e80829f5f01441318246800f0044003800100c60ff43ac87fb90f61fea7d6c0e901513eae38b86350d9e1cb27d4c7130dc20ea439f4fa7887a020a7d2cf9f0e4e3e8e43f8fa18eae1f74435835b0bfa1a6a7cfc5f10bee1a6c1ad886f10f21f827cec0fb02493e6e33084909f33223c3ee4f97911a22443ab875110fe1f7c391868d1f113e561a483c89f270c0419a4f918b1616823f8c89907961d563aa87f09f1f10dc38141d9825e07627c4c7250bee0d6a7c2c7131f121d5c43f8f850fbe1d44448873b0e7a1a1c2f787209f0b0d743468f849f1b22447c5c8830fbd3e2638987dd111a0d74349873a9f0f0be41ad4f8586be17dc3904f838ee221ec4084f8187a210b436486cb07dd3dfe3f58f7d911e22323a9c753112d) (ReplayFast.packedGroup 6 0x215245bc235116d330e13b90508e471c443914cb984ee3e1a4b1c5d70dd6258a659cc9304620b7415d4ca99b8633f40ce8e40993b194c25386809927175c63ec64f0cf91f763908fe90fb920264048472901b219c4064c5d872a0e2c46f4c4b989633d40ce8e329897065c0d18ce69877222c3aa83c6983f1c4480f8720966b13447da49898a321ae2250c7c50941214682d8c088fbf1ba41dc47c5807a0104175827d054d128625085d7137223d432385c700861a7c4d985870442262449886e5046a16bc427885110a6220c43c88670fbe1f143eb8c09122a2cd447a803d00820b7415d827504ee0aac1bc894498130bdc1a4834097bb184c3404b718f8e1f8a4c4c39513121ba44e24b35807a01041538275050225148288930894312840208c550942010c34f89b319361654662499398ba018a4c4c383072a27143a1c6510e85250601e80410cfa184c15344a192621284021869f128226ca4bdc04100863a5475c85951d6d258e32785be92831b3448a80710082010c039834906ae3c2c75085951e01128611084a1138a215e374903c90973e643f544a18942258c412c653094e19ea405c5870082010c74c85af0b2a3b22250c4a10ac626242d8c6ed0a821c0a250c6490e26010c34f89b30b0e12843278655137223d436e83950e7e2254449886710f2214c41285b10e061504425897a8b63250449882350b61128632487130cf6124c4aa844510ae11cc405880f10f22114412889712f61c0c36d84a10e7d25ee29885410a9226244bd86df1fdd215e1fa89410e0616f42a0885692831bac37688579372212e1fd89888d3f162c34f47af90a221e4405469f8d92177c2d044a1872224c2110c22109421ebc4a6869f13411c3e29e85268d3f00fc02185c70d621a7c387882d12dd1c7e433884a8e1f1aec31485870e1e0f8c2a9871e905b152427f47ab8e321c6c16383ba8ebf190c2d6475d90ee1d7403146a7903208043f487aa8c1f127c5b880628943128434f86a713261ebc2f5860f0ebe1a0442b8c570bae198c625882d0e02183c34082eb128125660318b350435212642488791109250663e87190e360edc1e08c92905b32cc34f86a718ae312c06d87071972109c0ad849f102a21dc41685390a6e131c2828941082200b41e88c9d09a230240b48120928332a42838cc289431a7c35389930f5e17ac307875f0d02215c62b85d70cc6119c6598c4b01b63eec3838cb9084e056c250841312b232a4071804b08d6020c7ea81631812307c4a08c3a894332cc65c842708ce1ac435385050a6e20b443b881509422f744ac852d01c63eb60b1808297bb103c7f08029193a11547d68bdc9f7732cc7dd85450106038c5f8846f19853eee233841312b2038c4734c678586090a588cb110a6d315e5cf88dd0e0d30ee07a850b0a6e04cc60ec8290f0f21ec3c349418e321c6c0d783b9183a06ec64648e78a9e020a46ec16d1281215e3078619009a014c24588570e0223744ac88e690db220c436869a92b332cc654846d17e1239e358804f00a61a9c29689591972142c65448dd809e307a42bc04f1252307c42b833d18f9215e0288c668ebf088442b87af0bd6171c4c9867911ba12bc3af88e70d4e1a7c38386bb0c52161c38786b11faa13fc27e83df0aa21c7e2cb884910f2221438f475f8d4e1a7c46e87070cf2175c2f5859318e632e447380831faa05241aa816d02c630246258c1f006e03640238fbb1876091419b802f18ae0fbc12a8c9d08461344031875f10be20bc7d74c3b808e31cc06c87190c36183c38d82d505a60ee40d781ef1876330c0cb850911ee2ade1008ab70f153eee38c871b076e0f0c64948e7997231cc35886a70c36183c027804d00a2014c60f8bf118ce0b54654852d0566142c4734fb59f5e045c415877d90fa1df27d7c4230a713e5e03180a318bb331c3ad48dd8cf21c0446e80ef18fa317463948dd8e0219e42f58c7d18e62374041816f18bb0f1462548dd8c1e013430d805105aa013c63e8c73183e2fc4633833d0566237247bc0f50265215e3d785eb13261a9c307869f10ae1a0447b870713462cc25e6c7191f751d9e0b2813e8307060c3b34b5788221242598c54f138f12bc04148f791ee1c6438d893316ae26ee1c28b3093170d0c44987d590f21f5247bc7af0e02183c42b86810bae17ac4c9861b131623dc07582a91f720a9a47bc7190c36183c0418fc9009a271c16a88f690df21e4437869a9317186c38d806906aa058c4c589bb048a08341c082a4974321dc4164b538f461dc643d8770962320b455bc8770f4d26ee38c86b10d4e186c307871b05aa0b4c1dc80bd0a56330c38c8bc7135f2eb42b18b8893171c6438d898a90af1ebc11089930d4e1a7c33c8fb50e0e215c0b6858293170edc649493387160e4458848578bd6175c353869f0e0e2f3433c85c70b0e1c3c35886190c1e215c177907101063ef41c182c7009e26ec296848b0c861b7462e8f971315215e2f585d7179a1c6c7d788f712662d4c55b8b11072a215a499c7190e360edc5d048f78e321c6c1db89bb11ee24cc1ca89aea0cb41643f14bcd85d61c6438d8b5715c60e1c5e689c710ae2cc27dac719178e1ebc33c85eb13261864307854f0a8231746614f978e7e41944b24cc790fa1d9a62ec9a3175a020c2b180e3091a2e225d0c38b1925)) (q (ReplayFast.packedGroup 6 0x21144114807908a201a3d0c8450f411e76422879c8c03219c300484390ce21923e5c8790f95207e43c881e8fd31fa442148378fd220da3fcc7e90ff120c63f4883090331fa440c48018fd22002420c84110b11efe42087be8f6b21043da474d90fa1d323cac87d0f291d2e43d874a907321ec41c47b990f61ee234dc8750d3521ae439869a8ec721c434d476190d61a6a031c76300c51d6e3b080628eb31d6c031474f8eb2018a00bc74f002d1d363a68016a0631c4c818435b8e2a0d6a1aec71506b91c9e38887268e4b1c44392473f8e261cfa2ccc5870b31166e2c3859a9f6b014c7da4fbb80a63eea75bc6331d6d1d9e027876684431c5c110506384fa418a817c719205d40f638c903ca0731c6481c45b584c616d27f2c2611fc93f9e0288fe6a02b162c80a4fe180a63f82807c281201d3fee3308ffaa053013c81450098c9240227edc71b1fb53f0e01f8fc29fa7099c7e94fc7807e3f1a120c0510481090e0288242848b0144122424980a20922208c053082110560298414881f014c207440d80a61032209c05308251d1638c87448e8f1c643a347418e321d023a4c7190e91091e028824686ef1c6c1bb472f8e2e1cba054c03d015108562c8821487bb163c1ee4125807e0492090c03f0241047e01f811e8187013406140c7809a031a2e2c58d0b893e7601f8f9c8283013c0a04143809e050a0a3c04f028d05160278144818b013406240bf809a02fa060c04d0181048e01f8122827f013c09f4127807e049a2d1c58b0b4516962c585a48b8716342e145c18b1a17022dfc58d0b7d16f62c685bc845f010411743ed80860fb21f5c04307d50fc602183f087df010c1f7436f8e360dba1b8c71b06e10dce38d837286eb1c6c1ba45a78b16169a399c7170e651cc638b87308e5b1c5c396472b8e2e1caa7bfc04d1efd1a7e317869e8f8b18cc3e24fcf80863f3a7c0c0431f011d2e3a58016a0d71c643748740813302fc04b80990c3d416e208858f07b21ae282bc617051a0a2c35c901f8982130c01850138c2e404a59ac15700762cd2809c615013e402a7f7ce831df60f1476e480f805a009422747538e26192423a873f0ea6203a7bfc0e508fa3dfa7f4c27d01ca03ac16a8fb3054d3eee23d8fb587ae103a7c3c6a10d521c0a7bfc09901813cbe026805105a93cb62c585a30e0a09ac69a4f0b8d92177c3814f018dda194c2c685d720ad372e6e58ec980a614a2761c5910c2e08bc153454b8d96152c3834eb785e612aa750cf09078a3a4274ccd7905663b1a2d0c6c91f1e1682737ce6f078a3a5e72281991a1939be6e981971c9137ae376852b0d461c1a6f4c6ed0d9614f43834ddf827615146ef4adf8c96190c56f4b57805211345ab4dcb8dda14a46e5852a9bbf1bb4294852b085e372e1ec840e905b1584386c6cb10591c2e385869d0e19347e68f8ddf03463a12473c54d11cd23064608b6a99db065c0d18cec9b6f05940b187069a6b1c0c382817106ad33de2a7858289cb1b2c27286b899cf15142944c5d98ba06940d38cda98bb37c40d18d2c983f33dc6db81a91d0926f66f58d3508da37a24bdcd771e5e11b479649639c7a38240e28d5092730084011818c918328e42aa8b9a8957194c2558680894b194c2f484a50cf522de3768526913b162432386e5046a16ba3eec7110fb9223649c85531275215e01f804309412156351851b0e0d202e35d86290e431c4439047d98b1a258a032c7c500c91d5e37490168e870e5c60f47399d4e37741888efa8943152427d406580861a7c110873900ca1aa42c684a10e8626f462e8c9089431aa481e83b680cb1ce4354858d0942010c34f803f007a08843ab880b1d321d0c1d887d900ca23644608dcb06ce22740ff8bf517a6067461047d980e201bc103406580ca01cc809858d19ce1f64632823506f224423ecc58d18b6372c11a89108eaf1ce42c684a100861a7c11088b70d521634021869f207a1f6239cc4a100861a7c110885510ae3a5c39a8065003a01cc62e8241076e258c7638e6f0c961c444bd86e1046a1ce44d6888d0c521d5a74bc85700861a7c032801d00e609044b1880b90160e441ca88da90170194039801d0482202c737c8ef11e2340e31486bb183d202e405891110a70de46e5480b8c9600fc02086dd203a223444a888f10ce1fac429880b0d9a0c0419983471a0607f41e4480b921a23f411a880a9b9700fc02086cd1f25340e80e889510ce214c36e864b007e00f44bd82351b96340c4058e6f034622d24bdc92b0d7625ea42bcea100ca01cc00e824112c6010c34f8857137b0194039801d04820104021893511f226d44de83b7128e0e342c386470dca08d47618e9704ee165482890650b5d3a8642b8e9899cf00fc0208ce711f93a6601f8041122e339e366830106f20cd242ac4a100861a7c032801d00e609044b18855116f22dc0fe8ce69d2b194c253848e99cf1afc67386bf0e220e54325897b0dc20d2439c8d119efe0f2245bc071061a01cc1ab806500e6007412086bf116e339e47788db11e218a41c88c1e916f1afc01f803d072a25ec1a48e791ba6344475d81a3116d25ee495892d0c52307a42ac06500e60074120896300861a7c11088570fb301c4186807306ae019400e8241126a23e44da89bd071a0bdc1a485870c8e1b9411a897b0682171c3ec85af0fe6) (ReplayFast.packedGroup 6 0xe42e585c9167d474e40e82a6a3a3040c3b351cfa2de04843668fdca39b020417a502d9f2a40b48e5c62523931afc39051c78c721b4c39951c58902030a8e1c0eb005202a28e0c109011e0da40c951bf8b3a0fb28dec1090d7146ee07a8116a373045c8b08866841f083c117426184c209023c1c4ef02411db602f805d00c2086c3da87830eda46de08a800d014546d628f8142a3671b242d151b18dea1ae28d7c0fd024146b62a08142a357452c08b51a98eee20fa8d3c08f015146963da8782a3470f4447b85d307dd468604380b1014a467e6638772a33b04548b08132a33713b4090479781f205fc099878b0f2d1d960bf87930ec9466604680df018141567be8f9920a9465e3f687eb1f163df482a51958e2a464c30087e3112a41528c9c68f0d2e46467ff918f9f1a0d6a8c6c091231703ac054518984d208ba8c3c2f706920c4a8c2c1b9029a45f407c87750f1604ca820c0432081460e2cf83f2a30321242cb517f819e0334739517d811602c26e2c0db01a23532420c037007600e46e2475b899e045a2e8c75b108217428bdc4b5173945e63f48790a2ef407c29550bf8d7e42fa3afc6dd203a40343af517584ee0af247bc42d11ed45ce105821aa2e30c04869c37521a60dc28b6c28122da44ea8b7c16b024d0dce1408372a2db1a941ba516b9ff21c928b4c2dd05a9459e7fc8722a25721fc7be912aa2cb05840a2516381c203128b0c77d0f11457e047818ca2bb02540c6515b8c961cfa8acc7cb0629455e369837b06021cb43058374a2ab1b141a482f722a7044c18a513f871e44fa881c2f7220545461bb8309028d453e1a383c8a29b09647f151138c56444a8a5c76b0f01452617c835ca28f01dc17a514587b213128a1c11309b914d67f18534a283042c2628029031944fe09786e7226514d64178534a27b1b1c381513b8c720df439651398d8e1cb289bc62d0e4944d60818140a2670d2417b8342a263184c1bb4319842e0c62897c6390e5944b636c86b8a257449c59551298cb21bcc20585bca24f0ea4422473b87561cea892c6bd0e45448e369872ca2431b1c383511f8bee1c9a88ec27d0551446e13e82d6a23309f430f51178dd244562a48702a2270f8c2cd5111a046187a887c7271ff21cea40bc817112143be3a287470d5a43ba80ac6c92029443637487449f53190c88188931f512b763258adca2171afc393510985ee1afc881510782be04fa882c22d0b45440e2c486e510dd4406180837096ab0e6c5aa428d851a0dca87fc5c70b7d43f635f8722a1f71d8443f50f98eba1dd287bc2fb06b943d60b28144a1e71f4434d50f184ca091a877c61306dd43b627e84fb0daa0fb2875c4bb09f943a60bb835ca1cf0c0419850e586ce063a818c56920610a86150861ea1c7058409f50e18efa1d6286fc22d21bb18dc2d350db8cc2187a86cc4b509a9435e1b383b8a1ab0c0435c50d3850e0ef283fd07f1121031e31486bb0e4d025e04b80c6a1a30a047ed50cf84460a92866c16d010540563759014a0630e5c81850cb87aa0faa864c6ef0cae1d02863c7f310294316013830aa177171c1fa85bca02b174c2e1c5bd0b86180c32d901521760902861cff90e41430632d85bca17f044c26e8727217b208c44450bb841a168a85cc3d1081942de390905306b920864028820a16b15342ed8702a16712ec27c50b183623882857c3ed09f142b61338240a1573f7418f811ea15318d4367872aa14f10c421987028b4317942d050a58e260e8c17c873f10da2242851c28705b5421631a9084a143025405f509f8d8e3e7c21f8706a13b02b46c3509b820642660b1813ea12f33b484ac02d081d424e13985eca12309bc1ab428585ae0b641428244a11f05a408f508d850e0dba845c095018d42267ee811e9d433a8477a4c678c56319a843c74d0ee542163678f90a107025406050818cbe41aa83fc7510e4d41f62a4870aa0f7171c83cc5310e1541de32f9038a0eb197c3a350718c5a1c9a822c6351fd940ae829835e9fd303940624fb98cba40e27d2cd55037635127cfc6c70e093e2613885ec9d8700b409f4ddf820604fa676c5290a4e130c09f4cb98a821c1a633c3e30b2d2d5e32e87409663197483544898c22122247bc3d1082107761c781dc91bb1c447d2488f8e223e2204cc04d0131220e1748fe890fb162c761487b80d2377a43cc02116ad21de2568b308be717cc7cf45a18b16168243ac6e320892156355885490e7069467648718e2a32e2433c04711ed1d7e2c4875e90cb0144633485f84de237242cc16306ad0d861cc8360908b1c4c815481d84d63ee21afc71506bd165e2c38596822b00dc08a45ad8b1216b210ec0390439087e01c821e843700e410d43e580760f921f3c03b07cd028e01a80a2814b00d405240a7806a029a09ac047026904ce0238132826f011c09b4131808e04c208cc037023102be02280ae8163011405840b5808a02d2059c045016508e60248238846f012411b411b806e046a08bc037022d0ffe02583fe8803012c20043fd80960ff2201c04b08051cee389873a8b5f16242d74817910620723b0c88f0ec11fde42f87f68f7b217c3de47b390be1eca3b5c85f0ed51dde42f87768fff217c40b47fd90be1ffa3fac8770fe91eee43b87ba8f1721dc3c5477f90ee1dfa3f9c8770ff91f463f987d09047))) (q (q (ReplayFast.packedGroup 6 0x141c5b942198b16163c1f88841180a32946298157009608642858c1b03ce07946458bed08da2cdc1c58b7a8433109c5ae8af717262dcc10c84970a69285657a8a15193213446024a1588d6141c50a4af597fe134464a4a158b162bc45ac8a1524da2dfa50ccaf516ee044c50c52878aea1caa942c5770e554a0e0b081e7040d243e037890e8fcb059c093435d86ba06ac3ce87e4a50305442848c1d826630742994aeb98f62bac93fc6a90d421c1284fc1a317b53f3e0658fe280ab057c02a4aef8146060e0c1820095d7427c1bf86a10c721cac7e78fed24e61aa430686150b1616342c786a10e0e15cc2a089070822121c64d8c55194e32c46038cc1062211ac5758af507c62bba84fc6a9213d49f62c585911b01309601280a897e730ac612831117e549ee240840ea4f3053409952778152009408f52758d521acc29552738b161644136822ea4e3134464d526f9936134465b526d82260f8c5fe526b85e61a02934c06f00f203ac078887ca4cb162c2c690931f12355a931c347078d2146372838d113a08d4428525b886a0fb28dac2f104e619f28a2c169024d441644890c79f160d72853c58b0b1a01b403585ec979f2f3c5eb81a318052f3e0d281a7179d41e65f787089f8305c4041826f04d60a9a4c1c6a90d4210f44c14d918d521a848534d8184d608ba6abcc4918f60f146374cb5994a32d42858c1a9a6f0bac33e4bf184e60d5a5f7c58b0b1a01fc03e85ec921f01e407680e710f9241e276916e8db31b5c8824009808e00246a245bba18e127202bc6030c160b5a004cbf117de012c0248d891ac2015c2db85bb00121c0c382851f2401084e31b8f9080af01246b0804b1b122fc45f78057048a00ac10980090a463f040a140098d9600222dcc1652369015e0258d89010201f402b8d910a3e1044292c02d0285015e0248d6104ca099c83c405581f6047a005c6d90a460c7c6f440098a4a012c6c480091f023602004c90f1a6e012c6c485b90a3e36442828525009235842688009120e002c2c983371aae16541888d990dfa35b2004c4d10a0a002402a8057061a04644bac785106214ca487c5250d9a3e721f3c3d107dd002e005805500ae14cc1f387f78fee20ba2dcc525009235840258d891fa636644878d9112ea01fc0408143005603ec2dc824492eb243c6c8804b1b1201246b08fd31b3225d4932814292eb14940258d89005a00ac07d84110b7334dc0258d89009235842dc869d0d9a3e04364925b1b02355c268859512e9243e0258d89009235847e98d990a4a05940a180fb0d9a3e0437f86c91a6e36046b683371aae0c442ca890e8a4b01246b0804b1b122fc45f7852502ca147c2188143005a47f42dd84108a4b14946aa80491ac2012c6c4925d009235840258d8917e22fbc8a2802d005604141228523010210428a2c161009235840258d8917e22fbc0a1813f0a46079c1098d79048a098c1328d6b077e35b2292c0491ac2012c6c48bf117de49a429192630b7647f48a286b88a47148c29286b8a4d301246b0926900963624109925d048949a613182651ad60f146b652678f4a1df408a52638092358402592631b113f0603f807d1f81498e7e9926324cb058c385526382863f4c015870b24c30994122525f81f6057c0a1525d8b6e16ec381525b845e0cdc13685be86df0c1c145836ea15b171485685bca4b305ac7e3525781c2428292ac04f009a07ea929c6e9207949463708ffea49f1d44405513b8d8e44ea926c64f0bae19ea796c62f0d92177c79647998eee1e62925c63124930dec891512d897644b2342c3b1205d1a0e34286030d0521d62c48874a48f05840a047c18cba1f02922c2f70dce1d82921c6f10e8908e612c8238a483058c0a2523f910e210c333523d88161bcc293523b8b8e199a91cd0c30e6d48de3a88720a46b0f7c2cb52338fce22647ff523187223ffa917cfff0bf60d6a916c2030a86160a81cc65120711d8e3008762a1e7461c17b90f2a4571bb42a087030e0e09cc2958db706ad48a686583eb07a2149a426c59708b6201c4264f8f87e610e47c7522788720fca25ec6ab097a1c0c912c43907d9488e27c84fb0d560c9438352218ba61c2290fc3fb2012158c44a880d08e548761a385310e0d212e42583c6a437171c16e8668a4330e444ef41d98752076290bc6ad065d485690792138ab22aea908c3011f260cbc0b48120a41f1894392520d845a18dc152520b9efa3ffa904c5c90b2d481e2d58f78a20b18dc882520583ce1d9a8d8c105020e45de37d91b0827300ac012813922ed480e188821aa403058c37f86f923ff050c8fec107020a1ae28fdc08d01be02a28fcc015001a11b405883fd23ef20043bc51f58cb60b4a8f9c02b03ca438a8f8c0e103c2081a8f7c4ed23d147b626880f502311a9e06d86a7093947ae183828b06e9475620c83cf022e47541f251e982ce04828f3c6370b45479601a80d70e9d478e0158027032547860b680e120812cfe33a866f0c3d1fe607b8197022d123e40087908913122424747b9872a0e1c1c68b128473012401c820b167e08e43dc87ad0e9e173c10e476f87ca1fe43b751df887a10ec040807f06ae1b34381514780fa451a009c131002608da8eec2f504de09c438551db8866104a8ecc69d0d5613f28ebc65f07661d1a8eac7f90f093dee3328f7a967f) (ReplayFast.packedGroup 6 0x21921b0c71506c1437e06f9344a173059c8d74009808a00221f3c42d07cd241e06f89068daf1b5c86f4fbb885a42e2303c42f1f75088630382209fcb08347f24fe1885a3f829a7c661017a0b6a919c39d24663fc286ac2e3269d30ee1718c3b239541fe83f9250860b0c1486a5353a18649429a8c2e320cd25d60ab8974a69f0e1c42591b6a23b0bac88e534d9f320d6a9a5c1ff0791448e1bf9122a693177c36c53478bde17dc8c8419184de064227bc65b0b810cae0b4812706560ca2274c4e909ee1ae29a2c08d2332198405f50a18cc242829a1c1eb21054d0612985950416087299fc65305e94cf623781d3016519fe329867f2677182424653398cc2122a8c1c43923054cde2cf822e8eb703dc0ab819f0eb54cd62838536a667057429c53319f061272997c6130c3a124208dc3110235322e2698c8aa65b03ac8d3532b88b24682994c6030c260a92629c0e5018516ce1388c528137027404d861e88ff16cc23f840ea1ab0c0c0184261841a098260dc3d11835257e0b0895e8fef1fdc1f247498e3643521d9c65f07661d22993c0e3013143662a990d8a64b111422d5323a00a19b2990c2e30cd14c7e35186ab0e0d215629486ed10aa149a98ec58f0b1a1acc3548527263710bc207531995322ebc2b28b8aa62f059c10353158c623fb216cc7710f0e02c4006813085a30b6430982d0a627190415e472f8d8e1cba904c60b0e65363e4488f8b21ed1e862b280ad1a86363c2858d8683b3159c0ec43ef8b1e162c1f741db8f42076a7b2c6232411225e070908283b3449c0ec87a18f42225a7adcd8f1eca11b47ad531182fe1e4c3bd52b188420f3c23592baa377052c8dd52a9a55211ac958530fa5ae1222986c3eb25ae0f4c243530b881a4a3420851bd821646f2984c45703524c1e04380cb01494c161e792d0a60711ac968530180fa01e410352ff841608da97ec03b08423f8a97dc0cd156d060e0c180a4a5f310c4041528781164a1a97bc42f0902103297acfe3105e14da2dec6eb0b794bce0d78206a5e304cc3c888310a6d4bbe7f192ed8f520802974c19725d14bae0ce808901ae264c96a52e983620802156c43f25c90a8e151860b05594b9e37b86b8a5cb05bc8dc47f78fee14ca971c5b70489499e9338200a5c310e41f752df8866104296ec213045d4b6e07380a8a5b300b41e681410a0a0ff296bc3d1085a0faa8d4c0d108de02c48d4856ea5ab035c22a80a4a5a7022405252b1902a204c3f98cc725624b4620d83fc956f05340d88ab702654b3e1398082a59b09941ab52cb8c121242964c0cb08aa11bc8d052c783be44d2962c087019602c2961c5df0c5e19f2960c43108194afe0818142a57b07ac8ea52bb8a1e0ff295cd199075a241a95bc26d1f794ad624e881510221fd43b883e5002202c2959c65d0e8d4ac600880a4a55f03f464f52ad8036008c04152ab80320084041529ba5360482194cfdd02410c76194831d0d714aa620d846b09394a9e22c80a4a54b01dc03c831b06ad4a8e1e983eca54321b4427901aa53f0034052529d823e4a6e7ec8fdca53313ac1f552978dda1bac208529584fa451a091c123063e0cac35c5293837a49e2948c4a911cd4a3e1e888f7081a4a3632c85be81270c947e140918122024c30f528b8b3e0fb2944c46f038202c2943c46d016149c60e282b3015d49b60e2917ca4d707bc850478381fa1e0a934c63324d549962af922b8da21cba8eac165226946e601e80e7010511f623e84830c3d46de1c38870a0cf1b841c8834920ce3ffa8cdc37f238d46261ea83f0a30b18bc41248c1918246142ab855314154616511855916bd453607b819f09a6475284fc50b02653f7e07b831102293ebe01c8151008e10ac8a64fa7829a03e40d88ab7026132be07b819f194b055c267897592ea045a64fc16b2335087e126820b043d168e139826b0b45326625d853d0d9613fa64bc14b01ea07240cf91b8992b458408b40058ffa3f8c00283fc8ceb19d42584c8b834a31a61008fdf022d314e0788fa6987300ec2118fe2983710d427983ea9803022c05746d38da61b3c11742198c721a8410c872c97ff0a941558bfd81d202a25fcc0cd23092fb6026806705b60bd25f4c4ed166d2f5622a80d7014d2e4e0a580f502612dee616819917a92dde020803d05552dce63a83c518d12d762c5859123112d6606e80cf17d12cde0af80fb0241256610589588eb32cdc3ac47698eba1d643b4877d236d2cde3be811a95ef00dc01d8bfc95eb038c16382f495df2f540d18bf895d7008403380a8943330940904907811a030a3fcc78d02650866575821906fe1a8431c872b1fda15cc483927d0b16163c1f8858d0a9a15043808411180e183430a84870b16315464d8cc5194e3304658859508d6286210cc21906fe2bac35486a10c723fb48a2870318921fe46034a158cf2424a3fcc7f9196d2106069808915dd1fe650a858b0b1e0fc40a98841234e326c2688faf10561df43fc8c38942b162c2c783f124e2427c51148418c1a01ec934926b24c9125e65d819b1869086631c86a1250e0dfc4878aeb02da081c942927d06fa162c2c78fed07e2451465b8497108208646578c971802327c2688507172121062c6858f1b22104224bc6b30d4248aa10cc58b0b1e0fc430686a90e82185435984870a4e285410c8ca708d6)) (q (ReplayFast.packedGroup 6 0x2b42b48d76a0571f9c0bb902aa8971aac3a05449a68e430a829c27720a5511e3309118a88b0f7c9925443820a051aa20c6330cf9414e1ad90530e4d50fe2a9907ea55318f4954543d8c4a1c9a908c26f1fa90cd6180833501fa484287dc58721f6031a8acd1591109170e7c892d70b854ca6135932923694dce11a87e10faa0d0285dc4450cce42ec2394fa9896a159c7d44827a6e6209aa1dd0711ff24022a1cc55720fd447e8fd82a6a0cb3e2c3a8911f06b50d861b09065113950de2ab93d0850b0b441338284a86b058c0a1507f8c7a41fa42dc27710b550ce1bd8fdb0c164922a18c08f25b546461d0864b04ee4642a17c177074650b68828ffe90b71934222885aa857155c87e54298c260aa223ac49308e9509e3178f90a84b18cc1535423920e07da917cf7d1f3248baa10c0e10181507e2a99070a83b0cdc16a541b877207fc74354198c621caa9b4c649088a46520afc15f26d142b620586f30cb242b2a0bc395281d1eb632590c285fb02f4168421b85fe0bf43a587ad0435505691383f3086a19eaa09cdf31ee213447a545f98e2617e2a08d34726b94ffe38a8f8b27fd503e3258ffea81b18f431290c2a417482c43f47e78aae1c8a2fec7e10bf917e62fc869b10de1f9c2fec893245d17e62fe85f8a81735cc0e08e82a2cf192c1ca91671ffd50267908f1709a237729adc65526b5501e2198528a80b14ac29484c1081d473603d91cca8073c9c6b981d31c3950061408376a7ff4f9c4364e859aea387c0dc8e84a7fb10d41f953fb81364ec288cc639043244629c6c2e327194fe621b83f2a7ef1b3c31a85a6a7eb0b8c320866ca7e7010c02085a6a7e31bc429353ef81c20262933c19724cd4fb632a83bc9f471dfc40a4461892611822f9c711070a0bec37385f31f461c829e8c2fb0d7a4f429f5c49324761c229f4c177276d4f9e2fe869706b54f4625a93d0a7cb05dc51d53e3871a27828d6c54f23594f86597838d15b14f7e1f19324a7bb108c97a53db86024dba9ecc217230d4f5e35286ad0e114f562ab8a3aa7a7111430053c1a2fa05649e053d18dce23729e7c34906294f3602880530b894f2e30e82a68f7b08dc3de878ca7930b8c32093b922ea06cc1e553c7871e4d2a9e2c3f520354f0e2ab8a36a7430b8c9d041838112034c0cc8182a4cf03dc0a99266a78310a487c53ad8b124eb20d5c3c103554efe03b8c24a77b3f7409240178f7e005a9ddc49526494ee61c3827706bd4ede1c290f690d7208c43553af8c7e4eba73dce7b0346375a9dac1e3040d4ece3308486a76346f40c953af892a199a9d6c6e310dd43fe3e38843057619a411890fe909709dc171884b06b54eae2e386d884ff0c0c13f53a98cae1bbc2df5361886e0faa13fc27f26c10a8e020803d05454e8e01493a2a74b0f549d253a78dae1b649d2c43907d54e8e0168194a7430e4c0ff83ca9cff11142314d199bb634640d18e7ea73f06a473f539d9aa238240e98e8ca7374e6c70d81c11a794e6e0de81b91ae14e660b491aea72f0a04180837906e943461bc90d0a06f18fc81b53958dda14aa9c9c09101514e465ff808f05554e3e2638560a41348241ba538d8c8219a29c5c5d327131bac2df5011805240421e9c3d307d54e1e1d6936a9033018c40c849ca70b1b242e9901525ae169268fc07b19a701fc1034c1f9a3e307c0d281a719a54e0e1328242a70305940a0537f81da081a9bed1bd03194dee2aa8b6ca6f3013c02681f8a6ef0c1c9aa837697db115c5f65375805213129b9d059203522061cb8567110140d63309034a6e30e44928536f850e0eb41bb536d8c661a0290bc7c70fad433e34e9216968309fc8674b0b96160e2c1c28b1e96172d041c88b0aa6d70a1c7ed4d6d9ada49046a2536981f605029b3c5c7042e4d8a9b2c6e11efa3e647ff85fb20a14d8e31486bb0b314bee32092faa6c3088c10a42a585020a928f5d35523d54d7e13b880b20a641429aec72110fe3e641c586e120a217ec861534d90fe17ec9a64cb399661f629adc27d0c66187a9acc4330819410e1719042a6af191c2e492fa83b7192c2b480ad03b61cfa9aac02700560632826c639050241329a9c70b0af21a0a861d0c31ffd271e25689c6a68b47248298870a1d30be487452a18b124a8283fc62520fd4aa631293529917054c64547f788461fda634c15318d12fb606b92a8824705a409144e180d62fb2002c04b000912f627084bca66b10bc1f552018b1a4802911c6cd24453ea63898fa8a0af1c6c82b505b80a6416a0eec56503b948ce3709232a657107499a532181964caa86cc6bd21b14bee3129320a5d303e497d4ab781f22ada8d4c08b235149c60459270a43f05349744841833221028fcc0d123f104e60388138a20f03ec88351938c92487a2fcc5f9232521f6302887ca4a318f4928533388564cca08dc1550235257e027895e9fbf05547ef528781a24a1a944c0d125114a3e216928ea13f054484f4675887a19d28dac6332369468606591a0a3c309cc8f051ed82a247b2901c2572405468e21c91a2a16b1bac85a533784da4cda8dfc43d237d11fe219847ea573037c95c478382d61e0a945c43925154b8e13392e2a53310dc94c5173849a45ca487c605121d21d63228874a40b0414902516d86fa45b28bfc0d122fd371606e8dc490cf052c433486584c6) (ReplayFast.packedGroup 6 0x108c025815709a22b2429c82df299220ba47dc58d009e24dc4df88fb24ea08d44c68c63181e142c630541f8c1a09cc30286810c2e3cbca0f87c5138d507e139858d0b2209141aa92730c0a507aa85c60d0c2e181417782d501ca1a0250ac58b0b1a10f450a5509856231baa81c2730d52162c2c686a12126315ca815507a4de2b22a82d26f163d540e30686050d012d866588bdb19362d84937d26f180d2d8622a8b60985330a461583c5184131de0f3937e98a31fec1fe4bfb98a231dc1888bfaaa03058410354ff8dc616baa7ec63b0c7e2e32a7dc1570a6953e62c5858d29ef01ec03c85eca9a716342c794d287df10dc1f754f58cca31baa79c0fb20252dce5b98c3ea9e31c1c21f8f88a9df10fc2f644758caa11d289ec54122794cee99d8dc3034e337299dc1a5267541a621d9068a67706a467e4e69872a0b8c7704dc78c064cea67fc03f007a01046e38cff034639a2a76c6370ba646caa75c439261945668ac8726a9d314f438154e7864a0d5a965c5e90bd6020a7b3c60325953d767b38d9308da3d72a72cd8d08e23d62a71cf6b1ec211b46cb5193888a464a377c6570dde4f322dec5d70b7911d631982eb20c61a040558474a56f010495b440d886216e428f802d0819523637083911811076e1d581daa5f3141c2858e2ea42f02a43198090a343115c23791a09faf05443cb43c387863c3a23dc42f1fae12c423d861e9e27014c97c4ddb846a1a54a46884e8583411c90b82c0857f3c4c6ed84d11e3d0ae615f85fb05712dc63238b70a7a3192c3ee53738d8a454a7f9c3a302ee3e1246ec39d27a11cfe36f85670e7d1a5e2e388748d2b1b8c7f945f9896a1b7c2fc468f8dba1cfa344c6e526e5119634a86890d1e1a5c46e445d88ca17d422e5113a2322124889518f8d764d723eec7dd29c61a348c754e39ffe1a1c3ee54e1873a49429acc6250e4116fe2e285bf07ae4d625b8c399198608d45b882ba84cb1b34130824104ca0cba7f9c6451fe5537e3628113062d53761c781ff2059442e2ac862d221530ee1c68c3aa9b7023c01854498c960e5439f534d87164d1ca24934d0e4153663668041007e0cca788cdd909a63c42a6bc55714551eee02487baa9ab06c41e44d6d815a04bc6b654d38866103a88ec6332239216e38a885aa9a3180c24345cfa9a2319a15ec6410b9e011415e4e7b9dc6165474e489783c2225a68ace7b1a2943660b0852aa17b0f8c88c90bd21b153464249118a99f0e9c83f54cd9506159c5c854cb8ca6121aa64c2e11fc5531e1cb94c587222992556c3a915592ace324864b15651d2e1fc874aa8df1114a37484587222112a61cff90e7953060c791a705020aa2a5fc5610af552f607491a6a94f1b7ca0b42db8c3a121416d4827904e145a349c17721861a4c85b4ff58c46154c1f18ff5223114be31e873c857b09dc171880b0a5e0af28bac5c910e943e62e48f44a0e3529c838500781e212c27fad0072775173e17186410e22188c2c3838704ee202c443887f11161f1c42186011f321d547fa917527ea4e349dc83c70796094c06884690b9e45f40ac90f8a8231b84a0846778cee187aa5dc3b10e8952e631f8641158952de8018ffea96b221c42192faa9671524a58c6cb0e0d52be03f807d0bda1c2aa56c5df0d0552ae24394a9886210428b5c2e3206d41768b588808b4318bc2ef92c31e16168433d905d0e09452e8a591baa94f40149fa4195812a0652a52c62d0ab21c92967c43d259d528e6cb81b91c5d528631c8feca93f02f481a8f9b09461042436c2f70d8a21b2a4ec5410b0548c63709230a9371d44392533f880a122296fc48d08964b7a23cc80d08f125661cb8a048f7709344ac40138f161eec0095327810e02ba062c0e3264e4cfc0625499828a04fc37691fca92f1b1c39554959dde37442688ee2a927059c7e3549187863bf2870c15701ee4382a27c3e31775436e14390daa83f195413e82eb283d0a5e32a827d05d60a5c1544003983a000c29a541fa23e0b529cfcf8b0ea241442fb8720a6530bc499447e78d7a1f9a9bbc1a3273d0a2e1459376a67b034499e51a9839a46a2938c0cf24e147e620d91f8827301a409c51e18dbe513a889c6c12225446635e941ea22f1c5c88c4c678d82319a826c37d2099370602691e099f71b2c88b4c5d98ba3a346e081a919f54dce17d93731985523e1cd8a4ea91b3e2c661548b8e823f143a2548180fe5202a44c4b5175d521e31a93f2a90b13346f35483817a3e6aa40c077096151c60459470a8ff0f7c2e39084a33b03d48ce547d84ee0d6a81bc627206d51ee8918b06a8f3448c5815477805a0482a3ac3d107d951ce2e38d378c66195469b5471838a1e5a91ac63d0ccd283631686291419486e2e39234a223194c8884c1d82a2307224dc49b08e50d1602480470689483636c921b24194f4e31693d2a8df161c315946d8e2a192c13b8600a8d705dc54a54478e2e511aa34c04f0276271a891c639224550767bf941ca8af1984a2b51698cc202f41189168a8cf159c5d6546584fa195417582d2a8c708fc13f54618a56517e3798fe0a8bb195416a545b9fc213faa2cc61d05a943868708118a8af02f416a545585d6514e3188c9ca8a3190ca17544f8c92158c39f541185f60e74a08544d84fa0b5214bd1fb05a90a3e14782970c3d170632785c09aef)))) (q (q (q (ReplayFast.packedGroup 6 0x30cc0cb8c02989f109c24e90730a6530f6025804918c130be1cb8d02985b535c5d64c2b81f23072614c2731fa9309e2408fe095c7064438243ef87de2b8a60bc14b23391dae3b580a2982b143c3cb4c118b16163433c8f88981f13cc85c44dd896a1372605cc9b18162b8e5718f8698170fbc64d4bfb81ce4c5a5fbc0e702de081a5faccc529ea32c25f9c1510a1614d25f7cb5b0ab22e225f2c43707d90fbe2a483ee97c732ec651850f18312e8e65a8b6196c2141c2848c1496c332842878c1696bb05849634967809e040c4b34af797ea310c0d48bd295c7162c2c7922495b7467c0514ac98f3205fa55ec15125e114de2138536954f1aa43598aa3809e014c2964a1591061cb24dfc1a7029a08024b3c5910b1e00f4a6d49378112035405147f18c5621323d8c2c724d51b960b693b48c2f03847df4539873a2d2a1c9c0db040108de128833d046d0cc61c88aa685bf1fc480e42d3871e0e14539419585a6065450a8339077e31941988c6e85a70b4c1c98ab105d61b92169c195070616342c882d3049214e455842d385be06541c186a90c1a185c35082d30f621c121c9c935126e06541c186170d6a1ee41c98377091629a20cacb2f043206543728331137e0b7c354858b0d421c1438382710bd2153c4b38adb2a1626da4b3c6a90d420b7c38285c729660bac5718abd0b9e2b22372c2df0d52162c2c686a129e21c12198c58d0b22098c122419585be183430b8b6112ce2e8c0ca83b90dca2d7416a4195866206541bc8b0692cf171c4b3490f81c24c5a372c7b112cd06562c685910c2e18345b0890f05aa091403e8079066208641868be515ee065417b8bf3040e1b941a486170c1a2d8416a823104320b7c2c58be3187a0d040d987d31546493c54e490f866208645b0830d17ca2bdc5f7830d05be355c2e382df0d521a8448782070a9e1c225f9c58d17812fbe18682df0692185c3028c7924e6447a5f2c19502ea0c3410c83310c2e1ad41bb8380832b0c3430b860d16c23cbc10c833105be16340ca8af705a60b5c6178fb317ca2fea57bc3ad0701065618686170c1a2d8479782df0b1a16440ca805515ee0b54122807d1f8e0d246154af797ca30bc1668af697cb00fc2c8858f012a03f40184195861a2d8410c83310b1616445f2819500fa08bc5f74be5861a0b7c30686170b1a0b5c16a8fb317c9065630b860d16c23cbc19882df032a2fdc60541958b1a04fc0ca80411f66402c04a8af6832b2fec5f983670329302e8cc830d00360094060807910f92fde1868b6104320cc430686170b1a02e45f78fb305a60b7c1c0820706ce30a25f7c30d04320cc416f8bfb17cb2fcc5e5c36707012f269f28a989747183430b82d30f62323a5b9c19b032e45625b0c9bf15b12d760f48d56942b0b7c63d496785be49fa432c6050d421caa3d8c58d0b22099c1224331937e31fc16f8c750f620d2416f8b070d6a185c1ba8c7512ce163435094d9065e0cc42458fb314291ec65b08ba318220b7c63a89670b1a16441dc81af03da079c0f88c2d16e630fc5f2808b10ca033462d80af0eea1ec45e48b5d22e6313a5e4c6b50d4253641978331052a53ca5d1c2df18ea185c302858d0b220cf462d8fcd04892d8616f834918e9259e027805112cd2bde6138c0b067a30aa50ad10712cd26fe4df858d046a2f024dfc58d0b220abc1248c6492cf304419e8c5a8a733194a848c9085bf0b7c29c89670a923e1a4c6c07f01020d5a4b3c3ef1f0d23ee0b494e68f7716342c892608cfb142c97a453991f60b7c30285390c1a19f4149867b01e209bc35491df0b163e1c0b887bb136d23ee47d82df1f0d23ee29c82df0c1a181447d843b0cf523ee0b888fb0a720b7c30686050b1a16442c786a10cf619f4396826f01e2091495692ab00ca00c478989bf18ca16ac65345398a7249f41918c8491f70b7c6624883864a45123ddccc51936165462a45398a7216342c8826f048a0b7c35486b50d5e162c3508f870a9a150482d8cc5193631546328ca70b5616545e4453985be1aa430686170b1618142c6858f198a326c62a8c6f0b2a26d45e58bc90cca0b8c7c38cb115b605c48ef88831f92319416a85ab24f6329a245c1870312402a16fcc8504e60b7c5f783570b161634849843d214e53e482087010d660c94386848b05322d82245c2df214e53e41398bef20820d5c1928323061a162c2c69093087a105c3808591048a31546588c6f15ee037465b8c65180e055c3dd42df8e020b7c50a85390d52183430a86b30b1a013c0268053137e122c2968967209e263229cc58d0b2209cc1228c650a720b7c17588fa963f1cb42b048fb963e17a4380858b0b1e23ec9709506963f0b7c50a85e90e0209cc35486a1007e315c2c1453985be2854380853901da160a47dc6b30b16163c58f45398b1a17a413986b30b16163c7ea853911f62c7e1f6870c91f72e8c11a8b1e8a731c042c5858f098e4b8493742df8bd21c042c6859104e6091430686b30b1618142c78681193a12bc1f694d3283e23ec7ea870d05be14e45fb82352a092fde2c5858f0bd218341f686b304e6181434084af0b1a16441228701193a534ca0f88fb1faa1c349378ba28a73162c2c785e90c1a0fb435982730c0a1a04257858d0b2209143808c9d29a6507c47d8fd50e1a541a16fcaf718c6316462f8c6117ee) (ReplayFast.packedGroup 6 0x16f428c84db05c6006c037807304360bd41d7864b00820a8c80782330a32136c171801b00de01cc10d82f5007e00f447f889f1ba23434734819d06ce391226dc01b00de01cc10d82f5075e010426d900f1285136e1d78c9b043626c43638519007e010c3f789130d8646dc17c87e30fc2112438f881f0f961a4436d86df130e22f464c89792016454c18b834709b6319c4a947ef875e086c2de47c58c460e543259043200640721d7c7c50436006c037804100e60ebc17a8e9c875f0ebc10d89c105c614623e2c3af0436270428c82e3075e086c4e08519003601bc01f8041008601cc17a83951ba21f1448a8311078e25cc3f789b31086188c73d8fce8f8b00f400d806f00e6086c17a8d0d007e374428c83af138239a439a80410d9a0edc7c98367117e1d0e0ce8e448b5f2c44100444985f24642161c2c31169086e10d844700cb18cc03244478c6244e210dc5190c960ebc10d8633088e09dc9198930888f146432583af007a01044a2828110a60a9c48a82dd1a710b0e01f81fd078a33fc1888dd084370df41bf86310a321b1ca4b862104362d2c47f82c30b8e214448c42c38a3218c4325894105ba08ce8338918843718c436394970c420dfc64d85190436171c4a082dd0f8a464417c890a843714641d0864b04ee4154423801d00e6006c121803f00861d0c10d86df0dba0b0c4a8898518ce32644bb421b8a320e843258277232a41544238033281e464444a868d05f24164480889b121a244422484470b3216bc119821a8f8b14641d0864b04ee465c36d92631f3d1d0e00e80730036090c28c874305f2464436e82c30c5625423a1c9010c562432310c5d70dd649342b987028b7b006c037807306fe0bd415144db8b8e1654384853109b5165e17a82a6875f1d0c1ca85bd10a61f142cb83af0aa622a21d7c7c50c421afc2cb83af0c4a0104a1e902120fe21fc49689211efa4e14800892b0d220f8c85f88a08f8b165c1d7894912361af4a1c88a28e870ebc00d88e10b2e239488c887f1efa4dc446d45bd8b2e0ebc00d874311c2239446f911910fe3df42de47438b2e0ebc3a1893b111a246435e94ce8e870ebc312830e8c43165c1d788fd120a1af4a1f430f87420c3a2ded4e111b5165e2cb83af0c4a3cfa2cbc87f1efa146481289248a33006c47543af933a18cc1d744cb8c9e16f21d7c71d00c90c3e13b93d0859308d4a4642c380861a7c3ec89ac82231b242d2401b8222268400d88530f8a1b344b783af0d7a1884161894326ba24ba161c3af12de08e443f8f7d26e2249211cc6bd26b1044600d837f16ed006e13e830f12de24fc36083af00e200fc01e804100e60d5c161801b112a224c44888990e3e1f2c3ea8f8b0eaa044449888fd0c7232d445082a71232044c16e838b22920f2c0cc8cdc8223242c1d786e10c4618f44b786c10b0e1c4c157803d0082010c17b8349291a21b418a84cb02223a7c2cb8d0f0472035483342c38f8a25bc01f8913125e0d2445e81131ba5006e13e896f075e00fc01e801b003a010431e9371126223f438b86c7043218e465a88a1054e0c2c48c811307160be46f1901d1ffe17e416482c3125a1b6c49185c50d721464383430f9bca15444b7893f0d820ebc038806f00e601d431480c7110e21fc82c88431efa1f1413e899d0c7a4dc447e830f125a3ec436e8ca10e86412c2e48383118a48d42d6934f08d62472187c91b018e221440f896f0d82161c1d7871307c6444c2e78ff50b8e247489489230dbe12d426e830f10dd37963e28fcd1fc23f3449f896f007e010c1f185531bca3bfc805c913022622f277fc96f1f9a446443f8f7d007e010c49f83e30aa6379488983af00e201cc9b8835711fa0c4477f4fe1875e24044a991cb10fe3df49b8891a9f9f18f43344fcd93423e2631c94969c1718c4a4b4da79efa1f2249fc93f12e6243249fc3af007a01044b9893f04fa18f46d389b30c720a9c16e90671255369e1d78da72395331677184551a1925ce0208043198925be4b9892512de215e2af885692df25cc365896f1c161b2c02080431f1243744d94f89875e18949b888910ea23cfe392855110ad382e020804321ba24fa4b9c96f0082010c662897291531564454496f9c163cfc4b74f438dd6175c3814f3f90ae15442af80c713413cbe37585d71e271b2c88a4e0b924a0ebc370887f1efa1f141c890011339369e43f8f7d26e224aa6a9c63d0c4a48e269cd0671261340e01e80431a663d3c22a8f6c92ff18b4a4d493f8f8a26c2310c6210c5218949f989b0919f07340e28e0a915f354c0e48d38875f269c32f807100de006c00c88af0e8e41dc8eb83af028225fc0c68207119e24fc492812f03fe05dc6fc4cc58d92437265eccd11b6a06646d34cb586fa2dda653c49521f13286312902099371b3ca434b7784fa18e45bb4c7f81ca31fa648c267086616dc2f64c8f885a51d2642c18706124dba63fc42f090212c263dc035008a3f3a63cc7170e360e02278c4e309e21ae263acc751e8611b479f4c7588e211bc79e4c6b918232f2632c2190ac12f8660583df24dd2d665ac8be101a231aa62fc05b00ba317a631d1a703e531862c6858f2635304621e8c1098bf317c09947bd879e0ff2098c7bd0261317e3c687fd07f9316e20d8fe298b3107c7f147b181c61ec261ec19925a51eee3dd8c3c98ab)) (q (ReplayFast.packedGroup 6 0x91416a925307791f7e0f1894f0fbe03bc93447dfa4a6078c3ef83b90dca248a3efc6cd03c63efc1b382070a9e1f7c3834695846a1a524a7c65127d91a5634a900d23c1091e12390f104ce1c2a4a6c5410af525261018cf6928f530c9ac46d38da61cb24a2cfa503a206fc706494388de074c24e8f83258925063169070927f1af481548f5809623d2470c8e104c124ee0b591ce803f0be400f493581a626fa48cc62b27bd0a5e3198296922f1aec48c46238c46245a271c6b109c5214624a885092631c6c86d492f8c52463a169c39105a516fe30885be85b7198416d49118d8a244225ec4bd231123e60a588f88183039406047bd88321ef228cc3010a3101ce2268072807f10c401f492d849a4bfa495c63d29712496065932692471b3487347498d9a1d22197c6cd065d24860238e2e923b078492b491b873e4f2248cc71121f5245e31d9042893718fc24d49158e224f4a19ac6cd0669244e1d58d7692230be48a9490d87224d92270c05109c112f635184bc92170f4499a49058aae42fa481c6272775240600c843f04e22e7a47fd28916a622f247ec1df220d23e607a811491eb036c62d488d88aa22323fcc1d3029603d428788c30ff123ce74183c11df523c636f934c91df38b40e28d9491d706cc6a0452d897614b2472c4bb0a7a226a296c053009e14f4376852c91c738942368e2691c33ecc2eb8d3686671b3419944f58d9a13d47ce45d98bb231f246fc08d25b5236e00c92ce91b3143c55b44f182d613c48e748c5836204ca461c7770ffa02c400883fc917f03d484f48bd83820802060c481018122d61e683ea8f5f054429a429d81520a74048470f89761bb438745ad8b5a1ebc23948a980321aac381931f04e64332451c0bd0cc20eb485148a193aa2a0c2ab8a96913f158c2b48a8a91371b2c27e488d81a630f242bc42108523d02271c16b09c6473a429c63f1086203424a90ba90a3111431f84728f8303bc98b4689856a0acc762465d9ace35741588d748caf1bb436594e88b7337740d18d1c8b2f00a401681928a331b341bc832e89bf135c74383bf1cf1135e1e29490857b03948e24289a2e641b4938423382c6044642c86cd293102ee0f6909a80eb05440994073851202ec04f407189be1a2c26b406f8032020c0c882710e09019600c80f10b662b8a021c62f0bbe46ca020c019009e3eb201fc51f0b7200b4208401d82ca147c2dc840d0902051408181f68037180c30982aa803300643748518803300fc00c807100de010c03980750dae26dc00e8041007e251c00d88f926be24d2020c853003100f637494ba80671ba43e0401d803208cc02186d7003a01944e0401d8466006c47a82e30cc6006c037807305ea08cc01f89c51366198c0398075003a17b432b8233007e41ac4e2401d846624c4039801b003a090447a803f138a4ea44dc85c9046a3aca00cc0330b8e00640208043007a04444a7403d803201944a9801b11c20b8c019806f00e60bd415e403380ca00644a9803d003200cc1198955054752d48e5403d80360064470401f8d7e414a00cc065003601bc01e804300e60a8c00c82f519890066344801900ca2584151806f00ea12c432e80730cca340c864801e85471a2400c806512c2006c47182e300de019400d807305ea1a24032806f00ea12c4776401f92e617b200cc65d0032006c032885711e6125431f823311ea18b4019801d00e6007c44388430cce171c2cb401f8c5a472200cc01b00ca215c47984950c7e08cc47a862d00661afc03780750d1212c400c80c3007a007400f804300e6090c20788f10546223442884711a4e3b3c22c889a90a3006c032885711e6125431f823311ea18b401986bf00de01d434484b10032030c4288d5b11371c9c2d5923e911b08cc00d88f50c5a1afc01e80411a4a3aa422c8727110e210c4b986670b2a23ba28cc7410c06146242bc85700ca267242bc06f00ea019434484b1092a019400d806f00e60bd41718eec90a300f40218d7d08b23332344cb310cbb00fc03289c30466271400d88f90066472c443884325f6171c037807305ea0104021865d022226d232ec03f003623e411989c52396221c42192fb05c60af602080431cf500ce00d88d90d1200fc48b885111fa0e34039801d048219740d7806512260b8c119891500661ba43e088ff057a0ebc486938b12212146481801900de006c061806512262364171807305ea00fc48b801f00ea35ac8648ef508e2103c774468980ca244c00d88d905c601bc03982f5003202fc4618689120602b46b54689807e245c3448b568fdf08d46b04689807e1ba448b4065846601922dec3850d11165e12093a88a33006c037803d008201cc30986510b2d136e31c872a875f09dc5b84233807e08cc4d342c3846a1a52151cc751afa35fc2358d7a8467494c1198857193600fc037801f00e601d4151897d129225e43748b572192255c2588977081e17b424a85c9227a3d5c1fd8968854700fc4d386e916ae25740398c9b00ea1ba486485ed00de2d5c2588233008625344ce899707c6329a119cc9b1321086e1d08870807f006c037807304360bd41d78c9b0a32192c1ca84db05c600fc13b85bd232e0f2c1e3823305862432119c519007e09dc1ca864b003601bc039821b05ea4154430804109b60b8c02186231cf64e3201fc21b075e) (ReplayFast.packedGroup 6 0x2fca712c163257d366671881b91b31381e0ab814b1c0d367e0a6815b1b3d31660258c589bf318dc3648f909bcb219c8b091ba9ba70e741d08aaa9b732d441c28b2e9b5f114c8a64d8f88424baa278c32109e13626236928723ee1ef26bfc1e7179a044265eccbd1afe09741278eb89aff32f475782531dad32f6128825f04b63aca146c28d0061312e6258cbc80270acc0094d478332065c66e48cf836206dc6a147f988e21fe2457cd47119e22ba6a3cd471bf2074c71f4d7d856a0cfc009476f83d2458a006cb3509a2003400a876e9af7106c23587f88e57452c05144e58d7213949d246218dd21b1c31087410406180c39585750e0e1c0c8918bf08c431ba436387170c42157c2ba903d20d6432438387030c0618340b68fbf0e5a01ec95294f70d72432c40e85a68c431ba436386210e55348e6bd8d7d1a5e114c6914d7d88aa115c7a54d7b9e8e34a422c8f68940b35ac2368ee893cf538c237846b1b11277e12b825b1d391d0e3a18d0c858308d42b283fb0581273618089df13ce4f8c18089df13ce27343568391076628124efc9cd0d5a35ec1d98385070e277a6bdc3851af51ade1e886b69af70e2c4fb4d778dbe27b24e6cd7707120e144e64d778602273c1c789e69acf3a3c0cf8dc28b431b242d0445b8c4e210c402845b28fe199a6aec6c52285019637580649ab715fc2bd8d4982da03bc46d483584fa204e2c586370c3d1f5e32d911688f303f48af42c1815a193482382c10fae17fc23c4019809a0062000c4530842035c24e881510261fd46638001254d20ce2ad883510661fd43c983e5002205fa69cc41b25751da607c8427157916d601b87688b3f03ac21a816723162bac04180290452496a147c20d0b6a10e42cf92a3051d349e07a929291e347f4923451585f21afc47845038a060f240a6815b0a29233e0d988ce9a4b43a47c6873e994345bc6504cff804e33fa687c12912c606c40dc8d489a074c7c27f4b238dc21b7436f8b2299d33944729845519d133be0718082993746f464d4cdb9a0634b466d819f19dd340e6818e5f035236ba681c19d034237c267fc0250615333613b9232998b01441338082996b1bac383486b896a21ac26e4ca782c6526262dcc5b1bd532869de9145024e1baca574c9ba18a064a63ec4a90946020a63ac6090c060134029849098b71bb42948a490e06102c8494c5793aa15a450b4c3d947627fc5cfc39d13dd2dde376903296e3142455e4b119c8a396c3328e6495c707547004a498dda501c38143ab873e2c4c1d58a60909b2ae41cb8a48908f0e74a47439f87420e641cf8a6889d713ac9fc435b8d860be43158c6707c6211c4268f990bfe0d6a4ccc3e31b7124a695592ad032523b647689290b7a266256ecae905ee2c3a165c2cb1efe187a4e3c62d20b92716366830106f648224e1c7510fcd270635f9410937f37cc8b78f709373129c2c1435f84ee0e841af49b785f20d6a1f7c6b907de13e24dacd8f29c126ce90587e6933f00bc01584c4933701dc1ab49958612061c1b8499387221b8417d890d268e21fc39245f98d8a0be42fc496d84da09cc199495b81720ba4a26494b8c8618f456e494187d60fb436a84fc908b0e4468888448edf4b5422a876e925b03e40e2817e9237162c36486b883574dcc08981aa826318dc8d94013849e004c3ba80af001a003c09848e988de02ca466c3b121dd22261d0915a8f3b1bac2e986c90e09019636385d7192649349e68f9f0e0610ec0b880648d1f190c34744d990361f2436281131222487426c46218c061d02300c68d26b111a631886c70c42382a00bc049002e24b2232c46504ee1c44312864105c61c94443887f11161f1c42186011f321d5498982bb27ea4e349dc891b07960f1c068846904a64f022cdc6ed0a823c2a22ec6cb0a92110e3748706835b0d4c7ea407180e2265445689410aa2252c31681ad1336166c392898f110e1a54402899312b506b63168035007600dc392888710fe22244028f7d0f3a117c231845d035a256c221849303fe2cc446689a50dba40d4a0b88e89283252c4568559006a00e47918d2f053e3aaa49ec0eb0961242621a84b0911f09ac1ab484b868e4c7a411c38b1ffe22447c587510e461a3444747cf892a250218bc387109501c64cf896d0c72525c2a88035007200ec01b91232276252c48488ad127a1b1417c83170f9a1f3c402879d104611740d68071092607f4298858292db52844b649b18c663adc4c88824935b0e448f0445f806a00ec2228627092a117a4d3c203040a020a4d0c875201a40224ced45926711a562ef9184874f0e9c34a48498c6e0a041bc9397045a4e422cdc629101621242cd4993806a00ec73f459b807200ec35d859a8223058c0f38110926f03541278993126d006600c90688917006424549978032540a4c8c0192595168600c85a0930f00648884985803251a24bec019138d257e00c895e860b00641824191803206424bcc019252116ce00c85b292ef00647e049738032407a4b7c01920ad21f600c887c92d3006480943db80320f6a473c01911cd258600c8c5692bb00645cf485f8032217a43bc01910ed255e00c902292ab0064813495380323f224a8c0191f7900c600c803081070064041494f8ac64c623efc1e30fbe4c5c0b3937f00f203840778683129e175c340860b26aa))) (q (q (ReplayFast.packedGroup 6 0xd9c153826d0bda089418591bd12364dd49d8410da0d6184c30186e9014e1b1c3968f9f02e2474a053d10d013e41ac309860317960aa204fc5491662198c05386c7013e04342a69007054715842c0410d821a2cc42a480a70d8e027c36490c92102158446088730b020a8c7f48e6a821b029c363906b0c26180c01e83810551027e835861121922cc415080a70d46152436493f907ba1b1c37d86a50c264434840866302de1dbc04f836f01da0bd4035826904c608540188c77021921062388d8a86df15e42ba80e3918239c2053c54920d6180c4758b1f11d615d42a790810dd2198c1b780a719ae038c6e190f50366275206fce01037a398a053d08106de27844758575014e43d44ed89d4814f23ac2ba857319e642041b789e1219201c42a7854920d61834309860316620a843748719035e47fc153881d1fca1c148c18d0f1c1e342c06f82010f461e943fd8787198e333c42080a317aa029c0088e571bfa396424a8d38999f0b8c667436f9b5623ac2ba854f21024434374866306de335c8b680e3076a370e835860d0dd21c646ddd1ff03e50dbe47585730aea4324038854f0a9241ac309860319ea0a9c8c1906b0c1a432459882a10dd21c648ff836e9b5723ac67cc5490ac1276e17189da91df153c848829319ae1c142d394f686df0dbc309860319ea0a9c3808fe51c1e342c73780df81be370a475c54d20d6184c3018b310cc623ac4778581096203c415448ef96624204886876f20d6180ca4b8549118233e487a88ee99f323ac83586030c2642043748663040a0aa466bc54f0a9a3b7a475d06b0c06525c2a488c10a9e15343068b31221a1ba43318cd710e6160425880e507021c641d891ff11d6275266bd06b0c06525c2a488c10a9e18345989081221a1ba438c876f07020ec48ff88ef993623bc4ea4c9b9cc237cc0ce8d2e86df326c6d5836f1c71326e64d836f0332335a64dccf91b750db61b68719193536669cd8e8289e305ac27847a79aa2366470186650f4d3a2637d937c87830f047704e2783463432160c3a50581363610c91bc8f4f3634745441f8f4e4bbc20f8e269b1f19947a34d679e7e359c6f9819b1b6135960cb8e4e9a4f359477b4cf59aa22c4467a81971a4d33f673a83c11db1037e7448cfd1cea390406f8d8e999303646644f3f9ace065c0d28e609acf359c7204f3d833a3472781c1a319e1359675a85ab1dd1353e6b28d4e9c2b3da46f6819f1cb5384619f833d1df90ce67108e110672385277fc6c7225d3b7e037806b05e93b5e53a8559152d23be4778e609d6303a40374e939d26390470681c71d0d34ce6868d330cca34a2749ce931caa06ec7004e93836a42c26fbcdd11bee19946f64e7ba92e2302738cf691de619947bc48af9de637442698ee2836722bc0d98d4b03723802735d0f511d539a673d8ef69b9b40fc0bf48cf8cc616342c594ef17e906ce0d988ce9b67038c0374dada67621ca693cdd10cca37da687ce691dd9276e6938e4492c73a2c6f681971cb523ae4ed8d0f11d6258a439c8731d1d33d65888d51032e37b2344c5dd01051976344865d19ea3b7a6d0cdd1032e39126a8ce931ce9338672f81b11c55333e6708cce9a0b4d5449c818d12ae39aa675ce0903a235420a7ce7119d63732009c14f002533ae0d18d04932b07b48ea436f832e068c675428d86de26541464cf5856e3ac2009c33d0025197e32f82f519e9338e0b591ae99b3011c6d9441f8f4e107c97749db9a1e37fa439c8731b5a066466c42a3854627224ebc27119dd272e67181a31b410a8e4ed89d91396275c2e482a28d131a2432e4db59f8e50041c044f189e24a7268cc08f01fa064a67ac6032851334667a8d19034a069c6684cf599ea4ddc6da4e73876207e2685ce731a153b1638c816523fd0a86218841285230a441504cf9833a33e275cd2bf03f13ace1698a61071629a2757c63d29f93aa636a91e6884b18249e5441f884a107c79e4e9f82ca4afa714c625247e472a6acc04b009201146ac4cd5806e00ec01a8cd4841f4b741078e2899e733cc74f4e279eae10647a24db38096389a685cd0b1b36053c6d94cf381b233ca74fccf301ba035467c4e6b812a123206fc25b049e39aa061c0db008e053497e92ec811b037c04680c3233134ee0238d3a91eb123442bc489089610423d3c0db04021e9c3d4875d11ea215a707c0471c1d359606c8d649a9f353c6b24e7382a63a7a6a7c0dd1a9d24d60de89349c53164435c4e0f809601247074d3b8092011469d405180a2098c041422b9cca08ac6474e039cea35ac0dc8e129a4f39d40d88e12928b25146bc8e87037238823acc0370eb1342e0aa81530296380a677c04d19dd22367228d0d111a3b8a423c847156134266848f6d083e3d62684c42908363d8a60ac1c91829341e134826f065933866708d0b1a0e143c6934cf399e6034c06d8d0899e733cc06b8e729a9b255c7cd4ccb999635340658cf29b1b36340dc8e289d3f05640a68d9c9b8b013406f80829acb45fc6e28d649997034c0668cca9cff18f491a8b23296d103e21c83d1191e174c2074e7990161aec8c04e699e060f147454e0782a6381a6a7c0cf1a9d3996029842d0105394e07c81c9250139463798fb29c63164c6474e27808a34fa664c0cf01aa332256dcadb25890ece07a813481870ecc0614bf3808e) (ReplayFast.packedGroup 6 0x2132707c60b05a9382617c93fe9c073c642858e189043208426e4d5986aa35626ffc6a30d561c0a6fec9910e0506b60d6908e9b87061c9c88223130d36ce10b80429b57182430886809b4337d469881a31d21272e4e58e089b3f398c698819d1be934461ca8d11282d06fe0df81bb037235d20dfce1f037e35026c7c19303e50bce026805309110bbe7af92071da50bb617682ef01050bc617882f3010536361d892429b172a4ca62901c92ff25fc44841f983f20d9c0f94d6d816e446a6b1c391161d35861c3947c9ab30d4c0414d55869221126a8d02515a9353e17d82f915c9351e7c688889a732d341ce8b2a85eb0bd47064d0f841641ba685c04d1b6533269ce8cc91c5606e46c94d098c4a4c8c9074d078c7a18ec54f42b19d320ac415a8d6091ff07540eb8d448e87378c690819d1ca9135e3a18dd08397135c47f81c70396351247fcd4b03a2380226bcd791c42071472a4419811623fa200c3cf083210021e0c4d70781311e7138dd09883255c9d943c187823b62588c19d1621230e43388c30f19308e3d187a50f0e331c94f8132918b03e446241b5836a311c61181cf188123ae17183ae8e8f1d1c47594a2917b033445e48ff81b623fa4a3c63d128d253e233894e8c5318a473c4cff813a064a032c63100c923a606888e8918b0534462428981ce0a221d9c14b076533f60a98d9e99eb10d41f544e38d56138a679c6ed2279107e2f3841e99c3190487f4cdf835e35b23d7c0470f5d000e0a8800296e71afc5b9469387461a4a66bc03721c116b632285ac999f1afc8ac4ccb9dc239140e78ef4836b06d40db81c3186106d664681b5186d33260de81c11a8132f60cd819917ad25b6041830512d925661c48958995307e49bc8103006131de76a83111d353096244851f03f5292e6fa8a4b1e11137e26f8cfd1dc12c7e38b837d163d2ff630a860d09192c7e6c681929503337c0d48d9a94d73d3c6c78ee2925b022c4964a4b86223ab24edcf6b1ef63bd24b1c963084a53424e8c9d11ce1276650b8b890aae2dd24e9cf3b1e120efc77a49d19bee06a469949559bea06a4698450180a600c44aa83d10a01272651d8a170ac628aa4cad00120063f3a4b1c425054e184c24348ef991e175447b48418b1e163430a860d29551e9e0a98116845308a475442e9a4be07ca173c2e905ce020a24bc4971889107e1148130876b0ed467081b7037a37fa1dace3d1c12072474640df81be390470681c91d21037e06f81b1036e38ba144cc2523d1038e21d83b4813f21047a9408da0d6023430686e90e32152449d408d9662023487a809f011a05940a1802517fa02343d3809f120e4324150816511de0a240a1802b049235640d786e920d6183476286ff0e3246c4071802d253226542b98df71a9e354467a8cbd006e054c20f48ef8aea038a3d3d1d721e90a2683a90f51d3e508a071c09f01c603a40468165184a050a071c08d02ca027c38c86630dd22cc483581430c061834a4b91b123fa1b2c2a6893d01c50236144808d0cc6027c07491a70f4d23ae0e081bd1a891e9e074829911dd0236598809f0dd20234835860d13b60a2438c88eb0ae6258c4e887a7139127460478e889393027c14486e9221a41ac30688eb166215cc4b1808f0aa2023486482a119b20e0c840807113a227245408a4b08ca0b8c53583671db9274637487190d8e4df24e4c09f166223ac2b990c905421ba404689be92c72cc404f86e9011a276c0d990c905424204144896313b2274c4e889c907f60b8c6b18ee708de3b924b1cb31013e1ba404689db21920a8484082890366258c52582e313cf368473a496393ce258a475c09f13b61604331854d166223ac25849db813e039c0b78289040d26fe4f394e529c523be374908120d6335c30986a506ea522a467cf231bba06947414225844a169a439c0d101ba35aa144c09f23f621cc1448549013e1c6473981f3011e469c996807901d21ba446785610d8e4ec2439c09f23f6027c14488eb18c50a262ba906b221a078c30683b10c42027c43980e70a92475c864871915d602a44608029004e00944738249098a23bc138917704da33fc18682891de523be864809f01ce1524575887311ce18844608b310af20a842988e710532341c4df8f691b2a38b47bb8f5f1a1203443fc48eb81d61602439d1d703d24acc48342899da639846ca8e2d05123aaa3a3ce0d1d22074c6aa47458ab22cb232fc2cb013117b61b38fee8b73035406b8eec821b04343a244db8b723a0a1eecca91a8e3c0c6d843b581ca12c21b7c32d0da20e021b6c02d07d90cb626d838085470ec4a5d810d8e8e1ab4898409fa0d6027c3668b31021a420419683530c061cb42a486130cc60aa432f91cd200e03b4151432d821a027c366832d0cc61ba438290c9087e09b411685ec85eb33940d18da2821b027c36685491662420488686e90cc60bd48918379076a335c102856102190c2e2358d3885eb027c83586130c061ba486486630a9a1b341538323044e08b42f68704814f3324665409f85ea027c0538549219244343319081228e4244835860d0c061ba438c85610d8e1cb47cf88ef06da139217ad10d013e029c8408b310cc60bd4086816f26fd0bd60f1810da39a401c2c040a7a21a027c2a4906b0c1a184c30190c90dd21c64331810d087e1bec8de80a70e5a)) (q (ReplayFast.packedGroup 6 0x1afc1c282fb16da156483287d3181208c414b45cb8b96192c59083451325192e325838b23c222443a886df0c92202c411855926922d92325c56307023c9a28ac51515d9172e58c8bef13250c5e18b8b4f062e2f1c4d78bad15ae1b7c44488911f1609dc7f88b2c8733171c43a8bbe862f04ac18b8b51062e2d0c18b8ab316721b7c55a839513662cf436585491e862d2c1d38b0e862f0c5c5d78b8b165e2b641cc8cc30d9615243f18f4320b20b0c5e04317862e2df43248acb199a2c8218bc3b7062e19242e586df2426208a2e5c5630c921b7c13b83a1111222544488f8b19864f9c48a8b14862f0c5c365854907163d0c1238ec716322b0c11a8b84862f1b7c4ec83170c96208a28bc6550c660bac69b86810b8e124c3f845139b66537a05bc7d9047a42d47a1854f11ce21dc17680b710b90c5e5628abf11ba2aa2095c12b062e2d3c5e191d721922efc59688eb15ad0c5e09583171686475c8648bab17522b2c17183af16410c5e095831723ae2d348648b4b011a091c59c83fb156a2c3c17182351d6a3b348e68412862f0c5c09543419bb62caa18bd1d721920c5c5c38bbd1656376c56a4317a21a0e0c8648071011a0c5c1a085130a2e263c6ed8ac68a2f2c7455589271da9144e594898f172d0c5e8648cfb08ba171c1a38513062e21d442788ed0ea23a246ad431796520bec18b8ad28a272e1458c85bd15850d061a085130aae50dc48f84651551144e55f88eb162d0d0658d898f16f104ae0958baf02562eb4095834116862eac7578ba90dba208c1a2c55916c504ae0958bc702560d045e2834516a1126e2a486cb0c4a21d42e387030e162db435583470ab2442c6678887021e201474b870c868b2e2c5e08b2f16e60d145838bbb0db2171c43a884f0ea2483c1cec55916d90d1635d9175273e213a095c12b17860d040958eaf135e1b7c39b8895101a2efc5c483fb10a22daa095c34102562d2c5a687dd112a203459c856307f62144599412b868201c40958b87177a2cac69c83fb125e14543af8bb727562c0a095c6df1d5e189476f8563201248e4448868b0d1a1af43a8920f0ab24024449905f0faa225440685630dbe2c541ce8345246617fc5b383fb1342144c28b849b0b9a172c0954edf8dbe3cfa42dc55913250d061a08baf175a2d0c59086e128223c4435d8f47174d126636d8822868312641a08bc68e133e641c393e710b50d065a88b8b178a0d045ce898f165d0d0631289a9134a18fc37586cb0a922db42ac9137092a1194443888515b2210c3ea865b0cce171c3849389165e0d1c11886e705f60e141a0498f870a50da24cc499169e2f0c4d786eb0dbe18f439b889511223e2c1c58b8927ce2dbc4c78b6a96df189c5b5498f888a214ca368ede893312645a687dd0e9722443a8874a8fbb402459c474ba41e156459945038c4a18f480090c311221a3486344999dca126436f838b0a062e645c386491365140e312863d21861af435d8f4717291266772838b0dd6152426386cd0dbe3d04324856320123e1444a8893112222640bd817910861f5482f87510eaa202c7a78625128e483c7a287dd0d161a340cd8279068a140c42283cb069a0d1c1728e8d0e12263c2e3923509322dbc3a7874b0a253d3e5db8f47845a53b27a2d20f0ab22c527a0cb870c7a3cfe5f788229dcb1b7c7728f11873a0bec4869411268e21fc35f87251e0715645764ee58a2a2b9276fc65b15ad0e665ce839915b135b632d8d6c884b0bac831946526b647ec7d98424825704ac5b74c3b869230ea76ac55708c90e661cc943688cb0e1c2324b73870a2dca769c65927113b164c6870a9d73190c8334ead81a24cc48be4ea99e4238742848f269d434dc46d3cda722a9214e31388529d3712d4704472f865a1cba74cc2fb0d8a45547d087c891bb155c46e45e38d52178a5b9c2fb0c4a1afc1a4902d16e642da74bc3df12053a3637586c9244138263628e0898ab31546214d658caa0bac9b64d479bba359474148718742351c4384e8b9d2e39d2744c551241d3a1605e8e8483570be40d591488e7b0e2c882873c9d0b1984173911a9c4f34747138f22980b311460281a317b136ee3638717017a40d46dd86eb10ad39e642c81f2803f0e1c00f430387020c0c111833286bf503c7c6835e9cdf1c047504e339c9e3a0c6b2819b1bba13b47914df79d7207da699c50f1e35004e06780128c231824308867a90bb015c42e4b119bee2c446994e059c6607247024e67a4a642048ee4dbd99fa381c6de4dbfa41e449454246b59cee36fc1888e668bc71a8435a86b307dd08a664782291cc917862f185e1010539ae21a83d29c07254c985467f9cd6380c33f4e6b8ca6123433f85d710ad396627d843521d9395e24390a10911367621c8cc4875705440ab815d1b390e961d283aa9c83030401492f69c7b1bf4973411582ae04521e1c3c31db91e66496879924d906ee79d81bb1c5d2b6e0438ada9c7322448f04e03886612226ebc0f518390afe6eb82be95bb353c56e4b5396a645f2675ce031e3d06fe0df8ceb1d09101e2ed86eb080e4302112c6370449389e0d38e829baf3c4426684cf1bad37be2698dee87ab0f5492d48c38a16230a538c6ab09f127b636f86e113d921364268a7096ab198441a45bf8dd616fa538cb2b16aa2a82426cb2b073a0ea45384847908e) (ReplayFast.packedGroup 6 0x34dc5ad936d2586171c249835b170502be5c88b75071647845cc88950caa019482c8d370d2e2e5a00bc109015e0fe42a88baf173a2c1c8bd8b8b0c7e0abc08986c5134a2db43138445092a101c5dd841117820fec37186c505f21c549d687e10f36162408992a10d3621ac3b187d107c209ec13c81ab22aa537c0bc8016882318d43638410880f0f8c4108918815f04240d782af07f21544203838b015e2bec5b18495088a08645c886c70c7a198c38b811308b6086c3e68895122240741a3879d1751116e5b18b91174e32841f18ded27fa379a057c38b0dbe4024057889115da3a6c5af44118dd6174c2e1440796fa0e2c36f900116ea2bcc17fce9b112102be313838b26d209e413d8495088a18f436f856320121d4c44a8045100a117c057817905fe1cf21fcc6c70e5d0b9605a82e524ca157c4329045262a1b4438b8549244612f427e8321064a13a438586eb29ee24242bd42e5816a157c368832d24c902be8048895108620342b186df092a214481b875307f20b9484380ae8437125422d4109a942042410d8ad887431b6c26c4109821252841d08b9d17161934a448bc5175e18c4a3d838704ee1c5417c86c5236e1f8c3f087c7275a32cc5e043a1a9420424203841107422eac5b184b922462bea25cc2f9236e1f8c3f0946f0f96144c5d343a1874209dc36f856323c221c44488f8b1fe2448c5724411880e0e845be86df096a10448918af288231c5474c8b18880f2dd45c886df0ac621c4174d12315f1042649594a102122b645b6862705c62e2c24a870910c219ac2e382e926f62e72174c70910064c941ef9085173a24645dd41098212086e8918ac315960e2c36f900911222b1c74d8aa4821324ac13b83a105c641544309123043640dc0848b6284372dd457985f916f904ae13b83a1232904265ad900911223e2c55d821b15d902d605a8b4f02562cc408442df8342392a16dce831a3a06647274109816a04ac16f84b9094e124c33080bd021213fc113874b178d089e33086eb279a101a084c2db0ac212e425184a90cc202f42bf854f0b9621e405484111ece4cbc113892900d60422113c2e91b5904260c98ce3021233441c08977044e0cca208c411007e165c0f945cb8cc21bac11e93cd12f113fe49989ba82f71b340bd44b985b602f42448561206a112c1798581080e52a42bd44078cc2101c11e89a687b3348479c81a91bc50b7e09580b505bd0c0e2e78ad685bf0b6c460856115ae0e1c1db8f3884771bac2ee823b25190b6e2e585490d961a2c181820504060b6c2bb82df0c12112c4d1857709461b2c2a48c7d115213e492d85e70b461c2a16fd48320c2527a16dc303040607f42e5868b09721b2c2a48661017a40d45fe84890c32215c1fa88f701020b6c1ec81fb07060b7c5e343d9a4be47fc35584fe85b7478c0f1824505b50b7e5e18bbf0e961d7c33282de8607172c34586cb0a92198405e8737094621e4181804f0046363a181c5cb0a921b2c34583d908961cdc25480bd0cc2128c43c80a909720c0c8f18ca907062f1c2498661017a1d2a181c44b0c2a182425184a90d96152405e81f30606497c35686ab09fe312c92d8381045a356419943d9817a520ca4f88f70b2e0f640f9925f09fd1d2e5968b6b17862efc48686270c7a39fc43085c70b9219b45dc82dd02623ecca264737817a0bcc81a8bfd09121cdc47b86ab09fe497c0f980fd19fd1a2e34585ca8e6f198405e90351b8e18649fd8302847b08f42ee93888607186433080bd03e6497c8fe91ff12ae50d403b83032726312a345c6610dd64f3420384b90d96152405e8bc7175a2cb41c58bc30dce0beca70890d16de18f42fe889110c21f547c590f702ea1cdc0f981290d160d0c81a834727d51cde10189a705ce08f4a26468b8c3219849e6858d025247f4899895728c62c122e7cbc717722f0c3e28bbe8b9712dc56b82770b962f1c5968adf2465172e32c86eb04ee0e1c5e38bc3175a1b7c8008b6f05c6338444a40b582562cc409584b7016912e625380bd1b8e0bcc4a4867f094a0bb225bc4a705e60d164a489b0816b0d1405a8bc4852f42f483d85ce816b0d145a88345016a04aa0bdcd590e0d02d65d78297055e02f459785cb16da156489b887f1f321b9c23381af0d1612e425b89a9134a4edc828817b04f21d343b9883b016a15bc6cb468b8ab244dc43f8f99110e210c17d8625122e2eec82885fb0db21b5c7a385c711ee199c325c4930911172e5b98b06852f2b644d28296868b0d145a68b2b0a2b216c5b44345868a04aa198c3950661140e4738702868b0d145a1874b07331b7c6b19000868b18f41a286df0732172c05e86610716503480085030d76208c44a88990336156482c8755079614545b28b6705ba1b64a2685c7046253fa1a2c34510fe243459043458c4a0d1439245cb8c7a1b7c1c5940d0d76208c2ac85151e8e2d921ccc625061e485443f8f7d0c7a1b7c1c58ffe862f02f4742827d09464d3c244823127890a5e5e289a9073a1192095c12b24a604ac18b8297178e2eb45c48b4f0716478444a90590c660bac69b8c9307310a5e14b8b5116862ce458789ad11221d44a528b32852f172c0ca8baf13562cbc4c78b9d052e152436582210caa0bac69b936d26924d6c2f585e9095e25f49518d59023a340a14bc5cb175e2cbc3738b070702))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d45e3863d02563fec16e9067165904ae05a8bc70c7a198c56b8279165902d605b84b7035602dc03d812b016a07dc7fd82dd068102d611391cb10fe3df40bc91cb110e210c35f863d0c4a01ec05b80b507060d141438ffb0cc20b74270866d09260b2481a412b835602dc03d821b160604ac18c8baa8257228c118812b165622143ea948c843701ec05b81ab0436089e17f937115c9086e35f91cb110e21fc4218f7d02f218f431280b507060d1405e8ffb044e0b746fb82e50cd906ae0d580b700f612dc5e2821b050e0eb47fd866105ba13840958b6d17822ebc44385590dc618ec82c8d09062e0b962498948835702dc03d86590dd64f340d582e486b7102401842e5816e086c25386332499086e5838ad9178a0b948e5887f1efa086a1a2c39507222aaa1a0cb03177a3ae459542c9964618f431280bd0256221c82c88430cda124c42b807f062e2c048338b2883ef2c8c16481f7282e2b32164c8930faa2b545818bbd05922caa18cc2ff03ef1b7c6a89417155d06ae64283ad017a228c113823f035607da172caff159e30ec592421ba94e2cbc61d8b068357062465484091a9902de03d803d00f602dc10d810904362f1c5d689af178e1b7c56b9449112a210c5c48b6b03560a041bc93970c664e441308b2d074e1f645df421b978e26bc5d68b8905ca0eb41438b05178e19245b58445165a26b444a880d08ea2f1c1c8821b17850b965828bc7175a1b7c5c48649135e2b5c1ca944911261f5459683a718122efc11887d904f32f1c9a88bc2835745ac5e140b780f602dc0d58baf021209e2161c5490b0509e656c8b6d0ab22e2c0ca828106f221249cb8bbb165e062435d80c70f9e221c5e2871f20b218cc16193911782085c32793631f96171c13c41ab80f602dc0d590d106f20e0c18c88910ea23c9c2b194a516c506ae5f78b5b16fa44dc36f887f1efa505c5618109875a434205bc10900f62ebc5838b8b0e362db459781ab15b20eb45b6910b110a1f2c5979155173a2cbc17b8b6d1356065436582e5178a02dc21242e58d96442c443884320b226ac31f9037092a126c16e8e29178235b42e3865b047a1bac28141ab8692442c4458755110a1f2c4439059100a111431685590d7e1f3c161838d178a2f041e383c9050218cc32782dd035611849b6410980f60424172838305fe0c66324900904ee3ffa17fc89311221f2c3a8880b02560bfc35f910b16ca2c549ec804285cb042432482e515f62d8c885887f1efa48c459042e5a01222443a882e505ff529457642e5a01222443a8812b1016225440685630dbe192435f90fd221648e42a888c116ca17d423a8abb0a92177c20f83951e161c2c78788fb23b104265be86df15e61afc1408bef22ce2b0c1d68109170e18cc831946505d647ec47082a682132bcc35f8bef0e4621fc7be810884f318cc9c8844f04c20f5c2e042778dc22c8210dd00911261f5444a880d0dbe19248338c0905ba08c48fa82d1177e02ac4d083fb0cca11da0d5c0a103460c641534179a6e22c82095c12b294a2da2095d20f23963c0a084d371163102d636f90c280f7005c5988065816a005c0328109168e18e47f6807b22462cec5a28ae71d422c32084c63900f6448c7f68b5115d22cf45a68b0f1b4e0e62032c0171662019203dc07b28a5019605a8065002d01ee25382f3094a2524178406580ca01ec5e28631104a129c4d5810880f701ec3188825094e0bcc084ceb71292264203dc07b00ca2eac1c585f928f101ee03286391fda2e644b884a706890196891806502562ebc57d863d07161b1c1fc8551043244bc0d58acb017a511c226817900f61b1c58f86db021106ae13b844920aa1a441d0412b80ca12d409580650d8e0fe458381ab15b2198405e81950e2e18e4a23844b089a05e403d81950e2a478c9fd8ca90db60e0c74c8b2e835743541a48b2e82571b7c31e83f90aa20864084812b017a511c226817900f707cc92f807a82f302f42ba8577044e215c24484331d8901ee1ee80a9231601ec03b8dba82571b7c31e838b0bf23ffc5768aa5112a224c44c862705c60d7c8c88843103e1d54095868d27ea0f2c228819709b904260ba8d4f071650b2032c06529422e42032d4a100ca52845ce8af90c7a1b7c1c582f9089217f456387d504fa2c7483391691811005e05a801702f204249298b4c82f3005c5a8817905ca005c05a8b3d16862ce438986df096a2d340d58b490d3e3eec2658b4b0b12010c10b934915d21b148798b0e83572ccc2228447096a158c36f86c107c615541bf851715d22ad46ae8817289105e61728017016a2d4459c8b430c7a402444a8f89100a154459e8b33088a125410d89191691005e05a801723ae04240bc90c924a62b545d58341177905e60849253170d0426331808d21921c5c36386e90c4241ac22187030afe160c301860d23be12c489c909300ee4a9440e84e50b4d005e05a82e5002d019618682e8802f448c084801700c902be36f838b05fe4782032c3f90aa202bc5d780af160e02bc38a82f9173a044c3628bc516da19540328bc105d6162437192c3289e21aa057c0af02f22bec5d58b63071619541758d3726da4b0c2e3849306b62e9a0bcc17915e60e2c8f08b03112a19540329059160251cc43a4179815e12d436f81790716382471c4179815e2e1c32a838b05d6) (ReplayFast.packedGroup 6 0x52a4a4b88411182126c44b8bd7180632ec6568ca316ba2fac06b84e8834708640bc834118160f7c30286b30e1a1a842bd928518d505e610c86a90c1a181424b85410aea15cc3a083a11082065460281a30cf612940bc41a3892e08642ba83a10e02068c6ab44a583462fd224bc6b318160f7c38686a90c0a1a8424b85770e061c1c139816d0ac21294022820524922544293807a89bb36444cb44b98e0602ac252c16d0c1a18142528fbe892f160c10c86b318160f7c38686a90b1618142c686a10e061c1c4c18c1104e6424c64e84af263a31840208ba30d521a84381870704e621f46ac8be112d5124619182a6843312e42a4854f09c2048401292db09ba12e42a4854f09c204840128ce30b1a163c2a094a9092e2cdc306861523f602a424881f30366086407588a1013e2f8c53d44e189ba12e427c84e109ff4cb42c044f989ba16342c784b90a8252a42a6854f0a92302c354860d0c0a1a84073857920d6525c05480ab15d647ec46080251d622fac6568c031976328c9c08b5909d310843fc8c1889c331542a486051cf5137625c84d98a92319225cc6b30d5212e44b3852b0c1a1a8426e80e720d61c1c10c84d889bb12e4996858289731aa430686b30d4241ac381870704e612e4073816d0432254429384d981563efa25cc6a10d521c1c38186b318160f7c2c184b901d6260c10c8aeb185220b2265d49718d5130612a824f189912e630294970d521abc35085e30e061614383843d04e603ac57588c11faa3152224c44917a6310c0d08c20896f230464044a5a6fe1a04a7c449b918230cc5eb819d1805122e330899c88ef008c034812088c303ac90b41a39892301c0d1829917b5112665e8c33034e2f4219dc6710ced0ce619c833b0891113e2ca8d0e886706746d143a195de30fa1a0cbcf15ed0a0e0138021004a0a0c4c342bf9d8e384471041f7877207da132c3b909bd07de7438de3032e395209ecd6f1c2e0714725413b8da242a485740b580f201f493b4045816a0994022816d02762fc4679413b816a1bb4132804502da04ec2a082050632013c09e81e703be07945f889690b621a94a0081f6827702d4132813b02721bb4022816d01ce150418c81e703be42445f892430b621a8c35286c90a4e50041f3838106820afc585844e868315dc3418edd1e3a3ca4a04866517310c663768529073214ac0298a49115109fe4b78376829f2ddc32b870f08660102022c0450a8202d2053d1fb18c5011613280b5008a09bc1a083990a52014c2c180f124ea10bc04184770e2e1bb438186390cf24a5423d404584ca02d42c18045009a039423b8cf304e610f446d834119ce120443d84b10cea324a022c57f0b0602d4132813b02721bb4230850508ee1b1c6798273087a0d0473c92290a5214ac93a84c108fe01140fc823b1f561cb42238c5b0ce9011666a83190e2e029c9fd86310e5218d40a78c9104fe01141d08d15049e4f7223bc57f016a09942b0813b96ee04ec32b44759932103c387446184ca118411d91a688c3099405a857f23f639e41398460827704ec5f8446199e6195c2b0425384a6316222fc0cf1af907de1c08c89043607da132c26508a202d222dc0370076379a228c6ed0a824482224c33f1d75099605a82650892013c09d854110aa1c2c13885b30866269ca4e4449882202d2132c0b508921bb42a084110e0e077c0f386a528020e04132444f9baa392c0cf8f0c889b3c8c68e81a91bb9112e7278ddd033e3c8a224c0b50a8237a42b0857e884b17ac4c24317a65a136a02bc057062d06966e88e75034a3bca15bc2b11dc23ad415b8d6a882315046f544099dd235ac7718d891c89101e3058bdc87df1c5c0748219242d0f8625d83ef09f2517c29443d781d64e4a1dfc455189d0e866808dc9034639b218cccfd06310dc61a48b1c851b0dc435b828c87331a74351852a86bf03441adc46f22f90c5e13e8317054d000e0238002827301543768138868304ec1ab43318a3a262204fc09f08d611bc6c243199c0e36f40a88d9a862f446c7f282d0827340cc09c430388de360a13fc27f1cf9004e0098ef8808b011c0228d3c85ff0e44370898b24610b962ed868885932dec61f40139ade385c0098ebc85774514093916f20f24ef215cc38b066109fe6ec81a31a2d06ae25d945b27e104e6093812522de04e205ac1ab016909e6151807a83ef07dc72742659e1e3bec1df8edc84c3059c844423b80f2266a113c16123fd086e0b3929c83ef3cf46ee41ab807a01ea05ac0b5227601920c3c04305264b0a019c03300f505e65c38563175504ae05b913b00f504266d68367183d02de0558b31016d02ae05b84b700f602dc05a80ab21a2212409583ad060502ae05a80b7021212dc05b80ab00f5042605a80b700f6042425382f3030d042603d810900f621240958bc502f22b620c3d3970916061a055c12b164643441d6812b12960e0c4248fff112a22443e3905910861d444058bb715a22c9c0558bb4825743441d6812a830f1c6c1408379272e18cc6e1417997822eec40590050c4504ae32c86eb279a43449cb8187031207bc09585c504fe0d6a095c3790502196437593cd06020984132851917fe08ec1aa8c7d1b8d02d605a80b7025612dc5e1412b816a04ac58240ab85c608d415c82bb203602ac2fb83f50c9619b2095c07b016e)) (q (ReplayFast.packedGroup 6 0x15821c7c89f0b590cce7f482cf05950bd62c18141094e124c2b086cb1e860bd4199838f1456282c50b83dda32628d21c7c493094e1b2c7a182f5066602ac1c78a8b14ea29f48c98a92871f0e5c0ff83dd1d062f2c743433394762ebc5c58b0716da2f0405584b9088a442c32283fb10110bd625684af044217ec0bd8d5924be1ab4355870b06663f44386866f0bbe4a8c14841418ac2050423a85828283050417a8551146e144c4f742f5828228ea0b9c5f313ed05060a0838f015615442c841418156160c0b99481028105ce05585830952128c1ee932d202240a43a38095031a03f417a84db02e62f2a1eec4cb01bd050635480df220e05021c7c0ab153202ac1c741739ab21c2c0b9896c85eb368435082f4871f2f1459781ff29ba0e3c7418b071d0e435c9cb83b8828305041ee802523151aa635491350e8d1aa607290828d4307547fe469b8b0611d42b0414f8cae37a4139814e88eb1a6c005cb770cae11d400580548d3712a436586ed16ee195c6f48db711b50a0e25184a906a90036006828288c300342304699801a2cfa19dc00d06750f5e00683d68d2f00349f74331801a0cc210dc00d043509860068260844f00341134693801a4222278c00d09e1197e006865e8d2300348ff4291801a0a42272c00d09c91a2e0068d7e859700341654689801a23c2147c00d051d0446006811084670034119429d801a0a72340c00d1261138e00684e28cef003449d4675801a485a23dc00d08f519c60069498818b0034062466d801a261a335c00d2779026e006809a8ccb00349ad432b801a0caa32cc00d0e910246006809088fb003423e464d801a4a72325c00d23790ca60068328863b003418e4123801a048a31dc00d2535148e00685228c6b00348964623801a47f230fc00d2361186600691768133003404c4615801a3f72306c00d1f951826006861e8c0b003435c45fd8c4a48d21aac6ed02f5002e006870f1bd22ddc32b835306aa31f423a800b064a32222fdcd590e1604744c845f583fe3a422f3c00d0e361b2c6f48ca716ed178e5bb8657220e11d22eecb9927422b1a13fc6cd060209fa2edc3a3127e1af42fb85fb0d25174e0ff88448b9f2e546178b9687370e6ca1b45cb8d7628ca2e2c3952431137626e8a3e8aab155429589dc8b87182c309867a87e34e9c1f84591952e164431e920f10fe3df49188a648b83519c5e345af8d261a1c346942e87431a641d0452b8a5627522d6cb7d0ace29f22d3c5631931047608e817289bb13745a545958c7a530c90744cb82be132a2c8cb69152a271c5d5458f90fe3df42c6d37113dd144e1c885128b17441c5bb4563801a05a48558e3c8a27144c51c4555947614ae2b38a2a8a33405c4f04517a462298a289d20f10fe3df480092511aed140e70281b7037a37ea27cc6df14c513a600686f70655138680293ae8997132c1ee44dd917211944f144d992b20e2c4e744cba3f606cc0a293bf028d053e0a78de8845308a496b42f385e63102164c45705910e960d783a48983032c56d41b98c8206e225cc505129d08f632d823c896f141466f44a5806a24da24bc15b0b5d112628487ae87431b8c41343418d4622a2164c0d71285086620e8bf2800306a400041b9870e3faa0d1c3a31a4905e607a81b918d10376078843b032101060f29106801b0034020857902f20374006417989b200360068aa700a6013c24b400d808205e40d1800c82f315e40bc41a3808215dc0bcc179034603762a080dc834713640bcc6a10d5205e4383400d8d5e178c0068605043105e602086a90d421c0c1d0860d20d6185402089971b22121c164400d808205e42bc800c82f30d0400640dd8c0a525c0bc860d0a9241ac224400d9f0e010400686a90d423524383400d9f0e1aa43508707008203742528299064a003206ecf870d521a8438381a3008205e42c68591132e36443dd84b7061a0c94191926101b912de02084a582da2fc2224c8411182272465d40418082152422486050995126e0798142859305e41644449808215cc02083418c1a05e435485410e822104164c9c91981010635486a10e0e160c16485830d66302c1ef870d02f2302c354858b0c0a1634350870313060104608909302c6327493a8c611746282451683e314410b260b48041892605e4354858b0c0a163435087031306171c608827321263274257897d18c2010445d8aa71156229c45286e316c20fec22285ac84331cc425b41a3981610842118caa801b302c65b842302f2302c65b8cb1180e00345ed40dd98160f7c65b926f196231bc603815701ba13043ac419584da53ba0bccc0b0c1a181410c8179068215042a4854f19c62cdc0908025034615d42bc906b292e21040ca88c1015650845eb8cbb195a3064619889f17d6108422a81c91d59068e35086a902f20d042a48ce3166e45bc2a6854f0a820864306860508920b240d185730e82220c42081950ac2492403d8d57113e342c0d98a7c86830d040bc86a90b1618142c686a10e061c1c4c18c1104e605a48498c9d095e25f498e8c610082125e5d18980868315ec0bc86a90d42160c38383a106821814350855f14290e8635086a90e0e1c0c3598aa709ba149a1a0c5830d421aa4383860d20d612e20d1cc45186a06645ec41798432302c1ef86b30c0a16342c7870d02f20d040d185410af2) (ReplayFast.packedGroup 6 0x14d410e8e311dd102fe13882731db209b474e82671d6a082c0fe8551034a3744901807d84ce09c475a804904e63b64639826d1d3a092c03c80810aa21ecc3c086350b3a197403e8dd10622046c7ef88f9098e391470983d325ae0fac04a934303d64e8c72b847d050e02fa03ec07d09de51dc9b0465d83fa15fa31ac7b30f021edc418815900720fcc64784c71dd2046c6e884ef0c6a3bbc02e85330a0e3bd210ec27104da3a741338eb50416092c10e4635898e13bc7778535883a086497785351c2606bc282815e8b9f238c6a145b1895e49a22d0d2530d7a1c440c493d529122db4583862d0e4e22142d08bc122062cba2d0cb6d0c5a26ac583864f0dd616845dd83e3120a28ea0c4c189027f150409f85b10b9e1c2c0b686cd0cae33cc0228399259a42440f381e50d060b442bb89e1118219720c4c541027e1c2c2e7816d0c6a150409f870b0b9e05b437684ad094e12bc4a987d9031118d69bf86828c032a0c57c812d1639173e2a086ed027e16c43518aa30af9169e1cb89b28b372e6c2e78a82827f166c2f985e90bd6150409f86c7073215f44af94be827f169c2f4859b0be617ac2eb86ed0a8208843838d5b0bf625842b09453027d17ee2f985410af9169e2f985e90bd6175c2a089a71372160c43d897c8b37166c37682212966169c647870e8b4f12ec36586ed0b4d17d62a88e0b118117ce2a084e48be30ef44e9413f9b9608cc0b0813f212a21521d3c9f5148e28c450e83a714811706267853284f301142ba852900f609e48ab80aa8b7709e418a45ad8c461d9a2c8c541011915f6005857e8a27106c22a85bb0f7913960278ec8899342649eb41478c46051a1bdc37b00890f1e35d935885ff189c9d742f985f20e2c31e8349121a26d417f87eb29a90c5626180aa825b0ea437087110d7e0bdc1a483c709ca202c39087230bde17c47ff82ff1126226409687cb0faa21bc3aa9187062a52349e38f9504aa082c10e84c9234a1e9a272c3a90dc2221443f888b0faa3df43aa9133224e06f47ca43c786921afc83383c70bde48dc3f644dd801615f226cc1e3272d13467c587510c023582265c6ed0d9612ec30242b985a21ee415c4425884a0e9455044c3808a271403242bba3b252ca15cc2b9057512e60a880f510ce133c64a44a3949e0b8c550448d97922d4223ac40705a91196737868288c3194c24643a5874a2f12212c3a5151a159c54a43a58ace2eaa1cfcf3b1d0e06f4710438f908e0e7c1d28a7286c3194c47a435d871e4c6218bc00b0a921c742b042f38c66183211fc4c3047e0bca15dcab1070a2ae2151cf331e5613446f042838716358a13dcd650cca3dfc83141f790922bf20c4cced085e4c6c7619404830f1bb44b986588017002c0c480af23ae43240fb89e113de28d40c39039205e26e451583b1142e376c4ff41f7a2460112057c1890016157c13d8283147626e450b8a23227627fc0fb8a2b015e448c4f242838312002c13d8045249607dc032427b831206bc005855f050628ec51b8a2313de1b8489d89ff187a0bec9b8889311221f2c3ea8f8b224627944da8ff10d8a0d242fc913304f60c540a587968507062402291230015061e2c190c90e2e1b1c3748b31088641ac38191df2902180c8498bf122720c8c0c393f683ef11a4a4e8cf3095a129c2128dca831304940c482f4830f1ba4381844306361392092c00b0abe07dc0c4812513aa27fc5118a3b0576448c4f286c508d228d42c486dd0c8621c485289e1096612d4a2a8d650caa445c51584ad1f6a22da092c55f024a2a645378a830e26448c52d86c505f20e2c2348a930b121b740c387e10f9621bc48884b5068e11445454187888e448c52d86310e2e26dc8db8275149a359432a82eb222e11840c3941d054d04960c7855f0506448c18b817707460a8c0ff8e351c7604941dd84d11aca195488b8e6b1c6d0a8e2af82a303fe38fa18bcb3d15d207fc0898b3d15d21b1438b86c708d22d2c18b86ed16862b747d48b0e862f2cf4599866b1e163e3c4cc8b48824b448c0c78e351b4a0eec09294550caa203c88b42bb9372315a151c5690b06129c5ba41f78016062415181f709b2002c4ea855f031e27fc511912313ca17e45158cf308a209cc42c80de83ef0a8c0c7855f0e2e0c5c5378a830716448c52d85f915161b1c37682bb03ed0c5e1cb941a854728ec2af8a99050715440ff8b9d16a22f241c4947b03570be4089835c8313002c0b1c37d23d618e4140916d27221b4c03c82692981050618b8d468017002c929869b0b06002c0a0818902c62cc4a4081ab0ac21ba438c86cb19f6117434888db01ca07ca0d5d10d2192475c1238b3103da07bc69d8175219201c414185510ac2165c67d931b0b8e278415181ab145e11944fe42a3948227d41b08a02835713740d582e31dde4be477441ab943628046ed89f28313160c005814102c601ec02286cd24861bc48648b310e32158425d81ab0c6a40cc9f8832103da10bc49e82da82c7475c1d88d8d05464acc817818918a639cc6fb8163228e137a17ac6e929150a0e0788e668283002c886906b1f8a160c00590c90282494c2b0948119f6117421e8bf11092424a0a0cb310017050451c856105060bd4055800b0b050a0e17a804501560a0c2c142f5828228e434d8141152e17042fa41418b06050425782f5029e))) (q (q (ReplayFast.packedGroup 6 0x3ba4235850f0ad645e443340c18182043c45780e3898e4b5a060cef3002a15ec0a580811c8a03e40cf81170f0a20dc00a8eed02de3bd40e48c970ab60294282850f08a634347748ee301ce399447782288103085400a80811dc603046e887830af5030610a8ef3002a3bb40718d6b0182052c07a81a5030908560718d6b0182020477180151dda15d46078ef51dde37440e98509084e375a071c0c1002a3bb407081e123f6225c6868467262e16e46e8814b01ea038c774841b04e20854779427188ae06a424e8fa3022d085600a8eed01c63ba420d81e101c24c5c6e880f5018215d40c78ef51dde143c60e81d51dba0d9c77040e3923a31cc44b866101023b8c2428835191d03060408ee3002a131c85c8dd101823bcc2678eef086e038c48e88970cc24c32071c4c72172374477a80811dc600547768d6b10e635ec07140c1a17237440408ee3002a3bb42ba8ef51dde109c0608d6b10e61fe4071d2d71dd1030607081e1123a225c3308cd3261902061ef80e3010252542ba88ae8103038c6e8814b002a3bb4060821504e247ec68685b900023bcc2ba8ef501023bba138c0151dda085406084211ad621cc24e881510221fd43b883e5002202c40e98ef4842b119c44b8d6b08de3bd20d2c1a923564c22071cef52172131c00a8eed018210840f78d6b10e6074c23792b4818311540c2401581de15e42bb8ef51dde3bcc0a8850901823b8c266842301c6394c6e88e45034a307400a87f708b20616a188d0c81833bd42bc8eef0a1215dc7798c7304e20f440c28dd1099e325c0718e45085650c477b8d0d237e11fc0d4809b097206bc0e980c11ad5061613883d10af23bbc77a857701de04a40b38e65030a07bc61392f71c8a125c3798e53206610ac1f385d51ded06160778ef5034a059c13883d10af23bbc28481510aee04a46398d6b042a391407c808b00ea51c43c48791040e01143ca87e91dba1b340c2856b064233d41ac846707c201ea10ac27101de059c732824b07a2014c2bb85791dde3bd463990b901fa524c26394311a1a00d4065844908563bdc6ad91bf256e367423f809b00620c1410a832f06d6064a138cef50af23bbc28481510aee3bcc0778ee9083a038c6e881a504e242e40f784c71ad630742998471002a3144414427181de3bd42bc8eef0aee3bcc774841d01c637440d281290a52142472280f9185601d43c887e90ada2a2c39a8a2b098630b20f7c0fd03c245720d2c1af262d038e28484cf01ea07bc4ba81d30352069200cce75038215fc2c08137003100e61e892f68033391407c8e7501263bcc77a80191a1a24d40448dcc80333bcc73a80931c8a10ec77a80e3003203ac01c827111b23ba402988e684e339d40668237a3f635aa01cc633094e3bd47228e75025200e42ec81f5054246647748d6b019a2362071c93d08ce038c46c87991dd212046b540e381f205340668d6b18fe3ba42878c150022317a01ccef5094e18cc2ec82a11dd2236428780cd04e22d8c6b580392881006677a814d0a0a150c55b88c525d21e5c00c878f0f121e446b58085001e1efc3ca87e9030215ac2b684670716314c77082af059a0b3c75a823701c646d476c40a58b72068404484570eca029224bc4c71de63bbc2668ee3166e4b5c2944249834202247eb41ef899e375a0d3ce45026f04dc32e81a71ba215249cc41a783fa19742c08ef503de069c70981032359069e0d3824883df054c32e843b026e07bc04981c1092e38947098c1711f2143c3be8ee90f4a014c10080c91ab1125e3668c730a0a305c70980bb0a36148477089cd0c090f067778093038207ac6b580cd092d006606d80cd1dda00646b541ef861a04dc0f782491c26040c32e85412869092677081371f86374404981c101ea09244338b930a0a0cfc11d898d1d6a254c0b88eef117e2cd47748ee31f02497447b42499ba2054c0498ef303821e1c3d183931dda3bd445e89351ad6343404a918a83df0c3477a81a7826e02ec7098fc31ba2024c0e08c73047626340d388670a0a14242878eef1dd205c438086ff0df24b34447864b251e380c45785a51cd200a401785011449069e09b80bb1c2637440a980931de61e1c3d188bd126a069608d8d6a826f04dc1e081fd061a3fbc7c48bca826f0f040fe8fef21ca0f040fe8fef06ce3b640ac8093038207bc0f68d6b1c263bd406688bd0f461e943c3877d11f237440d290c9034e0b6409b857f08ce11c42828ce30a8e104c77441a7a192475c0f68e1306ce0cf475a91e3049106963b883b7055e249468c8d0c812707f40d28ef30336391476e8093034e34341e083671a3107060e08e13037a3bd20e0c1af1dea07040db81c31ad639147708103213202540fe85ed031514d688391fb188d0fc60a681531c26441c6e8427181b603347768d6b09060b3c483400d8c660032133c0e71f7e02fc02283251db9087607e820b811e43440c940bf82da039c6e894311c8a03dc0cf8ef31dea15dc2ba82071dda3bbc0d7804502ae109c18680bf0232394c3bd8e130ee207946b5887306b502fe2639495015200a41f840818a12313a03ec27312a100e613880391dc6116408d403984e2082c040807d043a164c1f984c7017e13bc01c8eee8417069c08dd1fb1a1900e613882731db205641368e9d0072099c75a8049049647ec68681a701a6) (ReplayFast.packedGroup 6 0x384c2bc8eed1dea028c29d851f1dd211ac04781df03ca079c6128b371c8a37440cf8a16811f02fc77780151c26023c8e88e44811f02fc77785791dda3bd400a8e130146147c774846b083614fc29d850502ca030c2b5883d0fe64c1404740c382ea005470980bf1dde028c28f8ee90a3614fc290853b0a0a3bd42bc8eed00323bcc6398ccb039a48146b586050d9a3e746e8819f1b5e3b8c5f68d0d2332437c98640a3817e3bbc77a85791dda005470980191de62d7472280c31ba2067c07b81710145061657d8567160d05c60d781e51ad621cc045846f159202c2061c01524be384a05fc0151c2602fc6e8925f01860064298857b01de005470980bf1ba204ce0a78b36825310f466240bf8a6200642bf80bf00323bcc29880151c26013c6ad8ef7085604a42828caf1c8a040c0ef90988253006477980151c262d74722819f0eb603dc3bd8793248206bc0f2817f011635aa05fc0191de602fc3ad8e45018600540408e1281870064298857e817f14c400c857f1db2030c68680191de6133c3c2883126663bdc3c087b3002a384c0b080e7017e10f44af8cc504da3ad474e831122e5030e00c8ef3099e1e1441893330efa1e9441b87810f66005470980bf0186017406980cb0b8239d46b5850503ca390477a85071dd1030e77b843d00323bcc0d480151c26030473a816101de257c662826d1d6a3a742ad855d0622087c22c86288183070410040bf8a6200642bd408fa5b20fac7714019802a384c00c8eef0aea15cc5f48e751dda374405f89e7018235ac2a0808e818307ac29a40bf8182006477785751cea00547098be91ba2054c2b98eed01b6070477a82010f461fec05f853b0a7e147c774846b260a4c0c45a8ee28183141405fc0191dde15d42b98eed002a384c5f48dd1011e35ac8fd80151c26006477785750ae63bb45f48dd1011e35ac95e89e71cea036c0e08e4501ee31a4263815304021e946638165111a10dc29283ea811f39d477a80151c26059404792bf1c89029603d80ab28660112047c153032e106200cc0151c26013c298800b0aee3bd400c85050a0e3ba492f80151c262d747228eed084e3bd40b085311ba200dc0ab80f7014a343407391fb001235ac439846f039a45f43ba877f0eba092c0478e65292a045a052c037002a384c5ae8e451dea3bb40b085b9033a028c0d7820503ca00246b5846f22fa4b243ba8ee30eba092c73240a3802a45947094019802a384c02785310016058400c808783be377a00cc019002a384c0278531001615dc0438e451a1a3bb477a80151c2605840518d6b01c2079410340a388de073426040879c8a0054709804f0a62002c2bb8eed1dea47ec6b5887308de022c0e680b10eea2e840438dd102ae14da043c0151c26013c298800b0aee3bb463991fb1ad6391477a81cd25b6009400c816109ea441c02a8b3703ce13cc7708409139a148c0a14019802a384c0278531001615dc77684271dea00648fd80091ad621cc23780871c8a022c0e680b10eea4b6c5d08025011e47a426382670a66057476c408f9ba202fc01b81571db23b7414f89df0eb9021e081808f03be063200cc0151c26013c298800b02c200640f291071bbe135a00cc0151c26013c298800b1a1a35ac00c84d70103040c0ef90e280330054709804f0a62002c77a85771dda11bc2139107166e23f40d784f31c8a3b8c22a8eac802b04a400a8e75003207040408eed0ae63bd47778509010e002c02684e5119601ec0fc8edc810f005400c80811dda15cc7778ef50a12002c27288aa8103028c7778427010e35ac04080151cea070400c800b00a611dc77484c70a1647e460e40a3810e35ac04080151cea006463992af09da3bd4722846f17f2143c7748c9f0cee10c40169296810f47ec0268081002a006468680a3010e3a2a051c04d0102005473a80db092605340e0801904021e9466380a325aa3b8c27992d71dd23bd42c188d9255e3912051c015003202247228087a55e002a040c0151cea036c00c8551029a07046388c6d1ba203d40408d0d188e080463487a30f4a1e1c663877d24f22e4c47c84b50dce0bdc36287611036021c6b5804d001614c45ea84d4810f021c05140819ba203d400a8e7501b600642a881c118e231b40528eef1dea030490f9267032e1e8c55b88d91f4e31a43b8850d0a223ba417b86c508621d8440d84d50186092c1a58ed902e2371404040c1a3f6005477a8e450182144428680f51cea036c0a681c118e231b46b5846f0266080463487a30f4a1dc441c82d90efa23a447c886d112240942b74133802a006477a80c10a1e3ba402985051cea07040948edd026607e418b829f06f2403c52e81130a922a1a099c07b031d030600a8ef51cea036c0a681c118e6219c3c687910f0e1ddc3f487a304023b740608ee923f635ac23788e90ae20e5477091c121ca0d9c022807b0d9a0cc2060cd7b046d02966e880151cea036c0e080190a62109c8fd800b1ad6014c7748a05118502061ad8d6a802b02942ba8eef0102391407c8ef50a120054776842703922af2052c0c11ba2059c77980811c8a03e400a8eed1dea07240528d0d01ce0614099850523f639146b5887323521e6439a8315040d0616776846f046d04ce0e480f90ad620f441f878b0eee04cc02d926d046d03060408e45002a3bb477a81c90182)) (q (ReplayFast.packedGroup 6 0x27658e8b3116ea00f4541809d06f22be204ec04f158e077489f87d50f3d013e02787571739013e511804f150601149c383790089013e58e81af1446013c5cc82d523d607fc9b888951122226442187510eaa2d7c1cc8627272e21240ba8b9503b22e440c3809d054a18e41e38b9a85ab06bc1be83790c022e6a027c04f035e0b541edc60106fa2e6a16ac379009f06bc39a8a2305aa0c04869817503fe111c5cd83950b3607641ed804f17210f6e366871b01fa192c4918347108a1bcca6642d5835e18042238b9a854b1834340865b16ea2e5c2e493ae809f19549b583010d9a0a1c38d863305e60bac88e82a51682013c03692b90c0a394416a43c197320ebe310859106990e8e1ac81af074605dc0c78e5487332be40228349278e2a0a1caca83163a18043708395167a0bec7a38a2328a22e5a1cac8490c010dae58e9025158d0d6e43f890d16390d56309860b01ca02620d8c2e30029008601081b0869f008426e434d804215f20c3c021030d02be01080ae824b0084092400b8042002a18bc021062d037601080dc868b00841aa427f804209fa0bdc02102f50d060108d48851b008414642e580420b92198c021134d0cbe01085e0862b008490841ad804206b2182c0211bf90c0e0108d5885db008417642f180420bc2173c02105cd0b860108d5a85b300844d842ad80420d02138c02125c908de010890080df0084037421f804226420f9c0210cd90646010897c831b00840c8418b804246e209fc0210559020e01085b280db00841ed406b8042239a034c02112b9019e010885e80a7008443b404f8042255a026c0211fa900c601080308047020c010c04d00a60084244818d009e008c464404f8042014c02689be804722cc02291230be60634459802301562342011c8b30be606340278023016e232a027c8b30be6063402680530042122405b88c88047013c2f9808d0dde063401080530046234c1fd80671eaa125446340678042014c02682370a1209c2011c0231165013e09f88b3031a2354011c5f3016d00860c688d1004222cc034806700d601b4022925521a224a2010c1f31272087c0f9813f00d2019c035806d1252062c1b384b1116601143668053009e31d401085730e5a0b62010c0211166019c0548c75008a1b3403480230e663344055852d0241087e0f9806900ce4ed20f9c8b300d2019c029804f03e615e42bb85290b76081a0c6c2e10042008c0d7818d043d0b86034806725e509e64aa8f76827f019c13c88b300d2494c09f871d031202ac10342d98a5202aa13cd253027e1c744598303127207ce16c804f009a07ca00bc3b1002d062e034806700460084026804f00d601b40c68e73125104fe18282e104f2008c010804d009e04fc0c581b311ad04fe17088b3027e01ea182c2e104f222cc034806700a60134103807b1d2a40e4182896485c309e4034806700a6013417082071d2a2594342830580ce22cc034820700a6013402780ab0a5215e44df42e185c224e413c88b3009a013c7398303827e02aa170c279009a013c10f81f311ad09e60118021227609e40c5806700d2081c16cc21f11a109e6705804d00ce01a4035913b00da24a402781f31166014c0278278859f3dcc97c8f6085433b0419e8efa84e30c0c7a842678caa11d211bc053009a013c711846f1a7d08a66af846d1d9d087e027804d036508568ec90eb09f6149c36a8c8e841b0e44528409f813e3d720fccd6908da3baa0e0c4b5046a191c2c482fb0e2a330c2de83af0fc61f841a6834f05c24164437889d20361b041fb85d083631b341828604834f102c80a41a583fe06aa0cec2a123b61c0a0cbc529073212eca3090b282e313cc1444091872e2c4a039c09100e5057e70d81b11d01057687191650de2188a09bc5ad0a4243d2091c53d0119046e2378d728207074422f40fb83362ada049c0fb0126050a060c69d14e102fe21391e48147315c51d40878a121da202fc20d25c5016e1868044803b1bb43838f8110a900661a293e0802b0054709801d0292016c77781571ba203ec0a1805f0032016c00a8e13009e0074777815d1db2356c32b405f802a384c00e805b1dde055c59b8dd080b7007400a8e1318e6016c73a815902a63b646e880fb0146007402d8e75002a384c0a98dd101f605240a1405b80be391400e805b0032005470985791dda3bd404381af03ca079c6b58ee1235211bc8be87350ee61de43ca87e90ad6141418a808f973e0602043c01d002a384c2a0815f248237440aa8ed880bf00740a480151c26017c0438e7480bf023c28280151c26040c00e805f003231cc0ac815307e20f0476c8dd1014714ec049c5210a36048a047c0151c2600645ae81371ce9007600c808f1cea069c00c808f1cea024c0e080151c263bd405180c31ad605c40f88ee1003a02f408d80c10f461e4c41c81811ba615ba00ec171011e39d40e08019012602fc7778ef50146030c00e8d6a823739d4069811a82e3023c73a81c10032024c4ea40c3819a2d4c45e40a38032023c73a80930382275423380bf1dde030c00ec541002a384c05f8eef011e028c00e81f11dc2039421d8165009e050c0128c5323ae321426f88db12a6349c27b8b290a722f0200ec1f10039030e23380bf1dde3bd400a8e131ad611c42068ee8814700642c0808f817e3bbc00c8ef3002a) (ReplayFast.packedGroup 6 0x3a0c0cd81408127059400e8e83191205640a98efb01263772066c1af016200747418f2704021e8c41c856a816300747418f27016237740a980f7019a050404780410a3e04cc78d81af08e208046b987a303d6034a099c0b1003a03340a080f708ce3c9c28f8f1b08e235cc7f49077014503de233801d1e4e03dc1a69381026600b478e92c108d63c6a099c0b1003a050407b8e831e4e475408ac3211c9d03de00e80b108ce3c9c07b81eb1ae611bc2388f1d1e36050421784132192272207bc1af003a3a0c0588ddd02a6351c066808f04021e8c069c793010b377472780f7003a351c0bf80850112462c68e40cd803a119c7938f1d0b0611ac1ee40b1966e010429d925e811f034c066825f1a3901061a6801d9e4e04cc78e801d011e11bc0208d72811f0074883801d11fa393c0998f1d1e4e02c428281af03ca35cc068917d0ef21fa42b5401d811e3c840998f1d1e4e02c46ee8157003a08546b980d108de095c0d781df008a393c08a830d01ee45f43ba877f22464e3c08c4215803a37748fd821484af00746ee8161040e039c10acf3d078d007604780b10a0a3c840998f1d084e3c9c6ee80811c9e03dc4ba9409098e4b5c10a89d5039e3c3c12b801c842b3c9c0998f1d1e3611ac058808f03ca079c14684891e1e27a41c289fa822b377479081151e4504ce1e3857701de02c40ba82150266112a10ac577016205d4791808f1e4204546ee910700aa079c7879243220230f208ac10f099e085403240b1a2ca2d740478f2703ca079c92f8f21035e393c6b9808b022a15dc05841159c9e377407b8f2308964c443ad40b19c9e377407b8f2102ae35cc0d78f1d01a211bc8be87750efe02c40228117142e131c987940881630c34880807b0229023e79385790aea3c742a08b5d1c9e0f840d781e503ce16ec6b98f0f0116034423791a901621dcc3ca808e87c3150487a43dd881a3c6a1edc4c725ae50221e3c0811c9d095e34580791f7d094677d825704a23a9a1e0c2571df50e867198b371a8d0a3e6ee85771e461134652425fa3f635ca128cefb1912094412d825f1d823b741478f288337066c8d78e4e873315e478e4395883a108c78d83d11e2d0e1e21484271e5208dc7904049809212921bfd1c319e9085625d821486e313bc85c43358aee002a195d09f091e142c2004321836e2752108c3d108fe46fc97185b70422181c30442d584c601a20cec14b006e011c20e867c82471ab4190869282230444091819d0b1a0b541b588910ea2446451c42d58246288a0cec36b066a285c3138a4714523fd488c83710aa628f444385c7100a51146fc4123822228ec0888335024606740578f6a8247048c2a48a170ad227540ce800b04e708140a7419d82461c3c2a486cb21660b5420786d9191d048e1b58a17066a09cc0918a312012464c44a8a4110861bac429865b033909ce08889c88247285c19a81230dd60f745154123945640248c98895146a210c2fe85c70c7e1114406847307ea43040ce41118656048c0888a16833b45ac4f041118d961ba438c845d19f60b84005827321024324886876f0aee04444df8b7703390b06160812f0aca0fec1d0432b86d6158419543718c4e138488c432b86d60cac3748a270e32285c19a8591118218fc31386631ed2520431d941307be4ff499286c9100e1c0c434923a8657285c31f83350c4e288c2a99119110e201442189030cce0f7c2e387190dd21644385832b28250dae7c48a17066a0dac0578f6b1392028c2a08cf308a252749168273040a254418c81e5137d0dae310836a815f15cc057436b8b22002a1adc58f23950cd624a8a16800b036c235800485e703e45b8400f808e095c18885b511f21db43c0800f0ed50ba600580f10b090b5625d819700aa0852057c577015d0a96175827d284908c62e38cf28447150491e41dd897e0c243024185830a296a0c3c1870fca002a0ecc045146d06e627e84bd09f5068e0bd807f0609061e2a4916e81cb19844ad409d8de21d0430185410c42002ca4b406d81ca197a032c187173a01b45cc8065013a2e6a0c3c04f167a0d6c0328b9b00da2e64312804f167a1cd49ac91cb10161a1c3468af9172a0e2c91786d9083e218451183950b8e1794055923506621504249834e80db06e40c4873500ca2e6c0278b3d144602ac54194cd1fe501960278b3d030e2e740368b9908d206245cb8a23172201943218a8303460ba2036c187173a01b40278b3d05d20dfc511804515060be458e4187a4a60f02036c18700d906e69298b9c830f061c0278b3d163a06e45ce892f13822e549a48af88373494c0c3cb1d173218940278b3d030e2e741878ac704fa18f449789c1121a2e5457c88612419061e5cc809da1022b1c3208625009e2cf41c382e309a24d143e1886315f206e433482310b8e1b649d48b9526ae2e5a036ceff1735013e51181872246061c04e9397066a088c4248b9521a22e6c027880b11161d540ec8b9d0dd20ec432c8a8300da177432882f283b3061c4248b951736202c43f8f7d009e0daa0c3c18722762e6a0c3cb1d030e2e740278ac715f230ec9298b98830f07640278ac715f2011454181ff06e2344204eca23013a2e741bc818683b31b8458e4187808a0f6a04eca23009e2b1c01e8b3115062dd40568b1d013a2e442a0834d2192458c5cb82470fdd)))) (q (q (q (ReplayFast.packedGroup 6 0x113201fc003017500ee08b805b0231000e02c803f00963c7401d8e4f000600142bc8ea91516078c515807b00c723340524059807e00ec727800503de500a01dc0051c3a00ec0e48f268077001470e80f9007e012c78e803b0af2001470e8f211d5201d201dc03b1e4200fc025839880a315dc791403b8f121e5401d8d73000a387407c91fb1a3a02240288f23034205fa028c04b1e3a15dc01f403b800a387407c803f00963c740778167011600ec02c80cb019e347476e808300a23c5c21a918b004602d401486d907d901460258f1d007e059c0418f290f1e1ed43c480ef000a38740288ec100c63c6c217802304d24d0475340638b560caa028c03f00963c740778167000a38740238c8900a2098c2178f1b079e0cac3a685a90412090c162829c8077022c0028e1d02a21e343bb878901f200fc0258f1d01de059c0238c01055e018c76e80831e523ebc7538269004610d42178f171e3600ec1e7832b04a61d342d48ec10412090a031c0051c3a05443bb803f00963c740778167008e49c476081291e5210ac12e8faf187231ec7538f170b3e3472025c03f00c615d40438d7301a2012c72780051c3a071403180031e463c9c23787990b7602149158ed6810f018c01f85751e463c9c0258e4f000a38740e480f9010a131c2778f170842114c41981a123f63472042cf23000600fc0028e1d191247a43f2867700ca00b48e380211a6630b2031cf21084e001470e804b1c9e3c9c0e482f28097012c249857b007e018c23c8d1d1e4e012c79190b9000a38742778f1708420b240f78d7280c7012c7918f2701fa00fc85c94930926001470e81e303c215ec6b984ef1e2e1084164820b1a39012e0028e1d007e03f48f78f2102a242e42798f17098e07bc7938ea91ae650c40438d1c800700fc0028e1d0a0a000c78b804b1e420544031949321721b3426390b3010a34742bb8f1d01ae07bc1df811b1e4d021e065846f077d021607e949322be078c10e406380063c5c0258f210846001470e81510a0a393c07c8f2703924bc2025c53b191219dc01f90b91c9e000c78b8505000a387428e8f271e3615e40e483cf1e3a0c2c23587f3107a15aa001c505007e001470e800309de0dc472785791e3a3c9c0e4804b0a3a3c6c235856b107a1fcc07b93028097000c64484ef0ced01060e4808680070014294842d07a200fc64480031a3a039c0b8857b19ea462c8c683ed032e009c012863703e611ea001c0050a52038c00285291e4e3c842828e1d0082306c79180031c9e07241244003807e059c0028529008203bc732824b1e42141470e9493217207bc8198d732806032c001822b0856433c1a08f2880833c9c790803f000a387478e857b084e303c7298e4e807f0d340b580051c3a3a0c79381bd1912023c01f85050a7604846718677005a03cc727851d24f203ec78d878d1e461ff42b992991e3a3c5c2359304807f3a0c047834d000a387479381bd029a00fc27685810082012c01680fd25ee4b047278e331ae6119c061404b9e4e0d34741808f007e0104276858109de3c5c0b580051c3a06f408f804b25ee4b046b984670952018c27f80a71c662752031cf231a3a389c990404b8b023c8c0028e1d1d063c9c0de814d0052012c68e8e27126a11644ea87a50306331c7279307032635cc9c382bc809700a48c5858080830d3427685811e4613bc78b8e83011e3c9c0028e1d1e36143c07d8e4f265a3c8c0028e1d1d0606f40a68d1d1c4e24d422c8c22807f05ac0028e1d1d0606f4644812119c619dc016802501e6393c0108f1b11b2143c0cd82db24f23c8c8c5878d25323c743fe92b11e2d008637594a8803b001470e87011fa60a82002c041000a018c058801d1d063c9c0b280cd01a643d492f8e9f0286377472780f302a6030c6348d7301b603640f88f1d1dba3c3c06e88f2800b0014790801d1d06023c02580d302ca018c00e8e831912497c74f8143081a00fc6ee8e4f005a009408281070c3e1bac76992671236480401083370e71012e00e8e83011e001479080d3019a0594263806301623c9c78d804b010a3c7420d925f1d3e050c0498ddd1c9e00b410086a7006e030c3d187a925de35cc3fd87ff26c2092c24f8f17079e11541ff8d1d0b9a371421f8f28810b0074741808f000a3c8406984c701260212069c063003a3a0c79381af036e47547274085800a3c840668063003a3a0c10087a30f26497c74f8084819b018c00e8e9f0741001600e8e8302b614c4263806301623c9c92f9409019a3c6c20e8507265620a441787fb0ffe100c1fe83cd19ea3c7406d849f000a17341f584391e5103367dd88f71f02468c92e8ed2817747ec26d40638a0a02c400e8e83019a3c742c180db0a3e14ec78d804b0836034c6ee803702a602ec0318801022902ee00e8e8301a637740a980cd0b06147c78d853f0a76059478e85051e4e092c011815903be04cca0581c3036e33bc7878e4f002a02ec12d8efa83bf0074066858323a20e820acc01d1d06034c6ee8153019a160c28f8f1b0a763c7428281af02660e8426d81ed01d20f0a099c0b1003a3a0c1c987a30ff6045698292d11e2e03de1e6936081a7033400e85830a7614846448676819b00741a6801d1d06023c0b2853b0ae63c8c06980cd23a2007474181151e4d033600e816501a6141404980cc81a7) (ReplayFast.packedGroup 6 0x23ec848925f061a0c9c68f80b701b613cc22080e3005e237c31982aa805f11844e48415005200bc054824501b9038e7ed86e506e903760d7859703f60edc1578ebf1d4a3c547928d711a36093422740dba62a062405b8f2f01ae030447b8ceb1455035e2a885f50a9215ec06d80d70bea15242a884af095a19e418a8dff1135036e06b85f50a92154417080d70bea15242a882210d0612bc256804d81b21b2c3178f0b0b4601348ec40d986061b2c0dc81690c9a06b41b680c081af17d4a5985490aa2476483e85eb01b206440b3818924be04742f485df01824a8c110869901ae15447f784df06ca0dba06cc5f50a9215442bd40d78aa217d42a494b323b241f433c82c301da059c10f40d3899e5212068c6330cf503369b083eb086a15ea065c0b50a9e06240659253019a4dfc0688580819b032c9298189019a0346253835c819b494c05a854f03121a0c2c0821f01c219fc1ae40cb8a9202d470588c11eed02d62a6854f031215d42b9925319f2111c05a80c305e2119205accf9016a514a061c35d139202fe1bd807a816b33e423486310ae615342a7818906c2275c41240b3951602d41d2835d0ca6129c5d7863326da19ec1cb855501662eb498a816307de0ee4a758b43031e2d8c0bb8ce8816b2a2c5d7855501662eb4590937111321d5489193c70692024a059cbaf04ee2ebc05984250aaa2a2c05a8397281902d65d7863d151618942d78b430d7e1aec0498849174d02ce1ae8a8b175e0e5c0598695174d02ce1ae84a7016607f4329880b11161d541e582dd26d902ce18b85808163466c08f8127005a12fc09d40a787720e8a02fc16d00bd026e36681a281271cd40c2408f81ae144a043c10919a1016e36a805a801f1a8c007400381e2000a010c51d004100ce3528122802f00cc00b4073813601ca042c71902b9020e30d835480eb1c6c0ee406d8ae60cd2031c6592915018638d867080bf05bca57405d9b123d7a02dc3e9065e509a02cc339057d014611b80830af5012e2b382ce807f08f4172806b0e1500ee24182cb06aa11f201cd46b1699008e3c380be803b1bb465c40118a820c62007c6ab09760ca2003c0e103ca5402002c23b040d00060038001011e3a0a001c6730ce90006003800f1ae6034478e805d00023c840028e1d0006377407a814b1d52500c03a879110621704028400fa3f6001c02e80011e42001470e80031bba03d468e80d71e3a3aa41474007800a001c0008ea8800f0044003800f00023c840028e1d0006377407a8abd000a007401f8d98803b001470e8f27280607240ea80e11c9e1b947874011800e003c0008f21000a38740018ddd029600dc02392f51df6000479080051c3a000c6ee814b04a23c5ca048533105220ac3c3877d07660d2c8f6400f80023c840028e1d0006377407a814b00c2109c211842b083a0e5478e8f171e523c6c0a083411df6003c09a878f0fb64a2c39c8350801f001470e8c89067a084476040078002003c00380050a5228aa007c0010006001c1ed80011e42001470e80031bba03d40a58c8912ea045c6f28427084610ac20e83950ef606bc78e8f171e523c6c8df878708fe0ecc1088ec1067e0cf47878efb00da0d046cc4007800200147544001800a38740018ddd01ea052c6438c8300023a0c0478007001e004463482010f461e943c3877d10ce2e4c47c84b50d8a0bdc1a592451df61f24380831304b23ca2008c01d00223c6a00ec00100063c9c0a08f1d09b63a0c04780051c3a37746bd825e8023000c00084db001e10c4008829501d206341e08ea68023003c00a824f04ba09547608f2900be3a9a007c00700023a0c04780051c3a000c6ee814b006e011c0078d73003a050426d8d471e3a0044793875d08de1dd430780b305c652f476e401d801e35cc00380011d06023c0028e1d0006377407a814b006e011c0bc820125de131c3d180110f0e3c7443385731e4e3c8c2878c8b1e36242c78b400f800e0004741808f000a38740018ddd01ea052c00780111e3a15cc0a08f271e46080464587a31e2e1e1c43385050a1e00e478d4011800e0004741808f000a38740018ddd0296106c21484211e363ca478b83d1002208043d1878710ce2e4c282801c802300040019299119d003e00380011d06023c0028e1d000637740a58037008e00fc977400780023a0c0028e1d037a3c9a000c0051c3a000c6ee814b006e011c0b785790aea3c747938f23000e500c0e481d501c2393c787891d23f6225c3d882cd1a3a113423380151d82035c22b8001049e206478b841b08523c6c7948dc1256e3bec0078ea6800f3c9c2bc8f1d000a38740018ddd000e1dec3c388670a1e3c6c218801113aa3c9c0028e1d000637743bd878717261e4c198824b0046393c49681811ae60e140f48f0e80471dec3b88781000a38740018ddd029600dc02381e103c635cc78780d1267a3f8c15a83871db900460028e1d00063774003877b0f0e219c28285750896012c03d81e300c5001e0028e1d0006377407a814b002200ec2ba8003000e112ca18844c800f00442ba8f231e4e15e478e800703c235cc8d094311a39001e0b78205000637742ba8f2309a63c5c21b80230496131c79385791e3a001470e80f50296393c00392d71e35004602589d4800f106c60a846b0a1e004462f8006809715d40b780031f6e)) (q (ReplayFast.packedGroup 6 0x44c1dc8de281633eac1be90a9015e41144f289d50162019450989f9071617e4515841f023902c601c8663215202bc3678fab208a0dac058811b25ae12248fd811923ce258c21c914713ad046601c90a9208a3eac36780af06d602c408c89e0823700e485490451f561b3c057836b0162278486e8119852606c2058c27d017a122496b821321ba089414992e328ad00e6058811b023242a42a89045146e047c1cb8b4d0072019208fc04515290476a4e8cf30bca0cc208cc1192151046e1be8faa81633eac85490450236047408f837d0161047e08c8ba4823b0464584411b948a04662ef80b5018902c636790a901f23eac02280b10226123408c80dd178904661dd838f1b5102ce0d785670165045e05a800a822b0de40004109821206ec748410983aa070c7064107810247441a641058a824e5201cc359008a2c0c54a80390349040e8cd83f8820343d474940fb9cee391c0db8f0481f3157c0c340f78c26180c24882a881eb282c0888a3680e7198403940f39e1a0b7c68940f18816150485684890a5247cc1a740e98df21812069c0d30706434461e40e38702000206ed41901b702bc6b240d381b2034c61e40d993c217141c689f681a705b40028383259a424411d8bf105fa0b4414381e503c240ec1bb86a50d5a1c0c00885791392276c51b404d85a20132068c21f0d05032ea0984fb00c90326001845c80e305b403840c580061c2a05fc04513c9015e0b08ce502de34ac69880570aee01046944057840634bc05f816700ae275205fc16119ca072469840b78f562bd41638633018902c602290e5209a063a047c1a100af067c66e4055839a07246a2404983ae07546a04013808a081c68f9301031601c4009845d0c42049c0248575221a02dc5e5844c8093110c38586c924a64324a7b4013808a081c07780e11a3e4c040c5807126fe012402b949300aa047c09380ff02023f64016802b002631e410d84cb0dd64a5c12280b1070236d414083bd0192122c153835d0e164cdc7a68d311ed626fc167808f1ec102c62af80b0802700ac02290d307723b7400982411fce091416b86eb0c361812009c2b9027a004a02bc00100e201149bf8d1f2602081c0c580e1017e01140658d9f21ca015a065c0450be102fe63c8049008a081c07780e11a3e4c040c5807126fe032c38580d10d8e114439480c30ce21c1c25584890dd64a5c21294f710ae40445aa913b017d03460388049008a1c2c10380ef01c24dfc068814506ba12247e980e5002a0ef41588059155503466f4856081970124022820701de15ea024c045040e03bc0708d1f2602062c038937f0aea15242a0812701a2034c22680cb1796336c2128b110dea0122069c575089a034402285410a9215d463c83810196274c06994010d5a0122069c3692282109430c89d081a315d489d83f88093336c2bd94b30a820d7498780488193180c70740bf877600541718ab503961d0c1c584a2816f230464d4071808a001202dcf3703a635d2026c2b713c1006e00d8b6c809727540c781b28093326c6918b631dae006c2b28b6d16ae2d6a017c0d32825006e5b1856714e9000e1a681890006129c00d80ed01c219fa00dc653094e05b410f80d080070d34001801b02da087c01785770d06019c024804b040e009c2b080d70312016c5158a0b1472172ca1d404b82da081c0138a168093448c4c6402f869a494c0b6801b040e28ec013c189016e02fc223401b869a000c076820501c2006c0c4834d0aee494c34185d723b60d7437e82210dee051c4df8189059e29ea00dc02f069a03b407080030aee009c13386830dfa08140c482210dee051c2eb807123b60324929801b00920d7466c85c71eb6173c4de81510096013406c81f9033a093c11440d99dce3d54765824f084e4bd2026c64507f621d46c38ff703a2224c39f404b975e0fec84e8ad88093494c5c5834d040a494c0c4835d005e1b741a680ed01c2000c2bb802704ce1a0c37e82050312088437b81470bae476c2e394ad080e039c1678b6315822dfc39d862b112a18cc15494250e3e085c19185990d862bc2017c34d01da03840018577004e099c34186fd040a062411086f7028e175c8ed9253005e01245c6804b170101260248ae10f422eca024c3bd0ad225ec4898aac804f0d34001857701da1a0c37e82050312088437b81470bae476c07080e724a605b400d8bf1048e21743ef8026805f26fc53f402786ba367c1678a2a8007000c257857a8007382c1a6816d0442062410380b724a600bc33a80a90caa193c01389e1270627248fd80d7044215ec7688d9300060acc778402f805e0d340b6820724a6382c0c480b7043e006c06b857b095a272403389531be23dbc7788f751a5a397c768815708560122017c34d02da081c9298e0b031202dc00d80d703c615ec5ae8897095a272403389531be238ac7b78d931e6e3bc476881570205006e110816900360d3c25784ad032209ac0058043060603648a2401b82d208840178289228a13a444183272652006c0c880d0805f00bc79780710d96131c0b480d7044206240268f13060a185413085630bd203241029247064e0c9418f84e720b63a8c76d8f191e3e386412a8218809b088437b86e90d0612bc25680af009900be79786cb262a05a40c4826f01da019c0c8821f060a33ec30885c30d5a) (ReplayFast.packedGroup 6 0x10479881e51af2022c1af87730f2a126c0be406f81a63ce40998a3b01ae28dc1ad801b017d010606985770aea388472a8f3100823cd2031c6cd026d00ae0158a9480c303948b1800a80572eac56a8b8700562ef202ec1010699012e31985b10132012a028c6550c6635941eb82a4807f21d4521403986f22792017c12314521af425a8172805b0304078402b846a191c160402981da4772010c2f7279d007651d801d069a00842a080aa8043047c1ce801d0042049454c81ff1d1d008654c81ff003a047c18b854900ca4f54747401d803a2f1401080ab023e2a6459794dd160e2db454c811f0ab244dc43f8f9927d204545a8401d803a152408f80d71e5e000c0628b6d1782171c2ef862d226e2eec4438b2f0d761c7c82c889d0072036c56c402180421b3400e84bb0dda2ddc32c8b5100522a640c7848d071205840308c310ce100a6139801c8043037400ec1fd023e01949ea802103121bb42a08bc5241e222c3aa801d004b011400980b91a3e01dc156401d80021b341bc801d013a453a010c0ab15322ebc08f806527aa4494000888510fe1f547cc8b2f227e4fa4583837916a1006e26c90d08033152400c80e101da039c0778079217208142ba84e323d21f94015802100361ba43759171048a02441dc80f30099006e3f2806300350086012801b827a006a00cc5490512006200dcf7706ba4c3c691801a8033152485c806b0a9a15d42bc802902ce3f648f487e5005a0c0c066802f00a21a7c10f80d124a64c04382803f05da1b6c375802113c2532c511801914761af450687ac805f15242ba91e9005a15e42a681671fb203fc06684e3027a00a4017823705aa01bc375802105de348c507402f805e39c465f8618806f398c71781c51b2d00be6918a10805304ac98b40258e321ba42784009811e00bc0478d6701ce02a4012802908960a7c14c801523f6017409e84c51cc237cc0428d951d56033c12a80eb1ee2052c0048417084625047a540099be63dc40ab803723f63654004874f19ae1dc4a09917d06fe4b5c04f414b861a0c440388f0681d7023c2258299002a359c14f80e70152017409e8eab04aa47ec6ca80cf1be600dc0428e611eee009401480090af24d8470a8f4b08420d7c3ba875d0296055471694351e0d01760478d6701ce02a401484a100ba10dc5f2841f04e101760478d6701ce128405480290af6396421a82ac805f03ac472850501d6359c07380a90052112c14f8299002a47ec00480cd027a116c7a58df3010a365475580cf04aa0544716805d1ee200bc21194fa80bb39842828d670af2147c02e8e1482a3219c0a5878d25fa30e47b485791ee103ae0a882890afe16040b580eb143105460a885bb0a922fec2bf41539c02074c6a541518a7615ec2bf80ef029d023e0478c9a812f0a1c04b414d8e0e0d043814011840a00420a3c0c7287a2ec20a2c50302be39320a1c7112211006600c83a681570064055414180321d1209ec019118104ee00c8b2c826b006456b4133803228e2094c01913e9049e00c8a9682470064523411f80322f1a08ec0191785046e00c8560823303547cb411380320e02081c30900610406080854121923ee43788d1f0206501403b909721c5040e68f9283280904062a081e7040a0c62042ce611eee07346ca406182c2079c0428061077103e600c88a081cb3fa48b1858481c7006476b408f811e36c40d48cf081bb12ec37680b881872994059c735016503061119019081608fa05cc0130a86436205aca070222286a058c53f080a4cfc0f28528814f0064071403b80760cca048c2d31d660e24048409d850636e201fc0d927b630f200cc03f0032017e598925301e900fe01f92530031012e253882525be3a5201fd123003200fc0228a9503fe1884598809d170e2eac2b28e90807f0ebc00c402f805e504c6f78f48807352c4385921b0181006605880a70072448c31c81631fda063c03286c7292e03e400c805f0016527401f83bb0202296c05a89d4807f18e4a4b8039014e02c48918fed0d8e006402f800b0a9a13aca4e8cf701f201940b1871704fa0b9c01f80c3028e02e488f804a81871be413240b98d8e1c5c7cf826b1b02267c107403f8c72525c01c80a70162448c7f686c70032017c005854d19ee0b9c13e949d01f201940b187170dea1c040a3804b23f60a9c19b8195007e1f5c05c85be8097063c02581b314b602d653781131531017e03285751a3e017c1f9937f040e004c00a80e11466282c51b80f505c60f8c24489e114d632440724019a24618e4a4b80f922723fb403280a702c602c401c87171aca062423480b5069e0eec06280191a3e489c15180c306c2194c34b40b1815e029c0b1810280a316042bd8dab0c2205bc028405f82da32d402f40a7814e448c0228a3a814f44ec89180a7016200e4022838b13ca28cc51b81030b1a157c505889500ca1c7c2fc8c67046228aa058c045014e4c540328663115a22c4363818908d2037451589ed146a27bc0e089e0814f448c02289fe8073448c01c8fab208a0df405389ff16a201945748ea1161d029e0588039014e279451d82f913dd029e05881af1f560df4053904500ca02c41c481ff02ee42a42a881ab160d02c605880451532411485480f900723eac1be80b1008a04645368a531d42298208cc065008a296c089c0450716))) (q (q (ReplayFast.packedGroup 6 0xe00181268023517400840298cc600a204fc09f0021000e00180108183045c008405180a20042025c04b002102fe06b8010804f009c00840bd818a004205cc189002102d613d80108163359400840ad86760042055c407002102a69a48010814b52b4008409185b2004203ec8e10021019e9a9801080cb494c0084061a49a004202ec2210021013681e80108087194c00840418c66004201ec2eb002100ce2538010805f0c1c0814029805200f4886875700822aac5268011026a0004a6e8367272e2a92014c2af00221644171801500520ba48ee400f8d62003a006c273001900aea5289d48023004454a802b169a00f40088a95005e00ca015c35900222a54017807b146d004651b8b2b00862f141d4802f074a00440328549023a01341a3802b0d762edc7468b69177a15644bf868e8057010c5e2802f175604744408ff900550136021802f074a2f142e98b2a808700440328549005e2eac59581af08ba2cc41a38b8700862d343ab8ad500c212da021c01100ca11741a3910d070600bc5d58b2b025e1b9c17d83430fa63e2c9f48a36805f2cac008811d00ca12ec0178043152a1bb432c8b03025a017400e404380862f140178b2b023a013456a902511221d44015880b0d7e2edc4248b02809b00bc1d690d103b1010e017801100ca12ec378865903b100be008806500ba2d34595811d178a145451b402b823a1c843168b68802328dc017802b178a0044263811d0bb6013c5a6402f805600bc00881af009a10945e2912b0085013600881af165600ac426801f023a155c0158bc50dc200bc00881af0d7a109488785ef0b4d010e0178a2f023a155c35e8147285607da01fc0ad03b602946c9402b805e2eac015801f00220474595839b169900ae00881af16562cc43ab802f219200aa017c02f007e2f12017c11d00220e5c35e93c30e4621fc4458f7d0eaa40c480e8a37170e2ef49a582230a82212a008ca95002200bc019c0ab146d00be88683b10151004651b811d008a00bc3f3888b0eaa1b342a086ed069a1c1c0fe8011068e02040f383c904fe34e2017c6cd0a821bb4019834d0e0600fc0178707171e0814008814d00fa001c4df40338a821bb436685fb040a0534058817a804b150437680248033150400540179e76365c0e88e2e802704048864005800205bc2a0854d00ce005c1bc8071000a08144a98013006647c40264013802e0de403880050a82004c51d89ed068e07f41d68d1113c1001600b837902de001200bc54100321bfc0098575065a007c1a98043002e02a404883d8802f005c198404397ee09c400bc53f0155004e0008043221a004c00b801f07624c0200bc16f003e0de41ab4013a21a040438c816f0026005c366831b1f6e03a407b944a8153007c03d82f50771010e076826f00d5003629d834c8007010c4ea82210c66046c53a94a510fe3df400180b514fa1a5432984a7001a3adca0a80a91a45000e53a8043031201940019253151d000e2d080032692494c54e4003a17a0a5c2988002816b062405a404380862a644ea8a751e5e52947fc8d8a816b19248048516814b07f418b409f8cf2027c2f485df04421524161931f01da0a0498b833b25461c3204fc7010005027623385e2813712ec2c5889a8133038c4ea408ba2aa2752042c4cb00ff01fca638a6500ca29f43708649010901fe03f8a93298e019436e8643010b26cc4ea407f9e0244a401685c701f2124c6df88870e3e210c0d385fd150a2a6c6338a7680b7016c70f407982120e7a03bc0e10631013e44088911386013a037ce2d1eee0724730405da21a14ec02e405386ce0002021c549019100be03f80770a8a0d1200fc133014e007c4ff802f0086291406b93490442284c89b8a3d13ee221c9af871f00dd010e017801f0086119c0888a12805f010c0178052803f01e4021864913fe007c06b849880f3010c029c46701e9010e4ff80530716010c05a808513e618942c6835b061e225444889e513c2210c3a88661101608e49ac8b2713d61a1c03c408593fe010c02980b507160bec48686e1125e264c4e0934710c246444f289e1027a198451980798a9209f439a841f0c6e3d1c36c822d0bca28dc2e389950bfa0b7424982a7069e47ec19883b90509014e50b8b310039010e4ff801f01ae00bc36d86eb00a6287c4fb8695008628f49af89e080a7264c411864313e1010e2538d64807f44342a0805c805f1ba400fc133008628cc0178043141a014c0c48a2b01ae031c4439059003e2794366808b010a1c1c3828a070af2171c2eb807924a600fa045c0030e020d4c2a6857900d21a0a00fc0d713fe031c443871f00862834110801f00df01bc4f04085a966010c7c787070e0a15d42bc85eb027e348a017c4a70086283403c8b3100a6062451589ff05b205b42a5802e80f327fc1878d6513c1014e02984a7069e153c16c40539416014c09940438d92010a029c053142d01be02893671a6d014e31680d7044227fc0008725022621fc38489e10caa35940288d370b6209b4029809a8087088434f80430bbe3c2c21b8f130e0a3cb4865831c80831ba428c4033840601bc020810d0e360a0400d837306ee02fc35286ad0066089c0fd8079139202f406c8efd069227ba03cca4b0526274a037c10d0149010608680a502da04341ac81af01a63cec72a806f0aee) (ReplayFast.packedGroup 6 0x3c029908c801f00140128023123a225c3308d0502160074038901101024c04004857521ca1c2c08d870d244a00840074023800a0204001800121ca005a00ec0050102000c00e861706f2248a004c0250b02008c0408008804700942c0857b004600d4001402382de06bc00980052602347c8f8827100450096036802b004a15e40778fbf0f820aec014802b004a000c00987c1000a0204036813d089a09e4716836703aa3ce2011c023089900a6012802b28620012012c34d005601b400980050052041c01b802524b100de0018037003f007c0434037800a000c8fd894521ae3662012c02b00261c6c0028053004900ae015834d006b1504095402b808a1b342bc814d0dda04aa012c003069a018c03c40218f3a0a2c122401f98ba070c0ea802a802b04cc0108025003e02fc02080370e3600d400a80430066018402540358e36004200ac035006e000c4f080250a56008401c80150dbe05d4845803f142d00de00f8035004202fc08a89e50d7e00dc01c8a0b2876285a01cc025145500de0198949012100d601080651475009605c8021803e00840148a3a804304cc010800080470d9c00b401d80a6005e00b88ff1af2074c710400f80b2003c02e8011808209f4028803d016202d401d807d0021003e09d8001003a003c010c01f06b600e2007c003072e18f431285af161e008400780750b290086001863d0c4a16bc5878001009e2c842fd837900490076023801c8027063c002400f82822c52003c00f020900160118003000a07240108013006a47ec003890f01c2081c02b84330aea017c03b8072806b000c0118005039207340248d44802700849808d1f0006008c0028013006a01544af894c806b004c00a8005004600849808d1f000607240e68073011a15ec4af8d448027004c0024015800a019405c8072800b00840028161220e347c980818b1b3e0084002805f002a00d405c9164806b07f49cb89e514760d6c6aa8128802b007c0108005220e347c0b093010316367a002c0050006008c71781c71e75001600280370005001601091fb121e367c0109301016e00d4011802123f603841038057011200144879301016e000c00a8df51c5e01bc06a84cf0e5500d6011802123f6038410380570112001430b890f0756248403680151e12096c01a8f6b084e0462002c0212602347c02680031ee615e4002806b0a8201a4070805b0dea1bec344803680b7276c03340239cc6008c0018153009300849808d1f009a257c8b282330a8237a408d857a8047008498091fb01c2001c4878617040e05240b7801300da011c001805b009202dc01140498006380402d8e49067a0ef41668e42808f012417a40138042243c8fd801300e6023c02f401380420384103816f0af6243c00391fb002614a4240808f0145008e72e80151c0233c47248e5b1b62142402383b304b6008a039c0030166007202dcae31ca901365e6871b0e32000c0268c8d186e0e5c246404d8042000c02681cf039a0724609800717cd01360108003186207540eb8c0d000e2f7a010c00300421c6c38c83b9036900861a6800300420f840d940218042441c02640218042150402d806d0afd016ea4e80218042013606f80028043008487a834e804301cc05391fb000601b47208f7f1b5a279402d804d0076180c03f8375010a4904148829b0106008435a83c501f5021601d860300da3dfc00183b5010701b4409813d0a9213ec1ea889a80ff029c720805b009a000ca218363028901368a8804c80e701cc8fd8dad272e007a039c00301be018c005405b8c26187404b82870106121a026ce9303ea000a024c6e900520132016c05b0092364c0e88e2a80572a044e5402198ee373a001c003024e026405080290056297c8e588850f9629a4010808b1511008609380a1005200ac04c8a5f14d230ec5278287239622143e586bf0042043c8c38217110e210c38f871b005a2a7403f8073153d01fe01580a100521c6c04c8a5f024e472c4428887108629a461d8a4f0d7e1f2c8c382170042043c143802d153a161c365887f0e221bac11e8d350b8e18a41ef8c99151e4914259870c80e7049c35f81431eca12cc1ef870c805b049c312813129da18dc2e38d0714f20bfc334866714fa0b742498073054e4b6c161402b824e0264015802d26b221fc7be937114c900b609386bf0d7a295a015c07f005a18f4093862501324dc41c8889121861d4435f802a80ff00b40508099024e294435f8d5300eb179c061402d80ea049c31286870dbe1b8436e9359110e210c91a849314c6299c016809d14f901d605081270b8e01fc042839101261afc6a986df00ea298a049c0a9010b01fc04c8127128e14bc35f88910ea200ae0158a5480ff171c050809900ea531403f80930dbe296203fc1270d7e503495484f880eb1c6c093807f0a821bb40428b770d9601d426440938c7a049c31280990152400486188910d7a1d4452b920f0a92154404d80928153026410640a1814e0266050811501320bd4539409980060454050812714c24dc444887510132483a050ca650142049ca088a9906b20bd2050c1270d762a444ea80e3018a1b5c1ef822d0c6e049c054920f14ca028453a40c5824e1afc52d40a190fe3e6482885f70ab2222c3aa887f1f32221c402838520a24edc13a85ff08c602840cc9049054d)) (q (ReplayFast.packedGroup 3 0x4060400b8002009c002800b01fa457400591070006000405f8cc88017001400080090e36009c05f80b9000640a400581bf00220ef2005c0050002009c05c9029000647ec00f4009800a001c0c74005800a001e0138001800200248838b37001a497a000c009004a0004003800f0256000c002901126aa0d9c07e800b0061003e09c83250821001e009807b1292001a005c095002d0026005801300f6003c1028009029e046a007c0090016004c00c807a8017003c0058003000a041c00d836701761d1a00dc00b000a041c001800f00f1002e004800f006a002a007c00f00360112007c0052022008c48e8095005e) (q (ReplayFast.packedGroup 2 0x34004871b0002009c05f937f1a3e05bc14080bd015a027c1e9811b0195000e00490d1000a0004a188003014a001c98080ab00120104153828b045d000e0028081000201940578033112e000401380bf005a000a006c00501fa059c090800929260c0438d84cb025600140b38081000647c400b400b8016) (ReplayFast.packedGroup 0 0x150002000c032800a8007002400280530006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29018 : (runProg 6 (evenMask 217) (s29018,get4 s29018 0) p29018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h45 h64 h78 h86 h91 h96 h102 h109 h111 h112 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29018 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z780 u48 48),(R Z4822 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1789,Z6146,Z1789,Z1789⟩,⟨(R u53 Z2736 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3874,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5010,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2010,(R Z6554 u30 30),Z2010,Z2010⟩,⟨(R Z2909 u128 128),(R (R Z7450 u30 30) u111 111),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4266 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R (R Z5392 u45 45) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2187,(R Z6808 u30 30),Z2187,Z2187⟩,⟨(R u124 Z3098 124),(R (R Z7711 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z622 u45 45),(R (R Z4592 u45 45) u109 109),(R Z622 u45 45),(R Z622 u45 45)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5720,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R Z7015 u64 64) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z890 u22 22),(R Z4859 u78 78),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1831 4),Z6234,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2753,(R (R Z7264 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z228,(R (R Z3990 u78 78) u91 91),Z228,Z228⟩,⟨(R u86 Z1120 86),Z5053,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z2056 u48 48),Z6634,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2932 121),(R (R Z7521 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4330 u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1320,(R (R (R Z5473 u45 45) u91 91) u109 109),Z1320,Z1320⟩,⟨Z2225,(R (R Z6855 u64 64) u128 128),Z2225,Z2225⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7762 u30 30) u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z661,(R (R Z4642 u45 45) u109 109),Z661,Z661⟩,⟨Z1568,Z5778,Z1568,Z1568⟩,⟨Z2607,Z7049,Z2607,Z2607⟩,Z3465⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3756,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z964 u91 91),(R Z4896 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1865,Z6316,Z1865,Z1865⟩,⟨(R u53 Z2810 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z329,Z4054,Z329,Z329⟩,⟨Z1155,Z5259,Z1155,Z1155⟩,⟨(R u121 Z2123 121),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2954 57),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z541,Z4404,Z541,Z541⟩,⟨Z1363,Z5550,Z1363,Z1363⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6913,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7801,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z714,Z4714,Z714,Z714⟩,⟨(R u32 Z1612 32),(R (R Z5831 u45 45) u109 109),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2662,(R Z7079 u111 111),Z2662,Z2662⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3826,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z999 68),(R Z4952 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1948,Z6422,Z1948,Z1948⟩,⟨(R u117 Z2848 117),(R (R Z7394 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4206 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1190 32),Z5306,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2164,Z6752,Z2164,Z2164⟩,⟨(R u57 Z3012 57),(R (R Z7659 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4538,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1473,(R Z5671 u102 102),Z1473,Z1473⟩,⟨(R (R (R Z2399 u78 78) u102 102) u109 109),(R (R Z6970 u64 64) u128 128),(R (R (R Z2399 u78 78) u102 102) u109 109),(R (R (R Z2399 u78 78) u102 102) u109 109)⟩,⟨Z3357,(R (R (R Z7831 u64 64) u111 111) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z733,(R (R (R Z4776 u45 45) u78 78) u109 109),Z733,Z733⟩,⟨Z1717,Z6054,Z1717,Z1717⟩,⟨Z2704,(R Z7142 u111 111),Z2704,Z2704⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z811,(R (R Z4840 u78 78) u102 102),Z811,Z811⟩,⟨Z1803,(R (R Z6168 u64 64) u128 128),Z1803,Z1803⟩,⟨(R u117 Z2740 117),Z7198,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3878,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1065 117),Z5020,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2025 u111 111),(R (R (R Z6568 u30 30) u64 64) u128 128),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2916 57),(R (R Z7467 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4281 u45 45) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5414,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z6823,Z2196,Z2196⟩,⟨(R u124 Z3102 124),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z639,Z4614,Z639,Z639⟩,⟨(R u32 Z1556 32),(R (R Z5730 u45 45) u109 109),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7021 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z903 86),(R Z4867 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1837 4),Z6246,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2758 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4010 u78 78),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R u86 Z1126 86),(R Z5211 u91 91),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u112 Z2065 112),(R (R Z6652 u64 64) u128 128),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2936 121),Z7546,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z493,(R (R (R Z4340 u45 45) u91 91) u109 109),Z493,Z493⟩,⟨Z1329,(R (R (R Z5483 u45 45) u91 91) u109 109),Z1329,Z1329⟩,⟨(R Z2237 u111 111),(R (R Z6873 u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3204,(R (R (R Z7768 u30 30) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z670,(R (R Z4647 u45 45) u109 109),Z670,Z670⟩,⟨Z1572,(R (R Z5791 u45 45) u109 109),Z1572,Z1572⟩,⟨Z2613,Z7059,Z2613,Z2613⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3778,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z969 u91 91),Z4923,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1881 53),(R (R Z6346 u64 64) u128 128),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2820 53),(R (R Z7352 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z334,Z4080,Z334,Z334⟩,⟨Z1164,Z5276,Z1164,Z1164⟩,⟨Z2143,Z6716,Z2143,Z2143⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7611 u64 64) u128 128),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z546,(R Z4474 u102 102),Z546,Z546⟩,⟨(R u32 Z1395 32),(R (R Z5560 u45 45) u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 (R u112 Z2280 112) 124),Z6928,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨(R Z3263 u111 111),(R (R Z7811 u64 64) u128 128),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z718,(R Z4734 u78 78),Z718,Z718⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5856,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2667,(R Z7097 u30 30),Z2667,Z2667⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3831,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1008 68),(R Z4965 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1981,(R Z6454 u30 30),Z1981,Z1981⟩,⟨(R Z2881 u64 64),(R (R Z7410 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4221 u45 45) u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u86 Z1211 86),(R (R Z5332 u45 45) u109 109),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2171,Z6770,Z2171,Z2171⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z7672 u64 64) u128 128),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4554,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1479,(R (R (R Z5683 u45 45) u102 102) u109 109),Z1479,Z1479⟩,⟨Z2421,(R Z6979 u111 111),Z2421,Z2421⟩,⟨Z3375,(R (R Z7839 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z739,(R (R Z4802 u78 78) u91 91),Z739,Z739⟩,⟨Z1752,Z6078,Z1752,Z1752⟩,⟨(R u124 Z2709 124),(R Z7155 u111 111),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R (R Z4845 u78 78) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,(R Z6194 u30 30),Z1815,Z1815⟩,⟨(R u117 Z2744 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3882,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u86 Z1107 86),(R (R Z5030 u45 45) u109 109),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z2029 u111 111),(R (R Z6598 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2921 57),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z456,Z4294,Z456,Z456⟩,⟨Z1302,(R Z5429 u91 91),Z1302,Z1302⟩,⟨Z2208,(R (R Z6838 u64 64) u128 128),Z2208,Z2208⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7743 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4626 u45 45) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1560 32),(R (R Z5753 u45 45) u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7030 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R Z4874 u78 78),Z917,Z917⟩,⟨(R u68 Z1853 68),Z6260,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2781 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z303,(R (R (R Z4019 u45 45) u78 78) u109 109),Z303,Z303⟩,⟨Z1134,(R Z5221 u91 91),Z1134,Z1134⟩,⟨(R Z2079 u102 102),(R (R Z6670 u64 64) u128 128),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2940 121),Z7574,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z514,(R Z4362 u91 91),Z514,Z514⟩,⟨Z1337,(R Z5508 u91 91),Z1337,Z1337⟩,⟨Z2242,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2242,Z2242⟩,⟨(R Z3208 u128 128),(R (R Z7786 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z706,Z4678,Z706,Z706⟩,⟨Z1595,Z5803,Z1595,Z1595⟩,⟨Z2639,(R (R Z7067 u64 64) u128 128),Z2639,Z2639⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3787,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),(R Z4937 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1925,Z6366,Z1925,Z1925⟩,⟨(R u117 Z2834 117),Z7362,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4092 u45 45) u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1176,(R (R Z5286 u45 45) u109 109),Z1176,Z1176⟩,⟨Z2151,(R Z6738 u30 30),Z2151,Z2151⟩,⟨(R u121 Z2978 121),(R Z7627 u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4494 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1418 u60 60),(R (R Z5565 u45 45) u109 109),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2348,Z6942,Z2348,Z2348⟩,⟨Z3331,Z7818,Z3331,Z3331⟩⟩,⟨⟨Z722,(R Z4740 u78 78),Z722,Z722⟩,⟨(R u65 Z1689 65),Z5966,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2692 u60 60),(R (R Z7117 u64 64) u128 128),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3839,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1015 68),Z4975,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1995,(R (R Z6491 u64 64) u128 128),Z1995,Z1995⟩,⟨Z2892,(R Z7424 u30 30),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z379 68),Z4234,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u86 Z1221 86),Z5364,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2178,(R (R Z6778 u64 64) u128 128),Z2178,Z2178⟩,⟨(R u121 Z3037 121),(R Z7682 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4560 u45 45) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1496,(R Z5697 u102 102),Z1496,Z1496⟩,⟨(R Z2426 u48 48),(R (R Z6998 u30 30) u111 111),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3382,(R (R Z7845 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z748,(R (R Z4808 u78 78) u91 91),Z748,Z748⟩,⟨(R Z1763 u102 102),(R (R Z6100 u64 64) u128 128),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u53 Z2722 53),(R Z7167 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z879,(R Z4853 u78 78),Z879,Z879⟩,⟨(R u4 Z1822 4),Z6218,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2749 117),(R Z7253 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3886,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1116 86),(R (R Z5035 u45 45) u109 109),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2036,(R Z6618 u111 111),Z2036,Z2036⟩,⟨(R u57 Z2928 57),(R (R Z7500 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z464,(R Z4314 u91 91),Z464,Z464⟩,⟨(R Z1314 u30 30),(R (R (R Z5456 u45 45) u91 91) u109 109),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2217,(R Z6844 u30 30),Z2217,Z2217⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7750 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z654,(R (R Z4632 u45 45) u109 109),Z654,Z654⟩,⟨Z1564,(R (R Z5764 u45 45) u109 109),Z1564,Z1564⟩,⟨Z2582,(R (R Z7036 u64 64) u128 128),Z2582,Z2582⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3750,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z940,(R (R (R Z4881 u45 45) u78 78) u109 109),Z940,Z940⟩,⟨(R u68 Z1860 68),(R (R Z6290 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7301,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z317,(R Z4031 u78 78),Z317,Z317⟩,⟨Z1150,Z5234,Z1150,Z1150⟩,⟨(R u57 Z2099 57),(R (R Z6688 u64 64) u128 128),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2945 121),Z7586,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z523,(R Z4374 u102 102),Z523,Z523⟩,⟨Z1346,(R (R Z5534 u45 45) u109 109),Z1346,Z1346⟩,⟨(R (R Z2268 u48 48) u60 60),Z6902,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R Z3233 u64 64),(R (R Z7793 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z710,Z4702,Z710,Z710⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5826 u45 45) u109 109),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2658,Z7074,Z2658,Z2658⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3799,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u4 Z986 4),Z4943,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1942,Z6402,Z1942,Z1942⟩,⟨(R u117 Z2844 117),(R Z7374 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4190,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1180,(R (R Z5291 u45 45) u109 109),Z1180,Z1180⟩,⟨Z2159,Z6744,Z2159,Z2159⟩,⟨(R u121 Z2982 121),(R (R Z7642 u64 64) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4520,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,(R Z5654 u102 102),Z1447,Z1447⟩,⟨Z2368,Z6964,Z2368,Z2368⟩,⟨Z3351,(R (R Z7822 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z728,(R Z4746 u78 78),Z728,Z728⟩,⟨(R u65 Z1700 65),(R Z6018 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2699,(R Z7132 u30 30),Z2699,Z2699⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3861,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1041 53),(R Z5001 u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2003,Z6526,Z2003,Z2003⟩,⟨Z2904,(R (R Z7443 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z398 1),Z4250,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R (R Z5374 u45 45) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2183,Z6787,Z2183,Z2183⟩,⟨(R u124 Z3088 124),(R Z7688 u30 30),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z605,Z4574,Z605,Z605⟩,⟨(R u86 Z1531 86),Z5712,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u112 Z2498 112),(R (R Z7008 u64 64) u128 128),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3390,(R (R Z7851 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4814 u78 78) u102 102),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1776,(R Z6130 u30 30),Z1776,Z1776⟩,⟨(R u53 Z2726 53),Z7173,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u112 Z791 112),(R Z4824 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1790,Z6154,Z1790,Z1790⟩,⟨(R u117 Z2737 117),Z7191,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3875,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5013 u45 45) u109 109),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2013,(R (R (R Z6565 u30 30) u64 64) u128 128),Z2013,Z2013⟩,⟨(R Z2910 u128 128),(R (R (R Z7452 u30 30) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4270,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R (R Z5393 u45 45) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2188,(R (R Z6817 u64 64) u128 128),Z2188,Z2188⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7722 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z623 u45 45),Z4600,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1553,(R (R Z5726 u45 45) u109 109),Z1553,Z1553⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),Z7017,(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z895 86),(R (R (R Z4860 u45 45) u78 78) u109 109),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1833 4),Z6236,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2754 53),Z7272,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z249 u22 22),(R (R Z4002 u78 78) u102 102),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u86 Z1123 86),Z5056,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u112 Z2061 112),Z6638,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2933 121),(R Z7527 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z490,(R Z4334 u91 91),Z490,Z490⟩,⟨Z1325,(R Z5476 u91 91),Z1325,Z1325⟩,⟨Z2230,(R (R Z6862 u64 64) u128 128),Z2230,Z2230⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7765 u30 30) u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4644 u45 45) u109 109),Z663,Z663⟩,⟨Z1569,Z5782,Z1569,Z1569⟩,⟨Z2608,(R (R Z7052 u64 64) u128 128),Z2608,Z2608⟩,Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3757,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z966,(R Z4897 u78 78),Z966,Z966⟩,⟨Z1871,Z6334,Z1871,Z1871⟩,⟨(R u53 Z2817 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z330,Z4058,Z330,Z330⟩,⟨Z1160,(R (R Z5260 u45 45) u109 109),Z1160,Z1160⟩,⟨(R u121 Z2125 121),(R (R (R Z6708 u64 64) u111 111) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),Z7597,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4406,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1364,(R (R Z5551 u45 45) u109 109),Z1364,Z1364⟩,⟨(R u112 Z2275 112),(R Z6914 u111 111),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3259 u128 128),(R Z7805 u111 111),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z715,Z4718,Z715,Z715⟩,⟨(R u32 Z1614 32),(R (R Z5833 u45 45) u109 109),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2663,(R (R Z7081 u64 64) u128 128),Z2663,Z2663⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3827,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1002 68),(R Z4957 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1949,Z6430,Z1949,Z1949⟩,⟨Z2859,(R (R (R Z7396 u64 64) u111 111) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z366 68),Z4210,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1191 32),Z5312,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2166,Z6760,Z2166,Z2166⟩,⟨(R u57 Z3013 57),(R (R Z7666 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4546,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1474,(R (R (R Z5672 u45 45) u102 102) u109 109),Z1474,Z1474⟩,⟨Z2418,Z6975,Z2418,Z2418⟩,⟨Z3359,(R (R Z7832 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z734,(R Z4779 u78 78),Z734,Z734⟩,⟨Z1729,Z6058,Z1729,Z1729⟩,⟨Z2705,(R (R Z7144 u64 64) u128 128),Z2705,Z2705⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3683,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z814 1),(R (R (R (R Z4841 u45 45) u78 78) u102 102) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,Z6170,Z1808,Z1808⟩,⟨(R u117 Z2741 117),(R Z7199 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3879,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),(R (R Z5021 u45 45) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2026,(R Z6590 u111 111),Z2026,Z2026⟩,⟨(R u57 Z2917 57),(R (R Z7478 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4282 u45 45) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1282 u91 91),(R Z5421 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2198,(R Z6826 u111 111),Z2198,Z2198⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7732 u64 64) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R Z646 u78 78),Z4616,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1557 32),(R (R Z5731 u45 45) u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7023,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,(R (R (R Z4868 u45 45) u78 78) u109 109),Z905,Z905⟩,⟨(R u4 Z1838 4),Z6250,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2759 53),(R Z7287 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,(R Z4016 u78 78),Z281,Z281⟩,⟨(R u86 Z1127 86),(R (R (R Z5214 u45 45) u91 91) u109 109),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2066,Z6654,Z2066,Z2066⟩,⟨(R u121 Z2937 121),(R (R Z7563 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z503,(R Z4346 u91 91),Z503,Z503⟩,⟨Z1330,(R (R (R Z5484 u45 45) u91 91) u109 109),Z1330,Z1330⟩,⟨(R Z2238 u111 111),(R (R Z6877 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3205 u128 128),(R Z7773 u111 111),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4648 u45 45) u109 109),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1573,(R (R Z5792 u45 45) u109 109),Z1573,Z1573⟩,⟨Z2623,Z7062,Z2623,Z2623⟩,Z3475⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3780,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,Z4926,Z970,Z970⟩,⟨(R u117 Z1909 117),(R (R Z6348 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2821 53),(R Z7353 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4088,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1169,(R (R Z5277 u45 45) u109 109),Z1169,Z1169⟩,⟨Z2145,Z6719,Z2145,Z2145⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7615 u111 111),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4481 u45 45) u102 102) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1396,(R (R Z5561 u45 45) u109 109),Z1396,Z1396⟩,⟨(R u124 Z2284 124),(R (R Z6931 u64 64) u128 128),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3317,(R (R Z7814 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z719,(R Z4735 u78 78),Z719,Z719⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5859,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2672,(R (R Z7106 u64 64) u128 128),Z2672,Z2672⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3833,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1010 68),Z4968,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1982,Z6470,Z1982,Z1982⟩,⟨Z2882,Z7412,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4222 u45 45) u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u86 Z1212 86),(R Z5352 u102 102),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2173,Z6773,Z2173,Z2173⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7675 u111 111),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4556,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1481,(R (R (R Z5685 u45 45) u102 102) u109 109),Z1481,Z1481⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R Z6981 u64 64) u128 128),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3376,(R (R (R Z7841 u64 64) u111 111) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z742,(R (R Z4803 u78 78) u91 91),Z742,Z742⟩,⟨(R Z1760 u102 102),Z6086,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u124 Z2710 124),(R Z7160 u111 111),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z4848 u78 78) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1816,Z6200,Z1816,Z1816⟩,⟨(R u117 Z2745 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3883,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u86 Z1113 86),(R (R Z5031 u45 45) u109 109),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2030,(R (R Z6600 u64 64) u128 128),Z2030,Z2030⟩,⟨(R u57 Z2922 57),(R (R Z7488 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z459,Z4298,Z459,Z459⟩,⟨(R Z1310 u30 30),(R Z5430 u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2210,(R Z6839 u30 30),Z2210,Z2210⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7744 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4628 u45 45) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1561 32),Z5755,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2560,(R Z7031 u111 111),Z2560,Z2560⟩,Z3441⟩⟩,⟨⟨⟨Z35,Z3742,Z35,Z35⟩,⟨Z924,(R (R (R Z4877 u45 45) u78 78) u109 109),Z924,Z924⟩,⟨(R u68 Z1854 68),Z6278,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7297 u30 30),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z306,(R (R (R Z4020 u45 45) u78 78) u109 109),Z306,Z306⟩,⟨Z1135,Z5224,Z1135,Z1135⟩,⟨Z2083,(R (R Z6672 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u121 Z2942 121),Z7576,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z515,(R Z4364 u91 91),Z515,Z515⟩,⟨Z1338,(R (R (R Z5524 u45 45) u102 102) u109 109),Z1338,Z1338⟩,⟨(R Z2264 u48 48),(R (R Z6883 u64 64) u128 128),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3209,(R Z7788 u111 111),Z3209,Z3209⟩⟩,⟨⟨Z707,Z4686,Z707,Z707⟩,⟨Z1599,Z5810,Z1599,Z1599⟩,⟨Z2645,Z7071,Z2645,Z2645⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3789,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),Z4938,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1935,(R Z6390 u111 111),Z1935,Z1935⟩,⟨(R u117 Z2835 117),Z7364,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4104,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1177,(R (R Z5287 u45 45) u109 109),Z1177,Z1177⟩,⟨Z2154,Z6739,Z2154,Z2154⟩,⟨(R u121 Z2979 121),(R (R Z7629 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4498 u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 Z1435 124),Z5579,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2365,(R Z6943 u111 111),Z2365,Z2365⟩,⟨Z3337,Z7819,Z3337,Z3337⟩⟩,⟨⟨Z723,(R Z4742 u78 78),Z723,Z723⟩,⟨(R u65 Z1692 65),Z5970,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2694 124),(R (R Z7127 u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3840,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1016 68),Z4978,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1998,(R (R Z6492 u64 64) u128 128),Z1998,Z1998⟩,⟨Z2895,Z7428,Z2895,Z2895⟩⟩,⟨⟨Z387,Z4238,Z387,Z387⟩,⟨(R u86 Z1224 86),(R (R Z5365 u45 45) u109 109),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2180,Z6781,Z2180,Z2180⟩,⟨(R u121 Z3039 121),(R (R Z7684 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z595,Z4566,Z595,Z595⟩,⟨Z1497,Z5708,Z1497,Z1497⟩,⟨(R u112 Z2491 112),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3384,(R (R (R Z7847 u64 64) u111 111) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4809 u78 78) u91 91),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1764 u102 102),Z6106,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u53 Z2723 53),(R (R Z7169 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u22 22),(R Z4855 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1825 4),(R Z6222 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2750 117),(R (R Z7254 u30 30) u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3911,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1117 86),Z5043,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2040,(R (R Z6626 u64 64) u128 128),Z2040,Z2040⟩,⟨(R u57 Z2929 57),Z7508,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z466,(R (R Z4322 u91 91) u102 102),Z466,Z466⟩,⟨Z1315,(R Z5459 u91 91),Z1315,Z1315⟩,⟨Z2219,(R (R Z6845 u30 30) u111 111),Z2219,Z2219⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7753 u30 30) u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z656,(R (R Z4633 u45 45) u109 109),Z656,Z656⟩,⟨Z1565,(R (R Z5766 u45 45) u109 109),Z1565,Z1565⟩,⟨Z2585,Z7038,Z2585,Z2585⟩,Z3454⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3752,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z947,(R (R (R Z4882 u45 45) u78 78) u109 109),Z947,Z947⟩,⟨(R u68 Z1862 68),(R (R Z6292 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2807 53),Z7302,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z323,(R Z4032 u78 78),Z323,Z323⟩,⟨Z1151,(R (R (R Z5250 u45 45) u102 102) u109 109),Z1151,Z1151⟩,⟨(R u121 Z2112 121),(R Z6690 u111 111),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2951 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z526,Z4382,Z526,Z526⟩,⟨Z1347,Z5542,Z1347,Z1347⟩,⟨(R u112 Z2269 112),Z6904,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3234 u64 64),(R (R (R Z7795 u64 64) u111 111) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z711,Z4704,Z711,Z711⟩,⟨(R Z1603 u96 96),(R (R Z5827 u45 45) u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2659,Z7076,Z2659,Z2659⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3801,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z987 4),(R (R Z4944 u45 45) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1945,(R Z6410 u30 30),Z1945,Z1945⟩,⟨(R u117 Z2845 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4194 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1181,Z5302,Z1181,Z1181⟩,⟨Z2160,(R Z6745 u111 111),Z2160,Z2160⟩,⟨Z2999,(R Z7648 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4521 u45 45) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1469 u30 30),(R (R (R Z5655 u45 45) u102 102) u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2370 u45 45) u48 48),Z6965,(R (R Z2370 u45 45) u48 48),(R (R Z2370 u45 45) u48 48)⟩,⟨Z3352,(R Z7824 u111 111),Z3352,Z3352⟩⟩,⟨⟨Z729,(R Z4749 u78 78),Z729,Z729⟩,⟨(R u65 Z1703 65),(R (R Z6026 u64 64) u128 128),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 Z2700 124),(R Z7133 u30 30),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3866,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1043 53),Z5003,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2004,(R (R Z6530 u64 64) u128 128),Z2004,Z2004⟩,⟨(R Z2906 u128 128),(R Z7445 u30 30),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4252,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R (R Z5382 u45 45) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2184,(R Z6790 u111 111),Z2184,Z2184⟩,⟨(R u124 Z3092 124),(R (R (R Z7696 u30 30) u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z607,Z4582,Z607,Z607⟩,⟨Z1533,Z5716,Z1533,Z1533⟩,⟨(R (R u112 (R Z2501 u111 111) 112) u128 128),Z7009,(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128)⟩,⟨Z3412,(R (R (R Z7852 u64 64) u111 111) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R Z757 u111 111),(R Z4815 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1782,Z6134,Z1782,Z1782⟩,⟨(R u53 Z2729 53),(R Z7178 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u112 Z793 112),(R Z4825 u78 78),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1796,(R Z6158 u111 111),Z1796,Z1796⟩,⟨(R u117 Z2738 117),(R Z7192 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z175,Z3876,Z175,Z175⟩,⟨(R u117 Z1062 117),Z5017,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2016,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2016,Z2016⟩,⟨(R Z2911 u128 128),Z7457,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4274,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R (R Z5395 u45 45) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,(R Z6819 u30 30),Z2189,Z2189⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7727 u111 111),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z625 u45 45),Z4602,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u32 Z1554 32),(R (R Z5727 u45 45) u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R u112 Z2506 112) u128 128),Z7018,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z897 86),(R Z4862 u78 78),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1834 4),Z6238,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2755 53),(R Z7275 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z250,(R (R Z4004 u78 78) u102 102),Z250,Z250⟩,⟨(R u86 Z1124 86),(R (R Z5200 u45 45) u109 109),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2062,(R Z6642 u111 111),Z2062,Z2062⟩,⟨(R u121 Z2934 121),(R (R Z7528 u30 30) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4338 u45 45) u91 91) u109 109),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1326,(R Z5480 u91 91),Z1326,Z1326⟩,⟨Z2235,Z6863,Z2235,Z2235⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7766 u30 30) u111 111),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z665,(R (R Z4645 u45 45) u109 109),Z665,Z665⟩,⟨Z1570,Z5785,Z1570,Z1570⟩,⟨Z2610,Z7053,Z2610,Z2610⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3763,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z967 u91 91),(R Z4900 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1874 53),(R Z6338 u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2818 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z332,(R Z4062 u91 91),Z332,Z332⟩,⟨Z1162,Z5267,Z1162,Z1162⟩,⟨(R Z2131 u109 109),(R (R Z6710 u64 64) u128 128),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2956 57),Z7601,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4414,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1367,Z5555,Z1367,Z1367⟩,⟨(R u124 Z2278 124),(R (R Z6916 u64 64) u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7806,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z716,Z4730,Z716,Z716⟩,⟨(R u32 Z1623 32),(R (R Z5834 u45 45) u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2665,Z7087,Z2665,Z2665⟩,Z3539⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3829,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z4958 u45 45) u91 91) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1950,(R (R Z6446 u64 64) u128 128),Z1950,Z1950⟩,⟨Z2878,(R (R Z7397 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z367 68),Z4214,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1202 32),(R (R (R Z5319 u45 45) u91 91) u109 109),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2167,(R (R Z6763 u64 64) u128 128),Z2167,Z2167⟩,⟨(R u57 Z3014 57),Z7667,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4548,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1475,(R (R (R Z5681 u45 45) u102 102) u109 109),Z1475,Z1475⟩,⟨Z2419,Z6976,Z2419,Z2419⟩,⟨Z3372,(R Z7834 u111 111),Z3372,Z3372⟩⟩,⟨⟨Z736,(R (R (R Z4791 u45 45) u78 78) u109 109),Z736,Z736⟩,⟨Z1734,(R Z6062 u30 30),Z1734,Z1734⟩,⟨(R u124 Z2706 124),Z7148,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R Z4843 u78 78) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,Z6172,Z1813,Z1813⟩,⟨(R u117 Z2742 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3880,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),Z5025,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2027 u111 111),(R Z6592 u111 111),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2918 57),(R Z7483 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z436,Z4290,Z436,Z436⟩,⟨Z1288,(R Z5422 u91 91),Z1288,Z1288⟩,⟨Z2202,(R (R Z6828 u64 64) u128 128),Z2202,Z2202⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7737 u30 30),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4620,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1558 32),Z5746,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7026 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z908 86),(R Z4870 u78 78),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1848 68),(R Z6254 u30 30),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2761 53),(R (R Z7289 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z301,(R (R (R Z4017 u45 45) u78 78) u109 109),Z301,Z301⟩,⟨(R u86 Z1128 86),(R Z5217 u91 91),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u112 Z2073 112),Z6658,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2938 121),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z505,(R Z4350 u91 91),Z505,Z505⟩,⟨Z1335,(R (R (R Z5486 u45 45) u91 91) u109 109),Z1335,Z1335⟩,⟨Z2239,(R Z6878 u111 111),Z2239,Z2239⟩,⟨(R Z3206 u128 128),(R Z7779 u111 111),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z678 u30 30),Z4674,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1593,(R (R Z5794 u45 45) u109 109),Z1593,Z1593⟩,⟨Z2634,Z7064,Z2634,Z2634⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3782,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4929 u45 45) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),Z6350,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2822 53),(R (R Z7359 u30 30) u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4089 u45 45) u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1172,Z5281,Z1172,Z1172⟩,⟨Z2147,Z6725,Z2147,Z2147⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7617 u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4482 u45 45) u102 102) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1399 32),(R (R Z5562 u45 45) u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6934,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3319,(R (R (R Z7816 u64 64) u111 111) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z720,(R (R Z4736 u78 78) u91 91),Z720,Z720⟩,⟨Z1659,Z5868,Z1659,Z1659⟩,⟨Z2673,(R Z7108 u30 30),Z2673,Z2673⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3835,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1012 68),Z4969,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1984,(R (R Z6489 u64 64) u128 128),Z1984,Z1984⟩,⟨(R Z2883 u64 64),(R Z7413 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4224 u45 45) u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1215,(R (R (R Z5355 u45 45) u102 102) u109 109),Z1215,Z1215⟩,⟨Z2175,Z6775,Z2175,Z2175⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7677 u64 64) u128 128),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4557 u45 45) u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1485,(R (R (R Z5686 u45 45) u102 102) u109 109),Z1485,Z1485⟩,⟨(R (R Z2424 u45 45) u48 48),(R (R Z6991 u64 64) u128 128),(R (R Z2424 u45 45) u48 48),(R (R Z2424 u45 45) u48 48)⟩,⟨Z3378,(R (R Z7842 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z743,(R (R Z4804 u78 78) u91 91),Z743,Z743⟩,⟨(R Z1761 u102 102),(R Z6090 u111 111),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2715,(R (R Z7162 u64 64) u128 128),Z2715,Z2715⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,(R Z4850 u78 78),Z859,Z859⟩,⟨Z1817,Z6206,Z1817,Z1817⟩,⟨(R u117 Z2747 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3884,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1114 86),(R (R Z5032 u45 45) u109 109),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2033,Z6602,Z2033,Z2033⟩,⟨(R u57 Z2926 57),Z7490,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z461,Z4306,Z461,Z461⟩,⟨(R Z1311 u30 30),(R (R (R (R Z5446 u45 45) u91 91) u102 102) u109 109),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2212,(R Z6840 u30 30),Z2212,Z2212⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7745 u30 30) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4629 u45 45) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1562 32),(R (R Z5762 u45 45) u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2576,(R (R Z7033 u64 64) u128 128),Z2576,Z2576⟩,Z3443⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3745,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z935,(R (R (R Z4878 u45 45) u78 78) u109 109),Z935,Z935⟩,⟨(R u68 Z1857 68),(R Z6282 u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2784 117),Z7298,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z307,(R Z4026 u78 78),Z307,Z307⟩,⟨Z1137,(R (R Z5227 u45 45) u109 109),Z1137,Z1137⟩,⟨(R u57 Z2086 57),(R Z6678 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2943 121),(R (R Z7577 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z517,(R Z4366 u91 91),Z517,Z517⟩,⟨Z1339,(R Z5526 u102 102),Z1339,Z1339⟩,⟨(R Z2266 u60 60),(R Z6898 u111 111),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3211,(R (R Z7790 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z708,Z4690,Z708,Z708⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5823 u45 45) u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2646,(R Z7072 u30 30),Z2646,Z2646⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3792,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z982 4),(R Z4940 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1937,(R (R Z6398 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u117 Z2836 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4108,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1178,(R (R Z5288 u45 45) u109 109),Z1178,Z1178⟩,⟨Z2157,Z6740,Z2157,Z2157⟩,⟨(R u121 Z2980 121),Z7639,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4506 u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 Z1436 124),Z5583,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2366,(R (R Z6945 u64 64) u128 128),Z2366,Z2366⟩,⟨Z3339,(R Z7820 u111 111),Z3339,Z3339⟩⟩,⟨⟨Z724,(R (R (R Z4743 u45 45) u78 78) u109 109),Z724,Z724⟩,⟨(R u65 Z1694 65),(R Z5990 u30 30),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2696,(R Z7128 u30 30),Z2696,Z2696⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3841,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1023,(R (R (R Z4994 u45 45) u102 102) u109 109),Z1023,Z1023⟩,⟨Z2001,(R Z6494 u30 30),Z2001,Z2001⟩,⟨Z2897,(R (R Z7433 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z389 1),Z4246,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1233 u96 96),Z5367,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2181,(R Z6783 u30 30),Z2181,Z2181⟩,⟨(R u124 Z3086 124),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z599,Z4567,Z599,Z599⟩,⟨Z1498,(R (R Z5709 u45 45) u109 109),Z1498,Z1498⟩,⟨(R u112 Z2493 112),Z7005,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3385,(R Z7849 u111 111),Z3385,Z3385⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4811 u78 78) u91 91),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1765,Z6110,Z1765,Z1765⟩,⟨(R u53 Z2724 53),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u22 22),(R Z4857 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1827 4),(R Z6224 u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2751 117),(R (R (R Z7256 u30 30) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3982 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1118 86),Z5046,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2052 u48 48),(R (R Z6628 u64 64) u128 128),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2930 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z482,(R Z4326 u91 91),Z482,Z482⟩,⟨Z1316,(R (R (R Z5465 u45 45) u91 91) u109 109),Z1316,Z1316⟩,⟨Z2223,(R (R (R Z6847 u30 30) u64 64) u128 128),Z2223,Z2223⟩,⟨Z3158,(R (R (R Z7758 u30 30) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z657,(R (R Z4634 u45 45) u109 109),Z657,Z657⟩,⟨Z1566,(R (R Z5767 u45 45) u109 109),Z1566,Z1566⟩,⟨Z2598,Z7042,Z2598,Z2598⟩,Z3456⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3753,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z950,(R Z4893 u78 78),Z950,Z950⟩,⟨(R u68 Z1863 68),Z6306,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2808 53),Z7303,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z327,(R Z4034 u78 78),Z327,Z327⟩,⟨Z1153,(R Z5257 u102 102),Z1153,Z1153⟩,⟨(R u121 Z2117 121),(R (R Z6698 u64 64) u128 128),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2952 57),(R Z7588 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z532,(R (R Z4389 u45 45) u109 109),Z532,Z532⟩,⟨Z1349,(R (R Z5543 u45 45) u109 109),Z1349,Z1349⟩,⟨(R u124 Z2271 124),(R Z6907 u30 30),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z3235 u64 64),Z7797,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z712,Z4706,Z712,Z712⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5828 u45 45) u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2660,Z7077,Z2660,Z2660⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3806,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z989 4),Z4950,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1946,Z6416,Z1946,Z1946⟩,⟨(R u117 Z2846 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4196 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1182,Z5303,Z1182,Z1182⟩,⟨Z2161,(R (R Z6747 u64 64) u128 128),Z2161,Z2161⟩,⟨(R u57 Z3010 57),(R (R (R Z7651 u30 30) u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4522 u45 45) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1470 u30 30),(R Z5663 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2371 u45 45) u48 48),Z6967,(R (R Z2371 u45 45) u48 48),(R (R Z2371 u45 45) u48 48)⟩,⟨Z3353,(R Z7827 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z730,(R Z4750 u78 78),Z730,Z730⟩,⟨Z1706,(R (R Z6028 u64 64) u128 128),Z1706,Z1706⟩,⟨(R u124 Z2701 124),(R (R (R Z7136 u30 30) u64 64) u128 128),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3868,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5004 u45 45) u109 109),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2007,(R (R Z6532 u64 64) u128 128),Z2007,Z2007⟩,⟨(R Z2907 u128 128),(R Z7448 u30 30),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4254 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1253 57),Z5386,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2185,(R (R Z6792 u64 64) u128 128),Z2185,Z2185⟩,⟨(R u124 Z3093 124),(R (R Z7704 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z620,Z4586,Z620,Z620⟩,⟨(R u86 Z1535 86),(R (R Z5717 u45 45) u109 109),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z7010,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3413⟩,⟨⟨Z758,(R Z4817 u78 78),Z758,Z758⟩,⟨Z1787,Z6138,Z1787,Z1787⟩,⟨(R u53 Z2732 53),Z7180,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3677,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4838 u78 78) u102 102),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1797,(R (R Z6166 u64 64) u128 128),Z1797,Z1797⟩,⟨(R u117 Z2739 117),Z7197,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3877,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1064 117),Z5019,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2024 u111 111),(R (R (R Z6567 u30 30) u64 64) u128 128),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2914 57),(R (R Z7460 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4275,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R (R Z5396 u45 45) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,Z6822,Z2194,Z2194⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7729 u64 64) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z637,Z4606,Z637,Z637⟩,⟨(R u32 Z1555 32),(R (R Z5728 u45 45) u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7019 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3721,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z901 86),(R Z4866 u78 78),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1836 4),Z6242,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2756 53),(R Z7280 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4008 u78 78),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u86 Z1125 86),(R Z5208 u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u112 Z2064 112),(R (R Z6650 u64 64) u128 128),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2935 121),(R (R (R Z7530 u30 30) u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z492 u78 78),(R (R (R Z4339 u45 45) u91 91) u109 109),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1328,(R (R (R Z5482 u45 45) u91 91) u109 109),Z1328,Z1328⟩,⟨(R Z2236 u111 111),(R Z6871 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3183 u30 30),(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z667,(R (R Z4646 u45 45) u109 109),Z667,Z667⟩,⟨Z1571,(R (R Z5790 u45 45) u109 109),Z1571,Z1571⟩,⟨Z2611,(R Z7058 u30 30),Z2611,Z2611⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3775,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z968 u91 91),(R Z4903 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1877 53),(R Z6340 u111 111),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2819 53),Z7349,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z333,(R Z4076 u102 102),Z333,Z333⟩,⟨Z1163,(R (R Z5269 u45 45) u109 109),Z1163,Z1163⟩,⟨Z2136,(R (R Z6712 u64 64) u128 128),Z2136,Z2136⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7604 u64 64) u128 128),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z545 u91 91),Z4418,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1394,Z5558,Z1394,Z1394⟩,⟨(R u112 Z2279 112),Z6917,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7807 u64 64) u128 128),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z717,Z4732,Z717,Z717⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5837 u45 45) u109 109),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2666,(R (R Z7094 u64 64) u128 128),Z2666,Z2666⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3830,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1006 68),(R Z4961 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1977,(R (R Z6448 u64 64) u128 128),Z1977,Z1977⟩,⟨(R Z2880 u64 64),Z7407,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4220,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u86 Z1209 86),Z5331,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2169,(R Z6769 u30 30),Z2169,Z2169⟩,⟨(R u57 Z3015 57),(R Z7670 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4552,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1476,(R (R (R Z5682 u45 45) u102 102) u109 109),Z1476,Z1476⟩,⟨Z2420,Z6978,Z2420,Z2420⟩,⟨Z3373,(R Z7837 u111 111),Z3373,Z3373⟩⟩,⟨⟨Z737,(R (R Z4799 u78 78) u91 91),Z737,Z737⟩,⟨Z1736,Z6068,Z1736,Z1736⟩,⟨(R u124 Z2707 124),(R (R Z7151 u64 64) u128 128),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3686,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R Z4844 u78 78) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z6182,Z1814,Z1814⟩,⟨(R u117 Z2743 117),Z7220,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3881,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1103 86),Z5028,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z2028 u111 111),Z6594,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2920 57),(R (R Z7485 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z440,Z4291,Z440,Z440⟩,⟨Z1296,(R (R (R Z5423 u45 45) u91 91) u109 109),Z1296,Z1296⟩,⟨Z2207,Z6831,Z2207,Z2207⟩,⟨Z3105,(R (R (R Z7740 u30 30) u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4625 u45 45) u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1559 32),Z5749,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7028 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z914,(R Z4872 u78 78),Z914,Z914⟩,⟨(R u68 Z1851 68),Z6258,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2780 117),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z302,(R (R (R Z4018 u45 45) u78 78) u109 109),Z302,Z302⟩,⟨Z1129,(R Z5218 u91 91),Z1129,Z1129⟩,⟨(R u112 Z2076 112),(R Z6662 u111 111),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2939 121),Z7567,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z512,(R Z4354 u91 91),Z512,Z512⟩,⟨Z1336,(R (R (R Z5487 u45 45) u91 91) u109 109),Z1336,Z1336⟩,⟨(R Z2240 u111 111),(R (R Z6880 u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3207 u128 128),(R Z7784 u111 111),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z705,Z4676,Z705,Z705⟩,⟨Z1594,(R (R Z5795 u45 45) u109 109),Z1594,Z1594⟩,⟨Z2635,(R Z7065 u111 111),Z2635,Z2635⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3786,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),Z4936,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6362 u30 30),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u117 Z2833 117),(R (R (R Z7361 u30 30) u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4090 u45 45) u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1175,Z5284,Z1175,Z1175⟩,⟨Z2149,Z6736,Z2149,Z2149⟩,⟨(R u121 Z2977 121),(R Z7620 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4490 u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1400 32),(R (R Z5564 u45 45) u109 109),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6940,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3325,(R (R Z7817 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z721,(R Z4737 u78 78),Z721,Z721⟩,⟨(R u1 Z1663 1),Z5958,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2678,Z7114,Z2678,Z2678⟩,Z3569⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3837,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1013 68),(R (R Z4971 u45 45) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1986,(R (R Z6490 u64 64) u128 128),Z1986,Z1986⟩,⟨Z2891,(R (R Z7422 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z378 68),Z4230,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1218,Z5363,Z1218,Z1218⟩,⟨Z2177,(R Z6776 u111 111),Z2177,Z2177⟩,⟨(R u121 Z3036 121),(R (R Z7681 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4558 u45 45) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1495,(R Z5693 u102 102),Z1495,Z1495⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z6992 u30 30),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3380,(R Z7843 u111 111),Z3380,Z3380⟩⟩,⟨⟨Z745,(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),Z745,Z745⟩,⟨Z1762,(R (R Z6098 u64 64) u128 128),Z1762,Z1762⟩,⟨(R u53 Z2721 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R (R (R Z4851 u45 45) u78 78) u109 109),Z864,Z864⟩,⟨Z1818,Z6214,Z1818,Z1818⟩,⟨(R u117 Z2748 117),(R Z7248 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3885,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1115 86),(R (R Z5034 u45 45) u109 109),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2034,Z6606,Z2034,Z2034⟩,⟨(R u57 Z2927 57),Z7492,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z462,Z4310,Z462,Z462⟩,⟨(R Z1313 u30 30),(R Z5454 u91 91),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2215,(R Z6843 u30 30),Z2215,Z2215⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7747 u30 30) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z653,(R (R Z4630 u45 45) u109 109),Z653,Z653⟩,⟨(R u32 Z1563 32),(R (R Z5763 u45 45) u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2581,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2581,Z2581⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3749,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z938,(R (R (R Z4879 u45 45) u78 78) u109 109),Z938,Z938⟩,⟨(R u68 Z1859 68),(R Z6284 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7299,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z315,(R Z4030 u78 78),Z315,Z315⟩,⟨Z1146,Z5233,Z1146,Z1146⟩,⟨(R u57 Z2097 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2944 121),Z7580,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z518,(R Z4368 u91 91),Z518,Z518⟩,⟨Z1340,Z5532,Z1340,Z1340⟩,⟨(R (R Z2267 u48 48) u60 60),(R (R Z6900 u64 64) u128 128),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R Z3232 u64 64),(R Z7791 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z709,Z4692,Z709,Z709⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5824 u45 45) u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2649,Z7073,Z2649,Z2649⟩,Z3496⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3794,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z984 4),Z4942,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1939,(R (R Z6400 u64 64) u128 128),Z1939,Z1939⟩,⟨(R u117 Z2843 117),Z7370,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4116,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1179,(R (R Z5290 u45 45) u109 109),Z1179,Z1179⟩,⟨Z2158,Z6742,Z2158,Z2158⟩,⟨(R u121 Z2981 121),Z7641,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4514,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5586,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2367,(R (R Z6958 u64 64) u128 128),Z2367,Z2367⟩,⟨Z3341,Z7821,Z3341,Z3341⟩⟩,⟨⟨Z725,(R Z4745 u78 78),Z725,Z725⟩,⟨(R u65 Z1698 65),Z6014,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2697 124),(R Z7129 u30 30),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3854,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1038 53),(R Z4998 u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2002,Z6498,Z2002,Z2002⟩,⟨Z2898,Z7440,Z2898,Z2898⟩⟩,⟨⟨(R u1 Z392 1),Z4248,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z5373,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2182,Z6784,Z2182,Z2182⟩,⟨(R u124 Z3087 124),(R (R Z7687 u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z602,Z4570,Z602,Z602⟩,⟨Z1499,Z5711,Z1499,Z1499⟩,⟨(R u112 Z2495 112),(R Z7006 u111 111),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3386,(R (R (R Z7850 u64 64) u111 111) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4812 u78 78) u91 91),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1773,Z6118,Z1773,Z1773⟩,⟨(R u53 Z2725 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z888,(R Z4858 u78 78),Z888,Z888⟩,⟨(R u4 Z1828 4),(R (R Z6232 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2752 117),Z7261,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z225,(R Z3986 u78 78),Z225,Z225⟩,⟨(R u86 Z1119 86),Z5050,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2055 u48 48),Z6630,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2931 121),Z7514,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4327 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1317,(R Z5472 u91 91),Z1317,Z1317⟩,⟨Z2224,Z6852,Z2224,Z2224⟩,⟨(R Z3179 u64 64),(R Z7759 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z659,(R (R Z4641 u45 45) u109 109),Z659,Z659⟩,⟨Z1567,Z5774,Z1567,Z1567⟩,⟨Z2602,Z7048,Z2602,Z2602⟩,Z3463⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3754,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z956,(R Z4894 u78 78),Z956,Z956⟩,⟨(R u68 Z1864 68),(R Z6310 u30 30),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2809 53),(R Z7304 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z328,(R Z4042 u78 78),Z328,Z328⟩,⟨Z1154,Z5258,Z1154,Z1154⟩,⟨(R u121 Z2119 121),(R (R Z6700 u64 64) u128 128),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2953 57),(R (R Z7594 u30 30) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4390 u45 45) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1358,Z5545,Z1358,Z1358⟩,⟨(R u112 Z2273 112),Z6910,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3237,(R Z7800 u111 111),Z3237,Z3237⟩⟩,⟨⟨Z713,Z4708,Z713,Z713⟩,⟨(R u32 Z1611 32),(R (R Z5830 u45 45) u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2661,Z7078,Z2661,Z2661⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3823,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z990 4),Z4951,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1947,Z6418,Z1947,Z1947⟩,⟨(R u117 Z2847 117),(R Z7392 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4198,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1187 32),Z5305,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2162,Z6749,Z2162,Z2162⟩,⟨(R u57 Z3011 57),Z7656,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4532,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1471 u30 30),(R (R (R Z5664 u45 45) u102 102) u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2386 112),(R Z6968 u111 111),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3355,(R (R Z7829 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z732,(R (R Z4769 u78 78) u91 91),Z732,Z732⟩,⟨Z1712,Z6040,Z1712,Z1712⟩,⟨(R u124 Z2703 124),Z7141,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3873,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5007,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2009,(R Z6534 u30 30),Z2009,Z2009⟩,⟨Z2908,(R Z7449 u30 30),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z421 65),Z4258,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),Z5389,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2186,(R (R Z6805 u64 64) u128 128),Z2186,Z2186⟩,⟨(R u124 Z3094 124),Z7708,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4590 u45 45) u109 109),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u86 Z1544 86),Z5719,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),(R Z7013 u111 111),(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3415⟩,⟨⟨(R u32 Z761 32),(R (R (R Z4818 u45 45) u78 78) u109 109),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1788,Z6142,Z1788,Z1788⟩,⟨(R u53 Z2735 53),Z7184,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29018 ok29018)
