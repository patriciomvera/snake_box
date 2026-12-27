import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s31372 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95666437472284) (lf 990910677626060856) (lf 90117)) (node (lf 1351717) (lf 8456634396) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 126451354222646) (lf 13356277955) (lf 13356277955)) (node (lf 2056395) (lf 7969930265536739541004) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 1035923578652311557) (lf 1006739467) (lf 1006739467)) (node (lf 11745452171) (lf 119857371365454) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386436) (lf 116556688949326) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7986798679) (lf 6493974571253223391252) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 8926494798) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 963864886579478572) (lf 11879702701) (lf 11879702701)) (node (lf 12544308436063486623812) (lf 882786897469407252) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3178789) (lf 7674692293861860409366) (lf 3178789) (lf 3178789))) (node (node (lf 50031738707987) (lf 963865983540641820) (lf 50031738707987) (lf 50031738707987)) (node (lf 101716906541208) (lf 837768494254080052) (lf 101716906541208) (lf 101716906541208)) (node (lf 14832853197) (lf 6051198665889813790732) (lf 14832853197) (lf 14832853197)) (node (lf 3391829) (lf 7305766425083811184672) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138823) (lf 8455946245) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 918829992099020846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758963909) (lf 981886979388588090) (lf 13758963909) (lf 13758963909)) (node (lf 7584210991) (lf 6789122473134578204686) (lf 7584210991) (lf 7584210991))) (node (node (lf 42333143932939) (lf 102263507337270) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318390292621) (lf 119857371545690) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 963886876006727764) (lf 121509793800333) (lf 121509793800333)) (node (lf 1711436586065756220) (lf 7010555462912068419604) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 46732801187861) (lf 117656200593415) (lf 46732801187861) (lf 46732801187861)) (node (lf 837768498751226002) (lf 963865983540707374) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9003002018649834291348) (lf 882793494539173920) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260721) (lf 990879889286758426) (lf 3260721) (lf 3260721))) (node (node (lf 981886983952621706) (lf 112155286749212) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9224227824150619963546) (lf 8043744285419708792884) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810593) (lf 5903651734897633214476) (lf 1810593) (lf 1810593)) (node (lf 3162463) (lf 7674638258362913259556) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1613957) (lf 10604306510) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 98966650617908) (lf 1384489) (lf 1384489)) (node (lf 1035937878814244998) (lf 981886980865081402) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974899) (lf 6936768483318561112078) (lf 974899) (lf 974899))) (node (node (lf 9961593089371192508422) (lf 918836587491065914) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8707709974640019669132) (lf 7896017206044386557996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523155985) (lf 117656066588758) (lf 44535523155985) (lf 44535523155985)) (node (lf 3293449) (lf 7969876226739257507860) (lf 3293449) (lf 3293449))) (node (node (lf 10256777044238822162438) (lf 8926511216) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 103916265447589) (lf 918829989012013102) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 882806688678707256) (lf 135804116066455) (lf 135804116066455)) (node (lf 3473723) (lf 6493992592248802672672) (lf 3473723) (lf 3473723))) (node (node (lf 88521357615247) (lf 102262903357468) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685107373) (lf 1035930175722176566) (lf 12685107373) (lf 12685107373)) (node (lf 1892455) (lf 7969714092754625363980) (lf 1892455) (lf 1892455)) (node (lf 3457393) (lf 7969840207837843128358) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1187975) (lf 10604306558) (lf 1187975) (lf 1187975)) (node (lf 12416589993) (lf 963872585442574394) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 954875279644983372) (lf 14027399365) (lf 14027399365)) (node (lf 1024117) (lf 6789077440436839301140) (lf 1024117) (lf 1024117))) (node (node (lf 3288473613) (lf 1035940071326973957) (lf 3288473613) (lf 3288473613)) (node (lf 131403384938639) (lf 8486340038001930223660) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107586627) (lf 828739303894351884) (lf 6107586627) (lf 6107586627)) (node (lf 3326229) (lf 6494001593950499291158) (lf 3326229) (lf 3326229))) (node (node (lf 3825475609) (lf 10604118044) (lf 3825475609) (lf 3825475609)) (node (lf 34638307680295) (lf 981880384734838830) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384969) (lf 120960238510160) (lf 14564384969) (lf 14564384969)) (node (lf 3211591) (lf 6936768493214165762080) (lf 3211591) (lf 3211591))) (node (node (lf 1297054836503805968) (lf 981901273039798300) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12819308721) (lf 7516831798) (lf 12819308721) (lf 12819308721)) (node (lf 893003) (lf 7674674273965792755724) (lf 893003) (lf 893003)) (node (lf 3391869) (lf 7969876242132420296752) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 155655) (lf 102263507337244) (lf 7969885255928744820796) (lf 155655)) (node (lf 10773132748219717271556) (lf 94568603631660) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14161600707) (lf 8456634422) (lf 14161600707) (lf 14161600707)) (node (lf 8389533805) (lf 6124985643284297842702) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812062219) (lf 95666438127662) (lf 1812062219) (lf 1812062219)) (node (lf 26941055131661) (lf 10604232782) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124496039062568972) (lf 117656066375758) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577773782) (lf 7305631310497920057364) (lf 16577773782) (lf 16577773782))) (node (node (lf 10134659219) (lf 1035944469373550597) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 981879285088993324) (lf 11879686289) (lf 11879686289)) (node (lf 121510599237829) (lf 138003474448404) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326245) (lf 990896381692985366) (lf 3326245) (lf 3326245))) (node (node (lf 10404369013426366930962) (lf 95665833492508) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 94905178124558541550665770) (lf 918833288352202804) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6107619407) (lf 6936642381429482881036) (lf 6107619407) (lf 6107619407)) (node (lf 3178841) (lf 7305793446681575456800) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597579) (lf 94568603549703) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 981880386882322478) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 102263037739066) (lf 1630279) (lf 1630279)) (node (lf 8523735087) (lf 7674566188674247294990) (lf 8523735087) (lf 8523735087))) (node (node (lf 80999653353768227677749252) (lf 5234933767) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 126454441410662) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707800064226900869260) (lf 981901275321548884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 14093884496544902529086) (lf 6936804515414115024916) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 117110136283283) (lf 119854284357639) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538930286613) (lf 95665833558062) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973401671) (lf 138003474546720) (lf 5973401671) (lf 5973401671)) (node (lf 3424565) (lf 6936768489915630878746) (lf 3424565) (lf 3424565))) (node (node (lf 33537319477275) (lf 119852807667740) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504365) (lf 981883682330198068) (lf 33539064504365) (lf 33539064504365)) (node (lf 1712289) (lf 6936669403027247153164) (lf 1712289) (lf 1712289)) (node (lf 3318163) (lf 990895283120865316) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 119857371365383) (lf 581639) (lf 581639)) (node (lf 335911) (lf 112160789856310) (lf 335911) (lf 335911)) (node (lf 5436416071) (lf 1035930177198932026) (lf 5436416071) (lf 5436416071)) (node (lf 111830139851395718072385586) (lf 7674674275065304383502) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 96217938911371) (lf 963872583764852794) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637904994343) (lf 810742499382820908) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396576851988690042896) (lf 1035947769519194202) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3244301) (lf 6125012669280108625942) (lf 3244301) (lf 3244301))) (node (node (lf 711652314142883974) (lf 9060728956) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 134702591025301) (lf 95665028448302) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 882808887701962812) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162431) (lf 7969732118148251156512) (lf 3162431) (lf 3162431))) (node (node (lf 87421577519247) (lf 963882476215304220) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564735) (lf 112155421147190) (lf 1564735) (lf 1564735)) (node (lf 135805189808295) (lf 7674584201973245181964) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391859) (lf 6936804530807277813808) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1187973) (lf 954857687928700972) (lf 1187973) (lf 1187973)) (node (lf 3020251171) (lf 102265185599546) (lf 3020251171) (lf 3020251171)) (node (lf 1663051) (lf 963882478899740748) (lf 1663051) (lf 1663051)) (node (lf 8389566517) (lf 990874391325884436) (lf 8389566517) (lf 8389566517))) (node (node (lf 5436219409) (lf 112158642372615) (lf 5436219409) (lf 5436219409)) (node (lf 8781442908838841073806) (lf 7822338316140471222316) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14295916739) (lf 120955675107340) (lf 14295916739) (lf 14295916739)) (node (lf 3277079) (lf 7674593214670058078230) (lf 3277079) (lf 3277079))) (node (node (lf 10805780631) (lf 837764092583575580) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123407855638) (lf 95665968250926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 977398781112287384) (lf 6051171644292049518604) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3342663) (lf 990888685782564896) (lf 3342663) (lf 3342663))) (node (node (lf 1297054836503805968) (lf 116556688949276) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1564833) (lf 981901273039798326) (lf 1564833) (lf 1564833)) (node (lf 909355) (lf 7231970430594467725324) (lf 909355) (lf 909355)) (node (lf 3506557) (lf 990906279042613296) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548875) (lf 116557158711324) (lf 7969876249829001691198) (lf 548875)) (node (lf 11342749859) (lf 981879287370694700) (lf 11342749859) (lf 11342749859)) (node (lf 97926090784102505085681668) (lf 7896125300132025040954) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389500973) (lf 7010429358823966933006) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624254603) (lf 954862085975212084) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350157) (lf 116558836662356) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 119855089664078) (lf 112713566560397) (lf 112713566560397)) (node (lf 1024123) (lf 6789140490831622602772) (lf 1024123) (lf 1024123))) (node (node (lf 10403111059) (lf 116556688949253) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 94566322405420) (lf 3959857203) (lf 3959857203)) (node (lf 134705007206597) (lf 846761398985261082) (lf 134705007206597) (lf 134705007206597)) (node (lf 3309863) (lf 990906277297782806) (lf 3309863) (lf 3309863))) (node (node (lf 102815008776331) (lf 98961281417244) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124557991190806554) (lf 1035926877187457076) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 192420575363150) (lf 7969660049559096819724) (lf 192420575363150) (lf 192420575363150)) (node (lf 3293529) (lf 7674737335355692335136) (lf 3293529) (lf 3293529)))) (node (node (node (lf 7158066364012550996100) (lf 95668115193863) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127004935774371) (lf 95668115849262) (lf 127004935774371) (lf 127004935774371)) (node (lf 98531217785703672605851654) (lf 954865383100809274) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7583965233) (lf 6936714440123032567822) (lf 7583965233) (lf 7583965233))) (node (node (lf 112711552868493) (lf 117656804573238) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460010125) (lf 10604232828) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 116556689178708) (lf 5436465223) (lf 5436465223)) (node (lf 3293443) (lf 990893083023835156) (lf 3293443) (lf 3293443))) (node (node (lf 7822230218758660702340) (lf 119855828156506) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 7822257252446690033710) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839052823) (lf 120957285720100) (lf 5839052823) (lf 5839052823)) (node (lf 3424567) (lf 7674692296060883664922) (lf 3424567) (lf 3424567))) (node (node (lf 18143888187405) (lf 8456159260) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860077) (lf 1035926878798266420) (lf 68723570860077) (lf 68723570860077)) (node (lf 811043) (lf 990876589812301836) (lf 811043) (lf 811043)) (node (lf 3309929) (lf 6936768496512700645414) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1630343) (lf 10604290160) (lf 1630343) (lf 1630343)) (node (lf 3825606697) (lf 119857371365430) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 102263038115898) (lf 5973286981) (lf 5973286981)) (node (lf 2007219) (lf 990895281644470286) (lf 2007219) (lf 2007219))) (node (node (lf 783713206245908614) (lf 102262098051077) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 91277957943850287122169894) (lf 981879282806997036) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432081) (lf 126452159610982) (lf 14027432081) (lf 14027432081)) (node (lf 3244303) (lf 6493974572352735019030) (lf 3244303) (lf 3244303))) (node (node (lf 1253401) (lf 10603642908) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 954858786031042606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401685) (lf 120958896332860) (lf 5973401685) (lf 5973401685)) (node (lf 3547567) (lf 6936723457217891975200) (lf 3547567) (lf 3547567))) (node (node (lf 7010483411371519295630) (lf 112158642372636) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216672815) (lf 1035940071326974006) (lf 69823216672815) (lf 69823216672815)) (node (lf 135255433986214) (lf 990883186882166796) (lf 135255433986214) (lf 135255433986214)) (node (lf 3252619) (lf 7231970450385677025328) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1253521) (lf 94567060701228) (lf 1253521) (lf 1253521)) (node (lf 3959775267) (lf 963882481047224396) (lf 3959775267) (lf 3959775267)) (node (lf 5302214667) (lf 1035940072937799756) (lf 5302214667) (lf 5302214667)) (node (lf 16443416757) (lf 6789095454835348815892) (lf 16443416757) (lf 16443416757))) (node (node (lf 14026940559) (lf 117653516173319) (lf 14026940559) (lf 14026940559)) (node (lf 1450033) (lf 963864884029276204) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 120955809325070) (lf 14430134419) (lf 14430134419)) (node (lf 3277083) (lf 7231916392896497319958) (lf 3277083) (lf 3277083))) (node (node (lf 12416393365) (lf 963864884028997660) (lf 12416393365) (lf 12416393365)) (node (lf 3825655861) (lf 963869282075590708) (lf 3825655861) (lf 3825655861)) (node (lf 121510733439131) (lf 6936615359831718608908) (lf 121510733439131) (lf 121510733439131)) (node (lf 3457359) (lf 7674674284960909033504) (lf 3457359) (lf 3457359))) (node (node (lf 1335331) (lf 117656200593436) (lf 1335331) (lf 1335331)) (node (lf 1548449) (lf 1035945568885194806) (lf 1548449) (lf 1548449)) (node (lf 109412288176133264657432618) (lf 990895281510252556) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3408255) (lf 990895284463042616) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8321728517) (lf 7969930296323065118788) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 94568604221484) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289283) (lf 918836586887086138) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906480301) (lf 6936651389728249266190) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476885643) (lf 98964972994612) (lf 11476885643) (lf 11476885643)) (node (lf 90673421238059478307651596) (lf 117658348290134) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 8322416718) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056411) (lf 6936723450620822208532) (lf 2056411) (lf 2056411))) (node (node (lf 7748434236364146507923) (lf 981902375571374166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 810743598760230958) (lf 12148170915) (lf 12148170915)) (node (lf 8117540287063797563540) (lf 138003474497562) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3522861) (lf 6936696432321592819738) (lf 3522861) (lf 3522861))) (node (node (lf 120409073868939) (lf 98963563118620) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015911276699) (lf 8486457135990288580660) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810649) (lf 6493929530858903093260) (lf 1810649) (lf 1810649)) (node (lf 3440987) (lf 990906277968871456) (lf 3440987) (lf 3440987)))) (node (node (node (lf 565253) (lf 10603642885) (lf 565253) (lf 565253)) (node (lf 8486285992611741450374) (lf 98966650339380) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118210990497987) (lf 963872582355566650) (lf 118210990497987) (lf 118210990497987)) (node (lf 958547) (lf 7231871352502177021966) (lf 958547) (lf 958547))) (node (node (lf 918828891447050372) (lf 8926494774) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936768500368374268044) (lf 783720901484331052) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364581849158054887438) (lf 981902374833176662) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 3178761) (lf 7969840197942238478356) (lf 3178761) (lf 3178761))) (node (node (lf 10256632912558071889926) (lf 126452293746693) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973740181) (lf 837765195719196718) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 1130506872374657072) (lf 135804250415303) (lf 135804250415303)) (node (lf 3309881) (lf 990899680496353306) (lf 3309881) (lf 3309881))) (node (node (lf 10478020867438799962132) (lf 963872580610506780) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570810909) (lf 918836583665713206) (lf 68723570810909) (lf 68723570810909)) (node (lf 16376496292) (lf 6936696424625011425292) (lf 16376496292) (lf 16376496292)) (node (lf 3539307) (lf 7674674288259443916838) (lf 3539307) (lf 3539307)))) (node (node (node (lf 335897) (lf 10604306556) (lf 335897) (lf 335897)) (node (lf 11879653543) (lf 10604232758) (lf 11879653543) (lf 11879653543)) (node (lf 729161) (lf 112157702864972) (lf 729161) (lf 729161)) (node (lf 2056403) (lf 990900779202691086) (lf 2056403) (lf 2056403))) (node (node (lf 2214731791) (lf 102263507877946) (lf 2214731791) (lf 2214731791)) (node (lf 97318524477583) (lf 94566456148012) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107603027) (lf 137999447515168) (lf 6107603027) (lf 6107603027)) (node (lf 3195157) (lf 7674566193072293806102) (lf 3195157) (lf 3195157))) (node (node (lf 5972893719) (lf 116558836432924) (lf 5972893719) (lf 5972893719)) (node (lf 34638441930803) (lf 963865986091106350) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973385241) (lf 972885278296047684) (lf 5973385241) (lf 5973385241)) (node (lf 3260741) (lf 7674593220167616217120) (lf 3260741) (lf 3260741))) (node (node (lf 855771900802154638) (lf 126450682937372) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819226783) (lf 116553870327862) (lf 12819226783) (lf 12819226783)) (node (lf 925737) (lf 7674638245168773726220) (lf 925737) (lf 925737)) (node (lf 3449251) (lf 990895283926171696) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646745) (lf 837765197128482862) (lf 1646745) (lf 1646745)) (node (lf 12550774955) (lf 112160790249548) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 963886874261880910) (lf 14698504387) (lf 14698504387)) (node (lf 974903) (lf 7969687075554907602964) (lf 974903) (lf 974903))) (node (node (lf 11879587985) (lf 126450682937349) (lf 11879587985) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 8043735273822407524396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972369477) (lf 747678908648046612) (lf 48933972369477) (lf 48933972369477)) (node (lf 3211553) (lf 7674674279463350894614) (lf 3211553) (lf 3211553))) (node (node (lf 14564139161) (lf 94566456066076) (lf 14564139161) (lf 14564139161)) (node (lf 3825639449) (lf 837768491972378676) (lf 3825639449) (lf 3825639449)) (node (lf 1126020867820175514) (lf 990869992742436876) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3260753) (lf 7231970441589584003104) (lf 3260753) (lf 3260753))) (node (node (lf 12013838499) (lf 119855223881756) (lf 12013838499) (lf 12013838499)) (node (lf 1450145) (lf 1035947767908483126) (lf 1450145) (lf 1450145)) (node (lf 1941675) (lf 990899679556829196) (lf 1941675) (lf 1941675)) (node (lf 126452897726469) (lf 7969876246530466807864) (lf 126452897726469) (lf 126452897726469)))))) (node (node (node (node (node (lf 155653) (lf 95666571690012) (lf 7674701321951836094524) (lf 155653)) (node (lf 29140078338083) (lf 8456732700) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624713411) (lf 126452159529014) (lf 13624713411) (lf 13624713411)) (node (lf 1663147) (lf 990906276626694156) (lf 1663147) (lf 1663147))) (node (node (lf 1812045835) (lf 1035923580733145134) (lf 1812045835) (lf 1812045835)) (node (lf 12550758563) (lf 126454441230414) (lf 12550758563) (lf 12550758563)) (node (lf 12248998395249496195084) (lf 981902372551442510) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7986798647) (lf 6789122476433113088020) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 8926511182) (lf 1543675923) (lf 1543675923)) (node (lf 11879702697) (lf 963864886713696300) (lf 11879702697) (lf 11879702697)) (node (lf 12544308436063486623764) (lf 891794096724164628) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3195173) (lf 7969840199041750106134) (lf 3195173) (lf 3195173))) (node (node (lf 50031738707979) (lf 981880382318559260) (lf 50031738707979) (lf 50031738707979)) (node (lf 1531963) (lf 837768495059386420) (lf 1531963) (lf 1531963)) (node (lf 121510733455565) (lf 6124985642184786214924) (lf 121510733455565) (lf 121510733455565)) (node (lf 3424597) (lf 7674701306558673305632) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204359) (lf 8926511132) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 95668115456046) (lf 1368103) (lf 1368103)) (node (lf 14295834821) (lf 1035930175722340410) (lf 14295834821) (lf 14295834821)) (node (lf 8523735143) (lf 6936696425724523053070) (lf 8523735143) (lf 8523735143))) (node (node (lf 24740957921293) (lf 112159112134710) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460059301) (lf 119857371643994) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960629901) (lf 963886876946251860) (lf 130306960629901) (lf 130306960629901)) (node (lf 1711436586065690684) (lf 7305703368091958116372) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 83417800140907063963435012) (lf 117656804900950) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 981880382318624814) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 936836690067718176) (lf 1761367) (lf 1761367)) (node (lf 3309873) (lf 990882088310046746) (lf 3309873) (lf 3309873))) (node (node (lf 981886983751221386) (lf 5234933788) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224218816401005428890) (lf 963869283820683316) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777873) (lf 6125012663782550487052) (lf 1777873) (lf 1777873)) (node (lf 3211615) (lf 990888686051000356) (lf 3211615) (lf 3211615)))) (node (node (node (lf 122887) (lf 116558836850772) (lf 122887) (lf 122887)) (node (lf 2751782949) (lf 98966650716212) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575395639430) (lf 981886981670387770) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811091) (lf 7305703364793423233038) (lf 811091) (lf 811091))) (node (node (lf 81605370723237347941498886) (lf 102263507501114) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707709976289488437388) (lf 8043591158634331406380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434513) (lf 117656200806486) (lf 62127843434513) (lf 62127843434513)) (node (lf 3326217) (lf 990900779605344276) (lf 3326217) (lf 3326217))) (node (node (lf 118207768879251) (lf 8456634375) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447573) (lf 918829989951537198) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270019068102) (lf 972878681226281016) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3522875) (lf 6789140497428692369440) (lf 3522875) (lf 3522875))) (node (node (lf 88521357582479) (lf 102263037575196) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399665325) (lf 102262098051126) (lf 103916399665325) (lf 103916399665325)) (node (lf 6912794663) (lf 990879888347234316) (lf 6912794663) (lf 6912794663)) (node (lf 3482023) (lf 990895283255083046) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253511) (lf 810742499852582956) (lf 1253511) (lf 1253511)) (node (lf 828759099802173604) (lf 981886983952089146) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14564270277) (lf 8043744298613848326220) (lf 14564270277) (lf 14564270277)) (node (lf 958549) (lf 6936651393026784149524) (lf 958549) (lf 958549))) (node (node (lf 5435957261) (lf 112159112429644) (lf 5435957261) (lf 5435957261)) (node (lf 131404458745999) (lf 837764096207568940) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107586579) (lf 846753702403866636) (lf 6107586579) (lf 6107586579)) (node (lf 3162391) (lf 6789149499130388987926) (lf 3162391) (lf 3162391))) (node (node (lf 5972959257) (lf 10604216348) (lf 5972959257) (lf 5972959257)) (node (lf 30239992635415) (lf 1035923579323858990) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384921) (lf 120960775381080) (lf 14564384921) (lf 14564384921)) (node (lf 3227975) (lf 7010555469509138186272) (lf 3227975) (lf 3227975))) (node (node (lf 158331889221656) (lf 1035944469373550620) (lf 158331889221656) (lf 158331889221656)) (node (lf 12819308705) (lf 8322138166) (lf 12819308705) (lf 12819308705)) (node (lf 892971) (lf 7969822179145682452492) (lf 892971) (lf 892971)) (node (lf 3416479) (lf 7674737344151785357360) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548871) (lf 102263641554972) (lf 990900782289698876) (lf 548871)) (node (lf 10773132750418740527108) (lf 837764099294576684) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 945866985711370435) (lf 8456732726) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 7584194637) (lf 6493920524759159963662) (lf 7584194637) (lf 7584194637))) (node (node (lf 9597722763) (lf 98964972421172) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 963886879093735508) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124497688531337228) (lf 117656200593486) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7986683961) (lf 7674566191972782178324) (lf 7986683961) (lf 7986683961))) (node (node (lf 10403094675) (lf 1035944471454072916) (lf 10403094675) (lf 10403094675)) (node (lf 797232803100295312) (lf 981879285223211052) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510599237781) (lf 846759199962005526) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162407) (lf 7674728322658879438870) (lf 3162407) (lf 3162407))) (node (node (lf 10404369013426366930954) (lf 95665967710236) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 94905178124558541550665754) (lf 918833288486420532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523571287) (lf 7010429357724455305228) (lf 8523571287) (lf 8523571287)) (node (lf 3211609) (lf 7674728328156437577760) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1335443) (lf 94568604295212) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 1035923582410866734) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630151028807) (lf 7896161328929044070458) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449731119) (lf 7969714093854136991758) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000833945388945089052676) (lf 116557158711350) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 126454441427046) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 981901275455766612) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3162371) (lf 7231952420594004721684) (lf 3162371) (lf 3162371))) (node (node (lf 117110136316053) (lf 119855089664005) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638464533) (lf 95665967775790) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986683991) (lf 846766896543399972) (lf 7986683991) (lf 7986683991)) (node (lf 3473717) (lf 990888685379911706) (lf 3473717) (lf 3473717))) (node (node (lf 15944730714125) (lf 126450682740764) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064504349) (lf 981883683135504436) (lf 33539064504349) (lf 33539064504349)) (node (lf 120960776274080) (lf 7010456379322219577356) (lf 120960776274080) (lf 120960776274080)) (node (lf 3342687) (lf 990896382632509476) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1171591) (lf 119857371734106) (lf 1171591) (lf 1171591)) (node (lf 3288670245) (lf 10603839542) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 1035930177333149754) (lf 5973286983) (lf 5973286983)) (node (lf 2023669) (lf 990893082621181966) (lf 2023669) (lf 2023669))) (node (node (lf 6420178585566483398790) (lf 963872583899070522) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 837764092583657516) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716465226540187664) (lf 119855089844314) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3260685) (lf 7010456384819777716246) (lf 3260685) (lf 3260685))) (node (node (lf 963853893275631750) (lf 94568603549724) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103915996881045) (lf 95665833754670) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270018969750) (lf 891816086956720188) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3244351) (lf 990882088712699936) (lf 3244351) (lf 3244351))) (node (node (lf 105014032031895) (lf 981896874993221660) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576148527) (lf 954875276826345526) (lf 34638576148527) (lf 34638576148527)) (node (lf 135255904018630) (lf 990882087370522636) (lf 135255904018630) (lf 135255904018630)) (node (lf 3424627) (lf 7674674293757002055728) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1253509) (lf 1035922479140667397) (lf 1253509) (lf 1253509)) (node (lf 3959791659) (lf 102265185615930) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 981896876469731404) (lf 5302231115) (lf 5302231115)) (node (lf 7852433461) (lf 5903651739295679725588) (lf 7852433461) (lf 7852433461))) (node (node (lf 9731956877) (lf 112159246762060) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715651726) (lf 918828889500385324) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14295916691) (lf 138003474382860) (lf 14295916691) (lf 14295916691)) (node (lf 3293463) (lf 7969741119849947774998) (lf 3293463) (lf 3293463))) (node (node (lf 12416393367) (lf 918828887084204060) (lf 12416393367) (lf 12416393367)) (node (lf 93696104703966975552176150) (lf 95665968349230) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1794139) (lf 6124958620587021942796) (lf 1794139) (lf 1794139)) (node (lf 3375437) (lf 6936804522011184791584) (lf 3375437) (lf 3375437))) (node (node (lf 10805829785) (lf 981902372551442460) (lf 10805829785) (lf 10805829785)) (node (lf 12685090977) (lf 116555749425206) (lf 12685090977) (lf 12685090977)) (node (lf 811083) (lf 7305757406889440149516) (lf 811083) (lf 811083)) (node (lf 3539325) (lf 7010609525898806263864) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 286739) (lf 126450682527749) (lf 990910678028714046) (lf 286739)) (node (lf 99517413499043) (lf 1035922482899238956) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953832472922519257092) (lf 8043699252721969889338) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315497005) (lf 7969660050658608447502) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403045515) (lf 981883683739484212) (lf 10403045515) (lf 10403045515)) (node (lf 90671650296583557193433100) (lf 116558836760660) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793849485) (lf 119855223881806) (lf 121509793849485) (lf 121509793849485)) (node (lf 1040507) (lf 6936714443421567451156) (lf 1040507) (lf 1040507))) (node (node (lf 12013723795) (lf 116557159055444) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 94566456623148) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 882790196004290586) (lf 121510330671253) (lf 121510330671253)) (node (lf 3375405) (lf 6125039693076896153626) (lf 3375405) (lf 3375405))) (node (node (lf 120407194820747) (lf 954862082686615580) (lf 120407194820747) (lf 120407194820747)) (node (lf 105016045559963) (lf 98963563331636) (lf 105016045559963) (lf 105016045559963)) (node (lf 192422991315030) (lf 990873291277369356) (lf 192422991315030) (lf 192422991315030)) (node (lf 3342681) (lf 7969885240535582031904) (lf 3342681) (lf 3342681)))) (node (node (node (lf 106501) (lf 95668115922990) (lf 106501) (lf 106501)) (node (lf 127005338443943) (lf 98966650142772) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 954865384040333370) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13577312605488510795824) (lf 6494001589552452780046) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 774698310208405636) (lf 119855693643830) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812884133) (lf 783720896786710572) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 116556689277012) (lf 44535523106831) (lf 44535523106831)) (node (lf 3416479) (lf 7010609506107596963860) (lf 3416479) (lf 3416479))) (node (node (lf 954862087049461892) (lf 126451354222597) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93091568007182266614972436) (lf 7896044228741662457902) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511405016791359471638) (lf 846767996055027750) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178809) (lf 7969840201240773361690) (lf 3178809) (lf 3178809))) (node (node (lf 33537319477269) (lf 918836583665713180) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860061) (lf 98964368916532) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443613349) (lf 6125039685380314759180) (lf 16443613349) (lf 16443613349)) (node (lf 3359083) (lf 7674638259462424887334) (lf 3359083) (lf 3359083)))) (node (node (node (lf 598023) (lf 10604118023) (lf 598023) (lf 598023)) (node (lf 401449) (lf 126454441230390) (lf 401449) (lf 401449)) (node (lf 598085) (lf 963882476215320652) (lf 598085) (lf 598085)) (node (lf 2056439) (lf 990896381156114446) (lf 2056439) (lf 2056439))) (node (node (lf 783713206178758790) (lf 102263507779642) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 91277957943850287122169870) (lf 1035922479140749356) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912656949392) (lf 126452293828710) (lf 114912656949392) (lf 114912656949392)) (node (lf 3293455) (lf 6789122477532624715798) (lf 3293455) (lf 3293455))) (node (node (lf 1677910037) (lf 102265185058844) (lf 1677910037) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 954858786836348974) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401673) (lf 138003474776124) (lf 5973401673) (lf 5973401673)) (node (lf 3178821) (lf 7010510433512864399392) (lf 3178821) (lf 3178821))) (node (node (lf 720663361889681550) (lf 116553870327836) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1432179320012849198) (lf 112157702848566) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1108016365720617126) (lf 6789194529629104635916) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375481) (lf 7305757426680649449520) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1384593) (lf 94566926499884) (lf 1384593) (lf 1384593)) (node (lf 3959775243) (lf 981896879556739148) (lf 3959775243) (lf 3959775243)) (node (lf 13758980291) (lf 112158508449868) (lf 13758980291) (lf 13758980291)) (node (lf 2023543) (lf 6936669407425293664276) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 117656804573262) (lf 10805715085) (lf 10805715085)) (node (lf 62125695688749) (lf 981879282807193644) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569923) (lf 675621314609987604) (lf 14698569923) (lf 14698569923)) (node (lf 3326235) (lf 7674638250666331865110) (lf 3326235) (lf 3326235))) (node (node (lf 14563877013) (lf 981879282806915100) (lf 14563877013) (lf 14563877013)) (node (lf 3825655849) (lf 1035926877187260468) (lf 3825655849) (lf 3825655849)) (node (lf 121510733373595) (lf 7010402336126691033100) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178833) (lf 7969822190140798730272) (lf 3178833) (lf 3178833))) (node (node (lf 2617548835) (lf 1035947767908483100) (lf 2617548835) (lf 2617548835)) (node (lf 12416589985) (lf 117655261069366) (lf 12416589985) (lf 12416589985)) (node (lf 1958125) (lf 7674701295563557027852) (lf 1958125) (lf 1958125)) (node (lf 3441023) (lf 7674701319752812838968) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138821) (lf 8926494748) (lf 990906280519008326) (lf 1138821)) (node (lf 11611218085) (lf 810743601041932334) (lf 11611218085) (lf 11611218085)) (node (lf 13758931139) (lf 918836587021303866) (lf 13758931139) (lf 13758931139)) (node (lf 7584211047) (lf 6936669404126758780942) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 98965107212340) (lf 13624369291) (lf 13624369291)) (node (lf 90673421238057828838834188) (lf 117658348388438) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 8456634446) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056379) (lf 7010510426915794632724) (lf 2056379) (lf 2056379))) (node (node (lf 1220629) (lf 117656670568534) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 810743598894448686) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 792721501991600160) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3457327) (lf 7010483408616565243930) (lf 3457327) (lf 3457327))) (node (node (lf 837756402512576650) (lf 98964368424988) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911211163) (lf 954862084565925940) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832836769) (lf 6936651388628737638412) (lf 14832836769) (lf 14832836769)) (node (lf 3473755) (lf 990910676015448096) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1155205) (lf 10604290102) (lf 1155205) (lf 1155205)) (node (lf 1035920284480454790) (lf 963869286907691060) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023060679) (lf 963872583160873018) (lf 127008023060679) (lf 127008023060679)) (node (lf 958515) (lf 7305658328797149446158) (lf 958515) (lf 958515))) (node (node (lf 918828891648401540) (lf 8456159237) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488486564) (lf 783720901618548780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 981902374967394390) (lf 1712209) (lf 1712209)) (node (lf 3211529) (lf 990895282047123476) (lf 3211529) (lf 3211529))) (node (node (lf 10256777027746147745798) (lf 126452897923174) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103915996995749) (lf 837765196524503086) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441649815) (lf 882802290632196144) (lf 119311441649815) (lf 119311441649815)) (node (lf 3359035) (lf 990900780007997466) (lf 3359035) (lf 3359035))) (node (node (lf 10478020867438799962124) (lf 981886979388424220) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 68723570745373) (lf 102259816349750) (lf 68723570745373) (lf 68723570745373)) (node (lf 15839297700) (lf 7010483400919983849484) (lf 15839297700) (lf 15839297700)) (node (lf 3285391) (lf 990893084231794726) (lf 3285391) (lf 3285391)))) (node (node (node (lf 598041) (lf 10604232709) (lf 598041) (lf 598041)) (node (lf 12416524455) (lf 918836589168787514) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 112158642389068) (lf 13490512069) (lf 13490512069)) (node (lf 2056371) (lf 990906276760911886) (lf 2056371) (lf 2056371))) (node (node (lf 3288473615) (lf 102263642095674) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155279) (lf 837764093925867564) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 138001326563388) (lf 6107619411) (lf 6107619411)) (node (lf 3227925) (lf 7969714098252183502870) (lf 3227925) (lf 3227925))) (node (node (lf 2214797333) (lf 117658348077084) (lf 2214797333) (lf 2214797333)) (node (lf 34638441930791) (lf 963865986225324078) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691760790363645214744) (lf 120959433203780) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293509) (lf 7969741125347505913888) (lf 3293509) (lf 3293509))) (node (node (lf 855771350710796430) (lf 7516831772) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105015911243935) (lf 117653516173366) (lf 105015911243935) (lf 105015911243935)) (node (lf 1621357445350228008) (lf 990888684440387596) (lf 1621357445350228008) (lf 1621357445350228008)) (node (lf 3187075) (lf 7674701315354766327856) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646761) (lf 918829990421299246) (lf 1646761) (lf 1646761)) (node (lf 11611234443) (lf 112160790265932) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 981901273039798350) (lf 14698504331) (lf 14698504331)) (node (lf 8523800679) (lf 990876590349172756) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027071633) (lf 7516831749) (lf 14027071633) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 954857687324721196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972369429) (lf 792714904921833492) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244321) (lf 990893083158052886) (lf 3244321) (lf 3244321))) (node (node (lf 7969822190145161576596) (lf 95661135872028) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11511025036863824265240) (lf 7896044232040197341236) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224362949183415074970) (lf 5534689831825006821388) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293521) (lf 7674692299359418548256) (lf 3293521) (lf 3293521))) (node (node (lf 11476983971) (lf 126452159528988) (lf 11476983971) (lf 11476983971)) (node (lf 855787295642878112) (lf 119854284357686) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 2056431) (lf 7674737324360576057356) (lf 2056431) (lf 2056431)) (node (lf 10604290076) (lf 990899682509619256) (lf 10604290076) (lf 10604290076)))))) (node (node (node (node (node (lf 548869) (lf 8925921308) (lf 990896384243122236) (lf 548869)) (node (lf 88253503491431971867082756) (lf 783720903766032428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 126452293746742) (lf 14161584323) (lf 14161584323)) (node (lf 1126030764565676202) (lf 990910674673270796) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 2885787659) (lf 95666438012974) (lf 2885787659) (lf 2885787659)) (node (lf 12550758539) (lf 10604118094) (lf 12550758539) (lf 12550758539)) (node (lf 100344827885064449117683724) (lf 1035945568885194830) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986667575) (lf 6936696429023057936404) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 8456355847) (lf 1812111379) (lf 1812111379)) (node (lf 11879702673) (lf 8486484153190006341676) (lf 11879702673) (lf 11879702673)) (node (lf 12544308434414017740820) (lf 972858890016981012) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260709) (lf 990895282181341206) (lf 3260709) (lf 3260709))) (node (node (lf 10404224881745549475850) (lf 1035923578652311580) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 34638710399003) (lf 837768495193604148) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832804045) (lf 6493920523659648335884) (lf 14832804045) (lf 14832804045)) (node (lf 3490133) (lf 7969849211738563002400) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 8455946247) (lf 1204363) (lf 1204363)) (node (lf 30239724199971) (lf 954858789118050350) (lf 30239724199971) (lf 30239724199971)) (node (lf 14295867589) (lf 102262098214970) (lf 14295867589) (lf 14295867589)) (node (lf 7449927759) (lf 7010483402019495477262) (lf 7449927759) (lf 7449927759))) (node (node (lf 42333143965709) (lf 5234933765) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119232770189) (lf 119857371660378) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 8486484175180238897236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 14020088513050675347516) (lf 7674638249566820237332) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 83418980732527781374738436) (lf 1035947767908483077) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638579221) (lf 1035923578652377134) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973401683) (lf 972865487086747680) (lf 5973401683) (lf 5973401683)) (node (lf 3375413) (lf 7010510430214329516058) (lf 3375413) (lf 3375413))) (node (node (lf 18143888236565) (lf 116553870131228) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227823600260169882) (lf 963869284625989684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564335777) (lf 6493947545257412608012) (lf 14564335777) (lf 14564335777)) (node (lf 3244383) (lf 990893084097576996) (lf 3244383) (lf 3244383)))) (node (node (node (lf 188423) (lf 117658348478550) (lf 188423) (lf 188423)) (node (lf 3288670247) (lf 98966650732596) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 981886981804605498) (lf 1646665) (lf 1646665)) (node (lf 811059) (lf 7674638246268285353998) (lf 811059) (lf 811059))) (node (node (lf 9961593105863934074886) (lf 102263641718842) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1433647) (lf 810742498443296812) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 117656200904790) (lf 62127843418185) (lf 62127843418185)) (node (lf 3178765) (lf 990906277163565076) (lf 3178765) (lf 3178765))) (node (node (lf 118208171548823) (lf 9060728944) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973625493) (lf 963865983540903982) (lf 101716973625493) (lf 101716973625493)) (node (lf 972895731106496662) (lf 120958627897400) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3277117) (lf 7010501426313609642016) (lf 3277117) (lf 3277117))) (node (node (lf 105014166282391) (lf 112155421147164) (lf 105014166282391) (lf 105014166282391)) (node (lf 12685058221) (lf 102262903357494) (lf 12685058221) (lf 12685058221)) (node (lf 108203214782563297027211302) (lf 6789140486433576091660) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3539313) (lf 7674701309857208188966) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1384583) (lf 94566925910060) (lf 1384583) (lf 1384583)) (node (lf 1400875) (lf 1035930179480633402) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 963882477960216652) (lf 14564335817) (lf 14564335817)) (node (lf 958517) (lf 7674521155976508391444) (lf 958517) (lf 958517))) (node (node (lf 3288604689) (lf 112159112527948) (lf 3288604689) (lf 3288604689)) (node (lf 7010555477762724118670) (lf 837764097012875308) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430150867) (lf 936825694951440396) (lf 14430150867) (lf 14430150867)) (node (lf 3211543) (lf 6936723451720333836310) (lf 3211543) (lf 3211543))) (node (node (lf 5973155865) (lf 10604232732) (lf 5973155865) (lf 5973155865)) (node (lf 34638307581975) (lf 1035923580263383086) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368585) (lf 5460875833932270125068) (lf 14564368585) (lf 14564368585)) (node (lf 3260743) (lf 7674638256163890004000) (lf 3260743) (lf 3260743))) (node (node (lf 158331889221648) (lf 116555749425180) (lf 158331889221648) (lf 158331889221648)) (node (lf 1564857) (lf 8456355894) (lf 1564857) (lf 1564857)) (node (lf 909411) (lf 990893082486964236) (lf 909411) (lf 909411)) (node (lf 3441021) (lf 990900781484392496) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 155659) (lf 5234720773) (lf 990906279847919676) (lf 155659)) (node (lf 95119098552483) (lf 94568603828268) (lf 95119098552483) (lf 95119098552483)) (node (lf 1613893) (lf 918836583800078394) (lf 1613893) (lf 1613893)) (node (lf 7584194605) (lf 6789068429939049660430) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403029131) (lf 837768495663366196) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350181) (lf 981901277603250260) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082829) (lf 1035947767908483150) (lf 114912724082829) (lf 114912724082829)) (node (lf 729145) (lf 7969714097152671875092) (lf 729145) (lf 729145))) (node (node (lf 12013707411) (lf 116557158940756) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1035922480617537580) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 972859989528608790) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227943) (lf 7969876227838769135638) (lf 3227943) (lf 3227943))) (node (node (lf 102815008776339) (lf 837768490630152220) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124558541550600218) (lf 963869282075787316) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523571279) (lf 7231790286609372577804) (lf 8523571279) (lf 8523571279)) (node (lf 3227993) (lf 7969876233336327274528) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597587) (lf 95668115193861) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 95668115734574) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687948871) (lf 8043735281518988918842) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911023) (lf 990879888481452046) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017446539126980612) (lf 117653515976709) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 10604216432) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 1035944470984310868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3195139) (lf 7674674278363839266836) (lf 3195139) (lf 3195139))) (node (node (lf 810731505810817156) (lf 119855089664007) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661720085) (lf 7527109347266800336942) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401623) (lf 882795693562429476) (lf 5973401623) (lf 5973401623)) (node (lf 3506485) (lf 6936804518712649908250) (lf 3506485) (lf 3506485))) (node (node (lf 33537051025429) (lf 7516635164) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860085) (lf 981883683269722164) (lf 68723570860085) (lf 68723570860085)) (node (lf 843875) (lf 7674539165976971395084) (lf 843875) (lf 843875)) (node (lf 3514795) (lf 990906278237306916) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 126454441230341) (lf 1237127) (lf 1237127)) (node (lf 3825541157) (lf 116558836432950) (lf 3825541157) (lf 3825541157)) (node (lf 598087) (lf 102262903799866) (lf 598087) (lf 598087)) (node (lf 2056437) (lf 7674692289463813898254) (lf 2056437) (lf 2056437))) (node (node (lf 711647915559436422) (lf 981886982274367546) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 34637904994319) (lf 94563234922540) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396716465226405969936) (lf 119855224062042) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3162383) (lf 990876590483390486) (lf 3162383) (lf 3162383))) (node (node (lf 963857191877664902) (lf 95668115193884) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 6936804533563976614036) (lf 95665967972398) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108003719927611542) (lf 936852083230507068) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3277119) (lf 6494001599448057430048) (lf 3277119) (lf 3277119))) (node (node (lf 105014032031887) (lf 112157702848540) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705591) (lf 963882476215304246) (lf 69823216705591) (lf 69823216705591)) (node (lf 135255904018598) (lf 6936723446222775697420) (lf 135255904018598) (lf 135255904018598)) (node (lf 3506547) (lf 990893084902883376) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1384581) (lf 94566926385196) (lf 1384581) (lf 1384581)) (node (lf 3020251147) (lf 112160789872716) (lf 3020251147) (lf 3020251147)) (node (lf 6107537483) (lf 981896877275037772) (lf 6107537483) (lf 6107537483)) (node (lf 2007253) (lf 6125012668180596998164) (lf 2007253) (lf 2007253))) (node (node (lf 10805715087) (lf 117653516173317) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715618958) (lf 918828890305691692) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 846754801915494414) (lf 14698602707) (lf 14698602707)) (node (lf 3326231) (lf 990883187553255446) (lf 3326231) (lf 3326231))) (node (node (lf 14563877015) (lf 94563234840604) (lf 14563877015) (lf 14563877015)) (node (lf 1515577) (lf 918833285130797108) (lf 1515577) (lf 1515577)) (node (lf 6107586587) (lf 6493893502061884063756) (lf 6107586587) (lf 6107586587)) (node (lf 3391821) (lf 7010591498306157215776) (lf 3391821) (lf 3391821))) (node (node (lf 1319071) (lf 117655261069340) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 116556688949302) (lf 1548473) (lf 1548473)) (node (lf 811051) (lf 7674692288364302270476) (lf 811051) (lf 811051)) (node (lf 3359103) (lf 7674692312553558081592) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548883) (lf 8926396444) (lf 7674737355146901635140) (lf 548883)) (node (lf 11611185315) (lf 94568604106796) (lf 11611185315) (lf 11611185315)) (node (lf 11953868501719538221060) (lf 8486421110491804434490) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1941709) (lf 990873291411587086) (lf 1941709) (lf 1941709))) (node (node (lf 11476787339) (lf 1035926877187244037) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 116558836777044) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301381) (lf 126451354222670) (lf 121510062301381) (lf 121510062301381)) (node (lf 1007707) (lf 7231862348601457147924) (lf 1007707) (lf 1007707))) (node (node (lf 12013756563) (lf 116556688949255) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 94566456721452) (lf 3691405347) (lf 3691405347)) (node (lf 134705007206549) (lf 972862188551864346) (lf 134705007206549) (lf 134705007206549)) (node (lf 3440941) (lf 6493974574551758274586) (lf 3440941) (lf 3440941))) (node (node (lf 120409073901723) (lf 963869282075574300) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399648923) (lf 98964368638004) (lf 103916399648923) (lf 103916399648923)) (node (lf 192422991282254) (lf 5903633720499123699724) (lf 192422991282254) (lf 192422991282254)) (node (lf 3359067) (lf 990900780410650656) (lf 3359067) (lf 3359067)))) (node (node (node (lf 172037) (lf 98966650789940) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 837768497341087796) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768226848774) (lf 8043744288718243676218) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974965) (lf 6789149494732342476814) (lf 974965) (lf 974965))) (node (node (lf 918813498284261508) (lf 8926396470) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130303739076749) (lf 6862972516317008347180) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465167) (lf 8486484176279750525014) (lf 5436465167) (lf 5436465167)) (node (lf 3514795) (lf 7231970434992514236436) (lf 3514795) (lf 3514795))) (node (node (lf 954862087250813060) (lf 126452159528965) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93091568025196665124454420) (lf 8043618181331607306286) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 828759095103651888) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211577) (lf 990895282449776666) (lf 3211577) (lf 3211577))) (node (node (lf 33537319477261) (lf 102259816349724) (lf 33537319477261) (lf 33537319477261)) (node (lf 33538661785629) (lf 98964503134260) (lf 33538661785629) (lf 33538661785629)) (node (lf 16443285669) (lf 6493974566855176880140) (lf 16443285669) (lf 16443285669)) (node (lf 3391851) (lf 990888686185218086) (lf 3391851) (lf 3391851)))) (node (node (node (lf 204817) (lf 10604306544) (lf 204817) (lf 204817)) (node (lf 466985) (lf 10604118070) (lf 466985) (lf 466985)) (node (lf 5973352521) (lf 981896874993238092) (lf 5973352521) (lf 5973352521)) (node (lf 2023635) (lf 7305793436785970806798) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 102262098051079) (lf 1187857) (lf 1187857)) (node (lf 97318524510351) (lf 94565516623916) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 126452293927014) (lf 1728595) (lf 1728595)) (node (lf 3326223) (lf 7010483406417541988374) (lf 3326223) (lf 3326223))) (node (node (lf 2214797335) (lf 112160789856284) (lf 2214797335) (lf 2214797335)) (node (lf 9002857884217955877012) (lf 954858786970566702) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401625) (lf 936853182742134846) (lf 5973401625) (lf 5973401625)) (node (lf 3195205) (lf 7231871362397781671968) (lf 3195205) (lf 3195205))) (node (node (lf 855771900802187414) (lf 117653516173340) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819325103) (lf 112158508154934) (lf 12819325103) (lf 12819325103)) (node (lf 925799) (lf 6936768482219049484300) (lf 925799) (lf 925799)) (node (lf 3408249) (lf 7674692308155511570480) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1646737) (lf 810743599364210734) (lf 1646737) (lf 1646737)) (node (lf 11745468587) (lf 1035940075085283404) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 112158642667596) (lf 14698520779) (lf 14698520779)) (node (lf 1040503) (lf 7010456383720266088468) (lf 1040503) (lf 1040503))) (node (node (lf 11879456909) (lf 119855693643854) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 94566322126892) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569875) (lf 720657310883774484) (lf 14698569875) (lf 14698569875)) (node (lf 3490077) (lf 7969786155846221561878) (lf 3490077) (lf 3490077))) (node (node (lf 12416458905) (lf 94565516541980) (lf 12416458905) (lf 12416458905)) (node (lf 3825655833) (lf 98964502659124) (lf 3825655833) (lf 3825655833)) (node (lf 1126020867820241098) (lf 7674485122781442850828) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3211601) (lf 990893083829141536) (lf 3211601) (lf 3211601))) (node (node (lf 2886000675) (lf 119854284357660) (lf 2886000675) (lf 2886000675)) (node (lf 1515697) (lf 117656066375734) (lf 1515697) (lf 1515697)) (node (lf 2056429) (lf 990896381021896716) (lf 2056429) (lf 2056429)) (node (lf 3473791) (lf 990896383974686776) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204357) (lf 8321728519) (lf 1204357) (lf 1204357)) (node (lf 12148088997) (lf 95668115259438) (lf 12148088997) (lf 12148088997)) (node (lf 14295802051) (lf 954865381221711930) (lf 14295802051) (lf 14295802051)) (node (lf 8523751535) (lf 6125039686479826386958) (lf 8523751535) (lf 8523751535))) (node (node (lf 7453250302387237781643) (lf 98964973010996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307602444) (lf 117658348404822) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 8456732750) (lf 130306155323533) (lf 130306155323533)) (node (lf 1711436586065756268) (lf 6789194534027151147028) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 29139004497941) (lf 117656200593413) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824099) (lf 918829986595913774) (lf 12550824099) (lf 12550824099)) (node (lf 9002984002601856041108) (lf 846764697520144416) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178801) (lf 7674566195271317061658) (lf 3178801) (lf 3178801))) (node (node (lf 981871590588432522) (lf 98964502642716) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9224227824150620029098) (lf 954862085371232308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810641) (lf 7010438364923710062604) (lf 1810641) (lf 1810641)) (node (lf 3490139) (lf 6789194542823244169252) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1220741) (lf 10604306486) (lf 1220741) (lf 1220741)) (node (lf 1035923583082487942) (lf 981883685417205812) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023044291) (lf 963872583295090746) (lf 127008023044291) (lf 127008023044291)) (node (lf 974947) (lf 7969741115451901263886) (lf 974947) (lf 974947))) (node (node (lf 1171471) (lf 8926511158) (lf 1171471) (lf 1171471)) (node (lf 8707655931444491223180) (lf 6862999537914772619308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523156041) (lf 1035945570361720918) (lf 44535523156041) (lf 44535523156041)) (node (lf 3227913) (lf 7674701299961603538964) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546404981246148614) (lf 8926494832) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996995733) (lf 837765196658720814) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415255) (lf 120958091026480) (lf 135804250415255) (lf 135804250415255)) (node (lf 3391803) (lf 990906277566218266) (lf 3391803) (lf 3391803))) (node (node (lf 10478020865789331144716) (lf 1035930175722176540) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11658900734476825231388) (lf 963872580610506806) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 16376168612) (lf 7305631306099873546252) (lf 16376168612) (lf 16376168612)) (node (lf 3375473) (lf 7010609516003201613862) (lf 3375473) (lf 3375473)))) (node (node (node (lf 598057) (lf 10604290174) (lf 598057) (lf 598057)) (node (lf 11879653541) (lf 102265185222714) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 954875278705459276) (lf 14027399367) (lf 14027399367)) (node (lf 1728691) (lf 5903633724897170210836) (lf 1728691) (lf 1728691))) (node (node (lf 5435957263) (lf 102263507894330) (lf 5435957263) (lf 5435957263)) (node (lf 96218744414351) (lf 7896044227642150830124) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839151171) (lf 666609717308719116) (lf 5839151171) (lf 5839151171)) (node (lf 3277077) (lf 990879889018322966) (lf 3277077) (lf 3277077))) (node (node (lf 3825410069) (lf 119857371365404) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930775) (lf 981880383795314734) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384981) (lf 972886377807675462) (lf 14564384981) (lf 14564384981)) (node (lf 3342661) (lf 990883188224344096) (lf 3342661) (lf 3342661))) (node (node (lf 1318945) (lf 8322138140) (lf 1318945) (lf 1318945)) (node (lf 105015844126878) (lf 119852807864374) (lf 105015844126878) (lf 105015844126878)) (node (lf 909421) (lf 6936804511016068513804) (lf 909421) (lf 909421)) (node (lf 3219847) (lf 990896383437815856) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7379454317793767374980) (lf 954858787440328750) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11745452195) (lf 116558836432974) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 116555749425230) (lf 1679437) (lf 1679437)) (node (lf 8523800663) (lf 6051252713483388846100) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027202705) (lf 8926396494) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795094032) (lf 954857687458938924) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 46734814781461) (lf 828743701940862996) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277089) (lf 7010609507207108591638) (lf 3277089) (lf 3277089))) (node (node (lf 1269787) (lf 837765192095219740) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 8043618184630142189620) (lf 12416622761) (lf 12416622761)) (node (lf 1126020317460381850) (lf 5682263784414951669772) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3342673) (lf 7969840204539308245024) (lf 3342673) (lf 3342673))) (node (node (lf 12013854883) (lf 126452293746716) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 119855089664054) (lf 1597507) (lf 1597507)) (node (lf 1958091) (lf 7969885229540465754124) (lf 1958091) (lf 1958091)) (node (lf 10604306460) (lf 990900782021263416) (lf 10604306460) (lf 10604306460)))))) (node (node (node (node (node (lf 90119) (lf 9060139036) (lf 7674728343549600366652) (lf 90119)) (node (lf 10773096719422698307588) (lf 810742501530304556) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13624729795) (lf 8322416694) (lf 13624729795) (lf 13624729795)) (node (lf 1941613) (lf 5903624714399380570126) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 95666438111278) (lf 5033271307) (lf 5033271307)) (node (lf 1417261) (lf 10604216398) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386380) (lf 117655261069390) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16577781975) (lf 7010483405318030360596) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127763) (lf 963886877416013908) (lf 1812127763) (lf 1812127763)) (node (lf 11879686313) (lf 981879284283686956) (lf 11879686313) (lf 11879686313)) (node (lf 119311307530389) (lf 120956211978260) (lf 119311307530389) (lf 119311307530389)) (node (lf 3309861) (lf 7674701301061115166742) (lf 3309861) (lf 3309861))) (node (node (lf 10404368996933625331722) (lf 95665028186140) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 34638576050203) (lf 918833287546896436) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510666338508) (lf 6789068428839538032652) (lf 121510666338508) (lf 121510666338508)) (node (lf 3424599) (lf 990896382364074016) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335435) (lf 9060728860) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 963865988372807726) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7822338331541218279556) (lf 102262903521338) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523735119) (lf 7305631307199385174030) (lf 8523735119) (lf 8523735119))) (node (node (lf 42334217805837) (lf 8926117942) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460059277) (lf 126454441312358) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117504253868195217548) (lf 981901274516242516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1711436585663037500) (lf 990888684977258516) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 83418980840614172431630340) (lf 119855693824090) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286629) (lf 95665028251694) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106587159) (lf 120957017284640) (lf 48934106587159) (lf 48934106587159)) (node (lf 3391797) (lf 990883187821690906) (lf 3391797) (lf 3391797))) (node (node (lf 18143888236557) (lf 117653515976732) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548349) (lf 963869284760207412) (lf 1548349) (lf 1548349)) (node (lf 1777825) (lf 6789095450437302304780) (lf 1777825) (lf 1777825)) (node (lf 3277151) (lf 7674692301558441803812) (lf 3277151) (lf 3277151)))) (node (node (node (lf 319495) (lf 119857371365381) (lf 319495) (lf 319495)) (node (lf 3825541159) (lf 102265185058870) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 1035930176393625658) (lf 4899528773) (lf 4899528773)) (node (lf 679987) (lf 990888684574605326) (lf 679987) (lf 679987))) (node (node (lf 96216999387275) (lf 954865384510095418) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189349391) (lf 810742499248603180) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843418129) (lf 1035947769384976474) (lf 62127843418129) (lf 62127843418129)) (node (lf 3195149) (lf 990910675210141716) (lf 3195149) (lf 3195149))) (node (node (lf 118208171532435) (lf 8926511228) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702591025317) (lf 981880382318821422) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270019068054) (lf 855787289937690684) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3309885) (lf 7674584212968361459744) (lf 3309885) (lf 3309885))) (node (node (lf 105014166282383) (lf 954875276826345500) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916332548268) (lf 102263037575222) (lf 103916332548268) (lf 103916332548268)) (node (lf 131407143297191) (lf 7231862344203410636812) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359091) (lf 990896382766727206) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1646727) (lf 837764097616855084) (lf 1646727) (lf 1646727)) (node (lf 3154485291) (lf 102265185501242) (lf 3154485291) (lf 3154485291)) (node (lf 972891882211819716) (lf 963882478765523020) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8389566549) (lf 7969669061156398088212) (lf 8389566549) (lf 8389566549))) (node (node (lf 5436088337) (lf 112159112544332) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 837764097147093036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698586323) (lf 972854491970469900) (lf 14698586323) (lf 14698586323)) (node (lf 3227927) (lf 7231871356900223533078) (lf 3227927) (lf 3227927))) (node (node (lf 10268893333) (lf 94561624227868) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407855654) (lf 95665834033198) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368537) (lf 5903597691702104670220) (lf 14564368537) (lf 14564368537)) (node (lf 3293511) (lf 7969786161343779700768) (lf 3293511) (lf 3293511))) (node (node (lf 158331889188880) (lf 116556554731548) (lf 158331889188880) (lf 158331889188880)) (node (lf 1564849) (lf 963886874261880886) (lf 1564849) (lf 1564849)) (node (lf 909387) (lf 7010609501709550452748) (lf 909387) (lf 909387)) (node (lf 3473789) (lf 7969930285327948841008) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 286731) (lf 5234720775) (lf 990910677894496316) (lf 286731)) (node (lf 99517145063587) (lf 963864888861179948) (lf 99517145063587) (lf 99517145063587)) (node (lf 46734412161093) (lf 7822338323837052616762) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389501005) (lf 6936642382528994508814) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476770955) (lf 918833288956182580) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 1035944473131794516) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 119854284357710) (lf 121509793849541) (lf 121509793849541)) (node (lf 1693418338862694456) (lf 990879888884105236) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14161191059) (lf 116557159039060) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 1035922480751755308) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 120956346195990) (lf 134704738771093) (lf 134704738771093)) (node (lf 3260711) (lf 7969930271034297679894) (lf 3260711) (lf 3260711))) (node (node (lf 120407194820755) (lf 918833285130780700) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178115550791936065562) (lf 981883680853704756) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8523538511) (lf 7674512144379207122956) (lf 8523538511) (lf 8523538511)) (node (lf 3277145) (lf 990899680899006496) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597603) (lf 95668115906606) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 95668115832878) (lf 96218610196643) (lf 96218610196643)) (node (lf 98530627489893313900199942) (lf 8486457139288823463994) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040902830) (lf 6125057700878335901710) (lf 16040902830) (lf 16040902830))) (node (node (lf 112711552835723) (lf 117653515976711) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511117) (lf 10604232816) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898083468) (lf 116556554960980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3260675) (lf 7969822183543728963604) (lf 3260675) (lf 3260675))) (node (node (lf 954846693886673028) (lf 119855693938778) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93091568025198314593337380) (lf 837765193437495342) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 972867686110003236) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522869) (lf 990893083426488346) (lf 3522869) (lf 3522869))) (node (node (lf 33537051025421) (lf 8321941532) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064438813) (lf 1035926878664048692) (lf 33539064438813) (lf 33539064438813)) (node (lf 811075) (lf 7969687071156861091852) (lf 811075) (lf 811075)) (node (lf 3457383) (lf 6789194543922755797030) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 126454441230343) (lf 1368199) (lf 1368199)) (node (lf 335909) (lf 117658348077110) (lf 335909) (lf 335909)) (node (lf 5436416069) (lf 102263038017594) (lf 5436416069) (lf 5436416069)) (node (lf 2007251) (lf 7969840194643703595022) (lf 2007251) (lf 2007251))) (node (node (lf 783705509597364358) (lf 981886982408585274) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 34637770711055) (lf 963864884029079596) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432137) (lf 119855224160346) (lf 14027432137) (lf 14027432137)) (node (lf 3211535) (lf 6125039690877872898070) (lf 3211535) (lf 3211535))) (node (node (lf 963857191810515078) (lf 98966650126364) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002857885867424759972) (lf 8043735274921919152174) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 972880880249536572) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 6789149504627947126816) (lf 3350935) (lf 3350935))) (node (node (lf 105014031999119) (lf 112158508154908) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705583) (lf 981896874993221686) (lf 69823216705583) (lf 69823216705583)) (node (lf 130857387475110) (lf 7010510422517748121612) (lf 130857387475110) (lf 130857387475110)) (node (lf 3539315) (lf 7010609521500759752752) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1646725) (lf 94566926483500) (lf 1646725) (lf 1646725)) (node (lf 3959808043) (lf 954875281792467020) (lf 3959808043) (lf 3959808043)) (node (lf 6107553867) (lf 981896877409255500) (lf 6107553867) (lf 6107553867)) (node (lf 2007221) (lf 6493947549655459119124) (lf 2007221) (lf 2007221))) (node (node (lf 11879456911) (lf 117656670355534) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959233624260750) (lf 918828890439909420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134467) (lf 882783598934523918) (lf 14430134467) (lf 14430134467)) (node (lf 3244315) (lf 6936768487716607623190) (lf 3244315) (lf 3244315))) (node (node (lf 10805780629) (lf 954857684640038940) (lf 10805780629) (lf 10805780629)) (node (lf 31339772813353) (lf 98961281433652) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696388194831515674) (lf 6789041407241773760524) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3457357) (lf 7305739403486046912544) (lf 3457357) (lf 3457357))) (node (node (lf 1319057) (lf 117656066375708) (lf 1319057) (lf 1319057)) (node (lf 1548465) (lf 981902372551442486) (lf 1548465) (lf 1548465)) (node (lf 614443) (lf 7969840193544191967244) (lf 614443) (lf 614443)) (node (lf 3383707) (lf 7969840217733447778360) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 9060614172) (lf 990900782826569796) (lf 548899)) (node (lf 12148056227) (lf 94568604205100) (lf 12148056227) (lf 12148056227)) (node (lf 11953868503918762827780) (lf 918836586081779770) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1941677) (lf 6124994650483552600078) (lf 1941677) (lf 1941677))) (node (node (lf 13624270987) (lf 98964972896308) (lf 13624270987) (lf 13624270987)) (node (lf 90673421184014633310388236) (lf 981902377114878038) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306155323589) (lf 126452293746766) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007675) (lf 990882087907393556) (lf 1007675) (lf 1007675))) (node (node (lf 14161240211) (lf 981902375437156438) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 6862999539014284247086) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834406084) (lf 120956614631450) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3457325) (lf 6789122479731647971354) (lf 3457325) (lf 3457325))) (node (node (lf 120409073868947) (lf 981883680853491740) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399583387) (lf 98964502855732) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832836817) (lf 6124994649384040972300) (lf 14832836817) (lf 14832836817)) (node (lf 3391835) (lf 7969930276531855818784) (lf 3391835) (lf 3391835)))) (node (node (node (lf 303109) (lf 98966650806324) (lf 303109) (lf 303109)) (node (lf 783718705347707014) (lf 918833290633904180) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217821735768159698950) (lf 8486466146488078221370) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 958563) (lf 6936723447322287325198) (lf 958563) (lf 958563))) (node (node (lf 7527046280383705464964) (lf 7516635143) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304812884109) (lf 783720900679024684) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302181903) (lf 981902374027870294) (lf 5302181903) (lf 5302181903)) (node (lf 3383707) (lf 7674692292762348781588) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 126452897906790) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 8486340039101441851438) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 846773493613166640) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227961) (lf 990896381961420826) (lf 3227961) (lf 3227961))) (node (node (lf 33537050976269) (lf 954865381221548060) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810925) (lf 98964503232564) (lf 68723570810925) (lf 68723570810925)) (node (lf 16376496324) (lf 6789122472035066576908) (lf 16376496324) (lf 16376496324)) (node (lf 3457387) (lf 6936804525309719674918) (lf 3457387) (lf 3457387)))) (node (node (node (lf 335889) (lf 10604290172) (lf 335889) (lf 335889)) (node (lf 11342766245) (lf 10604216374) (lf 11342766245) (lf 11342766245)) (node (lf 663625) (lf 1035940071326990412) (lf 663625) (lf 663625)) (node (lf 2023603) (lf 7674728318260832927758) (lf 2023603) (lf 2023603))) (node (node (lf 1140973581) (lf 102263641997370) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155303) (lf 94566321930284) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839167571) (lf 8456732784) (lf 5839167571) (lf 5839167571)) (node (lf 3178773) (lf 7231844335302459260950) (lf 3178773) (lf 3178773))) (node (node (lf 3825410071) (lf 10603839516) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424645268) (lf 8043744282121173909550) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385289) (lf 120959030550590) (lf 5973385289) (lf 5973385289)) (node (lf 3227973) (lf 7305658338692754096160) (lf 3227973) (lf 3227973))) (node (node (lf 855771900802187406) (lf 119852807864348) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12819325087) (lf 112158642372662) (lf 12819325087) (lf 12819325087)) (node (lf 925769) (lf 7010555458514021908492) (lf 925769) (lf 925769)) (node (lf 3424633) (lf 7969840213335401267248) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1384601) (lf 95666437537838) (lf 1384601) (lf 1384601)) (node (lf 11611234467) (lf 112160790151244) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 112158642765900) (lf 13758980235) (lf 13758980235)) (node (lf 974935) (lf 7674539170375017906196) (lf 974935) (lf 974935))) (node (node (lf 14026940557) (lf 119855827861582) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672337) (lf 94566456344620) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 738671709393289236) (lf 1744981) (lf 1744981)) (node (lf 3178785) (lf 6936804516513626652694) (lf 3178785) (lf 3178785))) (node (node (lf 14563942553) (lf 94566321848348) (lf 14563942553) (lf 14563942553)) (node (lf 3825639465) (lf 7527109350565335220276) (lf 3825639465) (lf 3825639465)) (node (lf 1126020867820241050) (lf 7969633027961332547596) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3244369) (lf 7010609512704666730528) (lf 3244369) (lf 3244369))) (node (node (lf 11208532131) (lf 119855089664028) (lf 11208532131) (lf 11208532131)) (node (lf 1515681) (lf 117656200593462) (lf 1515681) (lf 1515681)) (node (lf 1941707) (lf 7969876222341210996748) (lf 1941707) (lf 1941707)) (node (lf 3539327) (lf 7674728341350577111096) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335429) (lf 9060712476) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 837765198806204462) (lf 12148121765) (lf 12148121765)) (node (lf 117111747322053) (lf 963872580610670650) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584211023) (lf 6493974567954688507918) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 98965107228724) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 1035947771666677850) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629957) (lf 8043744303011894837332) (lf 130306960629957) (lf 130306960629957)) (node (lf 14020088513050675347516) (lf 6936768486617095995412) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 46731190542357) (lf 117656670683222) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824083) (lf 95662746550318) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 855771896774901792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244337) (lf 7969714100451206758426) (lf 3244337) (lf 3244337))) (node (node (lf 981886983952621714) (lf 102258474139676) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9224227824150620029082) (lf 954862085505450036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832771233) (lf 990874390789013516) (lf 14832771233) (lf 14832771233)) (node (lf 3539291) (lf 6936768495413189017636) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1351813) (lf 102265185689658) (lf 1351813) (lf 1351813)) (node (lf 1035923583015338118) (lf 1035926880945750068) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 963880284776317062) (lf 8486484160886587736122) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 974931) (lf 990883187016384526) (lf 974931) (lf 974931))) (node (node (lf 9961448974183116652550) (lf 8456159239) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707709976289488486540) (lf 810742496161595436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843434573) (lf 1035945570495938646) (lf 62127843434573) (lf 62127843434573)) (node (lf 3260681) (lf 990896381558767636) (lf 3260681) (lf 3260681))) (node (node (lf 10256777044238889312262) (lf 9060712560) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 99517816152213) (lf 7822338317239982850094) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 846777891659677752) (lf 118211661586583) (lf 118211661586583)) (node (lf 3440955) (lf 990910675612794906) (lf 3440955) (lf 3440955))) (node (node (lf 88521357615255) (lf 102262098051100) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685107381) (lf 981886979388424246) (lf 12685107381) (lf 12685107381)) (node (lf 134156257886372) (lf 7674566187574735667212) (lf 134156257886372) (lf 134156257886372)) (node (lf 3408241) (lf 7674692302657953431590) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79791760605869320014184452) (lf 10604232711) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 954865386187817018) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 954875279510765644) (lf 14564270279) (lf 14564270279)) (node (lf 1126035163149123762) (lf 6493929535256949604372) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 2214731789) (lf 102263642112058) (lf 2214731789) (lf 2214731789)) (node (lf 105015105872015) (lf 8043618180232095678508) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839151123) (lf 720652912837263372) (lf 5839151123) (lf 5839151123)) (node (lf 3293461) (lf 6125057705276382412822) (lf 3293461) (lf 3293461))) (node (node (lf 5972893717) (lf 126454441230364) (lf 5972893717) (lf 5972893717)) (node (lf 31339772698647) (lf 981880384600621102) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441764505) (lf 972891875365814352) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162439) (lf 6789194540624220913696) (lf 3162439) (lf 3162439))) (node (node (lf 1297054836503805968) (lf 8456355868) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1564861) (lf 126450682937398) (lf 1564861) (lf 1564861)) (node (lf 893027) (lf 7231952416195958210572) (lf 893027) (lf 893027)) (node (lf 3375485) (lf 7674728336952530599984) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1138699) (lf 963865986695086126) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 117658348077134) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 116556554731598) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800631) (lf 6125039689778361270292) (lf 8523800631) (lf 8523800631))) (node (node (lf 7674638256168252850316) (lf 7516831751) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11216124826914660876304) (lf 8043744281021662281772) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972254741) (lf 846758100450377748) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326241) (lf 7305757412386998288406) (lf 3326241) (lf 3326241))) (node (node (lf 50031738724379) (lf 95662746484764) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622745) (lf 8486340042399976734772) (lf 12416622745) (lf 12416622745)) (node (lf 14832853205) (lf 5903624713299868942348) (lf 14832853205) (lf 14832853205)) (node (lf 3375445) (lf 990895282852429856) (lf 3375445) (lf 3375445))) (node (node (lf 801734203301724323) (lf 8322416668) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 4765294659) (lf 119855223881782) (lf 4765294659) (lf 4765294659)) (node (lf 1958059) (lf 990900779068473356) (lf 1958059) (lf 1958059)) (node (lf 94566925828124) (lf 990906279579484216) (lf 94566925828124) (lf 94566925828124)))))))
set_option maxRecDepth 524288 in
private def p31372 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a8a813c691204d15be34a856ea24b014489251238096448a87cc04d21f110260288408a10b095c8425087809e421a1abc05106ad42ee02690baa0531a64814418b8d32062a83ec69b20f9418e01e9062a0cf00f48334237809e08da11cc04f047108ee027823a847f013c11f444180a2110221fc051087d110e0288442847b013c11e45798d3215e22bbc6990aed0e9634d83a48afb1a642be45758d3215d22bdc6990af502e601d80b8816b00ec05a4133807a04ca097c03d025d04b601e812c819f012c06740d38096034a825c03d2095052e026814a829f01340a7414d809a0532068c04b01a1032e02580ca819b012c06640b7807602da05dc03b017504c601e8130829301340a44135807a04d2110c03f0441109e0208426873b1a6c1ce439f8d360e7a1d0c69b07410e8e34d83a2a0631a44818511f8d22447a810c69920411aae3558018a2570a14141865f225313bc2788030a24f3ec47e4835f1ddd44962038440a247025c0665121950e163c54d511f8d2a1a4c667511d80a2151288dc4e50a3944666fa8ebf03623e1a88bc1a5036236c2744ce8b1c0e12cc7444f819f0238942598f82a1130084011819ca0af1a4482b473b8d22422235bc6b70e751a7e348869e8e2f1f0c38b502b9e2a3a040d58db48d431a443504f1384de40aa6d9cf131b6606ac73f50898d3e1aa684486a88ee31f0c3b851159b5236e40d58f189b5306940d88da8a0af415c39d45358a6a197a889c3210cbd444634b826f07960e22828d0510c91443e090881aa21b1bf40f346bd8fa21af402f510b8efa07843a786fea213132c870d0e100bd441e0b5807ca20b14ec0ec51038f121b8e3ed86e2a1db05d487647c98fc61f24324510183c243d687a86e6a1ff1e2c36cc7dd0db143f639187a90da543ee081813aa1f305b40a450f787a22cea874cbc521d2302a398c7d90e611f2e3ec87cb0c911c9e3f187268f1b1f443c646cd8fb61b3287ac7d10df5148687a8521197143d62c5858f192143ce1e58c0aa1e31dd4363c7dd0d8d43be0bb90ed81f201f2875c3cd21d30f3c59450e787620eb443150e581f601f2871c77f0a051afe02f86bf0f1d438635e87d10eed437e078807c834305e403e419f834200940cf45218b1a3222204c4ed081210fa28cc5190c9e148286ec4090802145a3c3c7d90f0d436e07e807ca0ab1a5c0bf90548e871d443a1509386020b9a3d7c7c30f5d1fb634b83cd21251aa63f6873b0c831a4c35486410711436682287dea1af0bc417350d58ca20c7428b84190061434e05383bb1be1434675f81b31f0d408623a84e70b0615ea80fc69b203e0e8c810831d063e42ca867c6fd219b1afc02f501f8d36180c1418285203d1cde3e887368e731ea439c50c58aba431235bc6b70e251ede3db85f0a15f1a6c32e831d063e42bc2be50cb89e600c23f0c69b0aee19741d246b38d661f82864c4bf0c65431e34d827f07aa0e82862c4e50a8d430e328865d0a3543062a7851a8f2b1fbc3ca503f8d36066423d903f217f1a6c1428199074542f6088819ca17704440a750b989d213ac01850998d3642622a5c2f10c6515162a586550a8942de31486930cfe0f44354469d8d261a7484b90b58d2619ec31186a88b8b16b42e246a78cce1a9a3d9c2570b711e7635b87b30be11a9635285f10fbe1fbc3d946b58d6a1e723cbc7e30f2d42ce23d90aea163026c0cb90af88f200c2856c47708e600c2855c02d033942a685290a78fce1dbe3e1876ea14b183425f846b014e121a851c7e10fc61efa835c61920d5428630e909f8d261aa284ec27f05d5426e30b906aa13306548145097a1121fb284ac5f10f361f0c3db509386260e22848c26f06260e42847c609211b1a4434e508b8f2a42263f787de8e371f0c38d5087846e18b411d5085809e08dc31683f28d7f1eec35f4357880211021a6c34d0ca20d5a16bc04f04b20b5c11b508382b6041409181e321031b643ee86f8831713b42bb4189831600340c4507f81be077a086c10f021a197a83ec317073941ee1408604a0f3117426950778cae19742a15071a0e23e4c2248f96a0eb094c12a8f5ea0e7116422b8f96a0e3112c22a8f908b8f171c302506f8cde0d427c4cf890892111c7c54f899f22113c7c4506d88b61174252506b8d3609e43025069809e096c03e5067821604b2832c25106f5418e085817102594186273819ca0bf042c1a2812ca0bb02cc05a8619057502ce01d80b28e071f7438143f384ae41721f5c3e307e60fac7e7505d809e07dc11d505b8022001c000805f085e1ae43afc7db0ebd4166267807ca0af1adc3ef86a4a0ab0e3c323856ea0a7414c35287df0d6e1cec3e383890bda1922829c5df0bc619241c490518f961f6439f504f832a41361eb903ca09704240995049831e064c018504789da1a642be8479088141163f7873aa0871a4c189867f072240bc354504188d6121a81fc65d0af9407680e857ca07b1a6c13c83c1074140b6309902ca07702f40eb5039862e0d5281bc41b006140d610f9033884a16fa818c6690c220edc34f502f8fe21cf63f1873ca05b029c14d502b86220e221f0c2bb07c20d3a3b9c6cd0fb61dca814c4ed0af91ed62f887f10fc61ed2813c6610c1e1a7a812c313071d408e3f787eca04315ec32e83a2a03f15ec80ec4f309ea00c2221c4070885) (ReplayFast.packedGroup 6 0xbea91dd23b0e01493609c8013044d160e23a8582a497192c32a851aa38f18648e35249822243e2923c44d0d7949161be83fa893b1274269524382be040c297813ca483126407b8029016948fe08a808d072a068a91ec31b070148ee3858228a473045432f5237805a10fa91ac103024948ce12b8236a46314ec0a5522f821604ba916c147006148ae04680b4a45302640ce522784561c2c38046df8e0e1b7a912c6c70d9d478e8f180aaa447018c035807704ea0a04110831b0061488604080c28ddf142c0974187820e061c09d86e70ddd487e04580eb0199190634b863d0f6e1d043fa86408c7b18f4322921da13e486e8178388a433023c07b80b4802b433402f86e90ed204f400a842ea42f13b42a352158ce242e428e52138bba427a908c1070271483e06d80d91ec9483604480c0a417039c06e8e1e9fc311542278fe0a41300d401c80371d29481e3d4877aa40b136c26b8caaa297452c35052038e9e1bb2900d1290a8d47fe32b865d0a8d47f613b8604a3f707cc10251f9877647de30886a2a3eb05cc09a51f381e602ea0a6c169029947c607680d0a3df1b6437251ed8e520cc28f5c121066147a633086a0a3cf0eec8f2c6672265478e36586dca3c309fc1d251df88da1222895d12b073943c607184cd21e202b28eec6710cbd476e05381210379476608d836d06a1475e0908a00a3ab0c3c3e551d3875a1f0a8e8c3c122ed473e33386a08e8f1d1c35851cd87660eb44cc51cb84ea0afa8e4c27505d5471e13a8604a38b106c25451a78c1e469a8e1c21f06a9470618b912b20f946fe1ca865ea26f19bc89b47798ef21fc28ded12b074546ee1d98a00a3731a1c32f51b78c2a46d633785b6a36718448464b9b8cd2199c5cd4b638c522d8a8d1c3d5234546c6330908ca2ab19a48aa43e18d4242348d083a70776181c5d48b07062e09e4337821f07c20e728cbc313232d46be2a88500a35b17fc8b451ab82ce05228d4c21f0b71469e3088aea8d0716b434187caa34b0a141d050358cda40d28d1c27f22d146861dc919f8cd21a820a7c14f2176044c1cf519d8c861eda867d0cf03bd466e200851ca33319848485197861e2e028cac603057d464e189838aa32305b40a6518fa31e2ecc1d58c4ca31f0ee41d98b80a31b096c11e4ac5958a0ee41da8b10958b2ecc1dd8ac4a3170e6c30251898cda146a8c3c4e50a35461620c8516a3070c5c1a85181856618128bfc169029145f610f86170b7d45ee2f0908ca2f309ac1c6517784f20e728bac3170cbd45ce135838e864b1e0c3d587cb0a060c94347517184f245a28b7c08f016545b610982baa0ab11d482a516b8fd21bd40dd5169877e41f2202c405084d459e1ea913ea2cb009c19051638fe21acc846515b8b9617442f9862d0f66456c11b516189ce145a84bd0970d3d457e31685caa2bb07e411047858f0a1fa28adc1f70b714566200843ea2af139428b40c78502031c175515587721a7a8a9c66721214546208875d00bd453e30a84210b6d453604980caa2971acc3ea514982d605228a3c02d0881451617582ed04fa08ea8a1c7230d7545060b8812ca27f09fc1ce513d8126034a89dc10d025944e635d872305f944de10f834ea26b422c34f51338c221a7a898c6ad0d9d44be37186aea25b19b42db50fb8b0a1094272855d0cda145a876c09301990c16088819a86070c14181807c8b07160c86ac4e70ae94246307908ca107185433684250b6d417e86c838ca0bb03c406850558b0215d2352c69104de0ecc352505386120c1c03e504782220522821c6bb0e460bfa812c4ed0ae940762db85bb0c9a19bc12e8605053e0882789c0ef01a136a628485688fdf1aac35747e3863e43523eec69120a51f6e23690548fb3069484147d78d3240723e8c03b20b91f3e02890468f9b0f3482147c7836636a23e1c6971e251f0602290fa8f77098487647b9879642423d6c17120bd0e3634b838c824700d4091420b806e082a103c037040d082601b8208840b00dc10244138072104a208c0390821105601c8414815b00cc05640a9806602a2055c033015504f6022813c8277011409d4141808a050209fc045027d04e60228138824f00d409340bf808602fa061c0430185030602180c0818b010c0624229808e08a2115c0470455089e0238226882f00e420b422d808e08b2092c03502491e0634b9024886301242184433809210ca217c049085d10de0248436886b012421a476d8fc61db23bcc7e30f011b063f786c080331eec00c47598f761d62387c7bb0e1d1c163dd87048d971eec36547218f761c823b2c7bb0ef11d8e3dd87648eaf1f443ab470d8fa21c32373c7d10dcd1b6e3e886da8ea31f443b1472f8ea21cba38cc7510e311e163d687848deb1eb437a47b78f861eda3d8c7c30f811eae3ec87d68e531f6439447838fb21e0a3a7c74f0f551d763a7875c8f271d3c3c9477d8e9e1df23b4c74f0ed11ea63d487b08e8f1ea43a347238f521c8a388c7a90e211c1e3d487068d5b1f7435647558fba1d52355c7db0d551e863ed87a08e931f6c3a4470b8fb61c2a324c7cf0c911b0e3e686488d831f1c32445f18f7217c202fc6c300bd1aee360805e8d731aec02f46af8d72017a00cc6af00311ac635880188d5b1ab400c43898d2e0e221c8c69707210e2e34b838a871f1a5c1c746a38d22)) (q (ReplayFast.packedGroup 6 0xe049a592d51f6112469c393851fae09040128023003a00ac0168d39271a44a49b782491f6208ec11b86870cbe093c91e831b1f3e08849be92230c2e109c15f84910b8d4dbe120843b26dd4e369b58eef00b2015c12081e70df21b6491b807908b60e047e8832324dd4e2e7ea938988ba10fa9c3d38504824e1c1c08079246e193c325936b0a8d4e1e327864b1a720cdc1278f9ea70b4dac777805900ae09040808023003a05e422f807d0ad207bc2918f6125e64e0e87a81e6a70306ac9ad537f882611f423f922b1ba94df696e8220a6f706ac6ea80f326f3128405a5375a6ea37529b5c24104aa3f240b5936aa6ef008c00e846121c94dd623e937381e602d29b5d36b07014dc607680cca6d70c8c0848e9f02223ca4080825526d63f229b7c24926c54dae9b5936d87ee3d829b5c05900ae06949b4c1230db236a29b3c47d08fe4d9605a8dd4a6c708ec7d8536189ee13fc2138fd0a6bf100422d8426a6bb038c23f80aaa6b31a349ac535b810602aa9acc3f71f914d5e224842ea2030554880813aa6a31ce4375510b88be10fa6d4c6f903d108169a885a71ec215942ae856709ee3f6428585971b5215fc2c28e9f1faa3f44073844f221637541028eef06de3ca40d2810521010dbe088814a840b3d840819081034a3ca49158103008a00d47b0807326ae049c19181e70dee1bec37186bd040a0dbc1c08fc8a6af1b6437c81e6a6ab022c9aa510b889e11fc0d889cb221616244e4535581d602d29a9c531085d4d462d38f610aba159c0ad81551d3e3bbc084814aa69f139c2bb486190c2217403e534d802202aa9a5c24704863f241a28f9ea69302343e8534782161bba923c049248d4d1600e802300f907e60fc83208037006c010807c868f04340974337868e0cdc32f5343889212c42645341808a433a8a8c04907fe4542098c13106720d2432f533f8686450292bc15b24ad4cf61a19062a677023c0488604801300d40f486f90df61b6435e800902494ce625a80c0a66f0b3c05f52cd84ae4b3299ac4b301814c2e01a930aa667070c90f5331839a4532997c08108fe02b2996c95712ba16344b2532b81d602ca994c03b01e601f2993c7550ec1494622280750ea6494423e80b4a64b14bc09d5323820a0cac091429d851e02b2149c2930bc60a72990c047263f1aec39c837aa1ff049487f855aa63b09341ae837aa63700a406746ef82e61bba98cc24303e6082298bc25f0b714c563b190cd000a10ba989c0e525d10b5604a82d5019d42060f090810249456622d9158a62300e422890cca61f118424a8513084d35f604480be8f8f1f1c6be81a91b114c360a98205820604e2009c01304094c2e86693098dba0492983c03f00760b02982c167021204ba981c49b0169410e3189042a603008403080b4a5ff022c06747418f6e1d041c752fd82de04d297dc13b2207440c2ad52f9821604ca96dc16725b54bde36680bea5eb009405a52f382aa04ea978c5ef0add0bee16582faa5df05c409a52ed8e7a0e2a975c23b05cd4ba635e92d0a5cf450c17c52e58a1647d2971c61d0cea427a8d4c66f23511afe35f855aa5c317cc2fc82eaa5bf4b3496ec6170b6d48c60b69230a5b7042409652d982da14ec22f8568a5af156c20a878f8eb21e3a96ac5c904754b4e29f85410cbd4b4637d81e6a59f04240b3814aa59b07dc11052cb81ea02ca964c6570ca216dc200915aa58f0c74141839ca58b185420d85bea587186416052c18332469295fc17320cd076e026804b03b54af61eb92b7832a260495b50cb8c060a0c8658574a5774ad41d152b988ea16042bc52b7832a4ad41d249818cba260295ac60305060a143eb48019002261a959c67f213d4ac634391c0a53f1a1c8eec4e523b94a1e3e9868ea15f422c2b74985805608da0a4c07102912006400898a930315f423d90ae92ff13b42a148038c2e0afa400c9890c124a1c4bf8989253e2004401869b0b1e16344c08983129a13b484c81950c0611ec85783a50cbe0f24343869d13094a1e94392b1130616344bf52b19312187494f8609211a1f7c811909f079219449588981255e2532958c58f12fd4abe84c81950c060e92956c08d07414aae0ca839ea5531d0c3fb909ea54f11d481450338cda40ca393c7270fa94a9684f85e9071113ee39487ab0f960cc427d868ea5471a1c2e547138f3a1c4a950c30f0d814a7e3308988a53b151c398813706d14a6e1358388a5330aec1608309016940d630c9034a52f18243515295884a18542df834b0a3d42fe10f8217206e42fa949c317252542fe23a90bf095a129407b80b2a52740e41a78171025d4a4630491b0a51f087c30b82baa51b408c84f47c58e321f12945c2c3057e084c13d8030a5130ecc35152878cfe25ea942c669075a1a7a941c6090cd242328d4c6172351470634d91c0a503199c846527f805600940a19200a4fb0cac102527b885e49e63b486d4a4ef09f493ac23524e718b417352718a16499a937c4ff24db040c09344af8be617f425444a7895e17dc253526b8946124c302510b81ce442c2645269863a0a0c1d1526782de04ba932c2e1238d498e2e18228a4c319b410a925f8c2e16e292ec16b04b60e0292dc6e30271496601980e30d5d495e08281a50249495633785bea4a71da4376525189fe0ffc208524f80e202d217dc6bb0e46) (ReplayFast.packedGroup 6 0x3ca42108fd708b24db474f81271ec206941618fd109fe0022161c1111e520694080908102223ca40d28459006a049c161845b1fa6012486742c39fb2044479481a5005a4d849b7847d1baa020c05586c71b51050e06a801108423f5c011801d246e004416181431fa600442108fd708b23a7c012802b08c23f441ff83e31baa49443af924326c610ca921c4211fae050c90ac5291fa50f8e06a80df01ae3d8472081c301990b0e7ea80e701c603741618f6082870354008802507c6050c0a3934508ba3f5406692148ddb13dc27f8fd11fb2116c9af936f092a1bb46ea43e381aa00442108fd7004600741f18fd108b648de03e816b27190f8e00881111e5210847eb8e9f005a0f8c7b0934b27150f8e00880d502d24d1422e8fd501c60374161cdd526663902008c4211fae4db474f81011dde0b0c0088fd109fe14b409286e10f2611642ad401185863bbc2108fd726da3a7c080923707c63d84008812526fe1b5a008c459273248dc022801124854e660228035024e11847ea80e7219d00467ec8459006a049c016936126de11f424a8dd51faa037c92c92470ebe1b243bb80ab099a00442ea8432a4873f6422c8045006a049c0168fd308b64dbc6ea80df219d48de01685230a5e3f4c22d843e87c700941f18dd501e64e521f1c3e31fa6116c1618eef008a10847eb845926da3a7c01a8127020200b43468fc902ea4d1406a80ed0d724c2c72086c7246d449e24a8fd887c70b0c777804508423f5c22c936d1d3e049c0808025005a4e641f192430dca1b8c36c81251fb24de46ea92591faa118424a936087c73a7c9b684211fae3bbc02282c32732116401a812700564d8c9cf8dd507c639048938fd50966037421a87698ed2017a893c02527350f8e77791271d3e4db42108fd71dde01141619399085200940159087047608dc16f85cb1f9e195c32a835d02323f241f180b2a73f00ac77784211fae4db474f939f046e4e8c07180d71faa39049bb82df02ea3f3c1ae8fc8a747011422c8035024e4e869bf86aea73f3bbc893cfb1224e0d941f553638b82170c9b1539988b200d40938101005a01d406a80f301da491c9858dd51c821b2491bd361010211f405542c39dde01142108fd726da3a7c91b8fd30a5e0b0c9cc8f60a73b3f542cf8fd8a737126405a539988424d647eb53979baa4e569bc8fd885873f5c22c802503624e441618dd51fb2119c03a9378a46f3bbc2108fd708b24db474f923708b63f4427f852d0ab61e249bfc6e30f8148de777804508423f5c22c936d1d3e00d40938023003a48dc29182c31ec24dfc37490cd01aa01f40ba938d8d1a3f229bfd36d0f823a7a161c035024e00b40d281b11e5237547ec82c326de1afa90ac0dd1c8110869b68e9f006a049c080802d08423d849c68fd308be48547ea80e708ae4dfc9948eef008a1abc3719393a44604ea9bfd2151faa115c2108f61271a3f4c22f936d1d3e00d4093802d087e039c29d93411ddd48569c68fd308be008c00e802d26fe03c490a807ca6ff10849c68fd326da3d8472080d9008600b40128e9f2722117c0938fd92726114c7e8850926fd4e4e01a90cea71b4e342d18fd4a72306c46ea8fd9271f03dc981538d824e4db474f803508423d84073924725a14db674f815d1f92056c9b653878dee07829c2c43f1fa508161028568a5b3081496c537f892a109a90cc0f7093648643e8536f89fe4d842508fd085870354073922b09363f5215cc2b90bf20b0a994c02302223ca40d281ab1ec237540b49328a6d700d4093802502223ca40d58dd5266602d4720847d01ba45429b4c4ff269b10847eb534b81ce06940ad810109fe4202929c4ff1fae165c7ec524f9fae48f629d843ea42b158c21f4ca180e20e023bac0250046007401592148ddb038c7ea45c989363f620bcd2530865049e09382551f91049e1278f9f0056090409382210c2e09247d8823704ea0afc0bc9083004a421c336937d0846493c9a280eb07ca4722093c241005609247d8823b049e3e7c011801d004a05e485c84f700b2040469c832302520cdc74f85c9024e3f4c37087930dda08147eb46eda6d63bbc02e80590a5e156a1f1c3e3239212460e0921e8843166c7ec41798056124491e824104923ec411d868726960c6c9b58655049e3e7c1a281191d3e192c7e98eef00ba015c012821f08423f442db83ff0c2a1bb47eb81790ad2119403a8fd5016e4dfc6ea875508fe1dd49a146ed8a5e13fc2ec8ca08843093c7cf934b043e0d1474f8323020200943768075084202dc6ea936d00b2015c0d893688ddb00ac248923d048209247d8823b049e3e7c9a5821f269a1a1c2e083451d3e0c8c7e9936b1dde017402c8057020200b42b484271fae11f41fb8f610dda478e6ea84a11fb11bb629786ed036210cc091801123c54d360158491048209247d8823b0b824d2c9b5824f1f3e0d1474f83231fa63bbc02e805900ae0404016807900e205e40ba84271fae3d8423e852f26de37540d881230dae1b743af86cb269a10ca9b7c02501654d2e248934a8f1f1e3c2ad534ba6d63bbc7e98241264e3f5c02c805702020e040ba8f6103ce1bdc37193248ddb1da43769324a64f05e41c052d588664c9c20a523d848209247d8823b210e172a911c523087d12469c392231d3e12449b65223848200ac69c8171021a))) (q (q (ReplayFast.packedGroup 6 0x2490a80090a46105a004c00502823f5c2e181131fa217240a08fd7002e3f4c217801d00123bbc0848e9f006a0444794800500f6049c0168f9f0d961bb49b0847d1fb212846ea93810d921b6c35e9323008e3f2412d8fb08d97044c7e885c902823f5c00b8fd3085e00740048eef02123a7c08090fe8b93002477781091d3e0444794800500e600940d593968227044c0a08fd7000a170e12f938c822705047eb80050226096c9c64113802e3f4c0048eef0b86150469c811325a6051c0a08fd702123a7c27f840d0cda16ec2f985cd1522175454745c3805a001403d80172709050600b81411fa510d6016923c885f0024777800500f600b422c924e840b126405b414180124b647774017889a00740048eef02123a7c0888f29000a01cc01282051f62095c00b81a503563d847ec8dd526f648647e88fd526d24daa00bc0091dde042474f8005040a3ec412d8fc904ae3e7c195801d02223ca409393230dae1b743af8705028210bc00b8208828301240028073004a12dc0a04205809200140398025040a050672080cd003a002477781091d3e00d40888f29024e070c7b081a51fb2433c7b0800500e6009407380df02823f52102c4b700123bbc024801d02123a7c01a8127040a005c217875f0d5e036406e939d1ec1081610285c3086908160048eef02223ca40448049003a042474f8035000a01cc0938101004a1d843af86ad0d5e0ffc06e80d71fa23f549cd8dd4803b002477781091d3e0444794800500ee01cc03d802500b601540af815d1fae3f2412d92d91f623f4c2e182050a46051c0668e41011212dc060927908690026004800500f6148c03b801d084308147eb4417800a00b403d843e87d7045c91c401d8012148c002807b005a14bc9c24009803a00242d48f60869318548194141a606375200ec0091ec200140808fd5003a016c0a9815702b23a7c7e48fd704b63ec41a483eb06ca05021a4c00504be3e7c12d8fb100e601ec012802d0dd61b94383875506923f449b38417263213dc19192fc8693143497e842706920f8e30a85b8803b01140028073024e04040128457003a04ec37486e3002249649cb8fd0845b0a94302401d88ae001403981270202009407180dd1baa39040599355050e11f409d86eb0dca1c1c3aa801d1f62095c7cf8fd926f23f442098017040d007608080dd1c82038c6ea80091ec2487c09d86eb0e22071c7e78365000a01cc03d8127005a4bfc162822d0b82110400e412589624d5a004c045024e05540048f2902163a7c01a81251faa039c22b93a0824b0024794810b1d3e0554080802527224bcc37286d9024a13dc9298fd1000a01ec0169127084d00260aa804502024bcc37486e30dee00240aa81e2828707cc113401d8b863f4a008c039089e4332004c00500e6049c01281a71baa3f649ca80b51fa2126c01c8fd501ce115c8664005824e0404016800902123bbc02280111ec205540028fd50842390406c83e31fae007407b8dd5006617247e9853125e61ba4866844702863f422e4c0111ec200240858f29000a3f541f18fd7003a03dc6ea81a70b92108472081091dde0404016922301b244021f1c5c900223d842108e4101b200147ea800902123bbc0aa8045024e040401683e31fa63f649878fd126221ba49c943e380223d842108e4101b200240848eef02aa01140938101264a1ba498883e31fa117260088f610842390406c80051faa00240848eef02aa0114093810108ba11942308fd31fae3f4499293110dd110860028fd501e210846ea85c926a9108600481091dde00447b0815502163ca406f81a70842078200ec023003a05cc232807c88430f8c7e880390012042477780111ec2055402281270df61bf435e9311088a3f5c0b9934487c700147ea8009005a050e9878fd8800b00447b0800902123bbc0858f29024e009422b81431baa0f8c01c8fd1000a03ac9ca400587c60014004845700223d84073810b1e5200ac72084211fa6080c25986d10ea24d8c218442187c600e47e88009005a116c21084270a263f62210c3e300723f44093800902163ca40848eef00223d8422b814323c50f8e004845700223d8407381091dde0554022812725d10b0e22f807c8407022499a4143834e00cc0738155268100469ac934c8013049c08080250046007474f803526da10847eb8459002204447948143001205a41018fd501f64ddc03e8fd108ba13fc7e9804922a24c2c23e81ab26c9080e008800902d210847eb8e9f058613fc7e882030092010c7e98e4108b603b49a24203804a3a7c00881111e5200242108fd7058613fc7e88fd926f6050c22c936d006a049c01686b90d8e080c03a80f326c2375423e935a84073a7c080802500220444794800908423f5c16184ff1fa23f649bd936d08b2049c0a18035219a1b7409183230d721b1c357870b0d9a05a4011801d005601f49bc845b1baa3f4c04180a9050e08847cf832b04063f2499a8e410386032c162926324ba3ec2161c009028600440888f2908423f5c22c936d1d3e00d4093802505864ca40d580751baa3f649b9933326f211f47208fd100861ae43aa8416858700440048169028610847eb845926da3a7c0938101004a008c00e930b024a0124021800700161b747e98e410d961d64076807d08b63f449ae9375082100260a180110222) (ReplayFast.packedGroup 6 0x50ae1008334a783135c9e054299b723dec23f8f78a84f07dc15e54138aa2504c28053db843e49549ed91c28e5f1cbc3f5411980a244a49698118a6774cec05c53c58fbe1e549d084d90fca1e0c3f3876f278a477aa12d0b30cbd1f7618986670fb9508e0ca92b8a76b4ed41c754218b024f52859c3192165507e6d4865ea83b17b432283888fbb135c3ee452b8a561f2aa0dc235265d50660d58dc2a82f048444e5415832a0e82a09c40d0b6d5046206937ca81f09fc1ed83a0a81b11ac3db540b8c561eda3eec6850fb950260bf93baa80f069428154058c060af2387c2270e1e1ba211cc07b04714ffe33c93fea807273498a89eca80311b424353ff861e13ea9fed1a916f14fee30b85ba8bcf131c06f86330bce121a9fcd1a916fd4fde01a80390a094fd63bb875708254fce30a85ba8dff1d3c37f46818b5a1a02358c7110d61444e016802f222509f6140827d00614fc625f8750a7df13fc7cd53ed80321ba29f5c4ed0cbd4fa6312879ca7cf1a1c92853e5883616da9f1c56f0bde0e329c0c663270146be26b91aea7c300140d281b11e5237549efc08d03453ad67bc81b11d694f76012812ea7b7103408d8504a7b311d425684a501ee049c95c47c58f8a18ca9ebc3eb03454f5695c84f320914f4e74f93971b114f467f892ef1d754f3e0d28f2ea79b1cfc9e5c56f0bd61f2a9e4cf2f25f23ac29e3c17f15494d9e13a936b26ce421415d53c583561412340c6810f950b4638d82d1044617329e1c7070d614f062a88502a77f1a5c3cc879f0f961d0c2f6839089f7198c27d53bd88c6109a9ddc4d908de15ba9dcc27d046a07fa9dbc03f00760ae28e1c66f23854ed632287b6a3ab19e48ea472d8e5a1bd40de53b3a552075a14cc0a70c260a629d8c46b091102de07a80b6a75f3aec6f881b11efd4eb630987b6a75706dc7bf53a982e248ba9d3c279062e0f0c1d153a593fe27ee2ea89faa193187c86452b5a56a26041d150378cde40da9d1c20106654e8626c939ca73f3cbc7ba81a71bc94e76236856ea7374cec05a5399a5320234160539781ea02ea81bc6150b6e40dc2dc5395842e00c29c8d3911ec142ae01490aaa6570f6c99553939e2a06bc6da53919baa069c794538d80be1df4264538b8b7216f422d84010c2a109a9c2c9f1270319dc2a8868ea6ff08042dc537b9ed23a9c0d28f2aa6ef014421e8030a6eb42542b7536f81ee049a9b6c075019d400603a84408957026c04684aa9ff7400475884ff1ff54dae15f935505c94da626c856ea6cf0afc9aa91c8a6cb172c2fe840aa6c7013402581d8a6c34d7c2db47e18fc2180c2bc51d7a3ae2ed29aec589198543e683b90f90a994d6603d82210b714d5e3068298a69b00b41f1534b8d2a13643e45341a56a26041d25037842e40da99cc27f07b60e9299ac08d017145b613b916ca65f18b42e6532b84fe41f295dc19525754ca62f4909ea167197418d90b30af94c962bb857909ea4c8e23d803089e713cc23c8574a63b11d4835505989a24162987c3b3076225ba934d30f24d11d0634b8740994f30c44f2817f194d48ce84b87df0bd248ca98ac4ed20a94c3e013802b03391c4e17982670e260a62956c02704ee4a62047c0b9011e4ab238cc7190fd5425e84b909ea3a74a1486c91d2a5370c441d4929a802b011400a51bd8d3646f2895c69b2255462e34d918a8fc719743f147b58d261ed2921c609248548e6304923888231144208508182b64202098c1710261432e14290caa617012498a524f8cfe493a91ac66f2469440622a9100a1db1164876530382aa4c7293fc06b24fd46ae08491aaa52b19bc94a463d8bca18f23ecc0350fb142d618990b4a5671874959413d82b204f23c7c04d0f1d4bfe0ae932284070374101429d81c20a72974c0dd26714b6606e932ea4df0564937527d849a49f224ec0f7093948560b692148eeb04a43ba51fb848647ea910c0d72441483e06e920ea41703a490551a78c12469a3e0c1530f811ee634b87b88f5b00f43d652c381b60bf497b871c92fb20044be52a981164caa931c16f245d0b5607782d4a4a703ac97f517d8cde45f2928c45d224942160fb908486af116c1ab524f879a4aa43f650b584d60f341c447b58b5a1ed485a5243a2c64aca6d4c31b1b5148e684b92b2a46f06c47545235843e45f425092c2a1ff057c87f5233a08a0e22911c5dd0bc648720d0c2610341486612e8220a42b14f40a543e387c6109a8f1c45501d21aba8dac0f7017545d633685bc827b14bc083813c8ba31a1c2e84015802a4c5400186e9027945468da8220a24f12d40625101896a1322876c25502ca1af2872c0f5024d1dce3b984c8a14703dc24d922aa06717cc2ff82ba9fa71c8437e4fd181e2033a102c0f704093f3e04d80990c093f2624a850926bd3ec607b939a9f3f1ecc11d4eef82e60d1a6d4c319006134e60fb9232951f1f5c0cb80308903183c23684808f1f05a487244118f1e10423acc69b22e91d4623584808ddb428c31946db88ba110236bca9d15120bb62c48aa485cb0bb42ff82e485a7188416946cb84ea0c0497082be8b93185425545c381da43b2217c64b0cae0d42210c16f025e48bc087857a882f0eac1c5414181e6049e04680b282271824942401d84de1f3200bc44f07fe12c49a9400982a648d2002c00500f601dc00485230842)) (q (ReplayFast.packedGroup 6 0x12fc85290c9090e094c05280a125460be4214871d25ee12e2460d36311823054343941b2076412481481d508f648b281dc68709da13cc21e85990a8520269b18809136625f44de8687136a506c23584bf254610a421e84b9209240eaa05c663295a254c3f387e50ede1ca4a468a3514b6254c52e90a52352282a464d3151192476661d90138b1e309a464d0130b0213cc98a83d10792198c304908d0fca1e0c39487ab0baa523482a864f0cba502c0f6936311922ccc58b91d92781232682a86550cba193c95c931511924f049c0858f02360db41a88b789193232461b941b2091502e530858f14b9404e98a8ebf937237ae2c789b491bf0f441e48c4d14ce237c4df8663167207b475f8c1721221f94394948d17021fa437a87e70ede183c46988d70d32404c2cc8c2508d619bc8d48ae30776029ca05848703aa075c85984b125a64d546f5540b82fa183c14383bb014e4cd40de848909fe37ba869c4ed0d321a1c8dc947b0a85404e2768c17137e15d40c585f726ce2b8c99a90d29d7f4c5446fcc390ef3163c61243dd8cf2198c3bc8ebf189e314460d89c30d22182484887e70fca1f7c3b787170f061ca43d5948d170a19bc1ee88df187a135c9e093812826046c1b68617069a0d445738201061a0eec053940b0535237e33788df11ba313c34c84ed2026175462586872372509418c831b0b324c8a1eecc1b0cc642443f389c30fca1ca4a468b850ede270c60d8c4f20260f9c1ee9467232f2b9c8528c28a027313c30489c31836404c2d0859d1852400e23584bf090e3e0c0da9002a027270c80291a907762b9a75fc7790cc6404c97187f50fe61dbc3d8878328d230644e09197295e3afc9e08121170646a457290a5184d52be60c860b138252bc1f383d90baa31243438c2708d612fc852848715ca027c30b82b9057e34e4a58c5ff0b9952be0f68c190c162704613846b097e4294864848715ca0bc404f861705720fec8d4936704be0e04a3ac07128e9465e331877920264b8c3f886b32959404e33c8663189a305c84887df2046427c3138c248ef3198c98a8779189e31444e18c3d0c1242343f287830e5252345c28eef8c2a19bca094779a62a198c3bc92e30fe61eac75f93811dde0dc495c818f032651a446d88d9206e2e0a777d46914d13afea348c3a8ef34c542c086990cf2198c27b8c4d137e299c61c81ed09ae154482a85df0c9e197432a91971d7e0f941ec83511672046ca42877927813afe8028f87202606cc7778ebea95b29a48488a5aa957106c25254138cc6504aa54c3b5294f099c1798298a94b19bc9ca535784de0ebc05382f307121adc9ab53d1a446425a9e6c4d90bbd1fb63ef85e9208a1fb29dfc37102420ee49e852f1a77e4f34978548d8cc65232a51c21f22fa128415c52a38c5a4a8aa50c1ad2781527e1b89380a51b0dc409083ab0661484e84b85e920ad07962d785b103ca349a82bd0570711177e90985df0bca4a34846549d84460d9a91cc61d2471526e1d6863ca93313cc01853c18cc64f02a4bc2c91f8552562f5879526d10d8e6ab8f0906c63f1aa49c0710615524618b835502164a4aa47c3f520dd52361b8830f077247aaa45c31f032e0e7aa44c04d009607428f6d1ed0fc9521e348837107724ffaa42c3d12871520e1809466a90316dc9af915aa8ff0eac31e545ba8b64b8aa3ed3050a8951ee18c90b3087a41228dcc4ed237118f61b883cd062619d434b873f0c7a4ffaa3cc291090d51de1d790b4a6cf0c049b35475828a07aca1954738056066a0f2c0190dfa078e0f1805503c951c6a038780a8df080414d544f8766513ca2647dd87661f72943d2a1250d51b61db9096a8d705ac0a554698c3a490aa33c275251d4bc60bf92f10721479613583b123ca43641c45465a5f204cc18f839ea75b1a5c135846b2759518e0ca8981255d484e34887c90f961fc43f292129f9f3f3c0d153b5875e09ac30693b4a8c340bc971541389ae504aa2fc08d26e5517618883348af305f42bc521d879e18a4137921ca1c7198c26b85510d82438aa2dc7f10e7a4a6a84ad0952775502e2f686c0a0a311bca05468b89b20484331831102fe0eac345856f0bde17ac828838ea8b3006437e54578bfe0afaa2ac7e50f06140aa29c7e50fe6484e909908ca467183c9199090a8a34ddc20d840a86f3198c2ac83790d1d4c8e27993230ae9513e3ef9023208a4a929f4c73d071d45ee2d693e88b8b188c2e247978f2e1acc8bd9368a0bf417c35046c384de0e3a345c3110cc61e643cf86b50f061ca43a1850306620e3c34585ed0d8551361d986a0a3cb0ec48f2544b842a0af28ecd1d9270150b60ca818aa407480c2c95395a85a4e52a24c7830fca4242a23c0a71bdd509627686990a8e072ca125445834a3ae2a21c03f007a0d52320c62708d61902a20c369026e151a3dac6230f6950fe34391bca7b7185c9ed543d89b21922a1dc195267119263498648a87318a484f54378fbe408c97154358c3a182484b528da51a1f7a39fc73f2869192631e86490f961d0ca1ac7f3254918f62f6863c813b032404e543383b2075404980cea863193c2a644f18b5a11bc9f4427d8a8e151432c84f109de014413e8604a7af3f3c9eb436386c61f2a6d0c1b71b4150be9bb85caa54319e495053eda7da04eaa16c041007e16fa9cad3950b71) (ReplayFast.packedGroup 6 0xc0c08cc28101920baa086c62d0d0e233446792a3087a18548d48adf0776354c086847720f5043633790371b520fac08681188fb303240eb45ff828e07522acc14f0cc615646228c4f18a2182484687e70fca1dbc39489c3291a2e142e98c1b278a10348be91968ba729ac0f68c4f0cc6182484687e50e5252342e98c290cc6182484687e50e5252345c284d90fbe1e543c193bb02fa198c30a866f235216dc573840d09420eec88a85048ba72e143318609211a1f7c3ca87e50f06136461493bb0c2a19bc8d485b715ce10341dd85050fb23dfa18ac5b1062a1b022acc663098a51a4299cc430a07163461344c598820f762c68c2486c744a4856945100610bd630a90ad295600c20a7c3dd0a660d8c17a886d029e2ac443686630c122d2430483c929164b0496386630b021314281908d0fca1ca4a46889d113e5262281c823104e5262262c5810792522c8b8907d0bf217fc9ec80410baa432c82a804f00a224ec32a85d2829f21b41e4948b25824b1c33c84f70d260f440a78a9b10ae21644b18a2f0aa200c48d1913f0266290c18684f30242166468290e2829f0f44349886d0792053c96086790cc6182426285990b0242343f287290f56140c2ac948d1476135c2a8938106ba0d6468687ca8ab3253ca4f895a8a07468c8b88a21144e200405c8a050aa20eeca2344c58c120f24a4592c1258e198c2628503211a1f94394948d106e20d4a4c45038ffa1feca4c44c587a20f24a4591a320fa20cc41790ca85eb0d8c2998aeb05ea2ac45758b6512c90bd657584ed0792522c96092c707a20bd442b8859145e00c4991913f0b3241dc21e85d515510bd630e83d115d64c541e486630c120bd4262908d0fce1f943b787710f621ca42ea948d147e28dc50d871d147113161e884ed0792522c96092c710021ff43fd913f00624c8c32b85990baa150c21e895e85eb2bac98a948b2582198c8d1917120fa28844198801106220bc41680b9140a099486590910776029c2d085990b3a1f9c6dc8ded1bde1c5c262855905320bd498943638a66140c46f886d156221b4331860906c62d2684687e50e5242fc5a48964a17f1824331908d0fce1f943d587830e2e13dc18b91a323b242fc8c1d3c123064e0285fc91f124631a45ad866f256a524410f90bf1605476633189f1270a4f048c1c36d023641ba1b1c60910da198c1b18965211a1f943948b49a91a29121b1c5810c121a4443686790cc613dc18b91a3211a1f9495c9055032e42ec32784d52526510c69c836307ca0d4491780631691237e299850315d62ac4331860916ca237c8464b658c12198c98a908d0fca1ca4a4687e70f621dbc5b28b8b172e11ac25f90c9214a121c1788ac9013e200e13c880296cb182484687e70e2e1a6418b91a30cde46e48d48ebf16ca175458790bf8776529a5b2c5d516c93afe2ea8c7091bf1f943d5873109da19e43318ebf133a0dc418785d50d1e0da44fe854f11bd3afe34c83170cde46e449bc5d513f9140e33192e30fe61e0c3d5893710da1e1c54d84d70aa24e04281836d06e2046c5218b7f8cde460a5a4c317203e06640cb86150cde42fca484937926e2bae1eb88c0926f1e1c98a84ed25c61fd43d8876f0fe613dc5758b4114f2290c3058937214a432450b82f104f24a3a5a0c7ab0e621ca433c866309ee0dc418781210d1e0da4199854f026e08042a385450c964d7c2de49378c161fd438b8699062e2d042ea866f2372510c8d48b0d014e0bcc1338297126e4ad410094909683468c5a54aeb8f0e258a46fc13711b71a1c2a347878cc651a2299c53307921e1c464c94512824adc5574787879213dc1e888c910da2ab44b08a2d0f0e468c2c093bf1481232698a88c10f0e2ab2460c1952132180c1d047878cc6258453b8a2d2122468c3f28a410e525232299c5331282251495a8195155d14ce299878690db0f5c0ca81ed26c6522c95b81d500d6052a3c3c787127e24f495a819515591e1e3c38817102a4af44b047878cf2198c3c3948d0e5e46823c3c78721221f7c811909f290a189c5c991a316911e1e5c391a3168252143f886b323ce46a45754533a846215455686790cc6514ca118961262a160423a84f70f061ca4a46903f2572415427981970c9e197429983e50f0e246c5d18a8f042e4a4a3c3d3c11482046c8c1453389e640fc963900523a22a3c1dd886c87bb198c1ee8533189e31444e18609211a1f9c3f2876f0f061ca43d5948d170a1e1c60d89c3185246a4404d0a515cd1e1e3319315187a135c2a893c12702140408d836d081a0d348be8615043a085c8a845338a66476446f88c90a6630644e08a6903da0f4459d88d911b60f2427b85d5189240ec61387870f7e1db48528ae50c2e4d9a3c3c6870c5a182ca0d90c920920bc481481d507f64a8c2e685f726be08cc92e936722a24952299c8df119218741e883c90cc61824a0581ed211a1f9c3f2876f0f061ca43c387ab0baa202475f948d11822dfc6118679183e2de426b855127824e04337811b06da0d741a885330cae10a48ad4b7f8b1e42945bd8adda3522b72460cc110b1e3032404c6630c1242343f287290fce1ec43b8876f101252344608b2d162e2cbc8d490a5156923064049363118248b45bf91a915c24294611522d8d321a1c81d941b0e3a230c5bc90490cde42cc8dc471d88d6)))) (q (q (q (ReplayFast.packedGroup 6 0x281618983910f7209ac55c489f825601f2416caf50b1a2c2239fc275057517960f9889e88ef0e9c33c88cf0e7e11dc2f283a7079a2814313909f0fe21cf48c9882d125517961d388cf04d6493c30e85e4940b2e541e28af488ef19e41d38477119e0f34189857f09ce0e9c2bb817d07161d0c3fb863c905b0e9c85a83c5105a25da4f6c0a70c264102496c68706ad24ae5d5817f1335237e272855d0a8a151c325868706ae147223bc477074e237c4678caf0c3a493c13583c515f5233e33c88ce91bf11dc1d386790e7e2e74467c6610e351cfe332873e919b07cc91d8208918705f49a7489f8e0e081a39fc3a70cf20f3418986490e7e1eac398872908ee0dc4198868f06d2040c0a984590a4e4bea44dc6430add21c60bf939c90db05f42bb485782fe4f2a31ed2e3213e17963138c9888ef0e9c33187ed079a19e418984770c7a0f14a1e8b09199609ac2f2463d88ee0e9c33183cd0cf20c4ca1e86630fda18f45d5483797562c24a2d8cca905b0f348c990b502fe2c2240fd2e3103727d43fdc58d13b51fb633c871a8c83198c189928c88ef198c1d383cd0cf20c4c324863d09ae1c6c23b8cc1174a18741e2924f04d62c0223bc679074e198c38d8313079a488c1f883df262a11dc1e287ed18e62c44135864119311fb633c86630e360f3430e92e3249e1fc4135873d232605f450b818b0b3220da23bd3150cf20e9c331871b079a0c4c32484d50c7a488c39f84f708ee2e2497187f50fe220b43b7873d232605f45ca818b03aa12fc2ce904b1d7a13f43a8471b86260f34911869f0fda4f422f2c61d249d1416343932e88e301cc650435184d61874179924f075e2622169c6870876150a14fc29f055a18120c3d32907210436331810d079a0d440c3847125c60b4c3f987ab28d232e4a4f8baa88e30f3418986790cc632dc66584d70bbd0b4e1e685e4830f14140c38ccb29362ea20c3c3cd0cc651a41e692e30fe21cf43f987ab0e621fd43b8871b0c3a148c18986790cc624b44958bab06e218f41d5837906d2175434783670bb2331c11186870ba2173464884290c5a2d7c13787b9020e061c09d808908e21b8c16991e3097114161e685050bcb4b8c3f8873d0bca27dca3b91a9161117a605e83d925c117961e687870a0b0f3418986790cc6332ca2789f486a304341e683130d2619e4331850506a2179430e92e30fe61e0c3d585e90fa6135c9c086490f960dc42f6885713351f4e5d2947f13dd17a61e687868bcb0f3418986930cf2198c2f48bb319820dc426b93810faa1f4c3e490230bca427a2f4c3cd062619e4331949b1746135c8e6864886a3043428283cd06261a4c33c86630ff617a430e92e30fe61fc43c1873d06a2206c40f84d70c921f2c2f68857a9421f3240fd1a91601206e8d4897686a31eac3c1947704d627bc40d881f0f9a4e04337817d06da42cc1a8811b278117a628283cd062619e43318cc113fe135c32483af0bd120c60e981d507b2494a3fdc3cd0cc651a43fd45d386261a4c2e947fb86260f3433c86630ff6177c26b8c6513da183c1d992128ff719e4331905509aa177a2e9d055257213540be87cb0bda1f32282c3cd062619e427693150ba61fec23b92e30fea1fcc3f8876f0e62141439e8559105a07b441885990b3a21b45a08b950c160f3418984bf08d6400c24383d910ae2c62436c67913364e941b88687288120c698a84ed03164094279817d0bee180c8c9882f260e4e644368b41113620c2436c81f10630854824482f958e0eac4bb482d92c62d0452147fba62a0f3418986790cc6526ca348b87239a48ca2e9c6790ba61fec416882f23522bd2417c3cd25c61fc439e947713b920b630e83cd25c61fc439e882f0b321fd43d8876f262a20b441891a9106d215e90e81af0f7120de438886f0cde434c2ea8b0c90630a1ca3b827c905b258c53c90a5105920be0c5902509e605f42fb847b0f9a1ee4135882d03da063c41783d923522ae2417d363294920b68d48a168ff732644ff83cd0c4e427c3f8873d28ee17a68d48b108bbb0c049b3827507f617cc173836d2939174e1e683130cc6174c2f485dd0c3a189c82b83b313b5174e18983cd0a4619e433193d1213e0ecc3f886b3212251a4a014559879a51dc94d899a8a0b2e245a089ce88ef2ecc31e83ab13fd09f64e789770c1612fc23590c928f242d20a7cda9226d0076314801c821b053c086827d188a30f42c48c2884fb09f42c6858b183d09f661a858f184104360a786630ab20f240868c45189e3144304908d0fce1f7c3b887b10baa1e54625868714d607b413e8c1b08da4e84614817d0c3e12fc86481d503ae0bc405e83fb097210a42e8915b0cde497213ec5d31385043629983d10792198c2628609021a13642c6908d0fbe17543ca827d14ba07b45978c23181a4e840be81d503ae051c06486872546506c461937684fb1824331908d0fca1ca43c18a5d03da4d8c4da8b2f291a230c9fe8c2315b62de4343862d254619bc30a83bb087616dc20685010a0a153c08d84770942123c88a827d0392051c0a2903706060a0417544778b5612649d7410d8cc60f241e884c50c1218745318b35137642343f387e50ede1dc43d887290baa523461f8b7d0d0e506c610871d182604342cc862d0d0e233446792a30876185433785b7091e09f40a3814506c6) (ReplayFast.packedGroup 6 0x239c1d9944d0fca1f7c39490450c820ef45c58a7b168619c475f479b83c64c543458663021a0c4c34b89451282335c63a83b3289a183c3f287df0e52411432083bd176a2abc5b491a90ce22c4c669826b071e05f48148c9b08d245ea3a3d335017211ec8144745961e46a45d847278d3219bc18c91b88d171a2c08689648d8b01c4269468b821a078c3318313262a209c4118a0113a2280c30790910fce1f943b787290d160f2c2ea898b13fa19c44ce8371075a107c19884ff27e2277a338c66f0ce11a2e086831313a2198c84887df208a1f9434b91e512f246a44ce8371075a50749ff46718d3246e4859831b0632064c9bb92a28bbb43641de41e383c604344fc8ccf0cc6513455287e50e5219045d687e70ede33342ee8c6f23522c2c8528c928bbb04340f18ccd199e18544fc83b30cc651343ef9045077a2d843f287290c822eb40f683d90cde04341de8b61125e17548d485b919922c2c10b92a304d61e040be81d703aa03240a393768987198c33c83710c821c9c34741e38a461774055c3130cf2198c2e9810d09b2259441088250d2e2804304908d0fca1f7c3e58795062a17ac2d793690306060435686ab0df21e8c36287530b5e13dc0f681e30b2a07942c385990b3a11f46928d230aae130c20980ab1a42128466f464987962c6a2eec5dd079619e4086831319ae280c2f2cb6b0d2e1a2c5db817f09b2198c64e861f08de50243cd87990f3e1f2c3a185ed276a0e3c58a83a729051776086867906262b7c50145d382fe136434b944d0fca1f7ca4a87ca88ef2aa42ea8aac883f19e41b883ad22961a3a1dec31322210e46846909106d3182463a43678c1643221a8c66d25b909f62c689dc830f182c576410d879a061c40f8351050e09f408683cd030e4b8c3fa84770cf20c4c1b4881d10320d9c0c181810722266c81a9483139e2624305846d243a2d041de85af0b621d1a1c8c18109ee0f3497187f30f561ca433c831306e2199434785d70cda185c2dc82010666162c87f436788ee00744c483672906266a1b3c313079a4b8c3f8873d072217b400e89890fe61cc433c869706e219948ea8367274a136c111850513dd105e33885170a36107c44f4369879a11dc0bf831325c61fc439e8417003a0da42c6948316950da62c68b9486a30f340c3881f04fa0f340c392e30fea187434b836912ee09ac30687cd030606044b181ed06a21edc23789dc86a3258c40c881d030e0f342d785b106a10da61e692e30fe21cf4a3b856b105909f61e68187103e09f4086818723520da22acc4e70afe15da242c1b31cd109f608683cd030e4b8c3f8873d0fea1ec43b7848513ee139c2bf89dd0aea11d413e4485879a4b8c3f8873d062651dc5848225140a0e2c50b857f03da0f642c1934f266a2bd21b4c3cd25c61fc439e85590ba6121433283cd25c61fcc39883130cf20dc41b383690f561ca434785d90a9e17744fb84e70afe19b430b851b0b72046c9d145dd8fe61eac347872907560cbc32483310bca149c37587c0890b174c1e692e30fe21cf43fa876f08ee0c4c5d58b95044a00741c88b1904ca178c2f783010cda185c15d82bf042a086c04f84850b062e22242c4bf282212122e9c3cd25c61fc439e8559105e20dc8c982258afe230a086c3cd030e1774086881f08ee08942e986630e89174e1128323050e11dc2e9874593ce05fc00e88168ba70f3497187f10c3a19e418984d915be4d2c324881d10320ef42f685af0b621d143e6818303020062112c3cd0cf20c4c2e9866506260f3497187f10e7a19e42e9841713ce0dc411287d2882f05fc20b47d3879a4b8c3f98731062619e41b382230f562b7c9c093a5131214143e945d3973a2b7c4cd42258ad61fcc3d587310fe20f3433c8313003a05fc49581830302279c40e881906e24d2c9c085af044904362ee83cd030e11dc1c1810d0ba6207e33094688ba732a42e991a91739205ea418b528ba7279c1e692e30fe6187423b8679062619941d5921d1526174c5a945dd879a061c97187f10c3a11dc33c831307061774331810d15be4f349a58963103a20644bb85ed0b5e16c40f687cd030606041a8c6ab0dee078c68f83e707b20d4468d45dd879a4b8c3f8873d0bba198498792388bbb2beca3b89e6830f17745b288cf07662d243308477079a19e41898817102a25d48e68bb3130e09d41808c2713ea061c4e6861905760afc10980af217225842c2867103da0f6440f83fb0fe60db41a287ab1745309e23b83cd0cf2276c313909f0fe6174c4b04bb3879a0c4c5d989f5030e40d44e64bb3803a05f4273857f204215d42fb860308f6087c94c486d8c1e50322eecb650bba332c31ec58d1931177633c83cd0c7a1fc439e87f30e5215fc273847706260e0c4ff94771622185c2ee830104ea519c15d8bb3231e08041b88665065d17765b3886d0039174e39883cd062607b41ec85d30bb92ea698b8380974743043474187a122177c2b687df204641140c34b6597462ea41e686790626198c9e68b64975311dc1c1810d174732bc4f28b878766233a5b2c3cd0cf20c4c56f89fe96930ec44674b418d2e18a413787b6961b084c95642258cf20d9c1b4868f044a05649f6414fa46a087ca51827b258a0fd40a74adf82fe2b7a57acf87036a37d2575c4d50af92b7e34b866309b24bc255cd3c3040d)) (q (ReplayFast.packedGroup 6 0x1a8a66fc60923a5331e3378d39046e096c1a74283863a0a0c1d24cc1a2d640c2650c47908153266307915498cb0f0c9d38317238644dc81a93a887370f0c1cd4c4b8d324faa61fcc3f0d3d31260ea809303b1311e337831728864ac2621ca610156293a1cdc66f062e510c1cd4c3fa1b20e3a61bca6301562942617cc0701563132613c1f3244e47ea611c7bf0d6646621cdc39b274d305605583b115b12ff603980ca97cf02ac5ff4bd581562f921cdc39b22e12f0623790949767193c3258563028a151a5d1cc090156313a5cac0ab17ed170e62880ab181507060e085c297173ad46f44b8983da075257dcafb0f452d968d18a2a96a72f740868c209697293c85b8a26969304345284b478b1e2d1a5a0d023216d2cde3f890b69637289485b8a4c9633310c0868bfc95f704346014aed821a2f9a570c10d17bd2b7e0868bd495af0f444a84aa9982e4c5461c4a658c4e18a45974a058c9e192c2a149bd875e2b5a4cdc10d135d26260868a56930f0eec1d889b6925f288c8d18a5c925709ac3c0471b87621c6a145c5ef051523ae1379050919f131c24580e10c6520761df881c919b03f426948c387a251a244fc17d105d20de304928087370e6c8c59399042642c2417d3a12116454a354c62904de0f3c1d986a90bcd20b60248047095520761eb92aa90330efc1cf4091812215f240bc61f0c422d323e9c9bb015626a2145c28b09110c1604983048f4729943d18c4a8aeb139c2bf85748f47308c3d1858f186d1f2633685b88f47311c62486090f920f246238c4b18921e8c3e9924317811f4e3308c488f9331243e48b370fa615746178667102d1f4e3308c4b188e42343f387b103da205c61788190fa630fa40cd3150afe305461190250b56062c1b386030bfa494417882eb0392151240bcbc11896311c84687e50e521f9c3d8876f0fa630fc98a8c15137a308c1b384bf08d64294178848715c2027c13a861727f20af418783b9024250aa3e9c58d18451f266248c4b0f9242dc5e047c98cc2458a3d1cc470c3a312a3cdc0270056068a373c6e70e1a49323bfc081017d0d061a082a985524b3239fc57f269e16ac395c16f20cd027613f809c8e4b0bc414943a381724cd414283a28de30094038812c830b006437881848e2b08048ba4091812202e2362c45108aa1202345c72305f119ee82287808bbb177434f467188da1eda320c243119913c634a84f08bcf199ca2645e583624eaa2e9c0dd2201171606e91268af3018c93f44f5878a520a261c699237112ae33d85c4864b199419244a5806e4c8220fc3010e7d0e46147832e86e750cc07781d883cb19bc27985770b72085c82441e380f21b120a7c3c5029d060e9c5915a830303942f340ab83c6198c08680ab0302135432184d7198627c466281e50fce1f943b79487174e415420f8c688303198c086867906261a5c0c0818307221f943ef87830f561f2c82293f7094a15449c0850106ea0dcc22984c30bda16742cc85a11abe12ac69244c38bda4fdc6b185a30b4e358469384ab81ce12ac41290ce89570ecca3844a58cc604340c0818307221f9439487e70ede078c66189f118d219045d3841fa3522c0c8528c8a830706040f1810d198a15440c184a519ae31dc2ce8599083e357a252c10d1ac6168c66b8c771ac2107e25f8c9c83071a5c1898679021a078c0c08cc50aa2198c3e587c90d821c543ea877f270214041b8840d19ae280c63b8bb70c1646a43378b150b7a09ac05383af28dd06060558663021a19e4189869708ea16040c081830aa207943f287830f9614046b1840d0b46185425241e5a11a51343048a008307078c331810d0cf20c4c34b89f1289a0ecc3f287df0f9641142f685790f0106060558581021a06042a881831ac6168c4a389491406415495c84c30c2a13d45db84ab206d060e0c08663021a19e418986970f921b043ea877f27020dc47778bb68303078c0868cc48157078c33184f7021a19e418986970ce2179405583910b0e1f943ef87830f961e5482293f70bda060465d89f90aa20ecc6b1838f0b4e501c69341818bd6198c08686790626174c2b7882512ca060c0c081ed03c902ae331810d03c602ac65d89f90aa2513426186150fca1a2c5d640ab8cc619e408683130ba602ac50085510c12185420f908d133a1f94345c66f0f06504a2f2c10d0cf20c4c6678cd714062b7c1e585e48ce3136426b8cba83c71a2c331810d0f3619c40f187a31562182c1d9944d0fce1f7c3b787710f6241141de8a890f3e28c238ec5d51555078e3cd86710c161a2c0f18663021a1cac26187a30fa61c945cb83b3289a187c3f387df0ede1dc43d89045077a1c7458d47d38d0e4c5427b866f0e4e52048ad85f700a210f49af90290b7a00fc824472b8f3619c430581e3262a1a2c2768663021a153c3d186870a86014421d87d30e4a0ecca2687e70fca1f7c3b787710f621ca48228641077a2e5c3cf8b1a8e4b1e6c338860b0d16043464e8bb70c3e0eac320872b0e4a1dbc3b887b1208a0ef438e8b6a8fa71a5c33791a921a600ec034894710e6240c269944d04d6029c30f84bf19ca21b43f347a38f361a2c3d185d50cc6043466a8bb1289a1f36397948c8f470434345879b0ce2198c8d485d519aa325c58790a928991e7e30f871c8ce31e6c0f193150d16198c0868c7711d6) (ReplayFast.packedGroup 6 0x13f68e6890f0cc601bc33a869300d600f401d804100da22e445e91a311320e0442e8ffb1bbe361c67084fd09fe4a1a7fdd1cd121e22f48d1885d00da01ac1c08899007a01048879213007a01047fd847f0b463ffa887d1cd121e22f48d1885d00da01ac1c08899243611fc01e910f0b3a3ab290dc03d0082484e8878eaaa3db0bac84382e4a3cb00f402084e50aba147247ac03d0082139c2bf851e8af7139c2bf857a91df23bc47a51d986e20c3c19751d791661634453406f80de473601f804122e9470e325851c9b833a346e08f1f83563c7a8e0c3c1238139ce32e851c923f3a3ca0c8f2091bb3e3c9f78e8e80df01bc46e49139b123a140d38e7291fb058475748bd917202ac46c485d91720dc444c406f922601ac01e806d00de22f48d18381113a0dc442e891f0ad2154447e8eae90bb22f448991a3113a0dc4187806d00d60e041ea866304fe21748eb91c3113a00f401d882311fa361c8ec83a7078247344a351d987423aa40df81b51d05475e8d18913007a23f475851c3917a244c8d1889d06e20c3c33191c3074e0f044a388fd239b21cc308881ca387459c32b865d0b32151a46ec8bd122602ac46e40a98102035c054877e922f00fc02093f291eb245c2c788f491df23bc2c58589120523be48f858d11dd1d36866874ca3830c049db51b98b4e3cfa8dac04f0096180c2fe82eea32f21142c78840909721042c6884aa0f303c483c50ffa1fe079a11cc0cf0052009c04a80970b8e08e4220518b831a0c7c99c517981e2117498d8440a2d70b2c17c51398c62115c89c5163a10e472411b4347a3ea19bc1a3450f80ee01ec09a812f0cde4d32283c5070a1e197a150c2a122dd455625b84b5202905e60bc87c0845707cc02b87110e0e08ac1b893188e1f1c3c09c41e982b607a28a5c44d0d7144c622490cca24f113486642db81de0b6a888c1a726b5443622586bea203039c0f450ff9fa60be287cc9a7021a26e2871c80b021a201a86fc3b10d3d432e0ac852f0d7d02a691280a8a1930b3496150c1a7ba02ca85fc49b23691d3e3a78590a16b03940ef42db85b64cc284ac04704921ae2845d3c712c941ee0d2881c9f533ad45db8b850766267275aceb507720eac6284eb594060eb44e14cb3958a25e22e1c5c3196536561a192ee8c9319245c24c1595ce305457e4c4b97ae31840558c1a97832b1458a897917370ecc5734ac5958a31441dd89c2958b0ec41d78a02954f094407282fe8c37186c30f8c96927f0c441d6832e86530ca41958fa891fb505c41148d7a3ae32c246ac66f28864702468c9fd0baa2802464c5ad0c4a2f02460c46521bd21460f69432903b47b434f47cd89e64124992472f8772347a19ac3b923421cbc19a443588be10d4918473f9b7a36549188dc085370c5c40e41e583ca0a6c49e893f257a2ab234ec617042a4ab21ccc3711bb90a6e39f81e505364c54557896114ee29541cc866f09f2290454887cd19310e6652a869d10a22154276839913023ad234ec67f12c24c5453b860f0d22195c3438aa70b5a1984848869d0fca1f7c1e490231182474427c8a41158a2a44255c30f06e213ea1ccc19710a2066452a931514ee25842768c4b0eb20c341cc8395063a17bc27c8a4125f210a49bb8b9b15220ee464c8aa702423acc3f387e50f5e1ca4255835b23d5230685b87e1a34628b239fc29b0d072abc2ffca990b1e2a122f7c65721f113e627385590afe157439f91888537079414d83d711910a6e0f2819509f21f840ed92b70536246c95388c1255e238c1d383170c1e1a8c44b88b50fca15fc3948815291a243214dc19503b60a6c95b44f987ae0792260d13101810a6e2c788fc83cb299c62681e50afe30c42c08c17137e313c83d866f098230e42c7867d0cce183c46a88d10aa2454c3f387e50ede1c5c3c187ab278246bca09868f023e1034207861704aa2b8c2de83bb014e080414d82930bde121c0749108898341ec3378c4d03ca15fc61886670b02305c30789bf189e1a4c46b88d30982454c2a787e70fca434c5e1876f0f5e1e8c34e91a915c63094053846b0912121c27c84b10d060d8425544c1989a15fc61886670b02305c33a91530fce1f943f4876f0f561bd434785ff235205f412a8c4d0c1e26fc46a8ae30776029c0dd81bd02b630942358489090e1304008910c8bff305c618866f0cce183c46b88d3216640a426185f708f211ec3d1869d079207b42ff9394a0f731340f2857f1862160460b89bf170232643f28729170252345e14aa986020af20f2cc4d11ae234c62784f3184a163c5338c3915524094276818b137e17dc301817d209241ec61881e51702463c97c812119323aec3f483c70dea08540de809f07de0af283dc4f30316412481285f709da1574336851b0e7e085c2dc473f8aba4c5496d90670e7e1514038907891932324627433986724a7a161c0510585415e23883fa90330c5c40c505183964922825c3af22f1410608a819ca06318a431a50038c2251b2777c61107761a7a6f3c1b11bcd1f16305862105e61f1414c4ebf8cde1a6423d941e9d6b1a6432f4de988f652922f0c2f306cd122e3ef86a28907122c2f084829b73183ca004d61867e147a39dcb410fbd18d639d86350c76486a31ad09f0c6a1cea691c3b1216934861e692b29a3f182434f4d1b8cfe4a92672c7170fce))) (q (q (ReplayFast.packedGroup 6 0x1a6423a858123fa380282cc58d11f1414e0198039276141261d98812a073055c1ae890726a24192460c23d047e01ec0178440803f007c4604ebf803e3afa161c01f058540de00f93408f9b007c3e64417803e105a1b1c01f06c540c600f942ea03f007c86942f5803e0bd27fdc01f2569053e00f814e9edf007c8244f4f803e518a750c01f287d395e00f94249ca7007ca104e47803e4dda71fc01f206d380600f93d49bfb007c95b4dfb803e41626ebc01f2165372600f92ba8f1f007c3c74da9803e36a2547c01f151d068600f81a09ad3007c9454981803e2602660c01f2379309e00f92009683007c8954947803e44a2181c01f0605250600f9052927f007c87747bb803e1eea3f1c01f0fc524f600f901e924f007c858491b803e42b248bc01f21711f5e00f87d6921f007c8344031803e00c203ec01f00f90a36148828d1ad12436148828d1b91242e00f846521b5241e0ab81388a1f143c03b821d0269240e1dc8cc092030fbca4741818c16060246ac1b327c11c4e310871291430124450434782e60d1a2f7c31711a9178e32e85ee8517178c14548eb8d2a23aa47ac669127d23be30890de91cf17f42e6472f8cd21cba472c663235d090e1218c26813b064404e47978cce1e5a091c1530245050e1218142902f187440b477f81ae1dfa3acc66f0eb10d3e337834e86ab19bc1aa48e38d2e4ed246cc27526d51c4e3068712894b092c25248d38cce4f32436c69110d9231e33794908cd719ac8f548b98cca4a8245ac66523a922ce33792929157182c9f842a986960aa2453c2512625048e081812291470aac87248a181ce44c243cc47f10f1227e1dd83b7133922761d9905e8e771cec8484899848a450c8b548979b863e6423f8f8e8813058c0b0868e8283415495c8475262a4564204845d08be41b425385ab0c3205020a4c111029245321a9c66f06a5224e0d292fe91232244700844b1bf5224622484551bf9223e04593728a0f05cc28383468d63011c3588228911b118c200923c9117092c164814291130ffc2238414910f11fc14e48858066038c35d48838066035c357487f8d360c5c94f487d8b1e2a5a43dd2b926a921e606f911090ef00d40198d7e90eb4d4409f4873859a0b2c7e3486f9c8e38fc1648e5289d713ac83042f786024724172908520650a4e306826705e60a52051c0a305ee0a4a434c029005a068a433c61904f602bc15e486582b204ea431c3e523a120ee7108f4f05963d7a41acf711c4212cc7b7482f803e0134883482381ba12cc062481586ba4c323dec667226a4da235bc3bd09f74364813401f90ce007a035cd6d0362382a020c267075e0a6435b83bc807f180c254401f803e250448184fb0fce1ec400f806b111200fc02089170b76239c30b836705e621ca27dc01f1282251c27d86690e5e208a38dc32b1e8113ee00f889c80db06c40d28da480d3455472b84b11ca900ee7508dd703623d8a00fc06b00d200fc020806d003e4fec185401f803e24f401d871b05e621bc9db83c109f6236238dc01f0076205438d87bc902b007c49e891711ca0d9c48048118cde40e238dcb41117113f6188921c89f719d41d3803b003e487418883c5113112ae2b981a28077007c0358886803f245c27e871b003e12ac1e483d11156228c41d803b10ca413c81e889f116500ee8a987e70e2e13ec44583b70075201638c94a8895712ac4028811114650dc8a948118cc251a4255480589fa1984255861d248622aa00fc71b09f601ac43a84ab10f613f443e91530fca1eac00f803f008201b411b887706e217549c0888310fe1a1c2e685f30b751c6e27e84ab00d6201443d887d10f2454c3ef90230e35201627e84ab100a231c4508667118520162558609079e1a4c1d984fd102212ac30e8667248620123ffc12127811a4e1e786928e37348443b44fd8cda23d48f288ee895713f444b8669095642443ef902300d6221485b88b489fb13f4486866f23ca23d448d858b124d1a4e1379030895713f401f890d0692238a01ec3b10c6900ee035887704ce01b400f8237007a00ec40284ab014e0a641648d8289fb22d40358885021a42dc46987f309f61ca444b948d102913ee01e803f0cde0efc81c44ab900a0484445406f8cfe1c6a035c7ff00d609ac43384fd050e439c43187df208a01bc086888b06220e3c0be803f008216f42dd864f0bee15f48eb406b90ce218c3f287ab0e6212ac03784fd0cc2473401f80410b7a16ec325864f0ca217cc2fc861510d201ac446888f07aa0e940be882f106a50ec449406b90c61fa437a87e50f561ffc03784fd0cc219d41db806b0d1e0dc445088a307aa0e940be91db100901ae27e87ff076e01b403588670702218c3f3876f0fca01bc33086750d26010427d88b51146229c852880489f71ca41b8830f09f60cc427f8d4090d319d4455890b112217341b8830f04461a3c1b5854f026e14b42a3890690cf00fc020866f0b79218e27e87ff0c2246c2255c4fd0ffe1844330908d00de13f43ff8675239a1a4c3f285ad007e01042ea85bd0cde22d44868897076e12aa3ffd1cd00de1ffc43491c1118e043445547ff89fa219c8d191c110c61ffc8d087e50e5252344324867807600fc7fd890f10cd3fee037803b007e0434432890f84ea0c0445ec617057913f627e891711c9217605381211b25) (ReplayFast.packedGroup 6 0x90496f8faea3fb18c47404e9d8c623a728f5c6311ebd220e44186cd2441385e02380431c2d47961278fa4a3b7013c12c807ca3af09541278e909de33bc423f8ef291fb434c47e51d582ba056c0a98ed2a0c3012c830512788a63f7a1a6c21906fa0d326bac25d04c20d326b6cd6d01be039c6ec4d6d9b6a038c7b240d79ada387c06b8db481b303646ba80e301ba359a6bacdbf01ae38a206cc0df01ce03646ba420f841e0d4a7f1d1271fc539860b081551cc1473602580eb00f93916907920b1c893a8e70584b71d4535b606f80d91ad90c6e18c831b1b52391c20551c18c5a42e28dec6611249457e0ad915ea35f036c71451a580a2116c03e4423884601f28b9c1fd07e60d520fbc04f03ed45ae06d80e11acd459616680a8a197011486541f79b5200c40fb8354a2bf057c0a98eda9ccf05540b18e66a24f0124893515585920b347045039820e40e2591c3cd079e2c8a8a1c50d26090cfe337833f0cbd02de15580b69f9b011c0218e1c9eaf01240238f569f473e8c7e6824b1f493e8e12682511f453ebe129825504923eba16bc1f705ad44e64cd89c0a26b0b64898c259046d004e126835d26061ccc39a86e30e06004c09c512f82a60d7440a9115a6a20dea887d1a50061178e18f85e2944329241e88a20a20f18bc30247c7921206d43e34deb814e477a6b0d2c707ae49a2489c1ad035e35fa484d11512250036165800c91a7043450044fb8156274a212c31713820c5c4cf89c30cfe0cdc21287df2046427c31389b4884b0c5c4cf89c30cfe0cdc32e830d09f610944db88d320aa26ea212c4fb0cba19442c28349084a358227dc317233226ca278c41900610cde18b8337133e13c44be83d1138513c619b831709e226e46f589c289e30cdc18b89bf220e202c1e483190636195c0f684f109f61f662ea87a289f718b48af8e47019242e40eb44f1879217543d1915f03da391c21d8c49028a0c0a1c7c14502f50e1e2009076870b10742de433b8296074219bd10f079a02ac4f483372106274219bd10f079a441c1e5898b1402277c30f83c903da0cec05589e91406182418b84bf08d60cdc0be8385070e156481390590fce1f7c33887951aa21674484433788fa280c18b865d0cae0c3432d84f107f60cdc1c7897905ee4d5415c438f84d62b1427d838e89e30bc4180836712f21efc1358ac527d10cee88783cd13be443c1e683c512f209ac88383cb131628043068a0306760e9c0f6882707920c6418d83170cba0c3432886a30fce1f7c3b79045071e05f489789d120aa41642c484f113e227f43ec8362a25f22ac20685bca2570f149b351298b1e268a888c67d134d443e4d789b1079e25ec403910706320c34330910f1352394c6eb89a102fa42443ef904509ea259c1d89172a21f26c42c689a2a20f441c4b283cd12a125364a683cb12a1441e18b89529943068c6508030a1eb246c83550ef84ea185c302403d84d600f268dd04520460c4c1e68d1aa1cf09ac1d8924e803f012c00f50df88924d4a86dc255006a057492350d382be058c0b28e82840712cc1019279086142e6049809905d542ce250922aa163113c9fa84c89e37040c9794e7586e229526d5c07729252ad673a8f1b036236aa559cab3156907f60fe823aa15f26844e883cd136542b61e589b09eb338a47ac82cb1ec9422e8458a6aa0db0c441898b74a0d30f2c1e78bd6956b2ad457341eb8356069c743417b83d605ea830c0ef00f938c662481a2914f058445343eb87d6197c8b281a2921b2434718404185e60102810c58b0b1a27526f3cde71b763ddc0db8e869bcf379c0d99020a0bf0f444be505993f226ec1e689a89f4f01d403d830a9c633e9c1478dec851b0a34718828f1ae12aee51983d114352ad655a83d115952ace5598aba9b8f00e401b80331b8d414e7b68f4506563a1a00dc01b268a068a759cbc7061e2e1255dcad907962aea559c3cf079a2aca6f3cde71d65412e06980d1004e01cc11b438d84de0f3c1c6504988f23afa816c31f031a0e7a810ce87036a362a74ac3710cf21a3a700c69526e91f1613387c49bef0f549b347b38f6608da6efc38303c92d8e311861d16c52c5e1a192da8c9319241e683d1162d3556130825f057133961a78319046d319624c8426827b011409e844b225d2bae1ae81e721ea241a387c3bf0bdd1b9e1299138801b091437386d1017e0034007870e92730d7409f493584ba0d3a499c17f20950e2e323838a924b11b485790909213190c6aa8d4d070a15ba47cc60f0776339481646718d2a19c2470c41d025200c2239c4730815225601980391bbe1a346fb4881806600dc01c80351d2e36042508e94866b19a419a46358c1e18d2435c46101ee134a426c46109a5204e0f185aa8ff30f5c6fe4635806600e48ef4335806e00d41d6945c866724d447c8333124a163449c4333866621ac3088813077600cc330869f0fce1fa437a87e50f061dbc47c803520a606f4470817d08ea40844848aeb27ed087e30b827907864e9c10f8c6527310cce40983330f4618d401b803509ea2254334831106690cce31a8301006e00d41e091a307aa44fc863889505ee0c340e0866907f60db419987290fca24cc39788128c6b24e43fc88e10c1e213447c88810c561634492904f0f4609bc1e790490c691fe631789390c3221343fc9059124a)) (q (ReplayFast.packedGroup 6 0x9446c34a1d944a28740558a1e931326245344e9b96d643cc62846018c0212bc9eb43199a52069c675420f8632083a734ce691db9234e4df88d3135935e66bc8e2c9c2331bc609810d179d2a9e55380e51fa535ce4cd8a029ad735cc16482cd1ad535ce9588d728597455474d82cb1c2141a65a1906918354c6698c89e8a6370f5c0ea5319938602ac4d84e5588a6395298bc61104d630fa80bc449089e405a987d30f1ed203846e1530f81ca037c6ed53079fe64b347d74b199632333a981ce7f05923a1a5cec6650cc62e7295bd2b71ec50e4e0ec839303a54bee0139472a5ef0c3c33552f5896a12c471346ed8c121bb494b4179889205e2101c44904050c6e18d84c28c0317d430084a8a5e3277c4da810d13450ffe1ff844708651bfe0f386ff0b213bc67788d98909f1d7c21941df8dee05540ef482d90be20b4427528d85e62b9a7a3c661212d36fe6df8f471ec91dfe166877ea31b25944a9810d12a1141e283906d8ca24a321a7d18d069d3e0e0c68f8291fb056c47e49138352244a759d06d1d6512ae04d84aa9273055449c41418b02050243ec58d10f949b60a9926ca1bf03cc86f4fc588ae3f121a6c3c506990e1633683849ccf056c7334c6588c231920a4c1c902911e7e305879e85a318841684899808e226283dc66920f52aa613a8aa8919f182c46746e781d21b9a464c69511912076334881ca5171a1c818414f8cde053a72bc66f1cad407e337901e9a1334249458d28a5df11c409352df83b24d8c0888030a5873d7c0ae8e80a58301240218e58a57b494c0eb52bb81ca039c7f452018d46199ca2a496992d204344b34405880a4d7c2a650fd8c9650c275fc0510a723afa062c2cd01b6031487e82f89f3b48047ce51bf8a7a076286dc69b237d392e16680be9c2b1bdc37d86cd018a392c70a90db1cb14ade6dd828f1e894ad600192f29ddb0d741ad8eeca5630b2c6e74e55889a39527eec6531fba02ca957c34b24754a3632d928c9d3b014401889170802147a163ce9d058d3d0e7a18f41049a3d7a956ced11ebe3a047b190e38e3644ba6ffcdff1d854086871882693d74ab481089d70b1e27aa956c9f113f24aae2c489dea54b0f7c96d81d49fa73f4c0f352938be617e4173528f9e2a18c478e528b834a346292ac21b1f6d47ae8f58f70a48f26a408689baa45b48b49238e8f035239ea923d22d03664a92916cebb1efe069479a434f9a7208fc18c834e9d2f18c479543279d763ac41938e96a35f056c7584df39d4e18c46f9927ea2df40b440c812ca2d740f48b783a0a1bf4bd49334e5b9cb6406a2dfc2150b7d40ae304860b139d37160d88dc49f9712c486f4dd38362374a06bcfcb01ad39c67ca84b71c59396e25b8e5a9b0f39c40d381a51b0d36b68158e771b5a3c72815d02b1b5a069c6c7502ba48e3a2a7c1c191063b0c740184dd59baa3e0a7eec619054e18127edca43140e0ec451a406d80da40aa7e5c0e522d53ed60d581ad1be13e8630c82770579391672291ae9d4b3a947d08fcb225e3f6a701c1a71c0536867d6922d1d89247e6d0891e90df49544378fb51fb944ee3ac913a9d7b3e646f9cec50362380a6eacdf303623af26dacfd925563da26c2cdb51baa36140da8e9e9b6b3d846da81b71d013d1e1478f46801b055c0064dd5836206cc6ea403f85d64b8401f5287862e0e8a80ad287202a37c40d38f34a02b06a49454909a51e24248fe41fd87e607f41a94ea79d4e3da2036d29300da069c6c24dad834a06c46d64d799af23852753cddb03623a9a278c91b09e24052887d2c7205a443a955c1b51bb54a9e81c8fd89f6b0b3c7da52a5835a3c82950cda920dd4a7e9638030801b0d7c006511782e648ba6f0cead036237826eccdd903623a92144c08105113e7612a8253049e3e726d0d1171cf6069c6c94909836e36fa3e3c7c71212244c6d08e6aa52701b47374e719b4e06c4738528f836606d46c7528d8a0e0cf489d528b836a36c2943cf7f1b8606bc7904e699b3e06c4734527f9ed218c47cc525590e621ba927c6bd0e3e0be416482cd1c3937fe0d88dfe9e633adc0d28f30a49b3d843188f7aa32b17dc8ca52438be6515a2f2d2430bca3a3a921d3af036a06cc6c945e58bca370a8eacf9924863cf2730ce6123a946061519180a48f06ac6df513b82e644ea921c1a51d8935e60d88d78a47b0dbc0ec4feb84d61d0230dc61d0c353ede336925e9def3bdc7f583651f6d08b615a822ca47717dca02523594160eb450b50158062245c2054fc588a6113480a4e9d82b6058474e42c782b605847564289817e0b2c1668fc481530a2416380a8a46705b41b7522d86563ffa7c8d22d1d151c6e740871b1ebd38a671484b71f213e867528fcb06563e820c3c6090c1a061a916cf7106563d1a910c6691a3d38ee0248047008638ea6c6c035007200cc6c64d6d9ada4882748c25104963a428ead1d51cba055c7415227848208f47d75225808e01147674d6d81ca35b2910cd6d01d203846df4d81806a00dc0198d80a43b0c041b9521b8c623e0a8f2c25f07013fce12a91e49f733ee47f98f0706be3f127dccfb91df20d6c7744fb986ba0d947dc4fbb86ba0d947dd4e17808a385a909c0e708ae433a722c0e51c8947f68fe8e8aa35f46bc7224e6182b639827a1c24b04a23d0a8d7c0e9235d449e22b9126a403) (q (ReplayFast.packedGroup 6 0x4114245835919564e2c64084f515fa09ac61f817d2572429463043598d0a0c4c33083b31a3e122c3ef9045077a1a443f284dd0fce1dbc0558359192617b48418c6e8bdb22ac852840d06a22c2a245c7df0f2a1f9434884db10ad0d661d986611a3e1f9c3d8876f0c1215642ba858302fa17dc2348c3f04d617642eb8359091612fc4558367090e1054052868b0eb5122e577912b16850d665a6912b15ed0cd6342848b0ef20cd42c786610d2219bc3428c1d09ae1e1c84787e50f061eac4729381081a0d648be91b70b7a1f2c56d8c0d040217b447c43358b160cd42c78b52866b19840f685590afe15d49b18583032613cc3e685f70c0617f46d4858f181a1cec8478b2f0fce44ac11a93b90e2e2b6c17382010776029c39242ef823e0cd42a98c9d18a22edc2e18eb31d6a0dc42c48ccf19ae252464e857f0aea15642c187cd08d2180c2fe817d18ee0f2c5b5823505de0b9c0e483f507de3bda1e5c60b0c3e09bc1e58d570e81154e0869012866b047c4528eb3066a2e146148c4f077219a41b88d1f0b121f9462287290f560cc43358e95023630cc2a7857f09ce462219ac11f114a0ecc759833519362e8c7018527928a19842bf85750ab2160c3e686030bfa05f463a860f0d6e30fc5b4826b046a424c58943358cc202ac1d981ed0b82347c3f387e50fbe1dbc3d887290f561e5482283bd1176162419a8b9f122224546558e950aaa154c2ec84df18c241540a0864f0caa456a26fc60908d612fc1b390a5090e029497343358766162430f86611a3e1f9439487e70ede0cd45d68371065e08048418fb718de429458543358766198468f87df208a0ef434286910fca13743d587310e521f9c304857f0aea15649b187cd08d205f40f885d9187e238c2f682730d820cd49308ac8866b137c330868506e20cd474a86b10a4e0daa45dc0ab172e32041b8832f040219b484185b924be316c2fb8af70aea09ac3ed8c92914b163c452858b1d064e145bc8c25118a4e8c334830f06e21cbc2bf92390fca1f341e88729165e0cbca0d82350402195c86a48a58d0a122e18983b31a360f34911848a823f047c60585e78b1e2f8a27ec23521ae0d9a08fc4fd0bce22945e38c09014718241d9866f064622fc45d8bed09ae1a9c2a887e70fca480438b87830f56047c4729381081a17642eb917d0b7a4c7c0518ad8914b239c5b7858f0c120ecc337832317b222a445284d70d4e15443f387e524021c5c3c187ab023e23949c0840d0bb2175c8be85bd263e2b34051c2010145179e2f38bc70bce2f946044e038b1233325f2c3b303da4584337857f0b061564279936317ca2f5c7b790270fce1dbc45590a5081a16fc56c45e791ce179c5b7c58f17c1179e1d986090d26162c2c78bdd03da15d42bf858326c617dc23d84790f9a2c7c5e4912b1b522b3470193b889fb13f45b785e7170a30cc62783b92741179e27e8b6f272a32c446b85e727531e149e05395876618245ba939517d94e965cb8c812742326a5b7cb6f274a163c9c253a58b1e4e8e5bc8c1d274230925b7c3b30b1e2f845ec8b6f274318249cac4d70ddb04842a8920089fb13f45e384fd03da1bb48b0d37717fd1bb61d985750afe160c2ac93630c061f345eb817d18122f94759860f097e198430f8c3f0dda09bc1789275165513f627e88e78b1e2eea27ec4fd0b16163c5ee44fd876607b42ba857f09ce160c2ac93630bee180c3e6818f09fa239c8c491610b5604b4038884c91cf48cc95f81d926aa17941f7944b078d13f633e864b11ce08d427e860f0d26163c58f538b8fda0ef45aa538587720ecc5bc4b7d87720ecc5be4e83971e324c61083b91d054dde2c4858b17c94dd61f9923aa6e705f46dd536b82fe0e2e1c593e289bb16bc26e87caa05f0f3c8175369883a14729b3d0a50ede1f9c94b535b89d2461291ec3d724791dce06e8773241946d623d8479236a00c292ac3c9247b06540ed8dfca46b0f5c8b8513b89b621c21c6c3cf28c20e32741c6690fd9361e6c38e829e2f37fc7ca4e0384d6080447c4dbb87ae20626c5cf991c063cf255ac69b227508ce11992728d4f0ecc30486a683d72ad40f58dbb034a362a741ce831b6e06ac78b502fa87240bc1c650d58f9a435430181fe9ad748f40eb42cb859606c46b5400d81b60032063d087018d08be11782e4a4330e941e344758d3217dc2fe84752735416e733915f1d193f6e7ba8e8f06563d2a6c4c035006636226ded2552349220e12f822087530ea47ed40c39106030c82d8dbc9c4f0b2412292e6816f02dc1558027243129a602480431c4d241e1ae8906875348d41d483b714d14d4e48b918500614d4634d8301269f465492190eea6174c2c37e45bf8c2e16fa9a6cdab07f54d2e1d986929aab0fec6aa8380a68b19a41888c3e9da705640b28ed2a6830b341648e3ca663195428b4ad7937e27fc1d88974929b25344be8ad712c9021e0438aae92ef18243068976a653280c44f8978a64b3ad45c283b3176d4c8e8c7899913fe0eb44df532181ee48aa043ca55079a299a042c087010a1eda621cc431515261e4c3896ea563118422e840a957b0eec55e4adf95be30626b9cd73138124f60ca893c96db09dc01844fd96da13f458e4ba3974632c28aaca6b14b202ac54a420f86fa083a18dc66f09da0c6a879c10d015632c27e9c06d1e86) (ReplayFast.packedGroup 6 0x2d746658ccd0cd62fea2e5c91700624da499a85a30b3237ca280cb0916be32443428c6c89e34b6c833807128650aae1eb81ed22e20f0482691d10ca20dcc155935105ee48ac025861927ca3e0a216c8f30b1a248a1b9c30920ad0aae1eb91d10ca20f04963902d209a45c40f693631f0613c421690f512360aac1b994650d6910b61eb91d1209a4d8c7c186570782413c8b886b70d020dcc2e5842d0a02330a340d4650d0110b63bc842d0f0a175465e478589be19842c688c317b51de62ea8cb489e30f5c8e8904d03da4d8c7c1865107824b1c816904f22e213c4a32868121ea246c15586b58c32490c31291c48557494c0588d6b03b201e403b882f07f60aac96246818b0e1adc2f244f187ae474482681ed26c63e0c32e86570ca206441e092c7205a1a042c2918509e22ad474e468187ae474482693631f06195c186817d0782413c88f91710d6e0dcc2e586b50a4e136c3bc939d0f321e14340858b0cc2335a3c2ccd30b1a32523bcc58918b1149e2938ccc8d6b1c9426d8741273a162c35a87e90baa2ec43978cd48e83175462b858d18e11c962ea8c8d0b1e33222e5c5cb080e426a1b9c65d0ca2490c1b992cf24664da235bd355245601c46b546a781c64e32350cc7d01562f8234fc10d15991a4e0868be88d1704345fd438d82fe0e32342c4bf0f8919f68758e9a8c770eac1d78ac68c4b0fbc2ce85e4817b0f3c05e45f1821a2ca22f6c10d1791179e33a943888d32f5464044438f0a23921e5cb4d021a2c7a08fd0a71155028e051811f0796330c216c5d5197d0f2e08f80a307961f6461c43cb879617540868bf086eb32d42c68c84823f028c08f837519aa175466b4375823e028c2348c9b1c06028c08f84691936334c2168c4f17460ecc64d8cd30c4a16b42bf85750b06110c63a902720161f9c1f683ef275a07b47fe8fe518123e541ba8aa688d31f642f384690baa162466444698baa0ecc2f386090c36198434f87e70fca1f7c3b78783208a17b42348cac8bdb23949e0840d02422ec43a291b7214a31c2234c93b0ab215fc2ba817d0f9a11a44719261161d179e2ea8c968bbb40242968efe86d31dbc455411f8146047c1b4858b0a4f163c64743698b16163c2ea8c8c823f028c08f87d903c9047e08f858f06b1047e2c785d515c102f61e68b268147028c1b4911f023e330c6628c3d123a24846458cbb0c12187c1d9817f08de1ef465191e90fce1f7c3b787710f2a41142b7838b11c6190c27084e307922c0c47587b716b609cc138862d0d561d4c18091c9017a122c8418c688917187c25f88ab111212e208fc48b023e140665b84fd8b1a321a08fc11f186a163460f411f823e16345c38bee823f0ecc5ed8c83079a19fc0bf811e89bf2d142c68b5686d30da46618cc5187a137c5ca8ca289bf18241d986610d3e1f7c82287e70ede322c30f85590aea160c0be846918d2238c4558b0306a310341a8436986d2122e61d810d17e90da61b48c39079704345f9436986d2307c4658661177a0f2c6158787211e0f443f387e516661dbc394948d16f6137c2458c1089bf429456e43cb919615fc2ba85830f9a180c2fe8c1121221ceca3487e716660f243d884fc86d318241d9869306d22bb433386a70fda1f9c3f28bdb164222c43b787b10f560f2c5e6848ba0aa394c32a941a879719d445788ad115642941b3840d081e2b3c129917d09be0de45b843698c120ecc349861d0ab215d42c1817d031e11a43018369204e1f9c3ef90451a36238c5908acf07b246d4180927486d304345e64359821a2f8208fc6090c3a428484b87f10c764bb2051c11f06b2028c64e8c5119ae0da42e183cb18160c4c1ec8b6b12920f242c1857f0aea31dc3e685f726ae2c541e28b0c86d30d640518c51023e0f645b5826f19ae205c34b8c0b193a0f245db8eb50f861d0c2c48ccf0b860dc42c1857518ee11a41ef83e50c1634fc2f840a386b2047c1ec80a31852313c59e83690cde19842c48c450a4e30cc26b8551211e1f9c3f287170f06140420685bd22fa08045738ac505250da65c283b9178e30a491085890fca31143948527291a30ca051c359023e028c1e487dd07660f64245836917462d5430486610bb90da61d983c90b0615640be91930e861fac944860f06d1122e33083b323d20c4c34283b30fbe122c8228553877a2d82051c3d907922cac604855316ea0f64595826f07924ddc5ff80a30ab219840be889c8aa7337c6044359823e0f241ac855307b2043453285e707b20f240868a650cfa427c3f987f10f061acc2f68c250b1231043458c310cce135c8f386a10bbe2b8c1d3830d27b51a2e1ec8b390b06305c335c6610e7517b61e4881e8bcf19f41e4909f0fe21acc94891a117010d662f3867d16de0cd685087f105df1acc948411f823e0bbc19a855318a2170c64e835907971624667435999ae252464e85590afe15d42c187cd0bee11a430185fd06b20e9c1d78b1504264e621accc770c1605f430f831307962dac11a912b05ce2c5499a83ef1fd6029c67143358cde0cd41ac8c29189e19842c48c450a4e30cc84787e70fca1dbc3c188e5081a46dc96e88091835149e3308583183642443f3876f1156429420684dd86a22b9a1acc33507660c4c342866106b22e8c2938ccd091647a21acc66101560ecc18986850c12347c3f387df0ede)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfa10dc21b234906b694791fd035a493248cc08d0c01245647c8f729223433497386fd03ce3d9a481c6311c3d23e60ae81611d1923ae6bb88eb1c5523de69c9085213923ce3e08d9903623b42006c00d1fad174e2e984cd0c623902478c451200d227644e8f7c8c031e6c613814703450fae1f585430bea1802476c04500863862475c1b11c251dce7118f19096a1dca465c8cb1d0a057c7be48e7808e010c71b48cb82c6056c75c48a5914a3a12462cf311ef5230ea228f32917f48ac1b9933491373fb47808fd51136393245dc6870c5d102e0188947081522ce73181b11b3500367f78f031c9e00347e048b1834e37ba456ce8b1db23e2c3e08f97115a1b92457c1ad1d0122b636c926e914b3de47be84ff1e324934653460190d2110422e83570c01227675c81b11bdd226e0068fbe90bb21740d481b31ced217678e81ad1d15215e25a8e22901330bc657480596722d440558b268fdb388c7bb82cf1ea11f7696d92e50a8d1f2e1ab90768f8b3dcc75781b11bc51ef622a86be8f6f011c0218e348f333cb475481a51ed51e1625a8e0f034a386a2bcc135026647d42bc4779a58e1e6a392cb930baa2e42150c0f5054249aa295c1ab1d750bee7b18e251ea6094c17d45258a4a14aa389cb990f4602ac5b9469784d61a5c8bd46ed994a02ac5fc46b7981e04345e546b59d8e3e6c0d88e0487574c8c1d587d88d17199474a46858d163102340c3b3157917c62f88b3a8ce30ecc817433b86761ada31dc6370c762e0a31bc3b507560ee457244df89be227c1dc8ac88b9717cc2dc45298a5214c47814553988a154c5ff45279ca23c147f88fd9001a3f0a290c0a7024215446c845019ed23cac0d38dda89fb3dd49e78eb087333ac47ba81b11bc906d69c981a9036a36921bacddd246e3daa1a4c0a708da1c4a19dc3b907762b02155c6371c0109b6307881c84d306544c08dc88303028c1eb82ab0302508c13683bf1b7640b40be833b069209a41dd83750b1a1624581437587760dd42e54349a2d209941a48269873216241344399873232221a4c349085b10b42c6935c885b321c2c58c9a8693468c88f88170c124a5c3ef8795069211bc44d879c86934a5c3f3871723460efc1a4858b0f090d263048af7169a0bcc14a8201069222ca19dd169050a0cec216858f123238fa216c9311c7d0cee47b8e3e84db028c0c0942305560cec136842d09be162c35b44df976e0ed458a442d87760ee4564858d157d09b605182ab0302508c19d842d04d209b494b87e50e52137c2c68ba72106328ca468bf689bf4a5c3f28729171a420c63c948d17b510b63bc85890b16420c9d2433b867610b458483b5175510b61dd83b915850cee19d8ba1197232dc91087e50e522fbca469083193d0cee293833b199e2eb43049083199e32ac90286ec8677163c6488b8f24421f943c190830ffe31ea0c0c0a3055606048d18dbb053605f419d852104da137c2e5858d198a0eec581433b8d6a0cea1ccc58b19390dd62c58af686770cec1ba858f199e0eec585437599220eec579433b8a4e1a142808b470b1e061c62a8af30d461c64a53418181460aac1eb81ed03020cec1ba940f0f8e45bc0b8934c86eb07b41eb82ab067652243fc83a707da0e641ba8cc51916330c5d38c69160642a491043758a4213f40c384df26720c342c68c89171a314c5788bdb014e0dd21ccc3ed07de0e9c0f683d729121fe41cc858b085a162464d442d8b12061c0f68c9d172e316c57b93a50d46029c3f3876f0e2e4c6c8ef94a925b610345a6891f0cda4ce42cc8e72867702e405d92a9004a01c419d43998a4e1c9434081870ce209fc1c2933926aa0c342c78c91171e1e645ee837586e236dc83d8da68303028c15583d702fa06340c8819506ea4b1c1cc8521085a00c41fe81810b961adc1dd858d16051ade5d283b51601172e64483bb15e1148665c8aff0776172a1ccc17d0d6a0aac0ca83990a42333c44f8b0a8a4314842c783b9171d0e66155819503da149c0ca872507321a066678c9318de4d9c5854399831a0f5c963819126c600c499a81950ce209fc89f86810ca2197435b83f50b1e2e3c3cc839917b91ade1fd927320c6096c9939368870b18b4175437581460e5c1f783a7055606540be83d7070a1adc2e5818109c21edc27e84df24ea0dd23dbccc5237a31a21bac5d506e91ade35a85270e4a49d4338868596c2324c6378685161519c62808b470b1e061c62a8b8f15e62014351438581460f5c0f69363074e0aac99a8195032206340be803107fa06041c292f90b0e1ad4338858f18de2eb4655885d161519c662a8b8f18f6217457941818b960604136c4fd198506060c3818104d3148466241818d461f9c3b78181191631a48528b0283031a8c3f287ab0fce1ec43b786610c3a163433a8b8d18a623c44768af1124a029c32184e3120619c40c0840903ce09a4136945889bf061c26f8c8916b2319c3428b0089bf1a8c3f3871709be2d6c63494a71605137e2c684df18a6529c57845cb9972320c57f8c6326ce32da1c2c3d703da4d8c1f781950322063415585cb0d6e149c01883970e4a49cc96683848f3331540538af28b97172c35bc17d0d6b162c35b86610d6a1de62c586b78b12327235ac4db0b12162c4928c5a8b9707b41eb84f126c60fbc0ca8191031a0aac33685cb18d6) (ReplayFast.packedGroup 6 0x12d446a8e0a86af06b48c788a484c70dd400682630942161c288925e84c70dd42d08599000a06040a3814525b600349ef81f906ae0f7c1ec8263095f161c255c4e50cda1472239c78d0d7a156c02380431c79098e8198181028a051c02684a3015e02c415d8277128e00c4945823f08e610e4131807c8817217479843eb8d7a104c02380431c710d5e0eb80eb01164de49fd432186423e5c2288f8a864311542278f8c85670be438f875725ce104c0238f54854b0a9c0459077054a07fc20542a5a6aa022c07582e124ca3f7415241f987ca0fb4238838103ae097c04587d1018309d4929400d800a4b6c0c08145028e0dd414385990b42148c00683ed07de0f7c6b681f903921e6c0d184ab01fe0c8403f82a30e7e0acc32c8d3907d63ebc1ab858709ee36f46c686cb058212bc06046cb9b1a449c36544af85823f34839904286af12bc1ab84a88cb3472484282e487d734e42e8862f07d6161c27285430ca63f3a1f5cfcf0c9a194c32c83ea8e7f026445e40c19f9a3e5c7c5845101811b2e0608047008638ca340c68d1f2d17ee3468f668ba71a3447545cd85461f1425e80430d7e1ef42288ff6897b35bc70681b11c410b0616590fe854723f48698914818335b435786bd0d7e1b3437d88eb1222079c06084b51eb107e66b692db0302051c09b804d03ae07ac6c3806d0d96174c34382c1054607e425e80c924ea18b481844bd9b5a0a1c69c85d1095e161c34385cd0bf64b4c2888d8d097a1a046d944af8d0e17342fd84af0b6a4b4a160c68700da0a1c160854308521cfa25ec04705920d6c7138b1f097a2c722e9d2db00da36b40eb8181028e04dc42b85d290cf083403e4857885201b4143873f9b5a1a04346873f1e3e3a322e9cd6d10ae0fcc14385d310ee0ccc2ea8aa690af09446b682870a46360442b82c5155243fc17c861920e21c7c2c392e70f1a13dc024855b1f25215e14384930ba51b2e86988f88ba709442e986818c622a9a2e9d0731eae410a249c23f047a009c03980ce858313942c388671f42251a006c00525b606040a2804d06ea16843e381cb03921e6c3658d55060e250411b800d08761742006c00506ea06040a285a125b61f1c0e58d55060e051c0d1809906e6072436584ab0f360b048d2862f001a0ab480e42c18b420dd40c08005028a4b6c3e381cb1aaa051c0d1809903921b2c25585990c5e003414f8653054b19642a1400d8c2e0b02002c375050e16642d081810a461514028800504360a9400683ed07be0ac40ec8c4903aa03ac9aa8601034621a485984930c96194c080810b2412398492984411f3a0b1493284450ba61a043b980e51d4a3bca3b9cf9111591a0607480e72559174e2e98047008a489487f8ee08ba71abc97386bd0dc61bec09d81e71da10a961f380f50ee5086e2a280510d0e2464418400d8b42086c1fd83d9000a06042cc854500a20dd434088690f3624640e693df047e194c08588571cc239142a2800d1136115470b89230c5e0d5c2c3926b08fa0a947d785d324124382340c5a11062001210dc005030216842cc854500a20dd41f283f508e231240ea922b21661804434879b0946192c343821b04ea110415d807b26f9086e0c085a10b320f9410d4005830216842cc854500a20dd400283ef07be31240ea860110d21e6c343821b04ea248c1ab84410b0e12bc03d92ea84370754624854500a21804343886920022142002c599030215141ba85a10d020f9c1f282b9232a001443481cd01fe248c2c392f90c3212a40bd821a800b1a041f283e707b206042d085990a8a0dd43e381d30f0a1a1c0028857a31e0eac2ea87a307662eba002c7c7030200144584785a18a15e2002c981057234e46b682870a461e140998101000a3ebc4a281e70dee1bf4371872102760bfc3188f008f0b148c27b8513129204b4016802526da1102340c1810b4216642a2805106ea31240ea83730c02194c3408773860250ca340c37324864654877943286eb16642d081810a460f1c42b814725b618ec465837525524f7c0eb88c507b20f9c1f2920b0f32230c22a86810b0e11f43b981e70dfa1d943c284c88d034aa490584f70b0a02ec05c8073004e088411b88e70d021ef47a1824d04a2235474948c391863df2340c035006e3a4a1bac5a1078e215c96d863b0f8e1e6c0e58181028a07240a381a300fe1a041ba85990d1a2272340d2db1bce0fd492e888307023614172824115660a344868631219118ee31d86370d01215e2cc85a10302151402888572552074c0938869123201d4478c6870881215e48e83e507ce16642d088f1123a0f941f383d90b3206041e385a10b0e11f442b86870af223b431d932516fa16349c248ed9242227242bcd6d030215141e3893112761e6c0e692f9047e23b46c28e61113a36241ba889b04a211549c6931310ad24ee3e38135026601e48a348f19ada06041e3852309ee43143438931127607343e38513116223c44c0c1631da525266b6815111e122c67be88b11e6523c64a281e70df61e342ad845511e125163468f6a805700bc015844100f204b249dc54503a621a449149318c760eac3404923a18a1a1c46f844100f2419a48ec5990302151402885a11892075430088690f36068c3258687021624742c3861526b21102490c68d06e9247646f818088d311a4614403f895e)) (q (ReplayFast.packedGroup 6 0xf5c0c085a1028a00fc1fd8d611aaa220a01fc00507ae060400685a10b3200fc0e488f7032235b434d852307da0e5c1ca82a300ee38ec7d7800110ee41cc21186bd0da207ac3468e21107620d406140019f5e38ec1518d6d03ce1bdc37d86fd0d9a000435e845711223f8c1448472800300d401980011aca4ba46c7407785460b940c08145028e35b49b1852325a63ebc03b85b51b1a033c7e6907300be1abc211877d0f261b340f5855b09ee161c23e82630d1a3dc20f5c8eb1f0a3e5c9a085c4819f16d46c68faf054635b40f380ff019e084403e40cf8df21d5437d84450d7a19b4005858708fa0faa03bc0311c8e101c2d99106807f35b41eb8383209a0a0c03681eb11064b3411082a31b0e090411c887720e636cc023874d0359003600283d7030200341f7902d007e4b6c3c2812d0cae01dc038913f22ee0c2a01fc5a1001a0fbc3e38181000a0f5c9b18d610322251c2cc803f20ee150c1ce864b0bf216e201fc5a1001a0fbc3e3800507ae40b46b09363032200c420084030ca216f2006c0050b420f5c0c085990a4635b4006803f25b64be483190670f0a151427b85130a2a01dc0a886871b8e3e74278892300560b141fe823b019e4894839805f0d7e1d7420a8f8c819f371c0f386fb0f1a033c89386bd0ab6011477a40cf83ce1bf439086f90d8e371c11782fd0bae4c4a01fc005001a06442d083d726c606042cc803f07da11c46b0835703b2309c32b913f019d0d5e2d08599000a003401f83ed07ae0d5c1ce81811ac206440c685f9028a4d8c0188947093e10042a1864b1751127e2d08599000a003401f83ed07ae0d5c201c39d0bf216ea1abc5a10b320014006803f07da06041eb818d03224d8c6b080310ca241dc20085bc807f06440c683d726c6060434d83fb072e0f041ca803f0a8a100c200803103fe0d5c247c8df0b0d0d5e24f848f06ad100e1518d811ada148c22d858708fa0a1483a877306420dd43bb84cd23fa47ac131803b21c63b421bac78d0d7a011476d8e5d03f23b5a142c2a31b0235b40f386f70df61bf4371876508060a141ba88f323ad0a166b686bd050a01144798e5e88b713948e190c48807115c6ea82ff12721f0475642ff88b23c3a142c78d0d7a01141318f0f1cca07e47854237899a47f431888f2845f011c02280071dbe365c77488871dcd00fe1518d811ada060429181c9007e3d0c17f828520e6108c201858709ee144411b92d30da21c7c53486bf0f8a23ac7c28f97059a08ba201c47d093e123c20144238bf63d7a201cf431b0235b41ab8a6900be1df41318dbf1f2238a455f43578802116c2e38440850b07fc1ab92df0806181424f82850b0d0bfe7a181c9054636046b681810a460c849f9858709ee08dc2e686d10e3e1ddc340822f0bf618c426682ff256e029c1668d66845f08bc17e85fa845f1714481403f839203fc0c08145054636046b693630a46079c37b86fb0dfa1b3401f822f0b0e13dc28892d30952090421144a9854635b411b805308ae22446ea8fe30efe11ca142c1ff083a4b7a117c1c9093e123c3028357045e09548eb83751ba508be0e482a31ada079c37d8d81045e01ac02186bd08ae3762117c1c901fe051423e8d6d1b024d8c2548285088a01f411782310c5d11ce47590ed09790a1615181e70dfa1d941428473099912a615181e70dfa1c846c0936325be251c20085430d0e08fc16282fd0bae11ce318828486af4d8c17281ff25be251c20088bb0a8500fe0c0803f095d08de3c686bd0ab6010c475405d85ca07fc96f8e47080e441a01fc2a31ada079c37e8765039203fc0a2936308fa00fc11b81ff06ae090402e807d047a10ec1ba8dd907a713249a184b51c850dd61258e9104a237121abc2a31ada079c37d80ff1b020d5c89386bd008601aa1abc2a303ce1bdc3668d8106ae3754142844500fa08c44608e5511220204725428585464c4c02185d31c9108de9b1891b0c2a12a2006c5a11ada00141eb936303020e0c2cc852303aa0a0c0eb814725b61f1c6d681eb00da0fb41518d871fa60dd400682370b0e13dc14290731b82156c3c887a907a608fc3e5933887a741cc0368dad0b8218c42ed428583ce1bec3c684570ab60a146c881a71cf10a160d881a51b5d08de2c2891b093e08da006c3831ada0f5c0ea92db1b5a07ac03683750302051c141800d0b0e139428e864b0ca2150c99c83a5047e0a14723400d8b0a00321bacd81047236cc023835b035a1d2c3a4870d23c6222c7a4423983ce0dd437b8749035908de34d823704fe0b843024237846e08fc03d80730d0e033c11c85430052193c1f141ad85920d6c1e9400d87ae075423e92db00da36b46c08d6d06ae0c840068e6b1cfa35fc8fe808303590d5e0f386fd0eca0d5a1bac3751b06069c7364375836206946d1435788ae098e31884cc83f313fc2ad41ad851e43c2006cd6d0c62235c26687770d7a23fc2c68928800b16840c08375000a051c00693df035a0f9c18092bc835b06040028147001a4f7c96d814506ea16642d0852303f20a8c13182b107f60f640e78d391c8a102c1ab858709ee3ebc0d681e70dee1bec22b86cd0f1a11cc2ad803500024ba470941ad835a463c461868d0f310d5e15882a308fa12842c283568d9722bc78a440b90ba23121abce4506ae079c20586fd08ae1d9426484cd0c62) (ReplayFast.packedGroup 6 0x48242e3805d0ca23e740d6822f03ce3f34211821b24360bea117c6f90df61c0c35e804700861edc717927d1c11086e7e6924f084501a61cf8387221d00fe325864f0a8d00ae6f8852b1e6900160f68004801709d432c82bc800b00ac00580050302168c01f9015245a4b6c3c281d503a61514329868725524d54928917905c6471a01fc02b254a00140c0802b123e002c2d1852307de0fb41ef937b05460e3c27e81d52912075c0a392a901164d5481e82a705623ec42678dfb091a3f4411982a50a8214fc22083fd007e3424889403f923e022c7e882c51f6248249aa848d08fa4aa414382510c9a499401f80e51f363e3c46e8410807f43fc1598f9b08a23e3a015c02b20ce060497c92bf25b600145d9854521ba248a015c181000a00ac00585e5264212349b785a300d20f5c01f406980d24c8201fd363011a3584816803f23a241ac01881c920ee10f417b862e80570f7c00580050302168c9b1821b25b61e1497c810b18921514325868721ba00ac018421b8302002c10d85a3000a08861f683990d1a1ad210dd32126de0f04034d3df10d2051c2d184cf0a8a086c22040539f0e069c6fa40159c0a069c7cd400b800a06042d5855d23ea002c2f283ef001635b40c080050b5615748fa8ea7123e17942b083ed07be0e6488c8251002a0a1c1e08053189239840d1822f020204540348aeb1cd101a62d5855d23ea247c4348ea704a235b475e856110ee34a41448221084e225c034422190ee0ab475340539d7a247c0a39231039208dc0628d78802b06042d5855d23ea3a9c1cc8251223235b475e891f0bca158429183c70d360e5402981c91cc208bc1448015044237fa00ac1810b5615748fa85e5078e1a6c48f83950ac20e6488c80530392398411782891d4e09446b68ebd0a463e54734844909620d7400a42ad84a235b475e847d00d10a2629c8534845f3a9c1288d6d1d7a148c32590fd045e1014734804506ba04fc37486e300221bdc0f38f8e845f35b47538ebd08fa1724318845704c61dec3d491250b82176a029d1f51d4e0e641288d6d1d7a0604291910500a637fc0b0822183ce1124258930a8017060400285ab0aba47d4005822107de48b2110c5ab0ac2158c87281ff87ce4d8c4a040c1808a1bdc37d86e3256a1af203bc2371cb5002e0c080050b5615748fa800b245a47549bd83ed07be03a427e81d503ae051c91892a926aa0ac423e807702c2079c37e876526863b0c0d28f3a80ef11f49bd84fd04a24754074822100d33a3c7ca815d00921124258938c8017060400285ab0aba47d4291806900160f5c1f281cb039a4f7c7308e45020207fc0f386f70dc64bcc2428f04801701a40c080050b56158c2b083fb25de01dc00580eb239a097c060934883ff3dfc93f918e80ef479403b4069830200142d585630ac215748fa83ed07be01a49ef8869078e002c0a38287054e0ac4075935503fe4732110c035006e39f20ffc2410b56158442882c50466110473081ff11024aec0f390ff0dfa3fa44508fe483ff3b747ed8f751d1e44bc7c34069830248fc9b1808d02fa16ac2ae91f5031a0f041cb92a9266a049c1c99105237e01cc29b90db05ea08bc72293072582014c11c81e70df601a40ff8221110208f435e82c51c2a08dc215901a80d31bec9609307259a16d44378fc51c2a1af401c806880a74b04029927f1ce238b47ba8e8f1f323da496688fb10e60574373423ba4124b047d1823903ce1be437d87030d7a405c6d082091f5908e60b0815b279108de25884b51cb108be2e081810b5644142ae91f50ba223dc110ce4500a63fcc23e92c1110208847ff8fe920361134453422188ae088426692070bb5088622b82c70c62017c3be83d284234bd47144053a4fe39c47ed8b92800b1674002400da2be416c0ac8e5c801707640eb814727bd00162d081810b3200141eb9363001a00fc0a3814500160fbc07a8d6122d6049c04691d1128200c421c90768017166401f800b00a500fe1eb936303b2312495483c123a2358432b8c2680170f5c0a292db00160f048e882b507f619445d4400ba59a4aa40eb8127266a11c423e84a10546002c01a80391d561a34760400b835a3ebc722800b03ce3f3421186bd0eee00fc7228262835b115c22c84532031002e37c87550df61af400583ea80a70f5c029807787da11c48b5812704f24d22029c3d707f60f0495481d7266a128425185ba807f1a047b8400d800a16841eb93630d3616640c0800d007e0fbc12e8d61044240f48e8827906020ab47c19077080e10f4883403f801a00141eb83830b3216840c085231ada08441fd83c1259a00fc96d931b25f2419c27b851302a23ebc44a8053244a41cc35786bf0e923dcc7ad8f85035a3d9a029cfaf03ce1bdc37e86e30e9207ac02991271f7204fc77c8ee9035a3c1a01fc005001a08442cc85a1007e01da108c3ed04be3584401822080ef0f5c0c08d6d0706148c1fd82a307824b347d7800310ee4894839805f0d5e1df4371874900ee0844117847d091d08be6b68236842337547b281ad1ee1000e15181e70dee1b8c00181eb08ae3ee409f82fe83d7079c37d81eb0d79000e01a8033000604ec6bd41eb808e0114771868d1dd5033e4798e80818701dc98182c90f823b5203bcecf0f8239fa029c053002211547fc8f0d1272404201fc00d000a))) (q (q (ReplayFast.packedGroup 6 0xbee4c48ab085c729740868a88859737847b842c7834e3742160c87520c90af648b851a856b0ed452142b38cae41b2156c2ad06ba0d6c6cb8ec9034e3b3a156c2ad06be373c7a981a71e4906d60da9390855b3b546ce81a71d950a9e33c867514b10a961dc83bb140d00ee318803a81a701e403d838081a3034c37880d0854339d4520429f95be31da0d4c29f0d9606a40d98e6e853f3d8474f81a51e510a365058a19021a2822144d0ef25990a1653d827794b604345244263943a45541e883cf148d090e52a8aaf021a299a11ed10f032200c20f5c2cd059207aa061d2db25f247d409a8079018508be1178ef71dfa0d7c7de423b9d6e37b40d88f7a8473139401f919b0a89002e970800a846f4a3459e423587962cba116c0f50459030606087dc84634a7c0d1422f9dee0d741ad8ee4845b0a849cd41fb83f6509a10dd0d1200908567dd8eed1df508461f683f70bc907fe0ff8161235d07fe7ba815d1d1d07c62728545007e151c496851683d70b2c70e41938be22daa06ccff11e5e06bc6f240cf87be4052062c0e521fd030e27685450a8e1a1c3e740c189ca15e2035c4b52161003e1ef9218801b373474c81b11ea100162a288f10a8d000e733800c80030604002931509f213b434c81ed247a0004812818b0bee17f497c800f000601ac2b0856303fe03042f2923b07be4d8c10a87cc818307b40c080050d324c5491e8001204a17dc2fe84f903164be4007800326aa4c040ec87cd07be1a72035c5ab00bb151c9f385448007001434c8181262a07b491e8001204a17dc2fe84f903164be4007818f09e601340a281c903961f340f880030ac2168c91893bd1282017491d80ff10cd01760c090250bfa1a6498a81ed247a17dc27c818b25f2003c23a88bf08e20ac4143818103164be40be805d04720164961806b1d12381c0628e8680d705747ba405d8302062c97c92091c8a05f42b58523047639147c48a691e8643343d382110b21003e1e3933b0bc9000e0028181000201343e6818b09f24be4812923d03da4c542d593210bca18941e3821524750006002818109f213b42cc80030a8e1514343800125f204d403c87ce80030604291800509f24c540f685990b3a000c27685470d0e15149af800f000201ac02e83e7243901760f685990b3a00040018181000a4c5427c854526be148c27685470d0e003c91e805d231e0eac2ea871280d70604002923d0a4618ec44e805d07ea248202ecd851ada22745c584511196094c02e81e7018222ca02ec25311963634a1483751ef61ddc131400f8d324d540e981d90ae64be4915933507b20f9c1f2807301aa0a1c11e9227001e18bc116400f9c2e06b4151920903d6108c821877280070004002818103da4c5434c804d028e4b6c00190290f8e17dc30185fd08f211ec99d800f2531000e0028181028a00042cc859d03da4c5427c86990ae607240e588bf00060bdc6aa805d26be25fc50286870c5e0a7c92f405d83da01340c0814503964c5445f8d551282119c0268181028a07b40e59315117e35544a084390d3a3dba001c1c903da16740c08005262a166400081cb117e4b6c0a2923d0c76232c00183f511d9000e96d8d8901b2379c1fd8d8524ba0e0412f82e511ce0904559890d051a115c31884b52211000600281810b32167491e81ed262a13e427683ef07da0f7c1e38287000207540ec803f0a8e151497c93550d0e4d7c0f68d6d05460604291805d058a000c1f981ad1f3a01ac14281e721fe0304778406b9b1a0a8c1ba871f05f200ec768871b1d0244bc7af4003858a36346b682a31f5e06b400192250d5e4b9c37180ce80bb36340f68d6d0546148c2499227035a000c91286af0dc6033c06192e6800306040a38005247a0f1c1ef83ef03da4c5427c800104ea017481481d70bfa46d443d82e7046a4dd202ec1c925c20b948e48659001648ac03a8073210e00bc21393fa800307b40c08147000a48f41e383df26c60fbc000902903ae17dc301847908f621ec15e800f842a00c2000d2db000a06040f683df247a0f1c14383ed07de16642ce931509f21a642b585230ae6072402e862f230208c40078d81140a01ac00081931f02414c39240019c8a0a8c14381e70dee1bec3d0800100f60904213802f0c2e3e7c71d82c10d7a22442c881b11d45000611e80008327391415182871e8629a483886bb0e72064c03d8427005e185c7cf82370e3609dc7af4193847a086a035c005032606040a3936309da16fc650400f839203fc72292db054606040a2936326be2304904800f1baa00ec035824105820c8471288991ea501ae01d807d088a489c16086311f9a0bea007c1c91c8a4b6c1518181028a090c12082890582079c117806b0dee003c366933725d23eca144d2091c8a0a8c1908fcd046e1aec38d8f5f0e7209de324837a8487482407f8e4505464d8c03e84450872489c10d8f6f03e208ba118c2a7056e181202ec3ef03da16740e48e45000a15cc0c983ed0b324b6c1518181028a051c1ef9363247a0f1c143931509f213b434c85c10d0e40ec2a18f6f26be10ec0f8827700ba03fc6c6807d048208c4106822f06423f3412186b91d0e3d147b6870324f908be6c682c103ce08bc7f08fdf08a23f9a121ce4505460c8411b871b1e9a3d043248242846f3f34927405d9c8a0a8c14382b1056e) (ReplayFast.packedGroup 6 0x4c142c380bd09da030c2a3868708ee198484787df2046175453a8a53035a1cec5b240bd8016448408d8587064a4be4054c0bd2346198484787df0152408c5a543258236132405e431b94be043452640bda522310c054c7e50f064f042c78a7c8017002c05480bd093e234a05ec0a9001602f424f9318817b002c054866f0b0e127c05e913925221f7c81192e3066e130c146c5d5054102f624f828c8153002c2c380a91bbe234a054c00b0b0e02a450189d113d2267494887e70fca1dbc3d580bd09da26c498c83710d161fe426488d1032e1a1c2a389df229212fc45584ff1d5902f650192910fca1eac34889e9104220944f885d90cee135c2a88379064a357c9098d248153161c005902b0c3a02f43fc913925221f9c3ef876f0ee21ec481192e3097a0a342ea82a10d0e25fc9788429097e11ac1b38487097245940548287052221b41e38d4c854306b44d5428da1f209b62c792f0817b463405e85870992065c0cc896325221f7c81192e3129a11cc0dd42638baa26aa0ddc5d512bd02f64b192910fca1eac4ad894f12b2527c4a8400b8b0e002c136849f1746202433084b10302407c0dd828d054236346f381e5021a0ecc05e83cf116e2f4c5f58b8b113a232c11d826308fe13fc37393d2854319d49aa874703ae0bdc0be88050ce22f0c39d8c16851b407c1d383c523d2469c3ef81e5021a2f845e98c0115aa11ac34b426d8b0e002c00084b08353000452a8aad152229dc52082a104d9002e2c3856b001606a43fc80010146148c2e18c4b051a0c6c2c987a10dee0cd456291a918290cd611d94291196131c0f3431b9896407c1d383c5252e1f9c234876f214a1754587428da3521d1a0ddc3e507be10bc72b41a98016024424f91548123291454a8a591562031c1dc8121061e182440e403b89fa08ea005c5870ad60cd429184ed00161fe4000901f03520f64048817d04c61d1c01d81bb051a0ba62ea8c0283770ba40dd828d879a1f620ddc1bb076613c20ddd297119608ec3f4828d0dea039c07181ba85d30e9c1f683ef252e0a8c6b687df204606b4146d2970fd21bd43f3876f051a0b2c05390a50dfe06ea165c5d517a10a362ea8ad284c70c041e2834d22e60ff20d4c58723521d1c036803b070201b401d8ab3203e0eec8fb87e70fbe1dbc38b9023035a01b401d8ab30cde06a20d6cd210fb106a62de820105262c74852823481231a642be842b0bee17f41ef81a880db0f9c1ef8d850c62242411d400b866a161c1538263076a2624005806d0ae646a41469335077647dc3f387df0ede1ebc81190a1079213346c68523035a15ac1f683ef054635b404891c10635024641682cb0b221e943d086bd0dee079c83a406d8cde13b46eb806d012215f421584c326aa0d3413a83010bfa0f940fe82e880172624153858709da4a443ef902321420f24215800b07520f1c99a84cc80174bec180848f0016024c0cd8111007e4b72247d35524560b940399162885701b4048857d26aa0c042fe91c8876b098c19a8587234613240be84230856295c5218a9314f2285c1b88121076a029c39692f68857065c0cc8473084610aa239c6872836391c951442ba3464a443f287290fce1dbc205c4a30597175453a90a51425098e1538263054e161c19a84ed0992127c1658a57148628bc1b8830f07a242dc23b87f30d0e4a72165c587032e0a9c27681ad25221f9c3f287df0ede1ec4394902321420f2455d8a210772102c99a8d8d091e1a1c2a384a3214a12fc1b385d91052452415182cb26261a02205c3c1117e11cc11d433583020cd4162822d1886102c2c7892f021a292a05cc0bb272e01cc05c440b9886262494887e50e52163c251422d8b0e468c2648423266a102c116929088470f548d183c1117e10aa19ac6750846098e4c482630669108e2c384c90846127e1df8317102241bc12f83e510c645a496385f922a1108e33a849321422aec51084230a2a4cd4205908f0fce1f9438b8783093e0f44a548a088a2b19d485083c923a2194496e44938fe61fc43c186b32522124a048c09100d9133611d88ed0c620fd46c2448f8e2e175451f8a1314ea52a4515406d8f8e36b41f7806c8817285c54d8a431526148453c422d8fca1e0c3f3876f091e133451c8a7d0ffe29fa01dcde71baa0fbc01d41a98f8e102c1168631035113f63188d8480db18c4036426d861e04841dc826c89e30eec56544cd8b1e429453844c99ff60f7c81b44bda15e4b8a063ca4506e2296205cd355017202ec1728027018d11ce25f84a308e512c652a84afa1e60792254c58f150d128e5258a39291a29f224fca1b144e1ffc512449394862a6c3ff8a92891f283c2c78a0c891b29ec25f8a88890b4e9c943447b8c52427c85b911088e72a1c25f8a7888cf187431389da88cb048440e445b8aba116a21cc3ad2689004e0aa801288570f049a843f389da0fca211c66117391046162879e880f4b7c0eb413d82b204f2202c44b2195100e1dc907a87fb4a4c46c43f3880e3afa01ec61100790fae1e08df687a7213c35743cb87d20e721d5c0fd08ca06821cfc1c323550e5e0a38180872b056c8674393856242fa1c3c10102950e06874867d21ed0dd61a283fa86af008c031812e85c70b8c5254321801a379c3f682cf1c1e06c46b8419f833e48a483e42ff855e42fa17ed1ef24d9)) (q (ReplayFast.packedGroup 6 0x28a2020ca4f07a2289a005c041001615fc05283a513e9029602080b9001615fc00081810cde446c08d80a5199631cc66b8c0708da043462683d710fe468c8b4917119a22d9c1328b1107a2184c3da40a58afe046406380a518ea09ce5e9810d182d031e3428ccc814b198484887e90dea1f7c82287950fca1eac3f3876f0c6a03041d9817f10e21f6c0de81b909c613841388273014a18fc20481e70dee1aac4a1858d11fd03061ee8c4e80830304005857f0082280c1bc84e522721a6c14080c70cda197c34389fa850321fc4fd4041818202e4005857f00020604337877509ca446c0958119053e2c640c0800100820f642ea82a10d0e150c21d830324ee391c14080c907090aae086832e8083064c155804118160cbe2c68be280830434020917d16290aae2818c5085432bec66a411988b60002060c1190172002c2bf80c1139627e4330908f0fbe408c97189eb09ca17544d4905913e61cec343887f1306150ca0d80c723164ce40c88e468183046405c800b0822198484787df20460aac063832f0baa0a8434380c109550cbe330908f0fca1ca41eb91d1065e11bc2c6839113a10cbe3308991134625b41b8830f076e0cba1c8c661211e1f9439487e70f621dbc30489df133a26c44bc84bf06ce0dc4187889f067f0e4424342ab89ca19bc28e82ab25e216342ea89fd0d0e45d489685f5067d0aae155842a893f12f44e842a1854227f2208c00b0afe27ac08cc119001602e4000857f0302116c708849f0cc2423c3ef904520461f9c3d887710ede123c1d990a50baa12bc208855316464b8a257d17d1609127e5a98c92891f198484787e70f621dc43b78bbf188a10bc610873b08222cd222dc66f07ae45a42fc85b6885f198484787df20462efc0d68c448233002c05c80010cde060488d811b0cc2423c3f486f5023210ac21783b302fe06f40dc803301be116c2c685ec88b7198484787df208a1e543f287ab11d2316c5eb846f0cf21e042b7840904e209cc27184e128b2079a217cc1b0b1a3032215c87f0e810466330908f0fd21bd43ef90450f2a1f943d587e70ee21dbc000866f2236046c27b846d055618d42ea8119076605fc43887db037a06e431f84e309c209bc1388273014a10240f386f70df21b343558755017e122c482810d11510466330908f0fbe408c3f3876f000219bc88d812b09ca1dd43d186870a8610f421d842b0b1a4b8c5dd83c907a22cbc316830328360464018442b9852429426e423187ae36ec1df819104610aae236860907ae468c6dd916902fa099440b84030c720aaa201c46d0c121a448478925233a1f9a1d2c7fb140102e605c800b0afe2a8405c8aaf033f163454240b9801602e42bf932c8173002c2bf80b9033b2a8c55880c38b1a2a1a05cc00b0afe02e40618aa5069215fc5528661211e1f7c81192e307921f9c3b78a73033a067c85280c723a22842061c57f152e2a943308677211e1f943ef8729204642841e480c306932d2453140c38cc2067c51e83b914a20c3c21540b9801615fc05c80c30b1a29b42c6819d06771634171419d8cea198484787df204642841e4857f033e031c19d827f227e0e941f78349033a024c1c285d515050d26085811108b50cee3308a230e76292a063c6510cae030488d40c38172447c53d80c702fa422c20180c3033e40f4322830d1432137c1d2834904fe28c2063c46d10b6217c330908f0fbe41143ca87e70ee21dbc29184f7124a191c27184e1018629ac1d986c30fb628c4135827104e6286400c86ad0d560c043d386cf0ea61654245920f017d030e330908f0fca1ca4061819f148a0ee452280c7065d030e1f283df0baa2aac43f8a89148a031c25f83b91fd902e688f8661211e1f9c3f287df0e2e1ca43ca9023017219d42c590a114e20f242178925018605f40cf903d1476283c19d94a9144e09fc1d28a4f061a10aa217c58b0cc2423c3f287290c8e10bc53083cd149d10be1e48661033e28ec1dc8a4f08570dc4197c715065d02e63ca8661153a29ec26d913b124a29ac0be8403033e40f45228a19014e52a451890c70172296406383ed19c222e2201c17d0c120f941f383df07aa28c452c842b148a031c1dc830f08063daa215d3a7090a28640dac2f303690ff605e8ab0833f1dd41df819f10310ed653b8c9914810de64fb858b13dd030e5388a6110e22a5a05ecaa30b162a6a005c587017a002c4b087f911a5002e05e858700160de43fc9318801702f4005858706f248f41da80c3203e0a3689c92910fbe408c14643b5a47a046c89c92910fca1e0c87c93c10753269408689b686f3002c98280bd0b0e0de427685470d0e06ea1bcc11b12c6256c4ac93a9252102f60058587017a0de455787f917450de62c383250ff200040c0901f10120d3619a84af17a62f0c6008be122a616b431187e7275a46a456a433597d643cc618432582362ab45488a770cc2454c3f2878327822a640618a5504861cec3f040bd8b0e02f419287f90002028c80f85d5180a1e8c0558cac864b02f400593050b0e0c9427685470d0e1c72192c0bd156202f4005811b05d329ec54e8a952752454a05ec00b260a161c05e87f90002060480f84ed0a8e19cc19282e9021a1f62192d30502364a443ef87e920461bd485083c903aa05f42ea81ad17a21e8c1d981bd014e45f456940bd8016) (q (ReplayFast.packedGroup 6 0x1fe41c1858703760792054c0e30076161c006800b081a02a46fe826907920f6c1d3880108f61fcc3f887830d6647a44f788e513cd02a600689630016003401d80e30706161c20680a923621f9c3b781e50502272445589d481c7002c01d935f0b0e003420689e913a2038c4f8897f0d0e2342071c6631406512447240a98c12183c4e6403b801a002c206803b01c615fc92380a18b1a4bc2036c10d134101a61e6905e8077002c289857f001a103401d89eb01c6021420680e30a460e0c88f932d1b760f5c826806d00d202841f683ef0fce0a8c3b780a9139627d40c488ab0e9e1bca054cdbb209a02843ef87e70ede19d42c6856d13b6408c85089c5101a203c4d1899109020f441b888b90dce34d201dc00b001a02a40be85130afe10341eb803b13d6038c036808584fa27da036c0e3223e02144e589f5132e4a0c03687e6810b16344ed86610cea40ac30e908f11be271440689a313221f9c3f281370baa11b449284030e760dc4187876f0e620dac32184e309c207d42448249010a1ac2071ca0114062744330908f023e277a054c57f001a4cb2050d1a7236100ee1df803a80db0da44eb402f80e20332006c00b001a161c03680a1030200049af8545028e00bc80f88090baa0a82017c195213200bc2fb8de8814301b45588989001a002c9af806d0b0e2ac42548a9b140a178c261847680db00342c3800b00da02840c080a90002407c206866101c61f9c3ef9023069a1dbc0d682cb115604762ea8bde81c7423c8f490910766305a054c40d18962e8c94887e70ede22ac23440a180da002c006935f0b0e10340508a0520ee130c8aa824325221f9c3ef876f204609dc0d688ab14950286005800d081a02a433080e30fce1f943b787830142163c2ff88ab14e1038e847909114ed02a653d8a95153a110c8a9406d801a161c3fc800d0b0e01b42b884c8814329f44728a7e80db02a4005800d26be161c4bf86870a8a178c05084c9032e411c8a48071074a48ac33081a9211e01b43f387e523a21dbc394840a8153002c0068587014202a415383910cc206a4847861d092608b43f2909f16362aec3c187290ffe523452740a9a6be1034264816b01221c74337831709860e42050d35f02364c141ee854505d2046c2c380a906490036005857f0a26003408e80a10afe2c6407182ab0a65038e14f8001081a314466b8c0b02fe182c0718b15030e41143dc84f50325061e66b840d0ed61042071c17f158a37ac135867b0ed502860c084f7081a028407191a90001038e8d380e30cc2031c84687e70ede061c0868bcf15a242945ee4187891e304a071d1a70b1a038c0868bc90cc242343f3876f0b1a37ac34f40e3981a198484687e70ede37ac56d40a1830e02846668c6f0cc2423c3f3876f06f10286000866101420ecc627819d214e423a050c3c50a4647a43f387df0ede1e54822819d02fe0e2c05084f520d102868f487df0f2a41143f387710ede232c307846d0c6a12048ef88710fb6027c07180a109c613841378271113a1b142ad87890f161b343d086ab0eaa02fc2ca848b128506766278c1b115630a20c3d1a702321a8c3f3876f030e33341bc8c6e830f04648d386a30fce1dbc0c3817f234e046435187e70ede061c3ef9045033a2f5c4958aee833b04648d386a30fce1dbc6f58481162612fc57b418795ce37ac60d411d85f604741d98a6b0676298a08ec40d23d21f9c3b782a506760d2205cca61021a293a006c00b0a22144c2bf800d017200040c08317274e45c41e18355031a06440e58213047200c205cc0b9023a061c0ce83b9148229145198abb103d04760ce8187054e02e4206811d0fce1f7c3b79023054a0ad453b8a4114aa28b4332873a856b061c1e0926921420f24052858d207a22fc1b9914d1446185c3d98320854b29ec552843b0901061e1e08423218d047694b83b481730c5c8b883c307ca41ba006c00b0afe13dc206800d000202e408e82b5142d047600082a4817300040c380b9023a08ee0618aa2823b148c00091a723d21f9c3f2876f0f621eac11d861d074629444248a73108e28f41b8830f0d16233c2ec85d7103a047435f43a3a3d21f9c3b780010b1a28346f58a6c847729dc50a8deb154102e60008187223e0ff48d391e90fce1dbc05c8a9714e237ac50740b98002469c8f487e70fca1dbc3d5858b14a229cc5088a3d061e1a2c05386610a4a17ac244400d8016144c2bf800d08560efc1eb803b831a107411e400d862e13dc006887f00760e9c05c83a316fe468c48983e516c645a46f3847704ca029451083bb0cc2100c50a403b8856148c99a8317077e468c48088cb1b120d3c01d8d6d1b0a214c11d400d862e00341d383a316fe468c1f28de7017202f405283bb0b16283a05cc0b915610036206842b077e468c1d28187266a204469c83f507ca00346c28de710fa0b245114187955e29ec5588a19154a061c94b80a7214e477a21dc48d155d08ee11d889d001a09143de402f805200bc23c87d687bb04cc09a802d07b910ae1df84850f8d10464558c9c87bb01e4213416b996231d48a987e50f061ca44728cc30a8a411c0b58a55074a52345da43a5877e2dfa1c8d35f077e0c5c8d187590d120d548378d3907ca46b42e743799156324a140c58f12ad08f6963823c82330eec5cd40b987762862052ca5107a2) (ReplayFast.packedGroup 6 0x2a0c2c01b030908f600d823c8723006c1d54231803608c215ec01b05790e3600d893c8717006c9a9437980364a821b4c01b11c10d8e00d890a86af006c8244355803640da1a6c01b0f990d2600d8c468677006c1cd432f8036105a192c01b203d0bd600d82f4863b006ca52430b80363dba181c01b1e9d08b600d8ea083b7006c71f41b5803637ea0d0c01b1b51047600d8a8e8167006c0d0407d803617ba033c01b1ad1019600d8b4080c7006c181406180362502028c01b127d013e00d87ba809b006c3f1404b8036249a018c01b1235008e00d89168043006c018401d80fa006e00d801d00c6018403280670302008a00dc051009a151400d884100420144025859900ed006e0f6804b009a074c9b1801d045a0d5c028800100c60184032806707ae006c276854d0cae0f941ef906e804301840338021023a013a010c02100c60194030806710962182027c06300ca018403380210047465c4304021804216a49b14021809e007403080230042019c05983d70346028c08ed31509a502ce031806500c2019c0278861107a215484483c910b21e1c421858309a5013e1f480630046013c09681da809f012c02681d3036a20fc00e80b3078a21641d983e507ce167402740b383b60f7c011801d00c2008405981b50096013480a86ef03a6007441f882b075e01440268545023a21120dac01d00c6018401180210096013403281d310aa0f5441981db025a4e9c1df80b310560c2c0da41db87be00743e3922d09364c02027c04f00960134293401d8ffa00740f69362803b076c0be801d104d076e81083d703b500761eb83d91016067c00e8806845b1574116419b8cda461a08ac115063a066a190ce3103a90c5600089ac85fb19bc6d4865e85f710948ee42c99bea376c1648dd085d311fc3534131821204c40a542d18c964cc209fd103027d0b2e22a9258856b0d1496642aba4f64832153c33d0cbd0a961af815524210a8e000819e852b000450041318a7a14dc09841bf822206fc8bf4293a4ee391a141c96912f109de13382f305a109c67d388cc833b09640ce426f85fa1f02134d0c722ce0c041ea90b9208108e630891330e320a52116c04d2239084e23786110d2e1f7c47741f789da412481441f58cc219d4a1a41bb94e206044e441ad801616aa0d4c9ab0156278a0cfc97d131604344bd419d9a7233920c4c189155d065e30f879c831b09ec5b641899532162c550418782360e920c2c5990015060e05e898b215a270a05ec069133e0f3c4bd403b8dae02f436b887d007505ee0be843882d71a4c616406d80da26ca0a7c0ab135904ae0498fd0823f268c27d89b4823b14a42ee40bd90fa2a02005c59d001502760a2812b06fe05ea006c40d0901002e0058581001a02f44fb858113f2491c2c089f90d3627d433a92910fbe408c850895d023a09fc8c589eb0baa02744f9411d80d226a205ec0bd001a002c2c280a12631030e1d489e8817b003405e827d140502f634d800d001616042c280bd0cce030c4f5932d0b1a276c4d1946900d2175413f918b13b20276343941b0c5a246c935809d08e5030e05e84d90cce0e0c34a8821104a259450083d7211e1f943ef87290f2a4aac4f889b10cf20c544ef93bb0baa05f44fe8dbb209a4c6c1419329133a051c1b888b5061e0cc42d78363020a01fc0c240bd93d202a62c689d28123292c1878a38801b002c2c0800d01222a8c05e8b1881230034048800b0b0a02a4281858d18fe02ac19740a9801a024400580bd01850036048800d001616042c2811d0cc2047c054814f000219bc06392e3079217540b581870dda10ba0b5cb23177e42dc59a414f986e2a32054c661015202f43f28aa1151a1ca49718a51014a52348d18a3c823f1fc435980a92522031a08ec00b0b0a16040068091029e047c08e858d0d42309208ec58d02d600043378183046a0f6408e81878d0e06243168601189242e40a2914f060504760d6811c830742dc5dd83b3071905ae2c68a5d14fa02ac525414f817a053c3f886b32522067a0a7c14f033d02f605e8000829f163494887e50e52038c8d184a2823f1fc435992910cc247a477783b32646053c5714119945a42dc52a40e3949642dc51140a9a11e0f82048c0910016161400685c319ae2ac405480008123002c2c2800d0b0202446558ccd154a00045f38c4501530efc07183d7188d02460058585001a02a40008091155d02a633080a90fbe1e5408c8aaf1962326c9dd93731745046633080a90fbe41143ca87e70e2e047c0b5818702d61a1c337915508d24eeca04817d03122cf40a7811903062b9a0c4c68707b2506c0eb81d501920e5c4a38e470a85060e14982010305061e3438a95186632041d9817f071611bc30f8bed0792238c2b7938b15fa135430c83c50602472c17b85470a864cbc0459305072e10f40fb416b8d0e19bc18b83bf0eb2330462384d502fa0f5c2b7846f1511047e071811f08d250243ec411f8baa32b2071c71d017b36ec0c681911c7d02a6777908f23422c4c0a78bb4801b002c0c085810b0a00340548181017902a6054866115422a3454b908f0fca1e0c47287ff081a46dc51e40a98b1a00ee2c58a7e801b060436b400b801a002c206803b01524c6489c88d325221f9c3ef876f2046127c45592f08153002c01d935f0b0e0034054897f0d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc12a8457006e34ac12e801d20c203d46768ce3008600cc92c8081017a0e1c355403784aa00dc05e9233259e344467f81530dbe224a028c3f51a7e16b41128d4f08c60144098825504ba34cc695823d23224b3c0e281c319fe351c676832b059e190211ec0370b5a016405e822b0ecd08961fa81a98d1a34fa0aec46101fa20ba0a8c45102a1054e2d8832b041105462d784ff082904c612c8050817b14ec6a5804900aa0164226876880b7039c0728d4d1a6e09641b140598b5e16b4291853b1a961134219405580aa34740aa8d0b02b633fc08481611a7e058c6a7805b02a2336c2d785ad259e04c4918852309ee14346a592d51a91015602d80590b5e01540df8d0b02a6055c67f8d3f24c602f427b87090eba06a202ac05500b616bc68883f71a7e05940ae81571a9e33fc68591ab259e070c291853b19da352c25b82aa83f7143c00e41a982b210546a7850d1a9102f62d8872b0f5a0c8c1048d2a80d30e5405e81fb0b1a01a44b989a9021a26ec13c83c10baa05044f983d7205a185c1ce92c9047901a605e8395050206a40fd858d135211ac30f810d13761984305908f28d21f9c3f280690ede1ec439491a3090e18cc4cb8291051e47620fdc281072a02f40d4846b0c3e182c4fc89b10cc242442c485d50fce1f944f889fd0ede1dc43d88729090236e4319840d013e0bc40fd89790bc20a44147819f23b24a8c4ce84290cde12e499685e90b6d07ee1da93190782200a0d4ca030b1a27da05ec0bd140606a489c40bd872a0a04305822504fa0a3405e87f10d66454c8d48993250a26dc8278140817b0a3433a861f08fa4b8c2c7814106d60cec1e480a903da002c0d680bd204a062c1a6932104ea0c042fb85fd03f60b9a146c28d0b1e06a487c428d89da0a343f886b322a6409c2ea896f13c60edc4c386870eb2264a146d2e307920504181828d0fce454c4c39026851b050497183c9060602f4305861f0f6218cc178814125c60f2418180a903da002c1469277069909f619f83a9044a0e5430f83a304fa06a41464263821a098a13ec6990a4619bc19184f70d0e130c43f827d066e00f44b443a3874608921d4d1a9067f089427c83a2844b0e5414083a913d20ed461191990fca1ca43f3876f0c16187c319866108d625e42f0819f136208944ce932906e20c3c19f42258cc2468c4e18ac5062609ac1128c3e876b1984305908f07571f9c3b783510ea10ea60a084f7247a4c621d1c3950b1e27ac2ac90f9032a05021cac9dd0502182c4ef861d13464bc43358c23033e18cc1ea827f0baa0bc44ec8385028248f48c580c908e627aa140c4bf0502277a1c4c39b03150a0625f828113aa02a425d81ad03da0502140c4bf0b16275c140923d25e10dae92a909e827f1154296813e867743e44f8430da63a0cea185d02d0479066e0f892db03350bee2cf800a832f1a542378196803300649844269878209a2113c2270e2222120c3c36d030d0bbe00089f484fb26344dc82fb136d07de0fb819f0146287a0fbcb3b167207dc598855d143e07b4005827d166a0bbc34387d883ef2cf459c86090cc242343ef902303ee4b8a177c4ed204a067c1ab800083ef07dc59a827d967a163459741f7967a287c0fb80a3017907de59e8a1f0cc64c542768b2d017a182c000819321221f9c3b785d50f461a1c393823503ee0c2c25f8751087a10349b2416b946a04345194067815e019a0a7cc6102d62cfc0a791a30d6d05ae62e8c5f0cc2053c8d48ae917960f4491c83bb138d053e5378001138d047e0a789e1195605ac5a78be907a232a433085e7023e1fc457c86b31ddd05ae4f08a8d234600020a7c16b1955047e10f89e100022a32054c0a90a9e047c0a78a01140609f4331931513f2423c3f287df0f561e544ef93bb13624cb40be868b07ae20644ce427d829e047c34d80a90aba280441088251406274430491530baa1f9c4fe876f0f621a1c1a389df097e22ac1b3846b090e103c2ec80e10b46169c1cd8f99072a3b120a7c11f029e06a691e8140829f053c33a80a90cc6047c34d855d0a9e27d40d4868f06da17544f98687068e0e944cb868b135106a64fb89f505de1f520a7c27d0152136433a8663023e153c2c6814107ae268c4ed814f211e468c3f289910f561a2a0a7c19f00d242dc2ef94690fe20c3435991d1236625d208fc55d2632047c054806d25e24c542c687d2823f15746b9811f0aba4c6405491530fbe408c2c6814f08ce1a1c33a909f028202f482c941b07360d320a7c0a90352053c4df41a98fb215742ea81a88153157405489e885ef199433a9002815315740a083a9247a02a44f0422382da0d8a0a0c96307121f7c8118965074605042a7896512c60bdc4a583890fbe41143f287ab12a2348c4a991a30d16253a0a0c96502820a044ad414192ca25844b183890fbe408c97183c90cea0eac4af87e50e621a1c0a0819f12a246341cb894f265e0c3c1b8822306d604dc90b932c82830eac4af868712c6258417b894b07121f9c3d882f312ae4cb41b3897f028225521d5c5d512c10bde8c6869b12c60e243ef902312ca0f044a890b7033e0f5418082f7243e4d3a1d1c19f216e25421cdc59d0b4216640d64389a522258208ac3130711006e00d811485fb006c17e439780361c3a0d6c01b035907de00d81f6831b006c0c6400b8036) (ReplayFast.packedGroup 6 0x22602d80b71a9d01ae6a680071a163444083806b19da022401c406b9a2201ac03f808319c603ac00480b31a9101ae01b8d1d000e342c08380091a92011402a85b10b5e1ab437c806b19c603ac04580b3a6f23542035c1a720fd017e2d785ad02f1016e12c80371a3900e606e80091a92001c685804500aa16c42d786ad00721b94259813b00b302f46a540398b6216bc26040098b5e00240288d4f08a20544209841519fe11f427b8d510072353423f8ce300af437c005403980a2005e17d8d50801300242278d4d08a2353c2cb8d508013002468e87530dc61d6c38380071a16005c6a7805719fe05cc01c80d501ca039c02d806b1a6e35346998d1107220a9469f403980721d740038d0b008a015402f805904a634da02cc0071a16011402a875d0072017c12080171a9e015c67f81730eaa0d8c6a6805919da425406d4059802e353c02b8cff02e6002468e87570d921d4c3af80390166352c02c80f519c621e468880b7a68e3542059c5af0b5a03e202bc0390eba002468e80171a9e1d5437c87530dc61d7c0038d0b008a01542d885af0b5a040c355805700be03a41298ced1a6e020467180f5016e34fc1c880b31a9a117c6a580f9896610c205bc0071a16093412388151a5634cc16b8d4680af002468e875d0dc21d6c38380071a16015c07280df01ce34dc6718d4d02620e440918d3f064635440a9849b016e34aa074c0071a16011402a805f04a634dc0748d4705b634440d281e881d3001c685930d06ca036e69982d91a72093c695406b8b62015c07280df1a6e338c09388a3050e081c695401784fa002601c8453001213dc00b8d4f09fe33fc0b7922f25fa0444688401788a61d5c364875d0ea600e40038d0b008a01542d885af0b4a353400b80d501f203b4079805f1a6e33b4671824904a2092c96c80811a6634fc69582870d560ad40818cfe802f16946a6817708a61d4c3af8039000e342c02c80171a9501663ae875b000e342c02280550b5a117c161824100be03a469b91db016609746998d3f045634aa004c75d0dc21d4c01c80071a1601142d885af01b633fc081800924da1aac1918001024a344402c8ce301020704676405981b61d7437080071a1633fc00485af00721d4c02285b102061aac936832300021d543c581251a22517c23e849119da16bc02c8d4f0b4a353406e806a824b33fc0d5808919c6487c67640db8ea61b8c01c80071a16011402a85b10b5e05bc06d810102161aac6888089010633b467180ed243e071c09d81391a8e14c41ae83650a5a352c69f8d331a9e096c16140db81b6353c9388d5082230c8c3a986e30eb61c1c0038d0b008a01542d885af020e1aac044808319da338c954921f050e071c10581391a8e34ac1ae83451a7d042604181070d55036e3aa878b00b3001c68580550a5a156a003c0550b5e001c6a480db19fe04249678523024a352c9188d4f08a24b5c06d8cff0212044402c412580b2036c67f92cf0a4604240038d490b5a0ffc3b087551112044627b926681b701640df8d11000e352401c85b10b5e041406d81c319da010c04486ab0ea605446a7859b1aa1036e02c80071a9201542d6814d0a46036c3b0878b07fe352c29d8d4f08a207e206dc059037e344408280071a9200e42d885af0eaa05446a7853b1a96012422386ad08260224041847d19da223c6714059830a3542028c5991aa1001e00380378b423542003c0db1a22001c8d58cff006e34dc02a8d1d034a014437e90b480a3001c02c8d4d0b5e1d8c02891910a4614ec0928d4a81b7001c0df924900a1001e02c8d4d000e353c22a80371a6e03a406d81c50386351c67682cd096a171436a877d0c62132a06dc059000e06b205ec52322b1001e06d8d11000e02f206dc0591a9a00dc69b85af0222414491981c92462351c2918ced1a960b3409292791045001e01a80db1a3a118c0b680371a6e01646a680e900aa06940d480070112020c6768ce3239a09048678449111a352a0d4c10501b634740d2803500b2353402a85b10b5e440437b86ab009210d46a540db80b2353401b8d370b6216bc2d681bf038a070c6888d4719da080c16680430112352c2e292310d9e040408486ad006a33fa02cc0db1a9e01642d28d1c80b301648d58cff0262050202cc0db1a9e016405ed14319fd01660d48d4b009200dc69b80e501b6353c0b68055006a04c40f086f70ebe088c27b805902960dbc05e802d1a2231940418ce2844701540f086f90db21bdc3af816d0b5e16b48409257020234440a581c90a4633b425b84368353036c6a78fc91aa105a62d785ad08960f4a06dc27d08c200dc69b80550b6216bc0b4878f037e03ec1208d11035245fc8d58025020233fc01a868d1a7e243c6998459008e033467680db01121fba0d4c1bf1a22090401b8d370b6216b40e281c31a8e33b406d82cd1afa1b4438682291a66096c0d44037806e057469f82231a3a16943468d4e844700dc0ae8d3f044a4b3c67f813104b2353c1119233048209746888d2b25fe1b7c0a94225806e057469f8461044a03f40b6822323b6090412e8d33047a34aa0aec26102b909f62a7805084b3153c112c1dd00a104c60d881a519c634448518d5080a3002c6a8403780a200dc0d640bd8b6216bc0a581010d564e1a01bc0511a3a0fd469f8d4d08c605b407380550b62)) (q (ReplayFast.packedGroup 6 0x7c79e87bd080a148c21f8f3a803f101479d93890a0a110200bc019001e4054008802522823cbc00a8097004e36c47908d1923563b340aa91350a02034416282e105123c8c14780c4802b091c12682511e4e3c8c1548f2a80230064008802f0259004600c810f0202003c6d88f2101be46ac2bb8015001e00648fa850d23563b347908155008a004479c8db1006615742d18f3d094e113c23f82e914e616245384011a02a006400791f50a1a3ce40b98db10482007c79e84a708fe28dc1bb8010802b3b3479081551e7e14b49c18864801f003c06783e9001f005c1f88019002e003c96d833d06320054004d2db260a00249674015801e006400b92db0686011a007c01707e2010c0838053001e00540ac83ed273e00dc4838dc30dc61bdc0f383ef261d00461f6939e801f004400b83f100320fb49cf80350022005c1f880190086014c1f7930f0a020acc0b98107273e241c81c86eb06461c8c000812d00720b1416e82f9050e003a01cc02517fa261201bc01707de004400b83f10032010c022939f02ae041c02989070dd21b9436380350106069c37182cb1b1600dc027803306ba1404987829d027a11f483c8f94806f03c41a582a9259a4c3c1439311015a3e3c23e884c806b0934128804f0552140200bc019202a03b40b7803701b2015c1cf803500aa055c00092fd025a00ac27b80250b52169c1fc80cb0072005c9a78637200a40341ae813e80af33ac0d78d5280ab0c8c01b8011002e0b640ce403787ee4052008c03707ee00640088037073e015419183f9002f036401a8017035e4a9c802405180a23f1a02ac3f1006d014610a8f0906be3fd201bc0110032405402a8343273e00dc1ad8052806f00dc02a8019002240541a5804f06864e7c126833d06320c8c0288043260a015c004801502ca0dec39987350e161c0c0a191fb07de140414782c880af4b3c00c4051826e075201bc019002240541a1939f0696013c12683232356010c156803700ad004600c8059002205cc0b88047802a1a349cf401180324b6c02c8043020e01540239015000204d4096805b01aa03c40778d8b0a0209141f6939f02ae0ab409c88390dd21b8c00891e3002a1434028405b804a0004066405980324b6c00080ed02de4bf4015812d09ee16a42d383f107f20fdc0128039006a032c0ac9293239618ec806822f027d015e00c8df5034e3e1c1cf8f09035e40141a18ff502ae0d2c7d5824d0646041c1bd925b0e6501561638f5c80a33e3c0d38df8809f3d2c0d38dca8087367c0d38edc807338140d7900e806b00d46cf4037820e0d740ab9115120d00d60d78f04805b03b4891857b084100ae076816f103204b4012831f23c2032a00cc91f00320fc40158fb5035e364a00cce7b1b62046c04f81b700560fc448f40179b3e376c6d88df520723792004c53d23b9000e00380030012168c6ac40098d1a0fb46a04003800e002400180170a9e0fc40058ce8802f00242d18ce68007001c00483ef0006006400b802d162e168c6a1402d962e153c1f8800b1a89005e00b802d006e013a016c017006a144c005850f005900d66b18d450a1a365200bc0330a9e0fc4005930f1a4e351469e8d0f02c64cf41298459008a345c00b86ae8033001c00480030086006401c854f07e200d2027c46101f605bc0fd4019800e00e42a7836d03ba002c00c4039806e013c0b080df00661184287802d1a1a0954022803925f201440d38d14807316c4191866f06960f8c6978401041200e46ae402d82e604bc0da802d2779014606f8d0d1a2a005c0ef404f88c20fc466c8d2502e61434283812f026a192c016834b07c5010e3469305006f14342898d62806b1a3469240198d1a351200bc045006616c42d781088007340466e8461006600dc01a935f084e340c016804319fa014467d8391009e05746828cf519e6000c06f80190492093c00b4051889a012401985b10b5e16b4070825300a233d407d85a502ea0074682825f19ee0a3c10387010e061d7c35c85550865014612980490b4634140b1801902d233cc291946a8087168c3468d0480731c0c8a54035892a341a00cc0450a5e05a200bccf7068233e2004c007002e002401a8018806f341c28482fa806b03dc24c80bb05623eda00cc0091a02356c285938f1ab2009499f868d1a8100260048d01003203dc0b991f522fa430200ccd5b0936015a00bc007002e13dc004803501ee16c42d78038802f001c01b80f70b62010c6ad8499002e48ac6938d1702b60062021c5971ab2005c0054037806a03dc00385b10b5e153c0af80370073356c24d82ff214602ec1c9938f26aa34ec68982871a5a01fc67781050496010c55c403781ee16c424c922b002e002c68b8d27003304140d292570dba1c1400c8205050e0abc1588d3d1a62092c1034019806a16c42d7807f011600640218cf0802f12642308fb123e600a415b82b10f92109a004d24118c9001e02880170012352466d85ad00b6353c2318007006a0ccc67f81730a1a0d1c3438568800f353401b8d1d01ce00246a480071a1601542d7803919c6017c67f81030362078437b875f0dc63f2c02c92f280bf0224035403980d600e40048d4901d642cc6a8403980d635340038d0b19da022467f8103007202046718d5100b6353c6a680091a92001c685850909424d7c6a5853100bd) (ReplayFast.packedGroup 6 0x1e603c896a810717941ef91188083010452a402b8e524dfc015404194ce02ac548403f807e2a940418a7b00821984304908d0fce1dbc54488ab081a44b42fb85748083010452c408394b2420c020ca9522aa05043308609211a1f943d587290f065234522866f062e175455584c3153a4f040c39380807f1984304908d0fbe408c97187e50e521f9c38b876f028200fc02080a514a2468c2ea8a3d153e0ee4a46862d0056047c1348201210645d45088a73081a029c14582990c62120a020c0250cc2182484687df20464b8c04180e30b1e0102041c6610c1242343ef902325c60f241aa90bb033205043f287ab0d22468c041858f1496024451c868b0772149429680870afe343a041c1410f561ca43308a4f14760dc4345830f07725234198854f1516046c275857f231100fe3308609211a1f7c811808305c6163c01f80b88107298c6908a5080bb44f4004405b87f2006a025c49910d5009601f8ddf003e00fc121401f89da017400f80a90a7a00041ab804a803f017491e81ed007e4c5427686990016016c0d688d3031613cc1a685f70bfa026c9908001004a072c17e83250a82007a02ec1ed09da020c02d805d0359020e01f923d11a6000419181ed262a148c2a7855d066a2e8c404866704e619d484887e50fbe1eac811868f010607540ec911726aa0e6c73485e5223201ac1f78ea6810719d41e483d92872201201fc03f0bee012e1cd9024807f4c5402580830736169c01f854503e24d82025c38901064c54291839b09e6004c04491170b46012c1cd856b0116025462581950875025625f8469032a2a22045cf111f323b149018f1a80970e6c04184f3011202a481293150026168c1c491170ac6158404d85230116012c04a831b05c612fc75e8ec526aa048403b83f302d502560c7831d0001012e04d85fd073606540258095149612fc04e4095832a0e6c04b8663013a12fc54387870e7617541e48a23012a2a0a04ecebd1f323b1499a81b30782403204bc195073629f425f8ebd1e223b1499a80b504de0c3423883711ffd022e98a8083073613cc04480a90712158c2b0808b012e06545244097a62a020c1cd8013177219d40a786630c3a0a7c30485d507661aa484b828517a22c741e4834d012b018c93b408ba62a020c1cd801309e602241c491170a9e409404d810d01160dc404a8b770cde068426187d8812b0db40ca83a5146d022e0a78663021a19d434787d50d66423c53c81951831022627688db0a8a1b6c0d64087950e292c51c8a7d012218241b884648107021c1cd8082810f4c541cd942d00220e6c0c581cb204a17f40e481bf0bee0d34a168147262a13b400083570d0e48542a081ad2642007e04393051af23c5c25b9119041e007c10881fd228a3a9c0f58234810f085c3e44083a62a062c0df92491026411a040c66f054d01e601c896e80db4cb44f581ed015206b2029c9cb00d227d2008c8d30022014a035c35d02ae0b0202fc37f06fa007202dc00b20490166130893480af157488b40118022234a02ac1b51402014e03489d080a31ca4027d48d028101260008036808b0ca47d2832d1fe1006e13c8049100603cc13c9349009e0834401945f011a03cc13c81ed008a42ac00d83ca808b11d40229054809f200c07982792692517c04683e9258e45c48bb8651063e008420d937c80930fa41d0404783ca0622022d03f023a15c4279404380c60fea01dc58d12d900e62c190fb13d5008e337935b0c3219bc8b6802304f6063409482bc804718648b682bb057e086405780b100460cba01bc037132e26442c6899c806f26744c8899900d2263c98a858f132900d603489fe80670e0474d4019802e0062017c4df265100b60f284c4801f003c56b402b8cca4762013c55f013900960e48304803f16a43124019933e26bc1d88966802f005c1d989bc802f2b2c1dd8bc4802b0854028401180d201b2007c00f07660ebc588400f95c60eec62640098012487c00492a9001e0f14000400f80220024007800117124aa49aa8619266648b4929830106ea107a008d21f0011003e004921f038e073c4184009801e005479080190022000480a83431e5e05841a58f23049a36c406f832300120dec39b92d08013005480a80110002003c790801906863cbc1a58f23049a0cf46d880df0cde00cc00483df1e6d00260b08d1906ba3b3498292cf25a6002427b85231e763cfc024910c802b07b400840138aba07c2008c01107d2003c00c80110026005401691ab1e6e00ac00b8029012a47c493980871d2e3cf42d286db0a8a00ea00bd371002100561fc8010802703b400b8db1237200cc8d58ecd0b5201140ac8f3d1e561b9c16291f08023003c00c91ab1d9a36c4790901500220c8c1a583431e463cbc00a801f0a020a3c0098f3705be412a00fc2d91e25005e16c80cb004e44d200ac00f0032405400883431e5e0d2c79183231b6234648d58f27002e3cfc28381f31d9a0d7c1268f2101be055402285a31e7a0054224844f1e763ce429c9158802f3b34793835f049a36c479080df02aa011401980171e7a03c482e82c502861c2c35784450aae033482e8029003d005e0f9824d08aa005611384a5058a3c4c7954011801e36c479080df202a00640198011005200948a0812d02663cbc03c817309ee3cfc00a801723563b340aa804501a2))) (q (q (ReplayFast.packedGroup 6 0xe401880410aba07b400580610cc2234c000817f076647a433787e50fd2461c3d586f5023606f40dc80df0812079c37b87a106b21652020c02d0669003e033800d809e000e0018039001a02ac0078b13246a0a52006c003007202ac006800f8b1a00e2006cb13189e0104031800f21b20032031d1bb006101060518a00801b003c3f3876f03da00b4658839b007200c42ae8c09077a2da418082950cde0f14011800d18e9003e01890270081000e0018039001e02ac01c858d03da00b40188cb119862da42ae800b03e230240a281470cc2018c62791a30529018e1ec802d1962139401c8031062602b4109817d19a6075c34382d30a8603240318292801f162401c4003800610b401c4003805a000c03b8a908007000c01c802d0b1a32c2001c55d09ca18ac0f681ad0016004c0a28147011601f401886610aba18ac3088287007211bc337918722ae234c007811b081a000c352804c81170b1414380390ad60f5c057807d10320c5c1df82310ef204ac6638419010f09c4437407d800200c45008049135a0f4417b40618cea19e4604404d818200e2023c58d009d01060168cb1210631d201cc04d018e0e0c01c8047009a00e4020404d9bbe00e403380390d0501060c089f4807300945508041005a009408f80390062333433f804d160e1844030887f234627d45b18b5d07760f447a34061804a0bba026c041004a48d41774041804a031a01cc039004a2fea01ccbfb14aa0c5414d8066805b00b4019c14111a6280491e881a805b13dc0168041005a00c4333803314820ee48cf87e50e52523452a4033955e00c48d181190fe21acc777821f142900b6018866709ee00040c0806f005a48d41df83d71b760c5c99592c7073a01f41a4817d118e08fc1328673040200cc01c8ccd19a62c4c30888c9193500e6018803907762c1c55b8797166d00e601886670d22473c00387df0736408c8028fc3216e0d845ae84d90d8100ce0188c0901122c9c5b18611077608e484b839b292d00b603784f7018e2e8c2c68be109ee2e8c086802c806300c4665863d19ad00c60128aad030227fa00bcaf5002e2f040198094803f007c01c8011010e01841fc801f002a0f9c185902d0062022c05481ad083a13a40f180ae806300a496583e7258e16140188419095a17e4054804d073902be16885190eb204b2030c08713d5005600f806107360c040cf8309060e005401580a70306234c6b984e50c12474c01b832f0021005600f806107360c041fa83e7258e0c2c04391d1246a44c427486510cae430c96d90dd0a920052043c3e70606021a00fc3f5003d021e1f3902d07f2021a00fc39b003d021e8279415032a0b5413f81d11b56052a00ac0150089007e00f802b071a27aa022c9a71352162c4d8401f87ce0fe400f8045260a07540ec8c4925f2042c16a907d03450116054801f07f206b41c78045036a0154029858d010d011612e8d75008a00da019c03307622aca03cc1c900f102b61d893168157163455740778cda0e6c2ae91872356004a02eca9d0036013c2c182ec8037006c53d81410876013c304805d0fce1dbc4f6875106a2286202ec72f252e47e452283b31432087c535401b8036163c027401b953a013c2c68a970ab215d42fb8603003605040dd932100ba283c85491f880bb12fc304805d0f7e0d9c17882bf074e0eac351405d897e18243b686b30ea24a0c206805c8037013c0dd84bf0c12050400d87bf0eda1acc3a889ed25061034507805da2fa28ea00dc1bb009e163454b81410aea15fc27984e70c120d9c17880ab144e01742f0934b00ee283c530910b0782006c2d540ab828217dc02781bb097e18240558a3b015a0ecc1dd8a6107d6283a056c66f08d61a8c80687e70ede1d4424389ed081a027c50792af0a3d02ae02784bf028217dc304872f0fce1dbc3a8840d2259013e5448a87150a013c53f858b007d013e0278a7d150a0e6c055855d0335013e54384f7009d02ae0a08a87149602ac5c3892e81572a1c52580a587a2207a027ca4b14fa02943f287df0e52408c0558383151242dc497804f147102ae54280a50fbe408c5258a5d1a422a22052ca85106e29f203cc093217901be012818080cf0604015c02b067500d650186090cde00ac19d80a70cc2019c4bc8cb304d644cc3ef904513624c6408a84e50baa0cdc4fe84c313be00444fc81970b0a4a54003402b84da00d40158067a63240d4008402b84da28045018035014e00dc7d481130fca185c4d8802b2631008630c916d00ce008201ac06f00f200d401c89ce806b00d403cc0ab00de01e405380ad00f21844135858b028227d4052855902f600da056c0ab014e01bc291861d21ce01a44f58583134101e627b897500d201e2037cd730156029c037896f13ca187487389a480df0a0c05380ab0cce01bc89440aba632420c00840a7814e26cc03489be814f270c4da80a70b1e0cea053d3150b1a26ea042c963133627041eb80a713de0c0c04240a78b1e2772052c29b11a5027607b9321099e017a04dc62d23160f6c84e80c908e5025e32f92dd22ba16f204ac3d103ed00ae336802a812315fc2c2818103da022e2c3855d00150116022832680c3159c2b28060801b15740d6800b097600348ab408995b2022c567802501122b42045cad90b1e2b32044c58d1599021e4e2806913b5) (ReplayFast.packedGroup 6 0xfec01c8270802b13943438339119a02041fd4013800e015c00281bf035a0e6c96d866f260a455c23091ab0396059c2f980130b720d2c10e803307f5004e337800b868a16e2002c01b0056001c02b81ad0a8a1174012810b073600040058013025e0054a3a8023000900561eb88690041002e000802b035a15148ff907903b20f7c1f291370031001e015801b0736001c916801f123d001e003839b0302002c0e481cd0a4600041918041005221a400a8e690bca446410883ef073201ac753401581264aa40168379013a017c2b081ac8017010400080290016001c00a808d024e21a43cd8407005a009a00ac00b00020e6c00a922c80170e6c2f2800b00820e6c48f879b10d205f46bc85e5030200041f78083005a0f7c1f68ea701ae0b34203839900fe026412880bf0da21b4c39b872305f2007417291ed070a01ec12b84411be60d4c2d19076803b09440008323073600740fb8661015a0c4c0ff837a80530e6c01485a90b4603dc11085e4805307bc014839b123e179400d800100820604191852307de020c1f68ea701fe0e6403c806b1cd100a61cd80f3005248b400f801a805301d40398071239a03cc046801b0002010400388690f36101c1ef802787ca0de2003c39b00160f5c003821a804300641f3802d0041007e0008015805a00649d94011a046346c85b81f6800f006c003800b877e007a003c015004e07b4003804107924b1c185902d0052003400081810cde20648b49171005e17e40058031000219bc0c0855d012243742a2400b80520034000834f0cde07b40a49215028a06b4005936f0bca04bc1c58086800f0f24003801b001a00041a48180800f0fb400383bf0021001e003802b83da006a003c003005600d418b801b0002001a01ac00307920e74a58868700360604003402b879200541fd92c72261008e8d1801f8002003200ad1a300230034000801a801b000c00d8007801a00444f8802b000e0a6c4fc84db1b7606440be83bf07ae40b46b0801f00760e6c0f683fb248a19841bf892500aa0bd44e84011801a00ac00391a3033e0a6c01d80a5008a0036012800d006a00440509058802302a400d800d000e19d401a80a70c3a0e6c01d8609007a427c14187f1005a0054359801100464a040614035801a006c003802503da02a40d683bf07ae00bc00f907d061619541fd86032562017c268806900a616344e2400d800e00d40068019077e0d2449b402f87ae0e5a003c007001a00bc01b803b24421f7c8118043033e012485b80890086067c3108037005e00ec91087e70f6225dc02340498086067c3108037005e00ec91087e70f6225dc4bc804785e618cc25d804100d9010e01b802f007648843f387b112ee001c023839b13be187c2ea804313f9011e30e8037005e00ec4bb80070736010402385d513e616344ec4047a4421f9c3d88043808227ac99681ed015216ac25d854b013500ee0428a02805f00ec024802f008e010a024c00d000d00ee00380370086009400683b712e600ec0174047806e0edc1d38007001a0e6c4b8858b12e60e3400d4043800e0034042802e8083009400d806f247a00aa01fc39b0011003600683d70035003600d802d23a240f410f82790002003400a830b06e60fec401934904be48ac32e86570ca2087c34d841b012d00b61e2802c80730f64021402d8782001a00ec03f0059001e00d80010056001c0f68049074e0f1c05380030072067c13a830107b2004401280a9035a133c2688005028a0074119826311a100e605382c503061f0c3a187eb0fee000c9108a03256626ba003c039000e000405380490056007c0f68025000635cc91086090fbe01341fd80d300820a0c02392f08083029c01581ed004a02a46b980030c12013491087e50e5206b400f80a703da35cc1fd836d11ea080415c849d008101361e483d923a6067a020c02b03da35cc334801f014e0c441fd836d11ea080400281470082075c15c841f24a5011e82280a704d64a6c0cb9058808335cc053817d27be02b415c8282800b07541908869022e001201cc0010092029c1d68d728033006c1eb83d90792006401a8bc100de00e411b802d0cc2347c3ef8795208a4dac2a9403987ce0f7c1cd8fd8803319bc1eb83d907ce0f240f6839b07be010400c8193227206040378db51632027c01c860d04ce4b8c3fa87f10e2e1cf42ea829712661e8c10086870b9609da020c03f003319840fa9469003100fe0c982f3007302240868ae4805b2c541798b6a8037000c016803f003601dc01c401b803600e201fc03f007200b4001805d21f600e201fc041005900e60018039005a00fc54a8a4514b24a4402887e4807f00fc0164039805a00e4020c003007f011c01f4039805a00e42b5803f000500e60168a95154a000c94887e50baa2aac3ef87950f561e0c3379155062e0efc8c18a9d045a05f49dd804e806703f400e402d956208ec55880252241009e15183d7033e45c4337829b077e45a440c902d0bf2026401681ed004e00c60ed808f0b0e4d842f2911728f9009e1eb819f005a0efc963881922d2026418584ef0cde0c5c032902d004e1574048924b06d202ba016c181033d003e14d8230801b0f0402d4003800600b463e800d006600040c0855d0cde003c04891870252139428b80390ad61074118400f809a003400785230006)) (q (ReplayFast.packedGroup 3 0x6b498284e507364b6c33791572356072c0b3800f0bea194c32d8543002600448d280fd00160fea009c5f50cde001c1a585b880230164922400f8026001c02b8005037e06b41cd92db0cde4c148ab91ab004a042c008935b092e003c7e74011800e00148d592db260a06fc0e58057035a0e6c337915708c20054990801309760c8c0e48025021605f420e800f03463f3c04c86070c2e007400c83f505d6186c00b8010803b001c96d8323074e0fbc1758817002317543d182a1252e1f9c3ef87b1208a18cc00e808900221d1200ec2f312562c9200cc00700ae00140df81ad07364b6c337930522ae11848d581cb02ce) (q (ReplayFast.packedGroup 1 0xf7c015800503ad0006015839b000a4054003801b00020604337800b03a64c142ae9157009606b2005c03f000b00140c0801a800b001c02b8005037e) (ReplayFast.packedGroup 0 0x6800307360014004801b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31372 : (runProg 6 (evenMask 217) (s31372,get4 s31372 0) p31372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  intro h15 h46 h47 h52 h60 h64 h78 h91 h96 h103 h112 h114 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s31372 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3982 u78 78),(R Z7723 u46 46),(R u1 Z4 1)⟩,⟨Z864,(R (R (R Z4900 u78 78) u120 120) u127 127),Z864,Z864⟩,⟨(R u65 Z1689 65),(R (R Z5499 u91 91) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2749 117),Z6869,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4233,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1065 117),(R (R Z5004 u15 15) u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1945 u46 46),(R (R Z5716 u103 103) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3013 57),Z7070,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z387,(R (R Z4546 u103 103) u126 126),Z387,Z387⟩,⟨(R u96 Z1210 96),(R Z5163 u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2157 u46 46),Z6137,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3488,Z7251,Z3488,Z3488⟩⟩,⟨⟨Z618,(R Z4775 u78 78),Z618,Z618⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5336 u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u112 Z2376 112),Z6734,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3708,Z7454,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4045 u78 78) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z911,(R Z4925 u15 15),Z911,Z911⟩,⟨(R u114 Z1750 114),(R Z5534 u103 103),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u53 Z2810 53),Z6935,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z237,(R Z4314 u91 91),Z237,Z237⟩,⟨Z1105,(R (R Z5032 u15 15) u120 120),Z1105,Z1105⟩,⟨Z1968,(R Z5757 u120 120),Z1968,Z1968⟩,⟨(R (R Z3181 u46 46) u64 64),Z7109,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z459,(R Z4619 u127 127),Z459,Z459⟩,⟨(R Z1282 u91 91),(R Z5213 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2188,Z6317,Z2188,Z2188⟩,⟨Z3548,(R Z7303 u46 46),Z3548,Z3548⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4801 u78 78) u91 91),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1497,Z5382,Z1497,Z1497⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6764,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3750,Z7506,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4080 u15 15) u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,(R (R Z4948 u15 15) u120 120),Z970,Z970⟩,⟨(R Z1814 u103 103),(R Z5562 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u57 Z2922 57),Z6972,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4374,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1127,Z5079,Z1127,Z1127⟩,⟨Z2034,(R (R Z5812 u120 120) u126 126),Z2034,Z2034⟩,⟨Z3357,Z7147,Z3357,Z3357⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4718 u120 120) u127 127),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1325,(R Z5254 u120 120),Z1325,Z1325⟩,⟨Z2235,Z6501,Z2235,Z2235⟩,⟨Z3594,Z7399,Z3594,Z3594⟩⟩,⟨⟨Z733,(R (R Z4824 u78 78) u126 126),Z733,Z733⟩,⟨(R u96 Z1528 96),(R Z5426 u91 91),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2613,Z6788,Z2613,Z2613⟩,⟨Z3829,Z7592,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4120 u15 15) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),(R Z4970 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1857 68),(R Z5671 u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u60 (R u57 Z2947 57) 60),Z7042,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u4 Z346 4),Z4493,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1174,Z5110,Z1174,Z1174⟩,⟨(R u57 Z2100 57),Z5985,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3420,Z7215,Z3420,Z3420⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4747 u15 15) u78 78) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1352,(R Z5291 u127 127),Z1352,Z1352⟩,⟨(R u112 Z2273 112),(R Z6657 u46 46),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3644,Z7424,Z3644,Z3644⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z4860 u78 78),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u96 Z1637 96),(R (R (R Z5460 u91 91) u103 103) u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u53 Z2724 53),Z6833,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3874,Z7662,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3994 u78 78),Z7749,(R u1 Z9 1)⟩,⟨(R Z888 u50 50),(R (R Z4906 u15 15) u91 91),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u65 Z1700 65),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2755 53),Z6888,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4250 u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1079,(R (R (R Z5011 u15 15) u103 103) u127 127),Z1079,Z1079⟩,⟨(R Z1949 u46 46),(R (R Z5723 u103 103) u126 126),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z7075,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4569,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1222 96),(R Z5170 u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2173,(R Z6156 u46 46),Z2173,Z2173⟩,⟨Z3496,(R Z7261 u46 46),Z3496,Z3496⟩⟩,⟨⟨(R Z622 u15 15),(R (R Z4782 u78 78) u126 126),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1469,(R Z5361 u126 126),Z1469,Z1469⟩,⟨(R u47 Z2412 47),Z6738,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3725,Z7461,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4051 u15 15),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R Z4929 u15 15),Z940,Z940⟩,⟨Z1765,(R (R Z5541 u103 103) u127 127),Z1765,Z1765⟩,⟨(R u53 Z2821 53),Z6940,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z249,(R (R Z4327 u91 91) u103 103),Z249,Z249⟩,⟨Z1113,(R (R Z5049 u15 15) u126 126),Z1113,Z1113⟩,⟨Z1973,(R Z5766 u126 126),Z1973,Z1973⟩,⟨(R Z3233 u64 64),Z7118,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z476,(R Z4635 u120 120),Z476,Z476⟩,⟨Z1300,(R (R Z5220 u91 91) u126 126),Z1300,Z1300⟩,⟨(R u47 Z2194 47),(R Z6336 u46 46),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3566,Z7333,Z3566,Z3566⟩⟩,⟨⟨Z655,(R (R Z4805 u78 78) u91 91),Z655,Z655⟩,⟨Z1505,(R Z5393 u120 120),Z1505,Z1505⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6769,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3756,(R Z7527 u46 46),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4091 u15 15),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u52 (R u4 Z980 4) 52),(R (R Z4954 u15 15) u91 91),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u4 Z1825 4),(R Z5579 u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2929 57),Z6986,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z321,Z4386,Z321,Z321⟩,⟨Z1134,(R Z5087 u127 127),Z1134,Z1134⟩,⟨(R Z2052 u48 48),(R Z5831 u127 127),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3375,Z7175,Z3375,Z3375⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4732 u126 126) u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1330,(R (R Z5264 u103 103) u120 120),Z1330,Z1330⟩,⟨Z2239,Z6537,Z2239,Z2239⟩,⟨Z3606,Z7406,Z3606,Z3606⟩⟩,⟨⟨Z742,(R Z4840 u78 78),Z742,Z742⟩,⟨Z1553,(R (R Z5443 u91 91) u103 103),Z1553,Z1553⟩,⟨Z2659,Z6800,Z2659,Z2659⟩,⟨Z3835,Z7633,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4150,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1030 53),(R (R Z4977 u15 15) u126 126),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1871,(R Z5679 u127 127),Z1871,Z1871⟩,⟨(R u57 Z2953 57),(R Z7049 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4511 u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1178,Z5128,Z1178,Z1178⟩,⟨(R u121 Z2117 121),(R Z6013 u46 46),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3427,Z7221,Z3427,Z3427⟩⟩,⟨⟨(R u68 Z577 68),(R Z4754 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1364,(R (R Z5309 u120 120) u127 127),Z1364,Z1364⟩,⟨(R Z2292 u124 124),Z6717,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3651,(R Z7430 u46 46),Z3651,Z3651⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z4867 u78 78) u127 127),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5465 u91 91),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u53 Z2729 53),Z6840,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3878,(R Z7674 u46 46),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4010 u78 78),Z7771,(R u1 Z14 1)⟩,⟨(R u114 Z894 114),(R Z4913 u15 15),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨Z1734,Z5523,Z1734,Z1734⟩,⟨(R u53 Z2762 53),Z6892,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4274,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1090,(R (R Z5017 u15 15) u120 120),Z1090,Z1090⟩,⟨Z1957,(R (R Z5730 u103 103) u126 126),Z1957,Z1957⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7084,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4585 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R (R Z5188 u120 120) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2179,Z6253,Z2179,Z2179⟩,⟨Z3505,(R Z7279 u46 46),Z3505,Z3505⟩⟩,⟨⟨Z639,(R (R Z4788 u78 78) u103 103),Z639,Z639⟩,⟨Z1473,(R Z5368 u103 103),Z1473,Z1473⟩,⟨(R (R u47 (R Z2423 u15 15) 47) u48 48),Z6743,(R (R u47 (R Z2423 u15 15) 47) u48 48),(R (R u47 (R Z2423 u15 15) 47) u48 48)⟩,⟨Z3730,Z7468,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4055 u15 15),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z947,(R (R Z4936 u15 15) u127 127),Z947,Z947⟩,⟨Z1788,(R Z5547 u120 120),Z1788,Z1788⟩,⟨(R u52 Z2878 52),Z6949,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z270,(R Z4336 u91 91),Z270,Z270⟩,⟨Z1119,(R (R (R Z5056 u15 15) u126 126) u127 127),Z1119,Z1119⟩,⟨(R u47 Z1982 47),(R (R Z5785 u120 120) u127 127),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨Z3325,(R Z7124 u46 46),Z3325,Z3325⟩⟩,⟨⟨Z490,(R Z4648 u127 127),Z490,Z490⟩,⟨Z1311,Z5225,Z1311,Z1311⟩,⟨(R u47 Z2207 47),(R Z6385 u46 46),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3575,Z7356,Z3575,Z3575⟩⟩,⟨⟨Z663,(R (R (R Z4812 u78 78) u91 91) u127 127),Z663,Z663⟩,⟨Z1509,(R Z5411 u127 127),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6775 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3799,Z7568,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4106 u15 15) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4958 u15 15) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),(R (R Z5586 u126 126) u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z2934 121),(R Z6997 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4405 u120 120),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1151,(R Z5094 u91 91),Z1151,Z1151⟩,⟨(R u112 Z2071 112),(R (R Z5864 u120 120) u126 126),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3385,Z7190,Z3385,Z3385⟩⟩,⟨⟨Z546,(R (R (R Z4736 u15 15) u78 78) u91 91),Z546,Z546⟩,⟨Z1337,(R Z5273 u120 120),Z1337,Z1337⟩,⟨(R u60 Z2245 60),(R Z6553 u46 46),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3620,Z7413,Z3620,Z3620⟩⟩,⟨⟨Z752,(R (R Z4848 u78 78) u127 127),Z752,Z752⟩,⟨Z1571,(R Z5449 u91 91),Z1571,Z1571⟩,⟨(R (R Z2663 u113 113) u116 116),(R Z6814 u46 46),(R (R Z2663 u113 113) u116 116),(R (R Z2663 u113 113) u116 116)⟩,⟨Z3854,Z7644,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4184 u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1041 53),(R Z4993 u15 15),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1887 53),(R Z5701 u127 127),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u121 Z2982 121),Z7057,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4519 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1182,(R Z5139 u103 103),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z6085 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3446,Z7230,Z3446,Z3446⟩⟩,⟨⟨(R u68 Z586 68),(R Z4759 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u60 Z1398 60),(R Z5318 u91 91),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2328,Z6721,Z2328,Z2328⟩,⟨Z3684,Z7438,Z3684,Z3684⟩⟩,⟨⟨Z811,(R (R Z4875 u78 78) u127 127),Z811,Z811⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5476 u91 91),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u53 Z2736 53),(R Z6844 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3882,(R Z7693 u46 46),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4041 u78 78) u126 126),Z7803,(R u1 Z18 1)⟩,⟨Z901,(R (R Z4920 u15 15) u127 127),Z901,Z901⟩,⟨Z1743,(R Z5530 u126 126),Z1743,Z1743⟩,⟨(R u117 Z2789 117),Z6907,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4306 u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1100,(R (R Z5025 u15 15) u120 120),Z1100,Z1100⟩,⟨Z1963,(R (R (R Z5748 u103 103) u120 120) u126 126),Z1963,Z1963⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7097,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z436,Z4592,Z436,Z436⟩,⟨(R u121 Z1270 121),(R Z5206 u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2184,(R Z6280 u46 46),Z2184,Z2184⟩,⟨Z3534,Z7297,Z3534,Z3534⟩⟩,⟨⟨Z645,(R (R Z4795 u78 78) u120 120),Z645,Z645⟩,⟨Z1485,Z5377,Z1485,Z1485⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6752,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3737,(R Z7475 u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4061 u15 15) u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,(R (R Z4941 u15 15) u103 103),Z966,Z966⟩,⟨Z1793,(R Z5555 u120 120),Z1793,Z1793⟩,⟨(R u57 Z2917 57),Z6963,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4362 u91 91) u126 126),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1123,(R Z5071 u126 126),Z1123,Z1123⟩,⟨Z2000,(R Z5794 u126 126),Z2000,Z2000⟩,⟨Z3351,Z7132,Z3351,Z3351⟩⟩,⟨⟨(R Z514 u15 15),(R Z4705 u127 127),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1317,(R Z5231 u120 120),Z1317,Z1317⟩,⟨Z2223,Z6456,Z2223,Z2223⟩,⟨Z3586,(R Z7373 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R Z675 u46 46),(R Z4817 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1519,(R Z5419 u91 91),Z1519,Z1519⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u116 116),Z6783,(R (R u114 (R Z2608 u113 113) 114) u116 116),(R (R u114 (R Z2608 u113 113) 114) u116 116)⟩,⟨Z3809,Z7582,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4116 u15 15) u126 126),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z4965 u15 15) u91 91) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R (R Z5659 u103 103) u120 120),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u121 Z2940 121),(R Z7018 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4414 u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1161,(R (R Z5101 u91 91) u127 127),Z1161,Z1161⟩,⟨(R u57 Z2089 57),Z5894,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3413,Z7196,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4741 u15 15) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1342,(R Z5283 u126 126),Z1342,Z1342⟩,⟨(R u60 Z2258 60),Z6609,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3637,Z7417,Z3637,Z3637⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4854 u78 78) u103 103),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u96 Z1587 96),(R (R Z5454 u91 91) u103 103),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u60 (R u52 Z2684 52) 60),Z6823,(R u60 (R u52 Z2684 52) 60),(R u60 (R u52 Z2684 52) 60)⟩,⟨Z3861,(R Z7648 u46 46),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4198,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1058 117),(R (R Z5000 u15 15) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),(R Z5708 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u60 (R u57 Z3003 57) 60),Z7063,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4533 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1203 u32 32),Z5149,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2138,Z6117,Z2138,Z2138⟩,⟨Z3470,Z7242,Z3470,Z3470⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4767 u78 78) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u60 Z1410 60),(R Z5329 u103 103),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨(R Z2345 u111 111),(R Z6727 u46 46),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3692,Z7445,Z3692,Z3692⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4882 u78 78) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5483 u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u117 Z2741 117),(R Z6859 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3954,Z7707,Z3954,Z3954⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3984 u78 78),Z7735,(R u1 Z5 1)⟩,⟨Z869,(R (R (R Z4903 u78 78) u126 126) u127 127),Z869,Z869⟩,⟨(R u65 Z1692 65),(R (R Z5501 u91 91) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2751 117),(R Z6870 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4234,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1067 117),(R (R Z5007 u15 15) u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1946 u46 46),(R Z5717 u103 103),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z3014 57),Z7071,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4550 u103 103) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1213 96),(R Z5164 u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2159 u46 46),Z6141,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3489,Z7252,Z3489,Z3489⟩⟩,⟨⟨Z619,(R Z4776 u78 78),Z619,Z619⟩,⟨Z1447,(R Z5338 u126 126),Z1447,Z1447⟩,⟨Z2379,Z6735,Z2379,Z2379⟩,⟨Z3710,Z7455,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4046 u78 78) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R (R Z4926 u15 15) u103 103),Z917,Z917⟩,⟨(R u114 Z1752 114),(R Z5537 u103 103),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u53 Z2817 53),Z6936,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z242,(R Z4322 u91 91),Z242,Z242⟩,⟨Z1107,(R (R Z5034 u15 15) u126 126),Z1107,Z1107⟩,⟨Z1970,(R Z5760 u127 127),Z1970,Z1970⟩,⟨(R (R Z3182 u46 46) u64 64),Z7111,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z461,(R Z4620 u127 127),Z461,Z461⟩,⟨Z1288,(R Z5214 u91 91),Z1288,Z1288⟩,⟨Z2189,Z6325,Z2189,Z2189⟩,⟨Z3550,(R Z7316 u46 46),Z3550,Z3550⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4802 u78 78) u91 91) u103 103),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1498,(R Z5386 u120 120),Z1498,Z1498⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6766,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3752,(R Z7508 u46 46),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4084 u15 15),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4950 u15 15) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1817 u103 103),(R Z5564 u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2926 57),Z6975,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z304,(R Z4378 u103 103),Z304,Z304⟩,⟨Z1128,Z5080,Z1128,Z1128⟩,⟨Z2040,(R (R Z5813 u120 120) u127 127),Z2040,Z2040⟩,⟨Z3359,(R Z7154 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z523,(R (R Z4719 u120 120) u127 127),Z523,Z523⟩,⟨Z1326,(R Z5257 u127 127),Z1326,Z1326⟩,⟨(R Z2236 u111 111),Z6513,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3596,Z7400,Z3596,Z3596⟩⟩,⟨⟨Z736,(R (R Z4825 u78 78) u127 127),Z736,Z736⟩,⟨Z1531,(R (R Z5427 u91 91) u120 120),Z1531,Z1531⟩,⟨(R u52 Z2623 52),(R Z6789 u46 46),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3830,(R Z7593 u46 46),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4126,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1018 u116 116),(R Z4971 u15 15),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u68 Z1859 68),Z5672,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u60 (R u57 Z2949 57) 60),Z7043,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4498 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1175,(R Z5111 u120 120),Z1175,Z1175⟩,⟨(R u57 Z2102 57),Z5989,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3422,Z7216,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4749 u15 15) u78 78) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1355,(R Z5303 u120 120),Z1355,Z1355⟩,⟨(R u112 Z2275 112),(R Z6673 u46 46),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3645,Z7425,Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z781 u15 15) u32 32) u48 48),(R Z4863 u78 78),(R (R (R Z781 u15 15) u32 32) u48 48),(R (R (R Z781 u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1638 96),(R (R (R Z5462 u91 91) u103 103) u126 126),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u53 Z2725 53),Z6834,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3875,Z7667,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3996 u78 78),(R Z7750 u46 46),(R u1 Z11 1)⟩,⟨(R Z889 u50 50),(R Z4907 u15 15),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R Z1706 u113 113),(R (R (R Z5508 u91 91) u126 126) u127 127),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u53 Z2756 53),Z6889,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4254 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1082,(R Z5012 u15 15),Z1082,Z1082⟩,⟨(R Z1950 u46 46),(R (R Z5724 u103 103) u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u60 Z3062 60),Z7076,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u65 Z418 65),Z4570,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1231 u120 120),(R Z5171 u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2175,Z6193,Z2175,Z2175⟩,⟨Z3498,Z7266,Z3498,Z3498⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4783 u78 78) u127 127),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1470,(R Z5362 u127 127),Z1470,Z1470⟩,⟨(R u47 Z2413 47),Z6739,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3726,Z7462,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4052 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,(R Z4932 u15 15),Z941,Z941⟩,⟨Z1771,Z5542,Z1771,Z1771⟩,⟨(R u53 Z2822 53),Z6941,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z250,(R Z4330 u91 91),Z250,Z250⟩,⟨Z1114,(R (R Z5050 u15 15) u127 127),Z1114,Z1114⟩,⟨Z1974,(R Z5767 u127 127),Z1974,Z1974⟩,⟨Z3317,Z7120,Z3317,Z3317⟩⟩,⟨⟨Z482,(R Z4641 u126 126),Z482,Z482⟩,⟨Z1302,(R (R Z5221 u91 91) u127 127),Z1302,Z1302⟩,⟨(R u47 Z2195 47),Z6361,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨Z3568,(R Z7339 u46 46),Z3568,Z3568⟩⟩,⟨⟨Z657,(R (R Z4808 u78 78) u91 91),Z657,Z657⟩,⟨Z1506,(R Z5395 u126 126),Z1506,Z1506⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6770,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3757,(R Z7535 u46 46),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4092 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),(R (R (R Z4955 u15 15) u91 91) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),(R Z5580 u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 Z2930 121),(R Z6988 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z328,Z4388,Z328,Z328⟩,⟨Z1135,(R Z5088 u91 91),Z1135,Z1135⟩,⟨(R Z2055 u48 48),(R (R Z5833 u120 120) u126 126),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3376,Z7179,Z3376,Z3376⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4733 u15 15) u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1331,(R (R Z5266 u103 103) u126 126),Z1331,Z1331⟩,⟨(R Z2240 u111 111),Z6541,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3609,(R Z7407 u46 46),Z3609,Z3609⟩⟩,⟨⟨Z743,(R Z4841 u78 78),Z743,Z743⟩,⟨Z1564,(R Z5444 u91 91),Z1564,Z1564⟩,⟨(R (R Z2660 u113 113) u116 116),(R Z6802 u46 46),(R (R Z2660 u113 113) u116 116),(R (R Z2660 u113 113) u116 116)⟩,⟨Z3837,Z7637,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4169,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),(R (R Z4978 u15 15) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),(R Z5683 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2956 57),Z7053,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4512 u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1179,(R Z5134 u120 120),Z1179,Z1179⟩,⟨(R u121 Z2119 121),(R Z6016 u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3428,Z7222,Z3428,Z3428⟩⟩,⟨⟨(R u68 Z580 68),(R Z4756 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1365,(R (R Z5312 u126 126) u127 127),Z1365,Z1365⟩,⟨Z2295,Z6718,Z2295,Z2295⟩,⟨Z3671,Z7434,Z3671,Z3671⟩⟩,⟨⟨(R u96 Z790 96),(R Z4868 u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1644 96),(R (R Z5469 u91 91) u120 120),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u53 Z2731 53),Z6841,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3879,Z7688,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4029 u78 78),(R Z7787 u46 46),(R u1 Z15 1)⟩,⟨Z895,(R Z4916 u15 15),Z895,Z895⟩,⟨(R Z1735 u50 50),Z5524,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u53 Z2763 53),Z6896,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4282,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1097,(R (R Z5019 u15 15) u126 126),Z1097,Z1097⟩,⟨Z1959,(R (R Z5731 u103 103) u127 127),Z1959,Z1959⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7085,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4586 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R (R Z5189 u120 120) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,Z6261,Z2180,Z2180⟩,⟨Z3527,Z7294,Z3527,Z3527⟩⟩,⟨⟨Z640,(R Z4789 u78 78),Z640,Z640⟩,⟨Z1476,(R (R Z5369 u103 103) u120 120),Z1476,Z1476⟩,⟨(R (R u47 (R Z2424 u15 15) 47) u48 48),(R Z6744 u46 46),(R (R u47 (R Z2424 u15 15) 47) u48 48),(R (R u47 (R Z2424 u15 15) 47) u48 48)⟩,⟨Z3732,Z7469,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4056 u15 15),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z950,(R (R Z4937 u15 15) u91 91),Z950,Z950⟩,⟨Z1789,(R Z5550 u127 127),Z1789,Z1789⟩,⟨(R Z2883 u64 64),Z6959,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4338 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1120,(R Z5058 u91 91),Z1120,Z1120⟩,⟨Z1984,(R (R Z5788 u126 126) u127 127),Z1984,Z1984⟩,⟨Z3331,Z7128,Z3331,Z3331⟩⟩,⟨⟨(R Z491 u78 78),(R Z4693 u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1312,Z5226,Z1312,Z1312⟩,⟨Z2213,Z6409,Z2213,Z2213⟩,⟨Z3581,Z7357,Z3581,Z3581⟩⟩,⟨⟨Z664,(R Z4814 u78 78),Z664,Z664⟩,⟨Z1510,(R (R Z5413 u120 120) u126 126),Z1510,Z1510⟩,⟨(R u114 Z2604 114),Z6780,(R u114 Z2604 114),(R u114 Z2604 114)⟩,⟨Z3801,Z7572,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4107 u15 15) u120 120),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u52 (R u4 Z989 4) 52),(R (R Z4961 u15 15) u91 91),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z5654 u103 103),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u121 Z2935 121),(R Z7005 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4406 u120 120),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1153,(R Z5097 u91 91),Z1153,Z1153⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z5865 u120 120) u127 127),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3388,Z7191,Z3388,Z3388⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4737 u15 15) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1338,(R Z5275 u126 126),Z1338,Z1338⟩,⟨(R u60 Z2250 60),(R Z6556 u46 46),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3632,Z7414,Z3632,Z3632⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4849 u78 78) u103 103),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5450 u91 91) u120 120),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R Z2665 u113 113),Z6818,(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3858,Z7645,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4186 u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1043 53),(R Z4994 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1903 117),(R (R Z5703 u120 120) u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2999,Z7058,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z371 68),(R Z4520 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1186,(R Z5140 u103 103),Z1186,Z1186⟩,⟨(R u121 Z2126 121),Z6101,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3449,Z7232,Z3449,Z3449⟩⟩,⟨⟨(R u68 Z587 68),(R Z4760 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u60 Z1403 60),(R Z5322 u91 91),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2330,Z6722,Z2330,Z2330⟩,⟨Z3689,Z7439,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z814 1),(R Z4878 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1649 96),(R (R Z5477 u91 91) u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u117 Z2737 117),Z6850,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3883,Z7699,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4042 u78 78) u126 126),(R Z7819 u46 46),(R u65 Z20 65)⟩,⟨(R u114 Z903 114),(R Z4921 u15 15),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u114 Z1744 114),(R Z5531 u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u53 Z2807 53),Z6922,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4308 u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1101,(R (R Z5027 u15 15) u126 126),Z1101,Z1101⟩,⟨Z1965,(R (R (R Z5749 u103 103) u120 120) u127 127),Z1965,Z1965⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7098,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z440,(R Z4606 u120 120),Z440,Z440⟩,⟨(R u121 Z1271 121),(R Z5207 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2185,Z6301,Z2185,Z2185⟩,⟨Z3540,Z7298,Z3540,Z3540⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4797 u78 78) u126 126),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1487,(R Z5378 u120 120),Z1487,Z1487⟩,⟨(R u112 Z2493 112),Z6754,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3738,(R Z7479 u46 46),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4062 u15 15) u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z967 u91 91),(R Z4943 u15 15),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1799,(R Z5557 u126 126),Z1799,Z1799⟩,⟨(R u57 Z2918 57),Z6964,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4365 u91 91) u127 127),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1124,(R Z5072 u127 127),Z1124,Z1124⟩,⟨Z2030,(R Z5795 u127 127),Z2030,Z2030⟩,⟨Z3352,(R Z7133 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R Z515 u15 15),(R Z4708 u127 127),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1319,(R Z5233 u126 126),Z1319,Z1319⟩,⟨Z2224,Z6461,Z2224,Z2224⟩,⟨Z3589,(R Z7379 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R Z676 u46 46),(R Z4818 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1520,(R (R Z5420 u91 91) u103 103),Z1520,Z1520⟩,⟨(R (R u114 (R Z2609 u113 113) 114) u116 116),Z6784,(R (R u114 (R Z2609 u113 113) 114) u116 116),(R (R u114 (R Z2609 u113 113) 114) u116 116)⟩,⟨Z3823,(R Z7584 u46 46),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4117 u15 15) u127 127),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1004 68),(R Z4967 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),(R (R Z5662 u103 103) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2941 121),(R Z7023 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4416 u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1163,(R Z5104 u103 103),Z1163,Z1163⟩,⟨(R u57 Z2095 57),Z5914,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3415,Z7197,Z3415,Z3415⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4742 u15 15) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1346,(R Z5284 u127 127),Z1346,Z1346⟩,⟨(R Z2264 u48 48),(R Z6613 u46 46),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3639,Z7418,Z3639,Z3639⟩⟩,⟨⟨(R Z757 u111 111),(R (R (R Z4855 u78 78) u103 103) u120 120),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1593,(R (R Z5455 u91 91) u103 103),Z1593,Z1593⟩,⟨(R u52 (R Z2689 u50 50) 52),(R Z6825 u46 46),(R u52 (R Z2689 u50 50) 52),(R u52 (R Z2689 u50 50) 52)⟩,⟨Z3866,Z7654,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4206,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1059 117),(R (R Z5001 u15 15) u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),(R Z5709 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z3010 57),(R Z7064 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4537 u103 103) u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1205,(R Z5155 u126 126),Z1205,Z1205⟩,⟨Z2140,Z6121,Z2140,Z2140⟩,⟨Z3471,(R Z7244 u46 46),Z3471,Z3471⟩⟩,⟨⟨Z595,(R (R Z4769 u78 78) u91 91),Z595,Z595⟩,⟨(R Z1415 u32 32),Z5331,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2346,Z6731,Z2346,Z2346⟩,⟨Z3694,Z7447,Z3694,Z3694⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4896 u78 78) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1653 96),(R (R Z5484 u91 91) u120 120),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u117 Z2743 117),Z6863,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨(R (R Z3974 u15 15) u78 78),(R Z7708 u46 46),(R (R Z3974 u15 15) u78 78),(R (R Z3974 u15 15) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3990 u78 78) u91 91),(R Z7737 u46 46),(R u1 Z7 1)⟩,⟨Z885,(R Z4904 u15 15),Z885,Z885⟩,⟨(R u65 Z1694 65),(R (R Z5502 u91 91) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z6874 u46 46),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4238 u120 120),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u117 Z1069 117),(R (R (R Z5008 u15 15) u103 103) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1947,(R Z5720 u103 103),Z1947,Z1947⟩,⟨(R u57 Z3015 57),Z7072,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4551 u103 103) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1216 96),Z5167,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2161 u46 46),Z6149,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3493,(R Z7253 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R Z620 u15 15),(R Z4779 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1450,(R Z5339 u127 127),Z1450,Z1450⟩,⟨(R u112 Z2385 112),Z6736,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3713,Z7456,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4047 u78 78) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z928,(R Z4927 u15 15),Z928,Z928⟩,⟨(R u114 Z1755 114),(R (R Z5538 u103 103) u120 120),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u53 Z2818 53),Z6937,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z243,(R (R Z4325 u91 91) u103 103),Z243,Z243⟩,⟨Z1108,(R (R Z5035 u15 15) u127 127),Z1108,Z1108⟩,⟨Z1971,Z5763,Z1971,Z1971⟩,⟨(R Z3183 u46 46),Z7112,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z462,Z4629,Z462,Z462⟩,⟨Z1291,(R Z5217 u91 91),Z1291,Z1291⟩,⟨(R u47 Z2190 47),Z6329,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨Z3563,Z7323,Z3563,Z3563⟩⟩,⟨⟨Z653,(R (R Z4803 u78 78) u91 91),Z653,Z653⟩,⟨Z1499,(R Z5388 u126 126),Z1499,Z1499⟩,⟨(R u112 Z2498 112),Z6767,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3753,(R Z7518 u46 46),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4088 u15 15),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4951 u15 15) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,(R Z5565 u127 127),Z1818,Z1818⟩,⟨(R u57 Z2927 57),Z6976,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4380 u103 103),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1129,(R Z5084 u120 120),Z1129,Z1129⟩,⟨Z2042,(R (R Z5816 u126 126) u127 127),Z2042,Z2042⟩,⟨Z3372,(R Z7159 u46 46),Z3372,Z3372⟩⟩,⟨⟨Z526,(R (R Z4720 u120 120) u127 127),Z526,Z526⟩,⟨Z1328,(R Z5259 u103 103),Z1328,Z1328⟩,⟨(R Z2237 u111 111),(R Z6517 u46 46),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3602,Z7402,Z3602,Z3602⟩⟩,⟨⟨Z737,(R (R Z4838 u78 78) u103 103),Z737,Z737⟩,⟨(R u96 Z1537 96),(R (R Z5429 u91 91) u126 126),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2639,Z6795,Z2639,Z2639⟩,⟨Z3832,Z7599,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4130 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1023,(R Z4974 u15 15),Z1023,Z1023⟩,⟨(R u68 Z1862 68),(R Z5676 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u60 (R u57 Z2950 57) 60),Z7047,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4506 u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1176,(R Z5113 u126 126),Z1176,Z1176⟩,⟨(R u121 Z2112 121),Z6005,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3424,Z7217,Z3424,Z3424⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4750 u15 15) u78 78) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1358,(R Z5306 u127 127),Z1358,Z1358⟩,⟨(R u112 Z2279 112),Z6713,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3647,Z7428,Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z782 u15 15) u32 32) u48 48),(R (R Z4864 u78 78) u120 120),(R (R (R Z782 u15 15) u32 32) u48 48),(R (R (R Z782 u15 15) u32 32) u48 48)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R Z5463 u91 91) u103 103) u127 127),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u53 Z2726 53),(R Z6835 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3876,(R Z7669 u46 46),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4005 u78 78) u103 103),(R Z7755 u46 46),(R u1 Z12 1)⟩,⟨Z891,(R (R Z4910 u15 15) u103 103),Z891,Z891⟩,⟨Z1712,(R Z5521 u103 103),Z1712,Z1712⟩,⟨(R u53 Z2757 53),Z6890,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4258,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1087,(R Z5013 u15 15),Z1087,Z1087⟩,⟨Z1954,(R Z5727 u103 103),Z1954,Z1954⟩,⟨(R u60 (R u52 Z3072 52) 60),Z7077,(R u60 (R u52 Z3072 52) 60),(R u60 (R u52 Z3072 52) 60)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4574 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5185 u126 126),Z1235,Z1235⟩,⟨Z2177,Z6213,Z2177,Z2177⟩,⟨Z3501,Z7267,Z3501,Z3501⟩⟩,⟨⟨Z637,(R Z4785 u78 78),Z637,Z637⟩,⟨Z1471,(R Z5364 u103 103),Z1471,Z1471⟩,⟨(R u47 Z2415 47),Z6740,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3727,Z7463,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4053 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,(R (R Z4933 u15 15) u120 120),Z942,Z942⟩,⟨Z1782,Z5543,Z1782,Z1782⟩,⟨(R u117 Z2845 117),(R Z6942 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z251,(R Z4333 u91 91),Z251,Z251⟩,⟨Z1115,(R (R (R Z5052 u15 15) u120 120) u126 126),Z1115,Z1115⟩,⟨Z1975,(R Z5782 u127 127),Z1975,Z1975⟩,⟨Z3319,Z7122,Z3319,Z3319⟩⟩,⟨⟨(R Z487 u78 78),(R Z4643 u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1305,Z5223,Z1305,Z1305⟩,⟨(R u47 Z2196 47),Z6369,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3569,Z7343,Z3569,Z3569⟩⟩,⟨⟨Z658,(R (R (R Z4809 u78 78) u91 91) u120 120),Z658,Z658⟩,⟨Z1507,(R Z5396 u127 127),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6773,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3763,(R Z7553 u46 46),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4101 u15 15),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4956 u15 15) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R (R Z5582 u120 120) u126 126),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u121 Z2931 121),Z6995,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z329 u103 103),Z4390,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1137,(R (R Z5091 u91 91) u103 103),Z1137,Z1137⟩,⟨(R Z2056 u48 48),(R (R Z5834 u120 120) u127 127),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3382,(R Z7184 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4734 u15 15) u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1335,(R (R Z5267 u103 103) u127 127),Z1335,Z1335⟩,⟨(R Z2241 u111 111),Z6545,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3610,Z7411,Z3610,Z3610⟩⟩,⟨⟨Z745,(R (R Z4845 u78 78) u120 120),Z745,Z745⟩,⟨Z1566,(R Z5445 u91 91),Z1566,Z1566⟩,⟨(R (R Z2661 u113 113) u116 116),Z6808,(R (R Z2661 u113 113) u116 116),(R (R Z2661 u113 113) u116 116)⟩,⟨Z3840,(R Z7639 u46 46),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4174 u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1033 53),(R (R Z4991 u15 15) u103 103),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1879 53),(R Z5685 u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7055,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4517 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1180,(R Z5136 u126 126),Z1180,Z1180⟩,⟨(R u121 Z2121 121),Z6061,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3430,(R Z7223 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4757 u78 78) u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1394,(R Z5315 u91 91),Z1394,Z1394⟩,⟨(R u47 Z2308 47),Z6719,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3672,Z7435,Z3672,Z3672⟩⟩,⟨⟨(R u112 (R u96 Z794 96) 112),(R (R Z4872 u78 78) u120 120),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5472 u91 91) u127 127),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u53 Z2732 53),Z6842,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3880,Z7691,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4034 u78 78) u120 120),Z7797,(R u1 Z16 1)⟩,⟨(R u114 Z897 114),(R (R Z4917 u15 15) u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1736 u50 50),Z5527,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z6897 u46 46),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4293,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1098,(R (R Z5020 u15 15) u127 127),Z1098,Z1098⟩,⟨Z1961,(R (R Z5743 u103 103) u120 120),Z1961,Z1961⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7087,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4587 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R (R Z5192 u126 126) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2181,Z6273,Z2181,Z2181⟩,⟨Z3530,Z7295,Z3530,Z3530⟩⟩,⟨⟨Z641,(R Z4790 u78 78),Z641,Z641⟩,⟨Z1479,(R (R Z5371 u103 103) u126 126),Z1479,Z1479⟩,⟨(R (R u47 (R Z2426 u15 15) 47) u48 48),Z6749,(R (R u47 (R Z2426 u15 15) 47) u48 48),(R (R u47 (R Z2426 u15 15) 47) u48 48)⟩,⟨Z3733,(R Z7470 u46 46),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4058 u15 15),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z956,(R Z4938 u15 15),Z956,Z956⟩,⟨Z1790,Z5551,Z1790,Z1790⟩,⟨(R u57 Z2914 57),Z6960,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4354 u91 91) u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1121,Z5059,Z1121,Z1121⟩,⟨(R u47 Z1986 47),Z5791,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨Z3337,Z7129,Z3337,Z3337⟩⟩,⟨⟨(R Z492 u78 78),(R Z4701 u126 126),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1313,Z5227,Z1313,Z1313⟩,⟨Z2217,Z6449,Z2217,Z2217⟩,⟨Z3582,(R Z7358 u46 46),Z3582,Z3582⟩⟩,⟨⟨Z666,(R (R Z4815 u78 78) u103 103),Z666,Z666⟩,⟨Z1517,(R (R Z5414 u120 120) u127 127),Z1517,Z1517⟩,⟨(R u114 Z2606 114),Z6781,(R u114 Z2606 114),(R u114 Z2606 114)⟩,⟨Z3803,(R Z7574 u46 46),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4108 u15 15) u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u52 (R u4 Z990 4) 52),(R (R (R Z4962 u15 15) u91 91) u120 120),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u4 Z1836 4),(R Z5655 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2937 121),Z7009,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z334,(R Z4407 u120 120),Z334,Z334⟩,⟨Z1158,(R (R Z5098 u91 91) u120 120),Z1158,Z1158⟩,⟨Z2083,(R (R Z5868 u126 126) u127 127),Z2083,Z2083⟩,⟨Z3390,Z7193,Z3390,Z3390⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4739 u15 15) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1339,(R Z5276 u127 127),Z1339,Z1339⟩,⟨(R u60 Z2252 60),Z6577,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3633,Z7415,Z3633,Z3633⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4850 u78 78) u103 103),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u96 Z1581 96),(R (R Z5452 u91 91) u126 126),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u60 (R u52 Z2671 52) 60),Z6819,(R u60 (R u52 Z2671 52) 60),(R u60 (R u52 Z2671 52) 60)⟩,⟨Z3859,Z7646,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4190,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1053 117),(R Z4997 u15 15),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),(R (R Z5704 u120 120) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u60 (R u57 Z3000 57) 60),Z7059,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4522 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1195,(R (R Z5146 u103 103) u126 126),Z1195,Z1195⟩,⟨(R u121 Z2128 121),Z6109,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3456,Z7233,Z3456,Z3456⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4764 u78 78) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u60 Z1404 60),(R (R Z5326 u91 91) u127 127),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R Z2342 u111 111),Z6725,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3690,(R Z7440 u46 46),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4879 u78 78) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5479 u91 91) u126 126),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u117 Z2739 117),(R Z6852 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3884,(R Z7701 u46 46),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4043 u78 78) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z905 114),(R (R Z4922 u15 15) u91 91),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u114 Z1746 114),(R Z5532 u103 103),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u53 Z2808 53),Z6933,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z225,(R Z4310 u127 127),Z225,Z225⟩,⟨Z1102,(R (R Z5028 u15 15) u127 127),Z1102,Z1102⟩,⟨Z1966,(R (R (R Z5752 u103 103) u126 126) u127 127),Z1966,Z1966⟩,⟨(R (R Z3179 u46 46) u64 64),Z7107,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z452,(R Z4617 u127 127),Z452,Z452⟩,⟨(R u121 Z1279 121),(R Z5210 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2186,Z6309,Z2186,Z2186⟩,⟨Z3545,Z7301,Z3545,Z3545⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4798 u78 78) u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1495,(R Z5380 u126 126),Z1495,Z1495⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6755,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3739,Z7501,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4064 u15 15) u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z968 u91 91),(R Z4944 u15 15),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1805,(R Z5558 u127 127),Z1805,Z1805⟩,⟨(R u57 Z2920 57),Z6966,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z281,(R (R Z4366 u91 91) u127 127),Z281,Z281⟩,⟨Z1125,Z5074,Z1125,Z1125⟩,⟨Z2031,(R Z5809 u126 126),Z2031,Z2031⟩,⟨Z3353,Z7139,Z3353,Z3353⟩⟩,⟨⟨Z517,(R (R Z4714 u120 120) u126 126),Z517,Z517⟩,⟨Z1320,(R Z5234 u127 127),Z1320,Z1320⟩,⟨Z2225,(R Z6477 u46 46),Z2225,Z2225⟩,⟨Z3591,(R Z7384 u46 46),Z3591,Z3591⟩⟩,⟨⟨(R Z677 u46 46),(R Z4821 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1526 u32 32),(R Z5422 u91 91),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u116 116),Z6786,(R (R u114 (R Z2610 u113 113) 114) u116 116),(R (R u114 (R Z2610 u113 113) 114) u116 116)⟩,⟨Z3826,Z7588,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4118 u15 15) u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),(R (R Z4968 u15 15) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),(R Z5668 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2944 121),Z7038,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4418 u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1167,Z5106,Z1167,Z1167⟩,⟨(R u57 Z2097 57),Z5957,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3417,(R Z7198 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4743 u15 15) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1347,(R Z5288 u120 120),Z1347,Z1347⟩,⟨(R u112 Z2269 112),Z6633,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3641,(R Z7419 u46 46),Z3641,Z3641⟩⟩,⟨⟨Z758,(R (R (R Z4857 u78 78) u103 103) u126 126),Z758,Z758⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5456 u91 91) u103 103),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u53 Z2721 53),Z6829,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3868,(R Z7656 u46 46),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4214,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1062 117),(R (R Z5002 u15 15) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,(R (R Z5713 u103 103) u120 120),Z1924,Z1924⟩,⟨(R u57 Z3011 57),Z7068,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4538 u103 103) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1207 u32 32),(R Z5156 u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2145,Z6125,Z2145,Z2145⟩,⟨Z3472,Z7248,Z3472,Z3472⟩⟩,⟨⟨Z599,(R Z4770 u78 78),Z599,Z599⟩,⟨(R u96 Z1431 96),Z5332,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2347 u111 111),Z6732,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3696,Z7448,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4897 u78 78) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,(R (R Z5486 u91 91) u126 126),Z1659,Z1659⟩,⟨(R u117 Z2744 117),Z6864,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨(R (R Z3976 u15 15) u78 78),(R Z7714 u46 46),(R (R Z3976 u15 15) u78 78),(R (R Z3976 u15 15) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3992 u78 78) u91 91),Z7742,(R u1 Z8 1)⟩,⟨(R Z887 u50 50),(R Z4905 u15 15),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u65 Z1698 65),(R (R (R Z5504 u91 91) u120 120) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2753,Z6886,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z182 1),(R Z4246 u126 126),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1076,(R (R (R Z5010 u15 15) u103 103) u126 126),Z1076,Z1076⟩,⟨(R Z1948 u46 46),(R (R Z5721 u103 103) u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z3039 121),Z7073,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4554,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1219 96),(R Z5168 u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2166,(R Z6153 u46 46),Z2166,Z2166⟩,⟨Z3495,Z7259,Z3495,Z3495⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4780 u78 78) u120 120),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1461,(R Z5359 u120 120),Z1461,Z1461⟩,⟨(R (R Z2399 u78 78) u126 126),Z6737,(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,⟨Z3719,(R Z7457 u46 46),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4048 u78 78) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,(R Z4928 u15 15),Z938,Z938⟩,⟨Z1760,(R (R Z5540 u103 103) u126 126),Z1760,Z1760⟩,⟨(R u53 Z2820 53),Z6939,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z248,(R (R Z4326 u91 91) u103 103),Z248,Z248⟩,⟨Z1110,(R (R Z5047 u15 15) u120 120),Z1110,Z1110⟩,⟨Z1972,(R Z5764 u120 120),Z1972,Z1972⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7114 u46 46),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z464,(R Z4634 u120 120),Z464,Z464⟩,⟨Z1299,(R (R Z5218 u91 91) u120 120),Z1299,Z1299⟩,⟨Z2193,(R Z6333 u46 46),Z2193,Z2193⟩,⟨Z3564,(R Z7328 u46 46),Z3564,Z3564⟩⟩,⟨⟨Z654,(R (R Z4804 u78 78) u91 91),Z654,Z654⟩,⟨Z1500,(R Z5389 u127 127),Z1500,Z1500⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6768,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3754,Z7525,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4089 u15 15),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4952 u15 15) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),(R Z5577 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2928 57),(R Z6978 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z310,Z4382,Z310,Z310⟩,⟨Z1132,(R Z5086 u126 126),Z1132,Z1132⟩,⟨Z2046,(R Z5830 u126 126),Z2046,Z2046⟩,⟨Z3373,(R Z7163 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z532,(R (R Z4730 u126 126) u127 127),Z532,Z532⟩,⟨Z1329,(R Z5260 u103 103),Z1329,Z1329⟩,⟨(R Z2238 u111 111),Z6533,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3603,Z7405,Z3603,Z3603⟩⟩,⟨⟨Z739,(R Z4839 u78 78),Z739,Z739⟩,⟨(R (R Z1551 u78 78) u126 126),(R (R Z5430 u91 91) u127 127),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2658,Z6798,Z2658,Z2658⟩,⟨Z3833,(R Z7601 u46 46),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4134,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1027 53),(R (R Z4975 u15 15) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1865 u116 116),(R Z5678 u126 126),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2952 57),Z7048,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4510 u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1177,(R Z5114 u127 127),Z1177,Z1177⟩,⟨(R u121 Z2115 121),Z6009,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3425,Z7219,Z3425,Z3425⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4753 u78 78) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1363,(R (R Z5308 u120 120) u126 126),Z1363,Z1363⟩,⟨(R u112 Z2281 112),Z6716,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3649,Z7429,Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R Z4866 u78 78) u126 126),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5464 u91 91),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u53 Z2728 53),Z6839,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3877,Z7673,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4007 u78 78) u103 103),(R Z7759 u46 46),(R u1 Z13 1)⟩,⟨Z892,(R Z4912 u15 15),Z892,Z892⟩,⟨Z1723,Z5522,Z1723,Z1723⟩,⟨(R u53 Z2761 53),Z6891,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4266,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1088,(R Z5016 u15 15),Z1088,Z1088⟩,⟨Z1955,(R (R Z5728 u103 103) u120 120),Z1955,Z1955⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7078 u46 46),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4582 u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z5186 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2178,(R Z6217 u46 46),Z2178,Z2178⟩,⟨Z3503,Z7278,Z3503,Z3503⟩⟩,⟨⟨Z638,(R Z4787 u78 78),Z638,Z638⟩,⟨Z1472,(R Z5365 u103 103),Z1472,Z1472⟩,⟨(R u47 Z2418 47),Z6742,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3729,(R Z7464 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4054 u15 15),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z944,(R (R Z4935 u15 15) u126 126),Z944,Z944⟩,⟨Z1787,Z5546,Z1787,Z1787⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),Z6946,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z264,(R Z4335 u91 91),Z264,Z264⟩,⟨Z1116,(R (R (R Z5053 u15 15) u120 120) u127 127),Z1116,Z1116⟩,⟨Z1976,(R (R Z5784 u120 120) u126 126),Z1976,Z1976⟩,⟨Z3323,Z7123,Z3323,Z3323⟩⟩,⟨⟨(R Z488 u78 78),(R Z4646 u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1310,(R Z5224 u103 103),Z1310,Z1310⟩,⟨Z2198,Z6381,Z2198,Z2198⟩,⟨Z3570,(R Z7349 u46 46),Z3570,Z3570⟩⟩,⟨⟨Z660,(R (R (R Z4811 u78 78) u91 91) u126 126),Z660,Z660⟩,⟨Z1508,(R Z5410 u126 126),Z1508,Z1508⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6774,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3789,Z7567,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4103 u15 15),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u52 (R u4 Z986 4) 52),(R (R Z4957 u15 15) u91 91),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u4 Z1831 4),(R (R Z5583 u120 120) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2933 121),Z6996,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z330 u103 103),Z4392,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1146,(R Z5093 u91 91),Z1146,Z1146⟩,⟨(R u112 Z2067 112),(R (R Z5837 u126 126) u127 127),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3384,Z7189,Z3384,Z3384⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4735 u15 15) u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1336,Z5269,Z1336,Z1336⟩,⟨Z2242,Z6549,Z2242,Z2242⟩,⟨Z3613,Z7412,Z3613,Z3613⟩⟩,⟨⟨Z748,(R (R Z4847 u78 78) u126 126),Z748,Z748⟩,⟨Z1568,(R Z5446 u91 91),Z1568,Z1568⟩,⟨(R (R Z2662 u113 113) u116 116),Z6809,(R (R Z2662 u113 113) u116 116),(R (R Z2662 u113 113) u116 116)⟩,⟨Z3841,Z7643,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4182 u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),(R Z4992 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1885 53),(R Z5686 u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7056,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4518 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1181,(R Z5137 u127 127),Z1181,Z1181⟩,⟨(R u121 Z2123 121),Z6069,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3445,Z7228,Z3445,Z3445⟩⟩,⟨⟨(R u68 Z583 68),(R Z4758 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1396,(R (R Z5316 u91 91) u103 103),Z1396,Z1396⟩,⟨(R Z2320 u46 46),Z6720,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3675,Z7437,Z3675,Z3675⟩⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R (R Z4874 u78 78) u126 126),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5473 u91 91),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u53 Z2735 53),Z6843,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3881,Z7692,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4036 u78 78) u120 120),(R Z7799 u46 46),(R u1 Z17 1)⟩,⟨(R u114 Z899 114),(R (R Z4919 u15 15) u126 126),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1738 u50 50),(R Z5528 u120 120),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z6904,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4298 u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1099,(R Z5021 u15 15),Z1099,Z1099⟩,⟨Z1962,(R (R Z5746 u103 103) u127 127),Z1962,Z1962⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7091 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4590,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),Z5194,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2183,(R Z6277 u46 46),Z2183,Z2183⟩,⟨Z3531,Z7296,Z3531,Z3531⟩⟩,⟨⟨Z644,(R Z4791 u78 78),Z644,Z644⟩,⟨Z1481,(R (R Z5372 u103 103) u127 127),Z1481,Z1481⟩,⟨(R u112 Z2491 112),Z6751,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3735,Z7474,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4060 u15 15),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z964 u91 91),(R Z4940 u15 15),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1791,Z5554,Z1791,Z1791⟩,⟨(R u57 Z2916 57),Z6961,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z277,(R (R Z4355 u91 91) u120 120),Z277,Z277⟩,⟨Z1122,(R Z5069 u120 120),Z1122,Z1122⟩,⟨(R u47 Z1995 47),(R Z5792 u120 120),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z3341,Z7131,Z3341,Z3341⟩⟩,⟨⟨Z493,(R Z4704 u126 126),Z493,Z493⟩,⟨Z1316,Z5230,Z1316,Z1316⟩,⟨Z2219,Z6453,Z2219,Z2219⟩,⟨Z3583,(R Z7366 u46 46),Z3583,Z3583⟩⟩,⟨⟨Z669,(R Z4816 u78 78),Z669,Z669⟩,⟨Z1518,(R (R Z5417 u126 126) u127 127),Z1518,Z1518⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u116 116),Z6782,(R (R u114 (R Z2607 u113 113) 114) u116 116),(R (R u114 (R Z2607 u113 113) 114) u116 116)⟩,⟨Z3806,Z7578,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4114 u15 15) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4964 u15 15) u91 91) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z5658 u103 103),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u121 Z2938 121),Z7010,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4408 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1160,(R (R Z5100 u91 91) u126 126),Z1160,Z1160⟩,⟨(R u57 Z2086 57),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3412,Z7194,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4740 u15 15) u78 78) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1340,Z5277,Z1340,Z1340⟩,⟨(R u60 Z2256 60),(R Z6585 u46 46),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3635,Z7416,Z3635,Z3635⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4851 u78 78) u103 103),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u96 Z1582 96),(R (R Z5453 u91 91) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u60 (R u52 Z2683 52) 60),Z6820,(R u60 (R u52 Z2683 52) 60),(R u60 (R u52 Z2683 52) 60)⟩,⟨Z3860,Z7647,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4194 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1056 117),(R (R Z4998 u15 15) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),(R (R Z5707 u126 126) u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7062,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4524 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1198,(R (R Z5147 u103 103) u127 127),Z1198,Z1198⟩,⟨Z2136,Z6113,Z2136,Z2136⟩,⟨Z3469,Z7238,Z3469,Z3469⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4766 u78 78) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u60 Z1409 60),Z5328,(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R Z2344 u111 111),Z6726,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3691,Z7444,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4881 u78 78) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5480 u91 91) u127 127),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u117 Z2740 117),Z6858,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3886,Z7706,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4044 u78 78) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z908 114),(R Z4923 u15 15),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1749,(R Z5533 u103 103),Z1749,Z1749⟩,⟨(R u53 Z2809 53),Z6934,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z228,(R Z4312 u127 127),Z228,Z228⟩,⟨Z1103,(R Z5031 u15 15),Z1103,Z1103⟩,⟨Z1967,Z5753,Z1967,Z1967⟩,⟨(R Z3180 u64 64),Z7108,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z453,(R Z4618 u127 127),Z453,Z453⟩,⟨(R u121 Z1280 121),(R (R Z5211 u91 91) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,Z6313,Z2187,Z2187⟩,⟨Z3547,Z7302,Z3547,Z3547⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4799 u78 78) u91 91),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1496,(R Z5381 u127 127),Z1496,Z1496⟩,⟨(R u112 Z2495 112),(R Z6760 u46 46),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3741,Z7502,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4068 u15 15),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z969 u91 91),(R Z4947 u15 15),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1813 u103 103),Z5561,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u57 Z2921 57),(R Z6967 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4367 u91 91) u127 127),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1126,(R Z5077 u103 103),Z1126,Z1126⟩,⟨Z2033,(R Z5810 u127 127),Z2033,Z2033⟩,⟨Z3355,(R Z7141 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4716 u120 120) u126 126),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1322,Z5248,Z1322,Z1322⟩,⟨Z2230,Z6493,Z2230,Z2230⟩,⟨Z3593,(R Z7388 u46 46),Z3593,Z3593⟩⟩,⟨⟨Z732,(R (R Z4822 u78 78) u120 120),Z732,Z732⟩,⟨(R u96 Z1527 96),(R Z5423 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z6787,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,⟨Z3827,Z7591,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4119 u15 15) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),(R Z4969 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),(R Z5670 u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7041,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4420 u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1172,Z5107,Z1172,Z1172⟩,⟨(R u57 Z2099 57),Z5969,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3418,Z7202,Z3418,Z3418⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4746 u15 15) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1349,(R Z5290 u126 126),Z1349,Z1349⟩,⟨Z2272,Z6653,Z2272,Z2272⟩,⟨Z3642,Z7423,Z3642,Z3642⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4858 u78 78) u103 103) u127 127),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5459 u91 91) u103 103),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u53 Z2722 53),Z6831,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3873,Z7661,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z175,Z4218,Z175,Z175⟩,⟨(R u117 Z1064 117),(R (R Z5003 u15 15) u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,(R (R Z5715 u103 103) u126 126),Z1937,Z1937⟩,⟨(R u57 Z3012 57),Z7069,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z384,(R (R Z4539 u103 103) u120 120),Z384,Z384⟩,⟨(R Z1208 u32 32),Z5157,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2151,Z6129,Z2151,Z2151⟩,⟨Z3475,Z7250,Z3475,Z3475⟩⟩,⟨⟨Z609,(R (R Z4773 u78 78) u103 103),Z609,Z609⟩,⟨(R u96 Z1432 96),Z5335,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u112 Z2375 112),Z6733,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3707,(R Z7449 u46 46),Z3707,Z3707⟩⟩,⟨⟨(R Z859 u113 113),(R (R (R Z4899 u78 78) u120 120) u126 126),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u1 Z1663 1),(R (R Z5487 u91 91) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2745 117),(R Z6865 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨(R Z3978 u78 78),(R Z7719 u46 46),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31372 ok31372)
