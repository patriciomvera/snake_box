import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s30279 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539303) (lf 999920076306759742) (lf 90117)) (node (lf 2751782949) (lf 8486484153190006341676) (lf 2751782949) (lf 2751782949)) (node (lf 97926681079912863791333380) (lf 1022431474018287628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 892973) (lf 140751985016844) (lf 892973) (lf 892973))) (node (node (lf 1646761) (lf 837765197128482862) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 6863008549512073887796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629901) (lf 124804905009178) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859763) (lf 972891878654083092) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 963882479369502796) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 963870383869182006) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564262040) (lf 96763667513392) (lf 14564262040) (lf 14564262040)) (node (lf 3293449) (lf 120959030247456) (lf 3293449) (lf 3293449))) (node (node (lf 14765211796) (lf 1144039658134208519) (lf 14765211796) (lf 14765211796)) (node (lf 11584834534455803985946) (lf 119861129461846) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9076870067985174806694) (lf 140750776721478) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211577) (lf 936845484885508144) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1204359) (lf 3506547) (lf 140752388292702) (lf 1204359)) (node (lf 15637749925) (lf 8412526041208705155118) (lf 15637749925) (lf 15637749925)) (node (lf 127008023060679) (lf 1022421578547707918) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114734831) (lf 1153011674090078222) (lf 17114734831) (lf 17114734831))) (node (node (lf 1155085) (lf 918833288956182580) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 8855355988668131672116) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912656949392) (lf 6644269088) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114783975) (lf 118757322620950) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517546404981246148614) (lf 15301927012) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65425170178103) (lf 8855355991966666555450) (lf 65425170178103) (lf 65425170178103)) (node (lf 14832853197) (lf 1022431476971077688) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 122060555403296) (lf 3277077) (lf 3277077))) (node (node (lf 122058542629014) (lf 139646433427463) (lf 122058542629014) (lf 122058542629014)) (node (lf 69823216705583) (lf 15436021862) (lf 69823216705583) (lf 69823216705583)) (node (lf 108807751456828358694338600) (lf 127558584303720) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3350935) (lf 891813885987225656) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 12550758563) (lf 837765196256067630) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 1022425976996937748) (lf 15638012103) (lf 15638012103)) (node (lf 141303419347153) (lf 1153025967741452302) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11745239183) (lf 918834388467810358) (lf 11745239183) (lf 11745239183)) (node (lf 11879702673) (lf 9371927873127721943092) (lf 11879702673) (lf 11879702673)) (node (lf 981902380672499858) (lf 138004279394336) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3113068) (lf 1153012774407028762) (lf 3113068) (lf 3113068))) (node (node (lf 12416393367) (lf 981902375437156438) (lf 12416393367) (lf 12416393367)) (node (lf 135802505322663) (lf 8855419042361449857082) (lf 135802505322663) (lf 135802505322663)) (node (lf 1859683) (lf 15235481660) (lf 1859683) (lf 1859683)) (node (lf 3293473) (lf 140748494700580) (lf 3293473) (lf 3293473))) (node (node (lf 29140078370853) (lf 100067101294636) (lf 29140078370853) (lf 29140078370853)) (node (lf 140200551866551) (lf 9372026971011221946454) (lf 140200551866551) (lf 140200551866551)) (node (lf 892971) (lf 666609714691473420) (lf 892971) (lf 892971)) (node (lf 3178833) (lf 140752253812792) (lf 3178833) (lf 3178833)))) (node (node (node (lf 335897) (lf 918828890909671468) (lf 335897) (lf 335897)) (node (lf 95119232770189) (lf 963865985822670894) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 124804636573718) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 140747420729364) (lf 811091) (lf 811091))) (node (node (lf 14026940559) (lf 12483338298) (lf 14026940559) (lf 14026940559)) (node (lf 12148170899) (lf 112162400469046) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1022413883576811558) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445881521099733975230) (lf 882802288551657504) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1794203) (lf 1080983766262743130) (lf 1794203) (lf 1794203)) (node (lf 11511025036863824265240) (lf 8412679180088710447180) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9003074085041039229124) (lf 124809335259198) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522861) (lf 936839987327369254) (lf 3522861) (lf 3522861))) (node (node (lf 8412526040113556504708) (lf 8412634126500250615852) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140750240546992) (lf 1022395190134030348) (lf 140750240546992) (lf 140750240546992)) (node (lf 1958059) (lf 990883186882166796) (lf 1958059) (lf 1958059)) (node (lf 3490139) (lf 127557845188668) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286727) (lf 3342697) (lf 7674737355146901635140) (lf 286727)) (node (lf 3288670245) (lf 8486529189186280128556) (lf 3288670245) (lf 3288670245)) (node (lf 125907840344261) (lf 1022439170599796748) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175177901) (lf 1153003977508569102) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812045835) (lf 963865986695086126) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510375) (lf 9371765743541136310324) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 124809066528794) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443539636) (lf 118757322391574) (lf 16443539636) (lf 16443539636))) (node (node (lf 7748434236364146507923) (lf 112159112495180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 981884782378696758) (lf 134702591025301) (lf 134702591025301)) (node (lf 1558297154224275530) (lf 936845486160740400) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244301) (lf 999906875724562464) (lf 3244301) (lf 3244301))) (node (node (lf 10403111055) (lf 126452763656294) (lf 10403111055) (lf 10403111055)) (node (lf 1126004372998078618) (lf 14362280022) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57731273498697) (lf 124809335406672) (lf 57731273498697) (lf 57731273498697)) (node (lf 3326265) (lf 1153025970023153712) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1335435) (lf 3424633) (lf 1153049062854688862) (lf 1335435)) (node (lf 1400875) (lf 7896026214343152943150) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 1130517865209397262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114718383) (lf 1153012773601722382) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887797121270329483268) (lf 1026919680013271092) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62125695688749) (lf 119858847760436) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080978823225868432) (lf 138001460477984) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16577781943) (lf 1153035863883120662) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 15436144742) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855654) (lf 119859250413626) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523604059) (lf 1130525564609478712) (lf 8523604059) (lf 8523604059)) (node (lf 3211543) (lf 747687702123823140) (lf 3211543) (lf 3211543))) (node (node (lf 158331889188880) (lf 8412499018511429255212) (lf 158331889188880) (lf 158331889188880)) (node (lf 12819325111) (lf 17046683768) (lf 12819325111) (lf 12819325111)) (node (lf 132506789404873) (lf 124809469722718) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227973) (lf 999900278654730296) (lf 3227973) (lf 3227973)))) (node (node (node (lf 122887) (lf 3473791) (lf 122887) (lf 122887)) (node (lf 33538393350181) (lf 8412634127599762243630) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564335817) (lf 124809334915092) (lf 14564335817) (lf 14564335817)) (node (lf 141303419314353) (lf 972891878251429902) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1140973581) (lf 963870384741597238) (lf 1140973581) (lf 1140973581)) (node (lf 16174686381) (lf 9371972909123995729972) (lf 16174686381) (lf 16174686381)) (node (lf 186922480205844) (lf 1022413883442593828) (lf 186922480205844) (lf 186922480205844)) (node (lf 25502253116) (lf 140747823611930) (lf 25502253116) (lf 25502253116))) (node (node (lf 14564139161) (lf 1026938369496236039) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651925158) (lf 8855464078357723643962) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 811043) (lf 124809468690492) (lf 811043) (lf 811043)) (node (lf 3195173) (lf 1153035864822644772) (lf 3195173) (lf 3195173))) (node (node (lf 88255274414891845003001860) (lf 9371765739143089799212) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 9371972930014716657754) (lf 12819292335) (lf 12819292335)) (node (lf 811083) (lf 693631310576697356) (lf 811083) (lf 811083)) (node (lf 3375445) (lf 936856480001851452) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1253511) (lf 981879285692973100) (lf 1253511) (lf 1253511)) (node (lf 130303739076749) (lf 8855419035764380090414) (lf 130303739076749) (lf 130303739076749)) (node (lf 12248998395249496195084) (lf 1130517865746268182) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056437) (lf 747678906030800916) (lf 2056437) (lf 2056437))) (node (node (lf 936845489248256140) (lf 981886982274367546) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12550824099) (lf 918834387595395126) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068439) (lf 124805710315558) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249059056) (lf 140749299908640) (lf 17249059056) (lf 17249059056))) (node (node (lf 14698111115) (lf 1144034161046044762) (lf 14698111115) (lf 14698111115)) (node (lf 11511308765289616048152) (lf 8412697194487219961932) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9003074083391570215076) (lf 1130517868833275972) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178801) (lf 140748628918310) (lf 3178801) (lf 3178801))) (node (node (lf 88858040197222780681601030) (lf 125355869110316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13356277955) (lf 124803965255692) (lf 13356277955) (lf 13356277955)) (node (lf 2056363) (lf 972874285930905612) (lf 2056363) (lf 2056363)) (node (lf 3440993) (lf 1044957166320730172) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286739) (lf 3408241) (lf 120960776274000) (lf 286739)) (node (lf 7046832169) (lf 9371981911925203976236) (lf 7046832169) (lf 7046832169)) (node (lf 1026932878448541828) (lf 140754333827084) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1957999) (lf 78069352366094) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 1026916381612605486) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221927) (lf 8412553066105004310580) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965261) (lf 124805575901216) (lf 7583965261) (lf 7583965261)) (node (lf 8121147479) (lf 1153011674626949142) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268876947) (lf 1144026463994478599) (lf 10268876947) (lf 10268876947)) (node (lf 1098979476296319124) (lf 9371972910223507357750) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610379350227) (lf 1130525564072607792) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211535) (lf 999907975236206624) (lf 3211535) (lf 3211535))) (node (node (lf 14966546575) (lf 1144040757645852679) (lf 14966546575) (lf 14966546575)) (node (lf 33539064504365) (lf 131956025983066) (lf 33539064504365) (lf 33539064504365)) (node (lf 66528037642341) (lf 1130531063778312272) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473723) (lf 972891880533131312) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 3959775243) (lf 8855256906177794457646) (lf 3959775243) (lf 3959775243)) (node (lf 5436416071) (lf 124804502126612) (lf 5436416071) (lf 5436416071)) (node (lf 13577312605488510992432) (lf 1153018271159943182) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11611021453) (lf 1035926879402246196) (lf 11611021453) (lf 11611021453)) (node (lf 11215841098488869093392) (lf 12080578612) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 680003) (lf 124808529051680) (lf 680003) (lf 680003)) (node (lf 206716307161192) (lf 140752253534230) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1253401) (lf 16107233392) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 12483231802) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967070935) (lf 107758783856700) (lf 14967070935) (lf 14967070935)) (node (lf 3326231) (lf 8560081973902582349860) (lf 3326231) (lf 3326231))) (node (node (lf 11208532131) (lf 6862999537914772619308) (lf 11208532131) (lf 11208532131)) (node (lf 12819292335) (lf 981902374564741206) (lf 12819292335) (lf 12819292335)) (node (lf 1080992019110461608) (lf 1130531064717836382) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3211591) (lf 1153029269094957112) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1171591) (lf 112159246352389) (lf 1171591) (lf 1171591)) (node (lf 59927477723149) (lf 119858445107246) (lf 59927477723149) (lf 59927477723149)) (node (lf 6107537483) (lf 140752723279892) (lf 6107537483) (lf 6107537483)) (node (lf 9445818464107210014896) (lf 1044953870336065550) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214731789) (lf 1026920779524898870) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1080962874669400116) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 1022421580024102948) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1720444884563509310) (lf 120960775831578) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 50031738707979) (lf 1080981567373705302) (lf 50031738707979) (lf 50031738707979)) (node (lf 9076653868811560468630) (lf 117661435084876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859747) (lf 17180680252) (lf 1859747) (lf 1859747)) (node (lf 3162407) (lf 972874287675736102) (lf 3162407) (lf 3162407))) (node (node (lf 125905692565667) (lf 8043618180232095678508) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819308721) (lf 9372026973210245202010) (lf 12819308721) (lf 12819308721)) (node (lf 1958125) (lf 891789696731185164) (lf 1958125) (lf 1958125)) (node (lf 3359063) (lf 1044943972181000252) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1253509) (lf 1080958477495304236) (lf 1253509) (lf 1253509)) (node (lf 1062946280693907596) (lf 8855464071760653877294) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510062301387) (lf 1044959918186889238) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056439) (lf 1153022669609173012) (lf 2056439) (lf 2056439))) (node (node (lf 3422724115) (lf 1026922976333217799) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579221) (lf 125356540198966) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076770979996205891734) (lf 1022431475763118118) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3416479) (lf 104457765879840) (lf 3416479) (lf 3416479))) (node (node (lf 12550627467) (lf 1035953267681312868) (lf 12550627467) (lf 12550627467)) (node (lf 12416622761) (lf 8855464088253328293964) (lf 12416622761) (lf 12416622761)) (node (lf 108203214782563847118798886) (lf 1130525565414785092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309873) (lf 1153035864956862502) (lf 3309873) (lf 3309873))) (node (node (lf 127005338427555) (lf 139649520484396) (lf 127005338427555) (lf 127005338427555)) (node (lf 14161600707) (lf 1022413881831981068) (lf 14161600707) (lf 14161600707)) (node (lf 7584194661) (lf 140746884087820) (lf 7584194661) (lf 7584194661)) (node (lf 3391845) (lf 1153030369009254462) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 122060556402782) (lf 1204357)) (node (lf 12416524455) (lf 6862999539014284247086) (lf 12416524455) (lf 12416524455)) (node (lf 12027664485213765386246) (lf 1022408384407977998) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8523735143) (lf 118756785520654) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 1144009971924451374) (lf 10403045515) (lf 10403045515)) (node (lf 131403384938639) (lf 7896125296833490157620) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716465226405969936) (lf 124806381305888) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523800631) (lf 828744798835245078) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 14362402902) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 9372026953419035902006) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 101161714024504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326223) (lf 140751447654432) (lf 3326223) (lf 3326223))) (node (node (lf 14966841495) (lf 1144046255204073479) (lf 14966841495) (lf 14966841495)) (node (lf 1423171021246464044) (lf 131956697071716) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 66527500738601) (lf 15235514584) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244349) (lf 999917876343980080) (lf 3244349) (lf 3244349)))) (node (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (node (lf 11611234443) (lf 7896044228741662457902) (lf 11611234443) (lf 11611234443)) (node (lf 7047094345) (lf 1022418280415428628) (lf 7047094345) (lf 7047094345)) (node (lf 141303419363537) (lf 936826793187835918) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1171471) (lf 1144013270325116980) (lf 1171471) (lf 1171471)) (node (lf 11216124826914660876304) (lf 8855401024664405458996) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134467) (lf 15235514400) (lf 14430134467) (lf 14430134467)) (node (lf 206716307046456) (lf 120956614082586) (lf 206716307046456) (lf 206716307046456))) (node (node (lf 2214797333) (lf 17046741118) (lf 2214797333) (lf 2214797333)) (node (lf 101717107859607) (lf 8855401027962940342330) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376005665) (lf 114355853721660) (lf 6376005665) (lf 6376005665)) (node (lf 3178785) (lf 8560118002699601379364) (lf 3178785) (lf 3178785))) (node (node (lf 12013854883) (lf 8043591158634331406380) (lf 12013854883) (lf 12013854883)) (node (lf 17114325167) (lf 9371972927815693402198) (lf 17114325167) (lf 17114325167)) (node (lf 1080992018976014504) (lf 7674485122781442850828) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3342663) (lf 120960776077368) (lf 3342663) (lf 3342663)))) (node (node (node (lf 139271) (lf 819749699107340332) (lf 139271) (lf 139271)) (node (lf 90673421238057828838834188) (lf 11677925422) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 1022407285433204758) (lf 13758980235) (lf 13758980235)) (node (lf 9445818463007429755056) (lf 1153003977911222292) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5436088337) (lf 1144014369836744758) (lf 5436088337) (lf 5436088337)) (node (lf 3959840787) (lf 8412553067204515938358) (lf 3959840787) (lf 3959840787)) (node (lf 119311441748119) (lf 124809066610724) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304358887647) (lf 118758396182560) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1270064576834265098) (lf 1144031961552699399) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 66524279136297) (lf 131955086458956) (lf 66524279136297) (lf 66524279136297)) (node (lf 13134568226422340206628) (lf 1022431477373730878) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3309863) (lf 972878685722312742) (lf 3309863) (lf 3309863))) (node (node (lf 125906229502117) (lf 9371783753541599313964) (lf 125906229502117) (lf 125906229502117)) (node (lf 12752191664) (lf 1144039658134372452) (lf 12752191664) (lf 12752191664)) (node (lf 1941675) (lf 140746883858444) (lf 1941675) (lf 1941675)) (node (lf 3359067) (lf 1044949469739221052) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1384593) (lf 810743599364210734) (lf 1384593) (lf 1384593)) (node (lf 34637904994343) (lf 1035923579860729902) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724033677) (lf 1022407285701640218) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056419) (lf 999880487445430292) (lf 2056419) (lf 2056419))) (node (node (lf 5570256915) (lf 1144016568994218042) (lf 5570256915) (lf 5570256915)) (node (lf 33538661720085) (lf 139650191573046) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311374549144) (lf 1044959919260631078) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178761) (lf 14496006176) (lf 3178761) (lf 3178761))) (node (node (lf 14832328853) (lf 1080989263955099748) (lf 14832328853) (lf 14832328853)) (node (lf 34638710399003) (lf 1035940072535146572) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076870068535266394310) (lf 124809066889286) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408183) (lf 1153049059096592422) (lf 3408183) (lf 3408183))) (node (node (lf 8486322021408760414342) (lf 8855401020266358947884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6778560579) (lf 137998105018380) (lf 6778560579) (lf 6778560579)) (node (lf 893029) (lf 1153030365653811212) (lf 893029) (lf 893029)) (node (lf 3359079) (lf 120960776126526) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 155653) (lf 3228009) (lf 140752253861950) (lf 155653)) (node (lf 3288670247) (lf 8855419034664868462636) (lf 3288670247) (lf 3288670247)) (node (lf 112713432342723) (lf 1130517865075179532) (lf 112713432342723) (lf 112713432342723)) (node (lf 7315497005) (lf 1044956069225103372) (lf 7315497005) (lf 7315497005))) (node (node (lf 7379454317793767374980) (lf 918829990421299246) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957880799342247591950) (lf 100067638165556) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132676) (lf 1022424877887946778) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1728691) (lf 999917874464931860) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 963882479503720524) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 9371909859828724056118) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 124806381404208) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 140750239547424) (lf 3326217) (lf 3326217))) (node (node (lf 14765211788) (lf 1144039658738401380) (lf 14765211788) (lf 14765211788)) (node (lf 11584825526706189451290) (lf 125358687682646) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1908841) (lf 118761215254608) (lf 1908841) (lf 1908841)) (node (lf 3227961) (lf 118759067451440) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1335431) (lf 3252619) (lf 140753059381352) (lf 1335431)) (node (lf 12416589993) (lf 8855247898978539700270) (lf 12416589993) (lf 12416589993)) (node (lf 127008023044291) (lf 1022424877082640398) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175194287) (lf 747675607495917582) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887652990688889487364) (lf 12080685108) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715618958) (lf 918833288083767348) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080978823225868432) (lf 15234203680) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114783959) (lf 140747555176470) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256777044238889312262) (lf 15435874309) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 31339772698647) (lf 918836586618650682) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832845004) (lf 1130517868027969592) (lf 14832845004) (lf 14832845004)) (node (lf 3293461) (lf 17181671456) (lf 3293461) (lf 3293461))) (node (node (lf 122058542629006) (lf 6641611587432091074604) (lf 122058542629006) (lf 122058542629006)) (node (lf 69823216672815) (lf 139653412798566) (lf 69823216672815) (lf 69823216672815)) (node (lf 132506789404901) (lf 17181638755) (lf 132506789404901) (lf 132506789404901)) (node (lf 3547567) (lf 936849882932019256) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 12550758539) (lf 9371783754641110941742) (lf 12550758539) (lf 12550758539)) (node (lf 14027399365) (lf 1022431474555158548) (lf 14027399365) (lf 14027399365)) (node (lf 141303419347121) (lf 972886380693209102) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11745222795) (lf 918834388602028086) (lf 11745222795) (lf 11745222795)) (node (lf 16174686383) (lf 8486529193584326639668) (lf 16174686383) (lf 16174686383)) (node (lf 5570600981) (lf 17181728800) (lf 5570600981) (lf 5570600981)) (node (lf 25502253116) (lf 1153018271965249562) (lf 25502253116) (lf 25502253116))) (node (node (lf 14563877015) (lf 981902372551442439) (lf 14563877015) (lf 14563877015)) (node (lf 135802505322647) (lf 981886981401952314) (lf 135802505322647) (lf 135802505322647)) (node (lf 827491) (lf 16846094396) (lf 827491) (lf 827491)) (node (lf 3359011) (lf 1153025969217847332) (lf 3359011) (lf 3359011))) (node (node (lf 55528894341157) (lf 8043600165833586163756) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 1144031961552978006) (lf 12819325103) (lf 12819325103)) (node (lf 909411) (lf 1153002877862707212) (lf 909411) (lf 909411)) (node (lf 3211601) (lf 1153043562746331192) (lf 3211601) (lf 3211601)))) (node (node (node (lf 598057) (lf 918828891043889196) (lf 598057) (lf 598057)) (node (lf 97318390243469) (lf 9371909855430677545006) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1022424877619511318) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 7231862348601457147924) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 12482723847) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 8043699250522946633782) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415255) (lf 1022418281623388198) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445881521099197104318) (lf 936845484885409824) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12550627475) (lf 1080983766396960858) (lf 12550627475) (lf 12550627475)) (node (lf 11511308765289750364184) (lf 8486466156383682871372) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9003074085041039229092) (lf 1044959920871243838) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359023) (lf 118758396362790) (lf 3359023) (lf 3359023))) (node (node (lf 8412526040113757855876) (lf 9371864818334892130348) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17181376688) (lf 1022398488668962828) (lf 17181376688) (lf 17181376688)) (node (lf 1859787) (lf 8191102043237306908684) (lf 1859787) (lf 1859787)) (node (lf 3318163) (lf 17181638716) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3359083) (lf 1153035866970128452) (lf 155659)) (node (lf 3825541157) (lf 8855464070661142249516) (lf 3825541157) (lf 3825541157)) (node (lf 918844288368394372) (lf 1130525561656688652) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676941) (lf 693632410088325134) (lf 15906676941) (lf 15906676941))) (node (node (lf 5033271307) (lf 981880385204600878) (lf 5033271307) (lf 5033271307)) (node (lf 97318524510351) (lf 102266661453876) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 1130525562596212762) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 120956345647126) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 112159246712908) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 9371927874227233570870) (lf 134702322458773) (lf 134702322458773)) (node (lf 1558297154224275482) (lf 1022431476434206768) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293453) (lf 1044942872669356064) (lf 3293453) (lf 3293453))) (node (node (lf 12819062935) (lf 126452897874022) (lf 12819062935) (lf 12819062935)) (node (lf 1126004372998013082) (lf 139652339056726) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66528037642343) (lf 138003474939984) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359035) (lf 7674728336952530599984) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 8043600166933097791534) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575462789254) (lf 124809066430478) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1974385) (lf 7674638246268285353998) (lf 1974385) (lf 1974385))) (node (node (lf 11610988683) (lf 1026919677798285319) (lf 11610988683) (lf 11610988683)) (node (lf 62125695688745) (lf 125356405981236) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728595) (lf 124807723647008) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 120960775798806) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 16107044869) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407855638) (lf 125356808634426) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523604055) (lf 1044959920468590648) (lf 8523604055) (lf 8523604055)) (node (lf 3227927) (lf 1153012775078117412) (lf 3227927) (lf 3227927))) (node (node (lf 1335331) (lf 783720901215895596) (lf 1335331) (lf 1335331)) (node (lf 12819325103) (lf 8412697199984778100822) (lf 12819325103) (lf 12819325103)) (node (lf 132506789388489) (lf 138003609256030) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293509) (lf 140749836877880) (lf 3293509) (lf 3293509)))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 8855355985369596788782) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638077641) (lf 1022439171136667668) (lf 15638077641) (lf 15638077641)) (node (lf 132506789224625) (lf 1153035863346249742) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214731791) (lf 981884783251111990) (lf 2214731791) (lf 2214731791)) (node (lf 16174686377) (lf 8855473082258443518004) (lf 16174686377) (lf 16174686377)) (node (lf 22817570836) (lf 1022418281489170468) (lf 22817570836) (lf 22817570836)) (node (lf 2089087) (lf 1153025968546758682) (lf 2089087) (lf 2089087))) (node (node (lf 972878684850667668) (lf 1026938371845161046) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653869361651925142) (lf 9371972912422530613306) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876195) (lf 138003608223804) (lf 1876195) (lf 1876195)) (node (lf 3227941) (lf 140751985213476) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414894044227608580) (lf 7527109346167288709164) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140200551833775) (lf 8855473103149164445786) (lf 140200551833775) (lf 140200551833775)) (node (lf 811051) (lf 1153006176397639692) (lf 811051) (lf 811051)) (node (lf 3424597) (lf 140750642249788) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1384583) (lf 981879285827190828) (lf 1384583) (lf 1384583)) (node (lf 792728653582860428) (lf 981880384332185646) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12249124497688531386380) (lf 124809066496022) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007267) (lf 1153012774004375572) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 981886982408585274) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 9371864823832450269238) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 1022421580158320678) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162371) (lf 101159096746016) (lf 3162371) (lf 3162371))) (node (node (lf 14698373275) (lf 1144034161180262490) (lf 14698373275) (lf 14698373275)) (node (lf 12416639157) (lf 8855419052257054507084) (lf 12416639157) (lf 12416639157)) (node (lf 1892455) (lf 124809066872900) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 990896382766727206) (lf 3211569) (lf 3211569))) (node (node (lf 88859811084653856798556166) (lf 126455380754476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624713411) (lf 137998104789004) (lf 13624713411) (lf 13624713411)) (node (lf 1663147) (lf 1153018271025725452) (lf 1663147) (lf 1663147)) (node (lf 3490145) (lf 140752387293244) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548883) (lf 3441009) (lf 140751985573968) (lf 548883)) (node (lf 7046897705) (lf 9372026947921477763116) (lf 7046897705) (lf 7046897705)) (node (lf 1026932878649892996) (lf 1022399588314824718) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7584211047) (lf 882783596853854222) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 1080959577006932014) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155279) (lf 8855274923874838855732) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436448785) (lf 137999715434528) (lf 5436448785) (lf 5436448785)) (node (lf 8121147447) (lf 990883187553255446) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147925139) (lf 1144026464598868044) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 8855473083357955145782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610379350219) (lf 1044959919931719728) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244303) (lf 1044943972181000224) (lf 3244303) (lf 3244303))) (node (node (lf 14966841499) (lf 1144040758250029158) (lf 14966841499) (lf 14966841499)) (node (lf 4094124085) (lf 14630715482) (lf 4094124085) (lf 4094124085)) (node (lf 62129454227529) (lf 140752723771472) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506491) (lf 8560226095687728234544) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 819750797746552878) (lf 11745468587) (lf 11745468587)) (node (lf 7047028807) (lf 137998641659924) (lf 7047028807) (lf 7047028807)) (node (lf 13577312605488510795824) (lf 828740400788733966) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13758505101) (lf 1080962875541815348) (lf 13758505101) (lf 13758505101)) (node (lf 91882494582086001678942224) (lf 139650057355316) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 679955) (lf 138002668584992) (lf 679955) (lf 679955)) (node (lf 1693419988264484920) (lf 1153049058022850582) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1677910037) (lf 1089656) (lf 1677910037) (lf 1677910037)) (node (lf 101717107957911) (lf 139650460008506) (lf 101717107957911) (lf 101717107957911)) (node (lf 17114587355) (lf 124807723647036) (lf 17114587355) (lf 17114587355)) (node (lf 3162395) (lf 1153018272636338212) (lf 3162395) (lf 3162395))) (node (node (lf 11476967587) (lf 7527082324569524437036) (lf 11476967587) (lf 11476967587)) (node (lf 1564855) (lf 9371927891819419615318) (lf 1564855) (lf 1564855)) (node (lf 8855486620552901755048) (lf 140754334498910) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227975) (lf 1153030368606601272) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 783720902088310828) (lf 1237127) (lf 1237127)) (node (lf 90671650296583557193433100) (lf 125356003328046) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107521035) (lf 1022401787874983958) (lf 6107521035) (lf 6107521035)) (node (lf 8892402629997261095088) (lf 140751985033230) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3288473613) (lf 1026920777309929479) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 9372026952319524274228) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672278) (lf 1022424878559035428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1720444884026638398) (lf 140751985131546) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1270046982567772170) (lf 117656804851798) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1515577) (lf 119860458373196) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 17181728828) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 8560081975002093977638) (lf 3211559) (lf 3211559))) (node (node (lf 125906229436579) (lf 8412553061706957799468) (lf 125906229436579) (lf 125906229436579)) (node (lf 17248542905) (lf 1144034160576233562) (lf 17248542905) (lf 17248542905)) (node (lf 1941731) (lf 936825693675978764) (lf 1941731) (lf 1941731)) (node (lf 3408215) (lf 118761215098940) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1384581) (lf 94566926450732) (lf 1384581) (lf 1384581)) (node (lf 1062944631225090188) (lf 1026916380605972526) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082829) (lf 140754333909014) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 936830091722719252) (lf 2023651) (lf 2023651))) (node (node (lf 5570207763) (lf 1080966174076698682) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286629) (lf 126456051843126) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061472918) (lf 118758396682278) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3514795) (lf 107756703416352) (lf 3514795) (lf 3514795))) (node (node (lf 14698111115) (lf 1080989262411497477) (lf 14698111115) (lf 14698111115)) (node (lf 12416622745) (lf 1026932873280389196) (lf 12416622745) (lf 12416622745)) (node (lf 108203214782563297027211302) (lf 1044959921273897028) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375413) (lf 120960775929894) (lf 3375413) (lf 3375413))) (node (node (lf 127005875364007) (lf 8043744281021662281772) (lf 127005875364007) (lf 127005875364007)) (node (lf 14161633475) (lf 1022418279878557708) (lf 14161633475) (lf 14161633475)) (node (lf 925805) (lf 972881982512414732) (lf 925805) (lf 925805)) (node (lf 3424613) (lf 972891881472655422) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 127558114541672) (lf 1335429)) (node (lf 15637749927) (lf 98967723868206) (lf 15637749927) (lf 15637749927)) (node (lf 12027736542807803314182) (lf 1022418280012775438) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927727) (lf 120955808776206) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 819754097153851444) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 8043699249423435006004) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579145) (lf 138000520839200) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986798679) (lf 972878684648570902) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832446984211) (lf 14630469639) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339772796951) (lf 1144014369366933558) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029609626) (lf 124806918275128) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178773) (lf 14765719584) (lf 3178773) (lf 3178773))) (node (node (lf 14966841487) (lf 1144046255808168048) (lf 14966841487) (lf 14966841487)) (node (lf 1564735) (lf 15301804132) (lf 1564735) (lf 1564735)) (node (lf 66528037642313) (lf 16846127320) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309885) (lf 140751985311792) (lf 3309885) (lf 3309885)))) (node (node (node (lf 303109) (lf 3473789) (lf 303109) (lf 303109)) (node (lf 11745452195) (lf 8043618181331607306286) (lf 11745452195) (lf 11745452195)) (node (lf 13490512069) (lf 81370504724500) (lf 13490512069) (lf 13490512069)) (node (lf 141303419363505) (lf 118756785750030) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9961448974183116652550) (lf 1144013269854748679) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702701) (lf 9371909858729212428340) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 16846127136) (lf 14430134419) (lf 14430134419)) (node (lf 2089211) (lf 999883785980084250) (lf 2089211) (lf 2089211))) (node (node (lf 3825410069) (lf 17046683655) (lf 3825410069) (lf 3825410069)) (node (lf 135802102669463) (lf 963872582892437562) (lf 135802102669463) (lf 135802102669463)) (node (lf 23623090256) (lf 124808529051708) (lf 23623090256) (lf 23623090256)) (node (lf 3211553) (lf 1153022670682914852) (lf 3211553) (lf 3211553))) (node (node (lf 12013887651) (lf 8855247897879028072492) (lf 12013887651) (lf 12013887651)) (node (lf 2089151) (lf 8855473100950141190230) (lf 2089151) (lf 2089151)) (node (lf 909421) (lf 972855594232954892) (lf 909421) (lf 909421)) (node (lf 3440973) (lf 999917876880851000) (lf 3440973) (lf 3440973)))) (node (node (node (lf 204817) (lf 819749699241558060) (lf 204817) (lf 204817)) (node (lf 90673421238059478307602444) (lf 139649654702126) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698504387) (lf 1022408384944848918) (lf 14698504387) (lf 14698504387)) (node (lf 974947) (lf 1153006176934510612) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 1144014369970962486) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 8855274924974350483510) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 124809335046180) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304358756543) (lf 999890383049900064) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1269907) (lf 1144031962157006934) (lf 1269907) (lf 1269907)) (node (lf 66524279136281) (lf 13691191372) (lf 66524279136281) (lf 66524279136281)) (node (lf 13134568224772871192612) (lf 118760007295038) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375405) (lf 990893084231794726) (lf 3375405) (lf 3375405))) (node (node (lf 6641602578041397330052) (lf 112161729380396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140750240546992) (lf 9372026979807314968678) (lf 140750240546992) (lf 140750240546992)) (node (lf 1958115) (lf 972867688861040652) (lf 1958115) (lf 1958115)) (node (lf 3391835) (lf 140751447654460) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1646737) (lf 810743599498428462) (lf 1646737) (lf 1646737)) (node (lf 26941189316623) (lf 9371981913024715604014) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301325) (lf 1022408385213284378) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056403) (lf 140747420958740) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 13691297868) (lf 10134659219) (lf 10134659219)) (node (lf 11363464596172608782372) (lf 8412679167994082541622) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14564376728) (lf 140752723427366) (lf 14564376728) (lf 14564376728)) (node (lf 3211529) (lf 127550328635424) (lf 3211529) (lf 3211529))) (node (node (lf 14832328845) (lf 125353252028516) (lf 14832328845) (lf 14832328845)) (node (lf 33539064487963) (lf 9371981929517390020684) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076870068535266394278) (lf 124809335324742) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424567) (lf 8560118009296671146032) (lf 3424567) (lf 3424567))) (node (node (lf 8486322024707362447494) (lf 963864886311043116) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5167980613) (lf 1022421578413490188) (lf 5167980613) (lf 5167980613)) (node (lf 7315693645) (lf 8191291194421656813580) (lf 7315693645) (lf 7315693645)) (node (lf 3408231) (lf 999917877283504190) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 548869) (lf 3260777) (lf 1153043563148984382) (lf 548869)) (node (lf 3825541159) (lf 981879284820557868) (lf 3825541159) (lf 3825541159)) (node (lf 125907571876035) (lf 124809066414092) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175177957) (lf 1153049057351761932) (lf 16175177957) (lf 16175177957))) (node (node (lf 1138699) (lf 11678031918) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 8486322028001467220020) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8117504253868195217548) (lf 1022431474957811738) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224480056518695862450) (lf 140751985082388) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013723795) (lf 1035940073407561804) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 8412697182392592056374) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232909905947) (lf 1022421580829409328) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178765) (lf 891820483057057824) (lf 3178765) (lf 3178765))) (node (node (lf 120956615032972) (lf 1080990363332509798) (lf 120956615032972) (lf 120956615032972)) (node (lf 11584834533905444192282) (lf 126458199326806) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 62129454243941) (lf 124809066971216) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277113) (lf 999895880608219184) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597575) (lf 3375481) (lf 140752388325470) (lf 1597575)) (node (lf 15637815465) (lf 9371756733043346669614) (lf 15637815465) (lf 15637815465)) (node (lf 963880284776317062) (lf 1022425976594284558) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 17114718439) (lf 7305658328797149446158) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797105876965343236) (lf 963869285229969460) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959233624260750) (lf 9371864822732938641460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422757008) (lf 16844816416) (lf 131955422757008) (lf 131955422757008)) (node (lf 17114783927) (lf 990896381692985366) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282175639) (lf 15436128358) (lf 12282175639) (lf 12282175639)) (node (lf 34638307581975) (lf 9371864826031473524794) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 124809066774584) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 1044957166320730144) (lf 3326229) (lf 3326229))) (node (node (lf 122058542596238) (lf 6715398563727063498796) (lf 122058542596238) (lf 122058542596238)) (node (lf 1432213954964701230) (lf 16107110512) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 128108608659657) (lf 17181728984) (lf 128108608659657) (lf 128108608659657)) (node (lf 3178821) (lf 118759604322360) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 6862972516324592599178) (lf 112161863598126) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270277) (lf 1130517865612050452) (lf 14564270277) (lf 14564270277)) (node (lf 132507057660081) (lf 990900779202691086) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 783705509597364358) (lf 12214902838) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879686313) (lf 8855464075059188760628) (lf 11879686313) (lf 11879686313)) (node (lf 22817685572) (lf 17181925408) (lf 22817685572) (lf 22817685572)) (node (lf 3113020) (lf 1153022670011826202) (lf 3113020) (lf 3113020))) (node (node (lf 12416393365) (lf 981902375571374166) (lf 12416393365) (lf 12416393365)) (node (lf 135801968320663) (lf 9371927876426256826426) (lf 135801968320663) (lf 135801968320663)) (node (lf 843875) (lf 14764761148) (lf 843875) (lf 843875)) (node (lf 3424547) (lf 1153029267752779812) (lf 3424547) (lf 3424547))) (node (node (lf 88253503491431971867082756) (lf 8855256905078282829868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551866543) (lf 8486529214475047567450) (lf 140200551866543) (lf 140200551866543)) (node (lf 909387) (lf 8191029985643268849676) (lf 909387) (lf 909387)) (node (lf 3244369) (lf 936853181466918972) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605869320014184452) (lf 11543814188) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577765) (lf 8412697177994545545262) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 1022425977131155478) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 990882087907393556) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14026940557) (lf 12483354682) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 8412634131997808754742) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631447) (lf 1130504672680280102) (lf 122609976631447) (lf 122609976631447)) (node (lf 9408965512754617893054) (lf 118759067353120) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14698111123) (lf 119855693889626) (lf 14698111123) (lf 14698111123)) (node (lf 94300641405253634983526424) (lf 8855401037858544992332) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8707908163813707907236) (lf 1022425980218163268) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457327) (lf 120957419618342) (lf 3457327) (lf 3457327))) (node (node (lf 1368103) (lf 117659287601196) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 1022399588180606988) (lf 1597507) (lf 1597507)) (node (lf 1859755) (lf 1153012773467504652) (lf 1859755) (lf 1859755)) (node (lf 3375457) (lf 122060555403324) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286731) (lf 3457387) (lf 140751985492038) (lf 286731)) (node (lf 7046766629) (lf 9371972904725949218860) (lf 7046766629) (lf 7046766629)) (node (lf 8412634141899923931268) (lf 1044959917515800588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676909) (lf 1153006176531857422) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812062219) (lf 981880385338818606) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155303) (lf 7896044232040197341236) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898083468) (lf 1044959918455324698) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523817079) (lf 140747554947094) (lf 8523817079) (lf 8523817079))) (node (node (lf 3556974613) (lf 1144026463994478597) (lf 3556974613) (lf 3556974613)) (node (lf 828761849185206420) (lf 8486529194683838267446) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1558297154224209946) (lf 124809066709040) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326221) (lf 140750642249760) (lf 3326221) (lf 3326221))) (node (node (lf 14966546583) (lf 1144040757645852677) (lf 14966546583) (lf 14966546583)) (node (lf 1126002723126591642) (lf 125358956118106) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66527500755017) (lf 1130525566220091472) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391803) (lf 7674737344151785357360) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 8412535048407959912494) (lf 3959791659) (lf 3959791659)) (node (lf 1646665) (lf 1044959917650018318) (lf 1646665) (lf 1646665)) (node (lf 62129454063665) (lf 972874286065123342) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13758472331) (lf 1026919680147488820) (lf 13758472331) (lf 13758472331)) (node (lf 62125695672361) (lf 126455917625396) (lf 62125695672361) (lf 62125695672361)) (node (lf 712787) (lf 138001863180320) (lf 712787) (lf 712787)) (node (lf 1144050110474928310) (lf 140751985098774) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14429905047) (lf 16107217008) (lf 14429905047) (lf 14429905047)) (node (lf 93696104703966975552176150) (lf 126456320278586) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 69825364451415) (lf 140752723574840) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277079) (lf 6789194542823244169252) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 9371729710346070769708) (lf 2617548835) (lf 2617548835)) (node (lf 1564859) (lf 8486484176279750525014) (lf 1564859) (lf 1564859)) (node (lf 132506789388457) (lf 127558584336488) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342661) (lf 972881985465204792) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 33538393350157) (lf 9371864819434403758126) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638143177) (lf 1130525562193559572) (lf 15638143177) (lf 15638143177)) (node (lf 141303419117745) (lf 120960775733262) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3288473615) (lf 981884783385329718) (lf 3288473615) (lf 3288473615)) (node (lf 16174686353) (lf 1035926878395613236) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 90166597746724) (lf 1761367) (lf 1761367)) (node (lf 1720444884563640414) (lf 972891879056736282) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269787) (lf 1035945571099918422) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 9372026955618059157562) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1892579) (lf 127550328954940) (lf 1892579) (lf 1892579)) (node (lf 3260709) (lf 1153043561404153892) (lf 3260709) (lf 3260709))) (node (node (lf 99517145063587) (lf 102266124582956) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325175) (lf 1035947769116541018) (lf 17114325175) (lf 17114325175)) (node (lf 614443) (lf 76969840738316) (lf 614443) (lf 614443)) (node (lf 3473749) (lf 936857579513495612) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1646727) (lf 1026915281966759980) (lf 1646727) (lf 1646727)) (node (lf 1062946280693907620) (lf 9371927869829187059758) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12249124496039062568972) (lf 124809334931478) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007251) (lf 1153018271562596372) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 1026922976333217797) (lf 1543675923) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 117659958689846) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8191327264458147414166) (lf 1022424878693253158) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 118759604289568) (lf 3195139) (lf 3195139))) (node (node (lf 12550627475) (lf 1035953267547095140) (lf 12550627475) (lf 12550627475)) (node (lf 12416639145) (lf 9371927886321861476428) (lf 12416639145) (lf 12416639145)) (node (lf 65427989127207) (lf 124809335308356) (lf 65427989127207) (lf 65427989127207)) (node (lf 3244337) (lf 1153025969352065062) (lf 3244337) (lf 3244337))) (node (node (lf 88859811120682653817520134) (lf 131952938975276) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161584323) (lf 1022407284762116108) (lf 14161584323) (lf 14161584323)) (node (lf 9224444023323630321834) (lf 1153022669072302092) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3514795) (lf 140753058463804) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 140752254009424) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 1144008871808794668) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 124804099473422) (lf 1630279) (lf 1630279)) (node (lf 8523751535) (lf 891790796242812942) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476770955) (lf 95666438078510) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221903) (lf 9371783757939645825076) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965257) (lf 124805710135328) (lf 7583965257) (lf 7583965257)) (node (lf 8523800679) (lf 1153012774138593302) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147957909) (lf 14362386518) (lf 12147957909) (lf 12147957909)) (node (lf 1098977826827436180) (lf 1035927977907241014) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610379350171) (lf 140752723509296) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260687) (lf 140750776483872) (lf 3260687) (lf 3260687))) (node (node (lf 12819030159) (lf 1144046255204073477) (lf 12819030159) (lf 12819030159)) (node (lf 4094124077) (lf 139652607492186) (lf 4094124077) (lf 4094124077)) (node (lf 62129454227497) (lf 140754334384208) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522875) (lf 1153035865627951152) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 11611234467) (lf 9371765740242601426990) (lf 11611234467) (lf 11611234467)) (node (lf 5436416069) (lf 1022407285298987028) (lf 5436416069) (lf 5436416069)) (node (lf 132507192074449) (lf 972878684111699982) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13758734477) (lf 98964972961844) (lf 13758734477) (lf 13758734477)) (node (lf 11216124826914795126800) (lf 8043744285419708792884) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107619411) (lf 15235481632) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161144) (lf 882790193923620890) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 2214797335) (lf 983047) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091751) (lf 8043744288718243676218) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114587351) (lf 108858295500860) (lf 17114587351) (lf 17114587351)) (node (lf 3195163) (lf 828752495416639524) (lf 3195163) (lf 3195163))) (node (node (lf 12013838499) (lf 98967589650476) (lf 12013838499) (lf 12013838499)) (node (lf 17114325175) (lf 8486529212276024311894) (lf 17114325175) (lf 17114325175)) (node (lf 1049465172316979368) (lf 140753059471464) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260743) (lf 972891881070002232) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 783720902222528556) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 126455514972206) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 124804636344342) (lf 13758980291) (lf 13758980291)) (node (lf 9445818464107209818288) (lf 140752253468686) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5435957261) (lf 1080963975053443126) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 102266795671606) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419007622332438) (lf 1022425978070679588) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14093884494345342271550) (lf 140748494503968) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1270064574753816586) (lf 1144031961552699397) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 31339772813337) (lf 125358016593996) (lf 31339772813337) (lf 31339772813337)) (node (lf 57731139018789) (lf 17181925436) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 1153018272770555942) (lf 3227943) (lf 3227943))) (node (node (lf 99517413531813) (lf 8855274919476792344620) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248542897) (lf 9371981942711529554020) (lf 17248542897) (lf 17248542897)) (node (lf 2056429) (lf 118756651302924) (lf 2056429) (lf 2056429)) (node (lf 3424599) (lf 120960238354492) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646725) (lf 1144008872278605868) (lf 1646725) (lf 1646725)) (node (lf 1062946280693858444) (lf 9371972905825460846638) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121509793849485) (lf 124804904779802) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023635) (lf 118757188403220) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 102263507845178) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286613) (lf 131953610063926) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 124809335062566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3547567) (lf 108856349261856) (lf 3547567) (lf 3547567))) (node (node (lf 14698373275) (lf 1080989263820882020) (lf 14698373275) (lf 14698373275)) (node (lf 833265998702641304) (lf 9371972922318135263308) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 131407277777063) (lf 140752723673156) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424565) (lf 140751985229862) (lf 3424565) (lf 3424565))) (node (node (lf 6715398561535624495238) (lf 8412679162496524402732) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8338874188302428700867) (lf 76972458213388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584194637) (lf 1153025967607234572) (lf 7584194637) (lf 7584194637)) (node (lf 3457381) (lf 990906279982137406) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 17181671640) (lf 1597573)) (node (lf 11879653541) (lf 7896017207143898185774) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821732469624815622) (lf 78071969841166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523735087) (lf 999877188910317582) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624270987) (lf 819754097288069172) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 8412634130898297126964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579089) (lf 124806918242336) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986798647) (lf 990893083158052886) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256632912558071889926) (lf 14630838362) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638441930791) (lf 112162668904506) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224362949183415074970) (lf 138001057808440) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195157) (lf 122060286967840) (lf 3195157) (lf 3195157))) (node (node (lf 104463940632718) (lf 139646433427461) (lf 104463940632718) (lf 104463940632718)) (node (lf 34638576148527) (lf 139653278580836) (lf 34638576148527) (lf 34638576148527)) (node (lf 66528037642281) (lf 124809469689950) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162431) (lf 140752253747248) (lf 3162431) (lf 3162431)))) (node (node (node (lf 565253) (lf 3506557) (lf 565253) (lf 565253)) (node (lf 12550791339) (lf 8412553062806469427246) (lf 12550791339) (lf 12550791339)) (node (lf 14027399367) (lf 124804502355988) (lf 14027399367) (lf 14027399367)) (node (lf 132507191877809) (lf 140747018305550) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1215980696489771014) (lf 1144013270459334708) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 132503030849709) (lf 8486484157588052852788) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 138003608223776) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 140747823382554) (lf 2056411) (lf 2056411))) (node (node (lf 3825475609) (lf 17046757502) (lf 3825475609) (lf 3825475609)) (node (lf 105015642841255) (lf 9371909862027747311674) (lf 105015642841255) (lf 105015642841255)) (node (lf 23623090208) (lf 138002668585020) (lf 23623090208) (lf 23623090208)) (node (lf 3244321) (lf 118758262145060) (lf 3244321) (lf 3244321))) (node (node (lf 8338730055520019054755) (lf 9371756731943835041836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911309487) (lf 1035945570093285462) (lf 105015911309487) (lf 105015911309487)) (node (lf 893027) (lf 1152999579327774732) (lf 893027) (lf 893027)) (node (lf 3457357) (lf 140751985377336) (lf 3457357) (lf 3457357)))) (node (node (node (lf 335889) (lf 837764097616855084) (lf 335889) (lf 335889)) (node (lf 97318390292645) (lf 8412679163596036030510) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504331) (lf 1022418280549646358) (lf 14698504331) (lf 14698504331)) (node (lf 974931) (lf 81367887249428) (lf 974931) (lf 974931))) (node (node (lf 9731956877) (lf 918836587491065914) (lf 9731956877) (lf 9731956877)) (node (lf 12550840499) (lf 837769594302578742) (lf 12550840499) (lf 12550840499)) (node (lf 135804653084887) (lf 1044959919126413348) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445881521099734106334) (lf 140748628738080) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1269899) (lf 1026940570734198874) (lf 1269899) (lf 1269899)) (node (lf 66524279119913) (lf 139651667968076) (lf 66524279119913) (lf 66524279119913)) (node (lf 134705812644005) (lf 124809066823742) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440941) (lf 8560118003799113007142) (lf 3440941) (lf 3440941))) (node (node (lf 8412490009117514285188) (lf 7896125292435443646508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17181425848) (lf 1144040757646000230) (lf 17181425848) (lf 17181425848)) (node (lf 2056431) (lf 1153011673955860492) (lf 2056431) (lf 2056431)) (node (lf 3440987) (lf 14765719612) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384601) (lf 819750798618968110) (lf 1384601) (lf 1384601)) (node (lf 34637904994319) (lf 9372026949020989390894) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323533) (lf 1130494776270176282) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056371) (lf 1153025968144105492) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 13690830855) (lf 10403094675) (lf 10403094675)) (node (lf 11363464596172608782356) (lf 8486466144289054965814) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 119311374549144) (lf 140754334040102) (lf 119311374549144) (lf 119311374549144)) (node (lf 3227913) (lf 17180360736) (lf 3227913) (lf 3227913))) (node (node (lf 14832279693) (lf 1144039658134208517) (lf 14832279693) (lf 14832279693)) (node (lf 11584834534455804051498) (lf 9372026965513663807564) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8781695141208057757862) (lf 1130525565549002822) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473719) (lf 1153022671488221232) (lf 3473719) (lf 3473719))) (node (node (lf 8486322024707295297670) (lf 9371909854331165917228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6778593349) (lf 1022424876948422668) (lf 6778593349) (lf 6778593349)) (node (lf 7315693613) (lf 1153035863212032012) (lf 7315693613) (lf 7315693613)) (node (lf 3424615) (lf 1044953873557291070) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 155655) (lf 3309929) (lf 1153049060707205182) (lf 155655)) (node (lf 7046766631) (lf 9371927868729675431980) (lf 7046766631) (lf 7046766631)) (node (lf 125907840311491) (lf 124809334849548) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177933) (lf 1153002877996924942) (lf 16175177933) (lf 16175177933))) (node (node (lf 1006739467) (lf 11678048302) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 8855256909476329340980) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707800064226900869260) (lf 1130517866014703642) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443547829) (lf 1153006177068728342) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161207443) (lf 1080976069681348684) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 8855419040162426601526) (lf 134702591025317) (lf 134702591025317)) (node (lf 50033349713947) (lf 1022424879364341808) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 120959432949792) (lf 3195149) (lf 3195149))) (node (node (lf 14765162636) (lf 1080990363466727526) (lf 14765162636) (lf 14765162636)) (node (lf 1126004372998078634) (lf 131955757547606) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66527500755045) (lf 138003206504528) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309881) (lf 140749300006960) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1204363) (lf 3408249) (lf 140753059414120) (lf 1204363)) (node (lf 15637881001) (lf 100067235512366) (lf 15637881001) (lf 15637881001)) (node (lf 1035937878814244998) (lf 1022431474152505358) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911023) (lf 972868788506902542) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017446539126980612) (lf 981883683739484212) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 117659824472116) (lf 1450033) (lf 1450033)) (node (lf 131955422724240) (lf 124807320944672) (lf 131955422724240) (lf 131955422724240)) (node (lf 16577781975) (lf 1153025968278323222) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429659287) (lf 15435874311) (lf 14429659287) (lf 14429659287)) (node (lf 65425170161703) (lf 117660227125306) (lf 65425170161703) (lf 65425170161703)) (node (lf 6376087639) (lf 124809335210040) (lf 6376087639) (lf 6376087639)) (node (lf 3162391) (lf 140753058463776) (lf 3162391) (lf 3162391))) (node (node (lf 999903581216882830) (lf 6862972516317008347180) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1432213954964668462) (lf 139654083887216) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 128108608659625) (lf 17181925592) (lf 128108608659625) (lf 128108608659625)) (node (lf 3195205) (lf 120958627577912) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 8043699246124900122670) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 124809066479636) (lf 15638012101) (lf 15638012101)) (node (lf 141303419314385) (lf 1153030365788028942) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1187857) (lf 12214919222) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 1026919679140855860) (lf 11879686289) (lf 11879686289)) (node (lf 22817685524) (lf 1022408385884373028) (lf 22817685524) (lf 22817685524)) (node (lf 25502253116) (lf 118757591056410) (lf 25502253116) (lf 25502253116))) (node (node (lf 14563877013) (lf 1026938371710943318) (lf 14563877013) (lf 14563877013)) (node (lf 7010591510958326464662) (lf 8486529196882861523002) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 811075) (lf 122052435230780) (lf 811075) (lf 811075)) (node (lf 3178789) (lf 1153030367264423972) (lf 3178789) (lf 3178789))) (node (node (lf 88255274378863047984037892) (lf 819749698234925100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 8855464095949909688410) (lf 17114325179) (lf 17114325179)) (node (lf 909355) (lf 1153003977374351372) (lf 909355) (lf 909355)) (node (lf 3260753) (lf 140750239547452) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1187975) (lf 11543830572) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 8486484154289517969454) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124497688531386436) (lf 1022431474689376278) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023669) (lf 1153011674492731412) (lf 2023669) (lf 2023669))) (node (node (lf 14027202705) (lf 963872580610506759) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 8855355989767643299894) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 91266109374502) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249067249) (lf 999895880608120864) (lf 17249067249) (lf 17249067249))) (node (node (lf 12550627467) (lf 119855828107354) (lf 12550627467) (lf 12550627467)) (node (lf 11511308765289750265880) (lf 9371909871923351961676) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9003056068993060733092) (lf 1022431477776384068) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522863) (lf 1044926379994873894) (lf 3522863) (lf 3522863))) (node (node (lf 56628540203047) (lf 119858310889516) (lf 56628540203047) (lf 56628540203047)) (node (lf 4765294659) (lf 1022401787203895308) (lf 4765294659) (lf 4765294659)) (node (lf 2056395) (lf 7674638245168773726220) (lf 2056395) (lf 2056395)) (node (lf 3408225) (lf 17181671484) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 140752253927494) (lf 548875)) (node (lf 3825606697) (lf 1035922480349102124) (lf 3825606697) (lf 3825606697)) (node (lf 1026930679425286276) (lf 140752723214348) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906480301) (lf 792711602964267022) (lf 15906480301) (lf 15906480301))) (node (node (lf 5033385995) (lf 1026916381478387758) (lf 5033385995) (lf 5033385995)) (node (lf 97318524477583) (lf 8043618184630142189620) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 140754333941786) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 738672806287671318) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836929063844724740) (lf 1144026464464650316) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098979476296319140) (lf 8855464076158700388406) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1558295504352788506) (lf 124809335144496) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162383) (lf 120959567183904) (lf 3162383) (lf 3162383))) (node (node (lf 12819062927) (lf 1144040758115811430) (lf 12819062927) (lf 12819062927)) (node (lf 9224227823600260169882) (lf 126458467762266) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500754985) (lf 1044959922079203408) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440955) (lf 1153030368069730352) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 8486322024702932336686) (lf 3959808043) (lf 3959808043)) (node (lf 4899528773) (lf 140754333843470) (lf 4899528773) (lf 4899528773)) (node (lf 13577312605488510992464) (lf 990888684574605326) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 112711552835723) (lf 1035926877187244039) (lf 112711552835723) (lf 112711552835723)) (node (lf 62125695672337) (lf 131953475846196) (lf 62125695672337) (lf 62125695672337)) (node (lf 745555) (lf 124807857881120) (lf 745555) (lf 745555)) (node (lf 66528440295481) (lf 999920073622405142) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7896026202252887867526) (lf 16107044871) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730988573316399126) (lf 131953878499386) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 140202699612375) (lf 124807320944700) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293463) (lf 972874287541518372) (lf 3293463) (lf 3293463))) (node (node (lf 87650737709102135901454371) (lf 6715425585324827770924) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 17114325179) (lf 8855419057754612645974) (lf 17114325179) (lf 17114325179)) (node (lf 1080992019110461640) (lf 17181671523) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162439) (lf 990896383974686776) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 95666437472263) (lf 581639) (lf 581639)) (node (lf 33538124849165) (lf 117659421818926) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 1044959918052671508) (lf 1663051) (lf 1663051)) (node (lf 9445818464107210014928) (lf 999917874062278670) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5435957263) (lf 1026920777309929477) (lf 5435957263) (lf 5435957263)) (node (lf 8855234388183685070992) (lf 9371981916323250487348) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232641372183) (lf 124805576097828) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563640382) (lf 1153035864151556122) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 50031738707987) (lf 1080981567239487574) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651826838) (lf 1144016568390189114) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1859779) (lf 127558583386172) (lf 1859779) (lf 1859779)) (node (lf 3309861) (lf 6789194543922755797030) (lf 3309861) (lf 3309861))) (node (node (lf 99517413499043) (lf 7896044227642150830124) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325167) (lf 9371981937213971415130) (lf 17114325167) (lf 17114325167)) (node (lf 13355938164704931299370) (lf 882782497342226444) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3490133) (lf 120959567183932) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1187973) (lf 1035922479140667399) (lf 1187973) (lf 1187973)) (node (lf 8707655931444491223180) (lf 8486529190285791756334) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531337228) (lf 1130525562327777302) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007219) (lf 990893083023835156) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 1026922978548154426) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 119858981978166) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 1022425978204897318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227907) (lf 140749836845088) (lf 3227907) (lf 3227907))) (node (node (lf 14698111123) (lf 1035953265466703879) (lf 14698111123) (lf 14698111123)) (node (lf 12416639129) (lf 8486529206778466173004) (lf 12416639129) (lf 12416639129)) (node (lf 57731273252903) (lf 1022439174357893188) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260721) (lf 1153029267886997542) (lf 3260721) (lf 3260721))) (node (node (lf 88859811120685952419553286) (lf 11543707692) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13624729795) (lf 1022408384273760268) (lf 13624729795) (lf 13624729795)) (node (lf 1941613) (lf 118756651532300) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 1153029269497610302) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1153049061915164752) (lf 1138821)) (node (lf 11879653543) (lf 6715425586424339398702) (lf 11879653543) (lf 11879653543)) (node (lf 56630687899719) (lf 1022407284896333838) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584210991) (lf 936826793187606542) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 1144009971790233646) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 112162266251316) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965201) (lf 137999849668640) (lf 7583965201) (lf 7583965201)) (node (lf 8523800663) (lf 1153018271696814102) (lf 8523800663) (lf 8523800663))) (node (node (lf 810731505810817156) (lf 14362001415) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296204436) (lf 9371981917422762115126) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9224371956933029675210) (lf 140754334122032) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293455) (lf 118761215098912) (lf 3293455) (lf 3293455))) (node (node (lf 14966513807) (lf 1144046255673950320) (lf 14966513807) (lf 14966513807)) (node (lf 4094074925) (lf 126459138850916) (lf 4094074925) (lf 4094074925)) (node (lf 66527500738633) (lf 14765719651) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195197) (lf 120960776011824) (lf 3195197) (lf 3195197)))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 12550774955) (lf 102266258800686) (lf 12550774955) (lf 12550774955)) (node (lf 7047028805) (lf 1022408384810631188) (lf 7047028805) (lf 7047028805)) (node (lf 132507192074417) (lf 1153022669206519822) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7527046280383705464964) (lf 1144013269854748677) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795094032) (lf 8486466143189543338036) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698602707) (lf 16846094368) (lf 14698602707) (lf 14698602707)) (node (lf 1693419988264484920) (lf 118757590827034) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 3825410071) (lf 1106040) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091735) (lf 8412679170193105797178) (lf 105015777091735) (lf 105015777091735)) (node (lf 139652943790294) (lf 124807857881148) (lf 139652943790294) (lf 139652943790294)) (node (lf 3244315) (lf 990893084097576996) (lf 3244315) (lf 3244315))) (node (node (lf 11476983971) (lf 7896017206044386557996) (lf 11476983971) (lf 11476983971)) (node (lf 1564847) (lf 8855464093750886432854) (lf 1564847) (lf 1564847)) (node (lf 1080992019110232232) (lf 639588115048153100) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3293511) (lf 1153035866164822072) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1630343) (lf 810742499852582956) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 131953073193006) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 137998775877654) (lf 14698520779) (lf 14698520779)) (node (lf 9445818464106941382832) (lf 1153049057485979662) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3288604689) (lf 100064484589622) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 8043618185729653817398) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 1022431475628900388) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304358953183) (lf 91263491948576) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1270064576834265106) (lf 1144031962022789206) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 66524279136309) (lf 126457528238156) (lf 66524279136309) (lf 66524279136309)) (node (lf 13134568226422340206660) (lf 1022424880303865918) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3260711) (lf 828753594928267302) (lf 3260711) (lf 3260711))) (node (node (lf 125906229469349) (lf 837764096744439852) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248493745) (lf 9372026978707803340900) (lf 17248493745) (lf 17248493745)) (node (lf 1941707) (lf 999876089398689804) (lf 1941707) (lf 1941707)) (node (lf 3490135) (lf 999913472794427452) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1253521) (lf 1144008872412823596) (lf 1253521) (lf 1253521)) (node (lf 1433647) (lf 8855473078959908634670) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 137999044313114) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023603) (lf 120956211658772) (lf 2023603) (lf 2023603))) (node (node (lf 3422740499) (lf 1144016568860000314) (lf 3422740499) (lf 3422740499)) (node (lf 31339638464533) (lf 12214796342) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564376776) (lf 1022439172344627238) (lf 14564376776) (lf 14564376776)) (node (lf 3383707) (lf 114354578489376) (lf 3383707) (lf 3383707))) (node (node (lf 10403094669) (lf 1080989262411497479) (lf 10403094669) (lf 10403094669)) (node (lf 1531963) (lf 8855473095452583051340) (lf 1531963) (lf 1531963)) (node (lf 128108608413863) (lf 1130517868967493702) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473717) (lf 140752253665318) (lf 3473717) (lf 3473717))) (node (node (lf 8486285992611741450374) (lf 8486466138791496826924) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 124803965485068) (lf 1613893) (lf 1613893)) (node (lf 7584194605) (lf 990900779068473356) (lf 7584194605) (lf 7584194605)) (node (lf 3506533) (lf 1153035866567475262) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1138823) (lf 3473779) (lf 1044957173837004894) (lf 1138823)) (node (lf 12416524453) (lf 8043591159733843034158) (lf 12416524453) (lf 12416524453)) (node (lf 118210990497987) (lf 124804099702798) (lf 118210990497987) (lf 118210990497987)) (node (lf 16175194343) (lf 140747018076174) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 837768495663366196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 8486421107193269551156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131955422757064) (lf 138001057775648) (lf 131955422757064) (lf 131955422757064)) (node (lf 7986667575) (lf 1153022669743390742) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777027746147745798) (lf 15301910628) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638441930775) (lf 8412634134196832010298) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956382669815962) (lf 1022424879901212728) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227925) (lf 17181638688) (lf 3227925) (lf 3227925))) (node (node (lf 122056126677134) (lf 139646903238776) (lf 122056126677134) (lf 122056126677134)) (node (lf 69823216705591) (lf 131956831289446) (lf 69823216705591) (lf 69823216705591)) (node (lf 108807456308923179341512744) (lf 138003609223262) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309887) (lf 1153043562209460272) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1155205) (lf 3539325) (lf 1155205) (lf 1155205)) (node (lf 11745452171) (lf 8855274920576303972398) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 1022424877485293588) (lf 14564270279) (lf 14564270279)) (node (lf 132507057856689) (lf 972881982646632462) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1215997189231337478) (lf 837769595174993974) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 11879702697) (lf 8855419039062914973748) (lf 11879702697) (lf 11879702697)) (node (lf 14698569875) (lf 127558583386144) (lf 14698569875) (lf 14698569875)) (node (lf 2056379) (lf 1153011674895384602) (lf 2056379) (lf 2056379))) (node (node (lf 10268893333) (lf 981902372551442437) (lf 10268893333) (lf 10268893333)) (node (lf 105015642742935) (lf 8412697184591615311930) (lf 105015642742935) (lf 105015642742935)) (node (lf 23622975520) (lf 14496325692) (lf 23622975520) (lf 23622975520)) (node (lf 3277089) (lf 120957285400612) (lf 3277089) (lf 3277089))) (node (node (lf 1351717) (lf 6863008545114027376684) (lf 1351717) (lf 1351717)) (node (lf 12819325111) (lf 9371981935014948159574) (lf 12819325111) (lf 12819325111)) (node (lf 893003) (lf 6051198665889813790732) (lf 893003) (lf 893003)) (node (lf 3490125) (lf 999920075904106552) (lf 3490125) (lf 3490125)))) (node (node (node (lf 598033) (lf 837764097751072812) (lf 598033) (lf 598033)) (node (lf 97318390292621) (lf 8855401021365870575662) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 82470016352278) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 118757188173844) (lf 974899) (lf 974899))) (node (node (lf 11879456911) (lf 918836587625283642) (lf 11879456911) (lf 11879456911)) (node (lf 12148170915) (lf 9371783759039157452854) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 140752723410980) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445881521099734106302) (lf 96761050169376) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1532059) (lf 1035947770123173978) (lf 1532059) (lf 1532059)) (node (lf 66524279119897) (lf 8043744298613848326220) (lf 66524279119897) (lf 66524279119897)) (node (lf 128108474179749) (lf 138003206357054) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457325) (lf 882796790993616934) (lf 3457325) (lf 3457325))) (node (node (lf 8412526037914533249156) (lf 8043699245025388494892) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17181425840) (lf 16845135932) (lf 17181425840) (lf 17181425840)) (node (lf 1958091) (lf 972868788372684812) (lf 1958091) (lf 1958091)) (node (lf 3473755) (lf 122060286967868) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646745) (lf 819750798753185838) (lf 1646745) (lf 1646745)) (node (lf 34637770711055) (lf 1144009971320422446) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 84669039607834) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 7674728321559367811092) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 13691314252) (lf 12013707411) (lf 12013707411)) (node (lf 11363464594523139899412) (lf 8855401025763917086774) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 119311374549144) (lf 1022418282294476848) (lf 119311374549144) (lf 119311374549144)) (node (lf 3260681) (lf 118760006991904) (lf 3260681) (lf 3260681))) (node (node (lf 10335977612) (lf 1144039658604183652) (lf 10335977612) (lf 10335977612)) (node (lf 11584834534455804051482) (lf 1144026463994839116) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9076843046387410583718) (lf 1044959921408114758) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178809) (lf 855780690384879664) (lf 3178809) (lf 3178809))) (node (node (lf 1384489) (lf 8412697176895033917484) (lf 1384489) (lf 1384489)) (node (lf 6778626117) (lf 1022425976460066828) (lf 6778626117) (lf 6778626117)) (node (lf 893005) (lf 999917873928060940) (lf 893005) (lf 893005)) (node (lf 3457383) (lf 140751985426494) (lf 3457383) (lf 3457383)))))))
set_option maxRecDepth 524288 in
private def p30279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45e67a08e7b05ee3eaa8bbc73302a5412e117904aa14f0794153828090831b0c85388408f1714b436646f78dee1e2a8bac22f073a0df28b9c041008641823fac2fb0fea205c3bb5171807e010c15e823304dd45be0e18ccea2db080467c5157a2ae01928b5c28b05260e3a8b4c06522ae02a28b3c10d06cd459631086dea2c7187c2bd46dd8a6a1b723ecc7d910861f9429d51618c460b0c328515f902e1fd237ec8230dfa01923e2c7c500c944e60329139038945763f9882b1071456e14681f6a28f136c27081a48e4f20bc393481b906e206c3325083a28e1caa38ec8310e391c1e3839083057145664de839313b1455e8a286faa2ab03b408f51518d7645448a9c5270a522e2a8a8c6bd0d76453e5ca852b170145363c1876ca29706a484ed09d0e0d4526423877b90561dea40ec82b103a1992387c82f0e1d451e411873ca28b20c43834857872a0e4c42b514385920f8a8a0c70710621ca289fc3f7098944f62968b82a2771f2426351398e921bea3e2c6fd10461f124c1c05105491d2e411874a92ff25fc4c18082a26f038404151358292020a899c2cd0596020a898c623054144be8789036a25b12dc1f88424a257444c28e85ed097e12f411c9129846a00ca81fc15f207d449e17582e921a1437e35d862921bd449635d86a10c4a1b7a3f5c39f0fd51f5641587d4a247039c04147958f461e52890c2bb0539447e3be87ff902e1ffa858c39f21612106420878b0d9e447632f837ca2371f9c29e5119a0da20ca81cc2d70bae17542e8903906fa05341cd851f0cea1b9288bc4b50a4e142288ac6950c321b32889c5e30cfe1472866c7db2199444635f82e307520e3a887c447010540c62a6861f0bd940be24785830c9d0e3635f902f071a40c417482eb21a91cce4178732a21b1cfc37fc6ff00c940be35f85eb0482090c817478390461e0a885c15f21fd1e1e3f18786a21312d426951078c2a1b32406c6230ca9173e40685ce8dbb188436e51058c460a72869c6a30db920d635f868305d20bac869851e8de31bc441a51038bfe42fa37bc6f7220320cc36150ff8d7e08f41d5838aa1fb08f42f650bd8fb642f486650fb82be43ba87bc60f21ed43e611b90f7816a09c285ed0bd0fb143d642187d8a19b143428585c5219943ce31086e28fd71a6436847db9082211437b86f110661f6c87946f38de61faa879c50d21e316fc36050ab86a642aa877c6bf05c60efc1c444fba1c21b3227bc4f700fe13ea876c6bf078e1b92875c6bf07191d8e8538762a1d31afc0ba90c889e71aac096835089db13cc33a84eca1cf187434c83a30d9d4396360876721c71a5430c86ce8ae715142b950e18ece1b1a86fc3c50dbd43761e586dea1b7086c10a8562a1b315342a881f690171b242e788331086202a3f0c6f30fc1433e35f90cea1af20dc3ed50d588ba434e22d8032a1a3116422a8032894b12943ed50598d7e4162859c60f2165433e0b1838c8ffb1ff442350cd8cba1b32865c54f0aa200ca864c4b70a62147a863c83b0f7b205c3de50c58c62430e41a8837102143063079088a17f210485ec6f710661b0285dc6ab025a0d2a3b3d0a710811bd637a8766a1730e6c1ec47fd90561ff285bc5e10ba209b21c3c5e10bba0e1a852d0a5050142d6164826ca16702d413950b185ae0df2857c4b70d5614c409684f4a15b111428050ab854e0f62854c7d9214f210c4194765902e1d92852c765102e2122851c0fb022d0d9e1b380650f0a1bfe40786fea1430b9c3428107069515d61f48426852301542ba829103ed0c5e02182150362077a186c30d0cde0c5a84fc055042e0a340fa509d90621cea0acc4b70a31055e0ac800b02ad426e06881a8a133040407f8684a12f0b741c3509585b60d2a815c6a92055424e09e8e18a12319dc34184eaa11f01040a28082a10315dc2209080a11b06c40ee81db0d0e0c42845c1b103b90dfe1ca837e9e27085c10a826c9e17422c789842f1e15422e21984371e09422635f82370bd9420602a9080a10f083c1b04001801a000410581c4a10b08cc30784570bd9420e418876aa10307e40188428a0ff10f4253507d8896191c2db474990621d2283dc21500aa06c40fc5079851a41de02a821703f51ebe41787aea0eb18a41dc86dea0e7112c041478f8f1e1b2441986f70f1620641be85cb0cc91e3e2de85c10cca0df440e882b0f1d41961d69064a0e301dc27c4173895a13420b7c16f02e600ca837c4b70d7a147c22d8426a0db210c3c5506b85ae1a641c29069a09e1b3a833d0530a7512963788844893f127c03d84a4a05b40b428f50658d7e40fa831c35307b141262a185fd2091418616e8314a0bf1afc0af83ad207d15862a58560a0bb1cac4118712a0b71af422b851ca0b3057c1c45057825a068282ac6cd0cba1422829d0350fc91e362038032870318041cb86c286ff0dfc37b883307021e34378884520a31b4c2dd86c2a09f2114826c8370f190dfe3c5884106fe197c368504b85aa0df2824c1c30ab50e061c085c10d85411e35f8386a08b111c2db50438fb21f6c37b86f110662114820c6c10b761b3281fc237071540f61ab86b4a077209435a503985ae0e0a81bc4af0a1140d64218840a067180436050318a3a1a0c1c6502f8a3a40b625e84bf006540ae2a6862703e616022d8c6a50dc916be2d780810b61) (ReplayFast.packedGroup 6 0x1a9c2c0522985a648a2918c5e1212d48be82190cca45b07642b1522b8d3a079c8c2911fa23e0ca2914c5450d3a2072913c2dd07111f6e3ed86d0a44b090c1c55223847a425a910c7f30d69487e05a860f243b08cc15d8270a43716f436052198f321c7c08752178e0620ca90ac0d9221b44340d45213810201f428052118d2646e2907c393157d483625684d2a41717ac13843878cce19bc1c386dea413170c366514d86c2453415c520785ba0c428ddd1bb0dc948161ea86e4a4070ee437252018e3a1be28ffc1d90c1a15a28fec0770a0120c68ad90a9106147ee22b91dea3f312b426250538d2e1b44829853ca3ef08dc82351f588ae148428e42f18f961fcc40e84c705e21ad28f9c43904261f163e28498a3e31a348ec51ef8de21b028f6c5f90d8147ae11b9096a3d3073c13651e7895e47628f2c69723c7477429e51e1875646c28efc60f016a12228ecd1a72086142442291d8a3bb1f9c3f286f1206a41028edd0350a1247662e286cc8f9b0ffc2fd84ad098a1f343e4915f0fa2155c26891d78b0610542bc51d38af215fc2e8862721b6474c0fa438d82d60e328eac7cf1079474e0d88562a38f0fa421251b58d2246d481b84150fba471c2bc51d18c4a1a8421f844d0af1473e31286a10b0215e410d85b8a39b086c0fa51cb8f4201928e4c6b10ff220928e3c7f3238b160c35844098c1610242b046658fc21992846c3ff2119470e3788826a383052428051bf846e43aa8dec2270b6d446e8d3911aa37717841c551b9a34e209c35a51b785420a8c11d81f8a36b12d481b84d10faa1f728d9c2070df946c611e9046a35f1bec3b882b6a05b17ec816508da11a20c28d6c1d9061d46ae85486c8a353180436451a7a1ae1bc489751a58dda1c428d1c1210e4e1bba160c2c1057e020a8cbc451222d460e1dc86e38c521b8a8b5c55722d313143e787f6a2b717fc360515588a21422895c2250b65437616382c50105423626287cb0fb941be37d8771057141ae2ff90e4a05b0ffc2ab4f29845e0e12421c2250b6d20de2c386b09063114481b482f806e45a2415c6bd225520a635e902c9047010c846482180ae41ba40fc39f20d520662a29196902f1aec86e48158d7e45aa407c04b22a91b7635d86dc901318248c148058c123ca2401c05522b5155e2a18556821f00e408741c78076071a0e4c03b0391071601d81c4880300f420040a7806e029a051c0370145029601b80a4815300dc05441218096048208fc04b023d048e0258122823b012c08e40bb809202ea05ec049017902fe02480be83d701340f541ed809a07b20f4c04d03d1072e01d81ca83df01340f7441b809e106a20ec04f0839106602784188ae315142b847f1906e1fc2381c8430e051c0642187008ff3210c3fc47d190861f423abc80f0ead1d36407874c8fdb203c402476f901e1dba38ac80f0e291f1e40787c68f6b203c3da4015904600523d9c82310051ea641187a88eab208c3aa472b90461caa38fc8230e3d1e8e41187b28ec31e8c3b047d78fda1f5a3e7c7ed0f9d1efe3f687be8b9f205c2e74807902e20520d7c82b035d1fce41588288eeb20ac3ba47cb90561f2a3d6c82b0fe51e863d087ac8fc71e8440447b98f421ee23d3c7e3100d1e7e3f1879e8f371f8c3cd47718fc61dc23acc7e30eb11d3e3f1874e8ddb20c4376479d90621e9a3cbc8310f2d1cd641887348dd720bc3754751905e1e723a2c82f0ea1199641086648e87207c3324703903219920d7c745035d1c063a181ae80cb1c0c03246fb8e02019237cc6fb00c91bbe37c8064802b1bbc00a46ed8dda00528d0c3ff0bf611b40508273037e156a2acc5430ab1156e2a1855aa32b015c8ca518d8a9e46328b2c6bb22c9458e2a69162a1f3183c87c512d80ae44b281fc6bf207d43ce35d90f2a1a71aec8694291842e0a4286dc54b21b5428e02090a28aeb015c2ba50c98d7a43220acc6bd02b1425e35f9096a117085484550818436420283ec22720f941d635d907483eb01540fa41f780aa07da0fcc05503f107f602a81fc8853015c214442780ae109a212c057084910ae02b842a8dc31aec37046df8d761b7a371c6bb0dc51b9635d86e48b631aec2d841fb80aa07ea0eec04303b9146e35e851a8a331af428c438f8d7e0e3a28fc6bd0a3d145e35e85168a3b1af428e41bd8aa206f21fac54f07e9031602880c48b0315342c0412f80a604ba05bc03f016d045e02081168ac7152c2b145678a96159a2bfc54d0afd15f62a6857c8af715342bd45798a9a15e20edc04303b5078e02181e283bf010c0ef41e180860782206c0450819102e022840a88230114208440f808a103a209c04508250e2635f838887171afc1c545658a9615922b4c54b0ad1462e021918aa2e318248b851138d7a444a86cc05521b1467e12682491bb91bae3758014a33b02742f6519b8bca090c1208685097712e425d8032a33317942f1809f21953f3e0c38181012602da7b2cfcf0ade3d928cbc6190ae146561f78426a327014402a829ea32317f40e18254a31f015c276518d887e11141fa518b80d6008c0ef518980a601541a851858a8a186c34e9184a30f08bc8c0c3a1230146160f38570a3070b2413a51818c3a21028bfc13b06cd44062fc9100a2fb17e43614f29859208dc1374e8f9e6a3a3c1918f28a2f71ddc3afc8170ebd)) (q (ReplayFast.packedGroup 6 0x10ec8e3507381ce41ca9dec28f03ee00a406253bb811a02ea3f8c5590fe21fea9dcc09921954ec62f293b0a76f014c02a9298a76b014c08193b382ba432a61acc351996346c17c8c38984f032c61353b184e64e5c13853af8c5a32c29d6c46501aa02a29d5c2f50276043a9d4c13301da04729d3c31d06c12de62c28b78a727152c2a68ac795862b1c2c58ac4a7234e446b984351b1d45b69c9916d19b94e9617c9278a74719242d753a18272311a9cfc5e5273a19fc340854b0a9a154433580551e2607e418b90cb06220ce4084539d808600fc139539b81a24e6604480a2a72f152c2a89294987b051c2804ad195a22b3261ad397187a0bcc61a539785ea0bdc667539599d20bd461b5393841a081c6635391887210dc6b35139835a44e2600c0d101b23002955c71d25554e3e23f8410a71b0c149af538b809a012460c538981220312159c62d05654e1e9c38d13040633e29c3c211040e33829b4c43f26d14e1665a93839b0a14e46ce5381829210fc280537f8e5a047a9b3d3670e752b462c28ad09597161c565537d8e1e02ea9bdd2d50e714d7e2a5855126bd4de68368772a6ef15546555375826a047a9b9c04f009631929b8c54b0aa208840ef516b8bf60ffc8b5536f8a4e4db625a850aa6d7152c2a7840ea6d315342a784db08510ace13d82b2a6cf4514051536588ee110c206535b80824d6a9b1cccb0aaa347a962c0e525894d8607284a0a6bf087c0ef535d842e07da9adc0fd0126432a9acc44b0c964d5e07384a6a6ab185434686cea45b1a1c9164b358a562cd2723c04b1c8e38229a9c317268a4d463068560a69f050c270812ea69b0fa42074e47809e391c729934b82864d26270843f09f94d1e10c81f8a14704fc85153458362076a9a1c217044a15fa944c4b525114d061748241208d47362c091cd0af14cfe2b482210ac14cf630584070ad14cee3078272a673181c24d8403090d4cde1ee864d07b14cd6322863d0bd9069e0298051034d4cbe0ba8835265d4cce99690eaa6631e9c391532f82ea4cb41c748358d0620d2996c5eb0482090c414532ba442211a994c6990d9d4c9e22b8516a64b00b40ef46598d2e12d48ec46578cb2174432b53238d224c86360931fa3861ac298ec2d30d3e1c0a98dc52f0dc91fe63fc8832906b147c22e88348f171a5c3c550e9a1d205d42f5838ea6331644358531782ea0e2292ec6bf24b94bf697e86b0a62b0b8c82350d38b46187c32747f78c42434a3dfc7bf0fed4c4e11081e2a6230b4c381530f8fd214ea986c2db0d094c2e116837ca613160c1538630a60f06c40fa53058cee0c3a981c1d90c1a09b2980c7f110214a369468846a5ff16442ab52fd8fe2209a97dd0350d9d4be6170811306214bde08a90dca5eb09d413881cf047200ca979c3930d854bc62b79026a5df12dc8fa522d8c1a48b2920c6bf24814bb61e6812ea5d7032c0d452e985ee0712973c12f25cb041c08286848e3310643dc8718a5c7189c14e52e1a5aa1bba246c5d10bbe121a242c48d0bae1212240c48108ea17b2009c01308014b7e174824121d54b7608783610f0e1c8a96dc56f03d54b663068562a5af050410c833906e94b56393811ca46713dc280807d246616da969c03701aa1bba968c305022d4b3e22685b50ad216dc966c6050b694b2e34385688e631ee439852c98c4a1b92159c6fb0ee20aca963c0e709514b1623d84a8a587047400881e8a583058428c52bf8a4247ea95ec5d10bbe122295dca4f0a4e294295cc08100f2129a862c5f321894ade21986fca56b1aa431381f30af54ace2eb85eb04d94ac61b883d8a55f11cc23e85ec869f082c01d804b026e1bfa1a3c34f0cee0d1a1b2c1ad00b601743ac87870e9e07b41b2858703911d0e3ff8742a51f037494752ad8abe103a84cc1b503bd0c2e110802d21320c2c2aec55d03bd4aae087800b01450cee26684f886670cec1998684a55304ac01952a783da4a963a28746a5471d3c39152a1864606b40f6529b810e4a6a388d1450e214a7e03b84a0a4e3043c938811ea53702f494d87108e6f03d40aa811f0e561cda94ec14d03414a6e8a280a4a5331a04339834c8cb7196c33192978d9e413c1be5295843a077a862d0c50d814a4e10f81dc8fb714a43ed5291826a49fc07a87130e56047a887c045221d4a3e04880b6a51b1fcc359528b8a5a47c2944c6910a4e1342943cfdf1fa614e477c52858b761b3a941c0f502394a0606680cb1dc549fe04680bc9c1f03640678e0ea4fb00e401e803b1cc549ee8e186c4850b08bc1425279835a071293bc26303b927d62fc860113e949d625684c6a4e7043c938c71d0e5149be30e86d485fb1dd417e526d8de614f2931d263241949ae1d78389071619dc2f086dea4d317ec921446d88a211b2933c68d0da149960f983508d8f17fc36352638a7a1f443f252618cba1714284525f909620f436985bb0d8149761718684a4b71a3491f525985c60ea482352578386156292ac3932095205e3528629102d494e347881ca4a30b940fb524f84660a82926c0d10151492e1c98a22a493070c17d52478bf218045055245895e142a921c3ff0ab5490616e919b212d1296252850ca35b1a1c8d6523f8d821d9c368523d8d4e1a1291dc6870ac148e62e48508a46f024401952358c52480a53bc61d14ed488e1d59222a467) (ReplayFast.packedGroup 6 0x53be2e68382a9db0ffc97f54eb83e60d22a74c6910d61539e34d881c837b0b7c0de54e58c4a1a842bd54e381fa045a0dec235037953862eb85eb04e5537e021803f04d5537631483cb0b6111862308632a9af4b2ca6b8562a9b71a4426954d9a3fe48b4a6bc447081553560f894d38d4e458aa68c0e3016d533e0e78272847b08f41c5532da65a20d4875478d8d0e1e32a66c38f0bc217ac37286750a3d11462578450a9971554318445188a2143a980d3010c6153262e885df09050fae1f58410a98f185c31854c5830e038c7e7478d8c1615843c68562a853074c01943bd877a50a2a61c5630ace10ec1f4860b0815530634886b4a97f051c08b54bd80ae108c01954bb810213f2a5cc5df0a3d52de9809256a5c707cc97152658d524992a5ac58b17a952ce257850ea963014c02881a487e70fcc26050dba1b607da98ad3150bc216c2a57c4850912011486854ad895e206a822c563208a15a23c6c1d30f194cfe2b4933f03b552ae11e83c3071d52a616494a78c1219523bec22f05ae079c19482810eca1df2853c61f0ca6429c8b154a59e86093c6fa53058cce4c128f4c23523d14c26313829d261215eaa51c5830c614cce0ba9332a94302d40c150d58b8e1b3a2acc5f90ab10b8634182e121aa147aa4fd49d02de146428d84bf08ba00caa4ec4bd08b6145aa4dc457016a183c245549988ae43020dec1cf0379525e0af949585ba46faa49c45b08ba05bc01981130301523ea4786830a2d524618692b304d605dc28e548f8a36145c33684bd061e073c0b7548d844e16e2a45c22b232152262c39184a90f08cc30485eca90b40ac9fc92b4a52b183c99d929504e152060b0851e8fe317c42c287f12901520e1cb822b05520e048c887618ec220fa870d0e10d9d447e34e81e7223e520292ad2f322324952a40c58523094c2e16a8391261551fe1ab86930d6548ce2269232a88317cca204309828a0c229cfc5d3273d4b7609d92dca0a714ac829519b8d7e466a834c69920d151f634684fa966b14a459a547b827a4baa967c227259d196e2e1865aa8f3149c88d4823842a208aa39c62528e54ca630a9328a8bf050ca2f5455844a5152a28c04328a151262219448a8670daca1953a782764e9aa3bc0cf24fd51a606780bca7a710dc9e940a7819e029a9d2c20127494ef606f93bca537032494d52db840e4b6a974c20b25d106be2a481ae8e03152438054618d4251a2a29c14328c1500611094528abb08842ae53db888e4f6a9d8c21b280149e61009278a673115499c52ff8be24bfa9bec5d327614b460a292d0a1a718148695277843a49da940c0cf2501383e06d8e0ea48f17cc92348198d2a2062407c133101d200e10b88028ed3033415b937d0ed14c1e10a9306a77f037c9df4e478092391a9a6c43b26994e2606e9388a8eb11149b552c98d424b228ffc68723fd15d621d8574a117010c8455069873e41a485854738d424732a20d0bf265144a61709440a19f434489390ce82cb02d42a584571056122c2f6816502d2101c89454718f2a20fc362546f8b56102299ec68703b242cc99e8239046a00cc1708113062951b622b85210a351b7635186dca8d716ec2e09296a35b0b6c1b591aca8d314d49645467889a140289ac2232269519610e81daa8c708942dc546189c604baa2fc33909b204baa2ec44909f9516e040807b04c649dc01480b6a8b3076c91d81dca8af020403d86270c3e0b3a8cec0df018a4efc8ce54558c7e099416754538abe077aa28d08b268a1a1c204544f8c12194aa26d09d2135512e23d84a0a893011407284790106009420654478ede1cfaa22c0e1018950660729418a0e70894839544381ce089432582cea8830b7c019543f80620772a1ec0e1094150ee3519164a11346fc844943982ce058c86554378d6a19742625435a18618caa19c2db061d50c621e842685471c3c39380bd0016047214dc2a30bc20a6aa17c6290c4a2952a16c1d1037950ae41d915f0ab550a617191b0a84f0dac84a54258cde0d2aa11c5f325e55086117881ea83f1b9c8b2541da28a4fbaa0dc6050ac5506623c80b6a7d74fac08e5417810e0324052541584c217b29f6c3e727d9504e0d681e8a82300f421a86fea523032c948540f887e020aa06c03701b24f7e09a93dea8171ee403242758c56127a135c26b0bb209d21fdc08700be45141fd80a4a8131cc420e54078d5216d2a02c3d31efd500e0a48374a80315dc0fc53ff8aee110421353fd888e103a9a8c1db26a2077a9fdc149089a13f29fcc44108494dee9bd81a8a7cf4f9c08753f787d210ec20553f588f212829f9c44509f14fc606a846501494fbe04480a4a7db10c420c53eb8f0e1cba9f4c087019202f29f3c71d0e7606a29f2c6a50dc14ade02792b6a7c706d417653e1802e007c04152aba28a4aaa9efc04b22194f7611385b48613045c18083090d09025e04a80970bd94f6e2af840ca55b111c9565345842a4d129ecc73d03514f5e19f909ea7ab01e404080b70056102a9e9c3e70ade106a053c08708ca029a254c44909514f463ce87b0a79f0fb420853cd85160a542f653cb81ca11cc04b80b6a74f03bc17b810e84b708149d3425384a6170412d53c98df64f1e3c38360a78b00c4016840f00fe045a9e1c02b018941c603d9070a78308040d681c8a77f026c14580c4a38f))) (q (q (ReplayFast.packedGroup 6 0x4e22194c3530651508630e9420ac1f056c09581a0ac1b02b40ae8182891302b422c8488a91f182c868948f0065582e20a84d4a9db53b42c894e916cd42ae30990aaabbb01dcaee560982c20602b03c13f025d523e2038482a1e3115c290948e86f71bc4878837b0d89581630296038d0e50a2870d46b21c15806257865aa16320cc2e3906d216157fe085830cabfb08bcade523d8a9a48f2af1c6a72bc557d601095f4abf702b43c655e9859243dc2f094a8ab7b1bdc1be54a98c120b2432894a9089657a41f1553983b254e232dd5bd0b7a170c32d86c0a5ff0ffc97f432983ca0ca2a39d22d03b253648ff8447006212f41f49473237a210ca48d539292157e62f986c1107256263f9931882cb56240b25401846a5002afbc77505f54aa634395b4839f537c0b084b70a6243240b485eb08b64acc13881cf2712067c02992a8a9431484a50554f87161784aa7448b8ba2122a95ec5f30d81122e95e848b0886129aafac069022d57ce29986e4abe31b9c935c15f24d557be03b82ceabdb0b2487c55eb8936100c24155e986e60dc48998083093a195290bc543242e47b2af3c05300a2067217ec2fd107157961d192faab970aecae555e38ac24fdc8e9523d896e48f2ae0c39f05ae145c28e8525029a570436855e1ab524d52aefc22d20d15776093955ca47320e4419881d21ea48e2aedc4af234e1f4c413869329820c7c26941d783ae5162984c23b261157663538531096e13d42758579024e519aaebc141025d575622584a0a8831854a2055d38a6643caae8c0cd20dd573e2908158ab9b41ec14e55cb84664c0aae4c5df2901571e0c1814d103d57163f5955f108e170c40e55c3845a0e54abe911906f94bfe2c892fd25fd57068278384ab7f171c1c2483582ea14c441a90e8ab7b206c40e884510724a12ad8c12d0d5619b433795b0ab771a34883555f8d9a211caaf8844ab7315342d78db4aa5b12b4a9655b785aa0bfaa8cc7f30f96132ca8c86b0ab6b1c0c3e488252a594de616a822d03860e0c9bc82fe901b0b0c40655b38d2244ea94bc3a10c3a08bc94b513b895a1c0c89d55b1ab0242eaad7c7c70f0956b61d990baab5720743ee8508ab53164434695a7908e1fcc35855a5908e4452a5bc2a90c2e1644a5b8630ab47422c1a355a1a0da1fbaacfc2db06d60d2211fc23f054956761b583dca227188c35e86072225566e16483deab330b0c14d5083a106048aacbc5e104e14c9e2909326ab2b18142b05285a50a1b02ac9d3890345564616483d8ab1f101c1fa435f86be1ad20b4c16908ba147a82bc53102c2415aac6c60904e1562e0b282c92b13178487b45738c3215ca8c0c395045a18048c050f1a1ae1bc487894b2ab0f0e8497d55858c0248faac1c625259214948eb558189de4e0427a51d78d2212b43ea87f309a2475ca745501a14605fa855c58b2a0242ac318557f8a42526a9dec1a3277a0f62abec3952351412e1c9904aaaf70b5490b92f2aaf308cc15d92e2aaef42a49225575a9ce20e29dec217277955ce92386c0aae319ac2a5908b061d55be35283b5283d0b9e35584b7025a14c427742e585ca0b9aab4d569263505660b0815887d70fac9e7851eaad30584ab4556d8bf6490aab5c5eb08b611749ce8032aad3177cab241598a620562a14d4d72851559e292923eaacb12dc297851eaac7010c0208314a6371a8c98d524386a60ffc3d687cb248606fc186810b099555860ba94aaaabf207486b9238a5f71874367465ba5f620ca2e5c5cb0cb555760d281a128e30264062504ba8e2412a87ec62321f9521e3119486897313bc27684b9084d556e0b59226aa9714ccaa555598d7618a484255578a6a1b82aaad2211071554e35283cd22c9533629983c702ea5332aa8c5a30ca5553e351853521d9553629994ff82c251b2889c4570a4247d488984bd097e53fc2f643c585ba0f12aa3c1192a8d552e1e685b0aa930f3429a85b0aa8f0d4c84a5545833a1b6c0cf527381da04cc93954bda97a47328d8d4e109150f161e291b0a6231a4c98855438c4a15e2209c4450825480e35186292405550629292c8aa7f14d437252038a6a480aa6bc045008615a2a14d42929ad54f61e39528aa771a8c275513f8f961fcc35c86b50b06197489f8560aa7309ac0be830ca11b12bc8464ef3879a04b429a81a49b9b373477b84651de5536e25694daaa6f115c2445535828a045aa99c1a3214654c6947817eaa5f168c95a52538a8a494aa96d4e92a575464262519b8d56466aa94c15f244d549e2f18684aa270b5ca8942e185be0b82a92ca6d03e62f3aa91d1290d09539e25694e68cc7172c331837caa2712b4a89530983e24c22a90c60b090d547e2aa8400aa3b10e437e551b82ea0e2a888c175222154662c183f70ac1545e09d84c688db0ffc23655158e961c249cc55138d3e1e3a3abc05500ae16020f4c1e90eae1cb2a88c16b2929543e0d881f6aa1b184c2c5868f0ae1542e8af94ecaa1323a4547933d167d541e3068564a4e749cc08e550581de043aa81c039007a1322a80c58b0d1e1aca98ac60b0ac90f061e09314a9cf1514a7354ff847e08ec019446d899211b408594fd814205faa7dc3c924c953e608584c6a8df1a1ca3754f7816603a2a7ac0b3018203a2a79c1130619208e411830ca9e312dc34242e785ce00ca2bfc6a90afd) (ReplayFast.packedGroup 6 0x40cc26384c50b060d6c1ac83570bde16fc52383f7086e52cc0a78379021e0cbc39087ed0b3e079c4cb85610d0e2aca4cbcb75141a487c53a449381f22e54266869305ae12bc37490b30926148c22f89970b7a17242a386c1107220cc3e587f321ea131c26286b10d6a143c21b840106b60d5c0a787a10e4a043a4cbc2d70d2603e485984af295a1c0c41388330d6a0d5c36090330be622ee4cb8bd6892712bc34982d71b5e4074a568703104e1f2435886b52a06131c262835b06b20d5c52384371d62050c9a58501201e112402783e7202a10643d887af0f3a1bbc2498400865b1a4c026804b11760d5c196517585ae45d24cdc6c122b617cc5be49979336265c569933d142542ce2579216a10b1c0c41387c92a561ac2555c161033d292e0898108948f03b49384a23857a513a206c3e90819286e15e865293d70edc161946f07b24ac41b98083093a53d24f3c48f0ca5277ea81850493b7034488645198a4a14ea194c6bd0a9a189c84241858d2640f207cc3292c460e4ca9c839f0d260b5c0c280f90a4226d44ef85190bfe276a28cc6870a32175c22e845b29ae27aa4efca1b0d8220e44ed90d513d103e60c280f90a45218e30f955081f31a4c1cf887b05ae196c1949623072654e455585c10bde16ec2fc86cf103e211c07c8a23148e1a1ca6b95c5227e5464358886b06a60d6c087858325f21c6c3c68733010a0552282c6930d62145c35a41858652588c1c99539073e1a4c0c289df136a279c34385050bae117422d94d713d616ec2ff86cf10c6211ca14913f06a64be24f5c6bd247e4394295886713d644a491e89e493cf061419495391436277c1cf869305ae196c91f84ab0a4a4b024efc185065254e41cf869313ce17fcb1a89de943717fc2fc89e0830b1a4c0c284570a0b0e7c16b8504830b0ca4a9c839f0d26286c3058a4b0d0e535c43d8aab0b8216ec40f86cf029a211cb1a886b227e546435883530216160c97c95fb03092aae1cf89e69497588c1c99539148f58d44dc4a1b865254e450d85f9144758d44ff4a1b8d260e7ca9c832913cf58ec4f345198cb612ac91f86c10a4a20cc28f903520da56fa28bc53d0a76036421c96308a0b196c25595c10a2e1704ab34329ac460e4c1cf869305ae2aac43d85190a0a456c41c88330ef640d4af293550652286a28cd1c5245914162829623072614642908a96943f477429d487b904e209437890352509146616b839f0d26141432d96392c460e4c18c8523243e02d428c861d045e5794a108849108e212c3b2877b0fe61bccb1a8abf0592202425690f7260e1ac42f085832c42513c0f3848f050e0cbc948853e8a33571450f4505955658e4b118393073e1a4c16b887b0bfe14148ad906b0cb648fc41984ab0a4a40d483686cf2bca171c1c2814d0a322aa45c8922d2b96168c533487b955658e43498a4710f6288c8ff95cb29b20fb422d95c1045208bc98182c91495288e43d8a472c460e4c1cf869305ae196c2568159153121ee5238aab2c72588c1c986cb016a526c022887b245a076499e90b31012015402b85e10dd248cc80e487b90f650840a694a090f7526c022921f0d7a1834511887b2b15291e55596392c460e4c34996352b8e2a6c91695cb0b06291c35855c78c1a02d4554868703b2535c404896326795276379946b891e14eaa23c0d705724686a2381a896b30dccb164aab8d262aac8d085f916b247ee8ad883921ab1fccb194b598d260e7c8d085f92c7658e416b91fb23da20e4419877b206a579486a8a4506522d6286ac521243e43528fdd1a10bf20e7c34982d723f651aca4e85250d82196c41984ab206a41b428c95bf8d9e0534adf549d8d260e7c8d085f9247d51ae2fc963b16a547ee2fc839f28d647eca4d8443081e559ca4e546ba43e0e7c2fc946b217e5792a35d63b14a14686b1c839f0d260b5c8d0915b107220cc3bd90352bca294c1948b98a34358d48d08b550a422e328d0d635073e1a4c16b865b095a46845b4815916c1468616b839f0cb612ac05a91a1247e17042dd95c6a34314949938b8c86530b241db962706520f62555d62307260e7c34982d7155617e4b1d946b0cb647b491f84ab107620cc292915f0f7a40d483686cf0b8e171455483850a42053428f85d70bd6468454b546b873e58ec16b963d22b6196c91f88330956149481a906d0d9e171c554946b070958f61cf963f152e02d422b91fb2936110c207803107da58f494a563fac762aa2555d62307262aaab1ec2292b8158ee294923eac730e7ca205637809a012c19750d5abca2942282d23f22b6196c2828833206a41b486a5539872a588a97bd22d03b247fc2c184470d660d4c18692f72a7158d634995c4ac67490c35a563186b60d64886562f8cc2141c11685f70b9d571616b8529095e5712b16c08306ea02c40ec826aac57014c028819eac5308cc13656278466188c15e829cac4b0edc14e56238d2642c28aac52922a9588655a94d3157951ae0a68518a6ab4d5455750e1876e0682858c2d7073e51ac36190b121c1587e2eb85df0ca1587635386270af5586e03c807706e9099612e82650bd9435686a8384ac330f8c84f83dcac2f03f4a5f457d8c3e15f2523c827104a1bc481a915b2bca291a3a1c5450e864612b0ac127022a0dcc0a556138b521a9c30f84210af158460cf81a1076e)) (q (ReplayFast.packedGroup 6 0x2ab2259c35306320c3425987788a2f124c28b84f71b45145e34985bd0d8220e43f986b10d6a0d6c21b83f7021620f4379883321ea151c2e48daf035e124c37384f71b2e145c55c851908be124424f8d828a33100454c87a10a421c9455a810f029e52ca28bc58306a6151418c830d1a7e0e5428b8687245a158418889f913ee174430586770af6277498384910a3248d228bc5830a8a0c644a48bb50c4a1a842bd9307246a149428b48bb9b5e1a4c16b81af0926207440d87030fba1fa441c87d3104e1f2436086b12a0616fc2c188bb16b2445c2828525129e255e3738951877643ca4a7c7030f92131c085881b104e1ad41a9881d10721b042f9915b077652c44a78abf2a9a2a824a7c81d10721b042f7915b242e0c3402192a90be6491c5e390f116e122ee40e88390d8217cc2f7903322b6485c4a786210dce194416489f5117626da4a7cbb712a2253c5b289f9267a2ae24aac3bb1ffd22ee3028b6c8ef341ec679831d0776356a268c5330a4512ce31286a12a8615ec20a930709a212c62929234865b0eec96441d78b16161c56241af81f2124c0eb84ad12aa256453384b1096612ac45d869305ae0c646d78abb0ef22d9c8ad85ff107620e4419875f0fe641b435a86b106b6490c2c18bb90c0a101434389fd0ac6546411683952b8606fc0878383063a096438d8089035e1baa0ebc32d117618ac24980f90d260b5c90b8daf03ae255c2a285bd0a8e1b0441c87cb0faa1fcc26384c50d6a1ac421b83590b3e1e9c1ad87b70e46043c076841b09a9255e34980f9092622ec19682d7242e36bc0eb881d1072456c3608b75149617bc95441d796ce2ee455d915b0c0a1a1c41c913f2a321f2c3f9835302161314358830d07ee160c0e981d903ad0cb645d860709261a4c16b895709ee265c19685211b2e56d44adc66d0ef305848fa432d9b5e03e419685bd0b921b0441c88330f961fcc87a952d222e29a2196c0f90d260b5c40e881b227656d43f48779104e00e4343832d12b62b024cbc957132e14844cd499781f21a4c16b92171792149c91c95db0d8216f44cb499b892613dc07c869305ae365c40e881b22761fa441380390216485c4c0895b2c122f224adc5270a09255e07c849311760b5c349895712b6485c6d78bb915764cf44fe95c3073a27ac53148bb81f2124c45d84ad12b6255c5e08a6709ee1a4c6c08b6725fe2ee43748daf1336407455d88390fe63f8c97b839513f936062908bcf8dd240725bdd0d7222d2db6343881b210922ee24984f701f21a4c16b8b6d103a20e490b88bb13352db63748da296b3013c02584d494d31a1c56048bb8d821b1481985f3072622ea533c4af095a2eca301cb6d23d9124e2498603121f0eecab4460394d2299c249890f0c0510165ac840482cb537c35e852102c91016a6c802508092d6616481d912d11016302868729ae0b24a6c91ff245a076420285ad16b25242534c0f914d12a962d18564949703e46d78aa4921f181429881612c560584864845b0a6212dc99381690d0e535c17096030256292a301c0f914d2124c53380f90d26243c0e78b7b0c0647ec5ce4bcb9072456a5bdca0d0bf247ea0e7c1612192116c2ef85eb0bae14c425b816905924e740e7919323d20edcb078032921f058486485df0bd6175c29884b7264e244c4878b7505c247b441c87cb0fe61ac435a85830b0e0d4c5bd95d929a610845e589e31046422c1ca810b187a3cf42aa84ca97970b24329936104e12db62c3931e96d701ec8fe4abd83a24aca533c49301f21a4c53380f9174d299e5338a699b5e2aca533c1612192116c2f185df0bae14c425b8169264e1ba435e95f9133620e43f986b506a60f741f183b7233a067c029812b2c062e72503d11922e928061ce8a248fef20e441e87f30de61ac4817853a8927124c3fb86a312c70eeca0f47f789261fdc3498daf12c617ccafc86c110721fcc35885830b16480c4ef82d714ce2f1455e839d245a570c50049639b5e124c3fb869305ae2afc9018a69073a570c5018963178e27b44ef8bca92c725844b1933d245a2dac2c1931f22b527b68f687f92911277e1dd946092d302d413547f78d4612bc4b4941f0dce0e6c3fb8525132e17246d1850909b61f7487a8d810f961fcc3f2804f13bd265e34984af05ae52b438187790fce209c3e4963713bd25a634984af05ae485c35183bb0a6a4b2437285d11b5e25a42a285bd0d8220e43e587f3098a1ac45cb8aad07ee160c91d4969895e485c40e870310721f243609033098a17cc1fb8b99155e47fc4f647ed8d460eecaab449381f2124c3f68693063236bc560896916da148c2ff915b10721fcc86a86b11792160c3028687245a578c2b18561140e2f3c83d93f7072a3d924b4c0f909261fb46d78ac112d2265a6d7c69306ae0e4c4b5d27b0d6925a64b5896905ae4cf44f58a0714da0e74ae1499781f2124c3f6896b12d21a4c16b8319179247b441c87f30d621ad42c1858706a60d5c5e78ac10c3e1a9ca6985790842265c503908b2b860c341cd811522660f624cbd21f016a4c1c40447ed8c56133434982d7095e485c3f685450b7a1724360883910661f2c3f990f5098e131435886b5296610dc1ad835906ae053c2cf9331021d1fb634984af05ae485c31580f9295a20743818779104e1f7441c87c90d621ad4360915b0d8a) (ReplayFast.packedGroup 6 0x27845a58b0f216621ec87286b50c020d4c4e950b38d0e23c4476868f05de199c1d18ad92b3e509c1b581e5025a455c27b8b370b1e16347de852b23ba1ea24f0c68713c2023c82c8b552b3927863fc868f16aa1a1c1d090e3108e21143f986f122b655f458786b506a60f6c5cc8b710592278232dcad921662cda1bdc4af17aa2d1c346861d0742196c1bd86ce976b0bbc3478b6d130225f482c8bb506d6149c85d8bb8a25f1a345b64b55811e1a1c897839b0ff21a1c346861d0d9e2114378915b0d8240cc2f98b9916a945de2c693270a4a1ea25ccc9e9123e2484af48b98a2870d843c193d893a7274c8a18b48a27f06bc1cd913f225e1a3cb0090e306f70dec422513f87662c32897c3b320b143ce0d78b04976b1a3c8dc91a70fce209c358858f0b1a1ea629e853b027a03649e4408f8f52023c3438bb52ade2e62876d1e904d607540fb4bb5835e1a1c57847a98d0e2c3c5cb408f811e1ea45878bb516591ea634386670f522ed63438667075e425ca0f91eb0bc255cc372883d0a4a49b2047c687011e2ed45878b2b070f1a1c33383af283e0e1c0b58bc6976b2cb45e283af2ab51d061d790970bc21b92047c6870cce023c2928b97161e1d043d4c96316911d0687686211731023e17791a70fce14ec06c808e802720c425786c5206644bc1cc87dd0f321f2c38f87a9098e131408784350025023e257874110721f2c2638139011d1d0625786c5206644bc3ee87cb098e04e40d483990f361d020b5d55b0db619bc336816b21d617ac28f4a6fa386456a047c4af107220cc3e590f5098e491481b80ef021e023c8bb871a929f181c4a74891a4462cfa3fcc6870ff22ed45378a750d0e1a3c5b68a651122223c33790f3145a06bc51e913f0a4a4cca89fcb0f14e2445442286f122b640cc52495ed135143ce343866f0cda0dac879884510961bc4379915b206629244d4913ba64e4afc292946aa1e74454871852b0736297685d8a5c976b1fe43438bb5161e44fc879913b17ad43ce89f8b0f0d1e1a1c33783b106d644ec85d8bb7095a14ac87995a4a2770ec41b5913aa2af1a3c8e48818a27f1a1c89c913ea2ab188c1618652a27f488c82c51398d0e488c59580f915e12ed63438bb522722c325dac68717aa0ec41b58bb5173e44ee16183d8976b19bc2f986c1106640d467990bb17691fe634387f9172d44e60d792231659449e0d78b2c92e7137c27b47f9961e1a1c33387f912e52c3e34785f30b164c824b9c97320ea488c3738977969206bc5874973945a29c40d7941f075e28f23fcc6870cde199c1b583b52ade0d240f287f914e21a1cab7866f076a199c1b5834903ca1fe44b9897706321a3c17792350a4a449c3f388270a7a14ec35886b5027a03642c6858f2791449e33586f1234e456cab98bc72ab22dc23fcc5f32a1a1fe436050fd86d656b2879c6670faa1fcc26995470d6943c61d78386a1670dac85d4ae5963e06bc57250858d1a4a34add5059962206bc5a550398c2e296a817d5a92b753d9634691e29b5f10fc2144da3859243da6cbc2c92b19360e8d7820f04221aca6c0d10324be1b443f0865d22a933ce2958697220d2eb6109813d22192eae1e693e4824b04941b7834a96eb14c49934b6d8a52479a5b2c2d310352d8e2948ac58da6469c4224aa1842e06dc14481f4953317cc9914a69840244e2533c72b0eaa4b0a525c087017527de2d6910e93eb181ca558681224e253a4f9c381072e070cafb883893d7160c4f2c55922ba47b24eed1572735266e22a95ea932f152cadc49518d0255c24a7c6bf21f9252621b951e8cb314a432c44b38dce12ca431c60510c5250635e923c927f0ec4abc45738d2a15ca481c3ad20b122ee2fe9256820f041ca2f47f7889a46f23fac2bb2c511de62fe925703861fd22b1c58717ad1416aae80df034912ce1dd95d2892711242504405829252ec1ba41af896612b46d78493154e1de425984ad095606bc2498693063214142b1862109ee40747f18521072a10144a885250fee18244f24405a2b647b44ee840516c1158e2828779096612b40d784930d260c6427b901d1fc614842b183950a2a22ec24f8ed320260de47ff83b928e6277424889f88a0b1de425984ad095e06bc2498941128a13dc282901d1fc618842918395295227ca3bccdaf096612b42498aa7035e124c27b86e70a0a1de42998562917722ec8ad85ff107243545c145638a0a12cc25681af09261a4c18c893f0d0e240c8ad883910661fcc83686b10d6a160c916856313f2162c4fb86250d4215ec8e992350b7b4c1ca61456385ae0c6411683952b8640e418e85bd0ac641ec7b14903927e1a1c2828521096612b40d784930d262d9448189010be61b0441c88330fe641b435892f70b06162c4ee8b63045a0e5481c85bc927f141429084b3095a06bc24986931176456c2ff88390fe643543588bb70b160cb45da48bb96ca57e45b04779835e1b9c28284b3095614cc9604505896612b425781af09261a4c16b8943127e2ebc2f995f90d822eac41c883d0fe61bcc35885830b1648b45d689f32b8614141cd95408b7b1a84aa191c70ac1146637390f28a2f189435083bb2be512ce34988bb0b7a1b0441c87d505ae485c3e59503098e131428b8b590fe61ac42c186b5021620f43798daf035e124c27b85050a4a12cc2a283bb2592)))) (q (q (q (ReplayFast.packedGroup 6 0x19bc333836b21fa0ecca13877b0d2e56444fd477b82321dec2958b888ef71b449068a488657004c2fc878b0d8220cc81a88390faa19bc3338a4121ce2b7487e83b3284e27fc08c86970a564832183c9d316620e541f582c3002617e43c586c1106640d441c877b060e0edc572835306d6271c34c8a09073e0b5c3f58a05065614940b0811903410c1e1f582c30cd619a4a4392b3060e2b961db83d895b305ec241478b8f162ea2538c395216129961d086d294bb28cc1cf8a4094a743ec57b49e7829a113ca59459f8da61b442e3911c88cf113c2eb85f907fe167c233858313cd282e8f688390f9612bc1ff84c48f170ca41f5453f875e507a1f5c3eb0f162e4a1f5ca0b0a4a19b49938ba5002614fc36586e9141614943438b5b093e0ffc248900b02c20faa505c013174a17c4360853f174a18544199035222a1b4c36686990d2e282c5de8b0111e227fc524c3a114c1282e29f8ba50c2a20cc81a86cd0d321b4c1cd883b100e282c36586e91492294c00985f1092218cc15383de94a719bc87e8ae8949319b45ba4a0b8a7e2e9430a80130be21e2c3608833206a33cc5d8878b0a7e1b3434c8b090cde43f23c5cba50a7e14a429f8615234e2114369839b002617e485e814d0cde1e2c1c48b3094131a64ae249ffa1f62cea4d4c3b32b391e2e29f80130cde2e9430a91ed106640d43c58b8921fa58e457b48d38c2a1b4a32dd5770d81167e816915d0d9114fe29f8ba91726167c5d284af0776004c2fc82ef23da20ec41c8833107a457c40387cb21ea1bcc32d85250a6a49145c494790a76131c06c889181de1e5e09c93e68cb7004c33392350dca4b2452c85d10bbe18445d085850aae18c431783f70552123c24380b513dd167e5c984af00262d6c1ff91ed10721f2c262446d895e11b229fcba90cda199c1dd85332b921b92009c0130d0e2e6a1c3c69921610ca63338962811f0ee4a0f40138d0e19bc04780130d1a2db419485f30d8220e43f986b10b0614fc95a88912ac20e1a29fc68700261a3419485f30d8220e43f98833206a33cc30a86cf07361ad41a9853f16da19bc5328a5d0cb50ca629f80130d1a2db404786870cd60ca430f859f22b640cc3cb8a65149226a4a4c8a3d035e28b41b592bf11a61f8e2478a1e8f2f004c04788f12271167e29f86870b3e294a3c4c2130a7610e43d4465b8a7e1a1c3378a2d035e278451e459f80261a3441c87f30d62160c04792b522710ca63468b6d14e22f1c19488390fe61ac42c192b5244625da194d15b2ae60ca45b8453f80261874346859f0d9e211437886c10be617bc2e086c52066456c42586f310921d9443d86b50d62084c2c18b6d0d96023c34382ef0cce196c0d7853f0dd22e645b8453fa14e458c24781e50a7e0a0409e80d72299196e10985830d0e0bbc333865b214e458c24781e50a7e0a0406b82b90ed61e5c1cc465b94162d24a888bc68b3f004c30e868d011e15ac177839b07420e8c32d8f650d9a477442388450a761fcc37886b10d6a1b041098439027a17cc2cf83610fc61e2232dc0130d0e19bc29589030cb52246879889091e30dac1d8863e91db199c8da91d70b7e135641c86c0802723b400984d50d0e14cc5c648ed811e0cb426a4387965606bc578401389aa023c1968687011e135400985250c4a199c29a83870d8216fc2f991b5166e2edc0d7956f15f50e1e333883923ae2e0a009c4d511da20cc36085f3070e23b441987e50f920ddc04784d505de12bc26388f10a4a14f429d8139002523b6476852509aa023c478c3af259123b687a808f09aa1894343866f0cce0ebc1c4941f23d60534ab992451072475c5c6931b1705135634388ed20b20eb426a48ed876613523fcc4512152456a31fc66f0cce53aa26ac08f0d0e135430f863f20b21ba4ace463fa4621356a94868720b218fc09684d48c7f199ca1344d58d0e2ee4343905902321a442568b4b011e199c1b5959d07b215cc2bc841509aa1f4c378957d141a0b2437445738c921ba21edc63f0bd90dee1cd955a811f023c3fc86870cda274c1bd83db17aa2d1c346861d07421b3c422884b0de21bcc8ad957d16de44ec50443db8ff2023c4e9868706f60f6c31588ed0ae61a1c5ce48cf86d619bc85d45738c361a3c3438667119e15cc367911507360e842959427025a2cda2b9c36b0d1e1a1c1778849108e211442587ff0f961fcc37886f30d621ad48ad858f0b1a15cc5aa88d30f5115ce027804d0ae5234e337866d0a4a14ac99395ad16c1233e30d868f0d0e0bbc3368ad911a6233c1d086cf20d621ec4258ae50d621ad4379858f22ed23b630d868f063206bc0f3905911da23c48ab83a321ce21ec2c7858d21ca212435a85c10c021d9485943db87b6023c374437b93a6023c3fc868723260dec59f8bc517922c14347861b07421b3c4248847100e1fcc4ff8bc70be60ecc85549ff8d0e0dec3fc8bc50c361a3c4e98b3f011e2f241d086cf108a1bc48ad8b692afa27fc05a860f23262c1413b8667059243b41d9959e86f71a1c3fc808f13a6464c337837b165644fc5da5193835e2caa859c35b050e57441404b55807200f426549e1875a4c5a1edc3db13a719bc48143db811e1fe4343866716aa274c5ea8b470d1a18741d081af045e1b3c58688492b3e0dac3b281e505020a9c1ed49d396aa023c3fc86870d1e) (ReplayFast.packedGroup 6 0x47b441c816f05de199c04784b10a7d023e0b783070cce27fc0478b0693ff06bc0478b40878b05bc1e28a570dce05ba4f3c013060e27862c882e6801300240e249d3809a29a2467c9e113a60c1c0b78013119e180c4f385331701279e9648b848aaf0ff42cb855693a705bc183801313a614944f092c92b62180c5c249e1876a05ba4e9c9d3060e004c177853f895e1f2c26283fd098e42348f6911b234e20cc09c87e721ea14ec92280d901de043c39087c70932164429f49d3802620e48f64329865205ba4add4b90dc923c630791b091db43c40b7482381ca41fa410c1af072a27223bdc61f23991a1ea8b86b88c071a3c301441583660912173c5f905cd05be009816f0bf20c1c173c6c11076457c2ac81bf10721fcc35c83530f961ac432e95ff098d0b661d983d882df004c183858702de2e8c16c82e7060e004c2fc86c110721fcc1ff87cb2ada50da16cc013060e16440b78ba705b2256c0b78b95060e1a4c00985f90b0e160c0b7866f0cd6199c25781af0d8220e441987cb0fe643d426386b502160d4c5d18b330c3e458c343882285b3004c183858702de2e8c4ad8013060e161c2c1816f0cde199c8b184151616549416c90fd1765105633385830c3e15e420a80130bf205bc183866f0d8220e43ea9289171643f457c4687a92a279c8604517963206bc5a641738d2205ca16cc2d904ee19bc48184ad060e1a440b7801305de199c8f6921710721f2c3f9927529d2530498c810b01e2160c2cc8353169a0c3496e9163065b0c6498342d9860e0bbc0d784ad0d22004c19694e9298216648f6921710720b643e592dd24e90cb600985f923de209a173c16f065a0c1c1738b25035e2bac1d98013060e05bc19691ed05ce2c940d78aeb0cde199c87e8b67095a1a4441d883922be1f543f994ed29d253045be858306a6187c2bc89ff21290dee1da92c8865b0dec3128307065a149429a88ed16a10dee00982e7060e199c8f688390faa1fcc31286870a2e0ed4a1392c902321494a6d837b2a922d7a343c693035e4c644b18b208a2f145c571453fa3da20e43e58b55107a1bcc3f9883b22be17e435885570ab21ae432e869307fa082c26387a9000e4b721bdc52f16a10d6e2c8861705524312173c16f16ba004c17383af259214948f6883321ea0d6c92242e7875e1894173830700261a1c33392c90a4a47b441c91d72ab62d7c2918ff923a2136c29f91ce86b7053491342e78736004c1bd82e7259214948f6883321ea1dec0a6924516a50b9e0b78b5c83e30b9c857843f104105be1ad852b060e05bc0f880f90cce2bb41d9959f03ca004c2fc830701f22bb434686c1148220cc5c2903511e2561c52741f18cde274c4f0835b039f14ac593416f839e05bc09580530cde43f44e989e106b61494183868d002619b44708ad50bf21b045298603107220cc5968b2f0fe640d430f86b121ce57642c18a37084653540b48032839f19bc87e89d306b61494183868d002619b407c85f90d8220e43f986b5264e490c570416f93a60d6c292866d0cce13bc27a843f02de0584410416f802619bc87e835b0a4a199c33684ef09ea0c1c2fc843f13a61a340b780f90a025604360814714a620e457a87f30d62160c8b181cf104505be33790fd0026274c4f091ed106640d40b790e715a905be183868d06b61494333866d09de004c4e9866f13c213d402b91ed10721fcc98c86b10b06108c21f8a61147e23cc1db961d03e205ba530c3070d1a1ac42c1866f13a627841ad85250cce187c2bd8a3703e20edc280807102df05bc0d04a53a3da20e43f9868d2631292657780f91651274e183866f13a603e45248a5321fa2bba529c52906b529261ad8529170214ac1ad4a418b0e455a4ffc1192c15274e4e9835b128714a4594491ba06a439a471c25901a609523c4c20b0ab10d6e18380130bf21e2422f868d05de0d6c47195bb0d823d9441c91dd0a761fcc06c86b50d6204f42cb859906c256bc24c48e7a78e1cba471c0130bf242fa1adc8e3060e03e434691e7002617e43c4845f0cde1b047b2902f107248fc8ee853b0f961f543f980d916aa1ac435a85970b320d6c18f94db0f8a250c4f088e691c70c1c07c868d23ce004c2fc878908be19bc3608f65205e20e491f91dd0a761f2c3f9839b01b22d5435886b50b2e16641ad87c5123643a447147cd8cde1f324fdd0f523b51f3685d83530d691e26183868d002647b47b288390fe61ad409e91dd0a7603642fc87cd0f1123f607c8af28f9b0c1c00987f30d6216642cb87cb16aa18ac86a88fd0f891e2618389fb0d1a004c177866f23da1f3441c89e123ba1f2c3f98b550d621ad44978b2f01f21e224fdc307205e004a3e6c3070d1a479c5c8478b8d1a161cad3911488cf297c9118b3887d7187451b432b8c3a1b32183c32b00261e2c183917d106640d44fd83eb0a5244543f58ba111e22bda1f5cb930f16004c183917d06560fac311883b0f7a19b4333816123ea1f3428f8b5b0586119a3e6c5250a6220cc81a911517122e845ad86970f9927ee195922316611dee1cd92268657004c3c5830722fa20cc81a85f914b2439c8c38a5316610c1e4e9830706560e5400985f90f161b04419903507d61dec57b8a0921ce1fac4d58a6b0a56073c530477b93a60c1c1958395002617e43c586c1106640d441c87d507d6)) (q (ReplayFast.packedGroup 6 0x2b7c5a58a43165a27b45a750ed8a9a152c11385b5089a3692575caeb16fe06bc59250e99176568498550df889a421a86ac2271691421e11286d4941b152c2a690871419429e2a5855113b90d3664c824919450afe1a690a7044e0afc2f2854b0a9a0dac2da935f089a42d492c90891a81429e1a690a70bca43541b58d4f24b2422286ac34d057e17942e9836b05924d7c1365089a112456285ac5e50ba642d2844c397072a2a5245ec5db0bc61a042e98a95117a42244de50c197ee34cc2328d3aa17f225c44c9438a16721dc43a9438a15309c40ee5025843607da80ac44d0da93d9610b90d88edb174c2f2826d0eda344a5c1c20b041e33224a8c54d0aa20b2c16181f6869b0d3415f86810cd60c3c16c902f0592254481289bc92a31a0433982bf05b20b0c16590d906920f541cd85e524b20d344a8866b069a1a041878a95072a354a4a8c54b07020e5c4198ccf20da070c9858b4a8edb19ac340830f1a5633746a782f3049226f21a6d3b7214e0afc31583190ce61a042a585510a9e010c4a8939703be078418b937103fe091c1a68d2b1a264df46a78cbf216604f43b6878306c20bd40558b83189d254615f854b0aa242a4340866b0622010c9db90a7202a353c4a880fb21963d9485dc1bf13c93d962f292590a96174c5a583951eca2832859c20f01ae0ae2858c54d0a9e138421450ab998e155467650a78a96429c5ce50a9843a0b240ee50a79752161c2a68ba292a3152c94c8951062d42361cb916ea10f28542c38a10a07750e4875502f8ce61a042a685510696200c94c502da6ee3242812d0a3186940569db900b8d020f142f2854b0ba61544335830f25f20ba48658f65815609c25e3c54b0a9a2f1a789c2f725b92ef6340866b06210afe15f8b7d177934b617b8cd89a2b185c3098a7a978f2b242c28ace92a30dac33985e50d02174c2a6855106964a641d889511e2607da5dec6e9132d2ed616a839305f52ece66f8d150496303a5d8ccdf1a5a0bdc6284b99843643625c1c0fb00652df62a68b7d0b2216145ee4b7d8a961534a5a8bd896c318b468a49dd843a07724caccbf275e32623c2c1c314251de666d85551ad90d9e6558bfd1906034409c89dc857f152c5eb854d17b60c642f285d30aa249645a68b7d057e0d9c1b6836b0ef2077c5b043678a962f5c4ca89990a9a2f6c3c28d1b1946340c6a78213027a035c2c3858906cd1e163c2839315a51e162a58bd70a9a2f6c3c2858717492d9e97c80ab21951e161778cbf1a56344c09e820f01ae421c3c2876f072a0ae215fcb7d0a962f5c2a68bdb057e2e0c1ea8b669717161c4cb42bf8bca49645a6854b17ae15345ed86810aa219ac15f82bb03ba284c3bc830f15a60e448b74b838bca49645a6854b17ae15345ed86730d0215445c18a130ef24d741a4477986a60dac5d28ad30b0e0e4416a877897072df42f29259169a152c5eb854d17b619cc16290d92b3e2b4c5d283930b0e353a5bec54b0a9a16ba5baccd51afe15546b24b6982064ee25b3cba50b0e36d22b8c68f0b0e47242b84b6184da284a5afc2f505ee3cfa40cc81908012d6622484a69693112c36a4b478bb217843284b3f8026558c9204b3b81a22cde09c81a8964311242804b13889244da582cf23202a14e481243bf82be0efc171812d29562bee037801715f52c06346852913f640ea57dc0c503390bf617e86c895d312d49454ae380a2014c55548378d1e20da534c06900da1402530c06900da13f252fc6250d421d5a52bc05300ae13d2529c931125a00ca520cb2f02ea1494498892d265928ee8d280bc94730584864495b82ea533433b868312b527fe02b940e93cf586c1ec49e1aaca177c98d49c38ece1b1248dc223059d049633a86830766049240cd3d108391ff687187fd103123b621e8428919f0b54ade47a980261af42f1845d2a451d0635e95270a3d11be09a910c88d311bc2df84688dab15342a585b48c07246c4194599873e4ca22bdc5f30d850fbe2c0857b07de4fe2286c2330b310ba611081dc84830ba4120838e8a17143428585c50cba1b522dec4b51039166631491208a5f024c01944b18bf24392233c6bd29e10f16009804300820c4a1d7d15317290ca616d90fc860f0dacacf816127790b9e29c8ff282df168c8e985bd0af5023e4e1839515ad004e0b783bb0cce258c183808f05ce149400982ef095a1a442fc91ed242e20ec41c883d22be1f2c3ea87f30de6155c5aa8b5909a653a4a60859906361ea2173c16f25920c1c0478691002647b430188390fe64c645cf408f82de0c1c0098667011e180c19481af05ce277c596432980260c1c04788cf02de199c4b1860313be278458942e78a6a1d020b5cf1303f5023e19488cf060e023c4f383c515fd023e0b783af011e09dc467816f060e004c333874111da425c9a086d905ce180c2c18591177615ec55092b103e9023e467816f060e199c047816b22ca119c2588a29035e0ebc51c44b18dba05ba233c16f011e199c83a416b811e279c467816f060e199c0b58a5f15fe437c1e2c1af167105ae3f6816e811f279c467816f060e023c0b581af0dce2bfa0b5c08f13ce05bc3738466811f279c467816f0cce023c2979235144e05bc18381af02d61b9c51f408f93ce233c1e2808f096114fe0d78a3a8963233c5138307035e28da047c013060e) (ReplayFast.packedGroup 6 0x1fc62f282870736425c40987f1050e0e6c2b183d88fe306fc2c682870a96153485382c90ff60e745968b4b0fe22d32409c5630d0219ac187476d8c62430c2bd457193b2152c5a585630aa207842b88a948c3734ac18e8cf88b1b16344c8876c8b1b0afc3b6858d15be186c58c82c91392429c1ca89928c371db42c682bf0a9a2c5c4c18a350c36152c58885f9054e158c340866b0b0a18c440988110f5a1bc42ac917d037e0c3c8764983857e1db42b186810cd60aec16189c9214e260c2c6830f21da264e15f854b1622158c340866b061e28323b6c2bf0a9a2c5c2a58b111636161c3b689eb1a260a1c1cd82bf0bb6179414e8cf904f228d23b6d07b13390a1e15f854b050e264c2a68b1b0eda4e8c4f5c9eb133b0afc2a58b110ac6179434085d30cd62672506d16f151127ae15f88db0ac6402c9b8476d857e15341438b170d1e152c588858713261db40df92fd0ab1264e4c982bf0a960a1c58885630bb6179434085d30cd6260c3288655169208844cec26d061e27248468a8893270a1c4c8c2bf0cd6152c2b186810aa2354c4c182c9059627240ee8397061e2a224c1c2bf0a9a2c5c2a58b1117162c6a45bc54d0aa2085c0fc46f58dea01542ed85e50786260c37ac681223916d602085510a9e026407e80328b130b5c11695bc878b0654084429f94ea070c4d642978a9a154410d81f8850f0a1c37a829f1a5e158c68d85b50d0219ac14b8c610b120f1418880fb032a432c6518c1f010a04f40658981017516264c883b714490a5e4c885631a360afc340854b0a9a1544335804b064604dc67481f903fa0a5c83c907b03fe086c60f8d03061e353c06688b715922f1c2c491ae93230afc2a68551132233a41db81fc9323158c68d8355064631840c581951902328c60f80cb2776260638788018e7206a22dac05300aa16d214fc29f050e0afc2f285d30a9a25f440082bb04da41ec4c048018bca1a0451283931002290a4bec5e50d0242248f08801a17e43aa3b6c5631ac60f543b6429f850e158c340866b061e0a7c33585630d020c3c40090a712fa158c34083c520762b94521498d98b631c42b78c6492fb200433585630d020c3c853897c9303176c2f2962492fb2b940d78a7e900319ac2b18681061e06fc2f285d30ff6200413848bd93d6194a400c681078a19ac5b347fb8a96153415382bb059229d453e8a0d0bf234543fd429f857e153483d85db0bca152c2a8806b00a222640ee82bb053d1fee98085588deb0a1c2a68a7b0d02478459681af17b915c60e18cca850f15342a882bf04ee07f42b88cfb050e079c2a6898f057e09dc87e903a850f15c4143854d0aa20afc13b81fd22ee33ea2b8c2870a9a154415f827703fa152c37a861b03ce33ac1ea87fb169615c45a747fb99d233842f2868121d620043fd8bef049a42ca3fdcce90ac6338c340854b0aa219ac3fd8177062207844de8249198d200634085e521d6158c67185d3048e4e7413887fb0d02179487585630cd622f40bb92068ff705dc9ca46f5850e15344c9898f20762cb22dacc61064633a22c6c5e50d020f54823428792fa16d42c6822f05ae15342a882bf04ee07f42b1861b03ce46146718ceb0ff620041ea904d0dea338464a8385050e035ca3d808d0e721c3c05e497d8b1a15342a58bd50bf24954567854d0a962f542b186810cd642ec18745b584ee0afc2a685b50a9a154415f827703fa33ea2c6c54d0aa20afc13b81fd0b1a284467d458d8a9a154415f827703fa158c2a58b7d1422338c675821307aa338464a8ce901ae04f44c6858d133a2f644d08589184116362c3858d12fa2604610498d96fa152c2a6898d13222f545ee859718430e548374a1184ee0afc2a685b5835e43ca2b1c2bf2272158c1e991b1184216d41ce8a1119d516d62da85db0ac60f5c2f282bf22720f4c14e854b0a9a29ec53a8d058b0e29fa610c5b50d02158c2f283d3208e152c2a68b4b165a161c5a74a11a3621a042b185e507a6411c2ed83d7057e44e414e854d23264694697856307a615342ed83d70bca0afc89c829d0d02411c8c991b1234a341413d8c2103ce45dc2e9839514224e2413851b18b6a0afc2a5854d16222c5c2c38b1aa34b0e748bb51938b6a176c2b183d70bca0afc89c83d3053a152c2a68a7b14ea161c8795177965a079c52145b58d02158c2f283d3208e176c1eb82bf22720a742da8cf91a9e344c6b18279148628d444b8379064a32349da8c70a2af1a7430d839d0ef928362a5854d14f629f42c28a748ac716d45068562a1e72f7458d81e714fd28362a8854b0b6a174c2ed865105960b240ee86810bca0f44823864f057e337c6da8a0d1aa6093c60790f321120dcca24902c8ac7158c6da4bdba2ae32ba2b1cb7d0a9615345d2856317b5458e6d084391b0945662a5854f26c9455e64a856f197d45362fc942b23d944fe21b8d6aa277334c9e08ceca27315342a89346a26f15342a78426a24309341278cc8a23b50e4a5550fd91b6264c0f38898a1e3155466c502d9b6a35d42aa8cde97af40b465f478597ae1e14569503b8bca1a0481d4a0194022a52876ca8907262b7a2dac54d057e154411381f90b06176c2f286810a9616bc2da844d21da0f5c1e99047053a43c46a08821216a06fc4f290f3a0b22f62410ca1510422762878c2bf0a9615346a089ed872a))) (q (q (ReplayFast.packedGroup 6 0x2fc68f813b00721bfc0278d650b6610fc6b545b3807203cc6b382b5017e347c09d86ff009e44dc6b242b5885a10c44be8d6a81e732ac0798c8301de02fc68f82b505de042c340866b062604ec087871d0e7625442d942b581e6320c07780bf1a3e04ec1b3810f0e3a1cec65582b50b67264c68342b5817e042c4a880f3190603bc68f813b06ce043c39187870e421d3415a854d25ba0da418c87fb116e35d46b9913b0c9a16362c88aca8a83022406980a286cf02fc68f833b85ea34ca079ccab017e347c09d810b01e6035c06880cb1a0e2ff46118951007e01440c88b69186a35bc6318a0d148d03ce05f8d1f027603cc0d442b58a9615340ff8213041e35cc683864b089616ca079c0bf1a3e150439e82b519a60cec17780f2867702fc68f810b12a2341c107813b0072152c2a685510a9e4dc40ef8d7301024adc52540f3817e347c0858541056a334c4a88d07041e1cf43c1873b0e3a04ec01c810f06d20d8400380ed01e603c434986fd18c6206c4c888270d610ad639e87830e761d2438e813b0072082c17b810f06d20d84003801101e603c434986fd038a072438185fd0fde155a05fc54d017e0ad46838cab0272264c39e833b1ae641f46ba433b856a341c1088cab01ae04e41b3803914f61bf215bc08701450ad619d82b70e3a152c2a882b517fa00fc049927719a634cc17c8cab0272043c07580ed2196014c63142b5856e451458882b51846021c0518247214e0f1466942b596220ad415b872d19a632ac09c92ab078b093c6994367809a267489c8cec8677320c07782b70e3a32ac09c810f056b0bbc9af8cd305f234ca05fc10b007219fc34085510a9e359c15a80bf19da0134567833b1a0e080c65581390ee2355c4f5827b184601445088367007e02441e2803286cf284405f8ced0676341c101804d056a00e45fe858d06cd284619d8d07017e33b401c804d159e080c65581391ace0ad43b88d5713d609ec0c78c2293d7359c5a482b5235d1dc6101804d04f22d248d7458d8a961544123824b2526334a19dccab0676308c3b88bfd010e0adc05f8ced159e013415a9145007204e42c68cd304021bf438980bc8ee315442a5927719a602fc67682b70e921c7469982f9274a091c4f580930ee127ae2f185d329a2120c0bd8771990632ac3a8c0ef0ea10cee15b8acf0e3a01443968cd3195604e419d803f0122432c0758d330ed70be4087433b817e33b415b8749159e1cb46698bfd067634ca396c05104460adc8a2854b0aa2010c9af81dd24ee0bbc1238bfd25564e640998c8316d2318a19dc24f274902fe15a8d670432436405f80db019e341c1478c22856b10b43b540bf817e44e419c8c630266267418c80390dfe1cb49d440bf8432436413b833b0e5e1cb43b88715056a341c14780bf18450ad610c90d904ee152c2a68551041208446698d7303ba16bc123862b05690ade39482b7067727ac89c42b7807233b402682b718c604cc5088a7b0df20cec567ca7d1acd0cee567833a962303446554acf889235aa53ec0d919550cee6b58ced056e318c0998a11007201343948a7b0df2052419d80ed026604841928d5707a22b3c6834a7b8a9a153c216876b21aa35cc2198a4b884e35923b5c54b0a9a1daa512c0c914950ade15b8d57144a0f446834a25959e33b41018ced009a00e42a5854d144a1be4216899127ba35ca3b5d3dd27210ade6768a7b19da1dac53e8d0704062c446b380db056e2d262a5854d0c5618b42d78d72962335d46768a7d1a0e080c02680390a9a41f46b98991144a1be4567c0d7195529f61eb8d7494f735d413c83d71a0d289609c8caa9423080c1038d070ff635ca506c4cd0a9a153c2678d6b1b5e35924f5c33906324ea4631499d809a012c676833918c52646216913f086625f68588d6492a31a043358311272d1fee2a5854d274635d23f8c42d210e4e423a8c139021d16368538247014515c612792788ac715342a8827704fe07f467642b1827a035c8d082b0874b176c2e98951074a2e6432843a58ba64584406821b16910d562c3858517490cbe8a4832e857f0d5c4eb429f80724432143c54b0a9a154415f82870b1a1fc43fd81e1053e09dc4c883a50ea21ce42b1897d19d207e445b80730dea2a545a589d90ae20d540e18cc91922264e06b81a892fb0a7c13b87fb0fe225f22b1c991053e1fec3f8858d050e0e6c2b185db0bca1a040f28325063a0a942b88c5d03120e3a4c8c7fb0fe21634143856306ee42244c8831d1a3526463f887fb06ee158c1439089057e33a445b90b8853f15443f8854b0ff607842c68287057e15340fe8991198e264c1bb839d053e28024c8c5510fe2152c3fd81e10b1a0a1c2b1831d199626442a682bf21fa1634143839b0bca1a048d281e7071e263ca1c49938a9a154415f81fd0ff61fc42c68287073617943409047211245dc67447fb8fe21634143839b0ac60afc340854d0aa247dc3fd81fd1402264c8bb8ce306ae2d3a4c9c2870b1a1fec2a6839d1326267415382c914fa3454862499d850e1fc42c687fb057e158c1ce89930a9a15440fe861b26e217942e9826c93271fec2a68a7b0a960a1c2c6839b0d0247dc6828b4b073a29d23fdc28707361fc415f87fb0bca174c15d826c93230a7c51249838bb61794409c05100aa0a923fdc5db0bca153483d93970539) (ReplayFast.packedGroup 6 0x424088817d010611346cc476b81b201642a8887f0a9649dc66b89b5051e33c4028803f0122432c075805b0e8e1d34390875318ce4b543d383231ab20f4469047539a7600fc3b541c781b2154443f854b24ee016466b89b5051e33c4028803f0122432c0758d3b00b61d4c6ac81c70e8e1d3439087a718ce1dae1b3876b18851e9e02d832525a9071e0d6805d27820e5c0e3475390fe0f4402c80d910fe26d41478cf11a7615442a5927719ae016c02e86810a9a19ac690830f05e62b0c9e087490f020d8412d81e71ab20a4c51040598196016461580cb00b22d9c612800710fe25f461685510a9649dc60b8555007e031c2a684490ea6304c0908c190ade25c489a902f18360c8c58647538892001c065805916ce30941f3887f12fa30b42a8854b24ee305c2aa803f018e014c0a191350106306c10b8c190ade186c3d5894908be4d8230dc1ad00be01743ac874f0f4e07b49e083570b41048602a88b7226a40ba02cc05900a200fc048815b21950166028803f0122432c43f828f12fa15442a5927700b2031c340854d14fa031413b8293102a186c5b387530242331c63c8cd519a215bc5968379199d1d4e07580070bc619fc340854d18a6042462c8c5b18ca26340be81ad07ce4b6c596851d16561d4a5b3c54d0a9e50c2090c0070c36155404880c7018a21fc028803f21960a3c339867f0d02152c2a6866b06ce065c0958741246a04841438b67189630dc5be8c4096cf024433980c7018a48d414386810cd619fc3a080070aaa014401f90cb01d60a3c2a5854d16ce0be46a48ce91a6e2df689e856f17892d9e02d805d0a96043c38d87210e661d349e081c918f633dc006913d02a9186e43f8091018e0314149827714fa014401f90cb01d60a3c4be85510a9649dc02d805d18e233e466e8d6306ce313c6da8b67021e1c6c3a2941307ae186a5b3cc4f0aa2152c93b8cdd05f2353a595c007007a152c2a681ad0aaa1bb40a88bc492fb112c4be4acf87ce106253ec55110fe152c93b809100a200fc86580eb0cfe1a0408c810902fa21fc147805b00ba031c66d8cf5035a031413b82931ac20c940f4c1e9023921fe06b80d9018e29f46858d0d1a1e1124a2542b58a96153415a480188621bfa3f7c4330dfd02a61499388800f001ca3a80071002001c6cc854b0a9e4e3c05444118a9615449c3927722d902a60548da1041a10440ff82110fde0f5c6d247ef8bca152c2e9855121523322054c0070a964d345958c0510fe001c6cc91592706361406c91630fde117c9b580a9191250349f78c6b0e0a1c3ca3b8197185502a60038d9922b2458c5958c0508220d4c56788ed0fde117c43f8d8501b2152c2a8808102f24e8437c91450152091c0ee8cd9049e35025b0d41d0df12d269c482bb251d2b3e01c803b006e2b3c5f148ed949623b49b94b2b800e36642a5854f271d10460038d991656152c2a7841108fe3012595c87f148e001c6cc915922c6152c6d08b2b188e34945a4934d1af12d26109887f01a200dc003804f256e1c2401b86f90e3a152c2a8854f26d61044040845f014a20bc0058247021e07746964b2b90fe034401b8a47000e36642a5854f08224d3422f817919120224052870916564adc6bc4b2b84263492588c2110412083c66e938d1a552b46113910e959f2fb49c68bf286cf014c1b34acb8402338253ec0d701a22fc253dc13518d5292e027804d19dd1fbe3f78006948f04f46924a1183fe43648b649b581b2309a2c6c54d272616344da4a0d8c8e129a4f5c227211d26d62a68ad1272526760998a469327056c9d9499193d20e5459547178eb21c5a4bec54b0a9a192c89548ed867244e243fc00728ea32d2400c54b0a9e4ff23fdca8b072a26d23f7c54b0a9e10423b8c39315511da66da8b611b25158e6ce8d79099e31aa079c6730cfe014c02b84f0817f01ac03686d4800f03cc0038c3f0082178c2f280bf00a603ec0c681972196027c0be8d6c817f318c2b180bf1905158e0798007187e0104339868101fa0a5c0ae81932196308c6ab80552312260c6768563064a21fa396c051246d16d609a80f526f516ce3938800817f32ac6b68135000e30fc0be8d3317fa034405f914b273514be32692c6885309f43b443c5828e51721b3c0fb21950cee0cb84f0856b191c2d740f381e6001c61f8d6b0567112461e429780a216d2090c54d0a9e23b2079cd671ade14e465540bf848e093c1268cd3214e341a003c007017e347c085820f0416341c4a88cd2800f03cc05f8d1f0276001c63180ed06ce043c56780ed0096359c05f8d1f027600e42a6854f0e361c8439386ff085a4e442188d6508521334090831906460a5c676400781e6359c05f8d1f027600e402982b50b661c8453e80071846012437c87490566334c17b93a7021e320c0758011038a0cec1e28bfc867715442a7803f0a5d0ace0798d6714fa0ad405f80071846042c340866b062202fc08589511a0e012468f813b0072152c2a8831726e207846768d73048e0aca003c5b30e42014c05f8d1f0276001c669804316d2320c077833b021d001e2d987210e5a341c0798d6714fa0ad402980bf1a3e04ec01c82f7274e043c641800700222da437c803f0e922ff412581c48e5b02fc68f810b12a2334c9d38189190516ce0798acf0b650a3e10b828f21b116ce0798d67056a)) (q (ReplayFast.packedGroup 6 0x1244398858922b620ec403863305520a9c01f8043112609ac42e4893871e17cc01f804304d62012438c6f12579162600b8885071e185487390fb0be600fc02188c10b12456c41d88070c660a9c154886984d62162402c857230d1e9e1ca8840871f0e3c49688050f4e1a3449948178c0a205a402c8450de200fc0218809206621923d3c4b90c3a1b343d383a111c2240429589148f4f005c97d88848973005c442438f802e01141c784b911262e9407c90e711e6211443086f11166456c1c089072afe21c225cc0170d321e9c44a80f91102005c44a803f008620144298861097221e240bc043008a2a923d3c38f0f4e439c42286f1114640cc40b47a7a1ce2114378915b0d3201141c087a7121255fc43947a7908e1fcc81e438f802e00fc021838f11521e9c44588a712ca439c07c884511d21bc4402838110d11e9e00b88850d32479c1d1960105a61e9a454c38f0d32005c449896111660e8c169960090c3004c8b9438f902e18041c780130d32005c02080432ac64184168888111d20e8cb0048178026010401f80430fc603e4830885d101223ca3f1c03f00862e9440488728f17441c398c7672579162624888c08ad305840bf455789c213e2213c69914e10ef602180450c1615a21c7c39f072a162200ec38122ba412200bc38f002e24cc038806f00e601d400e84270f160ef42c192b512490ef600b8933003a1a3498f83bc86bf155c3f9822d0d1a070c8c8835f2b12238c6c144fb8d1a1ad225cc38106ae55521c7c01712661a3427d84b910721fcc398838f11a240f4454438f871e13ec499801701f223121c7c731008601143f185670aca19bc2ec860b102e227c45083ab071e05343fc9561114d205e25c88390fe613ec00b89330d1a1ad41ab91e1117d1f8e25c88390fe6005c499868d23891cc625c88390fe613ec00b89330d1a010c022801324461cc48e285668e6323440d788ee897340cc25c44fb802e01c4037807300ea109c1de8833206a44541de8833206a13ec48f952f12490ef625c8601077a1cb44b844fb80e601c40378075084e005c49995bb125912e68858933002e12e4398885d01f2215c3968858897324cc01f8043097221741199171057623cc137857b0c1e183441d88dd2a1623ba25cc017126603e425c873110b112e600b89330d1a01c4037807300ea109c40b84b90c2a17cc27d44b9807e010c3f1823322e20aec25c89068fc7005c499868d23ce00fc022886110d221c422b86070fc6121a40bc07300e201bc03a8427002e24cc2ff947d0c2a205a4dac4af1601251e1df894692e30e043618395113d252602591a2920b070c4f24901877e231240bc92d22e2219240ac58b12d918fe2a1881c8973183c1374017a216005c40a88f70e5a12e43988875045a22e416a83810b7320cc8368383029a010401f817e89731cb439888b9072221d21e5d27309a500764628933221616e200bd10b002e205c31f8932802f24cc37383cb0032005c00d801d14a50f2e88583cb10724af21e5c7f309720f2c31fc8c50b7306bc47044b98d1e162c35843cb80e601c40378075084e0f2ca6e85f30d8220f4379853b092212e4a7486b906a6249495a902b03e618fc2dc834729ae139c3058900897301cc03a85830b224ad44b684b9120921fe2fc860110d9205646c899f035e23da3d3c529114d12e602180450c161e9a213c4270a4a1404355812d09de12e434194fa8f4f16dc2b24427884e020c48a852529ba109c041852b12711dae53794e88ea71aac00982db08cd1cc615d94de8e5b004c16d956286a3015402986830cea0d42152c05500a217ac2ef82a4884f0144029852507920692206c43b08190f16070843d2786109a090d2e925464e9a08fc3572421016e02c805b18a90446346887b0d65016e088805900b605f465c405b8222016402d817b1971016e08f8111007e016402d80c7000e0fdc33f86810a96154408481c71862305407680cf019a32c464c844924ee25f40908c9117ae325465182f9021e4a8c9e041c7807e15442a7872c8223044408fc0591969044608881c7023d0a5e00383f70aaa42ac9b1832318b1071e224811101a601640638c99094e1934661411f81aa0164658411180b22fa202fc727023d016602f800701a2032c43f805918022f844be828f181a2fbc5b38bff07ce15bc0e38be5052e2f9c07a8111078a10743989374878b13341e28c048223016406881c717ca30040658be110fe0a3c5f7897d181a2d9c5ff856f0222014406386810a9a19ac5f18c05089244d44a88bf3062640bc5f682f706462a1214bc00716ce2ffc1f3829703222f8c60484cf04b7502440741c781a2016443f8c0112fa30340658be1051e2fbc5b38bff0ade04440288b69038d0446003854b0a9a010c088896c838f0164068887f01962f841478bef180225f46068b6717fe15bc2f286810a9a2f9c5fb90eb165a0de40ca8bfa822315545f6405990fe036402d80c7000e0fdc2a5854d0aa219ac01f927700b226d466b805101220a3c69d90cb19e203ac0e385551b1e1dac3d3811106ce06543a98c431ab21c8c17c878704b6065c69092cf27051e9e2a8854b24ee335c00383f70bc6174c9ad8c43274a091c56c80b68223036402c887f000e15442a5927719ae071c2aa8d8f044a26d4028803f0122432c063867f0d02) (q (ReplayFast.packedGroup 6 0x4c18846c38bae55aa35bc52923b11a76076810e8c63005c1319277012653440bd948e8c5f03644004603826603b4267800f26fd0df6378904d05aa4bcc2e0837c8bdf180c8ad45bd85762b922dcc13d0d69166695e876719e506b60d681208acf09e41018a668627004c1894565827a0234065947b06f21ce488687330006054a2a0c013214514be1268540860300dc5b0400f8e2a1ed405e800f08310bb610c830103720bb487f81f48973087c182932525a1128e0a393f288c7051c85643bd81a203646fe438f8d5604b427842ad868e49441a540758d1a1a545e64073889214ba037c0d127dd0116304827104d617840df88bc808712448cb85270fb1010609b8fb8807f09ac13881b303bd00d618f93a8803746aca594019806e03449ef40178032004c00b82d12ac5005e00c872d008a17e42a18035002e006c037804311b221f411780730d9256f441c839b007e21641ad88d50dce12cca0f86dd11961a2c2de88c8807f00d400c872d0086236401f804080e700d400c872d0086236400d8041072a00fc42c404380de06bc00d403f8032004cab18677007e010ca6f83d707a21b7c038c5d10bc209ca037c01b00820d4c00c872d008a17e401a8017133e225446b822f073a56f41ca88730fc6537c88f83d707a244944c4401b803647b4022401b80321cb439888bf11ea1a4c00b8881006a23dc020835300e6006c0fa8045107620e43ff87f329122cb4a7285830d6d010600c804100860c32022c731002e01bc4408045003223bc8ff885d00864b2c30288f30552185c00985670b064312037c019006a005c038806f008200fc00d8043008a01cc03a84b9071e47fc4bf872d29be07d4468830d10120a9c1ce8353291a25d4a728617055a25b21c7c4b90032010c0228463071e4b2c436872d072a1594468438f80320e3c3968859035e21ca1c7c463072a12e400c8017003601cc39681f5094620441c783bd0acb1bdc8ba43bd91a2181446a438f8032004c01a807100de01cc03a862b0c2e0aa4318838f0b0625fc4bd94e50779128e37886c288c7006402180450bde4b2c43f43bf9cae401c13f8f78803301bc03a80190aca129c23188a3007e011449688fb126617cc24686c110721fcc1df94e928fe2454aa488c4877f160c2c883bf123d118e00c801700860114442892d0bfe185c499849122b6118c41d8865100e18bc2c185912a0e247a231c017110a006449686170bfe228c037807508be128c01f804500e6091c115839705520b3c6f38f8b1a12118c4054565806a24e226ac5eb090d130e154948a86bf19dc48142afa3ae1352156c69d0ef9006601f8043101200d400b80710032006c03982ad133e22d443986e72ade0e5c0fa837511ae0b4c157897b03863a3c3f6812e855f005c44a80410086011430288170aca26242c1869d03ce1d0c7af84c31cd10ab601f8043101200d40388073055a22e4373956f06ea226c01a88b9055e215c398889e855f01cc00b801b03ea3eac7b4831d07763f1a156c35f2ade1b9c039807106ea0abc038807505590d7e01f8043101200d443a835f21f600fc0218809006a21d41cb88f705aa00d400b8897045616e48d4435f806a0e5c00b889700e201bc00d804300e601d40fa88d906ea0d5c79a8f570386079c4bf8817131d0abe1af82ae8b133e1c6f5824f1e650ef640a85910b0e26121c7c043008a535c2b385ef29450d7e020804305e60bd473342af8082010c79d82f91ce10ab62808fe2806b005c1c7858910d200d42cc82ad10a6218443c8381107620e48af87f307520abc1de888e855f005c45d859111290ab6434872d006a21a42c4838f0c2a0ab415490c50b060abca41835f077e257432c8946877f010c022931486bf0ab41c785f30c2a0aa42c48869006a4af441d88070c66123c01f804506bd0abe1c785f30c2a0ab4154858910d200d495e883b100e18cc247803f008a0abc453835f88ae121c2ec9110855f00d44348659077e2292156c589006a1664432403590d20e3c2f98035055a1cb4157880510b90abe1c785890c2a183c2f9803f0086011413594e1054e121c247943525790ab600b8869055a1cb443c42ad802e0e3c44094231076201c2c4803510a6183c2f98615007e010c02294df054e18cc24794e1090d00d643483190b120e3c2f98615002e00d4441884f11020e54116957d108220ec41c839b22be1d7c40387750fe61cb443c82d511160ab415783bd111e0d7c0e188bb0b260bec8b382fe877b005c43485890086011430583bd0aca22542c1868d0f9a53a4444488b802e010c02286312322160c98a888e910721a42c4838f0be61854021804523020aa4396889f12e2520c41d88ef100e182ca51856490d31cc4441888b230221a445f488b91061cc400b8881084e21f2441c7310b12005c0228883110221f442982d70d320e7cb00957f1115220e3988589071e17cc021804510d222fc42c83a124aa183c44d92cb11a2578446b4869871e0e8ca204731808200fc0af817e8b3300fc0218237267516261c785f3002e1cc42c485991106237487383a11182495439688a08b330e3c398858919e6005c43488891102166443e812d0766005c57d814d02c21fe44454869871e17cc30a84910e62456c41d88070c660a9c01f804321ce0aa4449872d10d1224e1c785f30c2a) (ReplayFast.packedGroup 6 0x13e42268f24837b1c44382818b075e3c3c0de8182875f04fc9a441bd8e0a32e4589871101f604fc029818b032a3ae470d94770e261e8c59584cd075e04bc444851b067e175c2ef8457297e41c40de83c8965704fc9f690ad1e0d1c16388813f02f205f43828dc9269637440ca8db728ee1c4c3d18b2b27da42b46e74b2b8e22216626684f68e0b1c44595870510b211949a581952536385242cd34b1e091c163888b2b02fa05e4247885908ca37347868eb501122d84382870f032a51a47094b6182f23ad429783d51dc1216607d8711297e05f40bc8541068604fc0298b61032a21b442c82e108ce4bb45a8852b16b92d86290819510b12cfe2e985e3090d21663888b2b01aa05e442c80a50e121e8c1d793ed2536384a1d7c0fb027e133429592ed075d2cae09f90ac96271c4409f848f0baa179c35e8cbb0a4605f4856848686870d0ca2947119e3605f478f83d50e212c3606a86ef16031c3c9f44711832a123c78d81791c323b946ea8eb7250e14bc38893e895fb004c181868495f7098ca684ad995b22bec10882031eb92bee56c8f4f040e3dea56cc2050426083c7a94acf8362427a19bc3372bad2b0e95780b69583084ca8e4ab5831a13aa50ec21703e91e6e5468abb07422872391d50506f21c8c3cd8398955b04cc18f88e700692a96912803291270b8c4494a8f974a12445ad48ef8d4e13c20b8c1710065129629484a511dd2a168159485238e00c499f400d84f6003242cc089010e382a2c4c589233e2162470c8e12abd29f60658e3894ef038c48d4a7180261534354930c8f4f08b43d34a6f845a0e5483448a580a22292130c26114bb06cc0ed4a218abe50fc9ed4a0d81ca110c9fa470d88962832053c42f07ce029c20d87b90e1901f603e95ee92db14540ce496592ca25b20dcc1b903f1286616a82d71511280634c86950d2e2bf24b6c96d13b127fe59e8527168927d606f808293a7157c98949b980a601541a3421b80aa086c04149ad825a0ab24d3c1b503c12696294852b1569267e56085271575266e12789938aaa27a24c7c07b01020b3a4c4cb2f09222c724c2c24b1bdd25fe29c9012902717642e8881292db269c1d189be92cb25944b6497ba2a6453a4bac19f21c203124b8cadf05a62a524b6c9c9073a26b24b2c3a1073e26921c3c393070d25869c4819c92bb0e84825495b86fa21124a3c2df03b91ea622d87a88b0b161445d416d85d605b41c449399f463f1418e8f60926712bc1ff916924d11efe2fe94b688d31efc234492d8fba445a492c39d24a9247e4dc8395151d1d5e3ab898a8c7f0b5431f4915826a06a2484c6190c2a29da483c2352859240622383ed081d040628e8101022d054e044815291f728041cf83a3143123de06885b491eb03bc78948f383d20c3c16f81f48acf159c9ec45f581da4eaa230c5f5100e11842e748ef8d1a14a4366437d87260df2474c0d90d6a1ac42dc91f291c317142e195aa82ab03d40aa440d8a52103436886d30fc249823c4c2130f1107a616d830e817700e409c80d70ddd00361018a670e2602ec005800d03d123761d0926e91b3087418745b1887a50f2209c4db0a6d1036294925e876b0ecc1ee437b881a4f3c20984ea847f149411f837b0a4a08fc293956f076a16c45c28b9f065217cc87d812d0d822ab4596883305aa0e4c117906d253a0e0a46bc1d321b520fe10a950e847f08fc294852522a604b487d8b3307664a741948ab305aa08bc46b83830f261f8441f85bf2965235e1c98ab2907f43ec59983291566189e16a83830f2a20fc97943c9812e02da11fc529174614a48a9893d14b6030e1e4812d205607cc313926508460b94061823e8b6350bc2d848d58552531a204c0e726b2102425348d1816a53848ef48cf864616d2465c037007600f401c8e651b7e11fc73148c99bee37842b78e02917b22f48ea92bc84a7094c41d48c581c60b3a183c3b3060d23063e58bca917f00ec01c83932b6d22f6257950284a71d7c12948b985fe45ec12c48b585ba240a459c32324e522a606b85b4914f0bd496e4017802e264a1b3c01706cd229600b8b128deb005c37a48a3802e40ea3d4c0170f51228600b89fe913f005c4fa489b802e57a244bc0172979225600b932e85cb005c1724835802e20d2449c0172335223e00b91128f1b005c3c6488b802e5312444c017293d0b8600b82e0910b005ca494883802e433a440c017267921fe00b912890fb005c89a438d802e0e3243cc01720e521d600b92f48977005c25d42c1802e0b02439c0171f9d21b600b919890d3005c86e482b802e20aa432c0172265218600b90d090bb005c8654829802e20a2019c0170065020e00b808290b337c41258f4090af29741d183a115b92096a3f931110490f1e0af83c72a9d214e131836b2689213e00b84492245047609b811c9083037c4f3416f8c3e05ba317c04f0c5d159e1928566902f0b7459f48158726233a405c03b13a520162948d8087df177c1f741f18a6207c2400c39126f11fb629591e48d3b04cc34e47e381de4eaa3ecc42f159d1f3610094128f6b032c9dd477d878e256a286c3b90a191d0e30a90388e63181c4cd472d802650ca38ac01325f10c3e009830e862b004c18a468980261a222aec0130ab91bde334866b0cda199c18446df91d654220b2c60b02c9122e2ef848a8623)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1212649c007086e10bc6bf4c8ba01e4bc47bb4c878c46030492747e593f61f92641c5f913d13206294853a88b311640624c7b819616d263cc5f321791b8635186e08af717cca1a857a98ef41745124c718862096a637d0c908ba0312635c7af083931a60379145053d2f1e29c8f94943303d45e3497181ea4dd2172c2e50695235650c897085db17dc46a40ff81fe0bb2633c20125412fbe21c8bee96d3083c5b44a21844228823bec4552b1d17ee299877c88db17ec23648978d4e225a441c5eb110531960d294b1020600ca631c04f00923912630d38918b1316e351953e98b3067426f81a295b30c7c5e2427395b209ca26ec4dd09c6069262bc739166d05560468154863b0c7c18e8e928b4310e42d04c538196035c7174c4d90ae31345a7839d1635313642b8a7e96e70dac5cc4b6f96de2dca296cba9172614b45c44c4b8ba2176414e462d9f0a3fa43168fd6988b04f409a8e9c83c708740f14c439cee39bc1798e6496f300e48bf41e3928e078a5b9cb7916e53106216910c908711344214c3f81de3a1a61bc20b040a3caa23bc477030d30ce09c813d1ce11216224848494bb29742f64c2d819603446de44c19dde3a341918edc87db0fb4260476d826a04f474f47118eda1c42614c2051ecd309e107910c98470eec1f04c21826e003260fc093016d13562ec84d4983714542914c19981a05f459f4c17a5ca49740974c13888a1232606c5d30bc6120a4a3c947062130066008efa954b4d040b68aa4928f251c18641098d0219fc0844c0b90fe0c425ccc0fb2c0d0036191800c97172d64243427397162e64796820d1ef5099e2e985e504e5097e12f82670bd930261dd81a09807174c2f2827098033b7c3168ef697ff175c9054bfd8ba2565a5b7c5910b162dba21fc43f08552fee964862929ba57325f9c00717b630546588caf014e2fa2134c2692829275e1c989d697e300e409c910c97df10dc219900897d714e47f24be7809e01340248e2496fb4d4484c8b7c85430cc434285e505412e2e5cc8b8a932b18ac2a685af13292f96003826b17e2340c689899b19910a8615090d897c70c7c1928f5a97c30c7c2da4bd5807200f473f4bcd811a02f2084c10910b92f2e35289428edb035c3b64a7d81b229f2388c7110ed92f1e2d99374978b04d484181a88e23036c3884b99842208241078ad91e712e2e56c8b6896fb15443424ad983fe4d4c56c4b698416084c7984b61807a4432595c055042e020a55ac5391f3125fe4bf902089e32ad42784b138dd20f72286c50d27112c0606a80d91bb11fbe06c87ee93eb01444fa4aada7c202da524c21d04460c3238dcb010e3526964d28a4901aa033c6db4a499ba6032470b49a581a203640658db8933f3e4c20c8f8c932715bc52a498180a203740414943a46a4e223f7c0cb1c951db69408e0f1c551cae2f9876c8e23033470b443b80ae10ec04145738ae61d420dcc1b920f60c5233dc379131115ce38e873b01ae2cda2b3c141067204ba2b0c1350acd092e1258992817b260405e4419809e1fba1d7c103025d0a7e39d8b3a80bf1af414f805f075e106429c85611b0e31140be8179087e051c29184f91806321c22f84cd09c201bc634870901ea1cac9ba4419875e0a7c6268d9f087e30f21d7c05f053e0ebc20c93811b3d106629c93811b0d0ebe02f83af1a5214e469143af80be0ebc20c853902161af435d867d1a7a0c4417a855688330ebc27b8d9e875f017c09c829f075e363406c8d9f09c231bc0768d4b05ea4f9a1d7c4cd0a72361c2708c69133a0bd469e405f853e0ebc35e86bb0cfa32cc65e8cb71976106402f80d501b62fac64d817b02fa0f5c63b8c33194a0c4464f87e305ea1c6c3938557099a13844078c568aaf26944cf4419887e04c420c855718ad10660998c3d1865017e65e805f18ae13848a8405f8ae610fc659841900be10e4a338cc080bf012c33d8c3302fa05e427c8beb18ee133496980f500bd19ee02580390dde177639384f9099a203a20cc5730292051c64f8c330d7617742ea86e90832194c33d899d24e622cc26683192102325a33dc2f5194910661ea8ca9083232922b9c43f0d7614040a48c9f041e084c64d85731981179e0a184fe8ac314e46c5429f8e2219c433d86bd0d760a7c4bd84f502861584280430192862cca14fc5610e220ebc35d8cbd1b1a35f406c804f086236ac14f83d71a5204f42b98db10426443401c8037189a05f4605429f9b1a344414f91c11a510a7e6be8431009e036435e820f027a148c22f829f189a05e40be8c8b0602302a14fc13d041e036414f45618e2217741d786bb0baa11342b086530dd11586388844d088a10b404083af0d760f5c37482c905862ab42b085391626348a2b0c6690baa158435e867d0bce1afc6568cc1194a32ec4c885230aaa121c649817d14912c4e35e85e70baa14e409e8d771ad236446c5804f007a084c291910d090e032c9c48c28955b32f46c68d7d1ae236c469480d9009e00f45d64a498622078a388c67b0ce213ac8a88d9e8e0b29245c9451b8bce1754243852288330bd455643e5873e0e8451543af9b2a331429c8db2837b1c440de83af031606547888ebb1c3a10c4a3b87130f46146c266841927da0f94784844508163c840be845f2536375a28dc3af1e2203ec09f812f09460cfc7848edb27a6) (ReplayFast.packedGroup 6 0x3be2641c04d0092388a629c1391ce928fe11081da946328fc0d78a3098433844778827f1dad00fe307803e94bb4c4c110860b14b913e60a484f897a7070c2fe8258979f188c11982bd13092deea749323104e16fc5bd4b1f8a761ac4247858322a90fae5968b1f07d515ee154857a978712d4293923896e71a343c54b3f88621f1259ac587165905d61d68174930b183c4c2827096471a6c3488bdc93cf0b1c4f34b0b97a606bc58542578bee0aa41158256963f4ad456a4afb835e2bd2572c9ef01f227021d7c1a5075e068a566c14125cd22561d08894956f2ea40d78af8929f1a3497d48fd94b6296407c8a26917712b4abd489f91fa2e8244ac39f14611bd616b922a87871bd41e1894f054a227a0d3c591117505d60ba81a711292a8e2c5872a953f4c7c3624483943e120a54ed2d705352a4e1d6922694e71a7c16b881c91bb188c15e94a6881323748278408947b489c8778374819b03346104a1f8bae177c3274a0193720b920dcc21903720dd24ffc03924021f8a4fbcc2d0192387a4f6c00707ee2cfa4eec039006e37024bfc97f1e3d14be069820f0a5d16b62d685ab010506ce0d989dc939702240468dbc88530234214452f849a1c1c29749b385b60c424c2c47b00be1202464cbfd289d22a62ec85e10ca5223e57d826300525192444c04f00923852442c6bd0a264efc2f644258c7a109212fc0e304be0f22006cd99001920ae0d1819f07662e623bdc36b2b4607a23b5c07d07b11b4e1ec864307b91ab624f8ce88ce3098c0f14641819603b428ec2f50f2d04060808ee51c323bb47448c211db1145e09e81351d3504960928f3d130a3e0a25fc36b214512f606582f5112112e606c85b4869719c433e834a884b19141648cd0882b19349ab400d801a109420a4489966a27fa22bd3670351112ea26924c884b003429b441592f64062204c3a11e510fbe28b8ba483eb102424f41cda51e06720ddc9d5072e2a4a0b7c013261900360068bce824b04946f4824f1e5d049612682491bb5040608080d7019638b2080cee5019a386205ec0cb017902ce59e8b03035e2f0a04bc0371192248a04ac1371d1100361c6800c80ef105412281bb061d01063468a1e801b003422b860700ee54dc80e848309124afc6748fdd0166149404a8161111e416c0c086830cea12fc25e8115271201044fb878c80830fdc303840f27fa025c5cc819d07360f4c1ea830f0ca606fc308861f008227b441040418da62124422915f0de201042fc855a812f0ecc1b581e928a2567a04ac07719d2149400684570c0e120c1fb95371fba4afc244908902c2223c82d81810cda12ac33a84bf097a042c851810100664f149c4819d024a0e6c0b78a010da2211c3e584c880ef00340b0888f2942416ca36818103061a0c25f84bd0a4a02b40198077022a33841b881cd061d01de24d905b225a19d422b848f020204940a2864b00ee0f8c31e85791fc6419c444908880ef123c31c857920ce22248448fdc801b05840c181810d7a407425c928f00ee00341e9819d16e6428a03bc63b089500360b0818309724a3c04a8ce903021c4457283d907360ecc0cc8077012e4c1c0064041a06627a2006cfb91ee639347558f970082003205bc6011905025e18793050d061ea428e40798bda025c20a407799d214947ee86bd211202dc2eb85df0ca60f242c1807900ee045c01681f5136629cc3b583ef10c61a2cac289e8816f14740808675097a01fc03b8425016e00a43bd8a010da221143788a3d13662cb225cc09502c2060c0c08609059202c43208145097222a441544b98bbe4acca2784b90b5627aa320c161030602ac1648609012a33a40c085251fba2b941ec839b07660664320888525664c1c35690ed1f723dcc1918eaa8d5b177ca278583256606fc35683ef10c61a2c3688849108a457c378855922b62a72356c583037e1af4356876b0616445436181d115452216304851d105612fc25e86110c3e42dc01981bf03a22a8c3698ab307262cca320c183015647a438a8885006612f428e444b859a334a04ac16103061af404a844b0c824072444ca0114a9112e0c193610896335c0c0860905922224328961f115342dc18281009113060c164860926c2020466b81810c7220ac44290a306ea0c647688f1b1d5622a47cb409582c2060c07286bd111202dc9e58641012a4cd41f14889a66e060c9b0844b087a02045068cd70302182416483e30c7220ac9598885022e428c016888926a2066c3338ae50af207dc7688fb91e363aac7b98c53119d22168f48884936741ac87289b30c02272a325c6470c960f8a52ac6cd222a187452a436d86de0db4041476b965a0e4c54f8acd0ed62ada551c849108a457c378915b153a2a8c2ac4a738bf2496c6604a3da2b626ce1c98395136528b653a8a2d147a03e45394aa395460e4c596858716452a8e5518587153d2a7654e8393163d3116378957c808331140208e8a99d33c6c80c85392021338624e849b0105335e03f929e8c8318e43204cd583660874a2c4bcd81962f32669c643079119063208cd181ca0f22656c639195933064f78a5923022cc265ec539200132ee2eb85df0ca903a624e80e8996f1a9c3bd4cb38c164cfa657c3ad0341238629484af11c132b632085ec99571134224865299531124a1e4c9f889a112432b4485888a)) (q (ReplayFast.packedGroup 6 0x174c2a8817d02f209c400b82b309ee30f460c8081089a32ac29194592aca1ba41374017801205f406985e50ba609c40bc88a3000e00f42a585510a9e027c0848b67066a005c52383e304d218ac09481e103ba422c089808103fe292c019886d0df20214a1e914508be07360528c04825317942e98271000e00f41fb854b17ca2e0c125824d13d241bc0278b74802f00240be88a302f2027c08480d30a964e3400b8be516222d9c476833502f205f43a68a7b097e0cea084c00707ee176c2e98c190ca604241348da48213174c2ed8653271a0c4c6d286e90db632246c2867b1ab9027e2a5854d0b5e027c86a864a813f17942e9817d04e215442a582e90a9a16bc2c181790bb61a0432a809f148e0c3c5c18109009a0f64373839b050e1ff42588b2d10de43a44b7409f8a9a152c2e985e502fa09c42a882e902f2178c9ee844111da04a4084809f14f504a62a8854b05d233641048d0c8213347c0698007007a1be48a28d41180a448464240178bca174c136800707ee152c1a64009801204242e985db002e194c6558d07181d04260948009002e09a40848009025209a40a48b21039a075e665817e839b17942e9826d001204a437486db12e605ec5f681cc82530f8c00b8009025204266588c03015605ec4b981088253174c2f2826d115e174c2ed865102521da422492c482532e9434083150a9615345cf88ab03ae36d200bc009089a484c36a4009802e174c2ed80091b4a04a4134865316ce0cd400383f70cd61a04188827302fe11ec0ef928f0aea32d402c8bb283bf3694094826902fe174c2ed80090ca61a04188854b0aa242d40ef80811a0d09a668186e88253005c0048cff1b4a05fc1e9812916ce11ec19a88ed093e09a4658935f048e02ac177939f270e071c6518c31115a31d2134c62b0bca174c136928f226228440e38c9918ea329c2148c14838f33fc003803d19f504a66d280090bb6179434085d30ca61ba40948315196243dc26841299b4a174c2ed80090ca61ba46338d1f02fe0f4c67f8007007a17942688bed25ae4e1c14e93892716443465a400999fe369434082b5199604a41889371186a32d40048d4119b2092468641298a9636941e98cff0d02154409482ef062a0ba41238d41188e1c8c6ae412982fe15342a585af1b4a0f4c9ee844111da089c31582b50bca174c9b8837504da09a494781c702522fb2134cc671a3e33fc003803d0ce6176c33f86790cd60a841348d5d185609f48868c988e471c8c0878c748eb315342a585af0eb2176c2e9864b0ca926369c683d704cd09a61348acb199122c63278996915b1c8c653431393da001c1fb854b0a9a43041898d4f16de2dc21b3c5e30bca027e1b38197013d22766128bf28df7324c61c8c5d193a1bec6484313800e333c2aa8d4e852f4edc02b805500a61a042a5854d12a20c4c61a889d115a22c414b898d1a56353c2fa8c4e98a3443461ccc390426081c6714c399a56081467c4c0f802e05fa5f6c0ad02f604224cdd38d02fa099e13388af800e152c6a98db5181e266c66f48ab9aa6314417c8cde8963152c2a688ab096222ba5d9c007007a2eca126c249049a2fb2612c05918ba1d325d9d10d16c304e409e8c3884df17942e9826f000e0fdc2a58bb28e9b2d84003445780b2115a147cc25051e292a22bcc8919b202241278456821f016464a40099a3e001c01e8059188e322466c80ef021e1c8438e874d0012082c692400980121be264acc47112232221a6cc9117ae0d344f4433b81f619cc33f8053173221b45b3833a97ef099c003854b1929092e003854b17ee333c1258d4e9a4301b403384a081a7016464c80d317d133ee02c910c9997306c0bd89ec990b001c9cc93ad190932c600383f70ba6154410f945898cf016465880db19310cd667d800685430cd41504b8398ce2e0c1048cca94f729ec65a4a47948e32d2612c04f0092309268fc007086a361267fd3a11969331e6d48d890a7232e264acc9119462fa44cd8cbe9437176c2e98a1a98cf2e0c67f42698412080c663407984d201e262ac0cf167d235e27b800c8ef71dec1b5860500261dec0f49427068e1aa446b4bdb8106584c0fc4bb3a05a2ecc4f447598bb6174c68f86508df7325462a805b000e00f49b986fb0eb22f6c6334c5d98ba327409b8c5498bb04d409e8c5c9a3f435432a4d1b8d5605bc27290949a2b01340248e2687b718dc1ed4d1385963382688c137027a3a32685c27f144d16b6009867705b64b9a144c4e9173107de16685e10bb221942d6864f088656520dbc5e9042e2a8414481b714e207da1bac07f01020dd2684c47b093d341e23d93609a0b195c96686549a071b6c1ec4cfb885e35e267bc0310815025628b80951dd92d16135940104e105c60b88aa496172c2c5a24cef840e10625d8c69319dd0b9635582e4932f265c5d8858c93ef30b44fb8dd899e714a45c948fd91fa28da678cb6b12fd32ee97790c919765754b0f4c29842630a25f1c57720490c765f1831d1d392c563468699162933be3478b1699db1aac1564c9b8c563c2c8378c9b193232b213ec27d235d33ae9099381215e500a58ac69516290cee19d84ea99a7038483f4575809e0124721407b8aea1164243807b2329225656d889516312ade55b8b3288b311642434cd1840e08447a84cc19f32084480f4c5398a6) (ReplayFast.packedGroup 6 0xd4c13681bf1769153e3098aa28a9b12dc3d490c88a971894183453f8de21b1225cc68d2b4e499a1a2c7e10de61f5c9b7853d0a7612e48844289868a0a221b1c13727d60d8a268c49116a512fe98388f289631c5c512400f819e003a240c39510410d26337834888d754040d0446782f220aa22dcafb165d115e0af8caf075a4194549953288832e6418843a5874a29fa214c5ef15a9109635f815f12060eb483290ff07ba0f7c33b868305d629dc143817e882b28ac29f8a6a8823185c2bd43db8c2a2b121e4cae513990e9652181af1469026604c944486cf2bdc5d081e714b1001e0038d1a86ab001c1ed434d800e16b219dc00714b90cd60038bce8667001c5664331800e261212fc00704bd0c4e00388848617001c57e4309800e1092174c007195905be003816e80f3001c03c42e5800e305a15ec00715850ad600383c884cb001c13242b1800e0cca150c0070ea50a760038466852f001c8ce428f800e4f32143c007061109f6003933484e3001c240426f800e0c2a134c0072141099e00385ec84bb001c342424da18e11aa125ca3714b206bc51341d783ae2e92106c76711a508261f3841c83f3449c58b41e18c46288a0efc02b0062116c4144171a68205c20ebcbd1160e03e45a041cd8d1a1aca0e3c36b136506ce4dc82e482530e4c313410f857a321a084c0d70ac103fe3468bb081e70cc407f40bf84ba06ca056c0491619016e63281a280b3083c15840178c021e9a004c20b11e9001e0048cb9002e02b400384cd14c1001e05f80571926014c02d8055008e0024003803d18da33d46bd8dad026a081c1f3856f18d61bba00bc00919720164056800707ee13dc5b59213099a40540798083114211246bd8d89198e013c1f3897318da04d40848c0d002d04260278007001236b421b803d0a9a154423287d9180e1ebc3778213042208342088d271a1e336c42981f8802f001c0048dad086e32e402c83f70bb6152c2e98551002e194c087945928b604241238a1b180e4e347b28c39105d043e0038437001200f41fb877919b6100410691ca821300242a5945b030d03ce0038009202a36b421b803d0a9a154409881470292050c6248d2718da03b4109894906320c8c0fc8cf4815b00246cc40178a9a152c5b78b7106aa2dda004c00900d201b4280800900da005c6d284150012014c53d80bf00ae324c02d8055008e01ac003803d0bca152c2e98551270e02b40be827103ba44345fb40ad8012369400b80ad0dce034e033806d094d02b66d28009015a005c0298a7b01e61ba406985150a6d034e0048055017e4e1c02b8c9300a6016c0348067008e01ac0368007007a0fdc2f185e502fe11ec8868aad048e326a00bc009017e01ac2ed854b0ba615446d280170ca6034c0be817905920f5c0ee812881a7174c2ed8009017e005c3298da500a629ec05680571926016c02a8047000e00f4665817f08221bfc39083d7052d005e0048da5015a02fc02b8c9300ce0154023805100a601ac2f286810dd2005c36d8983208e034c1eb82cf1872043c123817d1139034e0298a7b017e015c649805b00aa011c003803d0a964e1c8868994815b02fc02b80530ce619fc2a5854d14ae29842b18953129625342c38da0802f02fc2a5854d12f2261c1aa8da0801300243398017015a176c08482b301a63692084c01702fa075a069c64d021102b605680170012001c01e83f70ce619fc2f286810a96174c2a8854f0cd6034c0bc82710e82075c15981df038e4e34a2c81e12116291c0ff81130a4600cc22f808516ce324c52586f9228a07320e3c5e50ba609c42a58be5049609340e389e883bf02b40eb82b50eb1075e340866b0cfe0024339801702f21d044f68522838f001c8788da0815b05f400bcc0f001219cc33f86810cd605ec3a08017001205ec340866b0cfe19cc3a0852317da02b49c2885d025613da084d2050dd1005e23d852280130024084897d16ce324c14781c703be0acc0be8179148e005c32681d7214e091c15d849f1eca0d9c22f8c3900b620bc3a68be883af002408481c703be05f44be8bf700b21a0418782b3148e2d9c649828f000e00f4851902f03ad005e4be83dd04ce4e5c38a801683bf071c004810912fa2d9c649828f177a25440ef864d186a163465f8d2b19ba01641058bb283bf071c004810912fa15442a683dd100630e44a88b6719260a3c0cc826e838f0024084897d07ae266c00483d70212027c4be8b6719260a3c607897d0a96154493b81df074a45b40e38cc28213228c004800707ee0824087817d02f230640849397214e1c54164852310da066c2998b128213001c1fb800911460824087817902fa04243f8803d17ee0164094936909ee0a3c26f902f18ba075e45b8c5082532fdc6a08a4708ae3012087c10903ae25445de8c3502520f5400383f70fe205ec0879369051e09a42c682c31eca28444b9826e84e7009ca68426f80b62ecc37d42699a9e32fc6958cdd189e323402c8b61041627fa087c951186a001c1fb854b191235046ae8379021e2f5c548420980120424104817d131908261eb85db0ba6193c2a5855103be49dc60741df9b6a001c1fb86810a961534816831511562b1a094c5db0ba622c2084c54b0a9a437c9d18da4813f039c224887c810305244524017833621b2004c009000e0fdc2ed85e30bca))) (q (q (ReplayFast.packedGroup 6 0x207c7538f03046204d405e406b8cd623941d988c701f224da023c0170202015452f804700d6460c5d58929110e231c0f383bb1ed901ae023853509ee2552023c66b008e221c0358a5f00da24dc2db893114be04442c5892882230e6c02a8051077d011e52f839b054a18a435d881304ce08cc028805505360a9c4988929126e23944338613072a2a8a00bc101002e011c03291650d4a19ac1dc88c7110e0e744724065927a019425c888680cb0e8433588e4808f040400b8047287601a403684ff1ffd011e49e80170c56040402b802500a201b41f08ff71fe210c40238e7d081e117c20d840b1fdd011e03282ef002e04047fb80571fe210c402883e1019e01547b680531d4e18ac02380390c0604cc34e87210f8e33bc37f8499200e080c22f85ff0172496c31b83a880cb005c0808ff700ae3fc4218805107c2033c02a8f6d00a63a9c3158047004601ac03290d32bea39f401c81330222126459f87c3040608048a280b91e86505c0ed82631be9044602b8ff100a63a9c218805107c2033c301900502221c4c93f8ecb100a400c28a906b12bd04462ff80531d4e04cc01c80551eda011c37e8343040a0444872898a881f033c24c87c10f861c3c8a2927f282e3b2c0bb8df480cb0094036918b1e8601942078fee80cb01547b682010076015c7f8805107c2014c753804707ce0194afa8e7c88371194801817d1be9019621880cf0266019459f87b920d6106a00bc101002e1494034805700a601b428084ed1d5a40342678918802f005c1dd893c8753242c88191150da21a2c3ab40178202005a1c7d3c1254a1f3200bc05107c20e6c49b92671092211c3ff87f30a2e2484869860512520e3c3fe801710ce2374443827b059202e200bc6190736005c472880d0752221c8c288c6871f434c49488450de2015c02a858322b6322c47f8521071d145e346805700aa1ac42c185870afa24a21c7d1a712390d4688a892885730584af34101926e008400f8023004a04043748a5f14a62c3c49441018ca2040425c86e70a4a01a402b805100a601b40ce814d02c2057c29b82b906a214041c742b980ae008c65b80ff057224f2204c8eb119a508444642b9a08648bc15c88eb0812233225cc05500a2566215cc899219a2232080c6e70ca214941cd83ad0766064c1db810103060ae405a866d0d1a1b4442286f1097203e48ad88c28973456c46f42b985721a3436888450de212e4819885e897303e4abe885a857323e444c88db10ee0b5c30085ec820319441db83b3075a0f4c1ea839b0dce149402b802314d204042908537196e03fc25c8583115243dc336923f16da1804435410180a21c4431586510a4a015402981010a2e06a439e873f127a1dbc02b8055008e1a3491f887b0ce618042ff86b50b06334415c88511582267a339c6b1264221ec2ff8912897312e4336c8f9035e236a335c3ad02be579a328c551077652c22a8c93d00a2014c2a889190cb22aac48e455180d201b42808550877355bc3108a5f00a201ac16183b9236d192e0c19617030d189e7d48fa30a723baa311c5391dc9183650386c48bdb0e54afe454f9466153c51745e3802621fc12e45d38d3e2f0a0b2c395135d00fe95f957f088602d495c935702ca00fa204c2d70d3210222d6c7cb24e9163617c87508b13157c480830a8a3b03ec09794530b590f86034806d0a02394a1a1c04d23650a2638c927e81733e6c77480b91c620a247ca85391f3e0cde0cd83de85130a2474b80b91c62174c4528147029239b47be80ed066e3e2401a87290e3a4eac7c343379cda02e47188ee9031e066c7618f9f1f3a0cdc2d8845f08f631a46f5433785123a5c7c784cf133a0bd47c342899f3602e47188ee9032e3e7c2e98143114a2f1a05ccee901723b0c1ef818b1d2e064c7cf8f9b01963e740bc8e6d01da14e47ca8449051205242c642899f0e3ba4065851d1ef903ce2d9880e81733ba41448e97026a053405c819f01e6032c19b83bb035214dc39c85030e66055219bc2891d2e3ba409a80cb099a2862144c0f30b123ba468b80fb051204f47cd8f7d068616b419b4289979a3ba2079c58901e6053405c8d171f12068c0ce827f1eaa0f8414480fb0ace139414345899cda3ba4083c139179903ce77487b501e63a5c09a870f0e724baa079c5891dd21ed40a68d170bda178c3068f7d01e63e6c07d86f7020e0d0c12e460d8e1e1ce4a3d8ee88bc717b42c48ee90f6a1c3c39c814d019602e40d185e3051203ec0a68d1701e6159c272854104b917b677487b50e1e1ce4065860c8bcb0c8c2ee45899dd2032c3da8f550bda3ccc38986230e1e1ce43a585e505de49e42c4817d1f39188e38787390c1a3ba22f6cee90f6a1c3c39c80cb0bda183659b8e6c8bdb3ba43da870f0e72032c2f2830528f63df22f2cee92146245474b45e39efa04f40d445dd826a4a0a2edc78705de0d822e9d2131f3516b626c82868b1b2cdc2ee8738880f514c26c825c846f3eec17a8e8282cf14e47da416382c6057c96f4163a1f202d43078163046e4a5444190652bda0b1c0b38033080e121c2c6866d20fe1df22c6c4070c1e07d4243416385d6058c8df40ad806e02b22bdce29064638222baca31174912fe10b84be8ac7247c1cb839313a115861cb924884ab18048d4876104a91546029918e84db16f415d82330c1a) (ReplayFast.packedGroup 6 0x5445b480d10ddd07fe29c8d4682db34fc0a190ac82a3039c0a1840902222cac0ff821d1a9a339c666803b0a8a150c0a8816d0c361eda098c1311a7d07262a4854305ee07220e1c44703d21624110855f280d05c6132823107e505b62708d35009e01840a884332815058e06c80d71a72340410b82e082a3151c2a284cd09c234d4219841c826304b427b40618a9215140308ca1027204f409a8c3b1a32317c09883190672428c67392a702a104c6650813518be04e461d813d1a3234fc0988bdf0a3905462a4854305de0c140e48ccc803b29c495a902b081e0fc49fc401b82da05c200ac015003647b42578ab310721dd441d915f003a27c40b180b5166618fc0a881bf101105460b18b330ab22ed43578ba8803b2acc1cb85f9107220cc836877510761d7c2578ab31276070c482801d07fa080c0858259166618fc116930b176a238c190815084b3057c1e18a5b045653f45e942038eea0bfc16a82d3166643ec57c410d821a131a0f7c543220224144f986af0e05006e2a9868900362acc0f78015174e080c5218b4f0c2e16441ad90c513ca276415381bf12d1080e0b18203142a520c53f42038b22096492c820304f21efc54c89fc84f32a64531401b83de2ccc00a8163156643fc4f8814d0bf20e5c1c08905003620ec2c185cd22be1d7c8c88ba70b0a0a9c5d192b507562be4169906313e5096625785430b22209448289c883df2acc0f784af0aa6150c16a827914261e144cc85fd072208b43648905003a27ccae18259107620e41fe82130e061d7c3ba86af0642238c5bc82fe84f307bc1bb801508be42244f882790ebe20ec8d44279a20241b498584af0a860b54381822d038617c45e984c311c613b4385879f074e0c844f941ef95662e9c2fc82d507261b24419906d055e053441c87750f9620ec4038015016a12bc13c817f02160bf417f874303dd0abea77801a84f3487c00a41ef8be206fc17b826b09920a9ca6541a78be21b2441c877510761d7c8af82d5038608b448289f32b86069c47182ff0b2616542794015802a230400a8ab3095e09e4228814d07fe132423687bb0f7a1eb441d81ef24d109e61ff87df0fba1f848af87cb107a49a426481ef85f21b1a00ac1ef164a417c00a41ef9566129c0f78b5d095e155426287cb107209e20f7cab305aa00540f785c1045e24cc52683930d9220e43ba841905f507be0f78259156509e61c986c684b30e4c88041ef956641b416a85030bf20e4c3648383107205343ba82ff0216148c0c041518d5e084c5bc4015894e2acc2a184b9095e12ec488890d13c62c942fe81c305aa0e44116845309fe464447182590422054415780a5021a1c2417f88010eaa1ddc3b9814f22be41b4381855b26160fe400a8701064e09e40f744ff87220b540e184af0eba1dd431f82fb0d5e2dfa0a8c22d07220b540e185fd095e1bf4384815109da09643ae875b0eea18fc83682fb26161abc279c32116f107be2b681ee89db0abc0524151845a0e4416a81c30bfa200445c81510149114e2cb8b7e855f0e440448453055d12ee55984bb13e112e650584b88977070c49944b99566154c4f181c3072e140c2918f3f134e240a253cb5d095e45aa157c4af045a0b541c187930fc2143a080c52b055d02be05781008933199ca124235846a533a055c02b004e02ac0804237846e3f7a028c0511dd9106e06c879688330d4c2de41f182c207c2207c12d29f5102e08180328813050c17043e18c3a299200bc0170bc500fe00b803e8187005c0614163802e058a1dfc0170a99077e00b81de82e3005c0b8409f802e027a0fbc01703ed0ee600b8d128753005c46b439f802e2f6a006c01700190e3600b8ce086db005c1b64385802e52ba1bfc01718150d4600b8aa485cf005c56842e1802e213a160c0170c610ae600b89ea854b005c44d429b802e5812119c0172c0508c600b86c28453005c41a4203802e224a100c0170f19079e00b82e083b7005c4404167802e21f2099c0170719044600b88788203005c43a40d3802e12ea041c017058101b600b886880d7005c4324069802e2182033c0171051019600b908e8067005c0194057802e020a02ac017102d014e55a8f9080a3059c7dd404785ce3fea012cff5197a3c02011cee70c463b8a010c62104cd007e20c873e802f007c01180210d2e005c5b68966802f005c247801f0a560102010c021003e005c2478953128a12bc34685290fca14ea011c021003e005c2478ae30a4a008c020895280472b8c292801f002e123c34b82b90736419c368402180ae014c0108a6909d9008600b806700da129c0128023029a149400f86cb02c2064c032815f123a239401084b9003e0dfc02383851e5208a46d18854808f0154168865f09e61f6c204402380a2014c0ce85310cd60edc1d9801700ce01b42538057004632dc292801f091e0d4442586f3008e32044b3404791ca007c07c88c680431e5442687930fc2142a00fc93d003e1b9c010401f927a005c036801f1a0e01a42808067002e01b4250845f00a20f8494d8e00803f005c00f806700da1b7425340259a42005a010c0d3002d007e530901c802f005c0238021003e008c0128a52808f040402385510a4a01441f0805700aa014c49e86150cd6239403595e7029a044446389b906a624dc84285830b1615fc4944111873e)) (q (ReplayFast.packedGroup 6 0x12bc4da82d113f60d4c18887c929f10af63f9883685731a7c332936e855f13dc763429f838e2ac20b6c16d08810a3e56b852915bd0a2e6798ba883ef3a0c29c8e5e817f07dc05f427b86e60dc402b42158432085418742238446236213cd22d05ce47fa13bc6950d6d09ae41c88472081081e3e487cb206a20e4820420396be3cdc17c8fa682c7057c0c140978c0e1114226848280ef0b2c0a3806b05c21114226807702f205f404b8a1f09ee43242918607090d025e03b817907aa316427b4077840e190c373863b07aa0f5c0a3806b089a0b2c17082cd11420b0c16484f72c2631640ac814d02ee538c0ae815f065212fc03b80970406017c0128267156e23f43828c4d089e12941d183a102c5080e5f3852512e601cc57b8ab704062bca103c2cb028e0b8416688a100d6113421684f72c262c144b9826b18c60b0c83b8c8b1eee409c7918eb11246081c3f7846e84d7051c4d483b329c63162010c6bb004109963038458808f011c77f425b9722149c5c34259a4320e62110c6e900c1086e3008128841320e43f9883d0a4e1a440c283448407445442586f30a7a14ec34a8b7303ff211c42287f30de2456c47441eb81da229a0e1c1c31365072609f851c80f70f1403d401d85b600720b6c67d069905961d68a3c80f74e2403d41638c320faa0abc0490ac9054635f82e4826315ec71b4123852e0672083c107072e0e4c4df410782ca2a02070d45708421602039c31d00e5033e3338348819b0c34524867103b20b3a05dc0b504d62344478844300d9024634683a113864bea044d1550dd101a609a806880e73dac18e8ea506463eba030cfe3006b00d40398ea3011239ec0308859101d01867ed80891cf61c9c39c8061166e3bf2030c0d91df9003e218800e806b0224224803500c2341c0bf4061806a02240c04035806a133477e80911be205ec7f340359dfa018422484f91f5601cc75180891cf603b43cb891522f200d439c872727520c6419193071ed102460398ea3011239ec07693750e4e1ce459d40899fc63f9c27b8efd00e63a8c0bc8ec9026a13344b8872902fa45146f8808900de1cdc22f85030a4501ce7f181431dfa01cc7f5853916423f6a030c0d100c237c2039cfe3032e06347648efd1c7a01cc0838e7a80e70634764807301f606645cc81971f8e0c6471e80910ace428c2518f6905de0c147e5827f27f63d047f68555071d024677e8fab027a2f32039c4df1fc501a607a804b01b24b82030c0d701963e1c71e8b49019638f404880d71f0e03647ed80c71aaa11cc23e806080b301a4a90403582163eac09e8d5505de45e402c8fc7006a1c9c39c89152136031c06c80d7019637c47ed8f871c7a098c049829505160af202cc277027a01647b48323040a299c39e89150196063c71e405984ee4d14146824700b202e2031c45f1441018614780c4807334fc06680730072307406780611a6211dc65440398176317c0668c3b01da00e402580cf17ea021c0648062819f01846988a0d00e5033669f8147164201ce0398039807200dc0668c3a80e734e465081ff00e606440674073819e34e405d8c5f183a038461d80ed00e6021c5fa817b1a8903860bc8d44819f31fc098808917ea048c39a8ca10176317c69c80d900c234c469f84450b9219846a2847f02fa4fdc61d8d350862033c26280e1099e1f2487a906d0a1213e40ab8d1917c2198a098c0bb18be03d402585490a8e1bb4091c73b194202ec62f8d3901b22452067c5470a8a31c2039c0cf0176317c02580638a92151c51d40619a7e32840918d39089201848e08d1880c335142a38543026205445fa807308be10042178d35086e35340918d3908e203440318c3b0176317c076806117be2cec3cb844b0e760bbc17b824707f6333419d8c1d0c6a334a039c0d1024634e40318c3b007a01cc2178d350b6230741fd829e82a3048c69c84491a0d01ce05d8c5f0096018461380731a01048e21a80631876328427b80e18176317c2a38545099a096c69a853909b6351a031c1310a8e150c0a380631a9a10dc2008b21024501ce0398d5080c7018c1598d3880c7150c2a3813100c6038420041239a72038623280cd97ea05f46a2406380c610d42178d391a6a033460e80e10e1a3542066c1470222340422680bb18be048c15c821b1a32033467341238a9215140728bf50246339c13d84b103d5048e0728bf50176317c030857727fe10fc01884cd27622f8c18c827718ee048a098cca10f4a1c9c05d8c5f1a7e054461d814702da035c06c81630262340469c8ce718fe027c2f28d1882db32843ce873b0176245462f4151994234fc3ce873b166e32843d087250f561d3c05d8c5f00ba035c06880d91a022fd469c809f0d3a34641778d45039211ec4478ccc826303440bb8bf4817705b4698803d0a92151c6508151187602ec6a38197031a307463f80490196023407786eb18ad02ee05d8ca10a7234e469f84490bcd02ee0a88c3b194205b469881310a8e15142a184cd0256049c1018d470a7234e469f8d51269e34d4027842f04121ec43d7879d0802117c03994671a02353410880ba82a304c45cc81511a8e080e26f8d3e82a304c45cc84cd027e03ec650816d1a6200f40308bdf0a8a14e469c8d3f1a8a11249a7945309b234d414390a328ce05f4027842f041234641858bf50f5e) (q (ReplayFast.packedGroup 6 0x12f473340bd87660f5403083bb21da0b2415d8247011a0e6c153815501e63a4475f80bd11ee4e246ee40f385e62a1c5408a170c2a08bc07941559daa046617983c28013398475e80091da903ce105813d06c21e043a481cb24f247b43b18280817b3b547488e2118f63afa046c3d107aa03cc6f6808d02f63f02046c3b307aa0f447778ec502323a7c0ca8e37019602340aa80bd24fe30cc38980fb17321e8c9a784cd1f661f642318fb082ab0f441ea8fbc82330f441ea8ec51dde0eec09a8119033638dc06581a90e721c9c399897102aa1334159411987aa0f4408c80f32c2237b2079c3b707aa0f4477780d105323edc17282cb01e50ace281853681e73ef415984091ce230cc74f885901e50b960738fbd056611242548c3308be112c123807d0a010a6677782990336066471b876d04290b6e10e833882130eb40af838b048617ac1a889030d0619dc33795f1116a417c88582a90346067416d84e704520fd4084852285b714dc1f88b990a420f64a68817e8553210406240b7816e1b0214ccfc30a723bba14ac6ab13590a1656e838f146509a601b89da84c30d7490a4257824e068212ac0e719e109064e78393136d087e256878e841b083495e4153888a2e2a084d0a302fe11fc0c040ef82fe11ec0c0406f9e3e04e480980d903521ce4387806f01de394c08494771da504260bd901c81df01bc80e80ef02f63b4a077c06f1e3e04e480980d903521cec38e8da7203a25fc44887e30b1a0bbc7de8f4b043e098407782712712066c0cb829505323ffc7568109017103be447833680df3c7c09c901301b206a439d91450e721ccc0858e0100de117c1208ed301de22440a983912735090680e8c1b12fd01be78f90131d0a04e470082151ca603640d4873b228a25fc03781911da5085604380bc821304247ba405380a62c544848215072a27044b282d72c02090210acb151212085416b95df01f24a5c4d54215938246042a7857483fb422407c810683eb140c293830124062c9a0e9c2090d8902be30791e9015e00ca0c9c207098d03561be88450726167c88c9050819b27bc045c007011603341548a7f146618545378a37032601841cb80d48327001c094c62b0dd10336003862b0dd2091c04580cd032604a431580b9123622d4b0d419387a60f4405c4129848e0334003808b189a064c0948ab106e20dcc31581d3131e246c1eb8a7713ea039c7818ff7294a37d472083050e3639f40bf85390d3a40140c68ea683a7001c31586e90171064e03083d307ae3dfa094c0070116313406682470c560bbc1cb961b00c2246ca0240cd800e18ac37480cc81c70eb40af959302c5033605c83dd019a0664123862b00fa263c280935712fd033605c812900c2091c31583dd072e2ac404584bf00fa263c2808095019a038c4bf8ead1f7a064c76989cb01ea0d8c26080bd0af5038e4c79356819b140407180cd02df05f480e412980c2091c31583dd072e2ac403e898f000e066c0c7819513ea087411193050d06079c094850109dd04a629684fd2041022e0038a590116185c154862b02522ac41cb825504ae07f41d0930b0b961e441c1876525360a12094c6e91351022e5d4800794b2022c35283bb0d76091c31581290506004c1b582db284e05bcacf81e904d2085441f908b03a64b24003840f031a0f641f681f5118a0164291818285070e5c55842558ebe20ec1c041298252022c0fed0fb166104a6094808a8383567c41f872c82534af441d875f04ae10442488497092a20cc83688390f961d94154822b04aa00ec0df86170e5617dc315872d15620b5409493ef25361c241418343151e0434aa682e51725022e52c808b0382183457b41c1872a022e59883c70116035645a8ab081170eec9a084f714b208ac30b82a90bee0e041cb94831076095401c875f100e07041c185cf04ae0bb4319808b01aa029438487b30b4215ac0fe83671ec5103e352954b0a66152a203c0610dae3f7a1aac5d90bae175495a835525c510061ee86bd02c20f6436981a305860e2631d829685c702c46cb424181f229bc502423d848208f41c583890bc2090c17582e3112d0ff621188ee85c3051c17043fb889a052402b43f9a3da4af45db43f38a6614c400643f18d7a14c4199425f8c76190c12f43138c76190c18943eb92da06921f3c8430fee0f62064c08701921c1c05143c587860b541c986c51072539c1e28af7070e544c34f860d07362f0c5d483eb17260f9caf943eb8c52189453c43e78d422e821e2c3c307261b1441c84ad0d2200e417843c395622a2c0d78a8287632a2c3658ab107622ac407c8a8287632a540d78a888407080c62143ab973206720fcc68f0d69014e0fc8bdc8047014c01143a7831a33a2027c04f0096135a1c7c061072a554c1dd912507ba566c1ef8353141e271c1539156870708ac3af846104ad0d6e81a92090e050d365c48b27035e2bb21a4c1af16810d160e889070cde4b6219dc36b05b61aa41d894ea8673098c4624327885e0f9c40c422d9c9214e4727421b845a086a190cba513aa06bc4e24317864241ec1b5836d0b560c5a190c5a90b4609ec18b431d8e2a080217fc14700d90bf6131821d27962314184827d0c8a11e466a42fb81b203446fd42f9880e2e6217bc1390b664ea2173c11302fd0b96116962f07050b46346852911c2) (ReplayFast.packedGroup 6 0x1be49e4914505de4fc44e98f0c80770f5478c8dd91c3e021c4fb80370002023421c8ac127921c2478f82ef282e4fc403b946508be3c344c78cf68053000410e808d07aa01840739443059e3c9c10981eb00763982002c3b7000a000404683d500c20f4416d938900520c649838131019600f419189150e761c742fa8e6b00ee3dd201ecead00ee3ac472c817b05ea2244743402980020b6c9c4802907aa0234030803d18e6020c869883f1d2a081475680771d6239640bd82f5187e4b7201ec00105b6001404683d5005200f4049817700a6510c04194190cd25652029cd110fde0bdc48a8e0705461ce201ec2db00a6020c3f785b5007a0bdc03b8e5a8107510c17e4053985e31ec647403d8fde16d4769402987aa0f440f1807702dd00161ea800107a23a3400483b7000a0f54000808d00c20f4416d938900ee398433880ed114e006610982051e4e3b742d1883e80130c6456784c0800b0f5478f4001811a0f5403080011daa0bcc1e8800903d20c3c16f96191dba0064260818b032a3af40028dd913ee093ca8a8570800b00241ea83d1260a0014000830d03d20c3c16f9619003213040cc83b7031600a479381e717323b7416e83bb054e00f4165816f09c23c549a1856f00a62cb201ec00907aa0f440028001061a07a418782df2c32006426083b7032a231401dc0771e3d00a609f8111037a3c6200cc00900020f5403083d103d200141868ed51382093c6ec817d1e45002600083d51daa018404682f3000a0eb43fd4001811a0f54030800905e600041d983ad0785000600c83b3001202341ea83d1061e0c3416f9619000200ec216811500d500061d983d507a20c3c16f961900320234004820b00c20bcc09e80050052263c0d4873b0e7a1d24000878306c20da401d8083278200f42a985970332518c814853926ae405a041cde5118a08947bc8439086e3dc47b7847927a900f619193c10aa6165ca318eb2807704f40d4873f041600ec886834f009a391c0ca8e9480530f541498e4700320234004820b007604f41e8830d221a10b408a808280330064149818f018e0ecc0ca819b007a28740148974807b00640ca8293031e034406c808d0012082c1ea806105e6001405e9443015238146e38de51b960c8c01e40bd827a3aa476780bd1ee102a6054801981960ecc04683d500c20024179800507a227dc3f78c2f076e510c72b80f31c520064704813111660d94703872f02ee177470640f3a796085c550827d118900661ea818b000a0edc617801902fa395201ec5e506ca1cba00cc0ef03020c244c792c480031d248a282f3049e0004051400987660edc1ea80191e56023461b813d000a01841e883ad00123a44191810705de0c34090836102ee063c3c18c2d27b100260028009131e0f540cc8f4d0a724d5c7a44009811a0f541658009075a0f5400c8f2b000a023403083d11d220c8c08382ef061a04840c7803c80330eb414683d1097e079400c800507aa01841dd839b054e42240838699050607f451b861d25f608ac852401987aa001403083bb07a200641bb80f3042e0a3447983b303fa04664eb8ab081e70ecc1ea8f2b011a00144e083231d2200260c5819500110066002808d07aa0f4400c8f2b076627041918e91027a062c0ca8ebf179a03ca00cc3b307a2085c14688f303ca0f54046813d000a01841dd839b1382287408c8e67026e4b7c0c7801901e504de15f89b082330bd412c89a3137a03b407890e70d320cba002c3ad000903ce0308e2105e60e643cc874b01e649e40d596191c51006606581770352427400c40f385e6082c0e24009827a38845e68ebe800b0aec1628247011a0f5403083d1001200147468ed5026e0bcc10580f306c21dfc3c087270e920714008811c81e70c6426088f301e5006671082b71bb9001600c808d027a00241ea8005031e391c16382bb058a091c03083d1007a00ec179820b023223cc0aa8131022a032c6208056807b04f47488e210196245439c803d1e560c8c151403d81fa23cca5f8179203900660048005031e02341ea806107a20c3408c8e911c42190473340098316001616382bb058a091c1ea83d100120bbca79872d061e4c14479830d0d06045402b8019025e06540cc80051d7a3b5476e8e1f24f21d1c38794771e32102421e84ea800b0f5415d80090e5a00640ca8e4707a253cc1868115025e133416282c700ae10b404688f3186e04f40d6910d007a00ec0028f451d7e3884144843b1e8d06b661687ef02fa102480e40198576002404683d507a20b144798c3705de091c00c8e8d1daa130409b815480330b14163800907a20c3408a8057085a0aec04683d511e630dc1778247027a048401d815500320134191880b13b6371c0659389026100661ea808d00120f4416282bb11e630dc163830d022a015c2168e9500323794186817d1eed05561b0877f0f021c9c3a481c524f2004408e8e94824304f461b8e911d7e3cac05ec32311ce1792004c247011a0f5403083d10766002405e81191d220c8c7959619005a048417a8e67297e3d2a090c3b30785046604683b307aa046403040f382aa018205ec3b3011a0f540ca90a3017a3af476a8e61024206b40d593d71db902f60308119039500261d982c90576091c04683d500c20eec1cd82a721da02f40ca90a3001203cc0e5cebf1c42))))) (q (q (q (ReplayFast.packedGroup 6 0x1934004852320390026031804d0c7a1914000933705920b0c16686bd02c20fcc29882b5052e06740bf85110a820ac40044063809a193431e86450586000480e85230d7a0a5c0b081a280bf028c29180a70146148c03182c314da29341d488310a4a017a053c00100b213dc03e40a3814e018c16180a309660ea408483a48147018c161956f14b5018e16182cd0002018c29280a3018e032e0b08c6f0345031e0008525059205840d181a1251e002423580ad86d61002051c0630a4a255c02f809f8a460ea202fc95705920b340008523013e222c326863b0c86115cb07805f19d20ad4a5f81830652053457587f91615018e0008063099a016405183d70c9a18ec32180a70a460b2444582cd0152014c03b8fdd015a060c05ecd9b056902b616482c30002057c0c690890ef612fc240807315bd02a6164888b059a000402f8f2120023efc67482b505f62b6403b818303123aba053c0a307ae000429884008147027c051804b009a287c51c40a3813e0b0c16680a70146058463740a7813e14c44bf40a3813e056435e83090ad200040bc85310345027e00083dd0a46023404f901c80a70b24029408d8592222c80e8b0500ee014e947805280c713dc03186e7203a12cc291407d8dce4072031c4f700c60b2416182cd00020ea429186bd00fa0f5c326863b0c92190c15a829702c210041f5817f0a22144c09f90a304ce01ac0db842d1a2a021c0418fad1dfe3fcc7fe8df3042604f405640879c6a36ec70c8e510426424c134408384fe377c76c80191eb101f600083dd0752148c16482cb02c201f41f5814102ca4224ace812f04e6002203ec00105924efca8d90892b3a2ada031c06105860f5c32686e70c76190c1d484f70a464a1c6a18ef90a26097c14b802880bb1a3434b8b88806f3f747fc8107006e259202cc6e72875014e0c88182809b000404f933680970b2c166800107f619241ee403d92ca01840838037872e23ea014cfa51bde38ec00cc13d042900461ca896480170a0c08c4005a41e2d02001d24b146d00061d9800b00260014001818b0002098c004812700da04ac10e817f03060c0c008840909c6111417c829d0a35002e0018001000a098c0c5950080132e640bf4005800600041e8800b028600140b68009025d00160018001043a002c20483ad07aa0eec55b84e30286062c1db80050a02519c070898f143e2c548648b6d0e09002e001819907aa062c000800b002225fc851817f01de223a008c00303320f540ca8e470002087404683d10622045480e817d04aa25fc70089f700ae044401b842d1e3e2eb4811400b800606641ea818b076e0eb4000867d0cee1a0c08293e3061605fc041897e800b0a340024009805a5192002c33f260d000e00c8001000a098c15d824707aa0234688821d00c20f4400489f70006376470f8037010e028c384871f0bea39840058f271e3e113417f400b80962b040268f188007012c131824700c2245439c873b0e7a1c9c3a291450e3a1e0c2fa8029007a002c6088dc301fa014c5e2811d099a000c00880591bca06c4983833d068201741098e050aba0a440b8825c80bb0d8417794bf1c010166266820503da44342b58417085a10ac6fc405386320c8c9838de480171cec8a287390e4e028c0058087023a0c649838130807b372c15b8e0c8053233c2da93990079002600c8001000a098c15d821d011a0f54030802900ba002406883bd07664c1c6f2832303d6370c1708e0080130f54000800504c600a4580805d0032023410e806107a2002478c81eb1cc201361708f1e8053063c00c8001000a098c15d8247011a0f541e880290012376475e80f52732450408e40298052372c46785b5007b0cb46f24029922a1cec8a287390e4e028c9cd800b023a0ecc19193071d810066000800504c6091c1ea808d1a223a346e380d103521cec8a280a32736021c743818f1c11001604683d5003200a474a8205009a3a340028dc701a200dc6888001043a01840d489db0e7610b438e803d042a382201ec18f13ea3a1c3f18e59028e3ab2014c3b70052000200cc3b700020064014c3b3260d00660468029040a084c02e8019076e001400083d51ef23794a218f71007a38a448a80870e7645149f880a500c63dba01ec3d5011a00a410283b704263de467e8001043a037c16794550c6e0a5a014c019076e00141ea808d1a22000410e8061005201f44c782cf13ea031c02989150e7a1e0c01e836080a7344418c8323260e379410a8e288053006402583b7000a0f540468d110002087403082cd00520c6419193071bca00dc068891513b61cec216871d00ae17d473581471ee900a600c800507aa0234688802913ee450c1ea8061007b0bbc01dc3ad007500a6000808d07aa01840c7802906c20bbca3292df00770ecc08340298efe1e0c393873d0bba426c6e54019876e00141ea808d1a22000410e806107a2002401480df031e0b3c75e80f500320eb41d9811d020e176c3974019840a00648458edc80530f546ec8cc50002023403083bb07a2387c0148f190076084c1028f271dba06c49839345107e422c1a08be30522070c4d9856b0aa609bc78a8f0d00b21194053832716ba2d6c128810080770f546ec89f700523c6470f808700960004046806103d6398401d8f27007a10c421a8f151e1a0fa4956403d806e) (ReplayFast.packedGroup 6 0x4bc625850d0bd603ac15a851f030211ec9438047004600847668f170ae63a02010c0db03ee1e5c78e8eb706f207d4594401f8a1a4b5c2de4019834606849648b9929ba1a945e581c108d500461af91ba801f463420f84f08013002430382c300020084013800f0d761b9c8b2862112ae55bc02c829707ba1a2c29284f700560d4c00880190d6a3a14416949d00dd0066165956f05860004373912503f6459433b866707ba188430386bb052e016416482cd17120a1400582ef04f60dcc18a849b28de02fc0ee8fff1d0a09c401689a5025e3ab408d83250f2e3b62008c5250dce101c8b2400f80620024010860705860b3400080370022012c00c8c5902f6003c1ee864f1826059a007c0310022000416682c30012008401b801918b205740a6807709ba451c007804b004e148416482cb07ae18ec2bc8295003e041c2b1908900161a4c294922e803f0c744a34019a7120314132815d08c605fa007c011001e0f5c01a400f802200dc01884cd001200842908607058600041ee863b0032189c7d18d1d1dd6104c26f80d9052e3e8474c8e33001e1cfc48a40198012008400083dd0c76004402580370062181c22f82c30c56006477b8ca51df60a5c1098c59228e384403b817b11123bd44ee8e5d0276315200cc009004200041ee863b0022012c01b80310c0e0b0c09e80191a7a3f6414b821318b2451c53e807702f63f340d489dd003d006609e800900020f7431d80310c0e117c16182cd01b206a439d914500324e240628297010a02945fc4019827a03640d4873f0e7a008400083dd0c76012c16182cb18b2451c26e807702f615e44ee829503f630a4641862f15823f42008c0370042009c0048607058600bc1eb863b0c9200446a18ef91fa63f847d2829701b210e4109813d005238ec0d4817d08ea01e4024873f11961bfa008c037005e0f5c31d8649003200c401080270012148416480110652158c844912f0015006601080270012181c16180011abe3eb477f8ff31ffa0a5c09e80d90872084c71f81a90092006439f86ff02fa11fc23a807924f90046017864907ae00c401080270012148416482c3189a2594008839720660c041e188391066585425f87f3206a01aca69946f01fe2cb452a883720b100be0188021004e002429082c905860b3400083dd1fc63ffc1a9802f189a259401e903304f620e4b0987f301fe1ad201bc0310042009c00482c90586000499b864d009a0ee41b7961500bd00c601080090a420b0c00084f70a6e25ec282803107ba25fc0a083b880633c746cf80090042181c161800107ae193431d8051052e04f40d1822d02f608546ff402f87ba56741a98563211226d4005402b82f20eaa013d0fb0211008601084f700fa0ea2010c0092c1a009c16482c305960b34000805900620084015806a804300040048031005e0f74324933700b20084b06802705860b2c2169613052a07ec029814d030600dc8518c611ff23f7480d8ce9189a0de40cb84e509d228dc5968e4d002e09fc2c78c9702ae3392029c2cb00020b0c0048031005e584c14a81fb266e0164010960d004e0b2402990a300c605dc6308ff91fba33a4008819709ca13a451b8e4d002e09fc63e4063890a0e9c0c14053859600041618009006200bcb09829503f601fc1ee864900b2583401382c900e600dc0bb815b29c612141008ff91fba406c5788c4d00222cd201bc961030500be16582cd07ae00bc03240318012000402c80212c1a009c16482c3059a0a9c0c380a1006200dc035812700a60f5c1b6816700bf00f47ff405383660f0c10181bf268a01cc02940378002016416482c305960a9cb09849b005e0f5c14a83c303f6080c0df805300e6017c26f803680bf00944b28c4d072e0d5c31340539382041c129838080630b341bf83d704f600be24d809720390086004960d004e181c16482c305960b34000802f00621cc422a824500d600841d48127005606040c3805f00a658541b9830d009a0b02029c2c928ca014a02fc6ab06da0d2c81882ac80a70b2c1e1820307ae500c80e402b824e01940a38115014600da013c0090c0e0b0c00086bf2a52057c1c581810bc2428c09140098592000400490fb0212058c00d802b29a1002600482c9059a023c053802710e605fc29185130d7a14c412f84f71fc601bc7424027814e023c00482c9059a009c2988523011a060c029863b00c5009e04180a700be1b2c16482c3059a000404f84f707522e640be83eb018a009c18983dd1ffe3f8c96889651e96093c70040838216029c292808f00be1b2c1618001015201dc0ce813f214604b403589a906d6027c1d4805d085a18ec32486430d7a1444289817d04ce06dc04380831c7e006677f8df300323eb2041c3a10105021e52784ad0325020e68a8a370106021a054c0a705920b0c166800100a6065c291877b0d7a03140138117028a0f743698388814f023c16482c3059a00040d181a1251e060c0bf846b0a4604fc07d80cb015a04ba047c00900be1b2c16482c3059a000460f816102ba148c04f888b011a13341eb863b0c86023c054802519d214a403b864b03120ca425f83e500e60a3a047c6cb013e148c16482c3059600040c8818d00ee3fe47ee80a3189a00dc00882d1011e10542f78b1c81471aacad68ced14021a0c1fe406380ee190c05e4009809a)) (q (ReplayFast.packedGroup 6 0x57c4007403782be004c00483ad1206489c01382eb030254d41ec4013801e004a01ad03f02be54a41ee90ef2c36246c1ef400faa7a0f1c00740338d2e2c8a010c22707f5007e67584f6803714a4362853f1066211487a905480330e4c0e9400f86be0eec35d90fb02be417c935910b12060e2c337868304860aa4aa2815106661daa002c3bb001d000e00183bb174a006400285252592006c00f8033175e2bfc5dd8a410d4a552c18385450d1e00842ef8ab910720bc42559480806700cc00fc01f0037000c1dd80050a4a4b245d28503095e096c5cf85450d1e00d400d8aaf15ea2d944138184806b000c002850304b61a8c1dd8ba50652015422d4005974a00148d3911b10621f9c413853b01b200d434991b90d6216e41ac8439125e24ac3e2403580322e1c019c03306522bd2019caf50037000c1dd8c5b240614d477990fb025a00445e5850517fa006a002c01900060eec00f8033175e2c1c19490fb000a0042019c019170e243c001401f8032000c5d281af003e17ec4878b38803f00640018ba5175e0f1c1a4401980060eec5d284cd006613dc00c801f006a2e442569479234e047c8dc87d30fce134c29d831f063603646ad95b311220ae201ac003174a00640d785fb165d007e5d28019035e1334520825a8033133400183bb0032149412d8a41006a4b241c982d5173e55d43624019899a000c1dd8033003e00dc2998161003100de01984ad174a00f490d86c1006e0bc42df892d160d00f65d28209172100de01984ad174a1b1490d86c107260bc42df87dd222e43ec5a04035899a000c12d8aaf081e2bd2019c6911749007e256801f005e49d401887d3079500c6378921b103500be3e487cb0e0620e490d401f895a007c01692750f921f2c3e887e909a614ec09a80f701b24dea016d27301e248343cb87d501b24c3a00fc53d24c61fa493985ac8007007c00184ad0a561fb434b819323ba09ac29d87d501b2134c07680290f2e0b4c17b402984d60d6c40e88332435000e00f8221170e000c2988175005a006c01f849f174a1ba4014897f072633ac1da83b0805b2e1c19480030a6205d400f8ba52b9e2bec014ca4113120102001cb870442007c0018329116a00a41ca81d7003e14a48d388311412211457389c1081a487c44a402996822b6c25786990d6d000e110801f000600a434c8b6d157e0e5c82f8a0280532e1c87d80288007088400f802d07262afc2578529234e282413b8845150e2e7c1f08002805b007c5a084af0a5247c45d2402b8766415a014c01f075a057c114823d160e2e7c2578276803f00a4569802b169a0eb482f815f21f6284c58c8381072e20e44198039003e2f0411e8229173e2f442579228805700a45698393044100a601494970dd226a41f7402980522f0419488b507dd00a601488b5169900a650983952afa20e43e59275021612b40e3803914e62c62001c01b127e000a010c6c520660fe41c989f9235a2ae200fc4ad263900061f1800107b9006e0dd8393072a26ea008d2030a6a04b47798c0901320042007c535001d005e2998161000d004e374842480234a1c96486e10d461b9431483e7000e577400883d70a0a189c0c4934b025a41dc6418c290026005c7e28e391272342c7b04017a50e2fac06c853902f242b473c8fe917de2fc2009cefb1dea3b5c610899280234a1c96483e7000e0f641a98011002630045d28b9f0d1e25aa009cbeb01b214e40bc862d1cf23fa47c2892f042210e45f840118d461b94314800f2bba4a1c96483e7000e3e047ec8ef701ae08447ea8179215a39cc5ea8fc9027210dc008892f17e1004610880d7019a162c493910c801f001c00780930d461b9431485df0bc2007c90980112682425c1e0940307b257740094011803e2dac5ac8021001e001c0bb921325920f9c35189430036024c37286290bbe17842e886bb2bba06947798501020605ac8c684450066005ca64834528060f0c344801104050086003817b001d007e003800f0d46250c00d953b104605ec674401b834a05ec05a84d90d59003e007815d000d003e35d92c9000e1a8c37086e50c522ff41eb800e8027034c16282c700da22848c6840b09e9003e5fe82c728e201c42ef95dd00da004c0e8805b01a6003a009cbfd00e20b1c16295dd00da0a5415386110bbe17442d786890022122c0a98179003e123494380510026100c00d837f00520f0c17a81f6803f123c83f909123ee00aa009c611091a100c00d80208023557424f837b002233a40658522802313648c6801716f9001e964801918b617449018519034627849c481a1003e060c291807b0256049c08b8013021604b435180110d7600b401783d925620c140e48287095641140188ba5000e27ba018c4c7024a1f3c4e089e9064220b43499318805f037c167822324264242016c6110ba24e240ed8bfd00e20a9c16381bf271200ac247845907ee00848a68b9a80570084014cba5257a17cca1a4021804225dc8f68839057a2e7a010d0c50b1616445cb401f8032068c901938902fd006628c81a30342004400c817f1796250c9c4866709ee00840c08d09250e007c1e193890c521aec9478107001609c423f8185047632cc41386f1016d008627b81a3002200640bf93890dc618a44a186750cee03745e581a125921aec1778311062a05041eb81b917f6) (ReplayFast.packedGroup 6 0xd3486481df015225fc2eb85eb08ba021c072961b01a2160c1738233001d01060208083072a0e5c07a88b501390106000905f01ea0e4c04e836b024d001e2ff804124d2001c234412f802600241d683de8253004c001813280b32d0c50284271611013e257852916da47c434c8af6802b02f400a805880830104578806f124a013a063c1a90e7e2fc4a0884ca80eb0ecc0024027913e2cb2009c12900020d4c0098871104d004e01384fb0025009e0948027018e01d407a811387260272013d10b075a009a03ac129003f22d44d48126802703b40948075002605842cc8b89147214c413a845d12fe2dac0008975003e04b40959453077d01d600995cf0a42048a009c12f0026044c2cc878b041a2e2434c807507422c240618a6a822731e400983db06f2031a009c0131661033e4f78395166102ee05a860f046a033c08a811301760e1418281d5012604a400040cf816a061a002c005019d038600280e0811700140454039800a00e2063c005018d04a60028128813f001404f40b3800a02ca098c005091104be002828a811300140444015800a0052093c005156d048e00283a8806700140194121800a28b2006c0050019047e0028c4c823b00143cd4119800a155a08bc00511a90446002897a821f0014410410b800a4222084c00521d9041e00289a0820b00144ec4103800a2c6a080c005167903fe0028bbe81fb001455d40fb800a256207bc005174503d60028b3281e700145ec40ed800a2ea2075c005169d03a6002853681cf001456f40bd800a2e5204ec005156502660028a14810700144f8407d800a27f2037c0051695017e0028bb880b300145ce404f800a29d2025c005179101060028ac8806b519c2498040801f26444f282490791001e1fb83ff2afe005a002c04f000a003c1dd92c9000e058402540058a6a016436b86d90a66149401a800f000a4af45878839165a475c59340598a660eec892800f009700d40028b0f165900f61208397072a2a3200ec14928b9006e1bf806d02fe062c0c7814b0132015a00cc037146d005e00b801b0032017c03e8009009601bc3508c232c360dd425080bd044e00fa00cc01b0776006429992c9003a2d6a00cc01b006a006400d827500b213dc00b803d163a134454d83931fa5006600d805916a2005c01e8b1d00322a5a02cc01b007a2c741dd890f000a016200bc01b002e013e1dd80e8802f006ca9e8b1d0776005c002402d89320d1c9a2808280372d7401b809d163a1b2c027839b019e00b407380c303e203ac5a98b5b152e2d5c34691f1072648bc30c8507003503ae2948b5281cf2c7402783a1148900b65a88697013a2c7418c84ad0fda14ac0148207098e0b5401640cf86d65674094808c80531a5c256852b0051013e067804f16a2039c194809c81cf2c7406a8a96819f013c5a8809d163a14a40678b5721c621141be81f106522a6a067c09d163a030c5ad8b53148a0a844a7895b152d013e2958697013a2c7436880d5108e212c3e587d50de612b402785990a76414c93a8b5503fe042c14f409d95c22c7407c8b5a811b002416c408b839e2cca034c531024e095c1db80ea8087000404691c0808300240204039967a2c0c1ce8a62803b2c3c5ab40119b8a0c8c6f14005806a00440d7800515de2e0435283cd257a20e45879583171d004601a80050be64af45878839106620f43e587f321ea1bcc0d788bd095e131c0088aed122e2e1411f865b0a7614f481b8497092a171400e8a4f029e04e43cb921507260aac2ce872a803b245c35d92b5003a160c553868704c21ae2008c8bd257a20f4379883321ea20e43ea8b7b0d22149c9b6920d28f216742cd80690a75001601a89df000a06bc5878af2800b00141dd800f065200441c987fa806b2e4c01a9203011600144f740358072003c5c484b50be62e8459885450d3655ec29385f30d8251e401a8bc305ae00b201cc9df00722e4c5c4804316b500e65c989df09ee02745c486a10be6003c01c8ab100161b0429f8833166224d44f7881121ea0b54045911726de2f0c2e99075079e17140a681a715ee4c245cd81f3256a28fc3058a85019e169c2d283d706de039c4c081248073277c5c484b5001e2e2459889ef011655f41ca833b107200e45398af6813b277c5c98b89016a17cc360883910661f2c87a936f029a05fc0859274812f0274a22809b012d03ae637819e81d3002402583de81cf2a740ce40e18d1a1a4c56f40df85ea014204ec09d288903760b0852281b706bc4e04035a57a475493a40138c56004a013c62b0069003e315800e800b18ac00240118c560042001c0270005016602c80028013002400140d386aa000a068c2e3000503360f0800281970c5c00140c78c56088205fd105000502f66828002816f0e7c00140ad866a000a054ccbb0005029e8aa8002814b2c7c00140a39192000a04cc0e90005025e174800281270e34001408f821e000a046cc9f0005021eb0f8002808b01140014085968e000a041d41b000501fe6d1800280fb258c001407b90c6000a03cc2a5000501de406800280e7589c00140718536000a037d56f000501b699c800280d7202400140658c8e000a031c6390005017e310800280b7187c00140558c12000a029c6070005013624e800280971b9c00140498caa000a020c653000500fe32b8002807b))) (q (q (ReplayFast.packedGroup 6 0x1f543e5800321f60c6400380eb02021a4493a82f72419002e0098003076620f43798833206a20e43f9800521f6001c02e91150d9a18740058a37165a034c0528b3080170014003805d106640d436685c30b7620e43f9800b06a613ec55888bb1711002e009808d000500160098525000600241d98005005653fc0b081a305b211ac9478161006a068a001c037003e00dc0938003000e048c0058521002e17fc1cd805d247d002e009800100060f4c0058715000e048c27b8009013e014c1db800d048e02ac05a896903b602bc0ea930700da006c08a8b9902f2024c02b8095008a53dc578819b00460144943820f0022511c2978eba801b00dc0938003076e00dc003839b00ba1b44422802d000e017401b8c4513822db40d780588017000c0038123001a005c290839b006e002c1db804e8017004c0018037076e00041e180070246003400b852100a613dc1e9800b007e01fc07485e9046e025c233400b806e001c091800d002e148407480010786001c27b800307a63f7c7dd803b06ae002a006c0370006456c41990350bfe0e6c1e1800f022e0054013800d06ae1a44084821f01cd003e00180070736017497d86cf0b8e20541db80188007004c00788b50042009c17780030a4a00241ec8353003a1f4c3f388270a7a14eca6080d901d6040c25682d70d3e00bc269927502361e5a00ec00f116a008401390d70de21b048f6915b008216fc00b801d222e016c02540218026000c2928007001201741ec835300422e24910826a8043001c02e800f05de000c29287ed095a064c01491dd01e2106c29d401d80260dcc13c81d9016201aa007c00f06a6000c01b80150a4a001c02e83c3069a09ac3f994c115ee0e1c5984015822e009c00686912982209c2568030801f004c00483d8801b009c1e280ea8007004c001800f000e015400483d9002a00941b880ab004200348f4801d0086487c90e808f0072005c050817b091e027c033844f0bfe093436040438026015400480ab288a4e24022806b03b20484578839d074601ba012c0130012000c00783d9000e005402a89e7080a0dd40068025002e00fc0568048804b004c001800f00120f64003801506a6007401a801f06ea279c22f84a1007200948ad40398026015403980cd01961fd201ac01302c211ac0d0938925ae01ca012c11f000e20e441987f3206a530408e803900ba0cac01a401d80260024001800f07b2001c00a801d004a279c2028375008e010c024404f800e04c495d904b02310126009800100c6000c00780090552128404d83308087487c250402580260024001800f07b2001c00a805506e202ac010801f1ff50086003800120e20084040808901890076009800907b2001c006801d0049000e009910b0006038a01ac007146e03541c383e50cb228a2015c0070221009e00380b2803f001c093852b0699003e009800907b2001c27b8007002a003c00f8b99031203bca98401f8026003c003800d0342007c1b883730126037200fc00702c204447ef8161000e00f4085800b15d2158a00ac3af02820692007d287019e003c1ca80da801f0d4c00380e101161ad441387f30de209ac8198104800f003c015800f0252007c0038049001e00540b08531076e54cc0d0401f809200541e18017024e092c4ae8428800f004c024800f0002002402a804f07a6573c0b081590a6228e41e185eb0bbe2ffc068817d00d200d4003848f03ee037c94340078026003c004804f003e28e49598043036a2af43448941009206fc5ff80a12b9e005c1cd8027000d013e00f8049001e058429881a313ce31ba024c013001e0024024804e80b7148405d404f801e016c150804f25de0efc3538129002e0184013d10321c6009a030c013001e0a84027805b25de005c09483bf0d4e018451c85eb0a62077c25b816900120e6c42b81a10346583c05f84e3251e01c4845812513dd0186009800922b620e401387f320d607e41cd906280b70584007404f801e0a840948126809301548f48043802600240b0853114722ffc118812b2c2101063629033021d0056ae7800f802a003c01b804f0e0900b600c861d005a2b5c5a1869921ce0e8c2f7884510f6005c0c286f123da1b7c81989d0805b2db45b1868d10ad005601b8127001f005405e8013002a0ca409683b3006e010436288390eea1fcc5948b93155202443468a51153e1ad400785830b0e0d4c5c6826d005901063b88b28807f004c004803e802b004c2578329006e0024020809d01ea03b400a839305aa1b1441c883d24a61bcc11f80f70a76123c03d4041895e0ca401b852923e209dc5588b31174225740618a58807f01fc05a80a3168a135200fc013076e002402a83d9243e01cc04787f5043206c405b80cb19ae029a007c0c3171d0006009800907be003c00f8043007e03e41cd9267108e21143f986f1188a456c00b800107662702000c0130012000403f83530082021201fc0130086007c007800907be0004030839b06a60e4c1ca8ab106e60dc41b58083108a1bc48ad801700a601e404989c1007e01dc02485831356016c37a8a0e81071fac57b4043808604bc598404380020d4c009800f003e1a3400483df07364cac93340418b06073200fc01f00c2044c09780f4801f01840098009017214941ef8001008214a4295812f07661c14a7f81610086) (ReplayFast.packedGroup 3 0x3a848518c53179a065c71d400b800643ec003800b22b61b1400b803d0216048c32c85210ac5002e0098005107a1bcc29d848f0a7a20e43f987d50eea000c87d80070012002c085800d001e197432f80110d221a3c07e807d01fe07bc03d805e8023004c41c87750faa1fcc002883d0de614f429d800b001a003c32f865d01b2123c3e5883b22be001c0048ab11712041c04c810d006647e403d843501e6031c3c48560801f036400280030632001c0078ab11712026490685b50435003e06c800500060c6400386b10d6a16e4109843903521cf43c18361117e485495b817301f50036002883d0de614f429d80d91072)) (q (ReplayFast.packedGroup 2 0x3e0038b89000643ec45d8a368003004c02a8247000a000400384f70012027c01f80b500fe487c032804d01d208e466080c51f3237fc0648e4e801b001c0918521002e456c00781130019003e00980070016048c02a800509ee000c18c80091df21b147ef8f83107a035c379853b091e00fc60d82af0b6a) (q (ReplayFast.packedGroup 1 0x1c004800b02460004290800d002e017413585ff22b647743f9923f106614ec1cd9035091e0f6436683530b86184430e84fb1562003c92780c10071) (ReplayFast.packedGroup 0 0xc03a8013000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30279 : (runProg 6 (evenMask 217) (s30279,get4 s30279 0) p30279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h39 h42 h44 h48 h62 h64 h78 h79 h94 h96 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u46 := (R u62 (R u48 (R u42 Z2360 42) 48) 62)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s30279 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3792,(R Z7791 u46 46),(R u1 Z4 1)⟩,⟨(R u4 Z973 4),Z5167,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1735,Z6006,Z1735,Z1735⟩,⟨(R u62 (R u53 Z2762 53) 62),(R (R Z6877 u44 44) u64 64),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u68 Z173 68),Z4198,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1151,Z5313,Z1151,Z1151⟩,⟨Z1970,(R Z6254 u94 94),Z1970,Z1970⟩,⟨(R u121 Z2943 121),(R Z7158 u44 44),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4478,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1317,(R Z5478 u124 124),Z1317,Z1317⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z6453 u94 94),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3357,(R (R Z7457 u46 46) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z4691,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R Z1471 u61 61),(R (R Z5717 u39 39) u103 103),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2665,(R Z6649 u64 64),Z2665,Z2665⟩,⟨Z3582,(R Z7646 u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3840,(R (R Z7847 u44 44) u64 64),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),Z5202,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1799,Z6066,Z1799,Z1799⟩,⟨(R u117 Z2834 117),(R Z6958 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z228,Z4266,Z228,Z228⟩,⟨Z1179,Z5359,Z1179,Z1179⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z6309 u80 80) u94 94),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z3036 121),(R (R Z7252 u44 44) u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z517,(R (R Z4532 u39 39) u103 103),Z517,Z517⟩,⟨Z1348,Z5528,Z1348,Z1348⟩,⟨(R u78 Z2383 78),Z6510,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3417,(R (R Z7483 u46 46) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z4727 u124 124),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1568,(R (R (R Z5744 u39 39) u103 103) u124 124),Z1568,Z1568⟩,⟨Z2690,(R Z6682 u44 44),Z2690,Z2690⟩,⟨Z3613,(R Z7690 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5232 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),Z6142,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2899,(R Z7008 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u79 Z315 79),Z4322,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u96 Z1216 96),Z5396,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2131 u106 106),(R Z6344 u80 80),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z7331 u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4590,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1385,Z5562,Z1385,Z1385⟩,⟨Z2507,(R (R Z6550 u44 44) u94 94),Z2507,Z2507⟩,⟨Z3473,(R (R Z7530 u64 64) u94 94),Z3473,Z3473⟩⟩,⟨⟨Z875,(R (R Z5091 u39 39) u103 103),Z875,Z875⟩,⟨Z1592,Z5813,Z1592,Z1592⟩,⟨(R u53 Z2725 53),(R Z6738 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3689,(R (R Z7729 u46 46) u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4142,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1108,(R Z5282 u124 124),Z1108,Z1108⟩,⟨Z1928,(R Z6194 u94 94),Z1928,Z1928⟩,⟨(R u57 Z2926 57),(R (R Z7081 u64 64) u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4378 u39 39) u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R (R Z5443 u39 39) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,Z6402,Z2224,Z2224⟩,⟨Z3260,(R Z7426 u80 80),Z3260,Z3260⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4634,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1415 u32 32),Z5674,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2607,(R Z6586 u46 46),Z2607,Z2607⟩,⟨Z3534,(R Z7591 u94 94),Z3534,Z3534⟩⟩,⟨⟨Z915,Z5132,Z915,Z915⟩,⟨(R u96 (R Z1657 u80 80) 96),Z5954,(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R u117 Z2745 117),(R Z6814 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3739,(R (R Z7761 u44 44) u94 94),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3800,Z7797,(R u1 Z10 1)⟩,⟨(R u4 Z982 4),Z5178,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1750,Z6018,Z1750,Z1750⟩,⟨(R u117 Z2783 117),(R Z6916 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4218,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1156,Z5326,Z1156,Z1156⟩,⟨Z1974,(R Z6274 u44 44),Z1974,Z1974⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7197 u44 44) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z436,(R Z4502 u124 124),Z436,Z436⟩,⟨Z1330,(R Z5485 u124 124),Z1330,Z1330⟩,⟨(R (R Z2316 u46 46) u61 61),Z6469,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3375,(R Z7465 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z742 79),(R Z4698 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1496 u94 94),(R (R (R Z5722 u39 39) u103 103) u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2669,(R Z6658 u46 46),Z2669,Z2669⟩,⟨Z3587,(R Z7659 u64 64),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R Z7852 u64 64),(R u65 Z29 65)⟩,⟨Z1023,Z5213,Z1023,Z1023⟩,⟨Z1815,Z6080,Z1815,Z1815⟩,⟨(R u117 Z2847 117),(R Z6970 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4290,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1186,(R (R Z5365 u39 39) u103 103),Z1186,Z1186⟩,⟨(R Z2082 u112 112),(R Z6316 u80 80),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z3040 121),(R Z7282 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4536 u39 39) u103 103),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1363,(R (R Z5534 u39 39) u103 103),Z1363,Z1363⟩,⟨(R u48 Z2404 48),Z6524,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3424,(R Z7491 u94 94),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z5067,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1580 96),(R (R (R Z5751 u39 39) u103 103) u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2698,(R Z6690 u46 46),Z2698,Z2698⟩,⟨Z3635,(R Z7694 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3884,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,Z5252,Z1087,Z1087⟩,⟨(R u68 Z1862 68),(R Z6154 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2903,(R Z7022 u44 44),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z335 4),Z4334,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1223 96),Z5407,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6354,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R Z7361 u64 64) u94 94),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨(R u68 Z592 68),Z4599,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1389,Z5573,Z1389,Z1389⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6558 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3489,(R Z7556 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z888,Z5101,Z888,Z888⟩,⟨(R u79 Z1596 79),Z5827,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u53 Z2731 53),(R Z6764 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3707,(R Z7742 u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4158,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1121,Z5288,Z1121,Z1121⟩,⟨(R Z1946 u46 46),Z6212,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2931 121),(R Z7097 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z384 u80 80),Z4390,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u121 Z1279 121),(R Z5451 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2234,(R Z6410 u94 94),Z2234,Z2234⟩,⟨(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R Z7433 u64 64) u80 80),(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R (R Z3311 u112 112) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z634 78),Z4646,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1420 u32 32),Z5681,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2611,Z6608,Z2611,Z2611⟩,⟨Z3545,(R (R Z7596 u64 64) u94 94),Z3545,Z3545⟩⟩,⟨⟨Z938,(R (R Z5142 u39 39) u103 103),Z938,Z938⟩,⟨(R u65 Z1689 65),(R Z5970 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2750 117),(R Z6824 u44 44),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3760,(R Z7766 u94 94),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R (R Z7833 u44 44) u46 46),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),Z5186,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1763 u106 106),(R Z6028 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2806,(R (R Z6936 u80 80) u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z202 65),Z4232,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1162,Z5334,Z1162,Z1162⟩,⟨(R u48 Z2044 48),(R Z6294 u80 80),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z3002 57),(R Z7214 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4511,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1337 u94 94),Z5498,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2322,Z6484,Z2322,Z2322⟩,⟨Z3384,(R Z7471 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u79 Z746 79),Z4707,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1505,(R (R Z5728 u39 39) u103 103),Z1505,Z1505⟩,⟨Z2677,Z6668,Z2677,Z2677⟩,⟨Z3594,(R Z7673 u44 44),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1043 53),Z5218,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1825 4),(R Z6110 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2881 u64 64),(R Z6981 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z268 78),Z4296,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1203 u32 32),(R (R (R Z5370 u39 39) u103 103) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z6326 u80 80),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R (R (R Z3073 u44 44) u58 58) u64 64),(R (R Z7289 u46 46) u64 64),(R (R (R Z3073 u44 44) u58 58) u64 64),(R (R (R Z3073 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4540 u39 39) u103 103),Z546,Z546⟩,⟨Z1369,(R (R (R Z5539 u39 39) u103 103) u124 124),Z1369,Z1369⟩,⟨(R u79 Z2440 79),(R Z6537 u94 94),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3430,Z7510,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z840 65),Z5074,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1584 96),(R Z5793 u124 124),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2714 u124 124),Z6704,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3644,(R Z7711 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3926,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1096,(R (R Z5260 u39 39) u103 103),Z1096,Z1096⟩,⟨(R u53 Z1879 53),(R Z6166 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2907,(R Z7029 u44 44),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z345 4),Z4346,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,(R Z5412 u124 124),Z1235,Z1235⟩,⟨(R Z2210 u44 44),Z6366,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7388 u44 44) u46 46),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z619,Z4608,Z619,Z619⟩,⟨Z1393,(R (R Z5654 u39 39) u103 103),Z1393,Z1393⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6565 u64 64) u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3498,(R Z7573 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z897,Z5107,Z897,Z897⟩,⟨(R u96 Z1637 96),Z5834,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u117 Z2737 117),(R Z6786 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3716,(R Z7752 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4174,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1126 u94 94),Z5299,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1952,Z6226,Z1952,Z1952⟩,⟨(R u121 Z2935 121),(R Z7127 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4399,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1291,(R (R Z5458 u39 39) u103 103),Z1291,Z1291⟩,⟨Z2239,Z6426,Z2239,Z2239⟩,⟨Z3331,(R (R Z7444 u80 80) u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z639 79),Z4676,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1431 96),Z5694,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2635,Z6620,Z2635,Z2635⟩,⟨Z3550,(R Z7622 u64 64),Z3550,Z3550⟩⟩,⟨⟨Z956,(R (R Z5147 u39 39) u103 103),Z956,Z956⟩,⟨(R u65 Z1700 65),Z5982,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2754 53),(R (R Z6847 u64 64) u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3776,(R Z7781 u64 64),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R (R Z7843 u44 44) u46 46),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),Z5194,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1787 u39 39),Z6050,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2817 53),(R (R Z6941 u44 44) u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4252,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1174,Z5354,Z1174,Z1174⟩,⟨(R Z2053 u39 39),(R Z6302 u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z3012 57),(R Z7238 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z493,(R (R Z4520 u39 39) u103 103),Z493,Z493⟩,⟨Z1341,Z5505,Z1341,Z1341⟩,⟨Z2344,(R Z6493 u94 94),Z2344,Z2344⟩,⟨Z3390,(R (R Z7478 u64 64) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u79 Z750 79),Z4719,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5739 u39 39) u103 103),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2681,(R (R Z6674 u44 44) u46 46),Z2681,Z2681⟩,⟨Z3601,(R Z7679 u44 44),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3876,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),Z5226,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1837 4),Z6126,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2893,(R Z6995 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z281,Z4310,Z281,Z281⟩,⟨(R Z1208 u32 32),Z5386,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2123 121),(R (R Z6334 u46 46) u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3078 u44 44) u58 58) u64 64),(R (R Z7303 u46 46) u80 80),(R (R (R Z3078 u44 44) u58 58) u64 64),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4550 u39 39) u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1375,Z5555,Z1375,Z1375⟩,⟨(R u48 Z2463 48),(R Z6545 u94 94),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3469,Z7520,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z851 65),Z5080,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1588 96),Z5806,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2718 u124 124),Z6725,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3651,(R (R Z7723 u44 44) u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4130,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1101,(R (R (R Z5265 u39 39) u103 103) u124 124),Z1101,Z1101⟩,⟨(R u117 Z1907 117),Z6178,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2911,(R Z7052 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z352 4),Z4366,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1254 57),Z5425,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2219,(R Z6382 u44 44),Z2219,Z2219⟩,⟨Z3245,(R (R Z7418 u44 44) u80 80),Z3245,Z3245⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4619,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1403,(R (R Z5659 u39 39) u103 103),Z1403,Z1403⟩,⟨(R Z2582 u58 58),Z6578,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3505,(R Z7583 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z908,Z5114,Z908,Z908⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z5861 u124 124),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R u117 Z2741 117),(R (R Z6792 u64 64) u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3733,(R Z7757 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4190,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1134,(R Z5304 u124 124),Z1134,Z1134⟩,⟨Z1963,Z6238,Z1963,Z1963⟩,⟨(R u121 Z2939 121),(R Z7134 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4420,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1305,(R (R Z5463 u39 39) u103 103),Z1305,Z1305⟩,⟨(R (R Z2290 u106 106) u112 112),Z6442,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3351,(R (R (R Z7448 u44 44) u80 80) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z685 78),Z4680,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1450,(R Z5699 u124 124),Z1450,Z1450⟩,⟨Z2660,(R Z6634 u44 44),Z2660,Z2660⟩,⟨Z3574,(R Z7632 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z967,Z5161,Z967,Z967⟩,⟨(R u42 Z1720 42),(R Z5992 u94 94),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6868 u64 64),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,⟨Z3784,(R (R Z7787 u44 44) u46 46),Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3795,(R (R Z7793 u46 46) u64 64),(R u1 Z5 1)⟩,⟨(R u4 Z976 4),Z5168,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1739,Z6008,Z1739,Z1739⟩,⟨(R u53 Z2763 53),(R Z6879 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4206,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1152,(R (R Z5316 u39 39) u103 103),Z1152,Z1152⟩,⟨Z1971,Z6262,Z1971,Z1971⟩,⟨(R u121 Z2944 121),(R Z7164 u44 44),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4480,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,Z5480,Z1322,Z1322⟩,⟨Z2295,(R Z6454 u94 94),Z2295,Z2295⟩,⟨Z3359,(R (R Z7460 u64 64) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z4692,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R Z1472 u61 61),(R (R Z5719 u39 39) u103 103),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2666,(R Z6653 u44 44),Z2666,Z2666⟩,⟨Z3583,(R (R Z7647 u44 44) u94 94),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R (R Z7848 u44 44) u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),Z5204,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1805,Z6070,Z1805,Z1805⟩,⟨(R u117 Z2836 117),(R Z6961 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4270 u39 39) u103 103),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1180,(R Z5360 u124 124),Z1180,Z1180⟩,⟨(R Z2079 u103 103),(R (R Z6310 u80 80) u94 94),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z3037 121),(R (R Z7256 u64 64) u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4533 u39 39) u103 103),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1349,(R Z5529 u124 124),Z1349,Z1349⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z6512,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3418,(R (R (R Z7485 u46 46) u64 64) u80 80),Z3418,Z3418⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z5057,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨Z1571,(R (R Z5746 u39 39) u103 103),Z1571,Z1571⟩,⟨Z2693,(R (R Z6685 u44 44) u64 64),Z2693,Z2693⟩,⟨Z3620,(R Z7691 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),Z5234,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1857 68),Z6146,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2900,(R Z7017 u44 44),Z2900,Z2900⟩⟩,⟨⟨(R u79 Z321 79),Z4324,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u96 Z1217 96),Z5403,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u42 Z2145 42),(R (R Z6346 u64 64) u80 80),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z7342 u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4591,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1386,(R Z5563 u124 124),Z1386,Z1386⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6552 u44 44) u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3477,(R Z7538 u64 64),Z3477,Z3477⟩⟩,⟨⟨Z882,Z5094,Z882,Z882⟩,⟨(R u79 Z1593 79),(R Z5815 u124 124),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u53 Z2726 53),(R Z6747 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3690,(R Z7731 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4144,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1114,Z5284,Z1114,Z1114⟩,⟨Z1931,Z6202,Z1931,Z1931⟩,⟨(R u57 Z2927 57),Z7087,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4379 u39 39) u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1274 121),Z5446,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2225,Z6406,Z2225,Z2225⟩,⟨Z3261,(R Z7428 u80 80),Z3261,Z3261⟩⟩,⟨⟨(R u78 Z631 78),Z4636,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1417 u32 32),Z5675,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2608,Z6594,Z2608,Z2608⟩,⟨Z3536,(R (R Z7592 u44 44) u94 94),Z3536,Z3536⟩⟩,⟨⟨Z916,Z5137,Z916,Z916⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),Z5958,(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨(R u117 Z2747 117),Z6815,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3756,(R (R (R Z7762 u44 44) u64 64) u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R Z7807 u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),Z5179,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1760 u106 106),Z6020,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2785 117),(R Z6917 u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z182 1),Z4222,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1158,(R (R Z5329 u39 39) u103 103),Z1158,Z1158⟩,⟨Z1975,Z6284,Z1975,Z1975⟩,⟨Z2999,(R (R Z7198 u46 46) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z440,(R Z4504 u124 124),Z440,Z440⟩,⟨Z1334,Z5487,Z1334,Z1334⟩,⟨(R (R Z2318 u46 46) u61 61),Z6470,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3378,(R Z7466 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z743 79),(R Z4700 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1497 u94 94),(R (R Z5724 u39 39) u103 103),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2671,(R Z6660 u46 46),Z2671,Z2671⟩,⟨Z3589,Z7661,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),Z5214,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1816 u103 103),(R Z6082 u44 44),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2859,Z6976,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z262 78),Z4291,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1189,(R (R Z5367 u39 39) u103 103),Z1189,Z1189⟩,⟨Z2083,(R Z6318 u80 80),Z2083,Z2083⟩,⟨(R u121 Z3041 121),(R (R Z7283 u44 44) u46 46),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4537 u39 39) u103 103),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1364,(R (R Z5536 u39 39) u103 103),Z1364,Z1364⟩,⟨(R u48 Z2407 48),Z6526,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3425,(R Z7500 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z811,(R Z5070 u124 124),Z811,Z811⟩,⟨(R u96 Z1581 96),Z5790,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2704,(R Z6692 u46 46),Z2704,Z2704⟩,⟨Z3639,(R (R Z7696 u64 64) u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3885,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,Z5254,Z1088,Z1088⟩,⟨(R u68 Z1863 68),Z6158,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2904,(R Z7026 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z339 4),Z4338,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1226 96),Z5408,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58),Z6358,(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58)⟩,⟨Z3211,(R Z7369 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z595 u80 80),Z4600,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1390,Z5576,Z1390,Z1390⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6560 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3491,(R (R Z7560 u44 44) u64 64),Z3491,Z3491⟩⟩,⟨⟨Z890,Z5103,Z890,Z890⟩,⟨Z1597,Z5828,Z1597,Z1597⟩,⟨(R u53 Z2732 53),(R Z6778 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3710,(R (R Z7747 u64 64) u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4160,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1123 u94 94),(R Z5289 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1948 u46 46),(R Z6214 u44 44),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2932 121),(R Z7106 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z387,Z4392,Z387,Z387⟩,⟨(R u121 Z1280 121),Z5453,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,Z6414,Z2236,Z2236⟩,⟨Z3317,(R (R Z7434 u80 80) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z635 78),Z4648,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1421 96),Z5683,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2613,(R Z6610 u44 44),Z2613,Z2613⟩,⟨Z3546,(R Z7601 u46 46),Z3546,Z3546⟩⟩,⟨⟨Z940,(R (R Z5143 u39 39) u103 103),Z940,Z940⟩,⟨(R u65 Z1692 65),(R Z5972 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2751 117),(R Z6828 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3762,(R (R Z7767 u64 64) u94 94),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3828,(R (R Z7836 u44 44) u64 64),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),Z5189,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1764 u106 106),Z6034,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2807 53),(R Z6938 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4238,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1163,Z5336,Z1163,Z1163⟩,⟨(R u48 Z2045 48),(R Z6296 u80 80),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z3003 57),(R Z7223 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4512,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1338,Z5499,Z1338,Z1338⟩,⟨Z2323,Z6486,Z2323,Z2323⟩,⟨Z3385,(R Z7472 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u79 Z747 79),Z4708,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u62 Z1507 62),(R (R (R Z5729 u39 39) u103 103) u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2678,(R Z6670 u64 64),Z2678,Z2678⟩,⟨Z3595,Z7676,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1053 117),(R Z5219 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1828 4),(R Z6112 u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2883 u64 64),(R Z6982 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z269 78),Z4298,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1205,(R (R Z5372 u39 39) u103 103),Z1205,Z1205⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z6328 u80 80),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7292 u64 64),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4542 u39 39) u103 103) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1370,(R (R Z5541 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u79 Z2443 79),(R Z6538 u94 94),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3441,(R Z7511 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z843 65),Z5076,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z5795,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2715,(R Z6708 u64 64),Z2715,Z2715⟩,⟨Z3645,(R Z7717 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4122,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1097,(R (R Z5262 u39 39) u103 103),Z1097,Z1097⟩,⟨(R u53 Z1891 53),Z6170,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2908,(R (R Z7030 u44 44) u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z346 4),Z4347,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),Z5414,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u44 44),Z6370,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7391 u44 44) u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4612 u124 124),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1394,(R (R Z5655 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2560,(R (R Z6566 u64 64) u94 94),Z2560,Z2560⟩,⟨Z3500,Z7576,Z3500,Z3500⟩⟩,⟨⟨Z899,Z5109,Z899,Z899⟩,⟨(R u96 Z1639 96),(R Z5836 u124 124),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u117 Z2738 117),(R Z6787 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3718,(R (R Z7754 u44 44) u94 94),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4178 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1127 u94 94),(R Z5300 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1954,(R Z6232 u64 64),Z1954,Z1954⟩,⟨(R u121 Z2936 121),(R Z7131 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4406,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1299,(R (R Z5459 u39 39) u103 103),Z1299,Z1299⟩,⟨Z2240,(R Z6429 u44 44),Z2240,Z2240⟩,⟨Z3337,(R (R Z7445 u80 80) u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z640 79),Z4677,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 Z1432 96),(R Z5695 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2639,Z6622,Z2639,Z2639⟩,⟨Z3563,(R (R Z7623 u44 44) u46 46),Z3563,Z3563⟩⟩,⟨⟨Z961,Z5157,Z961,Z961⟩,⟨(R u65 Z1703 65),Z5986,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z6851 u44 44),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,⟨Z3778,(R Z7782 u44 44),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R (R Z7844 u44 44) u46 46),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R (R Z5197 u39 39) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1788 u39 39),Z6058,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2819 53),(R (R Z6942 u46 46) u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4254,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1176,Z5355,Z1176,Z1176⟩,⟨Z2068,(R Z6304 u80 80),Z2068,Z2068⟩,⟨(R u57 Z3013 57),(R Z7243 u44 44),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z509,(R (R Z4523 u39 39) u103 103),Z509,Z509⟩,⟨Z1344,(R Z5507 u124 124),Z1344,Z1344⟩,⟨Z2345,(R Z6494 u94 94),Z2345,Z2345⟩,⟨Z3412,(R (R (R Z7479 u44 44) u46 46) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z751 79),Z4720,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1553,(R (R (R Z5740 u39 39) u103 103) u124 124),Z1553,Z1553⟩,⟨Z2683,(R (R Z6676 u44 44) u46 46),Z2683,Z2683⟩,⟨Z3603,(R (R Z7681 u44 44) u64 64),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3877,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),Z5227,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),(R Z6129 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2894,(R (R Z6996 u44 44) u94 94),Z2894,Z2894⟩⟩,⟨⟨(R Z302 u15 15),Z4311,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1210 96),Z5389,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2125 121),(R (R Z6336 u46 46) u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7304 u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4551 u39 39) u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1377,(R Z5556 u124 124),Z1377,Z1377⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R Z6546 u94 94),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3470,(R Z7521 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z854 65),Z5084,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5807,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u53 Z2721 53),(R Z6726 u44 44),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3674,(R Z7724 u44 44),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4132,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1102,(R (R Z5267 u39 39) u103 103),Z1102,Z1102⟩,⟨(R u117 Z1914 117),Z6182,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2920 57),(R Z7067 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4368,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1265 121),Z5427,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2220,(R Z6386 u46 46),Z2220,Z2220⟩,⟨Z3247,(R Z7420 u80 80),Z3247,Z3247⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4620,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1404,(R (R (R Z5660 u39 39) u103 103) u124 124),Z1404,Z1404⟩,⟨(R Z2585 u58 58),(R Z6581 u44 44),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3527,(R Z7584 u46 46),Z3527,Z3527⟩⟩,⟨⟨Z911,(R (R Z5127 u39 39) u103 103),Z911,Z911⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5865,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u117 Z2742 117),(R Z6801 u44 44),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3735,(R (R Z7758 u64 64) u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4192,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1135,Z5306,Z1135,Z1135⟩,⟨Z1965,Z6242,Z1965,Z1965⟩,⟨(R u121 Z2940 121),(R (R Z7136 u64 64) u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4470 u39 39) u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1310 u58 58),Z5475,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z6446 u64 64),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3352,(R (R Z7451 u80 80) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z687 78),(R Z4682 u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1453,Z5701,Z1453,Z1453⟩,⟨Z2661,(R Z6638 u46 46),Z2661,Z2661⟩,⟨Z3575,Z7641,Z3575,Z3575⟩⟩,⟨⟨Z968,(R Z5162 u124 124),Z968,Z968⟩,⟨(R u42 Z1723 42),Z5994,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u53 Z2759 53),Z6871,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3786,(R Z7788 u44 44),Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3797,(R Z7795 u64 64),(R u1 Z7 1)⟩,⟨(R u4 Z978 4),(R Z5169 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1741,(R Z6010 u44 44),Z1741,Z1741⟩,⟨(R u117 Z2780 117),(R Z6883 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z175,(R (R Z4210 u39 39) u103 103),Z175,Z175⟩,⟨Z1153,Z5322,Z1153,Z1153⟩,⟨Z1972,Z6270,Z1972,Z1972⟩,⟨(R u121 Z2945 121),(R (R Z7166 u44 44) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4494,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,Z5482,Z1328,Z1328⟩,⟨Z2308,Z6458,Z2308,Z2308⟩,⟨Z3372,(R Z7461 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4694,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1473 u61 61),(R (R Z5720 u39 39) u103 103),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2667,(R Z6654 u44 44),Z2667,Z2667⟩,⟨Z3585,(R Z7649 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R (R Z7850 u46 46) u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),Z5207,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1813 u103 103),Z6074,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2843 117),Z6964,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4278,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1181,Z5362,Z1181,Z1181⟩,⟨(R (R Z2080 u103 103) u112 112),(R (R Z6312 u80 80) u94 94),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z3038 121),(R Z7261 u46 46),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4534 u39 39) u103 103),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1358,Z5531,Z1358,Z1358⟩,⟨Z2401,(R Z6514 u44 44),Z2401,Z2401⟩,⟨Z3420,(R Z7486 u80 80),Z3420,Z3420⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z5058,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R (R Z5747 u39 39) u103 103) u124 124),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2695,(R (R Z6686 u44 44) u64 64),Z2695,Z2695⟩,⟨Z3632,(R (R Z7692 u44 44) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1070,(R (R Z5247 u39 39) u103 103),Z1070,Z1070⟩,⟨(R u68 Z1859 68),Z6148,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2901,(R Z7018 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4326 u39 39) u103 103),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u96 Z1219 96),Z5404,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58),(R (R Z6348 u64 64) u80 80),(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R Z7352 u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4592,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1387,Z5565,Z1387,Z1387⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6553 u46 46) u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3481,(R Z7545 u64 64),Z3481,Z3481⟩⟩,⟨⟨Z885,Z5098,Z885,Z885⟩,⟨Z1594,Z5823,Z1594,Z1594⟩,⟨(R u53 Z2728 53),Z6761,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3691,(R Z7735 u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4146 u39 39) u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1115,Z5286,Z1115,Z1115⟩,⟨Z1937,Z6206,Z1937,Z1937⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z7091 u46 46),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4380 u39 39) u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1276 121),Z5448,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2228,Z6408,Z2228,Z2228⟩,⟨Z3263,(R (R Z7429 u44 44) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z632 78),(R Z4638 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1418,Z5676,Z1418,Z1418⟩,⟨Z2609,Z6602,Z2609,Z2609⟩,⟨Z3540,(R (R Z7593 u46 46) u94 94),Z3540,Z3540⟩⟩,⟨⟨Z917,(R (R Z5139 u39 39) u103 103),Z917,Z917⟩,⟨Z1659,Z5962,Z1659,Z1659⟩,⟨(R u117 Z2748 117),(R Z6817 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3758,(R (R Z7763 u46 46) u94 94),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R (R Z7826 u44 44) u64 64),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),Z5182,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1761,Z6022,Z1761,Z1761⟩,⟨(R u117 Z2786 117),(R Z6931 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4224,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1160,Z5331,Z1160,Z1160⟩,⟨Z1976,Z6286,Z1976,Z1976⟩,⟨(R u57 Z3000 57),(R (R Z7201 u64 64) u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u42 Z456 42),Z4509,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R Z1335 u94 94),Z5494,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6474 u44 44),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3380,(R (R Z7467 u64 64) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z744 79),Z4705,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1498 u94 94),(R (R Z5726 u39 39) u103 103),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2674,Z6664,Z2674,Z2674⟩,⟨Z3591,Z7667,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),Z5216,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1818,Z6094,Z1818,Z1818⟩,⟨Z2878,(R Z6977 u44 44),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z263 78),Z4292,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1195,(R (R Z5368 u39 39) u103 103),Z1195,Z1195⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6320 u80 80),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R Z3050 u124 124),(R (R Z7286 u44 44) u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4538 u39 39) u103 103),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1365,(R (R Z5537 u39 39) u103 103),Z1365,Z1365⟩,⟨Z2413,(R Z6530 u64 64),Z2413,Z2413⟩,⟨Z3427,Z7501,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),Z5072,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5791,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2705,(R Z6694 u46 46),Z2705,Z2705⟩,⟨Z3641,(R Z7700 u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3886,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,Z5257,Z1090,Z1090⟩,⟨(R u68 Z1864 68),Z6160,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2905,(R (R Z7027 u44 44) u46 46),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z340 4),Z4340,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1228 96),(R Z5409 u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2189,(R Z6361 u94 94),Z2189,Z2189⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7383 u44 44),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4604,Z599,Z599⟩,⟨Z1391,Z5583,Z1391,Z1391⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6561 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3493,(R Z7565 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z892,(R (R Z5104 u39 39) u103 103),Z892,Z892⟩,⟨(R u79 Z1598 79),(R Z5829 u124 124),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u53 Z2735 53),(R (R Z6783 u80 80) u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3712,(R Z7748 u94 94),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4166,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1124 u94 94),Z5291,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1949 u46 46),(R Z6218 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2933 121),(R Z7117 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4397,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1282,(R (R Z5455 u39 39) u103 103),Z1282,Z1282⟩,⟨Z2237,Z6418,Z2237,Z2237⟩,⟨Z3319,(R (R Z7439 u44 44) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z637 79),Z4674,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1425 96),Z5686,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2622,(R Z6614 u46 46),Z2622,Z2622⟩,⟨Z3547,(R Z7604 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z941,(R (R Z5144 u39 39) u103 103),Z941,Z941⟩,⟨(R u65 Z1694 65),Z5974,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2752 117),(R Z6838 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3763,(R (R Z7768 u64 64) u94 94),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R (R Z7839 u46 46) u64 64),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R Z5191 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1765,(R Z6042 u80 80),Z1765,Z1765⟩,⟨(R u53 Z2808 53),(R Z6939 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4242 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1165,Z5339,Z1165,Z1165⟩,⟨(R u48 Z2047 48),(R Z6298 u80 80),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z3010 57),(R Z7226 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4518 u39 39) u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1339 u94 94),(R Z5500 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2325,(R Z6490 u64 64),Z2325,Z2325⟩,⟨Z3386,(R (R Z7473 u64 64) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u79 Z748 79),Z4717,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u62 Z1509 62),(R (R Z5731 u39 39) u103 103),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2679,(R Z6672 u64 64),Z2679,Z2679⟩,⟨Z3596,(R Z7677 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R u117 Z1056 117),Z5221,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1831 4),Z6114,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2891,(R Z6987 u44 44),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z274 78),(R Z4302 u124 124),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1206 u32 32),Z5382,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2095 57),(R (R Z6330 u44 44) u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3075 u44 44) u58 58) u64 64),(R Z7299 u80 80),(R (R (R Z3075 u44 44) u58 58) u64 64),(R (R (R Z3075 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4543 u39 39) u103 103) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1372,Z5551,Z1372,Z1372⟩,⟨(R u79 Z2446 79),(R Z6541 u94 94),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3443,(R Z7512 u94 94),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5077 u39 39) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1586 96),Z5802,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2716 u124 124),(R Z6710 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3647,(R Z7718 u44 44),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4124,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R (R Z5263 u39 39) u103 103),Z1098,Z1098⟩,⟨(R u117 Z1903 117),(R Z6174 u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2909,(R (R Z7033 u46 46) u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z347 4),Z4354,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),(R (R Z5420 u39 39) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2213 u44 44),Z6374,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3237 u61 61),(R (R Z7410 u64 64) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4617,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1397,(R (R Z5657 u39 39) u103 103),Z1397,Z1397⟩,⟨Z2576,(R (R Z6568 u64 64) u94 94),Z2576,Z2576⟩,⟨Z3501,(R Z7577 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z901,Z5111,Z901,Z901⟩,⟨(R u96 Z1641 96),Z5856,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u117 Z2739 117),(R (R Z6788 u44 44) u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3719,(R (R Z7755 u46 46) u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4186,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1128 u94 94),Z5302,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1959,(R Z6234 u80 80),Z1959,Z1959⟩,⟨(R u121 Z2937 121),(R (R Z7132 u44 44) u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4410 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1300,(R (R Z5460 u39 39) u103 103),Z1300,Z1300⟩,⟨Z2241,(R Z6434 u46 46),Z2241,Z2241⟩,⟨Z3339,(R (R Z7446 u80 80) u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z641 79),Z4678,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1444 u124 124),Z5697,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2646,(R Z6626 u64 64),Z2646,Z2646⟩,⟨Z3566,(R (R Z7626 u44 44) u64 64),Z3566,Z3566⟩⟩,⟨⟨Z964,Z5159,Z964,Z964⟩,⟨Z1706,(R Z5989 u94 94),Z1706,Z1706⟩,⟨(R u53 Z2756 53),(R Z6855 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3780,(R Z7783 u46 46),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R (R (R Z7845 u44 44) u46 46) u64 64),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),Z5199,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1789,(R Z6061 u94 94),Z1789,Z1789⟩,⟨(R u53 Z2821 53),(R Z6943 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4256,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1177,Z5357,Z1177,Z1177⟩,⟨Z2072,(R Z6306 u80 80),Z2072,Z2072⟩,⟨(R u57 Z3014 57),(R Z7244 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4524 u39 39) u103 103),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1346,(R (R Z5521 u39 39) u103 103),Z1346,Z1346⟩,⟨Z2346,(R Z6496 u94 94),Z2346,Z2346⟩,⟨Z3413,(R (R Z7480 u44 44) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z4725 u124 124),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1564,(R (R Z5742 u39 39) u103 103),Z1564,Z1564⟩,⟨Z2684,(R Z6678 u44 44),Z2684,Z2684⟩,⟨Z3606,(R (R Z7684 u46 46) u64 64),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3878,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),Z5229,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1851 68),(R Z6130 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2895,(R (R Z7000 u64 64) u94 94),Z2895,Z2895⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4312,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1212,Z5392,Z1212,Z1212⟩,⟨(R u121 Z2126 121),(R Z6340 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7306 u64 64) u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4552 u39 39) u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1378,Z5558,Z1378,Z1378⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R Z6548 u94 94),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3471,(R (R Z7526 u44 44) u94 94),Z3471,Z3471⟩⟩,⟨⟨Z859,Z5087,Z859,Z859⟩,⟨Z1590,(R Z5808 u124 124),Z1590,Z1590⟩,⟨(R u53 Z2722 53),(R Z6730 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3675,(R (R Z7726 u44 44) u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4134,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1103,Z5279,Z1103,Z1103⟩,⟨(R u117 Z1917 117),Z6190,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2921 57),(R (R Z7072 u80 80) u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4374,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R Z5428 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2221,Z6394,Z2221,Z2221⟩,⟨Z3258,(R (R Z7422 u64 64) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4626,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1409,(R (R Z5662 u39 39) u103 103),Z1409,Z1409⟩,⟨Z2601,(R Z6582 u44 44),Z2601,Z2601⟩,⟨Z3530,Z7586,Z3530,Z3530⟩⟩,⟨⟨Z913,Z5129,Z913,Z913⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),(R Z5867 u124 124),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨(R u117 Z2743 117),(R Z6805 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3737,(R (R (R Z7759 u44 44) u46 46) u94 94),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4194,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1137,Z5309,Z1137,Z1137⟩,⟨Z1966,Z6244,Z1966,Z1966⟩,⟨(R u121 Z2941 121),(R Z7144 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4471 u39 39) u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1311 u58 58),Z5476,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6448 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3353,(R (R (R Z7452 u64 64) u80 80) u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z696 78),Z4689,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1469 u61 61),Z5704,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2662,Z6644,Z2662,Z2662⟩,⟨Z3577,(R Z7642 u64 64),Z3577,Z3577⟩⟩,⟨⟨Z969,Z5164,Z969,Z969⟩,⟨(R u42 Z1726 42),Z5998,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u53 Z2760 53),(R Z6873 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3787,(R Z7789 u44 44),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R Z7796 u64 64),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),Z5171,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1744,(R Z6014 u46 46),Z1744,Z1744⟩,⟨(R u117 Z2782 117),(R Z6900 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4212 u39 39) u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1155,Z5323,Z1155,Z1155⟩,⟨Z1973,Z6272,Z1973,Z1973⟩,⟨(R u121 Z2981 121),(R Z7187 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4498,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1329,Z5484,Z1329,Z1329⟩,⟨Z2313,Z6462,Z2313,Z2313⟩,⟨Z3373,(R (R Z7464 u46 46) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z4696,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R Z1495 u94 94),(R (R Z5721 u39 39) u103 103),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2668,(R Z6656 u44 44),Z2668,Z2668⟩,⟨Z3586,(R (R Z7651 u64 64) u94 94),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R (R Z7851 u46 46) u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R (R Z5211 u39 39) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1814 u103 103),Z6078,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2845 117),(R Z6966 u44 44),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z251,Z4282,Z251,Z251⟩,⟨Z1182,(R (R Z5364 u39 39) u103 103),Z1182,Z1182⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6314 u80 80),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z3039 121),(R Z7264 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4535 u39 39) u103 103),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1359,(R (R Z5533 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u48 Z2402 48),(R Z6518 u46 46),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3422,(R (R Z7488 u64 64) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u79 Z757 79),Z5059,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z5749 u39 39) u103 103),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2696,(R (R Z6688 u44 44) u64 64),Z2696,Z2696⟩,⟨Z3633,(R (R Z7693 u46 46) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z1076,Z5250,Z1076,Z1076⟩,⟨(R u68 Z1860 68),(R Z6150 u44 44),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2902,(R Z7021 u64 64),Z2902,Z2902⟩⟩,⟨⟨Z334,(R (R Z4328 u39 39) u103 103),Z334,Z334⟩,⟨(R u96 Z1222 96),(R Z5405 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58),Z6350,(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7357 u44 44) u94 94),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4598,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1388,Z5572,Z1388,Z1388⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6557 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3488,(R Z7551 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z887,(R Z5099 u124 124),Z887,Z887⟩,⟨(R u79 Z1595 79),Z5824,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u53 Z2729 53),(R Z6763 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3692,(R (R Z7740 u64 64) u94 94),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4148 u39 39) u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1118,Z5287,Z1118,Z1118⟩,⟨(R Z1945 u46 46),Z6210,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2930 121),(R Z7094 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4387,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1277 121),Z5450,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,(R Z6409 u94 94),Z2233,Z2233⟩,⟨(R u96 Z3299 96),(R Z7431 u80 80),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4640 u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1419 u32 32),Z5679,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2610,Z6606,Z2610,Z2610⟩,⟨Z3543,(R Z7595 u94 94),Z3543,Z3543⟩⟩,⟨⟨Z935,(R (R Z5140 u39 39) u103 103),Z935,Z935⟩,⟨(R u1 Z1663 1),Z5966,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2749 117),Z6823,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3759,(R (R (R Z7765 u46 46) u64 64) u94 94),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R (R Z7829 u46 46) u64 64),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),(R Z5184 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1762 u106 106),(R Z6026 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2789 117),(R Z6934 u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z193 1),Z4230,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1161,Z5332,Z1161,Z1161⟩,⟨Z2030,(R Z6292 u64 64),Z2030,Z2030⟩,⟨(R u57 Z3001 57),(R Z7205 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4510,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1336 u94 94),Z5495,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6478 u46 46),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3382,(R (R Z7470 u46 46) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z745 79),Z4706,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1499,(R (R Z5727 u39 39) u103 103),Z1499,Z1499⟩,⟨Z2675,Z6666,Z2675,Z2675⟩,⟨Z3593,(R Z7672 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),Z5217,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1822 4),(R Z6100 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2880 u64 64),(R Z6978 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z264,Z4295,Z264,Z264⟩,⟨Z1198,(R (R Z5369 u39 39) u103 103),Z1198,Z1198⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6322 u80 80),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z3061,(R Z7287 u46 46),Z3061,Z3061⟩⟩,⟨⟨Z543,(R (R Z4539 u39 39) u103 103),Z543,Z543⟩,⟨Z1367,(R (R Z5538 u39 39) u103 103),Z1367,Z1367⟩,⟨Z2439,(R Z6534 u94 94),Z2439,Z2439⟩,⟨Z3428,(R Z7507 u44 44),Z3428,Z3428⟩⟩,⟨⟨Z833,Z5073,Z833,Z833⟩,⟨(R u96 Z1583 96),Z5792,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2713 u124 124),(R (R Z6697 u46 46) u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3642,(R Z7701 u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3907,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,(R (R Z5259 u39 39) u103 103),Z1093,Z1093⟩,⟨Z1871,Z6162,Z1871,Z1871⟩,⟨Z2906,(R Z7028 u44 44),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z341 4),Z4345,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1231,Z5411,Z1231,Z1231⟩,⟨Z2207,(R Z6362 u94 94),Z2207,Z2207⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7387 u64 64),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z618,Z4606,Z618,Z618⟩,⟨Z1392,(R Z5585 u124 124),Z1392,Z1392⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6562 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3495,Z7567,Z3495,Z3495⟩⟩,⟨⟨Z895,Z5106,Z895,Z895⟩,⟨(R u79 Z1599 79),Z5831,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6785 u80 80),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3713,(R (R Z7750 u46 46) u94 94),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4171,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1125,Z5298,Z1125,Z1125⟩,⟨(R Z1950 u46 46),Z6224,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2934 121),(R Z7124 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4398,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R (R Z5456 u39 39) u103 103),Z1288,Z1288⟩,⟨Z2238,Z6422,Z2238,Z2238⟩,⟨Z3321,(R (R Z7443 u64 64) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z638 79),Z4675,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 Z1426 96),Z5693,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2623,Z6618,Z2623,Z2623⟩,⟨Z3548,(R Z7611 u64 64),Z3548,Z3548⟩⟩,⟨⟨Z942,(R (R (R Z5145 u39 39) u103 103) u124 124),Z942,Z942⟩,⟨(R u65 Z1698 65),Z5978,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2753,(R (R Z6843 u44 44) u94 94),Z2753,Z2753⟩,⟨Z3775,(R Z7775 u64 64),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R Z7842 u64 64),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z5193,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1773,Z6046,Z1773,Z1773⟩,⟨(R u53 Z2810 53),(R Z6940 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4250,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1172,(R (R Z5352 u39 39) u103 103),Z1172,Z1172⟩,⟨(R u48 Z2050 48),(R Z6300 u80 80),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z3011 57),(R Z7237 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4519 u39 39) u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1340 u94 94),Z5502,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2342,(R Z6492 u64 64),Z2342,Z2342⟩,⟨Z3388,(R (R Z7474 u44 44) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u79 Z749 79),Z4718,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u62 Z1518 62),(R (R Z5738 u39 39) u103 103),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2680,(R (R Z6673 u44 44) u46 46),Z2680,Z2680⟩,⟨Z3599,(R (R Z7678 u44 44) u46 46),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5224 u39 39) u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1834 4),Z6118,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2892,(R Z6991 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z277,Z4309,Z277,Z277⟩,⟨(R Z1207 u32 32),Z5385,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2121 121),(R (R Z6332 u44 44) u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3076 u44 44) u58 58),(R (R Z7302 u44 44) u80 80),(R (R Z3076 u44 44) u58 58),(R (R Z3076 u44 44) u58 58)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4544 u39 39) u103 103) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1373,Z5553,Z1373,Z1373⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6542 u94 94),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3445,(R Z7518 u46 46),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z849 65),Z5079,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5803,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R Z2717 u124 124),(R Z6716 u80 80),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3649,(R Z7722 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4126,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,(R (R Z5264 u39 39) u103 103),Z1100,Z1100⟩,⟨(R u117 Z1905 117),(R Z6176 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2910,(R Z7036 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u4 Z351 4),(R Z4358 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),Z5423,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2215,Z6378,Z2215,Z2215⟩,⟨Z3243,(R (R Z7413 u80 80) u94 94),Z3243,Z3243⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4618,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1398,(R (R Z5658 u39 39) u103 103),Z1398,Z1398⟩,⟨(R Z2581 u58 58),Z6570,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3503,(R Z7578 u94 94),Z3503,Z3503⟩⟩,⟨⟨Z905,(R Z5112 u124 124),Z905,Z905⟩,⟨(R u96 Z1650 96),Z5859,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u117 Z2740 117),(R Z6790 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3722,(R Z7756 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4188,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1129,Z5303,Z1129,Z1129⟩,⟨Z1961,(R Z6236 u80 80),Z1961,Z1961⟩,⟨(R u121 Z2938 121),(R (R Z7133 u46 46) u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4418,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1302,(R (R (R Z5461 u39 39) u103 103) u124 124),Z1302,Z1302⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6438,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3341,(R (R Z7447 u80 80) u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z683 78),Z4679,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1447,Z5698,Z1447,Z1447⟩,⟨Z2649,Z6632,Z2649,Z2649⟩,⟨Z3568,(R (R Z7629 u46 46) u64 64),Z3568,Z3568⟩⟩,⟨⟨Z966,Z5160,Z966,Z966⟩,⟨Z1712,(R Z5990 u94 94),Z1712,Z1712⟩,⟨(R u53 Z2757 53),(R Z6865 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3782,(R Z7786 u64 64),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3839,(R Z7846 u44 44),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),Z5200,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1793,(R Z6062 u94 94),Z1793,Z1793⟩,⟨(R u117 Z2833 117),(R (R Z6945 u64 64) u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z225,Z4258,Z225,Z225⟩,⟨Z1178,Z5358,Z1178,Z1178⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6308 u80 80),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z3015 57),(R Z7247 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4530 u39 39) u103 103),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1347,Z5526,Z1347,Z1347⟩,⟨Z2347,Z6502,Z2347,Z2347⟩,⟨Z3415,(R (R (R Z7482 u44 44) u64 64) u80 80),Z3415,Z3415⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z4726 u124 124),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨Z1566,(R (R Z5743 u39 39) u103 103),Z1566,Z1566⟩,⟨Z2689,(R Z6680 u44 44),Z2689,Z2689⟩,⟨Z3611,(R Z7686 u64 64),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3879,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),Z5231,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1853 68),Z6138,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2898,(R Z7004 u44 44),Z2898,Z2898⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4314,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u96 Z1213 96),Z5393,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2128 121),(R Z6342 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7319 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4589,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1384,Z5560,Z1384,Z1384⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R Z6549 u44 44) u94 94),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3472,(R (R Z7527 u46 46) u94 94),Z3472,Z3472⟩⟩,⟨⟨Z864,Z5088,Z864,Z864⟩,⟨(R u79 Z1591 79),Z5810,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u53 Z2724 53),Z6734,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3677,(R Z7727 u46 46),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4136,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1105,Z5281,Z1105,Z1105⟩,⟨Z1924,(R Z6193 u94 94),Z1924,Z1924⟩,⟨(R u57 Z2922 57),(R (R Z7077 u44 44) u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4376,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),Z5430,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,(R Z6398 u64 64),Z2222,Z2222⟩,⟨Z3259,(R (R Z7424 u80 80) u94 94),Z3259,Z3259⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4632,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1410,Z5672,Z1410,Z1410⟩,⟨Z2602,(R Z6584 u44 44),Z2602,Z2602⟩,⟨Z3531,(R Z7589 u94 94),Z3531,Z3531⟩⟩,⟨⟨Z914,Z5130,Z914,Z914⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R Z5914 u94 94),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R u117 Z2744 117),(R Z6813 u44 44),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3738,(R (R Z7760 u44 44) u94 94),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4196,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1146,(R Z5311 u124 124),Z1146,Z1146⟩,⟨Z1968,(R Z6253 u94 94),Z1968,Z1968⟩,⟨(R u121 Z2942 121),Z7146,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4472 u39 39) u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1313 u58 58),Z5477,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6450,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3355,(R (R Z7456 u44 44) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z4690,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R Z1470 u61 61),(R Z5706 u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2663,Z6646,Z2663,Z2663⟩,⟨Z3581,(R Z7643 u94 94),Z3581,Z3581⟩⟩,⟨⟨Z970,Z5166,Z970,Z970⟩,⟨(R u42 Z1729 42),Z6002,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6875 u44 44),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,⟨Z3789,(R (R Z7790 u44 44) u64 64),Z3789,Z3789⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30279 ok30279)
