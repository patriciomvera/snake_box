import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s27609 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139646903238663) (lf 90117) (lf 90117)) (node (lf 810740302977712260) (lf 8265069173412979130398) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047028807) (lf 5903624714399380570126) (lf 7047028807) (lf 7047028807)) (node (lf 7315693645) (lf 8560136028093227171896) (lf 7315693645) (lf 7315693645))) (node (node (lf 7379454317793767374980) (lf 1035923580867362862) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460059301) (lf 1144031961552912470) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532684431) (lf 6936696429023057936404) (lf 131405532684431) (lf 131405532684431)) (lf 8121147495)) (node (node (lf 11879587985) (lf 117658348077086) (lf 11879587985) (lf 11879587985)) (node (lf 33538930286629) (lf 1022407285433204758) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 122055857520662) (lf 135804116066455) (lf 135804116066455)) (lf 3326223)) (node (node (lf 50031738740763) (lf 126457528238156) (lf 50031738740763) (lf 50031738740763)) (node (lf 1423171021246464044) (lf 124806918291512) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1859779) (lf 999900283083882528) (lf 1859779) (lf 1859779)) (lf 3342673))) (node (node (node (lf 1597575) (lf 13825531982) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 9372080991117006307372) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 999883789201260558) (lf 15638143177) (lf 15638143177)) (node (lf 8523735087) (lf 122060286918718) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887652990688889487364) (lf 102263507681338) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709974640019669132) (lf 1022398488668962828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192721) (lf 828743699457835028) (lf 62128917192721) (lf 62128917192721)) (lf 1040507)) (node (node (lf 14161240211) (lf 123156845821996) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 1022420479841370138) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272279) (lf 8560009910810986151962) (lf 15101272279) (lf 15101272279)) (lf 3277089)) (node (node (lf 17044242358287) (lf 14362116182) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685090977) (lf 127558583386174) (lf 12685090977) (lf 12685090977)) (node (lf 9076843046387410583718) (lf 8560181050895361425440) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3514795))) (node (node (node (lf 1105927) (lf 1089648) (lf 1105927) (lf 1105927)) (node (lf 12416524453) (lf 8265069185507607035956) (lf 12416524453) (lf 12416524453)) (node (lf 5167947789) (lf 792711603903922190) (lf 5167947789) (lf 5167947789)) (lf 974931)) (node (node (lf 81605370651179753903570950) (lf 1135020364721520718) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131403384938639) (lf 1022398488803180558) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728707) (lf 1044957169273602068) (lf 1728707) (lf 1728707)) (lf 14093884496544902529086)) (node (node (lf 118207768879251) (lf 11677859886) (lf 118207768879251) (lf 118207768879251)) (node (lf 135251876954262) (lf 1022425977802244128) (lf 135251876954262) (lf 135251876954262)) (node (lf 123710025162911) (lf 972862187813453850) (lf 123710025162911) (lf 123710025162911)) (lf 3211569)) (node (node (lf 999887088878043278) (lf 15033368672) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 14161600707) (lf 7969633027961332547596) (lf 14161600707) (lf 14161600707)) (node (lf 128108541313192) (lf 999902482375606308) (lf 128108541313192) (lf 128108541313192)) (lf 3408241))) (node (node (node (lf 598057) (lf 86870344990750) (lf 598057) (lf 598057)) (node (lf 12550791339) (lf 102262098395194) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 8560262105793049591822) (lf 44535523106831) (lf 44535523106831)) (lf 2056371)) (node (node (lf 2214731791) (lf 138547391594596) (lf 2214731791) (lf 2214731791)) (node (lf 11879686313) (lf 1022399588717477908) (lf 11879686313) (lf 11879686313)) (node (lf 134154915709076) (lf 6493992586751244533782) (lf 134154915709076) (lf 134154915709076)) (lf 3211529)) (node (node (lf 5972893717) (lf 112162668904506) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665754) (lf 1022413883576811558) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025179345) (lf 7969732118148251156512) (lf 123710025179345) (lf 123710025179345)) (lf 3195205)) (node (node (lf 1008894837821472912) (lf 17046683768) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 118211393167559) (lf 7674566187574735667212) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941675) (lf 6936804530807277813808) (lf 1941675) (lf 1941675)) (lf 3219847)))) (node (node (node (node (lf 548871) (lf 11678031918) (lf 548871) (lf 548871)) (node (lf 10846892702916925472774) (lf 1008893184661258270) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973352521) (lf 999880490666328078) (lf 5973352521) (lf 5973352521)) (node (lf 7315497005) (lf 8560226100085774745656) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812062219) (lf 1144009971790233646) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577765) (lf 1035951067114553440) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781587041621250719886) (lf 6493992585651732906004) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 7986798679)) (node (node (lf 1204243) (lf 126454441230366) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 124804636590102) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 999907978994302998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277077)) (node (node (lf 102815008776331) (lf 139651667968076) (lf 102815008776331) (lf 102815008776331)) (node (lf 139100906021045) (lf 1044959920468590648) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280612) (lf 7969840204539308245024) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178841))) (node (node (node (lf 1335443) (lf 1089626) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 7600977388355065577518) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 720654009865863182) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 8560226107782356140102) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797121270329483268) (lf 927853682350473292) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941189349391) (lf 1022407284762116108) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085573325) (lf 7674692292762348781588) (lf 123709085573325) (lf 123709085573325)) (lf 2089211)) (node (node (lf 1243006692703223812) (lf 11543707692) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9002857885867424645268) (lf 1022435873004388378) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272217) (lf 792718200973688858) (lf 15101272217) (lf 15101272217)) (lf 3227941)) (node (node (lf 88521357615255) (lf 138552827412566) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548449) (lf 1022435875957178438) (lf 1548449) (lf 1548449)) (node (lf 66527500755045) (lf 8560262115688654241824) (lf 66527500755045) (lf 66527500755045)) (lf 3457381))) (node (node (node (lf 581639) (lf 1089656) (lf 581639) (lf 581639)) (node (lf 15637881001) (lf 1008905279020679220) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323589) (lf 7674674275065304383502) (lf 130306155323589) (lf 130306155323589)) (lf 679987)) (node (node (lf 96217938927759) (lf 123154228576346) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071953480082866318) (lf 1022407284896333838) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14564352197) (lf 693636810148102166) (lf 14564352197) (lf 14564352197)) (lf 1148555360443678942)) (node (node (lf 10671546515) (lf 102266661453876) (lf 10671546515) (lf 10671546515)) (node (lf 11511308765289616048152) (lf 138003608764448) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976598687) (lf 8560172040397571784730) (lf 122609976598687) (lf 122609976598687)) (lf 3227961)) (node (node (lf 53328528793625) (lf 917604) (lf 53328528793625) (lf 53328528793625)) (node (lf 11953940559313576148996) (lf 7674512144379207122956) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909421) (lf 7674728330355460833316) (lf 909421) (lf 909421)) (lf 3359091))) (node (node (node (lf 1384583) (lf 918828890909671468) (lf 1384583) (lf 1384583)) (node (lf 6862972516324592599178) (lf 9298086866831360507980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12322920480632667160590) (lf 6789077440436839301140) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 9224480056518695862450)) (node (node (lf 3288473613) (lf 138547391594608) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 1022408384810631188) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713788998) (lf 999890386807996438) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3326217)) (node (node (lf 10268893333) (lf 123157785346106) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648923) (lf 1022431475763118118) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101321377) (lf 8560036935707285307424) (lf 15101321377) (lf 15101321377)) (lf 3342661)) (node (node (lf 12013838499) (lf 8264925058224903012382) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 7674584201973245181964) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958059) (lf 999902483180912688) (lf 1958059) (lf 1958059)) (lf 3441021)))) (node (node (node (node (lf 286739) (lf 12080021511) (lf 286739) (lf 286739)) (node (lf 11745435815) (lf 86869472477214) (lf 11745435815) (lf 11745435815)) (node (lf 14027399367) (lf 6493929531958414721038) (lf 14027399367) (lf 14027399367)) (node (lf 138554371571884) (lf 7969930291925018607676) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 13624254603) (lf 1008905281503756340) (lf 13624254603) (lf 13624254603)) (node (lf 103915460010125) (lf 138546787516516) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 7674584206371291693076) (lf 1712209) (lf 1712209)) (lf 16577781975)) (node (node (lf 10134659219) (lf 139648580960286) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995733) (lf 124809469149206) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287348809) (lf 999917874599100438) (lf 53332287348809) (lf 53332287348809)) (lf 3211543)) (node (node (lf 102264984453258) (lf 13825245262) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100905971885) (lf 1044959920737026108) (lf 139100905971885) (lf 139100905971885)) (node (lf 108203214782563847118798918) (lf 936836688792502304) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391835))) (node (node (node (lf 106501) (lf 15033171975) (lf 106501) (lf 106501)) (node (lf 3825606697) (lf 8486430111093989425198) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 8560009904213916385294) (lf 13893198019) (lf 13893198019)) (lf 62129454063665)) (node (node (lf 774698310208405636) (lf 112159112331340) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770711055) (lf 1022420478901846028) (lf 34637770711055) (lf 34637770711055)) (node (lf 1008921229322191048) (lf 122055723302932) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16980549821)) (node (node (lf 12147925139) (lf 102266258800686) (lf 12147925139) (lf 12147925139)) (node (lf 16577405079) (lf 1022407286104293408) (lf 16577405079) (lf 16577405079)) (node (lf 12765696388194831515674) (lf 999900282681229338) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211559)) (node (node (lf 122606352326799) (lf 15435874394) (lf 122606352326799) (lf 122606352326799)) (node (lf 1450145) (lf 122059750137936) (lf 1450145) (lf 1450145)) (node (lf 62129454243881) (lf 792723698531827748) (lf 62129454243881) (lf 62129454243881)) (lf 3424615))) (node (node (node (lf 1630343) (lf 16912523388) (lf 1630343) (lf 1630343)) (node (lf 3959791659) (lf 9372080995515052818484) (lf 3959791659) (lf 3959791659)) (node (lf 1062963875027697860) (lf 122055320649742) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2007251)) (node (node (lf 113811198828687) (lf 123154362826848) (lf 113811198828687) (lf 113811198828687)) (node (lf 62125695688749) (lf 1022420479036063758) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564237461) (lf 6051252714582900473878) (lf 14564237461) (lf 14564237461)) (lf 17047716064)) (node (node (lf 7895918115861830975622) (lf 12080332852) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515673) (lf 1022418281489170468) (lf 1515673) (lf 1515673)) (node (lf 1008928926440472734) (lf 999917874867535898) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391803)) (node (node (lf 1297089471455674384) (lf 15435956326) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 918844288368394372) (lf 7969669056758351577100) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811051) (lf 8560226089090658467876) (lf 811051) (lf 811051)) (lf 3506547))) (node (node (node (lf 1384581) (lf 94564711235591) (lf 1384581) (lf 1384581)) (node (lf 33538393350157) (lf 112158239916108) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858267791) (lf 8559964871516177481748) (lf 114912858267791) (lf 114912858267791)) (lf 8121131061)) (node (node (lf 5436219409) (lf 139646903238776) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 124804502372372) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 8560081966206000955414) (lf 122610110881991) (lf 122610110881991)) (lf 3260685)) (node (node (lf 10805780629) (lf 12483231802) (lf 10805780629) (lf 10805780629)) (node (lf 1126003273486385306) (lf 1022418282294476848) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15101206689) (lf 7305703374689027883040) (lf 15101206689) (lf 15101206689)) (lf 3293511)) (node (node (lf 55528894341157) (lf 6862999530218191224862) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 7674638245168773726220) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056363) (lf 7674728336952530599984) (lf 2056363) (lf 2056363)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 12482723847) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 810742498980167724) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 8559964868217642598414) (lf 14564270277) (lf 14564270277)) (node (lf 7584210991) (lf 122058944577598) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476885643) (lf 98964972961844) (lf 11476885643) (lf 11476885643)) (node (lf 6936768500368374268044) (lf 1135033558257041510) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192783) (lf 792714902438805524) (lf 62128917192783) (lf 62128917192783)) (lf 13872496543863466164312)) (node (node (lf 10403111059) (lf 112161729380396) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 1022407285701640218) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691792317210438467608) (lf 720660606935629850) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3326231)) (node (node (lf 34636831121435) (lf 138552290541646) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216705567) (lf 124809065988158) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407143297191) (lf 7674728328156437577760) (lf 131407143297191) (lf 131407143297191)) (lf 3539291))) (node (node (node (lf 1155205) (lf 819207) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 7600977391653600460852) (lf 11879653543) (lf 11879653543)) (node (lf 5436448843) (lf 7674593210272011567118) (lf 5436448843) (lf 5436448843)) (lf 974965)) (node (node (lf 918828891648401540) (lf 112159112495180) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524510351) (lf 1022435872064864268) (lf 97318524510351) (lf 97318524510351)) (node (lf 1008921229187940496) (lf 8560181044298291658772) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1720444884832141422)) (node (node (lf 10256524826167014998022) (lf 11677679662) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135252279705766) (lf 1022420480244023328) (lf 135252279705766) (lf 135252279705766)) (node (lf 8389402701) (lf 7969840201240773361690) (lf 8389402701) (lf 8389402701)) (lf 3457325)) (node (node (lf 122606218043535) (lf 17046683738) (lf 122606218043535) (lf 122606218043535)) (node (lf 13356277955) (lf 1044959922616074328) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642313) (lf 7674674287159932289060) (lf 66528037642313) (lf 66528037642313)) (lf 3441003))) (node (node (node (lf 204817) (lf 17046741118) (lf 204817) (lf 204817)) (node (lf 11611234467) (lf 8265069188806141919290) (lf 11611234467) (lf 11611234467)) (node (lf 1062962225558880396) (lf 8560181040999756775438) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023635)) (node (node (lf 7600842271574581174406) (lf 126452897726564) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11215841098488869093392) (lf 1022431474152505358) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118761350267028) (lf 720658407912374294) (lf 118761350267028) (lf 118761350267028)) (lf 3416479)) (node (node (lf 3825410071) (lf 12080513076) (lf 3825410071) (lf 3825410071)) (node (lf 34638710399003) (lf 1022431475628900388) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510288977) (lf 6789140497428692369440) (lf 6510288977) (lf 6510288977)) (lf 3309887)) (node (node (lf 10805829777) (lf 983152) (lf 10805829777) (lf 10805829777)) (node (lf 98530627489893313900199942) (lf 8559982881516640485388) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 8560081975002093977638) (lf 1958125) (lf 1958125)) (lf 3424633))) (node (node (node (lf 1646737) (lf 1135001673023848492) (lf 1646737) (lf 1646737)) (node (lf 90673421238057828838834188) (lf 1144026463994773580) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122609439695047) (lf 999883789603913748) (lf 122609439695047) (lf 122609439695047)) (lf 2072821)) (node (node (lf 14026940559) (lf 98966650126366) (lf 14026940559) (lf 14026940559)) (node (lf 12550824099) (lf 124809469132820) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 999900282412793878) (lf 135804250415255) (lf 135804250415255)) (lf 3211535)) (node (node (lf 14563942553) (lf 117661435084876) (lf 14563942553) (lf 14563942553)) (node (lf 33539064504365) (lf 1022435874480783408) (lf 33539064504365) (lf 33539064504365)) (node (lf 843875) (lf 8560081971703559094304) (lf 843875) (lf 843875)) (lf 3440975)) (node (node (lf 99517413499043) (lf 8264979101420431556638) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 7969930265536739541004) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 999917876343930928) (lf 8389533805) (lf 8389533805)) (lf 3506559))))) (node (node (node (node (node (lf 90119) (lf 10604306462) (lf 90119) (lf 90119)) (node (lf 810742502000967812) (lf 8265105202209998159902) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436416069) (lf 6493920524759159963662) (lf 5436416069) (lf 5436416069)) (node (lf 7315693613) (lf 122058139222072) (lf 7315693613) (lf 7315693613))) (node (node (lf 1138699) (lf 95666438012974) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 126450683117658) (lf 103915460059277) (lf 103915460059277)) (node (lf 131406606491791) (lf 7674566191972782178324) (lf 131406606491791) (lf 131406606491791)) (lf 8121147479)) (node (node (lf 14027071633) (lf 10603937822) (lf 14027071633) (lf 14027071633)) (node (lf 33538930286613) (lf 1022408384944848918) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571270) (lf 1044917583901868054) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178773)) (node (node (lf 50031738707987) (lf 13691125836) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685107381) (lf 138001057824824) (lf 12685107381) (lf 12685107381)) (node (lf 1859747) (lf 8560118000500578123808) (lf 1859747) (lf 1859747)) (lf 3359063))) (node (node (node (lf 1204363) (lf 14362001413) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 810743597149618222) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 8559982882616152113166) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 127558247841854) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797105876965343236) (lf 102263507779642) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709976289488437388) (lf 1022399588180606988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553310987325458780586000) (lf 7674674278363839266836) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1007707)) (node (node (lf 7748434236364146507923) (lf 11543543852) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 137999044558874) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384969) (lf 6789140494130157486106) (lf 14564384969) (lf 14564384969)) (lf 3326241)) (node (node (lf 34636696870935) (lf 126458199326806) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548473) (lf 1022431477776384068) (lf 1548473) (lf 1548473)) (node (lf 9076870067985174806694) (lf 999913477223612448) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375461))) (node (node (node (lf 122887) (lf 917511) (lf 122887) (lf 122887)) (node (lf 15637749925) (lf 927840485996347444) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082885) (lf 7674638246268285353998) (lf 114912724082885) (lf 114912724082885)) (lf 974899)) (node (node (lf 81605370723237347941498886) (lf 117656670568534) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 792729753094504590) (lf 1022399588314824718) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1728659) (lf 5903651740395191353366) (lf 1728659) (lf 1728659)) (lf 17114783983)) (node (node (lf 10671562903) (lf 11677925422) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 1022431475360464928) (lf 1515577) (lf 1515577)) (node (lf 140202833862863) (lf 122056125956122) (lf 140202833862863) (lf 140202833862863)) (lf 3309873)) (node (node (lf 999887088878010510) (lf 138553498501216) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8338874188302428700867) (lf 5534689831825006821388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108541313192) (lf 8560136017098110894116) (lf 128108541313192) (lf 128108541313192)) (lf 3441009))) (node (node (node (lf 79791760605869320014184452) (lf 1134993976442454046) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 9372080998813587701818) (lf 11745452171) (lf 11745452171)) (node (lf 12322920481182758551622) (lf 1044957168870948878) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 1859795)) (node (node (lf 3288473615) (lf 139646903238756) (lf 3288473615) (lf 3288473615)) (node (lf 11879686289) (lf 1022401787740766228) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 6789140491931134230550) (lf 1761367) (lf 1761367)) (lf 3227913)) (node (node (lf 3825475609) (lf 113262180548666) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550600218) (lf 1022420480646676518) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101321433) (lf 999889287967440928) (lf 15101321433) (lf 15101321433)) (lf 3227973)) (node (node (lf 2617548835) (lf 139654889193596) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 7969714092754625363980) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958115) (lf 828759092620623920) (lf 1958115) (lf 1958115)) (lf 3375485)))) (node (node (node (node (lf 155659) (lf 11678048302) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 8486511167091189219358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 8559955861018387841038) (lf 7047094345) (lf 7047094345)) (node (lf 16980484301) (lf 882808885621538876) (lf 16980484301) (lf 16980484301))) (node (node (lf 9597722763) (lf 837768495663366196) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 126451891093604) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781650092566125297806) (lf 6789140490831622602772) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17114783975)) (node (node (lf 1543675923) (lf 10604118046) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 1022425977131155478) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061472918) (lf 7969930271034297679894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293461)) (node (node (lf 86871821664394) (lf 117661569302606) (lf 86871821664394) (lf 86871821664394)) (node (lf 12685058221) (lf 124807186726972) (lf 12685058221) (lf 12685058221)) (node (lf 107598678076771388835266596) (lf 999902482107170848) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227993))) (node (node (node (lf 1597587) (lf 1106010) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 8265060175009817395246) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 7674566188674247294990) (lf 13893214411) (lf 13893214411)) (node (lf 17114718415) (lf 999917878491414608) (lf 17114718415) (lf 17114718415))) (node (node (lf 95117487743115) (lf 963882479369502796) (lf 95117487743115) (lf 95117487743115)) (node (lf 34637904994343) (lf 1022408384273760268) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858316945) (lf 999902481301864468) (lf 114912858316945) (lf 114912858316945)) (lf 2056379)) (node (node (lf 10182836929063844724740) (lf 138550008840236) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416606375) (lf 124809469181978) (lf 12416606375) (lf 12416606375)) (node (lf 1008925627905540248) (lf 7674638252865355120666) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3260709)) (node (node (lf 122606352326811) (lf 139652339056726) (lf 122606352326811) (lf 122606352326811)) (node (lf 12416589985) (lf 124809469542470) (lf 12416589985) (lf 12416589985)) (node (lf 57731273498665) (lf 1044957170078908448) (lf 57731273498665) (lf 57731273498665)) (lf 3539301))) (node (node (node (lf 1171591) (lf 983047) (lf 1171591) (lf 1171591)) (node (lf 8560118009301034123428) (lf 1008905280094470196) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724033677) (lf 7969822180245194080270) (lf 114912724033677) (lf 114912724033677)) (lf 111830139851395718072385586)) (node (node (lf 113811198713999) (lf 8926298202) (lf 113811198713999) (lf 113811198713999)) (node (lf 1071953480082833550) (lf 1022408384407977998) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14564352149) (lf 7674539171474529533974) (lf 14564352149) (lf 14564352149)) (lf 2089213)) (node (node (lf 118208171532435) (lf 112162266251316) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515701) (lf 1044959918857977888) (lf 1515701) (lf 1515701)) (node (lf 140202699579551) (lf 7969930273233320935450) (lf 140202699579551) (lf 140202699579551)) (lf 3277113)) (node (node (lf 1297054836638023696) (lf 983140) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 112713432342723) (lf 999880490532110348) (lf 112713432342723) (lf 112713432342723)) (node (lf 892971) (lf 8560181053094384680996) (lf 892971) (lf 892971)) (lf 3391859))) (node (node (node (lf 1646727) (lf 963864887183458348) (lf 1646727) (lf 1646727)) (node (lf 1417261) (lf 112158239834188) (lf 1417261) (lf 1417261)) (node (lf 122609573945547) (lf 675621312126959636) (lf 122609573945547) (lf 122609573945547)) (lf 2007157)) (node (node (lf 5435957261) (lf 139646903238768) (lf 5435957261) (lf 5435957261)) (node (lf 1482931) (lf 1022413882368851988) (lf 1482931) (lf 1482931)) (node (lf 12618104419557713788950) (lf 6789194535126662774806) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3178765)) (node (node (lf 10805780631) (lf 12483067962) (lf 10805780631) (lf 10805780631)) (node (lf 103916399583387) (lf 1022435873809694758) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272273) (lf 6789194540624220913696) (lf 15101272273) (lf 15101272273)) (lf 3162439)) (node (node (lf 11476983971) (lf 783713204634501150) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 999889286625263628) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859787) (lf 8560136023695180660784) (lf 1859787) (lf 1859787)) (lf 3473789)))) (node (node (node (node (lf 548883) (lf 12080701492) (lf 548883) (lf 548883)) (node (lf 127005338443943) (lf 1134993975838277662) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270279) (lf 675618013592076302) (lf 14564270279) (lf 14564270279)) (node (lf 7584211047) (lf 999913479102660668) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403045515) (lf 98964972798004) (lf 10403045515) (lf 10403045515)) (node (lf 130304812884133) (lf 138546787582052) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412365) (lf 8560027921910960783380) (lf 53331750412365) (lf 53331750412365)) (lf 2023655)) (node (node (lf 10403094675) (lf 95669054717996) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 138003608682518) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 1044957169407819798) (lf 66526963769431) (lf 66526963769431)) (lf 3227927)) (node (node (lf 1302559) (lf 126457662455886) (lf 1302559) (lf 1302559)) (node (lf 1135011022429913260) (lf 114355853721662) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108203214782563847118798886) (lf 972865486348337184) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440987))) (node (node (node (lf 172037) (lf 15033491552) (lf 172037) (lf 172037)) (node (lf 7046832169) (lf 8486511175887282241582) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 6493992582353198022670) (lf 13893197963) (lf 13893197963)) (lf 13577312605488510992464)) (node (node (lf 918813498284261508) (lf 1035940073407561804) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943850287122169894) (lf 124803965501452) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 941365585509941392) (lf 1044916484390240276) (lf 941365585509941392) (lf 941365585509941392)) (lf 16980484285)) (node (node (lf 12147957909) (lf 112161863598126) (lf 12147957909) (lf 12147957909)) (node (lf 12013854871) (lf 1022408385615937568) (lf 12013854871) (lf 12013854871)) (node (lf 6510305357) (lf 8560117997202043240474) (lf 6510305357) (lf 6510305357)) (lf 3227943)) (node (node (lf 87421577519247) (lf 917594) (lf 87421577519247) (lf 87421577519247)) (node (lf 103366442483872) (lf 124809469624400) (lf 103366442483872) (lf 103366442483872)) (node (lf 66528037642341) (lf 999895885305741348) (lf 66528037642341) (lf 66528037642341)) (lf 3457383))) (node (node (node (lf 139271) (lf 16912449543) (lf 139271) (lf 139271)) (node (lf 3959808043) (lf 7600977394952135344186) (lf 3959808043) (lf 3959808043)) (node (lf 936861435992506508) (lf 1044913185855356942) (lf 936861435992506508) (lf 936861435992506508)) (lf 2007219)) (node (node (lf 6420178585566483398790) (lf 123154228707424) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62125695688721) (lf 124804099719182) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443449493) (lf 6493974572352735019030) (lf 16443449493) (lf 16443449493)) (lf 3195139)) (node (node (lf 1253401) (lf 123157382692916) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 1022420480512458788) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621446814) (lf 8560262112390119358490) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3473723)) (node (node (lf 10625756950164884619280) (lf 15436021862) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630279) (lf 999881590043754508) (lf 1630279) (lf 1630279)) (node (lf 1007659) (lf 6789194543922755797030) (lf 1007659) (lf 1007659)) (lf 3252619))) (node (node (node (lf 1646725) (lf 1035922479140667399) (lf 1646725) (lf 1646725)) (node (lf 33538124849165) (lf 1135019264605716556) (lf 33538124849165) (lf 33538124849165)) (node (lf 131406606508239) (lf 693635710636474388) (lf 131406606508239) (lf 131406606508239)) (lf 8389566565)) (node (node (lf 9731956877) (lf 1144052852877934716) (lf 9731956877) (lf 9731956877)) (node (lf 1532083) (lf 1022425976996937748) (lf 1532083) (lf 1532083)) (node (lf 135804653084887) (lf 7305739397988488773654) (lf 135804653084887) (lf 135804653084887)) (lf 3293453)) (node (node (lf 12416393365) (lf 138550948364346) (lf 12416393365) (lf 12416393365)) (node (lf 9224218816401005428890) (lf 124806381420592) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1013431976446263456) (lf 7674638256163890004000) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3342663)) (node (node (lf 88253503491431971867082756) (lf 8264952079822667284510) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 8560081960708442816524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 7969930285327948841008) (lf 1663147) (lf 1663147)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 12483354682) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 9371756731943835041836) (lf 15503515811) (lf 15503515811)) (node (lf 15638012101) (lf 5903651735997144842254) (lf 15638012101) (lf 15638012101)) (node (lf 8523735143) (lf 972891874627551294) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624369291) (lf 1135006071070359604) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488486564) (lf 1144040757646000230) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434513) (lf 7674638249566820237332) (lf 62127843434513) (lf 62127843434513)) (lf 13872496543863466164280)) (node (node (lf 12013723795) (lf 113261241024556) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 1022408385213284378) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691900403601495359512) (lf 7674566195271317061658) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3178785)) (node (node (lf 18144022421519) (lf 139651802185806) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216607263) (lf 138003205521470) (lf 69823216607263) (lf 69823216607263)) (node (lf 135805189808295) (lf 7969876233336327274528) (lf 135805189808295) (lf 135805189808295)) (lf 3244381))) (node (node (node (lf 1220741) (lf 1106020) (lf 1220741) (lf 1220741)) (node (lf 12416524455) (lf 918833286070501428) (lf 12416524455) (lf 12416524455)) (node (lf 5436448837) (lf 999890386271125518) (lf 5436448837) (lf 5436448837)) (lf 958563)) (node (node (lf 1171471) (lf 1135019265209892940) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 122055186735116) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 7969930269934786052116) (lf 1728595) (lf 1728595)) (lf 14093884496544902529086)) (node (node (lf 84023517438318590189256710) (lf 123156980039726) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135252279705750) (lf 124805307678752) (lf 135252279705750) (lf 135252279705750)) (node (lf 191323345518668) (lf 999902481704517658) (lf 191323345518668) (lf 191323345518668)) (lf 3522861)) (node (node (lf 720663361889681550) (lf 15033204832) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13624713411) (lf 127558584352872) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642281) (lf 8560118002699601379364) (lf 66528037642281) (lf 66528037642281)) (lf 3457387))) (node (node (node (lf 335889) (lf 17046683655) (lf 335889) (lf 335889)) (node (lf 12550774955) (lf 927843785336537146) (lf 12550774955) (lf 12550774955)) (node (lf 1062963875027648652) (lf 7969930266636251168782) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2023603)) (node (node (lf 7600842271574514024582) (lf 8926396516) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702701) (lf 1022435872199081998) (lf 11879702701) (lf 11879702701)) (node (lf 134154915823764) (lf 7674566193072293806102) (lf 134154915823764) (lf 134154915823764)) (lf 3514795)) (node (node (lf 5972893719) (lf 12080578612) (lf 5972893719) (lf 5972893719)) (node (lf 33539064487963) (lf 1022435873675477028) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510288929) (lf 6936714450018637217824) (lf 6510288929) (lf 6510288929)) (lf 3350935)) (node (node (lf 15100813471) (lf 16912449648) (lf 15100813471) (lf 15100813471)) (node (lf 98531217785703672605851654) (lf 6493974566855176880140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941731) (lf 8560118003799113007142) (lf 1941731) (lf 1941731)) (lf 3449251))) (node (node (node (lf 1384601) (lf 1144008872278605868) (lf 1384601) (lf 1384601)) (node (lf 97318390292645) (lf 9298167932724164952142) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813078204559) (lf 6051252713483388846100) (lf 113813078204559) (lf 113813078204559)) (lf 16980549813)) (node (node (lf 10805715085) (lf 102265185058846) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 1044959918052671508) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 8560117995003019984918) (lf 122609976631447) (lf 122609976631447)) (lf 3244303)) (node (node (lf 14564139161) (lf 13690945612) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860085) (lf 124809469362224) (lf 68723570860085) (lf 68723570860085)) (node (lf 811075) (lf 6936804522011184791584) (lf 811075) (lf 811075)) (lf 3457359)) (node (node (lf 99517413531813) (lf 7600977379558972555294) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528773) (lf 8560226075896518934540) (lf 4899528773) (lf 4899528773)) (node (lf 7584194637) (lf 846777889176649784) (lf 7584194637) (lf 7584194637)) (lf 3539327))))) (node (node (node (node (node (lf 155655) (lf 11543085063) (lf 155655) (lf 155655)) (node (lf 810742502202318980) (lf 963857188387471390) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5973286981) (lf 666610814337318926) (lf 5973286981) (lf 5973286981)) (node (lf 8389501005) (lf 1044936275599540280) (lf 8389501005) (lf 8389501005))) (node (node (lf 1006739467) (lf 95665028186119) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511141) (lf 1035951066443448416) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125297862) (lf 999887088138846228) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523800679)) (node (node (lf 14027202705) (lf 123155906297886) (lf 14027202705) (lf 14027202705)) (node (lf 31339638464533) (lf 1022413882503069718) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 999906879482658838) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195157)) (node (node (lf 50031738707979) (lf 13691191372) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107373) (lf 1022431476971077688) (lf 12685107373) (lf 12685107373)) (node (lf 57731139018789) (lf 846764695037116448) (lf 57731139018789) (lf 57731139018789)) (lf 3473751))) (node (node (node (lf 1335435) (lf 14362001415) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 810743597954924590) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 6493974567954688507918) (lf 5302231115) (lf 5302231115)) (node (lf 17114718439) (lf 8560181070686570725444) (lf 17114718439) (lf 17114718439))) (node (node (lf 81000834017446539126980612) (lf 102262098051079) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1022401787203895308) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 8560117993903508357140) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1007675)) (node (node (lf 1220629) (lf 126455380754476) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1022425977399590938) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384921) (lf 999889287564787738) (lf 14564384921) (lf 14564384921)) (lf 3178789)) (node (node (lf 34636696870927) (lf 14362214486) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685025441) (lf 1044959921273897028) (lf 12685025441) (lf 12685025441)) (node (lf 1908841) (lf 8560226086891635212320) (lf 1908841) (lf 1908841)) (lf 3391845))) (node (node (node (lf 188423) (lf 1106032) (lf 188423) (lf 188423)) (node (lf 12416589993) (lf 8486430114392524308532) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082829) (lf 999895883829346318) (lf 114912724082829) (lf 114912724082829)) (lf 811091)) (node (node (lf 81605370723245044590043142) (lf 117655261069319) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1071953480082866342) (lf 1022401787338113038) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14430134467) (lf 6493947550754970746902) (lf 14430134467) (lf 14430134467)) (lf 17114783967)) (node (node (lf 118208171548823) (lf 138550143057966) (lf 118208171548823) (lf 118208171548823)) (node (lf 1405154423310975000) (lf 1022435873407041568) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123710025097375) (lf 1044919782925123610) (lf 123710025097375) (lf 123710025097375)) (lf 3424565)) (node (node (lf 999886538786652302) (lf 139653010145376) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1613893) (lf 5903624713299868942348) (lf 1613893) (lf 1613893)) (node (lf 128108541313192) (lf 122056797044772) (lf 128108541313192) (lf 128108541313192)) (lf 3457393))) (node (node (node (lf 1187975) (lf 810742499852582956) (lf 1187975) (lf 1187975)) (node (lf 12550758563) (lf 927853680135880780) (lf 12550758563) (lf 12550758563)) (node (lf 100949364581849158054887438) (lf 5903633724897170210836) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 1859763)) (node (node (lf 5435957263) (lf 126451354222599) (lf 5435957263) (lf 5435957263)) (node (lf 797232803100295312) (lf 1022405086275698708) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106587207) (lf 999889287296352278) (lf 48934106587207) (lf 48934106587207)) (lf 3260681)) (node (node (lf 5972959257) (lf 117660227125306) (lf 5972959257) (lf 5972959257)) (node (lf 94905178115550791936065562) (lf 124805710331942) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101321425) (lf 8560027928508030550048) (lf 15101321425) (lf 15101321425)) (lf 3260741)) (node (node (lf 11208532131) (lf 6420241643651337650206) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 999887087601975308) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056431) (lf 999900284157624368) (lf 2056431) (lf 2056431)) (lf 3391869)))) (node (node (node (node (lf 286731) (lf 12080021509) (lf 286731) (lf 286731)) (node (lf 10847144904496058220550) (lf 9298167906335885885470) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047159881) (lf 5682272792713718054926) (lf 7047159881) (lf 7047159881)) (node (lf 16980484269) (lf 122058407657532) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403029131) (lf 927840488345157684) (lf 10403029131) (lf 10403029131)) (node (lf 130304812916909) (lf 1135033558256894052) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125265038) (lf 738671706910261268) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114783959)) (node (node (lf 1812111379) (lf 10604183582) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740197) (lf 1022431474689376278) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 999913476552523798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326229)) (node (node (lf 102265185853586) (lf 13825163342) (lf 102265185853586) (lf 102265185853586)) (node (lf 16980091061) (lf 1022431477239513148) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 8560136014899087638560) (lf 1892455) (lf 1892455)) (lf 3277145))) (node (node (node (lf 1597603) (lf 15033171973) (lf 1597603) (lf 1597603)) (node (lf 3825541157) (lf 918829989012013102) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 7969714093854136991758) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 8560262142076933308496) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552835723) (lf 112159112249420) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189316623) (lf 1022413881831981068) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085556937) (lf 8560136008302017871892) (lf 123709085556937) (lf 123709085556937)) (lf 2072701)) (node (node (lf 1243022086067363844) (lf 139649520484396) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12416508055) (lf 138003608715290) (lf 12416508055) (lf 12416508055)) (node (lf 6107586635) (lf 999895884634652698) (lf 6107586635) (lf 6107586635)) (lf 3309861)) (node (node (lf 88521357582479) (lf 15033172058) (lf 88521357582479) (lf 88521357582479)) (node (lf 1515697) (lf 1044959921408114758) (lf 1515697) (lf 1515697)) (node (lf 66528037642343) (lf 6789194542823244169252) (lf 66528037642343) (lf 66528037642343)) (lf 3359079))) (node (node (node (lf 1237127) (lf 1106040) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 9298167918430513791028) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 999900281875922958) (lf 130306155323533) (lf 130306155323533)) (lf 2023669)) (node (node (lf 96217938911371) (lf 8926396506) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071952929991475342) (lf 1022413881966198798) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14161584277) (lf 999883789738131478) (lf 14161584277) (lf 14161584277)) (lf 2089185)) (node (node (lf 14429642899) (lf 113261777895476) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 1022408385884373028) (lf 12416622761) (lf 12416622761)) (node (lf 140202699514015) (lf 999913476820959258) (lf 140202699514015) (lf 140202699514015)) (lf 3309881)) (node (node (lf 10625756950164884619280) (lf 16912449636) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13758931139) (lf 5903633720499123699724) (lf 13758931139) (lf 13758931139)) (node (lf 909387) (lf 7969930278730879074340) (lf 909387) (lf 909387)) (lf 3424627))) (node (node (node (lf 1187973) (lf 94566926204972) (lf 1187973) (lf 1187973)) (node (lf 33538393350181) (lf 1035940071327170636) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858300559) (lf 7674521155976508391444) (lf 114912858300559) (lf 114912858300559)) (lf 8389599349)) (node (node (lf 3288604689) (lf 139646433361927) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 1022418280415428628) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419007622332438) (lf 792716001950433302) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195149)) (node (node (lf 12416393367) (lf 126456320278586) (lf 12416393367) (lf 12416393367)) (node (lf 1126003273486450858) (lf 124809469280294) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123709622460577) (lf 792721499508572192) (lf 123709622460577) (lf 123709622460577)) (lf 3211591)) (node (node (lf 12013854883) (lf 9297942726354516951070) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 8560027917512914272268) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859755) (lf 122057602351152) (lf 1859755) (lf 1859755)) (lf 3539325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12482723845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 1035914783767707678) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 7305586271203111387150) (lf 15638012103) (lf 15638012103)) (node (lf 8523751535) (lf 8560226102284798001212) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476787339) (lf 1035926879402246196) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 139646433427556) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434573) (lf 6789194534027151147028) (lf 62127843434573) (lf 62127843434573)) (lf 2023639)) (node (node (lf 12013707411) (lf 98967589650476) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 1044959918186889238) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882121) (lf 6493974574551758274586) (lf 66526426882121) (lf 66526426882121)) (lf 3277079)) (node (node (lf 18144022454295) (lf 13825343566) (lf 18144022454295) (lf 18144022454295)) (node (lf 34638576082975) (lf 124808529051710) (lf 34638576082975) (lf 34638576082975)) (node (lf 108203214782563297027211302) (lf 122056528609312) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473755))) (node (node (node (lf 303109) (lf 819205) (lf 303109) (lf 303109)) (node (lf 7046897705) (lf 1008901981559586862) (lf 7046897705) (lf 7046897705)) (node (lf 927853687049044106) (lf 999889286759481358) (lf 927853687049044106) (lf 927853687049044106)) (lf 13577312605488510992432)) (node (node (lf 7527046280383705464964) (lf 112159112429644) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122169870) (lf 1022425976460066828) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1008921229322190992) (lf 7674728321559367811092) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1139548161054703804)) (node (node (lf 810731505810817156) (lf 113261375242286) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577257623) (lf 1022413883174158368) (lf 16577257623) (lf 16577257623)) (node (lf 8389402715) (lf 846761396502233114) (lf 8389402715) (lf 8389402715)) (lf 3309863)) (node (node (lf 122606218076311) (lf 983130) (lf 122606218076311) (lf 122606218076311)) (node (lf 4765294659) (lf 1044959922079203408) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227529) (lf 8560081973902582349860) (lf 62129454227529) (lf 62129454227529)) (lf 3359083))) (node (node (node (lf 204807) (lf 16912539772) (lf 204807) (lf 204807)) (node (lf 3959775267) (lf 8265060181606887161914) (lf 3959775267) (lf 3959775267)) (node (lf 8707800064226900869260) (lf 8560172033800502018062) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056439)) (node (node (lf 7600770206283894702214) (lf 123152819290119) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62125695672361) (lf 1022425976594284558) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443285653) (lf 6789122477532624715798) (lf 16443285653) (lf 16443285653)) (lf 3227907)) (node (node (lf 1677910037) (lf 12080414772) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 124805576114212) (lf 1531963) (lf 1531963)) (node (lf 1144037465621381278) (lf 1044957169676255258) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3522875)) (node (node (lf 1297089471455625232) (lf 138553901154406) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630151028807) (lf 8559964867118130970636) (lf 56630151028807) (lf 56630151028807)) (node (lf 614443) (lf 6936768496512700645414) (lf 614443) (lf 614443)) (lf 3375481))) (node (node (node (lf 1253521) (lf 94566926385196) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 1035940071998275660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609573945487) (lf 7305604288900155785236) (lf 122609573945487) (lf 122609573945487)) (lf 8389566517)) (node (node (lf 10805715087) (lf 94568603549726) (lf 10805715087) (lf 10805715087)) (node (lf 1466531) (lf 1022431474555158548) (lf 1466531) (lf 1466531)) (node (lf 122610110881943) (lf 7674674279463350894614) (lf 122610110881943) (lf 122610110881943)) (lf 3326221)) (node (node (lf 14563877013) (lf 139650460008506) (lf 14563877013) (lf 14563877013)) (node (lf 1126002723126591642) (lf 1022425978875985968) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1859683) (lf 7969786161343779700768) (lf 1859683) (lf 1859683)) (lf 3359055)) (node (node (lf 88255274378863047984037892) (lf 8486313008707584557086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489772093574) (lf 7674674273965792755724) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9224444023323630321834) (lf 999913478297354288) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 13690830855) (lf 1138823) (lf 1138823)) (node (lf 15503581351) (lf 9371783753541599313964) (lf 15503581351) (lf 15503581351)) (node (lf 14564335817) (lf 6493947546356924235790) (lf 14564335817) (lf 14564335817)) (node (lf 7449927759) (lf 122059749982270) (lf 7449927759) (lf 7449927759))) (node (node (lf 7453250302387237781643) (lf 1144013270325116980) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 138546787582064) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192781) (lf 999895884231999508) (lf 62128917192781) (lf 62128917192781)) (lf 13872496543863466033208)) (node (node (lf 14161207443) (lf 117659287601196) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 1022413882771505178) (lf 103915996881045) (lf 103915996881045)) (node (lf 103972048137830297584074776) (lf 7969714100451206758426) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3211553)) (node (node (lf 34636831121431) (lf 14362034262) (lf 34636831121431) (lf 34636831121431)) (node (lf 1432179320012783646) (lf 14898978878) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 9076870068535266394310) (lf 8560172043696106668064) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277149))) (node (node (node (lf 1351813) (lf 15435874311) (lf 1351813) (lf 1351813)) (node (lf 15637749927) (lf 8265060178308352278580) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 6789194530728616263694) (lf 44535388872717) (lf 44535388872717)) (lf 958515)) (node (node (lf 43433863667727) (lf 1008919575154917454) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221903) (lf 124809469067276) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 999913476418306068) (lf 6107619411) (lf 6107619411)) (lf 1720444884832141374)) (node (node (lf 10256777027746147745798) (lf 11677761582) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107986675349635222) (lf 137999447212064) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123710025162959) (lf 8560136011600552755226) (lf 123710025162959) (lf 123710025162959)) (lf 3457327)) (node (node (lf 8191075032088930599054) (lf 126458870415456) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14161584323) (lf 5903597691702104670220) (lf 14161584323) (lf 14161584323)) (node (lf 15638249672) (lf 846766894060372004) (lf 15638249672) (lf 15638249672)) (lf 3285391))) (node (node (node (lf 598033) (lf 17046757502) (lf 598033) (lf 598033)) (node (lf 11611234443) (lf 1008908578629353530) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 999913476015652878) (lf 1695823) (lf 1695823)) (lf 2056419)) (node (node (lf 1187857) (lf 7517011975) (lf 1187857) (lf 1187857)) (node (lf 11879702697) (lf 124809469083662) (lf 11879702697) (lf 11879702697)) (node (lf 1098997070428668052) (lf 999887088273063958) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3383707)) (node (node (lf 2214797333) (lf 138550545711156) (lf 2214797333) (lf 2214797333)) (node (lf 32439015923739) (lf 124809469263908) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510223393) (lf 738678303980027936) (lf 6510223393) (lf 6510223393)) (lf 3547567)) (node (node (lf 15100813465) (lf 17046683760) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821732469624815622) (lf 6789122472035066576908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056429) (lf 122056931262502) (lf 2056429) (lf 2056429)) (lf 3473785))) (node (node (node (lf 1646745) (lf 1144008871808172039) (lf 1646745) (lf 1646745)) (node (lf 103915728511147) (lf 113257751543886) (lf 103915728511147) (lf 103915728511147)) (node (lf 122609439694991) (lf 6493974571253223391252) (lf 122609439694991) (lf 122609439694991)) (lf 2007221)) (node (node (lf 11879456909) (lf 112160789856286) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 1022401787874983958) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 846759197478977558) (lf 118211661586583) (lf 118211661586583)) (lf 3260687)) (node (node (lf 7969822190145161576596) (lf 123158993305676) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570860077) (lf 1044959919931719728) (lf 68723570860077) (lf 68723570860077)) (node (lf 811043) (lf 7231952427191074488352) (lf 811043) (lf 811043)) (lf 3178833)) (node (node (lf 6641602578041397330052) (lf 8265060166213724373022) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416071) (lf 999917873928011788) (lf 5436416071) (lf 5436416071)) (node (lf 7584194605) (lf 7674692312553558081592) (lf 7584194605) (lf 7584194605)) (lf 98964972404743))))) (node (node (node (node (node (lf 286727) (lf 11543830572) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 86868130218014) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 7231790287708884205582) (lf 7047028805) (lf 7047028805)) (node (lf 8389500973) (lf 999913478834225208) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812045835) (lf 1135002772535476270) (lf 1812045835) (lf 1812045835)) (node (lf 97318390243469) (lf 123152819322976) (lf 97318390243469) (lf 97318390243469)) (node (lf 8191291231262545068174) (lf 8560009907512451268628) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8523800663)) (node (node (lf 7674638256168252850316) (lf 10604019742) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538661720085) (lf 1022420479572934678) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571222) (lf 7674737329858134196246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227925)) (node (node (lf 102815008776339) (lf 138552156323916) (lf 102815008776339) (lf 102815008776339)) (node (lf 16980091067) (lf 1022435875017654328) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280644) (lf 7674692299359418548256) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490135))) (node (node (node (lf 1597579) (lf 14362402902) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 810743598491795502) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 6789122473134578204686) (lf 6107537483) (lf 6107537483)) (node (lf 16040911055) (lf 8560226106682844512324) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797121270128132100) (lf 1135009369605242938) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941189349415) (lf 1022405085738827788) (lf 26941189349415) (lf 26941189349415)) (node (lf 101553901350691461164236816) (lf 846758097967349780) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2072827)) (node (node (lf 10182836929063844724740) (lf 11543642156) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 1022431474957811738) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272265) (lf 8560036932408750424090) (lf 15101272265) (lf 15101272265)) (lf 3195173)) (node (node (lf 34636696838159) (lf 14362280022) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548465) (lf 1022431477910601798) (lf 1548465) (lf 1548465)) (node (lf 62129454243941) (lf 999917875270189088) (lf 62129454243941) (lf 62129454243941)) (lf 3424613))) (node (node (node (lf 319495) (lf 983045) (lf 319495) (lf 319495)) (node (lf 15637815465) (lf 927840487338524724) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 8560081961807954444302) (lf 112713566560397) (lf 112713566560397)) (lf 811059)) (node (node (lf 96216999387275) (lf 1135024762768031830) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781442908838841073806) (lf 1022405085873045518) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 6936669408524805292054) (lf 14430134419) (lf 14430134419)) (lf 17114718431)) (node (node (lf 14429659287) (lf 139649654702126) (lf 14429659287) (lf 14429659287)) (node (lf 11511308765289616048152) (lf 124809469231136) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140202699579599) (lf 7674728324857902694426) (lf 140202699579599) (lf 140202699579599)) (lf 3211577)) (node (node (lf 1318945) (lf 15435874404) (lf 1318945) (lf 1318945)) (node (lf 11953832472922519257092) (lf 6051198665889813790732) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638003880) (lf 1044925280483262500) (lf 15638003880) (lf 15638003880)) (lf 3482023))) (node (node (node (lf 1253511) (lf 837764097616855084) (lf 1253511) (lf 1253511)) (node (lf 12550758539) (lf 927853681478058060) (lf 12550758539) (lf 12550758539)) (node (lf 12322920481182758551566) (lf 6493929535256949604372) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 1728691)) (node (node (lf 2214731789) (lf 1135033558995271782) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1022407285298987028) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 8560027923010472411158) (lf 48934106488855) (lf 48934106488855)) (lf 3293449)) (node (node (lf 5973155865) (lf 12482986042) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124557991190806554) (lf 1022425978204897318) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025113761) (lf 999890387479085088) (lf 123710025113761) (lf 123710025113761)) (lf 3293509)) (node (node (lf 11476967587) (lf 8264916051025648255006) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 8560009903114404757516) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958091) (lf 8560118009296671146032) (lf 1958091) (lf 1958091)) (lf 3416479)))) (node (node (node (node (lf 548875) (lf 12080685108) (lf 548875) (lf 548875)) (node (lf 10847144907794660253702) (lf 1035914782559731742) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13490512069) (lf 5903633721598635327502) (lf 13490512069) (lf 13490512069)) (node (lf 15906480301) (lf 1044938474622795836) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476770955) (lf 98964972716084) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 1144040757645852772) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092016033906830) (lf 7231862348601457147924) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2089207)) (node (node (lf 1812127763) (lf 138549069316126) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 1022435872735952918) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 8560226081394077073430) (lf 1777753) (lf 1777753)) (lf 3162391)) (node (node (lf 102265185853578) (lf 123159127523406) (lf 102265185853578) (lf 102265185853578)) (node (lf 16980091053) (lf 1022435875286089788) (lf 16980091053) (lf 16980091053)) (node (lf 57731273252903) (lf 882793492458749984) (lf 57731273252903) (lf 57731273252903)) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 15033475168) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 8265069182209072152622) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 999887087736193038) (lf 13758980235) (lf 13758980235)) (node (lf 16040714415) (lf 1044957173300133968) (lf 16040714415) (lf 16040714415))) (node (node (lf 112711552868493) (lf 1008918475643289676) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637904994319) (lf 1022418279878557708) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085556881) (lf 936830091722735636) (lf 123709085556881) (lf 123709085556881)) (lf 14020088513050675347516)) (node (node (lf 10268876947) (lf 98967723868206) (lf 10268876947) (lf 10268876947)) (node (lf 16577405095) (lf 1044959918455324698) (lf 16577405095) (lf 16577405095)) (node (lf 6107521051) (lf 8560081968405024210970) (lf 6107521051) (lf 6107521051)) (lf 3162407)) (node (node (lf 122606352326807) (lf 819290) (lf 122606352326807) (lf 122606352326807)) (node (lf 1515681) (lf 1022435876628267088) (lf 1515681) (lf 1515681)) (node (lf 62129454243913) (lf 6936768495413189017636) (lf 62129454243913) (lf 62129454243913)) (lf 3408231))) (node (node (node (lf 1368199) (lf 16912449541) (lf 1368199) (lf 1368199)) (node (lf 3154485291) (lf 98963563511860) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 8560136005003482988558) (lf 130305886822541) (lf 130305886822541)) (lf 2007267)) (node (node (lf 113810124955787) (lf 123154228609120) (lf 113810124955787) (lf 113810124955787)) (node (lf 1450033) (lf 1022418280012775438) (lf 1450033) (lf 1450033)) (node (lf 16443449541) (lf 8559982887014198624278) (lf 16443449541) (lf 16443449541)) (lf 2072801)) (node (node (lf 14429708439) (lf 117659824472116) (lf 14429708439) (lf 14429708439)) (node (lf 1515689) (lf 1022413883442593828) (lf 1515689) (lf 1515689)) (node (lf 1144037465621446862) (lf 8560226083593100328986) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3359035)) (node (node (lf 1297089471455674392) (lf 17046683748) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 13758963909) (lf 7305586270103599759372) (lf 13758963909) (lf 13758963909)) (node (lf 909355) (lf 999913477492047908) (lf 909355) (lf 909355)) (lf 3473779))) (node (node (node (lf 1253509) (lf 94566926286892) (lf 1253509) (lf 1253509)) (node (lf 26941055082509) (lf 112157703045196) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945543) (lf 7969669061156398088212) (lf 122609573945543) (lf 122609573945543)) (lf 8121131109)) (node (node (lf 5436088337) (lf 138547391594616) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 1022420479438716948) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 999895884366217238) (lf 122610110882003) (lf 122610110882003)) (lf 3244301)) (node (node (lf 14563877015) (lf 12483166266) (lf 14563877015) (lf 14563877015)) (node (lf 1126003273486450842) (lf 1044959919260631078) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101272225) (lf 7231916398394055458848) (lf 15101272225) (lf 15101272225)) (lf 3260743)) (node (node (lf 1351717) (lf 9371729702649489375262) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 7231916387398939181068) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056395) (lf 1044931877553029168) (lf 2056395) (lf 2056395)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 12483338298) (lf 1138821) (lf 1138821)) (node (lf 11745419427) (lf 1134993975838441502) (lf 11745419427) (lf 11745419427)) (node (lf 14027399365) (lf 999881590177972238) (lf 14027399365) (lf 14027399365)) (node (lf 7584211023) (lf 999917877149237308) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 98964972896308) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884109) (lf 1135033558256975974) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434569) (lf 6936768486617095995412) (lf 62127843434569) (lf 62127843434569)) (lf 66527500640313)) (node (node (lf 14161191059) (lf 102266124582956) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 1022405086678351898) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426882073) (lf 6936696432321592819738) (lf 66526426882073) (lf 66526426882073)) (lf 3293463)) (node (node (lf 18144022454287) (lf 13825409102) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216705583) (lf 138002668585022) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108608413863) (lf 1044923081460006944) (lf 128108608413863) (lf 128108608413863)) (lf 3490139))) (node (node (node (lf 565253) (lf 1089636) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 9372080992216517935150) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 6936723447322287325198) (lf 1679437) (lf 1679437)) (lf 13577312605488510795824)) (node (node (lf 918828891447050372) (lf 112157702848519) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943849737030778894) (lf 1022431474018287628) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1008921229322158224) (lf 8560172037099036901396) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2089087)) (node (node (lf 1237015) (lf 117659421818926) (lf 1237015) (lf 1237015)) (node (lf 101167016493206) (lf 1022418281220735008) (lf 101167016493206) (lf 101167016493206)) (node (lf 8389353549) (lf 7674692296060883664922) (lf 8389353549) (lf 8389353549)) (lf 3375405)) (node (node (lf 122606218076303) (lf 16912449626) (lf 122606218076303) (lf 122606218076303)) (node (lf 5570617411) (lf 124809469689944) (lf 5570617411) (lf 5570617411)) (node (lf 62129454227497) (lf 828752495550857252) (lf 62129454227497) (lf 62129454227497)) (lf 3391851))) (node (node (node (lf 335879) (lf 17046683653) (lf 335879) (lf 335879)) (node (lf 11745468587) (lf 918836586081779770) (lf 11745468587) (lf 11745468587)) (node (lf 1062963875027697804) (lf 7969885230639977381902) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2023651)) (node (node (lf 7600842263877932630150) (lf 126452763508836) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695672337) (lf 936826794463068174) (lf 62125695672337) (lf 62125695672337)) (node (lf 134154915823812) (lf 6936696430122569564182) (lf 134154915823812) (lf 134154915823812)) (lf 3293443)) (node (node (lf 2214797335) (lf 126455917625396) (lf 2214797335) (lf 2214797335)) (node (lf 34638710399027) (lf 1022425978070679588) (lf 34638710399027) (lf 34638710399027)) (node (lf 1843297) (lf 6493992592248802672672) (lf 1843297) (lf 1843297)) (lf 3309885)) (node (node (lf 10805829785) (lf 139653412798566) (lf 10805829785) (lf 10805829785)) (node (lf 56630687948871) (lf 999883789067042828) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 999895885439959078) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408249))) (node (node (node (lf 1384593) (lf 94565516541959) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307651596) (lf 1035940072535146572) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405666967695) (lf 7674539170375017906196) (lf 131405666967695) (lf 131405666967695)) (lf 7852564533)) (node (node (lf 11879456911) (lf 95668115193886) (lf 11879456911) (lf 11879456911)) (node (lf 1466515) (lf 1022435872601735188) (lf 1466515) (lf 1466515)) (node (lf 119311441649815) (lf 7969822184643240591382) (lf 119311441649815) (lf 119311441649815)) (lf 3162383)) (node (node (lf 12416458905) (lf 113263388508236) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 1022431476434206768) (lf 1548349) (lf 1548349)) (node (lf 827491) (lf 999895885037305888) (lf 827491) (lf 827491)) (lf 3408207)) (node (node (lf 88255274414891845003001860) (lf 810734802398773278) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489704943750) (lf 999900281741705228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194661) (lf 8560226095687728234544) (lf 7584194661) (lf 7584194661)) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 13825064965) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 94565517000748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 693632412101591054) (lf 15638077641) (lf 15638077641)) (node (lf 8523735119) (lf 1044949469739221054) (lf 8523735119) (lf 8523735119))) (node (node (lf 1155085) (lf 918836587491065914) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 1022395190134030348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192777) (lf 8560081965106489327636) (lf 62128917192777) (lf 62128917192777)) (lf 1024123)) (node (node (lf 12013756563) (lf 11543461932) (lf 12013756563) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 1022418280818081818) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691900407449987383320) (lf 999887088541499418) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3244321)) (node (node (lf 34636831121423) (lf 123159664394326) (lf 34636831121423) (lf 34636831121423)) (node (lf 12685090993) (lf 16846143550) (lf 12685090993) (lf 12685090993)) (node (lf 9076870068535266394278) (lf 7674737335355692335136) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3318163))) (node (node (node (lf 1613957) (lf 15436144742) (lf 1613957) (lf 1613957)) (node (lf 11879653541) (lf 9298077846437966217268) (lf 11879653541) (lf 11879653541)) (node (lf 5436448781) (lf 6936768483318561112078) (lf 5436448781) (lf 5436448781)) (lf 974947)) (node (node (lf 81604190059559036492267526) (lf 113257214492679) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 96218744414351) (lf 1044959917515800588) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761491) (lf 8560226080294565445652) (lf 1761491) (lf 1761491)) (lf 1720444884832075838)) (node (node (lf 10256777031044749778950) (lf 126455514972206) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 135252279607446) (lf 1022424878290599968) (lf 135252279607446) (lf 135252279607446)) (node (lf 140202833862871) (lf 936833390257618970) (lf 140202833862871) (lf 140202833862871)) (lf 3178801)) (node (node (lf 999887088878043286) (lf 15033303136) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 13624729795) (lf 7674485122781442850828) (lf 13624729795) (lf 13624729795)) (node (lf 15638249640) (lf 7674692301558441803812) (lf 15638249640) (lf 15638249640)) (lf 3375473))) (node (node (node (lf 598041) (lf 774706006252159006) (lf 598041) (lf 598041)) (node (lf 11745452195) (lf 1035930175722520634) (lf 11745452195) (lf 11745452195)) (node (lf 44535523139655) (lf 999917874062229518) (lf 44535523139655) (lf 44535523139655)) (lf 2056403)) (node (node (lf 1140973581) (lf 8926462052) (lf 1140973581) (lf 1140973581)) (node (lf 11879702673) (lf 1044959917650018318) (lf 11879702673) (lf 11879702673)) (node (lf 134154513055892) (lf 8560009908611962896406) (lf 134154513055892) (lf 134154513055892)) (lf 3178761)) (node (node (lf 3825410069) (lf 139650057355316) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 1044959919126413348) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287299617) (lf 7674584212968361459744) (lf 53332287299617) (lf 53332287299617)) (lf 3178821)) (node (node (lf 15100813457) (lf 16912449656) (lf 15100813457) (lf 15100813457)) (node (lf 118210990497987) (lf 7231844329804901122060) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941707) (lf 8560226090190170095654) (lf 1941707) (lf 1941707)) (lf 3187075))) (node (node (node (lf 1646761) (lf 1008901982968873006) (lf 1646761) (lf 1646761)) (node (lf 97318390292621) (lf 117655798054998) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609439662223) (lf 6789122476433113088020) (lf 122609439662223) (lf 122609439662223)) (lf 8523817079)) (node (node (lf 14026940557) (lf 113260301500446) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286643) (lf 1022405086409916438) (lf 33538930286643) (lf 33538930286643)) (node (lf 122609976533143) (lf 999902481436082198) (lf 122609976533143) (lf 122609976533143)) (lf 3293455)) (node (node (lf 1269787) (lf 13691027532) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 1022420481854636088) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892579) (lf 7674674284960909033504) (lf 1892579) (lf 1892579)) (lf 3244369)) (node (node (lf 774711505958748292) (lf 918821192113684510) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5973286983) (lf 5534689832924518449166) (lf 5973286983) (lf 5973286983)) (node (lf 8389501029) (lf 999902483717783608) (lf 8389501029) (lf 8389501029)) (lf 8926396423))))))
set_option maxRecDepth 524288 in
private def p27609 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x398e1248e62843f013c10f43f380a20fca1fbc05107ed0fc602883f087df01441f743f580a20fd2718c0511c611b2635486c88b7f1aa42df41ff807a07fa05bc039016d02ce01c80b2878716041e14135807604d206bc04b01ad036e02580da8b4715fc2d14151809a054206cc04b01b1034e02580d281ab012c06a40b5807202d205cc039017116862bf85a08b3f15fc2cf459d8afe16720fec03d03f9081601e8204840300f41004203807a080a1e8c03f07a10db6355836c86df1aac1b743718d560dc21b9c6ab06e5391e34f8e469eb3012c7ac4ecf809e3b3a7b3c0d3012a3d9604b85f49ec719a40918f5e9ec31314263802e9ebf17b42f5809d1d7d3d7630d85929eb303e42368f589eb70efc1f84f59812e03527abc60303e209d27aac2f31dad3d4e2c185ed04020a72728c5411ca13d466b18c85060a36027a7c01d003e062a36ec69f0db938fe71b87a29c1f0e5c310873d8d3e1cf2705c6730bfe1abe34f86ae8e731f1c39c47ef84a638fa39ec6af0e7a1fba3a7c74f1c1d1dee3e3877a8e9f161470546dd8dba1d3a7a6c22316dd3cf679e806286eb0ae41ba47b180c63cf405447798f621f6c3bc4f4b85e60ce23d4c7c70f511bde02187df0dee03027a4c61b0b211b8e3e986e300c53d1e3c081cd0eb61c8a7a2c32906793d0e3d387db0fd13d0627884f703851e263c4870f8fbe1c3a795c1771e551f2e3f387cb0c953cfe0e68f2f9e5e1c4a382c7e10e093cf679686e09e771c7c0ea4f398e861e7c37f4e91821604ea376ce910dd93cde026804f06813cd633b87cd8fb61f34325478b8fa61e2a799c71b1e631f7c37b4f2f8fa61c7a796c7e10dd93cae08080809e530134027833c9e4f040c04048d1919e234404046e580c61b943c64f25881205942af851f094e1e2c3e9877e8e531f4c3944f2381f202020c7c17b010106360c7802303193ad61b18eb50a6119461a08339023205b40a844e1845607ca26cc4d90ca21382790c3c10772135a75ac7550eba1e623dac5d70c663ad43da4f1f8c2a1a1c7664f1d8eba1d5278dc2db05893c6616d82c88f671f1c3d947ef8fde1d3c35dc6a10d76190c1af4f179cb61f8a78ac635059e0b12789c5dd0bb216fa3bac7f10ee93c46342861b0d713c3e07b80d49e1b098475e4f0b87ae1642784c65305f2135c1e6802e9c871aac1c38e429e0f13fc1a04f0588561142781c41b01013c063908eff8dca018a77ec71f0e931f4c3a4474d8f3e1d32275c4bd09d53bce2908ef29df7165c2e147e58c2a1ae23ddc7bb0bad1b6636c87e49df30bcc75346dd8dba1f8c3574ef78d5609841b84ef581a2122a779c4bf0a0d3bc6329866709b53bbe35582610c5a0db432d86c88f1f1fc43c746bf8d421afa776c07900fa0782775c3ed1c653ba630f86be8d6b1aac35a4e3d8d5638f2773c11903153b9613381891d793b8e33c84da9c731aac71c4ee18982130c0174edf8d560dd276ec14f037d3b6e35585be9db31aac3644ed78d2a053c1a0450b829e141628586590a093b562198431005d3b4e35086850c361aea2cac5790b293b462bf862707da1a442d14ecf8afe160c10f4ecd8f6e1ae2765c6dd0f6a175a3cbc5d70fc61fc43da46db8db61e5a764c7e70f213b1e12d8e449d8b10bc216802e896b12d43c84ec38056062a760ce9f0fe93afe2c08583005d3af635582f306e93aee34386b89d731f943f387c09d6f38dc3df4eb58fe21efa759c60f1ce93ac630a8eaf8d421aea754c6dd1d513ab60688eab84c20b22754c7ef0d713a9e34a814f06753a9639e87ee9d470cec750c6670a193a7e3ed87b09d3b094c1594e9b849e0b441594e998b96175431b82a908cd1ae635086b88e7b1fc43f146c18f8e1cf215bc6a104a60e5c15b86c10e7a1f1c3fb46e58f7a1b9274bc2f70cd2047419d4e9587720fc2194c03d046e0794100431f863e194c19440b180720a2c058412782ba043409381cf1d271c14748c7e10e39045e08b81150cd13a3e176836c9d1b1a540a84e8b85d60cea744c03b05d60bdc09a4e338d2638ca743c65b0cce140a277c4ef09e619a2742ce851ad608d46bc4e85846208cc6c14e83807605cc0404e818afe16642fa4e7f83ca07fa73ec67d064539ee02883bf08560fba73cc04f04ae096410f4e779cee36742018da488f311e41df83ee84d307ac1344e778816101c6cc4e758d56096c2fa4e73809e08ec0404e71822604d2737c2310689397e089817302690006115800d000209b40f98e5f05b139b6208846f096d39ae0288415010139a62bf86a90d1619a2733c2911cc1399673080b30c1e0a6a731c41f0b89398601c80b09cbf1d04393c7e10e4d1dae3ef876a895b12b40404e5d8c5e123a72dc7f10e9d12d636c87f2896312c403c84b49cb3053c0e24e5787ce00ba72ac6ab04b60e141b84e538d420e5c31082530d7e39041b1458b8aee19dc301858a9ca3053c28346b586de0dc432985e10d69393e34a86689c9b06041b34e4b85e619a2724c1fb0101391e33a860706fe1aba722c6ab1c870bcc1b645c98d421af435f86390b921aba720c7f30ea31f9c3a84e3f85d20d7a71ec2f304c20db271dc6a70d69162e0f8858a9c730bcc1b747b78bae1fcc3f387b69c6f1fc43f74e358cf21ad2719c57f0c5208742d14e31877e0fda2dfc68f0d9116f62de807f0b7d) (q (ReplayFast.packedGroup 6 0x121e243848c9a1301240228d08a0e31894364475b878e1d6c37a45c58b8a41be03d852aa0db041425c506b80ea14aa834c0ff096d419e326865909b541962ec85e708ad3f1e3078fc68e1b1d6c386506382f214aa830c07f00ee12da37bc0890ded417e20086e29d431a540a78ea11dad41763498629043a167a82dc5df0be60a6a226c60d088b19ec71d433f888a11342fa4337867e196c19b505982c2042c273813c8e5b078c02c805b0e6a1d34396820d068e16a40fb50578992133c33450558ad612e2829c11f011a0da40c850518ad614aa827c11f0cd1413631386930b3d412e0858128a0930bac33446f383d20802189c3130269018602f805d00c207cc396870b0de604ac00580a0a08b017c02e800d00224112823c3330cd141160508feb0251410e34a8506a0830434094503f811a02ca81ec099031540ee04280c1014640e679686f8a06f04ac7fd813aa06b0bdc0175033810a030a818c08b01e6035235dc6a520621e9c3a987f70d7540c631f8647205f3abc816ce4106bd395e7b0900f0a06052c72b502b847e0802814c53712f93c0e01f8f02a04f022c73050258f021a6a274c6830a2613a2811c6e70fa940867a18586a03f190c1af501d81c603846b9501b8112030280cc0ef01ca3092647c033006e00d464750178d26168a80ac4091769404e0f1820ca0232ea45b5858f1771403e7b08506a01b1a147698ec10f71402e32d90098cce141a3f7c40f0fdd401e3c087f4a00b078c0f95003850e07fa800cafb060e2d7a7ffc6ab05e6393a7fec6270436168a7fdc7050e213fe6049818a9fef03cc05c4ff58c423aba614c1a118513fce179833a9fe308bc77f4fef870e38e27f6c9271c8e25627f5c6f10e113fa61308ede9fcf19fc35e4fe5843a0d027ecc11902a10ad612782b494b7296c2498a568ff319f433446db8f321b6c78e87f91fb13f8e1c385e11c893f86313869107da16727efc4210b8d3f760f886770b113f6e1cd86bc9fb30e6435f86bd0b9e190c1b34fd387363f4a7ebc34b1fab0bac73e47bd86f61ef27e9c6210d7d3f461c28f9e9f9f1a043e64fcd85ea087a7e5c39504a61f227e4c25705913f1e12b85f49f8b06041b24fc3875e0cea50fc5ff0c0e287a7e0c3690cd13e3e3138f8e9f7f022c0174fbd8c5a1b227ddc2ed06dd3ee613383709f6f16942cf4fb584c23e3215ac0bd0c460ad27d9c6e70fc53c0678081ca9f6310a405e862308cd3ebe03b807b03c13eb625f84da9f570f3426b4fa987d200ba7d3c07509713e9617683229f471c1436f4fa18c5e17d27cfc25b06d93e7617686689f37025406d4f9984b63e327cbc2651f2b099c7704f93811e39827c8c1f905353e3e1f684849f1b0e0c7474f8b8f52161a7c4c5a507a616727c3cea50d5d3e160f481fc9f0703e4164478787720fba325c7870c953e06312868b082610842ce4f7f8c4a1a2c2d1859d047a171a7bec4bf09ad031e13180c705913dee1e3875b00c53de63ec84889eef1f3c7bac6991ee71e0c3ea4f718f961fca7b7c34306413db604980d29ed709242e04f678cde16a434d47438e861b827aec26106d93d2604980da9e57045c09a4f258126035278fc4a908561212785c2df05ba0202784c0f901b13ad608181e09d3713c42954e99847e0812748c2470b81399617182e10101394628986989c9b094c1b347f181ee0362243c5e7090d1fbe1dc83f28fcf0bec78447b180621ec23f0c6a51d691f7e3508f1e8fb7188c74c47d980963d9a328cf370ca11f4e01c8e648fa303bc79247cf8d123c2a15bc621056d1f263528e4c8f8f15e47ae47c58d2a39421bac6ab06e91ef635287ee8f77011474847b98af23d223d6c2451e55138601a84e08f4b186474d45878aee161a2c8c5790b2107d601a81f483ef00d40fb41f3806a07ca1e3c037078d0f2601b83c8814b00c405240a78062029a050c0310141028e01880a2815300c4054413d808a04f209dc045027504fe022813e8273011409c412b806604aa05fc043017d030e02180c28183010c06040c580860312105c04704150836023820c8413011c104412d806604b2107c047041d04a6019812887b701241ed43dd80920f721ecc04907b11af635086bc8b2715e42c947a18fce1e92373c7f10dcd1e0e3f887ac8edf1fc43c147658f7a1d92395c7bd0e551bc63de86f08dfb1ef437e47638f7a1dba36ac7d30da91d763e987628e671f4c39947138fa61c4a383c7d30e0d1cee3ae873a8f0f1e843c347a78f8e1eea3cfc7c70f891e063ed87d88e8b1f6c3a247698fb61e9a3adc75b0ed11dce3ad87808ec31d6c3b947598f3e1d623abc79f0ead1d0e3cf87428e6b1e7c39a472d8f3e1cb2369c7e10da51d563f087608e5f1f7c397464b8fa2192a374c7cf0c951b9e3e4864a8baf1ee42eb40638dd2018a370c6e700c51b7e37080628daf1b7c03140158dae005236ac6d500291b4e36980148bab1d543ae87fb1d5d0d8e1cc818106c2192435083630baa190c2e78eaf0f231fcc3f387910a613ba63508ee886bf1a941af43678d4a0d9a1b0c6a506c10d9635283648a631a8c29845898aee16227adc0511eb53c3e0258f0e9d1b013474640b181fa02c271ac6a71c693a560288e949d5b18bc7564f698c3e3aea747c6ab1d1d11e602884789cff08dc73f4e5f8076397a738c03b1ce1) (ReplayFast.packedGroup 6 0x45240e55169871e459e3068e34a2cb193c71d5163807a00e415050e18bda19942c1864f053e0a6c88990e0868f3bfc34b8346a2c3039c04380a0a057160c815515f81e2038c56c515d8c1a193c1c78e3aa1c30c8c1004aef85b643823a5c74b15de0c04573474b86060c145a943478e960d1a5a6c22f04522d325d1c40b080e2e8a8adc0e701de2ada8acc01d00ca02ca8abd12f165d455618c8a88a2a7011c0218acaa2a3022c06b514fa29e2df41128b6ea29f08cc1148b609027104c409455f9766157c5db513d855a2b7a897c57f225d2bde0ab815d161e442457b478982761e2428c512fa25e44f48a6c5ad0b66271a884c1692211452e79880bea2931c6c38781389513160c88c4a878afe2a1c54285b315112a1e2d485ad150d451e22880230165451658f8b19060a2b8a59fc585167d450e0ab813a8ecb1d9438a514180920114585513f8cae198c2bf85810a12141c23783f0a27b15fc89dc9d10b52272289cc55d0ab62eba89bc58304860802409c57f0b0213c41f9480f901e204c04048099012202c0405135882e0f42794c6570cca3ca2889c03b222544ce32b8665067544c65af8afb060a2e22897c57f225b272c4ec85a713a544ae20e906b096d44a62bf895912ae169c4aa5127882e03fc22584b8a24b15fc03580690b81448e0d6833aa24326f42d389be8e871d0c16c511d82f60204122911ca23f0ca4162511d84820a7288dc411091d44661208200a22f2cdc598830515c944565d58bb709ce2c42889c113011a3afa888c105096d443e315854d0b7d443630a867f1d5d3bee20a8efa8dcb1b9428c4e6f8dc21d34737510b8bb217841645109822204d2883c3831c713bee11e8efaa08f1d943c64e8d9d1a411a882c1e503f9440e07e8e609bab0ac46ea51018472091c2d044e9897a13a287fc2f30d260cea87ec2f904ca0db2514c49d093228a287dc60f054143e60ba8e70a15319bc85450f781f6115a877c4bd0a613aa675487d4a1cf12fc7ff47f9897e1fe2850cf870d710d6e1ad89408f9f15e43e7435b927242844a290c706b63e52863c5351275430629a8944a167164434c83d30a1e140a850c35b218d426636589449eef185c2bc85ad1eed3b6631585be8f071e0c3f14eb38fd61e7c31944c78c563b621adc93906b643bc84c893b0d9e25142fc86152172131c357853706ee24cc21590a1126e1a1c75d90c1127e15fc3138eb31226391c49782ed128624f436789450bf242e48598f6ea183185484c893b0d9e2514877835b217217e426390a1126e3aec3fa87810fee1ea43f984bd0d0e1abc1bb86a11012202c2bc90f90f960b9c87b84d71f2e0db2850c6cf128a14dc49984a9085614f48508f8f0f46439c49f44c78fc638dc8608615213224ec36789450fc638dc75d893721f619644058809098e0d6c3f5853d0f3e17e41f68fe10b4a18cc2488f8f1ffa3b5287dd09912760d6c30a87e31c6e3aec49b853d0a42430487ac3ed0d22140a850c53d0d9e25142fc90b90a6e24cc21584a9097e14847c784d7127e0f14850893c86b7426449d86cf128a17e485c893521ea12fc49b8f690fe60d6c36c86ae86b742e41ad4f3b8dc63cea87ad09912761b3c4a285f921de43d449f86851e221fdc3fa87a90f0243e487b84d6a1f342e428789430b5a1a6287bd0f70b4e24f287bc3c52172161c49e50f58d2643bc2bf8e4aa1e716cc34c50f186021622877d09912761b3c4a290ef0c2a1ae43f986d90ca63f444898e470cfa24ba877c67f1285426684c89451fc70e1c7f18e34a1db126421484629c971aac72550eb8fea1e0434c50e98fc6439e71b8f10a1cb096c1c28e44a1c70e2c19050e1843e0ce2853d0a70b11437e36789448a17152428550dd8d2a0cea3a0c0e905b202847968740a1b71efc71b90b4a1b3429c34c50d78d323dcc2c850d58d36434e3c087c2a1a31a442ce435d8ba20d743e550cf9d961cda866d0071d5d432e12182048f8b12fc3e250c98d521a3c82450c78d96251a862c6150bf6127431950c384a20d7a860cf11127d42fe2d290bd859e18d285cd0b9128542ee3498668a17319bc49e50b78d1e0ce285ac615211319fc35c4f958d9a251a1adc7f31d921fd434f83771012202c25d84bf126e24e434384290a6205fc7ca893106b61f342bb893c9f2b199c8448f9506e542ce2d989429e0b12a478250b1879a0f0a7b7c7f70fea1ea43c085890d3607bc7b750af8cb60c8284fd09f0fed1e863d087c0a04b40943fa50ad8b661624853869aa15712fc29550a98b66161a853c7a10fad3e2e7c587dca14b1e0431985590d31428e151829f03f2097401750a18b4e161a84fc79f0c69427633a837b0d5d426e75b86b8a13314d449c5097896212e484ac0f9091d050601480230282403a849c30503e5046e08e811b0cd1424604580f31cc202cc81880d3085618bc7e3508f82d204d433e8e8d1d1219a2846c25f0432422e31482c488b741ec36b44558bb2179c22a445388b6177c2294f4781de3d1c251508985f209941b95087825642161a290838e9a1c2a386c3fb076a04a438683c6a1030b047e3507f8b1e082a83ec0ef0e3e1dfc0e684a303261174818507b8e1e1cbc09c820903260a94069507981ce00c4022810b20ef1b7c3828128a0eb17842f98456a0e710842e147198ec21c62246c3b5078d))) (q (q (ReplayFast.packedGroup 6 0x496e2158ef4a4b303f405c52578bb2179c2285255878a42a2929c6190c693b0e0138ec2a4a3018c3b984a2a49f01441f5802ea49b18b476d4f798bd217b42f98f78a49705bc0a85249843a422a7f2c6931fc92a3e2d68a8ea48f026c0468456a48b0a7c8e282c2a4870a7c8e28fc8a483013402581c2a47f0b1478782cca47b39142f485bea4771a0430985ad0b263dcc34d52398a8a03440e052378f66165277ac62f1de902de04680b6a46b092420a85c6a15f19348574f9184b23e42919c7a90f3e16241368634a4630874349905d067216941a1869aa17f18a416290bf0b3d48be0888150a45b17fc3398588895b12bc256522b8bee16cc3d4879f215210ec31952298b66489e812910ca13f18542fb910d0b66427a78ac62920ba08742d28f148fc3060435f86bd0b9e173432087e0a44338cc82e841507dd483e7238ea51fa5433e0128029031509de168824f219e09da86ad0d50c691fb61bf824f05a2391c7ab873b0fd93e1e7c38eaea187427478b87bca08f0ba41bc90c2800b05740024e578a92395a3f3c6670fcd0bc635082f0880b1014823518d845a46328c1c15d2305471e0ab91c6a3730fec8dc518b8452462a870c5db21c1421e0af90869eef1a247bb5203881a483a8f2c0df240504ee087813a841f08a410751d781ca475a85dcecf21751d961ff8764a11f19fc8f2414180de050283cc15720f1174e088908e86bb174c1ae5073849241ca2e2c4210b893d4e2ed8f52824f00cc093451f881a147a902c15f24093c9e0268f26a1c70d2c87151d981ca47628d7c0e5235d0f6e20383daa36f103c8db519b82b6466a8b7c22322dd2bde0b28af6a2ff03dc8bf521982ba04a281dc0df207541fe114907ea12708b484950298a6a40a27b3c6811ecd470634592208cf711d490c4389871219ea8c9c1792381452e1219192a00b088c80250a98bee42a23e7c61d0f9d3ff63498ffca067037c8195003847e400a80ec0e5203940660789018943f17e450f47c78d0a1f1a3ddc1550f751ee634287b88e7f452c39f493186b624c290dc0f32435469e04591a6a2a303cc8a850718d1641c2769c60b1c691e1e20787869d2b103c74a4e7f807a39fa3dbc62f01a20b32178c5790f6e3b4a177c2f105dd48961038338a447095c16252218a9641c2783ce33043a3c1a0c7c245031d487e20f82470b8d487607f80b889ab106c2e144cd899a1354334521b811640c431780d29e4b06cc792521983723c2290bc04502b61b8a90ac2290b0a078c0fa42b981ee035c15c8f64a427098c1608f64a42303e423a81b71e49483e11a920d82ce1b8a28fc1670d2e147a905c0370eba1b8c00483c6a41303f48f4520781ee3db2822c5e90be6123a030d04500c14816182812c8ddb1bb40ea5203888240ea900cf7f0b7945ee0cb917aa3ff17642f4829a804300841e851fd81f2035a8fdc09b013217d28fcc10309710bbe177802e9e4f05ac7935047a08e0f1a7cec6ab1f3947de17782f11da947d607b87d8a1c70bac87151f388220fc2835cf310e1e03040058138859701e483542c3859617a41614e8f8af2184c765467b9d1e19ec2f08e3aa3e31fec35f51e3a3c611428f7c34b1d1547b6329833aa3d703ec8f4c08d1cc1479e2fc909ca3cb19b485051e38c1e39842294f4d82163d32825c1552095413e27f81508a3b3bfc3c6851c8243048482751e1887e477e04291de841f0ac410751df81be028a8eec1e30411006600f801902ea107404051db882602028ecc089235d475e0d291aea3ab06bc0f051d3882211c41f7420f8b1e083a151c30523110a6614c85e1054541660249076827b04f438c83dc8ecb0ed482c8765079142ee014821f05ee42ea823d0470a314746075843d0145473e04380a2a30b1a342a391a09e7f0ff41ec413b82ae065479f813a9e9b05548c28f4c9fb306a47ec51cd82f639ca8e5c41307dd472638e81d4a38f042c8c151c5811603cc05951c3836646a28e0c41d0ada14aa8dfc04920bd0c6e00c801f01010c3618d830d0cd146c60da91b0a107420c09640138026002c220875b014546f622080a2a377046c8c843bb87760f428dcc049076a3dea8dbc3b90fde0fbc313859ea36b057482051b382420642048c08f012217d28d8c4f52351001601981d50e3a1c7c38286e3000a04a2882c237220946be23080c0a35b068480d5077806641da8d5c96b12aa0dec4e643db876a163c1ed51a982de3f628d3c0f31cc1469625f850ca34700e407d808088db11b423b85f4a0ab107482a51a18c561b228b5c48708561214832862f22d5113633686ae87230e44226519f88f612042fa519d836a3f628cdc4e70275466601683e9043d465e1138344a32b10542cb8f5aa327106c2e3519182de13d40a8518f8dc246363a68344a317011c200858f0dc2083639a820c823b13ec08e8150a31308b41a25187804e035a0fbc22303c607da8c2cffb02510ae604a82b901ad460e0e68e9302514606207847f0f0d45fe15d821f004a035a8bec037080a3bfa8bdc089017d45e648888fb072e23da8bbc4e7162945d607380a896ff024c75f4b51a24226ea3a5c74b16a22dfc1838aeca2e7038456c51718c622d0a522c58f14893d36085813894ef169c53b4ba397462e942018bb4969b2d347a68b5ea2df0c1c802516d81e645ae04580d2a293) (ReplayFast.packedGroup 6 0x15dc98187bf24e11e160c084290f0a1d4c3ca8fcb9f96192429850d78d060f5c30e90d69ca31a0c72852718c2e49c2981c6a5260542ce34090b2a6d717cc2285369a6b218d286bc5a921ad49c62d99270a6cf0e5c84f427984f203a413a4efd82c6075477e8344a03f19fc85a900721e53a9634389a68d7f3a9435f4ffd872e1afa7c7c3ed26263e3c7fe814d1da91af635f86bd0b9e407a3c2c253252d0d9e1b385308e9f1d3c6de44ed8f0a13b250ac5a714294d9630a86be9f53189c10d848b090a033c7d45363829e4c4a9b0c4150486171a9afc261249149e6329864d24f14d7602480470b290f9e1f3850ca6b70d2c75350258cfe409485a535981e239ba9abd22525112a4e2d685a715254d563158484a5df104c1f94e59878a135a1f0cfeb2095050e0a18351067504060a786950a9218bc0688e5903860404977821704224d54807850b0a0e02641f0866705921eb419d535582f20204209841d090d4bbe2a48ea11dae1edc1f3826314950406068862f0206040497747c58a421f129a9c3771da54d46012802903214d3e242848901a2154a9a6c085017d4d2e14592089f17106401f804b01ee063a7b3cf670b523e2a9a4c07502694d1e07e84529f4309847d05345878a4d0e09284dea6833a4c0965317821641da1b1c39906c540d63329034a4fb1a8c93e51d78112475a0a0c067028143d629e90f48b2b1a142ca52a78bda4a9a539c5f914e53f763018fdc88b7011c22d4f6f8cde3dba958c2db262d1f3695c80f703851e6634592b08f271e4c3cc87cd1e3a17441b2533980fa4ce299fc60b08894cf60688e5c888b0e34222533b8b6643cc8699336a67301d425953378c2e126431953358b66273a1a9c3531d05408e2bb902321e540de0859036a667094c1af52738c2e126493952b78a0a104495b53138d224c4a998c3b907a14cbe24c8636a65b1854319532b82f60eca3c4c15b0f114c7633e84d709b60f3c98e53298aee180499153278ebe0f1a992c5e708b14c8e352862104a61e9a990d0a921e60f1428784d6a1e719bc8794a65893212745324a39893a28e2919c66f24654c7e20c84dea63b04cc040524384ae490a98dc3c509bd4c66493837912b14c5e12b829a8fc3034416d862f1f910d8e1b18e410fc148e60ed92388b9b173429853158b5a1f3a87ac4bf0a4243d2989c3ed0a194c4630f8eaea61f09ec14485f4a5431a64319850f25410ad616882b4828b01d40a250d18c524342931d2630fed48ce2d99232a61b493c2d1530b8bb24c2a78cc62d1e314c2e8328459082e12da984c2451d054c1e03a82e4a60b0f9c1e152e9809a012c0dd523797261e9a7c4d2e9221905160a281d72571074621286331f12118a0e7c1cf00b207423c2d2370f0942fe12f90bea607094c97350d98b66436485452638d4a09442129262a60316b42c844b5896a3aea97fc6151d754bf68fd8190a5f713d419d52a38d264a8a97cc2e906154bde1cb910ca5eb3d8428452f38732411a817c3970c42094c81752f181a218bc977cef50be60b22976c2eb06960ce2975c26305994ba63f98751208d4b9e31184251d954a5e2149296a5cb3cbc09f52e38bd20a7a970c37f25bf188484752dd842e0ce296dc607211d4b6616d829ca5af187c35c45958c361652707c37d04a2181c7074ff5872e3fd296ace3d21fa087a969c68f070647bc7c68e39247a04640da903c950b16cc5424e6f846239ba968c2570c5a0b6c16482c52062084410b92cf84020a627d9c2e91f664272966c25705b64922965c5f70f4d45fe11c917ea5930e5486152c784720b9281ac64f1cfe0c82520ca411479292e17a90349483292c24a8a40a58b1a3433452c3a0ba26f2960c03d00760c9a917c169245d0bc630d82f0988335b4676819b1881099e1338ebca57f3cc406252bd9c6e443295dc237043d3e1e30a85f91f0d4ae60e181bf0126035a052c08501be029295bc5070a0a13141f8527d8af210a493e52b58a9616fa6f9c55d1be54ace2a691a0a4eb47ec93a52b18c4a1672957c68d0c5a152c36452ad81ea1f62955c14f0a96070a954c5790c3a10a43d34fcf8af23f3a953c65705e63af40c48f37030e3afa952d1a70911496e2a2925aa547189c2ce52a1892215ca94fc18113714a763188e22a17f086485f529b9e7a477a94cc40b0dc5496e254925aa52f188c3d352958b4a4172949c04f00a2168a948c5f305393b6e3098edaa51f01fc10f528d8fde1212945c1e5043d4a2630985ad0d02164a943cf3303994a162d686810d3549861799260a507185c31a40158e6a0052940c6810b2149fe2bc861d0f4d49f630e8ecaa4f702340c85279843a0ce219ec693043a0cf239dc5b30e7548d682e92351c6549de077813aa4eb04840c847ab80fa01ec2e3473b8bfa16243d587690e761f0c13a85cf0c6949ce2fb85b30c6549c624a86328f431e843194fb78d821e7c1598635040e3eda937c6250d16167a1b3c6a50f261e643e68f1d0ba20d9a83ec6e320f92a762158a9ca4db00f401c8298a4d741c42de52698c5a16fa933c181136d29ce2fd85f714e54996254842b08ad498e30487a69db716b431a4a9d8952122a54bc62b1db52a4654e8a910b522a5a54cc5b31531498676f85e91db5113e223844f0be942b62fb90aca4bf17dc2d990a90f4218d292ec6e70f45)) (q (ReplayFast.packedGroup 6 0x5e40a0431ba63a0c6a9fbc56903c10c6e331864f079e136c0b8831b0269112e2c0841708953f660b58fd8a7eb013408c8648a7e705e40f052478b7a45c2870c6630c9e136a75ac1711ce2044c2f585db08ae491c8708f99032106ae0b881ab1d694fc60d481e0a07340e405053ef89ce04ea9f6c70f027d4fae32b8663009a01442844fbf80963efa9f4c175083a14aa9f3c1111d7d4f962ae897ca7c7270429a89dea05340a44e18533130d4f8622891c509112e962bf85bd225e2e922c3c1110b0d4f7e17e91089f87195c3328fc2a7bb26dc29c897aa7b7176c32793d9875238ea9dcc04b27714dfe2bf858126fd4f5e1a59108a7ab0a4410146498b06160401c8648a7a708e415d8ecea7a3021c07480a08e931f5c34c42a38e3e1d240af82a2a79f08cc8df53cd8cc6193c26f524f8492493a9e5c04704521b7a9e4c6650c9e0a14191902aa78f022c05853c58bc617b41648a9aa78703840768acca78316a42d389d8a77f066c56253bba7764ef60ca819715852c16582811115d53ae631a8eb926f940d62f185ed0cca193c81a832114c60b129ddcaff03422b1a9dcc03b0b0616040498113005d4a7e94f8910a76f1c6c0e553b18cca160c327937106420c8c80193b0a5ab257c8c8c9e306f625d28b2cb03162a163c58550e1a22601948f44b3f967e24b2779c53d22123bca851cb4715f22af483c8b109ecf3d9c5d34efd9dfa2d02843c45d1d29405680a840d08162eba80ad0151771400620083ff17713d9e5da858f16d13bf6599858f169523ce4798b4a9c93061c0c48ebe967f25d41be89e295df1084547c2470e79298e2c193ac89ab15fc12484d494a32a9c59a826f16610c560ff8315053d28de5988b3706022ce2510c4210e7902ae01e86650c9e0c8c08880aa8897112c1e84a1d8aba2e9a50dc57f0b0213dc1f940ab9d7e176c2c090a301563922479cb3f166104ce4ee8a8f11e63dd409982fd0cae199419d83390652442489841339eea286c099838d12bd04ce50d813313ba178c2f68a51071628841d38b7d05a228dc16282c91cfe469c5af826f157d286e47981330cae19942bf85830c9e286c5288321143a07ec57781330bda39145318b9111e63ca48708efc943b23cc3328657206a0ce250dc5db22c923ce09989dd0afe0d2c54485bd151e2d7c4798a5122ba286c1d18b9104da0eb45be48f3874615fc2de89dd151e0d2c5448b5f026617b47228b91200223cc1d68e5f17422df4597826d06b22872479cb910bda176c8ae82a111e6298c8898efd97420d645974593860a421a2c3c1b9232104ce35689dd151e1b442ab81330afe16f45dc8587171227844eb89cf0c264eec2c9856f0ad64b541138b4b176a03bc77e458793ba15fc1a585bd151e257c96a83a3172104ce4ee93b7078a04cc1a185f90afe27844eb89cf0cda3d9a099c1330a1e198c32784db0cae19949bb41338a1e198c32793bd09b604cc9db86ad0a1e4ee436885570afe16f45c482fd1e5200fc4ee86570cc6199432793bf0642161c5a581df0ad2076c91783390a0608dc20780808b0f17e42bf89d7139e184c2c386330c6a03bc1188efca77f0bf41d383a9063a2df45a58b5f045603b477e53bd869644ca9ddc66d0cae19949be87eb0f664d5a9dcca8f13b94ede2878e598cc6193c26b45878f861da4331864f0ce639642c353b581e60202184c2e906f60c2254dc23d1d9d2a562bf807900ee1702547c57f151e16cc2d38a9a951f15fc5478a94a767195c33282bb06714ec60888f5ea75f195c33185690ade140a142c583050a4eb611f81fea2e32d2c8b88b3495031f1454052f58832136a90cc00b24313dd62bf85bc96ff04645bf45938d0219bc2d48f750b2544f689e8b6ea5ab0dfc1bd892d21ca25d2953c41d096d493e20f873c9fff275c4f085ad13b93d560738ef982ba072a772cee505e63be47aa83a306dd3d569d192a71eaa4b5410d869505e63cdc7b08fff029e3be40c392f5249e00bc26783c30be60e8c72253ab8a120f4c2ca53a9897e1422791c41d1e454b5677c8f5504760e8c96a45959e223b042ca52f58d2a086c92792f4a74f00b410d83f0a747439c71e83a31df1439e9d18ef91eaa08ec76790e6a7473be400d8f550476087c3e293a2a74b20bc428853510514e8e8e086d0a74312fc771539f81ae06ea727ca4b1c9d4e7630f9088a73718943459292a733104c20e84849deb3bd49bf933ca72f1ee44b64f058c1e3c129cac69505ea19a29c9c549037d476e02891daa72310ac1e69304a71f183471d4f0785e608747868fe51e0e0ce40b6919ca71b0e0c7eb8e391c8a044c81e538b823e062a9c4c37d04a20e5c9c3c6210c714e161bf90a09edb034c7b68fb8a707065c62853819d821f1a9bfc41107e54b2e21980cf091d40b62bb92ca8f2f15dc2ff87971c151b7636e83648e7b15fc2e146398e7a18e431e902c8c733abc31c873ca6fb17e43574f1b84ae3c6a9bdc24303fd0be617c82651dbd4de6179867d06960e0c1905377a2120cea873c67921cd1e3e1c38ed28b9b38dc3c784bd0b9a3aea9bac61521413c6e3168f1a8c93023401745d58c9219041cb85d51c991de62ca877908d14dce0df809303854dc633e803d00760c929b7c5a326c2167a9adc2eb26b54db633e85bf0bc64322981cf1726651e1635287848f2b) (ReplayFast.packedGroup 6 0x4cc2c0840f07a210dc2bf8e9500a202ec2f185eb0cc6193c5a1848b10262d14204827709b6444c2ac84ff162d09de2f585db08ad04ce5a0857f1d2a11bc5a340fb974a160407d84170206112c1e8843702662ad481d8193164104ce2c0841707a215fc74a84a9086e112c081891b032640ec2de8125a25e2afa07dc0bb174a030c2f585e3017612245d280fb024a2e9420d873c824b02ec2f185ed048e08f45ba8b67058e0ab449a40fb8176178c2f5857f0186122407d8bac8187178c2f5857f1d2a122c3f785490b02103c1e8853d0bb643dc48d409f81762e942f185eb0afe0f4c04f85ab0cba030c2448bb501f7264c25289908187198c2c0864f082e0f4421b80c323be40ec37786eb0e0e3cc4819812501f6136c099827716e62bc45c093c9240a2d52099c1030ada0e6c09984b7230a464a07dc0c30b02105c1e8843723be1bac79890332076064c08186570bc603ec1cd81330d92159c48d40fb824a03ec5c0827787562dca07dc4d10186160420b83d1086e477c81d81930dde037c01883d3007e09dc79380fa84ef010c11086f5173104960618581082e0f4421b91df0dd63cc481982a50dde1c1c81d81931e5a037c0188043017615fc2c182af055a049489e821f047608dc1108b8916be1bd49028bb909a22bea092c10307a6198c327840104661b7c13b812509b615b448d4277889600fc13b86f9009a3d7c0888af08df31bfc26880fb882e44fc2c083d10896040c2ed891b24ca159c07d427782a6160420b83d10896040c2ed86f90dfe134448d92650ace09da37fc57f0b062ba4570821f0476056457646f995e23f6408186570cc61c4a061c44b02060f4c02180bb0cae198c55f840107622ab4071823301861be40b58fd90dfe2a84389c4d10a06159c9f846ff82d6040c331864f024a136c2b693f08df3112c55186f915421bee0aa93168df3112c5518581082e0f441e985e30bd6134455c913f09ce262c25481ab091d030e0718417089600fc55280c3154606848d686fb0e0e1c4c37c40c3954a022411980e30802040c02180bb009a3c9c0b58f5f02120444550907702be2abc739824115562aa415681e3018641fc39a86fe8cbb0f4c20d865d01be038c3be844b151e2ab232ec58108360f4421b83d30cba1bbc37d91df0efa040c2258a8f0ae22ab440f80c50326246a40fc2a5055a2a6c555477d883602ec2f185eb0ef919762c0841b07a210dc1e980430176178c2f5865d032640ec58f877d89122adc18d88212346091c11e877d16ee0ab45b446f9a096043c550919b163919761e980bb0cba207c37c80850efa040c590c57112351be605d83d3103e19742c0841b07a210dc02180c30df23cb4051877d163f112c383841b0afe17047b5822104862abc5548035240a1bd45508b1d89a22ae248dc31b03c11df620d85e30bd617b42448ab710420c6c49a877d2345207e20d8a8e8cbb106c547865d054a2a6c5b082af16c9197615682b10cb91bd61ff920c8cbb106c2bf8e9116e516ae2bf85811686105c22583d1154e10dc018808501be028c37786eb1e62030c15285ab15362ccc1568e91166916ae3838043169610041078b4509a22b948258aff0b562cdc0af82350dc516ae1968b3305622cea107c4010e66010c331864f0a1e480c26d8b3722aa2cc4117921715fe0cb459d820f166509de32b86630a063f6407dd1151315027e1e983fd174a027c07d82768aeb198c2c0864f25ea0f4207dc5eb07a6178c05d849109122e942ed857f0b0226444c980fb08ae0f444bb841b087e2afc252c5a7132903ee5d285eb07a6178c05d849109120ff4072804301f612944c685ab0aea176c327853527b226622bac31b10420f3c8d18221086e207c2bf89931322128c3bf86e30aea2b8c0af8b1f132e13542d48b2e8aeb13442ba8b288b5725dc05c853722ba26622bac0fb007e10dc1e784a323461dfc11087290dc6485c0b38afd163e44248aa87ad1ce60bf418b8b19163a2c6c590826d200912962f583d30bc602ec24488210cc6193c8f5911322ba266426d898d0a6a15bc4c742778bd6178c05d849109120394021857f162e09dc9fa8aff1322264c41091130c922b94084815521c2106483b82210b5617045a5427781ca12442f585db0b02115c55383d1010a10fc05184190dea2d143b985590945027e2f583d30bc602ec2488489094a027c29a898c813f17ac1e985e301761244244898d094a1a8c29785330bd60f4c2f180bb092212242ed897708ae0f3c4ca89911332457448d8603013e176c3278e3b06ee15fc4c985e30bda15d42d3861304ee24d432e85c11d221df611e82c68cbb176c32789991c760ea45a544a58bd602241e985e30176124424483fd01ca15fc2c0865d086e10fc1e8807908361df48d787010ee612944c685371322264c4cc85a722ba02e455f477d82fe17b4332898d03023b7c4b146f78a6e263232ec5eb02fe0f4c2f180bb092212241fe80e50bda1994251877d1e6247648eb865d06ee0dcc4b18181131919765c583a9167513fe07280bb0bc617ac2bf8e950fde117424584a309fe1df49dd86f6863700fc331858100fa01ec033807502f20c6c1e841418bda17ac04e803f0cae198c332865d0bb615fc2c185810c9e014420787ef1ebe0f4422b84a9095611bc0a081e10296395c2688f628283)))) (q (q (ReplayFast.packedGroup 6 0x12da061cb1508022c2a055c0f50cae1994055856f12360ebc89140ab87520c6c07a804b0cae178c2f586630cca176c2bf85810c9e030c0f085710ad20ec41d78141090a103c3f783d10a0e136c22b8ef3234e02ac19041418bd617b42ed903101b2035422b829f206a008c09a8574818706b47e1409f9eea029c04f8ba501862b0433285db0c9e05041d78acf07522b4471d8323060605ce4ae816192a614d44a841418cc6193c2b784da818715fc268817115b6058406187ef15aa05cc2738add158615a48ea40c382c205c4268857f03563a5420780c3089615c489f93f1028106ae32b8663275e14248ea850282e7176c32793d915be134456d840d15a6160410583d103562b1418e857102e62b6218ecadb15be0ebc4ce8acf0d2e4f8a0d5ceb503562b72105c4d115b601ac20b83cf15b205cc5629113153e10fc4bc41738ab205cc561922f035e2b720b9c10f03461e220b0c58100f21972053c09f174a198c3278ac7014e058426a81730dfe136a0b9cba5013e2b1c0b080a708361cf459b8ae502be160420d83d1009600fc2f585db0b06090c598911708ae022c01781090256463438541618b02029c20d83d1009600fc2f585db0b0613445a281611686115c20480f3011600bc0848111025e04c457f8f03226e056c110823d048e2cc45998b35006a078c078845a82c3160405384d1168a106c1e884370afe112c2d58e63151e2a9c2e08b41166e2cd437c822100920ffc0b3851a814f012c0b0841701f2029c0b9930909a22d142bf85ab014e4f4c77e8b4b166e1a5c4e94173863a05840538b4b0cc6199432784db1f16445c1929128814f105c07c844b063a2cc4331864f14a2029c38984da814f112c5538b3501d20c745288b4b0afe16ac5a084010092160420b83d1086e03e4598822f007e13449dc8b45014e2c5c59b808702e61ec40518e7302b61bbc5998efd15fe1ccc0f1820b054a19ec5a3416196960c74598822f006a012c01f8b43081605842688b450a3e2cd48b88a8701e21bd4394921715fe044475f808b14a20cb459993df20091bd6078877f09a22d142ac84a7086e10fc8e28aa68a3f05845a1804b007e160c2c0851f01d62a9c045802f02220eb4899451f863a2cc49e98b3303c603dc0b084d1168a2d2c5a1840b045e00d4025803f0b06160428f8aa7011600bc084811115fe056c22d451f9666011c2688b4516962d0c2058b31045e00d437a8eff0f1a207c59b85590a3d207e5a58b31166600d437a81e3048a3a0c207918b16811bd62688b4502ce2cdc1228e83081e3bf41e7857f087e26020b0cb4b1686102c57286f5154e03ac40f8a9b02be058459b8f8b16892a6e18e8b3127a62ccc0f18047169608bc01a803f0dbe1c1454d9041162d2a6e9e98b3301ee012c2c1858101262dfc0178aff0212116a40fc6f5063a17b42ed917114a20a7449346f595ca012c01f85830b0203cc045802f0212207c0a9815f02aa058459b8aff168a10647c583d1166a45c437a85570a5613d45a3481f809616042c1803f011600bc0848ae516862d2c18e8b310cc6193c54d80f1166a4f4c59981e3163a0a942528b1f02561c0c397907f103e2d0258fc3ad222d12969e984a4963b4f4c02585810b0600fc045802f01e6195c332915101a60d042f185eb0afe06e40a5928c95372d2c18e8b31045e2d0c2058a9b009616042c1803f011600bc084907715c92a6e331864f009201145a08aff103f103c50d84da863b2d2c025803f0bd6176c2bf85830b020c745a1840b103e2cdc11a8a9b15ca4f242ba815f166a45c422b80f1011600bc084907711ca4f0446e4a87966e2d2c34b8a869537207c59b8b4b063a2d0c2f585db0b0613445a28697150e400c5538457087e2612543d17113b1207e5a5831d04824554870877d809600fc2f585db0b0210640bd83d1276a115a18ec04b007e198c2c0841701f20f4418e8241151202040bd931c863b15fc2d58b410802112c55380310b062cdc3be826b14c6080c73f8b3505fa2ccc074827116720c74572815f025a1c149e5477d966e08d42bf85ab168210040248581082e0f4421b844b154e029c2688ae52792057c59a851b81d21ec2053c581082e0f4421b844b154e198c2bf864f168a136c20681670d2e4ee458b8087014e1bbc3c5851f0a36155c2718b470fde11d45a0855109ce06e457f471389a22b942c083d1086e2a9c01f87130e121bc439580a9014e03a40068b3521263e2c59b471395ca012c2f685db0afe412c9028aff166e286c0b7911d1ce63bf449246ff8896105c54786f9154e2cd4074858107a210dc268924f15ca2cdc0af80a90dde1c1c09682fd226e445a37cc58304d64dec52846f5886e2d0c5a5840b0afe03c4253877f0e0e04a4825815302be2bfc0408b37143608ec77e89d08cbb0f442f585db020643da2d5c4711d2909de54389c0826709bc3a0409f974a027c099857f174a117474a82770b7a44bc5da84611759129632b8665068109de5d284170ae2040c107c45d096d06ae2b381aa826715fc22e8e950b022d042308b43168e105c22583d1154e10dc8ef86ef0e0e04cc2688b450e662a9c06f8031008602ec1078b4b151e4f1459a8b33055a089410486f503c62cdc8aa8b308267198c3278ae509b6412c2b08aff02de03ee27a852a813f2e9404f80fb1682) (q (ReplayFast.packedGroup 6 0x1340b78a1b031e02045798aed044201241fe81631e7508ee5d2800d09a22b84899809f02ae2e9400684d108962bd42ae80fd0aea10dc20c803f1f16063c560805103362bcc1fe831a82d3160c8a79003169904962f685db0b062d3c18a8a88818f486405140ab821a41da053c10d20b1003611d86630c9e2e94053841709b616041e880ab013e00fc32b8665079e106c0638245024a039c006851904723a0c0408169067514668978b7c848b15fc08284af16fa156c5a8400d974a00fc05384170b020f441e786d7018e027c11d8165015615fc0928031048a16ac2e0800d0a323cf2122c09f0156029c2c08ba5082e0f4411d83cf007e031c09280310dae059437f865d0a3e1b8c377800c818f0f3c331864f014e136c026801f00ce3ca41229155018d00361e7809f047605942c08ba5014e105c1e88437015600fc2bf8125001a028c3f78083227e053475f46d78cc6193c26d858304422d348a79155040244cc02681052639003601880a323be003456f8acb23162b5228fc3cf013e08ec0b28581174a029c20b83d1086e198c32784db015600fc2c1804b01f2049407386d704422d3498e820088370f3c04f823b02ca16045d280a7082e0f4421b86630c9e136c055803f0afe03b428d841b01f216ac37f851f0cba049436bd3b900621b8c36b86ef0146020c005800d010e0c8c58d907b15f9147e1e7857f174a029c20d85ab0dfe198c327841709b64ee428d809f01da08ec0b2858107a210dc05581250a3e012441c883d109616a45d6451f80621ec4371826b04de1bbc73f91cf1631106e331864f174a029c20b84db079e146c04f80ed047605942c083d1086e02ac20d85c1024a146428f467b8bb615fc9328b508b8315fc0218839107a2b7c2d388428a3f00c437187b10dde09ac13791df1cfe2b2228dc233045608c45af9155171114665d2857f0dfe103474a846f1775106e04f80ed059e0f3c11d81650b022e94053841707a210dc055914f22a6106c018851916de2b2c206929a8a33027c05580a70b022e9420b83d104760f3c20d803122a60b3c8a780ed02ca10dc28c8adf081a156c79d4519806215fc8ef82ad0dde1bac3718f310dfe421c819441b8bda178c16782c70afe2afc54f8aab055a24f449f85a712810f3e5d280a7079e195c33284d5067108ee7ba823a879f105c2bf823d0b8108ee331864f174a029c20b84db0b020f4421b80ab1572027c07385191e5a0f3c0188bb904761bfc8088b6b08364f2a28cc0a323be021c56d93b91651106e55c85ed0bb615fc57b851b062e45541508b8f16b609cc492423b814e02ac55c83cf0dfe2ee45d48049013e039c0188581174a105c1e884370cc6193c26d803f009e106c56d80f927724f4c5948b79010e08cc05186f50dde442411d931c8837039c018857f0b06477c37786eb1e6208ec10f82a5269a067c5cc423b844208ec28d91be879f2e942bf8e9508de2eda105c5e30bda15fc2c1823b043e39cc0828f82814f02ac5d285eb0bb615fc2c0845707a2106c10580a717722ae421f898112fe169c4c140a7813e082c5d285810bb602ac2f5845707a20fe489c8165014e14643c5871f01de0752053c09f02ca082c5d285810bb602ac2f5845707a2103c20d83f90aea44e42bf84e3225e2eb4053851f245e26040c983d71e8d082e5d285810bb602ac2f5845707a2103c20d83f900fa01ac2ba809f227200fc5d78ab7176a2e9c0b2803101ce0124105867b0dca138c27383cf161a2ecc8ce8f5e8cf708d41178b8522aa2d621e7c4e309ce2c345d981b9245d082e0898111079e2c9a055c09f174a00fc22580ab01ba03bc076831d16ee012c0458ebf0416112c22dd12f1769082e8708247025e3c0a055c6630c9e02ac26d413b832e082a055cf75174a112c04f80ab27ea444c8ac843727d60144027857f107e20ec41390111ece029c2d485a70fa102ae7ba9157027645545d2844b1eea027c89c912f01550c8e02693e681572e942259015013e00fc2c18581177202ac0b2804d0222116c017808b15bd04ee5d2844b1eea405404f9139007e15fc2c185810a3604ec897804d02222cbc017808b15be0c8c22d82a520062df495d913c8277455c89780ab813e2e942bf8b15015604ec27187ee8a0f065c8ec43cfa7de2c32063c09f01c215fc5d28417227e1fbc37f86f92282112c28380c7157e2ae45518ab51552156c273822f0dc9031e5d2844b0a0e027c0708581082e0f4421b803f0bc6160c8ef86ef0dc608845a683cf009e00bc0408105018d09162bf8ba5082e44fc3f786ff228216041e884370cc6193c26d844b013e00fc2c191550a0e19ec02580f9277200bc74180830442091437a871381da039c55646f58df21bd436f8f2d0146156c55c46ffa0022ea42068bac8df305940ab8b0e8deb3bfc36f87211e5a07340518aa3032a2a9233dc50722822b7c56d8ac9153e2b0c56a840d02ca156c11780e709ce1b9232ec049008e2d9a28fcbb5087e2afa28dc16502c62e1a283c03500622aa222dc043013e2e942bf819706460734152871b0e423cc480d845d1d2a0f3c77f803516b247645ab43cf84423b3c5a64323832e4a1c8bd431d81de45ca18dcac115e62bd4105c4611e8d06ae019803515cd02ae5978bb5162a49dc053cbb922ee2eb204fcba5014e02ac04f414188ea) (ReplayFast.packedGroup 6 0x17b42ed857f02f639cc574858f014e2b040258f23223a0904573826f1249029e5d2800d09a210640bd803f1ce62ba42c78aa100be2bac2ba84370bc617b42bf80bb23be0ab416386ef11021ccc040907f0482078c573405f974a00342688575083200fc2f585db00be115c0828a8f03562bec1078af3014e08d41148aed239a2ba2107c05f174a003426881ab1542176c2ba85eb08ae10dc04f857f1d2a16ac107845d1582066c81d40a7813e06ac5d2800d09a20c54576816300be2a84073803108322a3c57d80a70092100479d4315813e017c5d2800d09a206ac55080e7006210642ed85750bd6115c5478afb020a10dc01f8f8b031e2b04026804100a2477c5708af30dde055c82f41ab974a003420c84d100be2a3c04f86650c9e06ac07380e1157e2a7c7c593c9064a2abc5548305225106ae0d5809f02ba029c376420f814e2e9400684190bb613442ba85eb00be115c547857f1d2a286c2548277162906ae0538ba5001a13442ba805f0afe083c0d58315156a19ec74a4315841e06ac04f8ba5001a176c26885750bd6017c22b8437048e477c11dc00d174a15fc18a85ab04762c9218acad510262b7211dc57f0b5648445d5420f974a003420c85db09a215d42f5805f08ae2a3c21b809f157e091c8ef81cd965e2b7c9088bba8357012404f815d0066176c5d2800d09a215d42f5805f08ae041421b8419007e10040d586fb0dbe41dc382800b025a028c17e8aa320560134554818f240a2aba0d5c5db174a003426885750bd6017c22b8105083200fc11a822f045206ac55791cd155506ae5d2800d083213442ba8a8f086e027c8ef917504d6298c5a693d31591029e5d2800d0832176c26885750bd6017c22b8a8f013e071c01f857f039a012c2d593d31f164f245a680a724222dfc5dd8bab0802428a053cba5001a10642ed84d10aea17ac02f8457151e07349e98f8b27922d342bf85ab013e06ac0ae8557020a12dc23a8bbb16562af45d580e70802029a0e6c09f0356017c5d2800d09a215d421b823b1026083c0e68a9f158a091e07391b51fd6473a0e6cba50bb6003426885750bd6017c22b8419151e027c2e081ab02ba041421b803f01c20734026816f1ebe02040848221025241dc38486f123be2afc2008ab4847706ac2ab85db174a003426885750bd6017c22b8105086e10642f18add157a477c25b86ef091e1c1c50d904b1621083e0d58ba5001a10642ed84d10aea17ac02f8457151e041404f803f102646c40e68a9f15be2b54561840120f208d41148acf239a2b2a0e6c1ab0aae2e9400684190bb613442ba85eb00be115c0828437039a08ec107903a84773d3455141cd813e066c0cf8b088357155c2ed8ba5001a13442ba85eb00be115c08284370832027c5508af9096e117423a8ac12076066c0cb813b95c246c4571405f974a0034268809f0896017c09d855d15e904ee02f809f0aba027c5d2844b02760c740ae805f04764d2c2c19003001a10645ac8ad9164e010c5d98813151e28745da822f080202aa09dc09f02ba017c11d934b01fa2e94225800d0832134401f86630cca012c04593d31d7e0424091816f1436020432e8a1d0442091c09d907707fa10045da413b813e05745d2800d009600fc0458ebf021204a4385874d1f16160c801844b01de0c6c5ac83051709017e11d934b01fa160c8018ba5089600342688419013e00fc331866500be03bc18e8af516b22c9c025808b27a63e2c8da8ebf16d22e143858123060a05bc04082470e5a2ed202fc23b26962e94225800d09a215d421b809f038e04ec57a8ae303562b040cb83150e023cc43b9871b039a017c25184ff08c22bca18ac09f032e2e9400684d10afe141c80d908715e506ae2c19003174a0034268813b15ce112c57a823b269606ac2ba84370832027c01f86630cca012c04593d31f163afc5748aed0246011c111816314362bcc1fe907c827703f45d2800d013e00fc09d804b01163e2c75f81092306064c9d980d2827708ec9a580fd0b06400c5d2844b001a106404f803f0276063c18a841b0a3e2bf42c19003174a003426880fd007e10640c7823b269645142258b270cca193c19285e30bd615fc0b78a1b01021224123823916362c9459784611489147e08681972305106e04f815d174a003420c8acf158a2b645648ac3045a286c56a804907fa02aa18ac09f026e0c5209dc09f02ba0134028851f02760c560859183277a4efa09dcba5001a13442ba8437013e2c2c5618afd07fa04ea11dc0fd0b06400c5d2844b001a1064268809f007e178c2f586650c9e0c9c11d83151f16063c18e804d00a2122420d851f0dae2c2c5618b01160e1184183888c8daf027c0ae82452095147e04f831d15b22c340cd91c6883717ac2f180510912013404f815d174a0034268864f0cca0c9c2bf8a1d08362d645c68ad9161a0c1c0cd9037112a0f5c446441b8aba027a18ac09f062a157420d451987fa3bfa20dc09f047605742c19003174a0034268874b025a1c2c3a6844b170a46245ac43cf88023bfa18dcba508960c6c04f4315974a003411d809f02ba160c80184d10e9604b4385874d08960c5418dc05b01de0d145c24315974a003411d809f02ba160c80184d10e9604b4122c705239108ee5d2800d09a2160c80181ab01fa112c20c809f007e2bd42ae80ef0476))) (q (q (ReplayFast.packedGroup 6 0x6ac9fa845d15aa00340548adf0b0a17b4332857f03920cb41cf8acb15a20dcc1ed858f0eda25b439381f706f248520e4c0e1014e2b6c006805f01522b7c2c19003159216145678697139506ae22e80e115aa003402f80a915be161432b8663158606ac20e8adb0a12139c4d041ab81c22b0c00683b500be02a456f858500ba06ac56d84e707b21db43aa83c883570384006805f00b6037409d8acb07b6163c3b88735202504ee02780fa824b0384053812f08de2b7207dc18f2265030e238812e814f029c327800d078a012c889866309bd029e025803901163afc02f93d30152160c801805301ba199405380c31e1e035c1528375024a04bc0a48109001a15fc57e8b0116062c2c8b281e3076a41fc4b680fb0e6104be2bf858123e5049602f808b01ba030c06b82a5014e012c01c8ebf02124f4c05485832006016402d8b1516de2d7c1918afb024a04ac381872f23b9030e025803901163afc084805f0152160c801845d08ea11c4061412595f6160c8018b5f060e44c41cf8b9081f7003401b857f03c6161436981851505030e332805f27a6014c00680370bda15fc5b68b5d16562eac5dd81e3076a16142c783db15061db43698edf030a297a054c41f151d029e0538193032a40c423a8b2a814f017c045804b00723afc9e980dd014e035c22e847508e22db408480590272017c02e87150ec62eac09b800d076a0f641ed91151776107454740a78b06017c801808b009600e475f93d300b60a940548717014e1cd458d91dd163102a608480590271029e02f82a5011602c49e985832006016c38b87590e6a02a40538b5523ba2d92054cb6323ba2d4a053c3590739017e07687132786012c0778b7700be029c01c808b1d7e00341e286630c9e137c26b812f238a10dc5bd841d00b20174006856110262dd41da83c70a561d7c27193ec814f064c818809f88ea2dea02fc04b0072022c75f800d078a198c3279343160900365d2809f00be0034389844b0275003604f8ba5001a134405480a702ba017c2c180fb0186088409281c90dde1c1c096904b05fa08047ba8b4d22620cb458a4125844208cc11a822f024a2dc207dc0a9014e2e9400684d10aea10dc04f80fb048e2af44098ab481f7027c5d2800d09a202a40d587110bb615d42f58457014e10dc2bf823b01f6042c825819b0e12450c37884e323be1fbc55a40fb974a003420c80fb1756286c58840fb90262c2c8d88b248187027c5d2800d09a202a40d58575014e0574019843700920f4c36f840101f6091c0e486ef0e0e412c7ba8b2f177646c406141c9813e2e9400684d10aea10dc05385db0bd6115c07d824723be3dd40e640fb8afe16f455f40a98152155c04f8ba5001a106422581c902de157407d8bb283932e9422581c90e161d3438480a9013e029c0ae805f001a15745bb8b0d176601144098a1d04162e1411881cf0689082e04f80a702ba00cc5d284d5176a0c541e741cf85fa160c1818305171a4f545ac41c98152029c04f855d20962c320d5cba5001a029c04f8705236a02a42688575086e031c82581ab089607249fa855d16190726054809f0aba2c9a0d5c00d154a2a8c8d88abc8153027c053815d0066017c5d2800d09a215d421b80a908961c4c0e481cf03561c7438f80c7155a4f3c55a41ab813e2e94054844b00be1c4c0d541cf839202a45d2800d09a215d42bf8e95095209da0e4c09f174a02a4225805f0e26029c0ae81cf0392472404f8ba5001a134402f8713014e05742ba84370e0a031c0968aaf05fa0c1489b8aa88393027c5d2800d09a202a4225805f0e26029c0ae8575086e07220e7c09f174a003426880a90896017c38980a702ba15d421b924f03932afc8e480c79e5a1c1406340a980be2e9400684d10aea17ac2ed845702763dd40e780a9176a2df41058231171102a60e7805f0152083c11a823316e102a65d2857f081610040e48ba70e3e01440548e94841f04ec0538005013d073e2ed8f7502762e9400684d10aea17ac22b81cf062a44bc105c20b00920ff4107431580be00345d285e30bda15fc2c18221229e1df4164821e841f027c053815d01561bec59793f51629082e0068bad10262eea0e7cf7508b5072609d809f0357029c0ae81d48277017c04f80ef01da2dda054c7070bb62e9400684d10aea17ac22b809f014e057401f85e31026122c0458ebf021204a2053cba5001a1344053881315f1029e5d2800d09a215d421b809f00be2bac0768af3014e2bd41fe855d0152129c3b987230bb617ac22b81cf03aa055c57093f515c6066457840a980be2e9400684d115d615fc31885bd15f5029e04f805f174a00342688aeb01da15d421b858308962a840538afb249e2bb40b1813b03aa1c7479680a904d609bc9bd8ae682772e9400684d1013e112c550924f15da058c09d8ac1152a10642ab814115f104ee04f805f174a00342688aeb01da15d421b91df1e5a1c740e5819b032e04ec57c40a7974a0034268844b154200c404f804900be2bac0768575086e106401f85e30bda15fc119840103562bb40bd820b014e2ba407c84af0b1e0b1c56091df055a1bbc3758a330dc63cc40e4934c8357017c5d2800d09a22bac119844b154200c404f80ed0aea10dc0b191bf0dde477c8e78af91582484457140a780be2e9400684d115d6112c5508419007e) (ReplayFast.packedGroup 6 0x34240038b13162209ac093812304fa09ec092412784d60a34144812599fe339418081f282470aec8cf917f0b320ae2061c19502ae4522058c4cb09a619a2054c969014f14d44b3409f860a32b202ecfe112d901664b3805912d219e429a897280b3016402dc6cd12e901664b8867d129219ac33c896b12e625bc00cc5b30c2a17fc33f87e50fee423c81287a921e1004602f80111f862bfa008d1330022006400683c50cc617b42ed864f07420eac14d915509bd004600c817700b2004406e800d078a198c3278e61003a008c26f84d7026a10741a94059825e006400880590bb617ac00683c501ba451c0b886650b06193c04f813500b6400c1d2832080b300640088059013e0eac02dd15f159a03945bb4059a2aa006400880dd0bda008c1d083ab0fa5006602f86570cca049402f80110032029c58b810f024e198c332812301ba008c35680a9166a038c563813d1662007c05881411666078c00680c316820ed4059843700b2017402d907b264d02c602f800d078a23cc0584141883e08f47419132827b195c3329155067502c602f800d078a198c32789af09ae14d45a38561137502a6011800d078a17b43328583200602a405888f316720dcc09891aa824f017c008809f158e038c59a8583200600341e280a911e62c5c04f93bb0376241a053c01100be00341e2857f0b06029c5a181270c92027c0278051158e038c59a9003015223cc77e88d8824f00340898126814f017c07280f1158e129459a40198022037400c91e922ba00341e286630c9e029c08984de814f017c2bf8649013e01ac027805111ce2b1c77e80e3151e2cd200cc01100be00341e285db0b06193c09e8019013e2b1c0718b35200602a447980a7074e38ea00cc663002204f401186650246017c06e8e6122ba007c58b800d078a195c32784d7026200644e6814122aa3d120a0c0dd002202cc21b8e61021e017c02c805d00b600341e28b3102820a2c59a80e3158e030c5a083b5078e1d7c479823d1666078c83d4141883a037401c805f0bda1f4c054818f169628dc894413d80be195c3328125968603940788ac7166a4f4c1a040a7962e4eec0dd8a12813f00e42c185811f7d004605381cd013e004407480df159a017c59a80dd21c205c40f081b116f5004689980a701be017c00893d307562b1a008d133024a02a404f814126fe017c02c805d00b600340d583ab168a2ccc77e8b41076a139c1ee813d0ee2004410641aba266017c1d58afe8283195c33181ab0a11049605380e901d6017c5a1812516ed027e053809f01d6017c5a180e907622dda04fc1cd01ba107425b8141014e03a406f809f15990506092841d039a029c06f805f01ba2b1c0a0805f168d0736053805f038e07342b68561168d0736075805f0ade2d0a0e4c5eb0bb611620e3c00d078a39620d5c411227d04ee0b881e0814f029c097c00d024f0f149e640a7814e2adc0788aad00be0ec455340a780be2a9c0538a9f01c62ab4092c3ab2265029e02f8aa701ba2af40b881b10ace078202fc05d01ba003407380e100be029c8ad8a9f01524f4c55f8aab01862ad41da858f024a2a8c0938aa5021e065409783dd0e32450a097c0c3156a139c55e8ab908ea15849534127a4222af2092c0e7014e017c8ad80a9157e038454f93d31556030c55a858f024e012c5bf8124824f00342bf803d11ae1614554412581ce029c552805f01c22a7c8ad8125050a029c073805f01c22a7c9e98aab155200348ad80a9157e16140618ab50b1e15fc5598199141e06e455e4125954a4f4c55580a9157e17b43328ab106e60494559857f06b206644b688fb0b1e033c0978ab4824b4f4c55580a9157e012c2bf8ab306b2066440b896d11f63afc2c7814b26fe2ad2053c05f01de016400685ed0cca15fc2c1864f0072400c053831d278e2d64025808b27a62e3475f8b69021204942c28bb5035607245938373038e0c8c09d832715ea2e54385830706b206643a6812713e2465c0dc8b8520e6157a0e4c58320062d648898af522de09ac90441c7814e017c252831c835703bc053858300be400c5ac831d27a62da40f1804b0072022c75f8109278e016402d80dd0e4a1cac384813b20f62c3209dcb8d007206aa092c0ef0b06017c80180a716b20c749e98b6903c6012c01c808b1d7e04249e38b8d00b20494392872b0e1204ec58681ab86462bd4183812a8277016402d80dd20f504960f1805b03ea09ac88140fb8e4e1d1c1a240a78b06017c80180e1001a02a40538adf159216140928ad5035603ec56d81c9009e2b4c0e393f5065a2b14567813b03321a5c53e8a1107ae053c53f41c795a62b6c56a81c7001a195c3318ac30a12139c3b2819d1582281488981ba8393038405380fb024a2b54006805f01522b7c2c1900315921614565858f075a04ee56d8adf0afe2b3c34b8a8a81f70384053812515aa003402f80a915be160c8018ac90b0a00e406e857f083a072409d8acb0b1e236407d41c9883a003407080a7024a2b541da805f01522b7c2c190031592161401c805d01ba01340b7808104722b2c2c781c90ece0f220e4c1e300b608320d5c00d01c2029c0928ad5076a017c0548adf0b06400c56485850072017406e845d035601340e4841d02de02041e482390ebe2b2c3b583da839300e4053858300be400c0708ac9024a)) (q (ReplayFast.packedGroup 6 0xe1487d4285872e0c520f0c1e10d5a1adc36841e1807600e401f84d903c200ec01f84d90a1e0c7414288b9203e22c218ec53710510a16142828d8a6e2332142c053050a22d444b887511b617fc2bb828c8637096c8b1431584a64e1a142c05305090ade1be8638850b0adc0a18883050a27643108e0f0fc619fc4518e371fb621849d18ebb11850ade336867511310a5644f90e510d10a360a188830c421a8401c803f21ca183c4518253072e1ef43a987a708461162142c143110600f47078e4711464de444b427d9cb638dc1cc86bc84f7053c19b42478fee1e7c9964239807200fc434887508a61244996420f8c2a18d20fac8c7114e3b9443141f38a6a223a0e7c0450df5050e0a181cf10a1050e4148537028507ae47085b311d1073e36781ce8287073c01d8039007e050c0f588b88287073c0a181f31161050e0e7803b007200fc0f5866f0aee050c33f82770a1e14840fa87d521e622d20fac8ab02861a8471b876f115a12f42758f110dce04dc45982e71fc9073e0a1803b007e01c403981cf041e08e433f827b04fa16942e181f5273a22a426c806f00e6091a13ec1cf04f6083c11c81430cfe417445985a903ea3c4213dc27d04f6050c11c820f042a233213ec27b119107d6337803b007e1fd43c081f484f7083c11c81430a6609dc287901f11a509de01d803f09b1091e775852a8477098478682f31dd6087434987b70ca1085630086150b66085211cc1cf138222e411c853911dd08e633c81cc841f237c467820f039e050c45888db0c2a17ec10ac49d21b618ca107c5a511be236c2d6905d11ad073e0a186b7039e1b42106c61f2141082e46685b3119507de1bf908e83eb1a6428784d883e700ec01c803f03d713640f0c56b08a50736037803b007e01cc0e641cf80de00ec01c803f00e619e426c84df08a612fc8284143828621620e6c4d92156137a06dc0db08b106ae2bb8f34831f15449344143831e155c0a186ad2749063e366882e82871b2c42841418342337209ecd59060e35ea093c66709bd0496326865909bd048e68c8c2919b1036e21584b68197034482287b6816b09cc4324057810a037c81c934c80ab15dc76587371ead014e175834b26e1002633e82eb2581001e02380431a1233a460b800900ae01545e98053016a39fc77d8ce51a26032c677826f10ee21c400385851a1a112468240cb81ee4b1a05ac043182e342405a8d0d01f204f205ac05300aa2f4c0238ce91a1239fc77d8ce51a26001c46e88b70b0a04949988d0480a701545e98009008e33a4684860f1df6344c0298411024a343400388b680a700243078043182e34249988d05016a343407c8052816b34240238ce900123bec689860f00aa2f4c003843d116d015602b80090086305c0238ce91a1245442388d0d016a183c14a8ce51df6344c003805511b902d602191a7182d015e0218c1700ae2f4c07980b480af015c1358043182e011c67482bb19de09bc06540b580ae09ac0219027182d015e06d80090086305c02b8bd301e6022c14b81230169015e0218c17008e33a415d8cef054a000c02b8740824b10442078d0d087a341206dc04719d2010c60b82bb19de0a94001805719fe036c092874117a504960238ce90086305c15d8cef01b64714091c04719d2087493480090092183c43e859510e5036e0238ce904d609b4065ce7f19c901562c28d050083103c99840098086305c0238ce91a122c4c588800900f2010415f82c1019601542fa4041801201dc0238ce91a12036c0f580410b36087a06dcd010086305c00480f91a1a01dc03c804719d234245898b11233e4e9c10f85971d0241c46898097077e001c44280db07de23b41cb8ee5114901060218c17001203dc6778d0101f234340798bd300ee011c6748d09162217a42f981eb0b7e087c2cb8d13000e2214476839723de229473a8877220a09bc67240098086305c0238ce91a1201045898b110012048c238848108f6467c68687d903d60494093859707da344c0a08007028622143ff88c51f52020434382b7114a43fc0c38177037d050e6848043182e2c4c0238ce90012048c0938b1109021f648cf81eb0282443c1f4859b024a025402088010102292c0a14007800e18c46774141808e33a410a81279a12011c67480091626010c60b81231622467c0f584810fb211c46868049043e08e411e910f19de344c31888e50b2a23b2092c07f07c6087a091c0d7004e009404a80971d024a3c1f840098086305c0238ce91a122c4c58882bf05760b04909919f19de17d406a91951a26002468483bf084622fc02a8123244238c2091c043008e01241f292af11ca23b430e877880ab465482e8f5a8013010c60b804719d23424004805516262c443188d0d082211c425984b7086e155c2b58d1102460afc16085f51cf6110c27184051a09048e238812501ae166421780950be9001e0218c17008e33a46848b13162203dc11c82bb05ca001c0918e79008e33a411c8043182e03dc15d82e516222c4c6848007024609f467f8095024e339402085990b360ae48f79199075a33e419d83010ffa292a003c04719d2010c60b82bb047203dc1728007075a33e209ec41100a711c42594007851e2f4c0218c1704d6000c0298057000e1ca437780a0824f09ec1448122824b03e42088471230e0fc2003c04719d2) (ReplayFast.packedGroup 6 0x166c004848e8447053c719821d0c523f941f58651019a4baa00ac047002a088a37ac1d903ae0202376c2d124a51bae2cb83c28dbf19d436f46e785f6166a372c7cf1d823da236fc03500660dec97c46d781da030a004c0091e451b4e0048e488d7f00248ed467b8012393a335c0091f1d198e004931c8cbb002498646518012292a256c0090959192600491f685df0024177461d80123e5a301c009201d18060048f608bab002478545d380123d4a2e1c0091ebd17060048e648b5700243d645a380121f9a2cdc0091da916660048ec48b2f00247704435801239aa017c009005d0206004808086eb10d42208374886b2fc421d8bee8137026c21a45958cc64c6c006458f8d524b12080c009020115d616590548adb1afc9be45678c5a189410f413982b204e2085cfd9097e042a2b0c60324650f7602483dc852b05e414a40c781ce031a061c10f0185157e21f93e48a3f1a7c3cb45198bee49c2283c66f21ad110e2f88442807f012401f414b8a92052a27fc6ab1f4113ae0b591d489d3160c9ca44d58c42175200dc155003509de07c82768447088c8ee44c58d1e47ba259c4c5260912be2629390894b037c9a644a38cfa3e92240c67d1f3911ee33e90e2864319f419043278cfa0c9a003c045000d119616e82110585118633e8f6e8897095c92244498bce4c2a221c5e11ef1107e337873a883719bc86c440f8d464a5a202c66f21590f9633f922687c700dc8dc412b84ae3c62085c1a90ba5006e085812a800710f490586ef0146000c007801a87bb03bc28c43db86fe257a1ecc6d90ea20ba484e85cb06bd0f3e3168fc887933a2405843c7a16a38fc85443ab8bb2177c24443a582aa1c321d0c04b009a067c0ce8c16873f15646d1439d89523c7c243921b20c90d161408293064b120c23e85f4864719f4192431d8a823a82184c00914963b5a153c2eb054d0aa681489ac854f1a543fc403f880200fa14aceed0a550a36070851e84f3277c4c28537136909de23880d484eb4874059828f0121086634a85030a12053c2aa420b87ae13a20f9c3371f9a0cea0a5c0090c5e1a441f685a3267a4b2c10c8ed51ec2052c28641d1883a41b20a1c4030816389205ac03300622f12039c5f70d06144c99d40718d06144c879406f8c2e1e7c3bd849503a101b61bc825105d207c433b86030fd61fa43f187a90e721d1472d858b04ea09e4184830b06ca101c118815f0155014e013802b032100fe01a8ff0807b127424a8a58807704641a0403984c20b1200dc037087a100c7bd400980a6002200bc0bd072a314a004c06d00e609dc05a86cd096e00fc01c80170012114c45a400980da01cc13b80b50d9a12dc00b8039007e002422988b8801302d4366803b003616cc0368073001201bc03888e111a214d4105403b801217dc2fc88e08037006c05a86cd002e07cc004803b117622bc99b87c10db2391c8f38294807701b40398277016a1b3425b831c803701b40398277016a1b3425b8017007200fc22988a8802f02d413b8009002e230436685391179005e00b81430012221c05a86cd0a7221fa00bc01700120a344744017802e00244284017892a17ec036807304ee10dc25981f3007600f401f869f0cea005c357801b088237241838cb4803700ec01c803d17920c1c5f44017892a17ec311842500da01cc13b8437096602d400b814301ae006c03887eb0fc61dec3cf86370c661694154846515ae0f4c9738799054e087c61c42a9892a17ec15782a917264b9a18ec039007e114a13bc277016b02d442c431b8bf24b2213bc06f00e64614366852b04ed0c560cf81a719a508e61828d5683e702d444e86cd112200240f9889a83eb1a3c7a541cd8bee1e52004c6cb0d9e002435881cc801302d447188f10cde23ac2d985f70286222430c807100e6171c01d8009113a07d443d8323059e0eb431a87c30ed2162404fc09f1c020c1c65241f5828601b401e807104d60b440f882e51b69078633e90c880ab180c02a40b5909207840fa8387016a183418d40b5847207840fa838700e201cc2e3867f00a60c74310814300da0b944208837007200f433785f70b6636d486a8bf31bd60c0405a423990820784167832303ea0e1c03880730b8e014c18e814305a221bc43285770bee16cc7218fef049a05fc18a839b10be439c435886d0b9a1f7c21387bf04710c562d9866f0cfe00f401f92290e9e0c046e341f580e201cc0f085c70cfe014c18e803b007a21040fa82cf05a20c8c437886710ca19bc2d9839706a6489c1808303192507d60f0805303ea0e3c41b807100e6171c33f831d0c4200ec33785f70b66427c31a90d5072e1f0c4458769013e16220fac31d028601b403882e503ea21bc9b3886683eb01c403985c7063a07d44508893072e3e220fac03d0b66427c6da839703e2222a0f5cf1d0ff64d920f0c1e111d20c740a1806d00e207ac16782e511de23840f0909f072e439445341eb83c223a418e81eb05a221e49368385114e0d1447741eb83c223a418e862111de19fc0f587bf1c6e44347ed83971d7607d20f5c31503c223a418e862103d618d218ac1e111d217ec2fe88bb10f249b418a8345114d0dd621f8df086a70ba481743458cfe0ddc18e81e1205e0ba41c5889a86470e3c936431d828601bc036807100e6202204fc301013d0c5601c803d04b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5e44c87ac8247048c3cb8c1b034e330a250c0f1094122464488c82910f10044438c7c8ddf1bbc43c489b9382280c34189c10836282244cc195033a350a286d1850d1a41c428647ad8f2e1eb40cf8c0c90ff057443f480982ae4b940e5450d9d2a1432146c55d051910064048d9f19b6320c2008da4912f22443e0c7c11aca207e0e98d20901318c440446ef81e2207a371d1850a55003e01b86e30dde11048de800f1ef5202640483fd1b4103ae24880eb110d1d1e3a382030b07160c334489593fe12745044893845636ea448cc7d0c62321a442c491101218c44434877992a18c465247c19ad618c46c143499d0a320c6af830506911cde1df83ee8e1339dc0e78cda8de308b411a8d648dcf1cdc6ae45b7860a1ccc67d819d238d08be1828cd0827b04f418183051ab503960728ca5045e322a072c22d046a324a05ac0e5016a30046328bc518fe221464340e581ca03bc600440b8922037c2db904b0e121bc4373840b17ba478461346e7986247845f345b78922037c3e08c0e868f08d41a344a1894203bc0af8d788b631b9c0afc877138105560af815d02aa3352050c5bb0b6e16c4545401b99062f8400d80a119b5000e0b18002911f1e5c3d6819f033a3032445cc7707ba31d2010c4df0e320084040440b881608d40e748899112039c0778bf091132f6c0758d728b37166c72e40df9112222c06f488d893a12644fd488b81d603945de40df97c2037c615488981ce03bc0708bbe910f35cc6bc8cd30816073a3e0c04300662f3466f8cd523c2057c3e04885a3c2102c0228159046a3cf2441c55d197d22060cd8c44803700cc6138c2b181e30c40af8045003608d42058fa290ff058c0ab8c6890fb15746fa487b809603cc0404879a03a406462148778b5a2a12373c6e70b6629923f7c58f0fdd21d60ae9341039520f62ad8df2905f20f44178bfe881b35e464f840d17e521ce6bc8c9f188e0a3469747678f2e1d9a438c4210a5521be2fc866d1d71036e06d84b88bbb17742f7845690db382c339902090d7328c5fa8c49014233d2434c62925250d260af90830691219e6418c77033232ba432c2631eca0b1a39fca290e7e28aa40fc0e3185509be40f8bd504de339a431c58f0bc61b22197ccbf17f6343c70f819d08190c3633e8595009e07942cb832f061921862ae855b1c59217e0768c71192632dc65c815704560f8a42cc043182901865f380e900c1214695f871a80c3359466f8be7045609bc03081ce880310040e748498f0e0fbc1e084de90873ef406b40a1810a0282420c19b1a2503060608f31276d05960ab816518dd20f60cd819f18d520de0cd819f1a0510360ae93411ea90d1e2068346905f0674602482981fe12e240fcbd527a2333a40bc68f05d60ce2096c15f210a04b2404cc87039e337a400c53513711ffe1d1833a8f831f0437747bb8a56138c3dd8ffb20951ff620984f702de14aa32ac6610caa0cea3fdc5570d521fbe35386d0887b0ed421e47e785d602c2114c7e7045208cc1128dda84531f9c6e982291bcd1f9e1138235046237623e8c303060e36da05fc1cb1e6602fa3e0c23525311ec67dc802e8dcf276424e849914cd13fe7ae84ff21fa1b9a3d6ccc91a32066c60f47978f2e06940cc81a3181d1e5e0918197032a304a0a0c7950282065460b47959a3e050461743e1810e021460d40a187c202823c6c07703e51c9e12987268f170f340174789a7c626d23bec939127614cc499477990360df442a47738b5a42ca3b8c53712fd0ade12882b680db391c3f587a91fba27042d988d500d9147e21486170a3d1dbe303938889bb12fc29184dc8013012c0044713882e41b228ec40d046a1a5c28e47038ca6199c26b43418bd6178c24442c980460524069416d8126026416440f78e2648ba01dcf0d05e60984347862d06720d0416282cd007605b407b87031e491db634f8fb28283065c0a0476b80f64c1a3b3cc1d1a2a066c662472d8aee0ba4352868924ba1cb23b2c62f269d1d8e6cc844117c11d7e6988c79060a34923adc07d026a1c623acd37303211d56482875392d206044d6474f8e9e1d4c3aa8305087e32f23aac43f1c0d1d4e21f8dce8e9f2f2c5fb830517d51d36026804f066d1d2e027823d01011d1e0f482028e83186430b861314611cfe51a8495145d124e24e8493132916164df897d092a263a139c2730b0a248a39ec49912991cee03c807f05c91ce601e8a5b14b900f601e8a550932294a39bcd970b0a363a399ccb3060a3812398cdbd1bf60c14653472f9cfe0c8a396c5a71fb913963418e9f0f023f3c2c884e50d310dbe17d818706dd1cae33787690f02162434d81ef06860c82394ccab060a3702393c6191d9508ee3148261043a3c3411d923f01260b32392c07d1f4d085e77a85f30b36085c3db472385d206aa12fc21d04bd1c6698f84da88df11bc2a7471784de4582000c26d01c608ac15782d900021cfa2c9c0e70185074e08685928273074c79781388e270a9c88443d986f60f62385c6151d761c1e91587f68e0746149598150887b474421e875a87d30bac190425f8c4e405c1f480d1059a098c12f8651005e05247f247019252256c82389708dff059c8c746fb897e086a37cc237251519ae1c78ed287db0ea4769421b9fc23b4411e821b07da1a4c31392930cd6140c989814d02de) (q (ReplayFast.packedGroup 6 0xa0414985f525fa026c08f873fa0ae114a2d8c2cb254e16c446b8053087b231c20c83d087c300542b183a707460ea41c582cb254e143c0b787fd236207a4438852b0f3216c41fc841911ae15441ba8193037204ac0eac15f01d60f8421e81d51a9e08b465f41d583aa1cfc1578732887b308c1168c0a87c32f9c6d283e10879057e38d88771116057a44dc1751e5507363ca86e71b5500561c78014802f49a495c401586ee1b34165838b07520e8c1c290710b8a073414b82830522237c953801709a205d409a91090a5600a40df807f082640c4095812307ba087c45980150837227c482401785964a9c354812f11c206fc8489071024606fc2e2850f002e0f141ee889b0836227c7a84017825606fc83881250d920f742f38451002e38ba470c2cb02de14ac3718419024a210c36481c10bce451c0a848df8d52023481f818d0322044c08c812f257218b47de844f0249073636690710b8a0e141d4838b0596237c268817527d204d4738910908a6008c0df80d502560f7409181cd1b55237e36683a707460e2c470865911bd2386366838b07460e9c47087190a5601ec0b788e38d1e41c47de81f291c3193446fc6c90bb217a414e832903d20cda46ec08d2365236e82b84508e6f1aa493787990e6e3a0246cc4c903c1235e307845686eb114c1ba8985130225e44bf850712ed16d666f85b51e9a321a46ac24b058a079c10148d38bee234a432c57f00ee08f406a80d90c522192469c66f214e43ca468c42124d5233e128837d0a3d230e4618798919736bc6f08305192d23264648a3f093a2932464c8cb1191233696880d89197127429b8a48919328fc51d85351479231e093833a918713c483847338e66371a39cc2fb005d16c62ef9290807b49a444a401794e600f42d881d50e721cfc00b92c914f612745344891912235e46b2885f1b1a30c418380008dd71bac017487582ba21d245bc55d1e8d1f0637887c09143374465f8e091bee230c6a7487782be1c6c2d985ad0a6a2a0a439ce8501ca08c4115822d1a45001664787c1000a21da3e0c7c111211c26384855d10e5222e29a853914d521de45b887582c621da384cd790472222a0f4c16f0a5601fc194820103d242da21ec7090c6236845f3843d1b391c266b88d6f087a2f6a379ce1f0556377a09ec13d18f631fc1808c80800734843848bd9000634ca116cef91d2646d2096c8a10de632a41828dbe8143470c8d48193014238246e88cbf045a04b2050c0a110ea320c0968d7e916338246e88305197d08e663e82391ad521d662e80e110ea32f2450c6f306060c04648488b82be126452185b3148d216604f8dc28e372a4c54c8a8c8e2f1c5c16889230b66286238bca230b66289a20dc6e713ea27dc340841a80db12c403688b081570574055470f8cea4df2379cdb919460c1c6fe458382ae0f8a1a4c2010de6160a137c56b0ae903ae1a480ea828716bc0a18e2907f6389a087c15702c633ea005c71b0e3a1c3c796826f2286002c08780a317b10126024885882b313c41658e6c806b22a401a871d0e423cb438288a102b2222c5e48717192123166418d7f1abe346c461c23103a50566118822b191505560aa8c6502b231fa460c8c10332065467648c19a52067466248bf911a27f2449cd6d19a6309463e81a71e9916de02480451a0d0f760dd81230dcd075652084991471018603088bf069200d4460832f03aa08c4449432f997e0cbc70483051ba107561ee87210aba07521eec55d07ba290465c85b71b9523062068def033a33c2210c4210b8e480403d83b4881731740cf8e1c839b227c0e642739afa35ec6c18d5904e62f7205ac40b016922fe454815702c633ac3188cfa911315fc923434981da2222075c88901e203a45f0406181d63a1444880610c622f846bf8cdb01d20d242dc81ce917b02d464148bb8e0a031c8258bd4881b10346f38db5060a327a01ac033006a00c45e3441b916617dc20d886d142d01866b28d831af2321c1828060917316f474280eb080203a42508be080db16f437388b3113e28344fc89e700da27ca44fc55d1c5d2106063871c8ecf35540ca8d12828305043b388410c62227a06dc41d01b50fce243841307e522c601e86e71b49217e6cb86311b2103ae74288911ae603ac5ed45b5986216d466f482f90be327a373c8b1142216b450743b588263a6a00acd211ad230c43738d6519be36746d0810f01120ac40f18035076a00521d2c3a5105d20de687819d1c3d16d60d38d9682870ff40a143a5906e0e922d7c5b50b7216bc54543a5983231641d28c54916722cc50448b783961c7c780920b0086301a45ac55d1e75225e6d28e85112d22ce5098535140d223e8b6854d22a1048e4478122916316cc50a41278ca6049a371c41d01fe1b8c25b48af860e21d2456cc771e9a332a0e6c9c113fa27e44f48a01039a2822455c5e126d51bc62de86f10142360a454c15702c633d244ac68f03e500f601e873f111a22544e089fd039a2802453c73b0ed614aa245c6ef0b7a122a420c841184522960d18d1691473be438e8705209646d466748a1a36a412c665484381e6022c421489f9a9a0654686489d81e6022c91180d6910b334c3188cde8917122c44847099a9218c46a3448b9cee3a14442870887e718ac245848708620fca43cc0ed01de37da3d6c0ed10f1) (ReplayFast.packedGroup 6 0xed4371848881230b2c2ba80b3086602442448297051e4cac1da4003800a153436286a9000610ac30788d708b210740ac93e908ea133c2958f7f025e04ac8dd807b02f607ca001c6cb000a153436282890d52000c26981750a5601fc12d81250746080212dc175076a21c42ba82cb074e0b6c221825b01a6008c09a92070fce44bc15c8b4b17420664597425b861a0eac08b82a084030ecc1c585d31135000e365850f000605ec1d183ad10e20ed414c8799012e07bc1f085b104f1000e002854d04b604bc2ba86cb0d8a0a2417d816f0ffa104c0a8811d10e214ac95181e10ca6133c014807f07f20ae41008339043e0b6c07580971142111c4648733033234cc697823100050bee002862b0a9a096c72a812f0d960a24354831907660ae416782db024611f423f930f063e10843cc809709421864309893e84b73b0c0c6825b1fa23e3417d86530cce049c3ad83d0863304bc2ba86cb000a153414486a907160e9c1c2818d063211fc1a288d10f320ae445c8097065e23243998341833206746674319800a15341c2818d05120c4e365830f82460ae2186c81306810ae648189050a6a243a144d10f02e715bc14a412585320c4c08b401ba362161c2e140058036158c00282cb254e1b14354812509a6132c26881750a5601fc0b9828905720ecc27584c485730c6418780b10bb617b414d4289826a0d24011829920b60fd20b9c01b0ac6154400d8563000a0b6c1d683b1024a05d4295807f00d610841da879909960b2c0b98289112a0a2e2c393b103c10a2609a910900464e7a0b9c1750a5601fc21083b50f320a2a092c01b0ac600140b982891f020492144c1730036158c16586c705120a541d7906309d606c403f8fc911290a2614081730036158c210800505964a9c363850f076605ec29583f90832004c1868551024e3f443638289057206ea186c6a9111e022c44e82570fa60c3419442b98766459c0dc8fc9012e0cb415c80ad23c6416c0f783e10f1216c646986830d02268a1f0c9bb139a0b8629a89ae8573047c3be86f31bed0a2603f808d11ba0fd40c8871920b600a433e820082e704bc00d8563000a459c16592a70d8e1aa41d682db05c20ae4144860f063e047c096817285c3006c2b1800522ce0b6c17083ad07620b3c21086c507c239542d88f811efe1ff4373c1bb0aa116c628787410a0e06ec09182908a0f0b2c026816f010210640938e7d03d2025c250c4a10bee18d43e187690f02141c337867712b5141e2c4809f12a6256c728894e894325548d58858888f321c3788d65103e360a1f0d1b107c23e047bf91ed109110f613f828f0be90f8617082db051746c444a401b800a006c269938f099605d40bc850f07c21b3416593e910e214ac03f8f810516106e1d7803c85170a2c20d81bf098a233220dc4c51ce10a2e14581bb039a050437388b3113e27045058a030a0e2802189c5db0bda0a7a08bc175022e0c4c05843e18036132c0ba81790a1e0ec436682cb27d221c42958f8105b61f3406c828b077f0f7409181cd113e282c5048a031402141c4e0428b851639c2149ce891cd10a2e0e18f99031905e69b69108824b418c995852a80371b3416592a7000a006c0928f811efe14ac424878707de01ec33e8027005a0efc10083f50531049600d8005024a05ec0bc83b2824b1b3400d80050a561064092828b07c210f2009c45301d6025c08f8da517f632fc7148e2702ba004c220870c85171b342958419024a049c00d82cb254e001421e844705160a541d78e7d038a1b240f491fe85170b2c2958419024a111c2e2812f051606f40e681410dce106a145c52b00fe0a4c0e0828a887b02d4364401ba0e21b3400d852b00f605ec0b782db1129006e36682cb075a106409381250b8a006c1d892a7087a0a3c470833a803741c41d882cf0d9a0b2c953812f000a09ac2e284a1078a1064267852b02f605bc2d8801b012645fc78d80d68b631aa4046827f207e113c361862d02424ae40c5401b81be025c00d889f138226ec4de861324bd1286092843d088f02341fa85e70d9110f6229811f012e38ba209c6a902a21a3c08d43f5a3c602ca1f0c12f0d52471442191510d8604942238fc6852747fc2df42919212241c48088ff0a0e2432145c1510052130c0f08200816b1764971401b917a02d46c3886b0606006a030c6710f961d2200ac5b30b5a29b2002c6a9002a158c36282cb254e001426984d102ea14ac03f838b026a008c08b85db0bd6114405983a70ba5001600a856305961b1c354812f00c20a2c14b8283052202440598437089e10841f08293071e0a042b1855103260b2c953838b07520e8c00283f5112e21e4451882e800b0a042a8819305964a9c0dc800507eb21dc89640058286228425087090f8221cc43a88b7093200121f0cf810e6d0a4e09780150d8e1aa403082830ac60b2c14b80910166113c8d881270d8a1ffa0aac87f02a901861c7806082bf1aa493a411f8b0a124c24c8976812f45348964061802a158c2a880150ac6018436286c707520e8c1d383e1023e06ec7c086c51efe46044634061802a158c2a880150ac61b1436383a907460e9c1f0811f03760a042e282cb254e0e2c04b8f1b04ae0ca496c860f02be0182140c41307e9025e16592a701ae009c04b88d70879047e1c282cb025e4a9c35480530b62))) (q (q (ReplayFast.packedGroup 6 0xc35486c500fa47a40c68117027a0bcc09c413d9e9e0634165807f025e04f40bd83b305ca184427f413d80fe0b2c29586bf0832049c1b68f5d088504e6097873e822f023c03e818d23521b141d18ff280fb01f400186cd059601fc0478173022e05ec1d982e502de004c365828f085604e423f830e827318ac24482bb066d01f63668421074e045c0bd816f00ce01f436280130d9a01fc16586cb0c56000c354813908f2204c23f828f027a3e4c22788c6827b114c22b9075099e132482b83b9236e442c04e81ed217600ba09cc3a7022e05ec0b78013011e05cc36686cb0c56000c3cc828f085612248d380971172035415c41178d9a14ac20c82cb00fe1afc00986cb0c56000c147842b254a114a08ac30d091207cc0584091a4d218ac35483f30fb2034c2ef802727324bbc048410f9fe6063206ac3411a8a065468140a18142364466d81a31a350286442809f0c62217c0d18d20813f35b40d18d14811f443c00940258856182c22b401b885e0272009c0030026469c01284cb011e05e400d91eb011a044c0e1818a803700940ba84d309960a4c01284cb011e05e40018013234e027c00d850f0b7a1b340dd83be813f15bc0e28294811f00940ba84d10006004c00d86a90ac61b1416580b9063e0f22012c6cd004901b635485d90bce1b0c46d40258026000c16580b9003600947308027239610bc01191e900fe469c2878fdf0f3201b40b9924b039a1e5c148406d8382418c20c8f1308a100962b1801300060b2c05c86a900361b1c8f4855100da3b4c730808f06e2064c01391cb004a01fc8d3850f025e113c21081ff024e1e641938097013e06ec1f080a101aa0eb444887ad021e04940ac85b1115e220a087ce15189e32b41468d3c81ab01fc1d982cf0a0d028630986171325027e00980030ac60b2c05c8e610d521b1c047812f089e049c36283af09d60cea036c2cb1cc2023c05c842f004a47a403f91a7075206ec0b7852b08323af40ff8451024e182c1c983a30645006e2b5912a802f134405084528027006c00b801b05964a9c2298013078a003446c401b802601b4265801b0ac64db200dc0130696006a007c157001d006e036801309964db4001806d0036027c1d988a70c5a1b2c0ba852b00d6004c265867d0d521b1406a83210cca057c1458e8a81ab298c08b409f80da132c009936d0596004c36284eb1d15006e009806d09964db4009867d00da05d418b83110a5601ac09884cb0d521b14334801b226501b636680131fae01b400983a300fe1a3c36492ed05d609fc191406d80263f5c362801300060e8c03f82cb0cfa3a2c0b780210cce1cbc976404987523f5a009c6cd002613440508453013e05cc26584d302ea04d408a8e69004644247388003059621c406a8551021e01241d686cb24d2050491e806c821f0e8c024c0132212132c2698175026a0454734887109a20284229809f00460b2c06a81731ce215440e680df0212048c1ee8049021e227c68781391c1102862b593e8813f004c0ba91091ce2027c050856f037d028604f8013221205d473881bf002605d403f809f0996134c09a81151cd2442420d409f84de004c26584d302ea04d408a8e690d52158c36288711136047c04b8bb48027000c00986cd05964a9c0ea809f014208040f4813d02de14ac934873b076507a6366817b0a560a042df413d827a01fc7ef413d83d2063416592a700fe143c10290710522025c3b3813c83d33bbc45383b28143027c3668550813f1b3416592a70026028400180130d9a07540c9820105964a9c03f843708a60d2420c878702aa07a49008205012e04f4197829701de027c0e58bed1082324a09ecda5027a0a5a100c6cd05964a9c0098201014305bc050852a84030e8c366807f11c60e8c00186cb04020e4a140c41908a907a63c38f7e83ab1b3416592a70026418c050c41908a5005e2b585630631004e36680a103aa09bc83885c50502005c0bd83ad0a560fe420c8012802f0754050801700060ecc93488a68143005c0ea826f00060ebc1d880a103d249a408f877d1bea04b416889148143418c7c0807f0079005e1d481d500fe09bc00186cb07460e4c83885c5002e238c8d49260802f41c41659261002e07a408f8097116202820eac1d50d9609bc0018345023e0d241d98e99025a252c4a9853912b90dd629b8950869301fc165817b075a21c429586bf07f210647c08012868b1b141659063075e13ac20c88c683ab0e8c00186cb072607542a881b904031b147f941d58746000c36583930d8a08041d383a30752000c365839300fe09bc28782f903fa0d140938fe90aa210840c981bb02de1ff4295879907f207541ba4345883214ac0b786e6863f176c2f58450863341942df430784061d1c01291b285f716643c586ea854343f41b787b0852f1cf44a9415f890218440af428fa0524f744d64289a20a3e1419c428391960c1c1818dac8093223445f8495140101160228048828305043ca427f83ca159a12dccef032a34b206dc0db08a508068d88ff280ff01fc83741f38c92226a002c0b10622226a001c6cd00063b64002415992a6270c1bd8968824b277c4b8837b12b50246315909726a9000e002862b0006024432785db0bd600344098595078a4fa49f040918a9a0a2431586a921220244215860f0bea0a0c13f83b302f6) (ReplayFast.packedGroup 6 0xb2c49d4087844221940e9855d081501fe01a828d138a0e644b44035851a0a540cc855d1a99001600286910b79006e08c80ea8013002c004803511a216f43488525097e0ea4368826f0d4e00fc00d8ed102f6046c74640358012002c2de8525083a006c768874b095601fa00dd0611fbd00261d1852502ca002c1d480090d521a348c286e3254e028c25880650036194c0b992fb0d91006e34686a9097e163c002803f024e048c1e6801a80130e8c292816500160ea4368826f0d4e1acc1c7838d070e063400480f7026a048c01180a301f200d2004c6d10d4e12fc26f9127010e3f8400484f309f2025c0b740099fc212fc26f8525083a415c0bd804d09ea1ff408d8e8d09d2080c04b824b088e02040048141095607b4060877c82f7048c23a84712349021e29284bf20c2028c2aa812309f21ff408d8e8d040a16841148087012e05046aa401b89ea1b2433d85e900350596005850f121a240c4828535121e241c365901f122104fe30a856c822b19e414541118d464aa2086c5ff10d9041e2fe86ec81e7025413440eb8d1e3fca06ec15d02c9036e2b581d081af10c425940c38c323eda052c54926c502463379022803319c400c408b8d221972041cb9f03322cb203ecc41062a30440ce8c2480670e64019403f8106063201ac477001211b43ec826911a900ce0f5836080170e8c0058033006a0ea401f86d10c5a18ac8a880a4806b002c1d48033071e469c0524013811603cc43d9151234e399c840824a801700cc0058013006a134c03e803f0da217942f186c3000901f61d486a709a601f4002857f111216f48978bb50abe2afa03ec4f3052500d600981150015004e0058033083a004c8fc807d0962019407c8549037a13e408884f70b86134c00285e50bde123a009c00b09a20244019803f0c16134406d810301f20292005c3a9001615240198edc80170ea4005803301ae064c08f80130d960a3a009c0eb0da20e3c1c68013052232f2009c0eb002613c427a8035219607cc06188ac806b055446280350395002e1d4803301ae4194005803fa56a1b42005c4bf0066035c22984cf20ea029407585dd20ca10dc291819309c61acc99f838f08ae10bc15c810d09e613c427a87470b3a05540f98097007e002c0e540d781ae15241d48edc81af035c05180a481af1074062c103096d02960dd84f5038101b607180c51e720b62019c033036e06cc049806d006609bc3688387071a1494738812f0da21a9c25f80930096014c33d40a381f24a9a036c68d25663ef4838878d01ad00ce1d4803302ea39c433e8311097e05d405182450a96218a019c0331e82029409780a300660374329826f0d62152c364806d051d037609780a3097e137c06e90530fde415a06ec4bf025e137c019810701460bbc25f808300a6148c2a586d10d4e1acc09092fd08920f42052c549090d028e27984f9038500ce187803305dd020e3558fc0807f025c2064033a0c212c47ef8437254e0374032841d20d204bc292819309c646c42a584f309e209bc368830d0d4e4cfc359838f02420c1c15181910106055401985b502f61c5c01f80a30f7604fc5e280a51801028e1178c64807f33543dd8c7e8067072c01f88090e3a1c7c1188f2d0066028c5e142a382aa224c40481cb007e319c1518ce0861f1524177403f839620243908cf319f600fc671430d8d560da436984ee814b1c4438a8f2d0dfa029416884a485df053c0e142cb938a394c4b4422d980630f41828c32818708b40618c6c858f10ac8f140c78f421622019c033117646fc06342bf80a200bc2cb83b909bd031e382904b018e2f3a134c2bf04d10ae62e385bd00ee08f484580d682f744bc04b862925f9005600a817a841f3ac475b820e85270e3488481be821b043414a428d9c3a4a746f6410d85260a34086889f10fa18c41484297a38a3c148d341338bb21784162408797ca35dc68f8d951ace358c04382ab02650a566d58d770c62368a094c1290ec5074e68f8d81190a074c6b14293852603bc0768df4852735dc0788da2821b0a340868d77045a34b2086c28d05260a4408686311aa90a4e1469183052218c46d541ed8c5e41142cd81ed058d0a466d1822d1a990a3664e8cc10c6232f2145ced3271e3fda141c11321f20bb40c8428192a209fe29a895c84df1ac4368425b97c236648f28c2a82f32f9c618817920750916368838d1ce244240dd42018d0e0d4a0f9ce85110d07a6742808f0802224a0eac2ef07260be439c40139ae6004c64d41cda13618da0e2c5f70bfa248a0cbce89067505ee53b8a7082f336742208be682e7178c82b809082df1d9c6d5415f9aee22046774141832e318a09ec25b1aed04a621f843b17bd045e08b88ca81cb22d407281290aba091208bc283192a0c04644411589a2114a060cc2301823512087c60f053d03061588d2681231764992408f8f5a1bba042c4d3000901fe48289030a6623f203ec41d0971005e04280c0802708b4695400380063b6400940038d9a000c20e852b02f605bc04786c5021e023c0b986cd00061074295816f002611d41894003811e1b3403f82cb002618ac03e81750a561afc7c08003273245ac2f5809080071b3403e81750a5601ac00982cb00fe1afc26986cb0c56000c35486c5022a469c00b828e80fb004c76c808f02e61b3416586cb0026)) (q (ReplayFast.packedGroup 6 0xcda094cef71ed9042608480f30346305a08ac257223d04260d280f281fb037418640f398a2350c0d08d0081cf388468881a31aa1038613b802723a5037e06f81992705037e6a1819f1841037606e8899199903760cc81951a0100060e380010da2270476989c5017f267c4dd89bf0e1625f2036c06d138502de6288d0103363652059c7f50f021fdc3d485b308c2199c990409d8b661182047c66f0b66185485a90250fee0d0c3cf90bd076502361a5808983f20fa2036c95306fe2482012c2870765005e33a82e90db90006000812701e61b440368ed322ce38d433c801709ae12c439280250bbe136432c84c320da07a409a84111cba0aec976406d822a049a012c2cb05de09c418982bc802f105c7698e35096212e402083bb0bb24252000c6d10d4e154c2a78001011204240de8017036e06e4241847d061e1ad401280ab011a03742ac851300da346a046c55d0ab6352c68585930405005e0448001075a153c2a986d1002e06ec76991671c6a19e492c85df0bc20eac04e804109b2135c38191090cb2165c19081e50671005e2a981b5000202241d6854f08ba064c368808d0166009402080df002e023c12d40b3875638d2046c553036a022400083ad0a9e1b4404680b701fa47a4059938f02fa0b1c1e5864d0011005e2ae855b1152005c62d408f8252156415c4089800204142a7847508e611ac2a986d10d4e023c04481bb075a3b4c38984d90e060c8488440898aa606d436886a70aa6153c000846b08e60414047921f08ea11bc22e8193017e02240708ed322ce1c4c05583ad04e61a5c0bc40e1985a2f8c15c91e5086e1c4c6cd40898ab60eb404440bf820a09d2047c23f261e4eb473f82e503ce1eda044c16301c2039c0b180e10062072c00b871f18c2315c0448c4a802f005c0704089846a46fa000c6d102e60002036c35912c9000611981090aa6064c000830b03721ad404783b3037a4f5c03680dd0ab230ac76981eb055e1df2036c55d0ab6316c6a58cbb055e02240ae80be800308cc084854f0aa600040db847f0d6a06f403680dd0ab2346c66d8d9f06b2139c4b240dd9a3a0d644b8896b12ea407c4b7406d8aba156c6a586d71a1500062a981bb037a0ecc04782330212153c22e8553032600041208154800301b42ae855b01ba0b6462d8e5f05fa00020b9c6d1076605cc9eb8ed309b23b8c1de9134857b0af449443139252144c48e41558aa6459c0aa935103fd05ce2a784750aa61b440b981ba857b249c496901f124505ce1d985531da60554029913502e61362136c3911cfd01b61368559185601b46af426d985a3584036c2af045609b403640dd8aba03742ad81cb057a316a0b1c16302ae33da187c43d234d09d613a843d1f260cfa186cd1f03463372185c1b50aa50c1e81e8e448227168c7e840b7822602340c88307022602dc81f8f9926910c1e2a9819121fa0c1c2d182fb079a0db423788aa860f43f41b7802e82fb0ecc0be85c085df37e42ad8d7681c32f045e880e120d64eda16cc55d0ab63732165cbe50ab62ff215ec2af10a10ae65f1903b18590a8e32c84d6852b0e5c726429392e625741bc892a852325bc4ed837d124d0a2e98c896e84df19348f642698ab2156c5f04233907a08cc6b9424b8bf217f449542478ede2472122c9e307b624b2119c5591ae908be4ac89db06f625ba114c24726c9086e10e8336837b06f42ac855b1b21081633e904884072fe42ae8be283e721846d285591b5107b60b3834683d7442c71a86d083d31cec83641d386960eca0e8d17907320e6c49841cf882e10441e141bd9c3615746c9418b86a20d3c040418786fa0dfc4a4417b8cfe3aa434d41738696397a0b7c66f0d35059630a84b50a61055635a8189030e38d433c8ed30a9e06dc1c490fd005e165c79084db07561c9473841159c6a3b4c25885df0bb2045488d882882871a9439141098212156c2ae8e10828309640174127824e0e7c6d341278ab61574715411b88521e4498841099b1215646c340f39b16156c70b40eb8aee17dc3ef40e58b9a1f8a06accb11c060c146e240c1985e069c66e403d8a964ad40a78625007902ae4c280a38a6626d204dc399013502863fa87450fee1ea40f8858b268a0c2a04dd0471c823f9a043c60704a21b72042c00d080e0fec5d6408384220cda03fcf1d23e1011635086851ee23c4201fc14f0f9900d615e87f0800b0e9c00240138ca60ce2005c0831691001600286570bc60e8c00586c909ea44ca005c12f0746195c33286d1071a4dda004c6510675001600288d1097e0014346816500160ea400488c30d96004c364828f24ae00d4267803e806b0a541468199006a27044de85ad1aa9004e36583a311864614354868d010a149425f852309ea13c4363815500fe433c0c6803f070a12041b4836b099e050c04b8203191e021c2ef861102720234009818b011e01140f4810901ca20da043c07f1d8647ec2fa818b0136042421b813921220e94245407f8142230406a80ed046618c42d788670b6e073c0558cca800b002c3688387031a0e8c1c786b30d4e05941d48009097e001403f8087043616f2043c4f502460c94079833680ff01fc7f084f50142025c06a4005801600241d481650da209bc3598387097e06341d186a706ee155403f800509be452c2de8fdf047a219404382c30eaa) (ReplayFast.packedGroup 6 0x16942d6805c8127024c8fe4323a57a1efa006c00d06450d6e00692ac82e300340b84351801a3caa072c00d01c90816006820481ef003407b42a7801a0a9a085c00d021502c600680b0869300348fa4347801a13321a2c00d090104860068120865f00343fc431f801a392a16cc00d21210ade0069080853b00347e341e1801a078214bc00d0fb109d60068e968487003433442418bf24cb211fc23b06b508860a682d88393081c34a8f4a838f1ae478886871345061e2fc8605130505d61c184a282d3061c48b837b1229055e4b2837b129d00be87e802e825f0904340812e826718b416d80bb1f9104be3099300821325c41cb8942820719fc75240df8206037c68f81a5185d040e06f8d9481ff185430f899481b712a414b401786f6005a05cc621047d02363108274810b05fc084405f87160232028c6770e59005634484ec802304cc225400f8c0e0ada006c00d27b600340e3800f0022040c8c992a7230a1b42008c32f001f071c2b7800d8afe00540278051224a003477e883e801b00542bf800d107621342d4883e801b00540268011224a0144027800d078a2c545d68157001e10dc0e4816907c5005600a8f75225e2d2a00ad12f00be00341e28085063e072407f81c7083a10dc00a812f02ea4fa404082211eea2eec40984f5175a160c58a4085a25e003e0e38015025e02e47ba8b4b00be4fa40068243157e110440e8bbb01b6204c27a8b7d010a2c5428d800e84870d1490e40b9802a0d1c5a581c71442090c0068b4308762bbc00a85ed0bb602e4528829d12310d1e0068f75176a10ec9f240b9952a02e41a2d15d051d00560e3856b038e15fc2c08347038e00542b18b46802b3dd42ab834900be003400a843b08b5005600683c517460c7c5d9857f068a00545dd43498ac6071a1a2c00d0afe10ec1a28a6f14ea1dfc9e0875d091a2eb21a3c52125dd0d1621d84a6868325b4492837d13a90cfe11886fe865f00341e2831f051d0c9e74583e9066e1a4c95d432586960fa2191c695040a13ec745431985d61cbc40b42b18b2e136a04fc8c1013e334a10fc4751e11026604c8ee6833b0cdc87f821e832b06540ce88a519ad0a864f689e513de4b6c4f5419d833a066466341959b0a33f40ca8d34832f00140014189912a01ec0cb402f8542062401742a985620aa218bc67f219a1a7218aca5714f20e5c516430f829e1a54772935105b10c3664c8de3060a36c2158c2ab05610c2e74a821885df00bc30083e685b314140288602852f114c92b829715390b2e76986d0858f14842b942bd9f3e0b9215dc695029e402475342b98fa232341808ca085630abc61b41458a96443c9578145029e1a341d78ea7032e194c333850d09bd0aa66ea8c3e82e305c479540a18cee028213ac39700fe4cca139c49908cd09c63508621049e3b3212fcde51b660c1464e40c78bee031a0b2c4bd02c9096e3498f0684ab16cc46940458af20112120cf73250908fe12983970d75085e38d8a90842719b434c42098d260822065c6810c2616b49448591040e0f4c065420990d2097a100c5790d3e17e433685ad0d024df443787eb0fd21ecc3cf87812512164431992850d3208941ea849b08be059c37087a70e6a094c12a820883cb19b4874937c80c30ba403041bd859e3b6a0bec5f9017f1854847406d817e443c0be80bf133e1b2c4df898f135a10a425e89c3037a26f44e093150cda1ebc76486d900d906f64df88330afe1a2c83880e5037901b6298937d02fe01b20dec95313863c1c872893b124206ae3f689ba82fb02fc365817d133e26fc4e185f9137a263c30b8969106220b44e0866d262a16b47bb87af1d3e1ecc28b85150db21f0c3ee91e70c6a18cc9ac928482fb02fc36589c3135a267c0be89c10cda1a0c0f2893b035619f40de41ab937e270c2fc899f097a25a44a981ab0ba21db20f2c99f0d06270c33689bf0bf2263c21484bd0c2e25a43528253035607941c589bb0aee16cc81686e90bae0b9c39541e5938625a449088cf137506ae4e189bf131e056428f89ba822705fc88340e59f1a187424040bf81ca27140898387017d044e0728113138a0e3405fc0bf1381044e4a989c5137e18544cf8687135a1ae425e87f5138a267c343896905d21a840d589ba81cb039433e89c3138a267c34389bf0bf24bfc3f986d91376382c1bb80b3138103964e189c5133e1a1c4a9867501ca085c0368e551242181c10940e59386254c4e2899f02fe26b4089892101ca391a089c1e503120aa40be8833022507960bf89c312a619d44b4815905d20794043892083cb27144cf89c312a625a4174815902fe19d4343820112761f844c789ad097a10a40f2853084032714100899e842f270c4df85f9138a267c4e1895302b219d43438213a6ea26fa0fcc4c11f5507ae2d98fdc83d338f41d38eac80df17ec03741e784be085a0f2c6a50f25072e3fa90b4837b1a4c719905d10d2097c20a8f2107dd06e6349821d25d906862d6886e833717e4850417d82fa000c4df417d93821b444e280bf070e143c4e086d1138a02fc1bb89bf0c2a19fc4b4838d12a619c41a9893b0d7205f43fa40bf9da602fa0bec7810d3216942d692c280db3954883806c82f3084c84541739c820a520b1c7291bfd057615782b11bad03f676f839281bb03f406e8d9480131d3400441558482)))) (q (q (ReplayFast.packedGroup 6 0x9d40a84401829e4e4a1fdc5b310dd0c2e1c2830a8187030c62d855d18590fd688484f920cd0c7e24e801e840739143498203063d01fe979839900fd0aee1e283c6825f142c1e9812f06860aea1f9c3d3272d0f8625e8044828712f40a1417382e60f821f7c62f05b6490a0aac23702a90d361a681fb07d10b562fb83ea845317f433f8399204a083c114823505aa0b5c24f86fe87d716cc33f82eb08c242d21f3ce51200e3c421f1c79f25410efe4c386cb131104860908176852f17a42f080f9052d0e961d2891107ae243c1df87e31c6e242c85a890c87c318847fe43d7874a2444486867f07ae23e48b488f512161f943fb87a903d6241a1ebc6cf071a0f5c76988fc87af240c2998904877f242c4838e0b06ee24341d289110bfe19fc00c90b511f202ce33e80b2874b1b2c48786cd120a14d448143a18d520efa045c1230539007600e808a844700741114141803a0502017c01d005d0ac600e82b085df0074177432f803a1bd2072c01d01c9000600e8000831700740c541d5803a0752184c01d0b35079e00e81e685e300741844101803a0402166c01d0cc50aa600e84ac84d300748d14203803a18720e6c01d0c01069e00e85d4834300742e04191803a168a091c01d0b3103ce00e85968103007404040c38ab6156461540c184d2080a05bc5fd0185023e39587c280d31aac15340679d661132027c617040101366668c21034e03ca025c0b11cf9007e30a81cc803b007c00e804f00ce0644025804d02464ba4401404f809e3f8c42a40658bee023a027c04f1006012c026806500ce02dc1d080c080cf0ebc3a64065809e019c03293f7009e200c025804d1e9e048a027c04f10ba2114034817f105614d441981db248215042a28827074a2082035c675270901a63a683af25d1013e422884d273620fc30986ad009e012c034880b1e3618b416182cd100e0b3c1308779034101a6034806b05e2206c2fc806700ca013c025804d098a1d3440783ad07460dec15490c285e30bcc3478f36827f181c142813e8493185c9974041a0ce13640208502846b19fc875910c82ef1d640df4051897a01420b8c2eb065d052e11882350c6904ee4d985331305029607a813a80df05c4769897d014a263c21286cb138a092403780eb12d20e5c77487f7265226ea052c3d700da1b2c4e2824900de03ac4b48253072e05c4769897d097e26b421380a5137a0bc42fd89be80df0f5c03686cb138a05c403789bd0c361a144df814b131e26b421492d70fee1dec3cf8ed30b0a05dc4dd414b87ae01b4419810080df26fc1eb883300da052c4c786290d221b2c4e28171138242d4769806f0fed0f7625f86950485092612483d682e30f5c0368ee507ae01b44b483a3138226fc0b8800505750f5e36589050cf227044d686a7138a0f5c769897d084e0f743aa89690db60e648778fe7133e1fcc153938f0ea2254c823892087bb0f747f743d7938a0ddc1b183d687bb1b2c0c689c513820e1c769897d137626fc30a87072169078625f81e087af0e1c4b4414da6061aba00ac3d70029022e34a8f15043a38cc31490bf04c60fac0458651029a3f921edc06d12090a8e32682a287ab10240b386e0822b0a6405a811487a304647fc4379824249ea1aec1670a39030e12782d101850cae0c084291f950c2e77b8f5d05b605b49c542fb8a9601b2124cee500d905de2fb8463265a0f4c2d290d1224105c62a0854b138a15042a4935b131e15044a989ad08524e743fb861f0cfe09242a085490d4a05c4075839704a60d4c1bb8ed312fa161425889bf0bf648da0b8c541106609242a585490cf212fc3538695048613a40a782fb036205dc0b884650dea1374291830a85f70bdc17d8921071e0b6c76983b30656004217dc83305d210a43f987510fee1dec128837906ca05fc0dd80bb019a11a41e98e3305f626f44be8609022109262a08549131e0d742a0935b04924e743f986d907a2270c9be89be87a30d540ac435d8a82152c4e242498a8219b4338824926b62932124c6710a820d744a941778c5208742cf90170436092420a85ab02ee10d407a82c28797184c0d043c98cda19fc7c343c38cfe027488643bf87160e467eb80f7098909f61cc837b04fa0f643f187f30b910dc61ca839b12e901be037897c83a315dc2d987b481d704fc4a2916912862504075893b127243040e88947216a1fdc3d489130bfa19fc49e81eb0b6624bc1c682eb08c10d7635382a683a3426409fc939218e03ae49c89411f2a24c4075813f21be24dc1c8853702ca24cc0e88429126904fe7ca894101d623dc498839921be42e409f936506f61fdc49784bf0a421ea433e893d06e2135a075c0eb0f8a24da075cf9512721a1c86f8931217212f44a1853712660e2449a8429273a1fcc764853106ba2504075893c864f0d2c19343bd938a0eee29989b8876b181c35743ab93662774485836312dd0e962148164873f040c4d5868313c10e260e889308543391c149cf4303d507de30a81f683a307442a284a903b615cc366850f128e24f44a0901f1285074686f89410526251c14989390d5a18540e8826b06fa0d8c15041d185260d540e883888723060447b4389a6ca1fdc489893d0f523c141b8d25512850a4e31585430b7d050612e814082d305a4149436ba53e25d21b4c7ed135d0d862be86d480bb) (q (ReplayFast.packedGroup 6 0x9fa097c151025e25720a8c9510a6a0582097c16112a214cc4ac81ff22d224544a5895f12b642d43fb879f0d4e04bc0a8895501d616cc0834161802e091c4a5825b074a496c203816101d5096e0ff895f12b60d544ac895106c642d43fb86cf0f5205a478283c521522552123c01706ea1b3c4ae42298a6a005a100d39d1d6e49ca0ffc6cd002e1b2c140412f9da625544ab8959122a169c40688110d960e1c367895f1292256c00b866f07ce08a403f83a5000a1524097416192b2256c1e2895521521da43e185b3020e245487290a90ed21fa43d18e3712924bdc0b086cb12bd0586337895d26fa4b54366816083ef261c00e89da83cf19fc30a87071d61078e6ee8ded055a3142012c38b004907463528726838f1aa41c840558ca601520d5c42d2161068e2f8829683131a3c0c440618d4a01820cec10103cd056687e8e3d0339055e99a89e0829b0ae439840138c9a004a09fccff1a76068c7064025864a0d2c01240fb9d124372058c22703c60c0407d84e0805b00b40ff4041897e0102037c3350161015632d831106a1005e01d80550d1a1aa40b8801680ab015401d806d002e0e2c262834b245e0c6202ac03b00da1aa41c88016807701544e28017007625a4037935b054e0e940c68399164501be02a89c5007625a403683db0aa606341cc8d4280ab015401d875280ab005c482935b07b5005e01d896902ae26fc2fc806f02b201540758017050a271200bc03b12d20154075825312a60ba40ab867500de05644df85f9027e0f6c346801703ee053209fc03b12d2015412380ea80ab254c0ab89bf007601bc0ac81ab0e1e1fac3cf87b3027e173c02a892104ae17e478d89c1040e4a2478a89bc83570154490815712a600ec0378159137e271438787e3259a38dc0e8413f80aa24840ab8953007601bc0ac8969137e17e409f89c50c2a1c3c31c87eb07324b3448283db137a071c08889ac827f00ec4b4895305d201bc0ac8157137e17e400b870f0fc6396c100835e80ab00ec4b4895302ae26fc2fc8251027e271402a80eb002e1a3c0d5405580aa0e9401d8969048f254c0ab831b137d015609f89c5007625a4128806f02b2254c4df81570d3e01b488792af131e03ac30b82d1135a10a402a89ba827f00ec4b4825102ae254c0378159137e17e430a8e47081a04fc3f1890507b6088c0e389ad24fa26f2100c03b00de056434781f7807625a44df8157105a20c40d580eb072a186448283db221e47044c789bd040227020d5c03b1f7a0bec3aa41038d16039201dc9bf02ae4394490803b01d6040c0c9938d0356254a01dd0e51242055c4df85f904c200ec4e286151f6a254c72387eb0fc61e7c71b8f1503a33c444de403b9c7a0ddc8728921137e055c934803b04b6081c4de89c10cda4a243c183b48207241477283da803b07dc11d801d03a2040c12383678a6e26e2123c23b03ee00740e881030a6e26d412387bf1c6e4e72123c5370a3226ba081c4250c2e17ec21b89e313be26dc33f92d7003e1fdc3bd879f08ce18cc08180eb055e1f6c2078b93173a159414741038b4a16b408141d18d9a007421b828e803b1b2c00e80a38d9e1ab40518156803b1b3c0fb823b003a1ab40ab853322ce26bc21286170bf648ac3fb939d1fc624b44ba82510d4a074200ec6cf086e01bc00e80aa81733df474a93a8803b01bc1c783870d9610dc25883770476185c0fb82470a9e109430b85fb077a14cc350939d123e259c3fb80b904a21e7c075927f003a26c2123cbb1077a14cc9ce891f24c6259a11dc6f713321b3c4c78533131907de0fb84950ded07de24a8999086e1b3c08f41c78202263a0abc06f1385040e82e89d4816f41744c0408f811e267c03f86cd1355023e0e3836700ff269405b899f0816023c03f80eb12ca17e40ab8284811f01fc07589650206023c12389a880ff269c03f81f7016e267c11d840b8d9e26a211dc6150bf2055c84741f780fe259430a8103011e26a448e824b06fa423a03fc07f21ca247203fcfb5129e01fc4d485f903ed01fe03f86cf133d01fe03f823a86cf1b2c4d542b5872a10a40c087850c8a18ec31f864706cd00be1b7802e849317dc04e408f934e1adc1cf838b05d626842fb82490b66023a124c103135217e417e86150d6e208c41289a7073e16cc23d82410c6a07bc0788255080a102419f4103816e1b3c03740b782061fdc05b80eb00fe071a05bc0b712ca3f8c4d481030fe61b6405b89650fee1e7c872891d020e391c4a7867d0706080c04b40b7838e0e5c08187f70f3e1b044d380b7123a17f416887a5020e092476d82070b4a262c82689a2816f19ac05b410382061f9211dc7f7081501fe03f89a304761e7c3d986150d6e155c86287b912f20f4c335891d0bfa0ad4319898b092210ac3b242b58bfa4cdc11dc5ad134d01fe3bd807f0c2a26741048e3313160f4c876407f80fe02de4bc8533133901fe0e3840b0fee0e9435b807f047603ac1cd86c10cd61a4c48e80b7056a189c4c5440d8732003a0e3c9a90a6a267203fc615038e1fdc3cf89a3134e16b486289790c163b4c8b48445070e24744a7807f12c908ee4d5862908161fdc3cf86a7074a185411d905d1c661a4c10e89650b4a105486289791cf60a7448e807f25da253a205d0b5134d101e2a280da82a34174349923504363bac10487ab24f2) (ReplayFast.packedGroup 6 0xb442fe820f072e3f8c4b0401180c201540288043008a24641c7860d259a0b6c1f78011130225dc10389830b5a4e049ce404580c2010c028806d01b6015433886cf002e19fc4c186150bfa011485a87f521b64292022c5a50b5a02da021cfe3008619ac0814043808601b435386791da60e9c1d185bd0d2638cc924908d043609d41319109057d010e135804300a201b406d867100aa41744b7828b13a20ba433c861b1392422402284bb0141010e02a866b00a201b406d86710cfe040c021806f0fea1e0434c85a520ba025a037c0550c2a4224028404380a2015403680db216a1fdc3d481eb00a21b3c00b8513011e1a54287806d01b60154353896b013619e49d083a52212010c11180b880db4cfc1c6805100aa01844c182d512fd010e01b8695029e1524090804280c3018436780170a6626ca030c05100aa1b3c00b82150d9e005c29989ae80ab1b3c365801707761b2c4e780550d963f8c4ba40558d961ab41df89dd0c16014435385b30cf23b4c367844507520e8c4dc803b00aa16cc03085131355015634a84bf000a090c7d6910900aa080428480750f5639b40f940618aee04bc4d5839f097a0182028c9b50d9e2704055866b12521b2c3678fe300de2764036810912e20e641eb85fd04a219e40b88051132e020c4e9822320ba38cc91087ab10e23c82041c1110fee3c42028c95b12e20404104808f13a601444e5406f8d962782036c6cb13c23f8c051806d0cd62612036c9d926ca1fcc3a88701267e2612021c401006f0ebc1d4801503b6075c9ad80370a92010c147812f04f609bc07d84b1002e04ec08f812d271e4412025c97b003a26ca021c3ed028a076c3684037828a076c1d482cb26b604bc1d783a9002a0ec40eb81d900961bec13d869504de03ec19d865504ea01b437c82f501d6053401b804280970ebc00a81d703b2012c036c2010262020c35f404b828a4d6c09783af075200540ed81d703b2012c7f184b1002e080407d81310d7e0554096814d023e124c18a404b83b60a3a01bc0cf05dd00560d683b1002a0b0c0d7803702ba03aa021c043055e097a021cc4d18120c1461a4015875200dc0d681a9035e076c1d8814f02920cd41998e39065a012c037910b04220874110832f00da0c24021910b040e04dc09791090652023c95880150976058a00ac0e312da25d44b1861b0029058e0b180e302d20164353824280db08740a7806d065a0ccc19a841125e21fec1fb83c104860814097910900b20ca4071c16306b21d7a037c3b1035e06a40ed804b065a00dc0d6806f07d209b4368406f825e44240758329022e058c1578c4d060230d2025c32d1c7249a483885bf0d961be48ff83e9025e44240b48162808711143684037829e0ea40d480371c72023a01bc1e3075e0ea40d78e031c1a010c19a803680870bf41819109196100de0d78b9f03c60ebc0ed8017075206b41d8812f05d6012c73e8e210a222e7c6288ded1c0601bc1a3804301c608c47108e19006e1bfa0f1c1ad035e0ec416181e301d5004e34586a91c66087482e9235066e004c3d58275209d05760ae8c3b05563112115c3a501d639141b8422185ea4b72100c69520120cea0ffd0fd259d070604b913b13b105c699f86d08053037c0e083a48047008c0148695044104c634a8ea2820705c4034810302621b2c49641fb856a03aa0b8c1310d9a24b2098c927026224ac1258615124624a433f90b5078e16cc80f8019211e0f14287812f06ee1c0c23041518a6a01a2098c92302a219dc0984151924e05440e289230cf21ab430a8805086e24a485a83c70b66407c81287f7078a059c3cf8f7d0c6618d40a5831301e245f43ce853a82a3248c287901f125104c699f812e820708a449540739332277c03989da80d3040c4db80690d9626e2081c06913721aa44da89b3123e040c4ce868d02621fac3d48171025e07ac4d741319c8e05c40974103820604c40fd80ea8283054486981408263247c4d989b500d226e40ff837d06fe04c44b341ff85a20fec4d741fb923e26cc4da81fb1f6a04bc1bf870f052626ba0fdc9b5136619b403489b9123e17f44b3837d0d5e1fa43c0814102f71b3400b4103936626d433680691372247c30c86130c2e03ac4d8898d24d2150c00b81410fae1b6472383b5025e0df4081896680d326d44d9891f00d226740fd817b136d07ee367801725fe401c0a04069936626d403489b70cf23b4c36780051efa0f141e389ae80d326cc4da86b70d5a1b4429089af0b660a84097867d00d23df44b383c506fa04320bdc66d0c2a19fc2fe86b921421fdc2b089ae82c3041c0754151a4e626ba0a0c071135d04c6969812e81e719f40fc860f0cfa3e44079825d028204c415840f38c1e3e4414d829f03f602b405780f3059904be4ad80db825e25744ac85f903fe257c06d894d0c3e2034408939d0cda1fdc3d4879f12aa16cc1e3901f245a05ec12092830806059c115849b231d04be36780db12b2005c4a681ff12be256c100895481b704bc4a480db1fc6257206dc151002e25640ff895f0c2a25442fc81610a6e252c4aa80db129e1a1c97f90a10fee091c1e28f05122a15844ad424783fe257c4ac80db129e4bfc3fb87a912aa42a44ad40db82a2005c4a88537129625544ac81ff12be14f406d82bb12b50586339895482a304bc4a489511fc6))) (q (q (ReplayFast.packedGroup 6 0x5a402380fb05d2016496680eb01824bdc3fa81110cfe04b40a180b480b34b34084812d0d9a005c0758059238246141d2818d01c604ec1ca80bd183e12647848d3e80b31a9408886830a2612f404880b4808f0bf40b483770b1a16b40238039028a02a41a183010606016435482db022a0f3c93483b303620b6202cc12d0d9a005c08482e90d4a163433882fd01d6016488480cb221e053c07180a10221032e08483a5031a0e5409d8c7281530bf42c680470072051408482e90d4a1a042bc81690ce248ec94282070fae1f5478d87cb01d604242bc810103a214b4096404786f6011c031c6cd0151016644a8189066e055411e8c92808f19c40a28047028a0dec02c834305fe072c34f86810b5a19c417e8e9f0f023f3c94482130976081c28784db22120cda023c5ad204900ee2fc86810b5a184c35780610fd61fa407887b30e8a1e04944928104264a14023822507fa059c3a186df102900e607d85ad0cfe05dc03181090072038c96b86e50fee044481287b306860724944403980c6042401d85ad0cfe185435c87f70f661e7c9448207007203ac08390e5024100e6317830b007207140de403b80c6042401d8ee5022100ee03181090b5a185435b86e507ce038c01d8545025a3aec1f087f705ce1ecc3cf8fd10196058409041778cde02d2031c06301631adc02140638b5a15e406181370cfe1854350810101620e941cc820f1d6240341f28085046a08c43fb87f50fe60ffc07881670ea21bfc03192f305d21d843a18fcf09ca4c8c1db845f1e7d04062fb80b48047008c0bb40b186aa076c0e585ad0cfe185474f878125124a0410383d3063a023c3e780e30d7215141f187f680ff0d5433f85f90cda01fc05881af0d5e1f8c71b8f87050a0e6407583a5041a264c08092ff011d06be1bb837b025e0bac0e0872b138d02c62fc866d06aa01fc35b87e90fea479c357910d25ee04bc1bb81af073203ac1a582db040501fe0e585ad0bf2185433f866d0ed23a7c3c0928925024d741099285044e0ffc0b3807f03ca0f24007808506f602c4078922d106a1bfa0f2c66d0f024a141a18e9f2512081c2d683550c2a1a841cc8337074a053c04784e506ae079203fc66d0f024a141a18e9f2512081c2d685f906aa19fc30a86a1041e21bc1cc8357066e0e94272814f00fd080e1d983a503b6010a100c1090a6e259a0fdc2d104d618640eb80c107f6273a0fbc3d90fe60dec35e8f170b91028e48f81210a6e028a0dac6450c823b32041c557008501ae075824f0c3207dc2fe81fb040204c43b789711dca0e7c035895b0cfa3e348838383040617a413289b513a6010c1938537010606d40d98985153a265a035c1310bfa01aa100c1f713c107ee4f083a502621dbc907895b271a25c20fbc6cd04d601cc09841f39366033c29b898280e701cc0a441eb82a23d2476f416f818217fc4f0804321ca25d40b78681073e275c87a935b037226e44cd81fb074905be4ee81eb01d6055c4f0838b05fa03042ff867310b6215c0dc847b05d6275c0f7872b0c2605ba0f5c15713c20e2c17e80c10bfe19cc42d88570c3211ec17581ef0e5605be12a8405018e1f0c0b3840926d1043609780c112ea06848f3810d0fd20f143c0821302de143c1a1869309b21c0c9bb41e3a1e648ac3ee41d9900203020a8c2611f3501ce0a880168023004403941d780222cfa0eac01103ed05a60088168835f00441a041a9802209120d0c01125a906660088a7281fb004407e41718022085a0b1c011045d05760088290829b00440ea414980220a3a092c0110249051600891908277004493341378022213a098c01113bd04b600889b6824300444954111802226a2084c01112e503ee00889d481c700444cc40db8022261a067c01113b5030e0088852818300444f140b980220e4a05ac011139900d606e8193001603dc05c8fd70016037c0c982d90182004434785bf247a468401a80b502d1030671c801102d2002c06f819305b203042f085e904ae09641a483b322320a62060c01125aa05a400580df03260b6406e822f01820b6c1158011059e46ac84f8124818300440b4822f25aa04bc1d98115053202d41a18331065a08ac9b78125038219c41f240b99c1a34ec0cc8d8a8083004402040b78a52149c0d040ab847625da051c1031231015e0608057018501be03789d8814312f434185790c96082a04dc01324d1021630a83230c6501d611f89d080df00744c2406da4b60e22033c5ff139101862fc8066809b021402640558c5a3aaa028cded188a067c6bb4041851e01043e280610082014402a89e3136e261c2138973051e023c4ed81f714e64bfc0b287f702fe48e40758397173a4c8a030c04100a20a3c2a281f68083014402a89e3136e261c2138973051e0e940c681810db643bc29889a909761484020853d03ed0106596804101ee410a02ac6cd051d014614786cd00a214dc4c181871312258413c8615211e0ddc1bd812f07d61dc2028c97b12ce0a3c3668279137226cc02883a50f8a023c38589ae80a30e640f389ae808b48bc7eb40438da20046028804300224cfc06d401180861e3c0218055002203ac028867f008a4d4c1a9404580863b4c02a896f00a242d43fb87a9071e245c0f5896a808701840288983008616cc4bf404380a201540308983002203ac33f91691232) (ReplayFast.packedGroup 6 0x8200fc09b005e000400f80a9073e026c15280010a1e028c31081f300d600b44bd81e3135d00b604d80a3000200bc00f83b100d614dc032897e803f009c88182cf0222033c06081d50242036c09681c50d0e007c0f4831f084e03ac00b82710ac610fc55d4001805e13041b790fd01360eb41d880011c7a03ac3b580a7079a00b41dc93ad014204d48339101013a01b4060409d825e027448f8369136500b6017836f0982026c3b580a7079a03ac1d683b105ca04142b98545009600b40ea40a7854613641a28134805b00b404e80a1a15e039204ec12f014607cc3f687708137010c76380918f8a017a047c50b0431021e25f83df035502160e79110806f00dc02f407181ea06b413380d280df06cc1e84069a6ca3f9c4ec406386fa021a030d3230fee3fd202fc03b011d01160378016804b2784060803b011e19b4012892d03ae07ec1da80eb0fd61ecc0dc82eb06961a549ab89d68077018c00a8061004a005403189dd02ae018c00a80c1008e04bc8f387e905d2278433684e3073e1a9401d861909ca275c08689ce8077005403181a1025e03044f0866d00c209ac07592cd13ae00ec1e5402582de273a00ac0690d0e011c01280eb072e188475787f70d82018427180710716017c1a5834d064e011400a83b3059e0b8c05b8e9d040e4bb432c82cd008101c63438047004a03ac1cb86211d5e1fcc3a8812f06a61ef40928019019d01a600b8069014204c2034c687008e009407583970c423abc3fa878100d201be04280ce80d301c417080b4804b018401292cd00d90096023806300c200940418017259a0b6c0fb812f07160d2c0e085bd076615a4711402581220184023806907320e943f080ff03b64b34012812f05d201b41bd867500de27441f089b280df1a1c0cd406d819e00e601c8130804b095c16d838b004a043a034c061008e0e641d287e101fe076c16d81d500de061c966908f00fe0ddc0e9816280c301840488557008e028c128809b026e030c06781c5013a036c034806d01c610a429d81650fbe1e6c0c181850af60d82036d2ff0fee185405a806d074a0d8c2b0813080db496c036839705a2427c035409d886e010204dc0a3013a026c21b81f28137024403080a3013a011c3b7837d0d0e018c1d5809b01fe029a04ec061008e1dbc07586870c2a10341d2809d014f181c1be82510d4a1ae485087f70fe618ec31e87510f4e0d94297806912f5026e0ed809b01d5027604881db003a026e06885452472070c02981190339018603189dd008e018c496825103ae02442ab86a513c207ec0758061252a03044f0866d076a1fa43c084e3073e084c34d850f068606e4918821b22123bc2030c0c113c219b41da87e90f021fac3d987e309c60e7c303885b10ae3ffc4eb82130d361f3c30983cb25123a3c28b8515044e018416b843924a10246021806382f6019c03183a5008e155c0c68091013603ac18d812f074201ca04dc0630aae138c0c7806300ce011c0c68091013a18b4354809a814314d44da409d8aae052204dc55708560a740394091874a138c00181310276144c6a0839501d6026c0b885bd1aa5019e067808502f5018e366801700c6443c03389950bf2265c33680910d5e1fa43c080711321019e366801700c6019c042c5351365019e366801700ce05044da40678d9a005c29a8063a21e1b3400b8011802202d202ec5f900cd016e0c6813b1a2d011e023820112c1011e04e804702f625d2023c047013a005c02d896312e2101c4b583c5078e25ba02dc9710cfe016c084808512dd016e4b7809d002e016c084817d12e1011e084896f12e219b404e801700ba011c9be87e31c6e258c9ce805a80bb25bc4b8809d002e0424050897500c6023c02e853d12ce14dc85a89610fee43d41ce87b307e5018e4b780a112ea18544b8867f021217e433692ff21420ddc00c8063025d02860bd809d814e0422048c047002e02444c686a9003204bc33e82eb07ba05040474091808e08a2042c5f9003204bc1bb92d700c702cc4b540478d9a006409782eb0bf20ddc03181d70cfe011c4b192d7013a25aa023c04706fa040a031c019025e0bac2fc8377010a258c4cd89910cfe02740314085803204bc1358377064a07bc175866d0bf2185c0428815103225d44b583810cfe16cc063875704aa1014395849b07aa1f0c0a540858c2e0064097834b05d602444e7807f00c606e434987f701d61b041cb8253010a48941594085803204bc41a8839010a16ec2dc81b901d6185c1bb834d0cda17e402382cf05a618c40508317231e054c15489af1726103a050c12f0a1e03ca042c67f0cda17e404283e5041e08d424d8497067d024600c812f06ee0c940f785b3245a1e8c71b806302dd011e00c812f06ee02443368047003a02ac4b08617064a07bc4bf85b3018e48b408f87a30d9a38dc0318988808f011c04880a101530d9c4c440a18122006409780a10a6e259c03f81b901d626bc1cb81e68143066400c812f06ee0fac4bf4047803204bc1bb80468123075400c812f06ee011c00c812f05d604240cc8377018219fc01c81b901d64bdc04e80b480c701fc97b81b901d5016603f89d6808f443c0e34019808e0dec0318145003225aa023c10905d2011c07d82fd02d2016406092cd01d64bdc3f98751052a024409d83a50f8a010a048c10905fa)) (q (ReplayFast.packedGroup 6 0x3af478685e10bd2004c1ad804c803317a42f980191f3500761798edf003717a42f9815104c200660d18484802b0e2c1c28004802703740df83a480230fe43a5400580020044097804700be00141d2818d003604ec096813100320d8c06086cd002e3bb400a80130a8e038c06284991a6d006e097804700be00141d2837b063603ac00e801704fa14d44dc868d1f7a151c00d401d825e011c00283a500be1b3413e869506f61c3c3f487450dbe1f8c72d87810fd61e7c3d9831b01d617e433a82e913c226e442d8fc5049a173c25f8f1500b21dcc027853d133500460088047025e0ba402f8005074a007429f853d004203ac01180c10342278442b885b253e266c33a804f00c6275c966892c8047011c174839903ee04ec098801900650086174831b027605cc060401d8022017c290812f008e00142b986cd003a008c34a802080470e940758f09063643d401c80c08043017c0088521000a0084281865f1d0e06342b9801d1eb20e9401a80b907460ce415b80408043017c2908573003a03e4208802108e2062c95b900b067a3c22010c05f0a4215cc2088147003a03e4238827701b202040138095034e05e48f9401d831a00a2008c017025e011c02f8005074a004400a827d063603ac29a89b90d1a3ef200ac005074a011c0c6813b0086011c02f868d1f7a03ac1ca8d4280230014023812f002600540c68017008e017c1d280110a8e065427a801d0037006c039401d831a011c1d2813b00b6156c69c4013802e011c09782e900be00141d28377017200442a3801b0276038c096801d0eee1dd476487510f7e0cac1b280eb0b964cdc0098096803b10a424c86171f6209cc09980ea80370074354870f06361fac075877b025618b429a80bb131a25ec30b829d084609ca008c3a503b20ba413e813b00650016097805f008e00441bb8037003600842a0801700460014075402385d2008a002c01100be1a540a780210172000401b801b0ffe017c1118695029e15040028549003a00dc1d3826b0ca6198433382f505ee023c016802f00f203241f88053037500be02f82a50d2a053c2a08005006e39b401780cd05820bc413d83df031500be02f8541002e064c0dd837900ad00b612b82c50116081c4c493ab1301008e04681d88043017c0088037029e06fc9b9830f0a420014000401b86ee00b2008c0210036017c00f80370022005c290814f0045008600d805f0a82005c00f8010803700040978047002b0dec00c81308023004401d805f032600dc6f48d8b01da20240a78cfe8023017c2a58082801303ac16881208007004471e868f0c5a000c1d383a300aa3c340b68ec300de0022001c0010022493495780030036015406681b71dee39547f48653029a07e400a401b874e007a008c01101d50056366910f002e012c29a81d48023005400883a71c71005600883a7003e0c1c00883ad00350046000801105a200fa008c6cd054a00040088193002a008401e807d013e3d242a38003005d00f636683a9075e064c7d781588043005400881930d9a00841d48faf075e0562010c0150022064c152868f027a057c2638f48802b00440c982a5002a00840c982f3152e07ac02840218d1e00440c9804500f604741a280150d5603dc36682a5000200841a7812f032e07d40178237007901160088193002a1aac07b86cd054a1a3c00090e525a604bc01083a3032e00bc144803d861a08e40cf822c805f005c10f82328043391404c8e38802b1aac07b86cd1dda0ea47d7816b075e09a487e801502ea07f408b812e8023004436690e500e500461d2910f0d9a005c7728011022100567cc81fe8003000403389dc800307cc00089b30326033c010802f01d63f4c3fb87f30ef61b6429a8017002a00f49c690e51fd900f61bb805f02c6057429082a7064a03cc14385dc805f0ddc0008193136638f4023818d00be058c1cc818116460a9a010c0cf139219cc02e80010d6e064c1d586af271a43943f1812f124e38dc9078f1100e9005600089b3092212a47d889948003019c4ee803d004200540678995025e000487289d901d600bc9708926804300f41d2804503b60e0c1a5802080030e9401e80671d5a0e9c0004015802a00f401fd0e5014500f602280910749005601e8045002a0e9401f80eb0c3e033c30389d9211e0df41bf80471f6a04ba01fc6cd1501005602280150d9a277200ac03d0c3e26cc25e80cf0c0e10a44ec908f273a0ddc1bf87f31d9214c40bf80151f763bdc512403d808a1b344ee89d9049e188c0678607136610a434f939d0cfe4b7c3b781b504e21fcc1bf85771d92293c53081130a6100be50f80ce805b4abc2a59185029e4aac0df92b9012601dc01683a3007900b636680171c2615746c540218766007e00f836f005e43f4000910f0d9a0084091802d020a418404286671eba0af2016c01f21fa0dbc0108123005e009c1e6934723c5008600086cd0291007e000910f0762017c2a592af007d000600080910085000602180010762026c017836f003e130487e83ad0a4215042b9802107723a1c2818505275a0c841fa40218982035c99c80a6803f009c88190fd095e048c1e6808708a6116488885e10a4206441b64001813600bc01391030002007c1e684530ad6010a00fc001005e1304013801f01d60b7c16e8ef71eba194c14180430a52) (ReplayFast.packedGroup 5 0x4003800300be1aa41538004800f0024002800700310026003805f0d5600147da8383220e007c87e834b1faa0c9c08583b2800f00149ad8005000e4e340234007808614840028557074a138c0048355004a06341cc80070ad2159403487f70f66002c075834b0d2a06e4976800d00fe274c423820717362e0c59e8b9710961f1c077835c801700242fc800506aa0094142837704a60e6403487f30ea20bac00587c9136a0f0c4d7400b800a00242fc8355004a0a141bb834b0732185400780430a42191c32180610146010421180890c1e0d3422b80ad015e07341664009800a0024023805f00161b3409880c1025a19fc9ad8039074a06e487a8399027603ac07184d50235002e004805f000a4d6c004805f016203048c2800500160e92004c005000603041c182ed026219fc85a82490169001600290e50146005400980eb0c32004400481c5211e01aa00ac01301d604bc0048005000624b43f689ce802704bc00480050006004c49689e10542273a009c005001204bc30a826100221c3c3f18e370fd61e7c0e28f1500263c444e94013802200240e280be801300440028003025e03040908131007202d40f8841f059e4d7c0044011800a04bc00890e506fe028a008c005000643940d486150262048433f80b50ac21fdc35c400b82f6064c001818d000e155c0f08550800f00741d28007003604fa003c00b074a013407a80110a1e001c00b8377025200141bb804700be0d64282900b07620ebc00083210ae24d8414640118016005c1d2856f01ce005c005856f000e0e943668e21034a317c00a804707324a7a003c0130016005c1d2856f03ba077c1d8801d009a0b64010800505fa0d2c19b8d2d199a35440038bd71a62056c01880e903da39bc0088d54803b0074002802d0015007600980f71fae006e1d4800a802b3c3403840138d56011c35483a5173e2cb41cc836a80170e9400583a501be005407b8012802b006c00b83a5000a1b340008047004a18547eb8377002a0d8c48f840d0259006e009802300360bcc872801d09fa140413b8345012a03f41b9402380360b1c00b401b8032006c01080048037008c00c800505b2005c1d285730d9a0bcc92582f9006a3af472a8f0d0056006c16492ef00ee1a4c0fe8139074604bc075874f01aa0e6c4c4402380320014070801c80334e3402f4017802e009c02f82a70009005e01483a501be00a401180171d7a3c3400c81a30ffa049a014c029005b0ea471c4029800a008c01380f70091009e35587fb0eaa2cb2011c0230026008400283a5075e013407a80a527e63bc473e40238752004a010c6ab074a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27609 : (runProg 6 (evenMask 217) (s27609,get4 s27609 0) p27609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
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
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h46 h47 h64 h78 h91 h95 h96 h106 h109 h114 h120 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27609 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3971,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z914 u114 114),Z5005,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u4 Z1828 4),Z6886,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2759 53),Z7695,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4236,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1107,(R Z5813 u120 120),Z1107,Z1107⟩,⟨Z2022,Z7072,Z2022,Z2022⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z377 68),(R (R Z4742 u14 14) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1299,Z6178,Z1299,Z1299⟩,⟨Z2235,(R (R Z7262 u47 47) u95 95),Z2235,Z2235⟩,Z3390⟩,⟨⟨Z615,(R (R Z4844 u14 14) u78 78),Z615,Z615⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6498 u95 95),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7441 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4008 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,Z5192,Z970,Z970⟩,⟨(R u68 Z1864 68),(R Z6929 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2821 53),(R (R Z7788 u47 47) u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4398 u114 114),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1127,Z5958,Z1127,Z1127⟩,⟨Z2050,(R Z7119 u95 95),Z2050,Z2050⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4761 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,Z6254,Z1336,Z1336⟩,⟨(R u106 Z2269 106),Z7305,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3472⟩,⟨⟨Z716,(R (R (R Z4870 u14 14) u78 78) u114 114),Z716,Z716⟩,⟨(R u96 Z1644 96),(R Z6594 u95 95),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2663,Z7472,Z2663,Z2663⟩,Z3763⟩⟩,⟨⟨⟨Z88,(R (R (R Z4034 u14 14) u78 78) u120 120),Z88,Z88⟩,⟨(R u68 Z1010 68),Z5366,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u46 Z1942 46),(R Z6973 u95 95),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u57 Z2921 57)⟩,⟨⟨Z303,Z4546,Z303,Z303⟩,⟨Z1174,Z6030,Z1174,Z1174⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7170 u47 47),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R Z3237 u47 47)⟩,⟨⟨Z523,(R (R (R Z4780 u14 14) u78 78) u120 120),Z523,Z523⟩,⟨(R (R u91 Z1393 91) u95 95),Z6322,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2434,(R Z7365 u95 95),Z2434,Z2434⟩,Z3546⟩,⟨⟨(R Z755 u95 95),(R (R (R Z4886 u14 14) u78 78) u124 124),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u65 Z1700 65),Z6726,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z7528 u47 47),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4106 u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),(R (R Z5573 u114 114) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,Z7029,Z1984,Z1984⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z339 4),(R Z4686 u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1219 96),Z6102,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R u106 Z2188 106) u110 110),Z7203,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3352⟩,⟨⟨(R u4 Z561 4),(R (R Z4814 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1470,Z6402,Z1470,Z1470⟩,⟨Z2485,Z7406,Z2485,Z2485⟩,Z3633⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4902 u14 14) u78 78) u124 124),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1796,Z6787,Z1796,Z1796⟩,⟨(R u117 Z2741 117),Z7633,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3982 u14 14) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z938 u27 27),(R Z5036 u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1836 4),(R Z6898 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2763 53),Z7721,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4250,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1115,(R Z5843 u120 120),Z1115,Z1115⟩,⟨Z2026,Z7083,Z2026,Z2026⟩,(R u57 Z3013 57)⟩,⟨⟨Z387,(R (R Z4746 u14 14) u78 78),Z387,Z387⟩,⟨Z1310,(R Z6198 u95 95),Z1310,Z1310⟩,⟨Z2239,(R Z7275 u47 47),Z2239,Z2239⟩,Z3417⟩,⟨⟨Z639,(R (R Z4848 u14 14) u78 78),Z639,Z639⟩,⟨Z1533,Z6526,Z1533,Z1533⟩,⟨Z2582,Z7448,Z2582,Z2582⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),Z5247,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),(R Z6937 u95 95),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2845 117),Z7821,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4470,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1132,Z5974,Z1132,Z1132⟩,⟨Z2058,Z7131,Z2058,Z2058⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z4765 u14 14) u78 78) u124 124),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1340,Z6274,Z1340,Z1340⟩,⟨(R u106 Z2281 106),(R Z7334 u95 95),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3491⟩,⟨⟨Z732,(R (R Z4874 u14 14) u78 78),Z732,Z732⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6634,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2668,Z7481,Z2668,Z2668⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4038 u14 14) u78 78) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5390 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1962,Z6986,Z1962,Z1962⟩,(R u57 Z2928 57)⟩,⟨⟨Z315,(R Z4622 u109 109),Z315,Z315⟩,⟨(R Z1179 u95 95),Z6046,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2164 106),(R Z7179 u95 95),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3263 u95 95)⟩,⟨⟨(R u91 Z531 91),(R (R Z4785 u14 14) u78 78),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1420 u32 32),(R Z6340 u47 47),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2445,Z7375,Z2445,Z2445⟩,Z3583⟩,⟨⟨Z765,(R (R (R (R Z4890 u14 14) u78 78) u114 114) u120 120),Z765,Z765⟩,⟨(R Z1736 u42 42),Z6742,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2721 53),Z7540,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4142,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1070,Z5661,Z1070,Z1070⟩,⟨(R Z2003 u47 47),Z7042,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z346 4),(R Z4714 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),Z6118,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2210 u47 47),(R Z7224 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3359⟩,⟨⟨(R u68 Z574 68),(R (R Z4819 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1479,Z6426,Z1479,Z1479⟩,⟨(R u128 Z2490 128),Z7421,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3641⟩,⟨⟨(R u65 Z845 65),Z4930,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,Z6800,Z1803,Z1803⟩,⟨(R u117 Z2745 117),(R Z7649 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3987 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z948 91),(R (R Z5044 u114 114) u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1851 68),Z6905,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2805 u114 114) u120 120),Z7754,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z208 65),Z4286,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1119,(R (R Z5858 u114 114) u120 120),Z1119,Z1119⟩,⟨Z2030,Z7089,Z2030,Z2030⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4750 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1320,(R Z6222 u47 47),Z1320,Z1320⟩,⟨Z2247,(R Z7284 u47 47),Z2247,Z2247⟩,Z3424⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4853 u14 14) u78 78) u114 114),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1544,Z6562,Z1544,Z1544⟩,⟨Z2634,(R Z7455 u95 95),Z2634,Z2634⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4023 u14 14) u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),Z5263,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),Z6944,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2878⟩,⟨⟨(R Z275 u78 78),(R Z4490 u114 114),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1146,Z5990,Z1146,Z1146⟩,⟨(R Z2077 u120 120),(R (R Z7142 u47 47) u95 95),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u106 Z476 106),(R (R Z4770 u14 14) u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1377 91),Z6294,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2321 u47 47),(R Z7350 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3500⟩,⟨⟨Z740,(R (R (R Z4878 u14 14) u78 78) u109 109),Z740,Z740⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z6661 u47 47),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2673,(R Z7503 u95 95),Z2673,Z2673⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4042 u14 14) u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),Z5417,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1971 u110 110),(R (R Z7006 u47 47) u95 95),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2933 121)⟩,⟨⟨Z327,(R Z4652 u114 114),Z327,Z327⟩,⟨Z1186,Z6062,Z1186,Z1186⟩,⟨(R u106 Z2177 106),Z7188,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨Z541,(R (R (R Z4791 u14 14) u78 78) u109 109),Z541,Z541⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6358,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R Z2449 u109 109),(R Z7389 u47 47),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3591⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R (R Z4894 u14 14) u78 78) u120 120),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R Z1761 u114 114),Z6759,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2732 53),Z7555,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4167 u114 114),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1090,(R (R Z5695 u114 114) u124 124),Z1090,Z1090⟩,⟨Z2010,Z7051,Z2010,Z2010⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z353 4),(R Z4726 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),(R Z6134 u95 95),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,Z7236,Z2220,Z2220⟩,Z3376⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4823 u14 14) u78 78) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1497 u95 95),Z6450,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u128 Z2500 128),Z7427,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3649⟩,⟨⟨Z882,Z4938,Z882,Z882⟩,⟨Z1814,Z6823,Z1814,Z1814⟩,⟨(R u117 Z2750 117),Z7661,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3995 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,(R Z5085 u124 124),Z956,Z956⟩,⟨(R u68 Z1859 68),Z6915,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2810 53),(R (R Z7773 u47 47) u95 95),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4302 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1123,(R Z5866 u124 124),Z1123,Z1123⟩,⟨Z2038,(R Z7109 u95 95),Z2038,Z2038⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4756 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,Z6238,Z1328,Z1328⟩,⟨(R Z2264 u42 42),(R Z7298 u95 95),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3430⟩,⟨⟨Z708,(R (R Z4857 u14 14) u78 78),Z708,Z708⟩,⟨Z1569,(R Z6582 u95 95),Z1569,Z1569⟩,⟨Z2658,Z7462,Z2658,Z2658⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4027 u14 14) u78 78) u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z5352,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u46 Z1926 46),Z6965,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u57 Z2914 57)⟩,⟨⟨(R Z280 u78 78),(R Z4502 u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1158,Z6010,Z1158,Z1158⟩,⟨(R Z2082 u120 120),Z7156,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4776 u14 14) u78 78) u109 109),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R u91 Z1389 91) u95 95),Z6310,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u46 Z2362 46),Z7357,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3531⟩,⟨⟨Z749,(R (R (R Z4882 u14 14) u78 78) u109 109),Z749,Z749⟩,⟨(R u65 Z1689 65),Z6682,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2683,Z7516,Z2683,Z2683⟩,Z3805⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4046 u14 14) u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),Z5535,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1975 u110 110),Z7020,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2937 121)⟩,⟨⟨Z332,(R Z4676 u114 114),Z332,Z332⟩,⟨(R Z1203 u32 32),Z6078,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z7193 u95 95),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,Z3331⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1450,Z6378,Z1450,Z1450⟩,⟨(R u46 Z2465 46),Z7400,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3611⟩,⟨⟨(R u96 Z792 96),(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1787,Z6777,Z1787,Z1787⟩,⟨(R u117 Z2737 117),Z7576,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4182,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1101,(R Z5704 u120 120),Z1101,Z1101⟩,⟨Z2014,(R Z7065 u47 47),Z2014,Z2014⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u68 Z367 68),(R (R Z4735 u14 14) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),(R Z6158 u47 47),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,(R Z7245 u47 47),Z2225,Z2225⟩,Z3384⟩,⟨⟨(R u68 Z590 68),(R (R Z4840 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1505,Z6474,Z1505,Z1505⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7432,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3683⟩,⟨⟨Z895,Z4972,Z895,Z895⟩,⟨Z1818,Z6869,Z1818,Z1818⟩,⟨(R u53 Z2755 53),(R Z7679 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3976 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z915 u114 114),Z5022,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u4 Z1831 4),Z6889,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2760 53),(R (R Z7702 u47 47) u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z175,(R Z4238 u120 120),Z175,Z175⟩,⟨Z1110,(R (R Z5823 u109 109) u114 114),Z1110,Z1110⟩,⟨Z2023,Z7076,Z2023,Z2023⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4743 u14 14) u78 78) u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1300,Z6182,Z1300,Z1300⟩,⟨Z2236,(R Z7263 u95 95),Z2236,Z2236⟩,Z3412⟩,⟨⟨Z618,(R (R (R Z4845 u14 14) u78 78) u120 120),Z618,Z618⟩,⟨(R u96 Z1527 96),(R Z6500 u95 95),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7442,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4013 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R Z5202 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z6930,Z1871,Z1871⟩,⟨(R u53 Z2822 53),(R (R Z7794 u47 47) u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4406 u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1128,Z5962,Z1128,Z1128⟩,⟨Z2052,Z7122,Z2052,Z2052⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z436,(R (R (R Z4762 u14 14) u78 78) u114 114),Z436,Z436⟩,⟨Z1337,(R Z6260 u95 95),Z1337,Z1337⟩,⟨(R u106 Z2270 106),Z7309,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3475⟩,⟨⟨Z717,(R (R Z4871 u14 14) u78 78),Z717,Z717⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6606,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2665,(R Z7476 u47 47),Z2665,Z2665⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4035 u14 14) u78 78) u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5367 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1951,Z6976,Z1951,Z1951⟩,(R u57 Z2922 57)⟩,⟨⟨Z304,(R Z4606 u120 120),Z304,Z304⟩,⟨(R Z1176 u95 95),Z6034,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7173,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u91 Z525 91),(R (R (R Z4781 u14 14) u78 78) u124 124),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1394,Z6326,Z1394,Z1394⟩,⟨Z2435,(R (R Z7367 u47 47) u95 95),Z2435,Z2435⟩,Z3550⟩,⟨⟨(R Z756 u95 95),(R (R Z4887 u14 14) u78 78),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1706,Z6731,Z1706,Z1706⟩,⟨(R (R Z2716 u114 114) u124 124),Z7529,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4114,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),Z5586,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1998 u47 47),(R Z7034 u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z340 4),(R Z4690 u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1222 96),Z6106,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2189,Z7204,Z2189,Z2189⟩,Z3353⟩,⟨⟨(R u4 Z563 4),(R (R Z4815 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1471,Z6410,Z1471,Z1471⟩,⟨(R u128 Z2486 128),(R Z7408 u47 47),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3635⟩,⟨⟨(R u1 Z814 1),(R (R Z4903 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,Z6788,Z1797,Z1797⟩,⟨(R u117 Z2742 117),(R Z7634 u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3984 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,Z5037,Z940,Z940⟩,⟨(R u4 Z1837 4),Z6899,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2787 117),(R Z7733 u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4258,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1116,(R (R Z5854 u114 114) u124 124),Z1116,Z1116⟩,⟨Z2027,Z7084,Z2027,Z2027⟩,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4747 u14 14) u78 78) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1313,Z6206,Z1313,Z1313⟩,⟨Z2240,Z7278,Z2240,Z2240⟩,Z3418⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4850 u14 14) u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u96 Z1537 96),(R Z6534 u95 95),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2585,(R Z7450 u47 47),Z2585,Z2585⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),Z5251,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),Z6940,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2846 117),(R Z7834 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z257,Z4478,Z257,Z257⟩,⟨Z1134,Z5978,Z1134,Z1134⟩,⟨Z2060,(R Z7134 u47 47),Z2060,Z2060⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z464 u42 42),(R (R Z4766 u14 14) u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1369 91),(R Z6282 u47 47),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2293 u124 124),Z7337,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3493⟩,⟨⟨Z735,(R (R Z4875 u14 14) u78 78),Z735,Z735⟩,⟨(R u96 Z1649 96),(R Z6642 u47 47),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2670,(R Z7486 u47 47),Z2670,Z2670⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4039 u14 14) u78 78) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1018,(R Z5399 u120 120),Z1018,Z1018⟩,⟨Z1963,Z6987,Z1963,Z1963⟩,(R u57 Z2929 57)⟩,⟨⟨Z317,(R (R Z4626 u109 109) u114 114),Z317,Z317⟩,⟨(R Z1180 u95 95),Z6050,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2166 106),Z7182,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨Z532,(R (R Z4787 u14 14) u78 78),Z532,Z532⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6342,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2446,Z7383,Z2446,Z2446⟩,Z3585⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R (R Z4891 u14 14) u78 78) u114 114) u124 124),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1739,(R Z6745 u47 47),Z1739,Z1739⟩,⟨(R u53 Z2725 53),Z7550,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4154,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1076,(R (R Z5684 u109 109) u124 124),Z1076,Z1076⟩,⟨Z2005,(R Z7044 u95 95),Z2005,Z2005⟩,Z2946⟩,⟨⟨(R u4 Z347 4),(R Z4718 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6122,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2212 u47 47),Z7227,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3372⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4820 u14 14) u78 78) u114 114),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1481,Z6430,Z1481,Z1481⟩,⟨(R u128 Z2497 128),Z7423,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3642⟩,⟨⟨(R u65 Z849 65),(R Z4934 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R Z6803 u47 47),Z1805,Z1805⟩,⟨(R u117 Z2747 117),Z7650,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3988 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z950,(R Z5045 u114 114),Z950,Z950⟩,⟨(R u68 Z1853 68),(R Z6908 u95 95),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2807 53),(R Z7756 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4290 u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1120,(R (R Z5860 u114 114) u124 124),Z1120,Z1120⟩,⟨Z2032,Z7093,Z2032,Z2032⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4751 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,(R Z6224 u47 47),Z1322,Z1322⟩,⟨Z2248,(R Z7290 u47 47),Z2248,Z2248⟩,Z3425⟩,⟨⟨Z705,(R (R Z4854 u14 14) u78 78),Z705,Z705⟩,⟨(R Z1551 u78 78),(R Z6577 u95 95),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2635,(R Z7456 u95 95),Z2635,Z2635⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4024 u14 14) u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),Z5293,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),Z6947,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R Z2880 u64 64)⟩,⟨⟨(R Z276 u78 78),Z4494,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1151,(R Z5994 u95 95),Z1151,Z1151⟩,⟨(R Z2079 u120 120),(R Z7143 u95 95),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u106 Z482 106),(R (R Z4772 u14 14) u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1381 91),Z6298,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 Z2350 46),Z7351,(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3501⟩,⟨⟨Z742,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),Z742,Z742⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z6662 u47 47),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2677,(R Z7509 u47 47),Z2677,Z2677⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4043 u14 14) u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),Z5521,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1972 u110 110),(R Z7007 u95 95),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2934 121)⟩,⟨⟨Z328,(R Z4658 u120 120),Z328,Z328⟩,⟨Z1192,(R Z6066 u95 95),Z1192,Z1192⟩,⟨(R u106 Z2178 106),Z7190,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3319⟩,⟨⟨Z546,(R (R Z4792 u14 14) u78 78),Z546,Z546⟩,⟨(R u96 Z1431 96),Z6362,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2450 u109 109),Z7390,(R Z2450 u109 109),(R Z2450 u109 109)⟩,Z3594⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4895 u14 14) u78 78) u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1765,(R Z6761 u47 47),Z1765,Z1765⟩,⟨(R u53 Z2734 53),Z7567,(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4171,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1093,(R Z5696 u114 114),Z1093,Z1093⟩,⟨Z2011,(R Z7059 u95 95),Z2011,Z2011⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z361 68),Z4732,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6142,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2221,Z7241,Z2221,Z2221⟩,Z3378⟩,⟨⟨(R u68 Z586 68),(R (R Z4824 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1498,(R Z6458 u95 95),Z1498,Z1498⟩,⟨(R Z2502 u110 110),Z7428,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3651⟩,⟨⟨Z885,Z4945,Z885,Z885⟩,⟨Z1815,Z6827,Z1815,Z1815⟩,⟨(R u117 Z2751 117),Z7673,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3996 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z958 91),Z5087,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1860 68),Z6917,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2817 53),(R Z7782 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4306,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1124,(R Z5867 u124 124),Z1124,Z1124⟩,⟨Z2040,Z7112,Z2040,Z2040⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z4757 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1329,Z6242,Z1329,Z1329⟩,⟨(R Z2266 u42 42),Z7301,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3469⟩,⟨⟨Z710,(R (R Z4858 u14 14) u78 78),Z710,Z710⟩,⟨Z1573,(R Z6584 u95 95),Z1573,Z1573⟩,⟨Z2659,Z7463,Z2659,Z2659⟩,Z3745⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4028 u14 14) u78 78) u114 114),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5355 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u46 Z1935 46),(R Z6968 u47 47),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u57 Z2916 57)⟩,⟨⟨Z281,Z4506,Z281,Z281⟩,⟨Z1161,(R Z6017 u47 47),Z1161,Z1161⟩,⟨Z2083,Z7158,Z2083,Z2083⟩,(R Z3233 u64 64)⟩,⟨⟨Z515,(R (R Z4777 u14 14) u78 78),Z515,Z515⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z6314 u95 95),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u46 (R (R Z2374 u14 14) u42 42) 46),(R Z7359 u47 47),(R u46 (R (R Z2374 u14 14) u42 42) 46),(R u46 (R (R Z2374 u14 14) u42 42) 46)⟩,Z3534⟩,⟨⟨(R Z752 u95 95),(R (R (R Z4883 u14 14) u78 78) u114 114),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u65 Z1692 65),(R Z6702 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2684,Z7520,Z2684,Z2684⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4047 u14 14) u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),(R Z5538 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1976 u110 110),Z7022,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2938 121)⟩,⟨⟨Z333,(R (R Z4678 u114 114) u120 120),Z333,Z333⟩,⟨(R u96 Z1210 96),Z6082,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R u106 Z2185 106) u110 110),Z7196,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z3337⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1453,Z6382,Z1453,Z1453⟩,⟨(R u46 Z2467 46),Z7401,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3613⟩,⟨⟨(R u96 Z794 96),(R (R (R Z4899 u14 14) u78 78) u120 120),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1788,Z6781,Z1788,Z1788⟩,⟨(R u117 Z2738 117),Z7586,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4186,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1103,Z5736,Z1103,Z1103⟩,⟨Z2016,Z7068,Z2016,Z2016⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z371 68),(R (R Z4737 u14 14) u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),Z6162,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,Z7246,Z2228,Z2228⟩,Z3385⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4841 u14 14) u78 78) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1507,(R Z6482 u47 47),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7434,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3684⟩,⟨⟨Z901,Z4991,Z901,Z901⟩,⟨(R u4 Z1822 4),Z6872,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2756 53),(R Z7688 u95 95),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3979 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z916 u114 114),(R Z5023 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u4 Z1833 4),(R Z6892 u95 95),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2761 53),(R Z7703 u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4239 u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1113,(R Z5838 u114 114),Z1113,Z1113⟩,⟨Z2024,(R Z7079 u47 47),Z2024,Z2024⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z379 68),(R (R Z4744 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1302,Z6186,Z1302,Z1302⟩,⟨Z2237,(R Z7269 u47 47),Z2237,Z2237⟩,Z3413⟩,⟨⟨Z619,(R (R (R Z4846 u14 14) u78 78) u124 124),Z619,Z619⟩,⟨(R u96 Z1528 96),Z6510,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2576,(R Z7444 u95 95),Z2576,Z2576⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4015 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R Z5204 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z6934,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2843 117),Z7801,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z251,(R Z4407 u120 120),Z251,Z251⟩,⟨Z1129,Z5966,Z1129,Z1129⟩,⟨Z2055,Z7126,Z2055,Z2055⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z440,(R (R Z4763 u14 14) u78 78),Z440,Z440⟩,⟨Z1338,Z6266,Z1338,Z1338⟩,⟨(R u106 Z2272 106),(R Z7317 u47 47),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3488⟩,⟨⟨Z719,(R (R (R Z4872 u14 14) u78 78) u120 120),Z719,Z719⟩,⟨(R u96 Z1646 96),Z6622,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2666,Z7477,Z2666,Z2666⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4036 u14 14) u78 78) u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),Z5368,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1954,(R Z6979 u47 47),Z1954,Z1954⟩,(R u57 Z2926 57)⟩,⟨⟨Z306,(R Z4607 u120 120),Z306,Z306⟩,⟨(R Z1177 u95 95),Z6038,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2123 121),Z7176,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u128 Z3243 128)⟩,⟨⟨Z526,(R (R Z4782 u14 14) u78 78),Z526,Z526⟩,⟨(R (R Z1415 u27 27) u32 32),Z6330,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2436,(R Z7368 u95 95),Z2436,Z2436⟩,Z3566⟩,⟨⟨(R Z757 u95 95),(R (R Z4888 u14 14) u78 78),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z1712,Z6733,Z1712,Z1712⟩,⟨(R (R Z2717 u120 120) u124 124),(R (R Z7536 u47 47) u95 95),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4126,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R Z5657 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2000,Z7038,Z2000,Z2000⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z341 4),(R Z4695 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1231 u120 120),Z6110,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2191,(R Z7212 u47 47),Z2191,Z2191⟩,Z3355⟩,⟨⟨(R u4 Z564 4),(R (R Z4817 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1472,(R Z6414 u95 95),Z1472,Z1472⟩,⟨(R u128 Z2488 128),Z7409,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3637⟩,⟨⟨(R u65 Z840 65),Z4904,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,(R Z6790 u47 47),Z1799,Z1799⟩,⟨(R u117 Z2743 117),(R Z7640 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3985 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z941 u27 27),Z5040,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1838 4),Z6901,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2788 117),(R (R Z7738 u47 47) u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4272,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1117,(R Z5855 u114 114),Z1117,Z1117⟩,⟨Z2028,(R Z7086 u95 95),Z2028,Z2028⟩,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4748 u14 14) u78 78) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1316,Z6210,Z1316,Z1316⟩,⟨Z2241,(R Z7280 u47 47),Z2241,Z2241⟩,Z3420⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z4851 u14 14) u78 78) u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u96 Z1539 96),Z6546,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2613,Z7451,Z2613,Z2613⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4021 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R Z5254 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),Z6941,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2847 117),Z7835,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z264,(R Z4482 u109 109),Z264,Z264⟩,⟨Z1135,Z5982,Z1135,Z1135⟩,⟨Z2067,Z7135,Z2067,Z2067⟩,Z3158⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4767 u14 14) u78 78),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1375 91),(R Z6284 u47 47),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u46 Z2300 46),(R Z7340 u47 47),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3495⟩,⟨⟨Z736,(R (R (R Z4876 u14 14) u78 78) u109 109),Z736,Z736⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6646,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2671,Z7501,Z2671,Z2671⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,Z5401,Z1023,Z1023⟩,⟨Z1966,(R Z6989 u47 47),Z1966,Z1966⟩,(R u121 Z2930 121)⟩,⟨⟨Z321,(R (R Z4634 u109 109) u120 120),Z321,Z321⟩,⟨(R Z1181 u95 95),Z6054,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2171 106),(R Z7185 u47 47),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u91 Z535 91),(R (R Z4788 u14 14) u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1422 91),Z6350,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2447,(R Z7385 u47 47),Z2447,Z2447⟩,Z3586⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4892 u14 14) u78 78) u114 114),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u106 Z1743 106),Z6749,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2728 53),Z7552,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4158 u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1087,(R Z5693 u114 114),Z1087,Z1087⟩,⟨Z2007,Z7047,Z2007,Z2007⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z351 4),(R Z4719 u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),Z6126,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2215 u47 47),(R Z7229 u95 95),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3373⟩,⟨⟨(R u68 Z580 68),(R (R Z4821 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1495 u95 95),(R Z6438 u47 47),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2498,(R Z7425 u95 95),Z2498,Z2498⟩,Z3644⟩,⟨⟨(R u65 Z851 65),Z4935,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,Z6804,Z1808,Z1808⟩,⟨(R u117 Z2748 117),(R (R Z7657 u47 47) u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3993 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z952 91),(R Z5048 u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1854 68),Z6910,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2808 53),Z7757,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4296,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1121,(R (R Z5861 u114 114) u124 124),Z1121,Z1121⟩,⟨Z2033,Z7107,Z2033,Z2033⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4752 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1325,Z6226,Z1325,Z1325⟩,⟨Z2250,Z7295,Z2250,Z2250⟩,Z3427⟩,⟨⟨Z706,(R (R (R Z4855 u14 14) u78 78) u120 120),Z706,Z706⟩,⟨Z1567,(R Z6578 u95 95),Z1567,Z1567⟩,⟨Z2639,(R (R Z7458 u47 47) u95 95),Z2639,Z2639⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4025 u14 14) u78 78) u114 114),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R Z5294 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1919 u109 109),(R Z6956 u47 47),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R Z2881 u64 64)⟩,⟨⟨Z277,(R Z4498 u120 120),Z277,Z277⟩,⟨Z1153,Z6002,Z1153,Z1153⟩,⟨(R Z2080 u120 120),Z7146,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z487 u78 78),(R (R Z4773 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1387 91),Z6302,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 Z2351 46),(R Z7353 u95 95),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3505⟩,⟨⟨Z744,(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124),Z744,Z744⟩,⟨(R u1 Z1663 1),Z6666,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2678,Z7510,Z2678,Z2678⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4044 u14 14) u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1041 53),Z5525,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1973,Z7014,Z1973,Z1973⟩,(R u121 Z2935 121)⟩,⟨⟨Z329,(R Z4659 u120 120),Z329,Z329⟩,⟨Z1195,Z6074,Z1195,Z1195⟩,⟨(R u106 Z2182 106),Z7191,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3321⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4793 u14 14) u78 78) u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1447,(R Z6366 u95 95),Z1447,Z1447⟩,⟨(R Z2451 u109 109),(R Z7395 u47 47),(R Z2451 u109 109),(R Z2451 u109 109)⟩,Z3596⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4896 u14 14) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1771,Z6762,Z1771,Z1771⟩,⟨(R u53 Z2735 53),Z7568,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4174 u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1098,(R Z5698 u120 120),Z1098,Z1098⟩,⟨Z2012,Z7061,Z2012,Z2012⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z365 68),(R (R Z4733 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6146,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2222,Z7242,Z2222,Z2222⟩,Z3380⟩,⟨⟨(R u68 Z587 68),(R (R Z4825 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1499 u95 95),Z6466,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2507,Z7429,Z2507,Z2507⟩,Z3680⟩,⟨⟨Z887,Z4947,Z887,Z887⟩,⟨Z1816,Z6833,Z1816,Z1816⟩,⟨(R u117 Z2752 117),(R Z7675 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4003 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z961 91),Z5114,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1862 68),Z6920,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2818 53),(R (R Z7784 u47 47) u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z225,Z4310,Z225,Z225⟩,⟨Z1125,(R (R Z5869 u120 120) u124 124),Z1125,Z1125⟩,⟨Z2044,(R Z7115 u47 47),Z2044,Z2044⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z4759 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1331,Z6246,Z1331,Z1331⟩,⟨Z2267,Z7302,Z2267,Z2267⟩,Z3470⟩,⟨⟨Z711,(R (R (R Z4868 u14 14) u78 78) u109 109),Z711,Z711⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z6589 u47 47) u95 95),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2660,Z7466,Z2660,Z2660⟩,Z3746⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4031 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),Z5356,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,Z6971,Z1937,Z1937⟩,(R u57 Z2918 57)⟩,⟨⟨Z301,Z4526,Z301,Z301⟩,⟨Z1165,(R Z6018 u47 47),Z1165,Z1165⟩,⟨(R u57 Z2095 57),(R Z7160 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4778 u14 14) u78 78) u114 114),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1391 91),(R Z6316 u95 95),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2432,Z7360,Z2432,Z2432⟩,Z3540⟩,⟨⟨Z753,(R (R Z4884 u14 14) u78 78),Z753,Z753⟩,⟨(R u65 Z1694 65),Z6716,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z7522 u95 95),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4048 u14 14) u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),(R Z5568 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1977,(R Z7024 u47 47),Z1977,Z1977⟩,(R u121 Z2939 121)⟩,⟨⟨Z334,(R (R Z4679 u114 114) u120 120),Z334,Z334⟩,⟨(R u96 Z1213 96),(R Z6090 u47 47),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2186 106),(R Z7199 u47 47),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3341⟩,⟨⟨(R u4 Z557 4),(R (R Z4797 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1464,(R Z6390 u47 47),Z1464,Z1464⟩,⟨(R u46 Z2469 46),(R Z7402 u95 95),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3620⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1789,Z6782,Z1789,Z1789⟩,⟨(R u117 Z2739 117),(R (R Z7602 u47 47) u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4187,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1104,(R (R Z5740 u114 114) u124 124),Z1104,Z1104⟩,⟨Z2018,Z7070,Z2018,Z2018⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u68 Z372 68),(R (R Z4739 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1288,Z6170,Z1288,Z1288⟩,⟨Z2230,(R Z7248 u95 95),Z2230,Z2230⟩,Z3386⟩,⟨⟨Z595,(R (R Z4842 u14 14) u78 78),Z595,Z595⟩,⟨Z1509,Z6486,Z1509,Z1509⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7436,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3689⟩,⟨⟨Z911,Z4995,Z911,Z911⟩,⟨(R u4 Z1825 4),(R Z6875 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2757 53),Z7691,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3980 u14 14) u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z917,(R (R Z5030 u109 109) u114 114),Z917,Z917⟩,⟨(R u4 Z1834 4),Z6893,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2762 53),(R Z7720 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4246,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1114,(R (R Z5839 u114 114) u120 120),Z1114,Z1114⟩,⟨Z2025,Z7080,Z2025,Z2025⟩,(R u57 Z3011 57)⟩,⟨⟨Z384,(R (R (R Z4745 u14 14) u78 78) u114 114),Z384,Z384⟩,⟨Z1305,Z6194,Z1305,Z1305⟩,⟨Z2238,Z7272,Z2238,Z2238⟩,Z3415⟩,⟨⟨Z637,(R (R Z4847 u14 14) u78 78),Z637,Z637⟩,⟨(R u96 Z1530 96),Z6514,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2581,Z7447,Z2581,Z2581⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4016 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R Z5205 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),Z6935,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2844 117),Z7806,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z253 u14 14),Z4414,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1130,Z5970,Z1130,Z1130⟩,⟨Z2056,(R Z7128 u95 95),Z2056,Z2056⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4764 u14 14) u78 78) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1339,Z6270,Z1339,Z1339⟩,⟨(R u106 Z2279 106),Z7330,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3489⟩,⟨⟨Z722,(R (R (R Z4873 u14 14) u78 78) u124 124),Z722,Z722⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6630,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2667,(R Z7480 u47 47),Z2667,Z2667⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4037 u14 14) u78 78) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5370 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1957,Z6980,Z1957,Z1957⟩,(R u57 Z2927 57)⟩,⟨⟨Z310,Z4614,Z310,Z310⟩,⟨Z1178,Z6042,Z1178,Z1178⟩,⟨(R u121 Z2125 121),Z7178,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u128 Z3245 128)⟩,⟨⟨(R u91 Z529 91),(R (R Z4783 u14 14) u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1418 u27 27),(R Z6338 u47 47),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2444,Z7371,Z2444,Z2444⟩,Z3582⟩,⟨⟨Z758,(R (R (R Z4889 u14 14) u78 78) u114 114),Z758,Z758⟩,⟨(R Z1734 u42 42),Z6734,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z7537 u95 95),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4134,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),(R Z5660 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2001 u47 47),Z7041,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z345 4),Z4704,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,Z6114,Z1235,Z1235⟩,⟨Z2198,Z7213,Z2198,Z2198⟩,Z3357⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4818 u14 14) u78 78) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1473,Z6422,Z1473,Z1473⟩,⟨Z2489,(R Z7420 u47 47),Z2489,Z2489⟩,Z3639⟩,⟨⟨(R u65 Z843 65),Z4914,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,Z6791,Z1802,Z1802⟩,⟨(R u117 Z2744 117),Z7641,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3986 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z942 u27 27),(R Z5042 u114 114),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1848 68),Z6902,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2789 117),(R Z7739 u95 95),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4282 u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1118,(R Z5856 u114 114),Z1118,Z1118⟩,⟨Z2029,Z7087,Z2029,Z2029⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4749 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,Z6214,Z1317,Z1317⟩,⟨Z2242,Z7281,Z2242,Z2242⟩,Z3422⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4852 u14 14) u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u96 Z1541 96),Z6550,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2623,(R Z7453 u95 95),Z2623,Z2623⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4022 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),Z5261,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),(R Z6943 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2848 117),(R Z7840 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z270,Z4486,Z270,Z270⟩,⟨Z1137,Z5986,Z1137,Z1137⟩,⟨Z2071,(R Z7139 u95 95),Z2071,Z2071⟩,(R Z3180 u64 64)⟩,⟨⟨(R u106 Z470 106),(R (R Z4768 u14 14) u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1376 91),Z6286,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u46 Z2304 46),Z7341,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3498⟩,⟨⟨Z738,(R (R (R (R Z4877 u14 14) u78 78) u109 109) u114 114),Z738,Z738⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6654,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2672,Z7502,Z2672,Z2672⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4041 u14 14) u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5404 u114 114) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1969,Z6999,Z1969,Z1969⟩,(R u121 Z2932 121)⟩,⟨⟨Z322,(R Z4650 u114 114),Z322,Z322⟩,⟨Z1182,Z6058,Z1182,Z1182⟩,⟨(R u106 Z2176 106),Z7186,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u91 Z538 91),(R (R Z4790 u14 14) u78 78),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6354,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R Z2448 u109 109),Z7386,(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3589⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R (R (R Z4893 u14 14) u78 78) u114 114),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u106 Z1749 106),Z6757,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2729 53),(R Z7554 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4166 u114 114),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1088,(R (R Z5694 u114 114) u120 120),Z1088,Z1088⟩,⟨Z2008,Z7048,Z2008,Z2008⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z352 4),(R Z4722 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1270 121),Z6130,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,(R Z7235 u47 47),Z2216,Z2216⟩,Z3375⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1496 u95 95),Z6442,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u128 Z2499 128),Z7426,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3647⟩,⟨⟨Z864,Z4936,Z864,Z864⟩,⟨Z1813,Z6821,Z1813,Z1813⟩,⟨(R u117 Z2749 117),(R Z7658 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3994 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z954 91),(R Z5054 u124 124),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1857 68),(R Z6914 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2809 53),(R Z7760 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4298 u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1122,(R Z5864 u120 120),Z1122,Z1122⟩,⟨Z2036,Z7108,Z2036,Z2036⟩,Z3072⟩,⟨⟨(R u65 Z422 65),(R (R Z4754 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1326,Z6234,Z1326,Z1326⟩,⟨Z2252,Z7297,Z2252,Z2252⟩,Z3428⟩,⟨⟨Z707,(R (R (R Z4856 u14 14) u78 78) u124 124),Z707,Z707⟩,⟨Z1568,(R Z6580 u95 95),Z1568,Z1568⟩,⟨Z2649,(R Z7459 u95 95),Z2649,Z2649⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4026 u14 14) u78 78) u114 114),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z5312,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,Z6961,Z1924,Z1924⟩,(R Z2883 u64 64)⟩,⟨⟨(R Z279 u78 78),(R Z4499 u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1155,Z6006,Z1155,Z1155⟩,⟨(R Z2081 u120 120),Z7150,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3211⟩,⟨⟨Z493,(R (R Z4775 u14 14) u78 78),Z493,Z493⟩,⟨(R (R u91 Z1388 91) u95 95),Z6306,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u46 Z2356 46),Z7356,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3527⟩,⟨⟨Z746,(R (R (R Z4881 u14 14) u78 78) u109 109),Z746,Z746⟩,⟨(R u1 Z1674 1),(R Z6678 u47 47),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2679,(R Z7513 u95 95),Z2679,Z2679⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4045 u14 14) u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1053 117),(R Z5528 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1974 u110 110),Z7017,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2936 121)⟩,⟨⟨Z330,(R Z4674 u114 114),Z330,Z330⟩,⟨Z1198,Z6077,Z1198,Z1198⟩,⟨(R (R u106 Z2183 106) u110 110),Z7192,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3325⟩,⟨⟨(R u4 Z551 4),(R (R Z4794 u14 14) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1448,Z6374,Z1448,Z1448⟩,⟨Z2454,Z7399,Z2454,Z2454⟩,Z3603⟩,⟨⟨(R u96 Z790 96),(R (R Z4897 u14 14) u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1782,(R Z6776 u47 47),Z1782,Z1782⟩,⟨(R u53 Z2736 53),(R Z7575 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4175 u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1100,(R Z5699 u124 124),Z1100,Z1100⟩,⟨Z2013,Z7062,Z2013,Z2013⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z366 68),(R (R Z4734 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6150,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2224,Z7243,Z2224,Z2224⟩,Z3382⟩,⟨⟨(R u68 Z589 68),(R (R Z4838 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1500,Z6470,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7431 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3682⟩,⟨⟨Z888,(R Z4949 u124 124),Z888,Z888⟩,⟨Z1817,(R Z6836 u47 47),Z1817,Z1817⟩,⟨(R u53 Z2754 53),Z7676,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4005 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,(R (R Z5179 u114 114) u120 120),Z966,Z966⟩,⟨(R u68 Z1863 68),(R Z6923 u95 95),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2820 53),(R Z7785 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z228,Z4374,Z228,Z228⟩,⟨Z1126,Z5954,Z1126,Z1126⟩,⟨Z2047,Z7116,Z2047,Z2047⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4760 u14 14) u78 78) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1335,Z6250,Z1335,Z1335⟩,⟨(R Z2268 u42 42),(R Z7304 u47 47),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3471⟩,⟨⟨Z713,(R (R Z4869 u14 14) u78 78),Z713,Z713⟩,⟨(R u96 Z1643 96),(R (R Z6592 u47 47) u95 95),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2661,Z7468,Z2661,Z2661⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4032 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),Z5361,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u46 Z1939 46),Z6972,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u57 Z2920 57)⟩,⟨⟨Z302,(R Z4539 u120 120),Z302,Z302⟩,⟨Z1167,Z6022,Z1167,Z1167⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7161,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R Z518 u27 27),(R (R Z4779 u14 14) u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R u91 Z1392 91) u95 95),Z6318,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2433,(R Z7364 u95 95),Z2433,Z2433⟩,Z3545⟩,⟨⟨(R Z754 u95 95),(R (R (R Z4885 u14 14) u78 78) u120 120),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u65 Z1698 65),Z6725,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),Z7525,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4050,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),(R Z5572 u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1978,(R Z7028 u47 47),Z1978,Z1978⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z335 4),(R (R Z4682 u114 114) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1216 96),Z6094,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R u106 Z2187 106) u110 110),Z7200,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3351⟩,⟨⟨(R u4 Z560 4),(R (R Z4798 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1469,Z6394,Z1469,Z1469⟩,⟨Z2472,Z7405,Z2472,Z2472⟩,Z3632⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4901 u14 14) u78 78) u124 124),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1793,Z6785,Z1793,Z1793⟩,⟨(R u117 Z2740 117),Z7621,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4226,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1105,(R (R Z5804 u114 114) u124 124),Z1105,Z1105⟩,⟨Z2021,Z7071,Z2021,Z2021⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z373 68),(R (R Z4740 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1289,Z6174,Z1289,Z1289⟩,⟨Z2233,(R Z7254 u47 47),Z2233,Z2233⟩,Z3388⟩,⟨⟨Z599,(R (R (R Z4843 u14 14) u78 78) u114 114),Z599,Z599⟩,⟨Z1518,Z6494,Z1518,Z1518⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7438,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3691⟩,⟨⟨(R Z913 u114 114),(R Z4996 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u4 Z1827 4),Z6884,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2758 53),(R Z7694 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z3959 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27609 ok27609)
