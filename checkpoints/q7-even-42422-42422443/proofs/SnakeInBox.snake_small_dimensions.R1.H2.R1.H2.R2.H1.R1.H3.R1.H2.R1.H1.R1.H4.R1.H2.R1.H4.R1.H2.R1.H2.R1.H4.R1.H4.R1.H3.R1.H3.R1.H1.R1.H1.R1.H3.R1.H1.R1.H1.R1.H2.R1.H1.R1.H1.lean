import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s37539 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 91269531746326) (lf 90117)) (node (lf 1368103) (lf 14362001436) (lf 8560172059089269456956) (lf 1368103)) (node (lf 97926681115943860034904068) (lf 125356405981236) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108541313192) (lf 140752723509296) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 11476770955) (lf 3187075) (lf 10335420442) (lf 11476770955)) (node (lf 26941189316623) (lf 963886879093735508) (lf 140751984640088) (lf 26941189316623)) (node (lf 112713566560397) (lf 9371954907919625748556) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992464) (lf 82472767504396) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013756563) (lf 918833285130780679) (lf 1153049058693939232) (lf 12013756563)) (node (lf 99517816152213) (lf 963883575726948396) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098997070630109380) (lf 9371954913417183887446) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1711436586065756268) (lf 6493974567954688507918) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 33537051025421) (lf 102265185058844) (lf 1153024870511509552) (lf 33537051025421)) (node (lf 4094074925) (lf 117659421818926) (lf 4094074925) (lf 4094074925)) (node (lf 12913288357932668993614) (lf 140752723230734) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3227927) (lf 6936714443421567451156) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3490135) (lf 1153022669743390742) (lf 1335435)) (node (lf 3288670247) (lf 139646433361948) (lf 882809986878046270) (lf 3288670247)) (node (lf 127007486189767) (lf 927843783860142138) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941707) (lf 140752723673156) (lf 1941707) (lf 1941707))) (node (node (lf 112159649513604) (lf 113258757996549) (lf 6936723457217891975200) (lf 112159649513604)) (node (lf 105015105904807) (lf 15033679968) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364581849158054887438) (lf 8486466157483194499150) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2023669) (lf 1153011673955860492) (lf 2023669) (lf 2023669))) (node (node (lf 10256777027746147745798) (lf 12483354682) (lf 1153024869706203172) (lf 10256777027746147745798)) (node (lf 4228325415) (lf 7516930092) (lf 4228325415) (lf 4228325415)) (node (lf 135804250415303) (lf 126451354222682) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544365527102) (lf 7305739393590442262542) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 105014032031895) (lf 6040158236) (lf 1044931877553176624) (lf 105014032031895)) (node (lf 1564735) (lf 138550143057966) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 1022407285701640218) (lf 843875) (lf 843875)) (node (lf 3227941) (lf 6936804515414115024916) (lf 3227941) (lf 3227941)))) (node (node (node (lf 188423) (lf 3440993) (lf 127553416003606) (lf 188423)) (node (lf 12416589993) (lf 139648580960300) (lf 8560181070686570725444) (lf 12416589993)) (node (lf 5973286981) (lf 1135009369000984634) (lf 5973286981) (lf 5973286981)) (node (lf 8389501029) (lf 1859678) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600842263877932630150) (lf 7516422149) (lf 828750297735561248) (lf 7600842263877932630150)) (node (lf 91882494582086001678942224) (lf 1008901980485435436) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843418185) (lf 126457662455886) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007157) (lf 101164465455116) (lf 2007157) (lf 2007157))) (node (node (lf 3825475609) (lf 14362001413) (lf 101166210285606) (lf 3825475609)) (node (lf 12416516248) (lf 7822230230848925761582) (lf 12416516248) (lf 12416516248)) (node (lf 103971162662587912732344344) (lf 15301738596) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249042656) (lf 108861181181966) (lf 17249042656) (lf 17249042656))) (node (node (lf 123705863954585) (lf 12080021532) (lf 8560136028093227171896) (lf 123705863954585)) (node (lf 139650796044462) (lf 112162266251316) (lf 139650796044462) (lf 139650796044462)) (node (lf 130307497435301) (lf 16845635616) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178801) (lf 8560181044298291658772) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1253509) (lf 3506539) (lf 96767358402586) (lf 1253509)) (node (lf 837765199679471754) (lf 1135009371282964538) (lf 13288325190) (lf 837765199679471754)) (node (lf 5302214667) (lf 927853680941187148) (lf 5302214667) (lf 5302214667)) (node (lf 7449927759) (lf 78074720927756) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 360453) (lf 107762877497376) (lf 11879456911)) (node (lf 12148170899) (lf 918836583665713196) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 123159530176596) (lf 14295916691) (lf 14295916691)) (node (lf 1040503) (lf 9396011020) (lf 1040503) (lf 1040503))) (node (node (lf 50031738724379) (lf 1135032459349426276) (lf 6936804530807277813808) (lf 50031738724379)) (node (lf 105015911211163) (lf 918829989012013102) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008925627771322520) (lf 15234859020) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3178765) (lf 1153003977911222292) (lf 3178765) (lf 3178765))) (node (node (lf 12013887651) (lf 112157702848540) (lf 118759604551736) (lf 12013887651)) (node (lf 1441185969645944864) (lf 9371900851529957670964) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9076870068535266394310) (lf 1022421580158320678) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3350935) (lf 84672461881366) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 7231916392896497319958) (lf 155659)) (node (lf 88859811084653856798556166) (lf 737308) (lf 1153030368875036732) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 12080513076) (lf 117111747322053) (lf 117111747322053)) (node (lf 893003) (lf 12348842040) (lf 893003) (lf 893003))) (node (node (lf 13624270987) (lf 3416479) (lf 10335535130) (lf 13624270987)) (node (lf 91276186993368266130636814) (lf 1144030864188883028) (lf 17181769832) (lf 91276186993368266130636814)) (node (lf 1062962225558880396) (lf 1035940071998275660) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312604388730732592) (lf 84671790792716) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46732801187861) (lf 98964972896308) (lf 792723699739787300) (lf 46732801187861)) (node (lf 134702591025317) (lf 113257214492716) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098995421161226388) (lf 126458199326806) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14020088513050675347516) (lf 90169483231246) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537050976269) (lf 10603937820) (lf 7969849220534656024624) (lf 33537050976269)) (node (lf 8389107757) (lf 11677679662) (lf 8389107757) (lf 8389107757)) (node (lf 53332689952801) (lf 1022418280415428628) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277083) (lf 8560027921910960783380) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3342681) (lf 103364159832086) (lf 1597603)) (node (lf 3825541157) (lf 95668115193900) (lf 1044939574134571070) (lf 3825541157)) (node (lf 127008023044291) (lf 9298086856935755857978) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958091) (lf 124807858077766) (lf 1958091) (lf 1958091))) (node (node (lf 9961593089371192508422) (lf 2953019397) (lf 6789194540624220913696) (lf 9961593089371192508422)) (node (lf 8781442908838841073806) (lf 15436333158) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532684431) (lf 9371909873022863589454) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007219) (lf 6936768482219049484300) (lf 2007219) (lf 2007219))) (node (node (lf 711652314142883974) (lf 13690830855) (lf 127554355527716) (lf 711652314142883974)) (node (lf 4228276263) (lf 15033172012) (lf 4228276263) (lf 4228276263)) (node (lf 135804116066455) (lf 139646433362010) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358887615) (lf 1153022669206519822) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 720663361889681550) (lf 138546786959388) (lf 8560262124484747264048) (lf 720663361889681550)) (node (lf 516143) (lf 7822257255745224917044) (lf 516143) (lf 516143)) (node (lf 1859779) (lf 1022425977399590938) (lf 1859779) (lf 1859779)) (node (lf 3162407) (lf 8560117993903508357140) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1237127) (lf 3391845) (lf 6493974574551758274586) (lf 1237127)) (node (lf 1400875) (lf 963865988372807726) (lf 140750642348100) (lf 1400875)) (node (lf 7047159881) (lf 125356808634426) (lf 7047159881) (lf 7047159881)) (node (lf 8389500973) (lf 127558583386206) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140973581) (lf 138546786828295) (lf 1153022670414479392) (lf 1140973581)) (node (lf 11879694480) (lf 1135002771930857516) (lf 11879694480) (lf 11879694480)) (node (lf 101553310987325458780586000) (lf 1144027563506401358) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7852564565) (lf 8560136003903971360780) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780631) (lf 737285) (lf 846767995719483430) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 98967723868206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709622509781) (lf 9372081021903331885156) (lf 123709622509781) (lf 123709622509781)) (node (lf 3416479) (lf 118756785979406) (lf 3416479) (lf 3416479))) (node (node (lf 123156108132504) (lf 927843783054671900) (lf 855785090578890808) (lf 123156108132504)) (node (lf 4228358193) (lf 927840485325258804) (lf 4228358193) (lf 4228358193)) (node (lf 9003056068993060733092) (lf 1022413883442593828) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473717) (lf 140747421122580) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1384593) (lf 3408241) (lf 7231952423892539605018) (lf 1384593)) (node (lf 33538393350157) (lf 112160789971020) (lf 1153049061244076102) (lf 33538393350157)) (node (lf 13758980291) (lf 116561923440716) (lf 13758980291) (lf 13758980291)) (node (lf 7449731119) (lf 6051198665889813790732) (lf 7449731119) (lf 7449731119))) (node (node (lf 792721505079378060) (lf 810743599364210734) (lf 8560181050895361425440) (lf 792721505079378060)) (node (lf 1482805) (lf 1008908577555300396) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 14227996756) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783975) (lf 1153049057351761932) (lf 17114783975) (lf 17114783975))) (node (node (lf 102815008776331) (lf 1144040758115811430) (lf 101166881374256) (lf 102815008776331)) (node (lf 9224218816401005428890) (lf 927837186790375470) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696388194831515674) (lf 1022399588314824718) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293453) (lf 84672327663636) (lf 3293453) (lf 3293453))) (node (node (lf 55528894341157) (lf 963883575726948380) (lf 127555697705016) (lf 55528894341157)) (node (lf 4765294659) (lf 117659824472116) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 15235072038) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473729) (lf 6936696430122569564182) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 6936804516513626652694) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 15033171996) (lf 140750105477180) (lf 127005338427555)) (node (lf 8412634141899923931268) (lf 9372080995515052818484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909355) (lf 1022421581634715708) (lf 909355) (lf 909355))) (node (node (lf 1155085) (lf 3539325) (lf 1153049058291286042) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 117658348290134) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1695823) (lf 1144026463994773580) (lf 1695823) (lf 1695823)) (node (lf 958515) (lf 6789122472035066576908) (lf 958515) (lf 958515))) (node (node (lf 83418980840616371656237060) (lf 1135006070465789957) (lf 6936804524210208047140) (lf 83418980840616371656237060)) (node (lf 9002857885867424759972) (lf 116554273030188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775720983) (lf 138552827412566) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445872513900345131196) (lf 747675609777618958) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10478020867438799912972) (lf 139648580960284) (lf 1153025970023153712) (lf 10478020867438799912972)) (node (lf 68723570810909) (lf 123156980039726) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401457250336) (lf 1022401787874983958) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178785) (lf 6789194534027151147028) (lf 3178785) (lf 3178785)))) (node (node (node (lf 303109) (lf 3473755) (lf 855766397941694486) (lf 303109)) (node (lf 7046897705) (lf 116558836432940) (lf 12751454270) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 8265105217603160948794) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056395) (lf 15234482256) (lf 2056395) (lf 2056395))) (node (node (lf 113810124972175) (lf 112159112134684) (lf 792721500716531744) (lf 113810124972175)) (node (lf 1450033) (lf 139648580960368) (lf 1450033) (lf 1450033)) (node (lf 130855776895118) (lf 13825163342) (lf 130855776895118) (lf 130855776895118)) (node (lf 2023603) (lf 792710505600253964) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 13825064967) (lf 6936768496512700645414) (lf 1253401)) (node (lf 1515577) (lf 1144040757645852716) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 125359358771296) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153061709118554302) (lf 1153024868229808142) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 855771350710796430) (lf 1008901980485435420) (lf 17181311024) (lf 855771350710796430)) (node (lf 8523341883) (lf 837768494254080052) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 1022407286104293408) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457325) (lf 103364025614356) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598041) (lf 3408231) (lf 8560009910810986151962) (lf 598041)) (node (lf 3959808043) (lf 11678236718) (lf 17181474884) (lf 3959808043)) (node (lf 14564270277) (lf 1144016568390123578) (lf 14564270277) (lf 14564270277)) (node (lf 16980484301) (lf 5903597691702104670220) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731789) (lf 1294469) (lf 846764697184600096) (lf 2214731789)) (node (lf 434227) (lf 927840484519739436) (lf 434227) (lf 434227)) (node (lf 1728595) (lf 963886874530332756) (lf 1728595) (lf 1728595)) (node (lf 16980549845) (lf 1153025967607234572) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416393365) (lf 15033171973) (lf 855775194974240806) (lf 12416393365)) (node (lf 105016045559987) (lf 7896044228741662457902) (lf 105016045559987) (lf 105016045559987)) (node (lf 123709622509721) (lf 9372081023002843512934) (lf 123709622509721) (lf 123709622509721)) (node (lf 3547567) (lf 140747018584078) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 12482723868) (lf 891813886658396216) (lf 2617548835)) (node (lf 4228259873) (lf 113261777895476) (lf 4228259873) (lf 4228259873)) (node (lf 108203214782563847118798918) (lf 90166597910564) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473719) (lf 17181081620) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646761) (lf 3506545) (lf 7010609509406131847194) (lf 1646761)) (node (lf 90673421184014633310388236) (lf 954876381304094798) (lf 770128) (lf 90673421184014633310388236)) (node (lf 927853687049044106) (lf 963882477960216652) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718415) (lf 666609716033650700) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812127763) (lf 95666438012974) (lf 1044923081460154400) (lf 1812127763)) (node (lf 33538661720085) (lf 1144016568389681196) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308434414017740820) (lf 1008923970718351446) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1024123) (lf 81373390077966) (lf 1024123) (lf 1024123))) (node (node (lf 102265185853578) (lf 138547391594608) (lf 7010609521500759752752) (lf 102265185853578)) (node (lf 4094124077) (lf 113261375242286) (lf 4094124077) (lf 4094124077)) (node (lf 69825498701915) (lf 1022418280012775438) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 6493974571253223391252) (lf 3260687) (lf 3260687))) (node (node (lf 125905424130211) (lf 13825064988) (lf 1153049060304551992) (lf 125905424130211)) (node (lf 13624729795) (lf 1035926877187555380) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227497) (lf 1022421580829409328) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227973) (lf 8560009908611962896406) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 7969822184643240591382) (lf 1597573)) (node (lf 1035923583082487942) (lf 126451354222620) (lf 127555966140476) (lf 1035923583082487942)) (node (lf 56630687948871) (lf 918836586081779770) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 1044959920737026108) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 90170691190816) (lf 81000833945388945089052676)) (node (lf 97318524477583) (lf 126454441230426) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232238784527) (lf 116562057658446) (lf 52232238784527) (lf 52232238784527)) (node (lf 811091) (lf 8560009903114404757516) (lf 811091) (lf 811091))) (node (node (lf 954846693886673028) (lf 102263507779642) (lf 8560118002699601379364) (lf 954846693886673028)) (node (lf 9002857885867424645268) (lf 117653784674348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 15033172058) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 96766553096206) (lf 2089087) (lf 2089087))) (node (node (lf 88521357582479) (lf 112155286667292) (lf 1153029268558086192) (lf 88521357582479)) (node (lf 138551150198964) (lf 9298194936729743179822) (lf 138551150198964) (lf 138551150198964)) (node (lf 140752589619360) (lf 1022435872735952918) (lf 140752589619360) (lf 140752589619360)) (node (lf 3326241) (lf 792714903646765076) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1351813) (lf 3277151) (lf 140747555340310) (lf 1351813)) (node (lf 15637749927) (lf 126454441230380) (lf 140750239809598) (lf 15637749927)) (node (lf 4899528773) (lf 9371909862027747311674) (lf 4899528773) (lf 4899528773)) (node (lf 7584194661) (lf 15235481688) (lf 7584194661) (lf 7584194661))) (node (node (lf 113811198697611) (lf 116553869918215) (lf 1153018272367902752) (lf 113811198697611)) (node (lf 7583703087) (lf 927837185984806956) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434573) (lf 123159127523406) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859795) (lf 6936804511016068513804) (lf 1859795) (lf 1859795))) (node (node (lf 5972893719) (lf 1026937272199315540) (lf 8560081975002093977638) (lf 5972893719)) (node (lf 101716906541208) (lf 17046683692) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287348821) (lf 138553498501216) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249059068) (lf 7305793436785970806798) (lf 17249059068) (lf 17249059068))) (node (node (lf 6509830173) (lf 837768490630152220) (lf 846777890384609336) (lf 6509830173)) (node (lf 140200551866543) (lf 7600977391653600460852) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307766132933) (lf 1022421579755667488) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408175) (lf 855765299369590804) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1253511) (lf 3309929) (lf 91269800181786) (lf 1253511)) (node (lf 12550791339) (lf 954865386187817018) (lf 108857960038470) (lf 12550791339)) (node (lf 5302231115) (lf 7896134317226884448332) (lf 5302231115) (lf 5302231115)) (node (lf 8523751535) (lf 6936615359831718608908) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436088337) (lf 102263507337260) (lf 104464342564896) (lf 5436088337)) (node (lf 3959840803) (lf 98963563118636) (lf 3959840803) (lf 3959840803)) (node (lf 6107586627) (lf 1035944469373599828) (lf 6107586627) (lf 6107586627)) (node (lf 16443416757) (lf 76972122832908) (lf 16443416757) (lf 16443416757))) (node (node (lf 14564139161) (lf 1144037459580928096) (lf 140748629082150) (lf 14564139161)) (node (lf 103916399648923) (lf 9371783754641110941742) (lf 103916399648923) (lf 103916399648923)) (node (lf 8265118743802991411352) (lf 139654889193596) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3227913) (lf 6789077440436839301140) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 954875276826345500) (lf 12348686392) (lf 11476967587)) (node (lf 3825606689) (lf 8412670159695316156468) (lf 3825606689) (lf 3825606689)) (node (lf 131407277777063) (lf 1044959919126413348) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440955) (lf 5903651740395191353366) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1812045835) (lf 3424627) (lf 104463939911706) (lf 1812045835)) (node (lf 1433647) (lf 1035941174596911182) (lf 140753058463824) (lf 1433647)) (node (lf 44535388872717) (lf 13690945612) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913489) (lf 6124994649384040972300) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161191059) (lf 1135002772535476270) (lf 10738188320) (lf 14161191059)) (node (lf 101716973740197) (lf 112157702848556) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771141) (lf 1135024762163773526) (lf 134704738771141) (lf 134704738771141)) (node (lf 2072827) (lf 82472901722126) (lf 2072827) (lf 2072827))) (node (node (lf 18143888236557) (lf 17046741118) (lf 7969840213335401267248) (lf 18143888236557)) (node (lf 68723570860085) (lf 116559910174766) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909938767) (lf 124804099866638) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277077) (lf 87970862596116) (lf 3277077) (lf 3277077))) (node (node (lf 1026913085091496068) (lf 14227767324) (lf 104466221613116) (lf 1026913085091496068)) (node (lf 1613893) (lf 1144013269855060020) (lf 1613893) (lf 1613893)) (node (lf 128108541542600) (lf 15235153968) (lf 128108541542600) (lf 128108541542600)) (node (lf 3342663) (lf 738672807629848598) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3539277) (lf 6789194535126662774806) (lf 155653)) (node (lf 3154452519) (lf 1144031961552699420) (lf 7969885255928744820796) (lf 3154452519)) (node (lf 117111747289283) (lf 9371972909123995729972) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108407095464) (lf 1022420481854636088) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 13624254603) (lf 3219847) (lf 84668704227354) (lf 13624254603)) (node (lf 34637904994319) (lf 1026937273877037140) (lf 1153049062452035672) (lf 34637904994319)) (node (lf 130305886822541) (lf 1026932872743518284) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992432) (lf 5903651734897633214476) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161240211) (lf 954862082686615557) (lf 747687703466000420) (lf 14161240211)) (node (lf 103916265447589) (lf 113255738097708) (lf 103916265447589) (lf 103916265447589)) (node (lf 972894631594852500) (lf 125358687682646) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 14020088513050675347516) (lf 7305631307199385174030) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 18143888187405) (lf 112160789856284) (lf 7231979457584931782704) (lf 18143888187405)) (node (lf 4094074909) (lf 9298122879135705120814) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 1022401787740766228) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 7231862348601457147924) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3178841) (lf 7010609507207108591638) (lf 1597579)) (node (lf 3825541159) (lf 16912449564) (lf 891817186132803646) (lf 3825541159)) (node (lf 127008023060679) (lf 8265069188806141919290) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941675) (lf 124807857963078) (lf 1941675) (lf 1941675))) (node (node (lf 112159850864772) (lf 126452897726469) (lf 7010510433512864399392) (lf 112159850864772)) (node (lf 105015105872015) (lf 1144037461258649696) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 963883577471844430) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056437) (lf 7010510422517748121612) (lf 2056437) (lf 2056437))) (node (node (lf 118207768879251) (lf 1135009369605242938) (lf 855774094523088932) (lf 118207768879251)) (node (lf 4228325399) (lf 737324) (lf 4228325399) (lf 4228325399)) (node (lf 119311441649815) (lf 15435874394) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457101795695841518534718) (lf 828740402130911246) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 105014032031887) (lf 126450682658844) (lf 140749300170800) (lf 105014032031887)) (node (lf 516155) (lf 139649654702126) (lf 516155) (lf 516155)) (node (lf 811043) (lf 1022408385213284378) (lf 811043) (lf 811043)) (node (lf 3260709) (lf 7010591491709087449108) (lf 3260709) (lf 3260709)))) (node (node (node (lf 319495) (lf 3473761) (lf 17181098006) (lf 319495)) (node (lf 15637815465) (lf 918829992099020846) (lf 972885277557784644) (lf 15637815465)) (node (lf 7047028805) (lf 1144016568389943354) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 15571116136) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600842271574581174406) (lf 229381) (lf 101165807632416) (lf 7600842271574581174406)) (node (lf 97318457376912) (lf 1035923578652311596) (lf 97318457376912) (lf 97318457376912)) (node (lf 62128917192781) (lf 9298194954321929224270) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389566565) (lf 1153022669072302092) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972959257) (lf 14362386518) (lf 8560118003799113007142) (lf 5972959257)) (node (lf 101716906541208) (lf 7896017207143898185774) (lf 101716906541208) (lf 101716906541208)) (node (lf 12691792317210438565912) (lf 1144039658134306916) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3162371) (lf 1153030365788028942) (lf 3162371) (lf 3162371))) (node (node (lf 123705863954577) (lf 1135006070465789980) (lf 1153024871048380472) (lf 123705863954577)) (node (lf 139650796044446) (lf 9298077846437966217268) (lf 139650796044446) (lf 139650796044446)) (node (lf 9003074085041039229124) (lf 1044959918857977888) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244337) (lf 9932767252) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1384581) (lf 3539307) (lf 8560081968405024210970) (lf 1384581)) (node (lf 24741897609229) (lf 1144016570537721914) (lf 17181491270) (lf 24741897609229)) (node (lf 6107521091) (lf 113263388508236) (lf 6107521091) (lf 6107521091)) (node (lf 7449927727) (lf 639588119208902668) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715085) (lf 1089580) (lf 8560172043696106668064) (lf 10805715085)) (node (lf 12550824099) (lf 927843783054671916) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 125358553464916) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 127552744914956) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404224881745549475850) (lf 15435874309) (lf 7010591507102250238000) (lf 10404224881745549475850)) (node (lf 9224227824150620029098) (lf 112161863598126) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696389844703002698) (lf 16845471756) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195149) (lf 5903651739295679725588) (lf 3195149) (lf 3195149))) (node (node (lf 8338730055520019054755) (lf 13690830876) (lf 972878680890736696) (lf 8338730055520019054755)) (node (lf 1441185969377509408) (lf 963869282344288308) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9076870068535266394278) (lf 1022425978204897318) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375425) (lf 6125039690877872898070) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286731) (lf 3211601) (lf 792716003158392854) (lf 286731)) (node (lf 96218610196643) (lf 138546787336220) (lf 12617121852) (lf 96218610196643)) (node (lf 125908377215173) (lf 1144013269855240244) (lf 125908377215173) (lf 125908377215173)) (node (lf 892971) (lf 15235219512) (lf 892971) (lf 892971))) (node (node (lf 11476885643) (lf 3441021) (lf 127553684439066) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 117658348109910) (lf 140753058463838) (lf 91277957943850287122169894)) (node (lf 129756131049612) (lf 126457528238156) (lf 129756131049612) (lf 129756131049612)) (node (lf 974965) (lf 1153006176397639692) (lf 974965) (lf 974965))) (node (node (lf 83417800140907063963435012) (lf 12080021509) (lf 96768029491236) (lf 83417800140907063963435012)) (node (lf 134702591025301) (lf 13825065004) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098997070629994644) (lf 14362214486) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 141304224719037) (lf 7305658328797149446158) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10478020867438799962132) (lf 123155906297884) (lf 104465416306736) (lf 10478020867438799962132)) (node (lf 8389107741) (lf 1135002771931217966) (lf 8389107741) (lf 8389107741)) (node (lf 53332287299617) (lf 1022425976996937748) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375389) (lf 6494001592850987663380) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 846759199626461206) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 102265185058860) (lf 140750239694910) (lf 7046766629)) (node (lf 127008023109831) (lf 116560715481146) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958059) (lf 1044959921408114758) (lf 1958059) (lf 1958059))) (node (node (lf 81605370723237347941498886) (lf 8925839388) (lf 6936768493214165762080) (lf 81605370723237347941498886)) (node (lf 8781505959783715651726) (lf 1135033560538775654) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130855776895174) (lf 1008919572671840334) (lf 130855776895174) (lf 130855776895174)) (node (lf 2056439) (lf 7010555458514021908492) (lf 2056439) (lf 2056439))) (node (node (lf 7895918115861830975622) (lf 1135019265209892940) (lf 17181212708) (lf 7895918115861830975622)) (node (lf 4228177943) (lf 15301640236) (lf 4228177943) (lf 4228177943)) (node (lf 1108004270019068102) (lf 16912449626) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153061709118619886) (lf 103363622961166) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 855771900802187414) (lf 139646432804892) (lf 1153040263674527792) (lf 855771900802187414)) (node (lf 1040447) (lf 7896044232040197341236) (lf 1040447) (lf 1040447)) (node (lf 1859747) (lf 124804905173018) (lf 1859747) (lf 1859747)) (node (lf 3375405) (lf 1153022669609173012) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3424613) (lf 6936696432321592819738) (lf 1368199)) (node (lf 3154485291) (lf 95668115554350) (lf 8560262135479863541828) (lf 3154485291)) (node (lf 13490512069) (lf 9371972912422530613306) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 17181728862) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731791) (lf 139646903238684) (lf 846764696245076000) (lf 2214731791)) (node (lf 97318457376912) (lf 1144009971319816236) (lf 97318457376912) (lf 97318457376912)) (node (lf 101553901283135817486237712) (lf 138552290541646) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7852564533) (lf 1153024868095590412) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393367) (lf 1089626) (lf 1153024869840420902) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 9297969756748374245422) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441764553) (lf 15435956326) (lf 119311441764553) (lf 119311441764553)) (node (lf 3449251) (lf 9530228750) (lf 3449251) (lf 3449251))) (node (node (lf 123156108132496) (lf 954865381221548060) (lf 8560145035292481929272) (lf 123156108132496)) (node (lf 4228358177) (lf 8265069185507607035956) (lf 4228358177) (lf 4228358177)) (node (lf 9003074083391570215076) (lf 1022418281489170468) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359031) (lf 118757188632596) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1646737) (lf 3441009) (lf 828746999200677914) (lf 1646737)) (node (lf 33538124849165) (lf 1008918477321011276) (lf 14496235600) (lf 33538124849165)) (node (lf 13758980235) (lf 9298113888429124780108) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 6493920523659648335884) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 837765197128482862) (lf 1153030366995988512) (lf 1204243)) (node (lf 33538930286629) (lf 102262098051116) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 1144030862041284692) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783959) (lf 6124985643284297842702) (lf 17114783959) (lf 17114783959))) (node (node (lf 837756402512576650) (lf 1144040758250029158) (lf 828759094768107568) (lf 837756402512576650)) (node (lf 9224227823600260169882) (lf 8265069182209072152622) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825607806998102042) (lf 1022401787338113038) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162383) (lf 8559982885914686996500) (lf 3162383) (lf 3162383))) (node (node (lf 88253503491431971867082756) (lf 113255738097692) (lf 17181376568) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 9298122882434240004148) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243913) (lf 1044959919260631078) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522881) (lf 7010483406417541988374) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 7231952421693516349462) (lf 1138821)) (node (lf 783718705347707014) (lf 1144037459110920220) (lf 118759872987196) (lf 783718705347707014)) (node (lf 8412670170696942895236) (lf 7600977394952135344186) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811083) (lf 1022424880169648188) (lf 811083) (lf 811083))) (node (node (lf 24740957921293) (lf 3359103) (lf 6789140497428692369440) (lf 24740957921293)) (node (lf 105015240155307) (lf 14362591318) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523139599) (lf 138552156323916) (lf 44535523139599) (lf 44535523139599)) (node (lf 974947) (lf 6936696424625011425292) (lf 974947) (lf 974947))) (node (node (lf 117110136283283) (lf 1135006071070359604) (lf 7231952429390097743908) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 116555749425196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 139652339056726) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153060609606975676) (lf 6936768483318561112078) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88521357615255) (lf 95660598984732) (lf 882802289357127728) (lf 88521357615255)) (node (lf 68723570745373) (lf 125356003328046) (lf 68723570745373) (lf 68723570745373)) (node (lf 141302345441441) (lf 1022413882503069718) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211553) (lf 6936768486617095995412) (lf 3211553) (lf 3211553)))) (node (node (node (lf 565253) (lf 3490139) (lf 104463671476246) (lf 565253)) (node (lf 11342766245) (lf 117658348077100) (lf 127556100358206) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 963872582355566650) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1663147) (lf 127558583386192) (lf 1663147) (lf 1663147))) (node (node (lf 113811198713999) (lf 112155286536199) (lf 96767761055776) (lf 113811198713999)) (node (lf 3288719405) (lf 16912728188) (lf 3288719405) (lf 3288719405)) (node (lf 130855776862350) (lf 1135020364117262414) (lf 130855776862350) (lf 130855776862350)) (node (lf 2056419) (lf 96766418878476) (lf 2056419) (lf 2056419))) (node (node (lf 1677910037) (lf 13825531982) (lf 7010555472807673069606) (lf 1677910037)) (node (lf 466997) (lf 917548) (lf 466997) (lf 466997)) (node (lf 1108004270018969750) (lf 126458870415456) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1148555360443678910) (lf 7231979438893234110478) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1318945) (lf 95665028186140) (lf 140749300285488) (lf 1318945)) (node (lf 69823216705583) (lf 102266661453876) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280612) (lf 1022413883174158368) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506477) (lf 8560136008302017871892) (lf 3506477) (lf 3506477)))) (node (node (node (lf 598057) (lf 3424615) (lf 1153009475872096282) (lf 598057)) (node (lf 3154468875) (lf 1135002774213197870) (lf 140750642462788) (lf 3154468875)) (node (lf 15638012101) (lf 138550948364346) (lf 15638012101) (lf 15638012101)) (node (lf 138554371768524) (lf 6124958620587021942796) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 3288473613) (lf 138549069389948) (lf 8560136014899087638560) (lf 3288473613)) (node (lf 3959857203) (lf 954862082686615596) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 963886876006727764) (lf 5839167571) (lf 5839167571)) (node (lf 16980549813) (lf 107761535320076) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877013) (lf 15033475168) (lf 107763280150566) (lf 14563877013)) (node (lf 105016045559979) (lf 837765194242801710) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709622493385) (lf 16912449648) (lf 123709622493385) (lf 123709622493385)) (node (lf 3383707) (lf 1153049057485979662) (lf 3383707) (lf 3383707))) (node (node (lf 2885984291) (lf 1135009369000722460) (lf 7969885253729721565240) (lf 2885984291)) (node (lf 4094107697) (lf 9298086853637220974644) (lf 4094107697) (lf 4094107697)) (node (lf 108203214782563847118798886) (lf 124805576261668) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522871) (lf 1044916484390502420) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7379454317793767374980) (lf 3539313) (lf 846761397710192666) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 963883580558852174) (lf 15570108496) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 117661435084876) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 81373255860236) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 11678031918) (lf 140748226428960) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 927853678659469356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307530437) (lf 1035945568885227606) (lf 119311307530437) (lf 119311307530437)) (node (lf 1040507) (lf 8559955861018387841038) (lf 1040507) (lf 1040507))) (node (node (lf 102264984453258) (lf 16912449541) (lf 7231970450385677025328) (lf 102264984453258)) (node (lf 4094124061) (lf 9298086850338686091310) (lf 4094124061) (lf 4094124061)) (node (lf 53332690001999) (lf 1022421578547707918) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326223) (lf 6789122476433113088020) (lf 3326223) (lf 3326223))) (node (node (lf 125906229436579) (lf 1144027563506122780) (lf 7305766440476973973564) (lf 125906229436579)) (node (lf 14161600707) (lf 98963563429940) (lf 14161600707) (lf 14161600707)) (node (lf 13282128667113555558440) (lf 1022425978875985968) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342661) (lf 1153009475603660822) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 101165136543766) (lf 1138823)) (node (lf 1035923583015338118) (lf 15435874332) (lf 17181409340) (lf 1035923583015338118)) (node (lf 98530627489893313900199942) (lf 112162668904506) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 15235268670) (lf 1958125) (lf 1958125))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 8560027928508030550048) (lf 81000834017446539126980612)) (node (lf 105015240155279) (lf 10604118106) (lf 105015240155279) (lf 105015240155279)) (node (lf 43435743043599) (lf 9371900865823608832078) (lf 43435743043599) (lf 43435743043599)) (node (lf 811059) (lf 1153009474932572172) (lf 811059) (lf 811059))) (node (node (lf 954862087049461892) (lf 12482723845) (lf 1153022670682914852) (lf 954862087049461892)) (node (lf 4228325427) (lf 117655261069356) (lf 4228325427) (lf 4228325427)) (node (lf 103367511432038389123694614) (lf 1144037459110920282) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902529118) (lf 792711606051405838) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 105014166282391) (lf 113254932512796) (lf 891809488611885104) (lf 105014166282391)) (node (lf 138551150198964) (lf 11677859886) (lf 138551150198964) (lf 138551150198964)) (node (lf 17181712544) (lf 15234940950) (lf 17181712544) (lf 17181712544)) (node (lf 3391779) (lf 96766955749396) (lf 3391779) (lf 3391779)))) (node (node (node (lf 1613957) (lf 3318163) (lf 118757322850326) (lf 1613957)) (node (lf 11879653541) (lf 10604118060) (lf 891820483728162884) (lf 11879653541)) (node (lf 5436416071) (lf 1008908577555562554) (lf 5436416071) (lf 5436416071)) (node (lf 8389533805) (lf 124809066037336) (lf 8389533805) (lf 8389533805))) (node (node (lf 113811198828687) (lf 6040027143) (lf 6936804522011184791584) (lf 113811198828687)) (node (lf 7583703085) (lf 954858784151683116) (lf 7583703085) (lf 7583703085)) (node (lf 62127843434569) (lf 9371954909019137376334) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859763) (lf 7010591487311040937996) (lf 1859763) (lf 1859763))) (node (node (lf 2214797333) (lf 116557158940756) (lf 6936804525309719674918) (lf 2214797333)) (node (lf 12416614568) (lf 1144052852273938476) (lf 12416614568) (lf 12416614568)) (node (lf 53332287348809) (lf 139653010145376) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304291885280) (lf 882783597659455502) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 6509830169) (lf 954862082686615580) (lf 7969840217733447778360) (lf 6509830169)) (node (lf 140200551866527) (lf 7896125296833490157620) (lf 140200551866527) (lf 140200551866527)) (node (lf 130307766132901) (lf 1022424878290599968) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440943) (lf 107762072190996) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1384583) (lf 3359083) (lf 6936768489915630878746) (lf 1384583)) (node (lf 11745452171) (lf 1008908581716361274) (lf 1044943972181082182) (lf 11745452171)) (node (lf 6107537483) (lf 927853679464792140) (lf 6107537483) (lf 6107537483)) (node (lf 7584211023) (lf 7010402336126691033100) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436219409) (lf 116557158711340) (lf 855771896439357472) (lf 5436219409)) (node (lf 3959840787) (lf 12080021548) (lf 3959840787) (lf 3959840787)) (node (lf 6107586579) (lf 14227816532) (lf 6107586579) (lf 6107586579)) (node (lf 2023543) (lf 1044912086343876620) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 125353251962980) (lf 127554489745446) (lf 1269787)) (node (lf 103916399583387) (lf 7600977388355065577518) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008925627905638552) (lf 1022405085738827788) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3260681) (lf 7010438369321756573716) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 963882476215304220) (lf 101161378644024) (lf 12013838499)) (node (lf 11806195463340117327904) (lf 954862084565925940) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 135805324288167) (lf 140752723410980) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473723) (lf 6125012669280108625942) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1812062219) (lf 3506547) (lf 855768597904474138) (lf 1812062219)) (node (lf 26941189349415) (lf 113260301779022) (lf 14496284760) (lf 26941189349415)) (node (lf 12249124497688531386436) (lf 1144026463994593356) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129856716849) (lf 6493929530858903093260) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403111059) (lf 1144009971790233646) (lf 127554087092256) (lf 10403111059)) (node (lf 101716973740181) (lf 13690830892) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307415701) (lf 1144031961552732246) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089211) (lf 6125012664882062114830) (lf 2089211) (lf 2089211))) (node (node (lf 33537319477275) (lf 17046683655) (lf 103365904662576) (lf 33537319477275)) (node (lf 33539064438813) (lf 9298113871936450363438) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364451415) (lf 1022435872199081998) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293461) (lf 8560009907512451268628) (lf 3293461) (lf 3293461))) (node (node (lf 8412526037914533249156) (lf 1144030862041055260) (lf 855787289602146364) (lf 8412526037914533249156)) (node (lf 55531042086981) (lf 1008905280094470196) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108541542568) (lf 96763667791920) (lf 128108541542568) (lf 128108541542568)) (node (lf 3375437) (lf 6936723451720333836310) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 6936768487716607623190) (lf 90119)) (node (lf 3154436131) (lf 123151745499164) (lf 891816086621175868) (lf 3154436131)) (node (lf 125907840311491) (lf 126455917625396) (lf 125907840311491) (lf 125907840311491)) (node (lf 909421) (lf 1022421581366280248) (lf 909421) (lf 909421))) (node (node (lf 10403045515) (lf 3375485) (lf 140747823775770) (lf 10403045515)) (node (lf 34637770743823) (lf 116558836662356) (lf 15570108510) (lf 34637770743823)) (node (lf 129756131049668) (lf 125358016593996) (lf 129756131049668) (lf 129756131049668)) (node (lf 111225344864161882050265136) (lf 6936669403027247153164) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7748434236364146507923) (lf 954862085975212084) (lf 6789194542823244169252) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 1008919572671741996) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098997070630109332) (lf 9371972927815693402198) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1711436586065756220) (lf 720654011073822734) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 33537319477269) (lf 113260301500444) (lf 7305766433879904206896) (lf 33537319477269)) (node (lf 8389107765) (lf 9371909855430677545006) (lf 8389107765) (lf 8389107765)) (node (lf 53332690018385) (lf 1022407285298987028) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162395) (lf 738671708118220820) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3227993) (lf 7305757412386998288406) (lf 1335443)) (node (lf 7046766631) (lf 17046683676) (lf 12751339582) (lf 7046766631)) (node (lf 118211393151171) (lf 927843785336537146) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958115) (lf 1022435875957178438) (lf 1958115) (lf 1958115))) (node (node (lf 1171471) (lf 9060614149) (lf 91270202834976) (lf 1171471)) (node (lf 7010555477762724118670) (lf 15302115428) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644899552838074382) (lf 117661569302606) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007267) (lf 91268860657676) (lf 2007267) (lf 2007267))) (node (node (lf 118208171548823) (lf 13690830853) (lf 11006509092) (lf 118208171548823)) (node (lf 7986470969) (lf 139646433181740) (lf 7986470969) (lf 7986470969)) (node (lf 135804250415255) (lf 917594) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358953199) (lf 101164599672846) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 105014031999119) (lf 7516553244) (lf 118759067680816) (lf 105014031999119)) (node (lf 4228341807) (lf 9372080992216517935150) (lf 4228341807) (lf 4228341807)) (node (lf 1876195) (lf 1022413882771505178) (lf 1876195) (lf 1876195)) (node (lf 3309861) (lf 828743700665794580) (lf 3309861) (lf 3309861)))) (node (node (node (lf 581639) (lf 3490145) (lf 140747555454998) (lf 581639)) (node (lf 15637881001) (lf 927837191353778222) (lf 107758448410692) (lf 15637881001)) (node (lf 5973352521) (lf 1008908578629353530) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 2097379) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842271574514024582) (lf 1089564) (lf 828750298675085344) (lf 7600842271574514024582)) (node (lf 11879694504) (lf 95665028186156) (lf 11879694504) (lf 11879694504)) (node (lf 62127843418129) (lf 13825343566) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566549) (lf 7010609501709550452748) (lf 8389566549) (lf 8389566549))) (node (node (lf 5973155865) (lf 14362001415) (lf 7010609516003201613862) (lf 5973155865)) (node (lf 1531963) (lf 810743596478529582) (lf 1531963) (lf 1531963)) (node (lf 12691792317210438467608) (lf 138553766936676) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3227907) (lf 9530114062) (lf 3227907) (lf 3227907))) (node (node (lf 88521290481808) (lf 1144013269854748700) (lf 855785089639366712) (lf 88521290481808)) (node (lf 139650795946142) (lf 9371864822732938641460) (lf 139650795946142) (lf 139650795946142)) (node (lf 9003074085041039229092) (lf 140752723378208) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375413) (lf 81370169344020) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646725) (lf 3285391) (lf 1153018271965249562) (lf 1646725)) (node (lf 33538393350181) (lf 927853684028194892) (lf 1044943972181196870) (lf 33538393350181)) (node (lf 6107521035) (lf 9298086866831360507980) (lf 6107521035) (lf 6107521035)) (node (lf 8523735119) (lf 5682263784414951669772) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456909) (lf 138547391594540) (lf 891800692518862880) (lf 11879456909)) (node (lf 12550824083) (lf 954865381221548076) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 1035944470044786772) (lf 14430134419) (lf 14430134419)) (node (lf 974951) (lf 17181016076) (lf 974951) (lf 974951))) (node (node (lf 10404368996933625331722) (lf 15435874311) (lf 7231952435987167510576) (lf 10404368996933625331722)) (node (lf 9224227824150620029082) (lf 7822347324439237607470) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696389844703002650) (lf 1044959917515800588) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244301) (lf 6936669407425293664276) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 1144026463994478620) (lf 1153040264211398712) (lf 1351717)) (node (lf 1441184869865881632) (lf 8265105214304626065460) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 9076870067985174806694) (lf 91266109538342) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408193) (lf 6493974572352735019030) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3244369) (lf 96767089967126) (lf 548875)) (node (lf 127004935774371) (lf 139646433181724) (lf 103360401899580) (lf 127004935774371)) (node (lf 125908377247941) (lf 138550545711156) (lf 125908377247941) (lf 125908377247941)) (node (lf 909411) (lf 12349038648) (lf 909411) (lf 909411))) (node (node (lf 13624369291) (lf 3473789) (lf 17181130778) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 1008923974879150166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062962225558880396) (lf 13691125836) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958563) (lf 6051252709085342334988) (lf 958563) (lf 958563))) (node (node (lf 83418980732527781374738436) (lf 12080685108) (lf 8560081973902582349860) (lf 83418980732527781374738436)) (node (lf 103915996881045) (lf 1135020364117164076) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1135024762163953750) (lf 1761367) (lf 1761367)) (node (lf 141304224653501) (lf 747675608838094862) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10478020867438799962124) (lf 1294364) (lf 855780692532379696) (lf 10478020867438799962124)) (node (lf 33538661785629) (lf 1144009971320176686) (lf 33538661785629) (lf 33538661785629)) (node (lf 1585320401457315920) (lf 124804502519828) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490077) (lf 7010510426915794632724) (lf 3490077) (lf 3490077)))) (node (node (node (lf 106501) (lf 3391835) (lf 8560136009401529499670) (lf 106501)) (node (lf 3825606697) (lf 112160789856300) (lf 118760007204926) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 9371900854828492554298) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859787) (lf 124809065988176) (lf 1859787) (lf 1859787))) (node (node (lf 9961593105863934074886) (lf 102258473926661) (lf 7010555469509138186272) (lf 9961593105863934074886)) (node (lf 8781505959783715618958) (lf 1294448) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 113813011087502) (lf 1035941170838716494) (lf 113813011087502) (lf 113813011087502)) (node (lf 2023651) (lf 7231916387398939181068) (lf 2023651) (lf 2023651))) (node (node (lf 963853893275631750) (lf 963883579015348302) (lf 140748494979108) (lf 963853893275631750)) (node (lf 11437512784544570687526) (lf 1144039658134208556) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 972895731106496662) (lf 17046683738) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445881521099734106302) (lf 846754801579950094) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 855771900802187406) (lf 810743593928343580) (lf 11811930160) (lf 855771900802187406)) (node (lf 8523341871) (lf 837768492777685044) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 15234973722) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 7010609506107596963860) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1630343) (lf 3457381) (lf 720660608143589402) (lf 1630343)) (node (lf 3959791659) (lf 1035923582410866734) (lf 13154107460) (lf 3959791659)) (node (lf 14564270279) (lf 126456320278586) (lf 14564270279) (lf 14564270279)) (node (lf 16980484325) (lf 17181925470) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473615) (lf 95668115193861) (lf 7969840204539308245024) (lf 3288473615)) (node (lf 11879645328) (lf 837768490630152236) (lf 11879645328) (lf 11879645328)) (node (lf 101553901350691461298454544) (lf 139651802185806) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7852433461) (lf 104463000387596) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563877015) (lf 139646433181701) (lf 855775194034716710) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 9371756733043346669614) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441764505) (lf 138553901154406) (lf 119311441764505) (lf 119311441764505)) (node (lf 3482023) (lf 127552879132686) (lf 3482023) (lf 3482023))) (node (node (lf 1008894837821472912) (lf 102260621656092) (lf 1153025970560024632) (lf 1008894837821472912)) (node (lf 4228325425) (lf 8486430114392524308532) (lf 4228325425) (lf 4228325425)) (node (lf 1892455) (lf 1022420480512458788) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 9932881940) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384601) (lf 3457393) (lf 101165404979226) (lf 1384601)) (node (lf 90671650296583557193433100) (lf 112160790151244) (lf 1044953867785797712) (lf 90671650296583557193433100)) (node (lf 13893198019) (lf 9371900864724097204300) (lf 13893198019) (lf 13893198019)) (node (lf 16040911055) (lf 6936642381429482881036) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 927837189676056622) (lf 10738073632) (lf 1543675923)) (node (lf 33538930286613) (lf 12482723884) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063486623812) (lf 138552693194836) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577781975) (lf 7010429358823966933006) (lf 16577781975) (lf 16577781975))) (node (node (lf 86871821664394) (lf 917509) (lf 8560118009296671146032) (lf 86871821664394)) (node (lf 1548349) (lf 8486430111093989425198) (lf 1548349) (lf 1548349)) (node (lf 53332690034775) (lf 1022407284896333838) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 1153006176934510612) (lf 3211535) (lf 3211535))) (node (node (lf 88255274414891845003001860) (lf 1008919572671741980) (lf 1044936275599802424) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 9371909858729212428340) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243881) (lf 1022418282294476848) (lf 62129454243881) (lf 62129454243881)) (node (lf 3547567) (lf 720658409120333846) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 7305739397988488773654) (lf 1204357)) (node (lf 8486285992611741450374) (lf 15301640220) (lf 972880879913992252) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 918836584605384762) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 811051) (lf 124807186874428) (lf 811051) (lf 811051))) (node (node (lf 42334217805837) (lf 3383707) (lf 6936714450018637217824) (lf 42334217805837)) (node (lf 97318524510351) (lf 1144031963700510806) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784583) (lf 139651667968076) (lf 52232238784583) (lf 52232238784583)) (node (lf 974931) (lf 720652911562194956) (lf 974931) (lf 974931))) (node (node (lf 117110136316053) (lf 1135006070465789959) (lf 828752496758816804) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 14227767340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 9372081014206750490710) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153060609606910140) (lf 7010555459613533536270) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 88521357615247) (lf 98959536521244) (lf 107763951239216) (lf 88521357615247)) (node (lf 139100906021045) (lf 1035923579323858990) (lf 139100906021045) (lf 139100906021045)) (node (lf 17181712600) (lf 1022420479572934678) (lf 17181712600) (lf 17181712600)) (node (lf 3244321) (lf 7010555462912068419604) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1155205) (lf 3539291) (lf 107762206408726) (lf 1155205)) (node (lf 11879653543) (lf 10603937836) (lf 17181425726) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 117660227125306) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023323630321834) (lf 17180680272) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 96217938911371) (lf 113254932381703) (lf 792721501656055840) (lf 96217938911371)) (node (lf 62125695688749) (lf 17046945918) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071970524325265550) (lf 1144027563506221134) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056403) (lf 792710506539778060) (lf 2056403) (lf 2056403))) (node (node (lf 2214797335) (lf 1144027563506122757) (lf 96768163708966) (lf 2214797335)) (node (lf 466985) (lf 139646433361964) (lf 466985) (lf 466985)) (node (lf 1108003719927611542) (lf 15033303136) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304359002337) (lf 104463134605326) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 2214830105) (lf 11677319196) (lf 7010609525898806263864) (lf 2214830105)) (node (lf 8523341871) (lf 9297996781644673400884) (lf 8523341871) (lf 8523341871)) (node (lf 107598382910851810972958756) (lf 1022418281220735008) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3522861) (lf 1153024868632461332) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79791760605869320014184452) (lf 3457383) (lf 90170288537626) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 12080889908) (lf 1153049061109858372) (lf 3959775243)) (node (lf 15638143177) (lf 139650460008506) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 6493893502061884063756) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 95666437472300) (lf 1153024869437767712) (lf 5435957261)) (node (lf 3557187619) (lf 963869282075574316) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 117661971955796) (lf 6107603027) (lf 6107603027)) (node (lf 16443547861) (lf 108861046964236) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416458905) (lf 15033171975) (lf 891803991993270310) (lf 12416458905)) (node (lf 105016045559963) (lf 837765195719196718) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709622493337) (lf 17046683760) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178761) (lf 5903633724897170210836) (lf 3178761) (lf 3178761))) (node (node (lf 87650737709102135901454371) (lf 1144016568389681180) (lf 108863999754296) (lf 87650737709102135901454371)) (node (lf 4094107681) (lf 9371873829932193398836) (lf 4094107681) (lf 4094107681)) (node (lf 108203214782563297027211302) (lf 90168208523300) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359035) (lf 140747421237268) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1138699) (lf 3359091) (lf 103364428267546) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 113260301598798) (lf 2097232) (lf 90673421238057828838834188)) (node (lf 44535388921869) (lf 9371909871923351961676) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040714415) (lf 1153002877862707212) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094675) (lf 11677319175) (lf 118757993938976) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 112156226453548) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530389) (lf 117655261102166) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007707) (lf 6124994650483552600078) (lf 1007707) (lf 1007707))) (node (node (lf 837756402512576650) (lf 16912523388) (lf 7305757426680649449520) (lf 837756402512576650)) (node (lf 8389107771) (lf 954858784554647598) (lf 8389107771) (lf 8389107771)) (node (lf 69825498701911) (lf 1022425976594284558) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178773) (lf 6936696429023057936404) (lf 3178773) (lf 3178773))) (node (node (lf 125906229469349) (lf 963886874261880860) (lf 855787288662622268) (lf 125906229469349)) (node (lf 14161633475) (lf 12080332852) (lf 14161633475) (lf 14161633475)) (node (lf 13282160193960214593576) (lf 96763667677232) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3211591) (lf 6789140491931134230550) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 828744801116946454) (lf 1204359)) (node (lf 1384489) (lf 1144040757645852700) (lf 140750105591868) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 9371864826031473524794) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941731) (lf 1044959920871243838) (lf 1941731) (lf 1941731))) (node (node (lf 79174300680324) (lf 3506559) (lf 1153011675298037792) (lf 79174300680324)) (node (lf 131404458762415) (lf 1294426) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232104501263) (lf 963883575995449422) (lf 52232104501263) (lf 52232104501263)) (node (lf 679987) (lf 7231862344203410636812) (lf 679987) (lf 679987))) (node (node (lf 954862087250813060) (lf 12483338298) (lf 846766895268331556) (lf 954862087250813060)) (node (lf 3825623079) (lf 14362001452) (lf 3825623079) (lf 3825623079)) (node (lf 119311441748167) (lf 15301640282) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902529086) (lf 8560081961807954444302) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105014166282383) (lf 116553870049308) (lf 11811815472) (lf 105014166282383)) (node (lf 16912982202) (lf 1135002771931398190) (lf 16912982202) (lf 16912982202)) (node (lf 140752589619360) (lf 124804636852246) (lf 140752589619360) (lf 140752589619360)) (node (lf 3178789) (lf 8560081965106489327636) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3375457) (lf 8560262110191096102934) (lf 1105927)) (node (lf 12416524453) (lf 1294380) (lf 108864805060676) (lf 12416524453)) (node (lf 7047028807) (lf 102262098313274) (lf 7047028807) (lf 7047028807)) (node (lf 7584194637) (lf 1044959922616074328) (lf 7584194637) (lf 7584194637))) (node (node (lf 6420178585566483398790) (lf 123151744991237) (lf 7010591498306157215776) (lf 6420178585566483398790)) (node (lf 7583703081) (lf 963865983540641836) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 125358150811726) (lf 62128917192783) (lf 62128917192783)) (node (lf 1728691) (lf 7231952416195958210572) (lf 1728691) (lf 1728691))) (node (node (lf 3825410069) (lf 14227767301) (lf 7010591501604692099110) (lf 3825410069)) (node (lf 12416614552) (lf 6862999539014284247086) (lf 12416614552) (lf 12416614552)) (node (lf 53332287348761) (lf 126459138850916) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304291885280) (lf 107761669537806) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 6509830161) (lf 1026919677798285340) (lf 103366441533496) (lf 6509830161)) (node (lf 140200551768223) (lf 918833286070501428) (lf 140200551768223) (lf 140200551768223)) (node (lf 134705812644037) (lf 124805307826208) (lf 134705812644037) (lf 134705812644037)) (node (lf 3457327) (lf 8560172037099036901396) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646727) (lf 3391851) (lf 7010555466210603302938) (lf 1646727)) (node (lf 12550758563) (lf 102265185501242) (lf 140750776565830) (lf 12550758563)) (node (lf 5302214723) (lf 8265069198701746569292) (lf 5302214723) (lf 5302214723)) (node (lf 7584210991) (lf 7305550241306580729868) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 123154228576300) (lf 1153025968949411872) (lf 9731956877)) (node (lf 12550840499) (lf 1135006070465789996) (lf 12550840499) (lf 12550840499)) (node (lf 14430150867) (lf 1135023662652145748) (lf 14430150867) (lf 14430150867)) (node (lf 8523800679) (lf 140746884251660) (lf 8523800679) (lf 8523800679))) (node (node (lf 50029725442067) (lf 15301640197) (lf 17181229094) (lf 50029725442067)) (node (lf 105015911276715) (lf 7822338317239982850094) (lf 105015911276715) (lf 105015911276715)) (node (lf 977398781112287384) (lf 1022413881831981068) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3293449) (lf 82473304375316) (lf 3293449) (lf 3293449))) (node (node (lf 11476983971) (lf 112156226453532) (lf 1044936275599687736) (lf 11476983971)) (node (lf 1441185969646010416) (lf 116560312827956) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 128108608413863) (lf 1022413883576811558) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506491) (lf 6936669408524805292054) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9597722763) (lf 3252619) (lf 107762474844186) (lf 9597722763)) (node (lf 26941189349391) (lf 13825720398) (lf 17181638744) (lf 26941189349391)) (node (lf 12249124497688531386380) (lf 8412724216084984234060) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129722695761) (lf 6789077436038792790028) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 1144009971924451374) (lf 17181179936) (lf 12013723795)) (node (lf 103915996995749) (lf 1135019264605519916) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704738771093) (lf 1008923971792142422) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056379) (lf 7010456380421731205134) (lf 2056379) (lf 2056379))) (node (node (lf 15944730714125) (lf 10603560988) (lf 846773493277622320) (lf 15944730714125)) (node (lf 68723570860077) (lf 963865983809404974) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451407) (lf 15234875406) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 1153009475469443092) (lf 3162391) (lf 3162391))) (node (node (lf 1026919682161262724) (lf 117653784674332) (lf 8560145037491505184828) (lf 1026919682161262724)) (node (lf 97926090784102505085681668) (lf 123157382692916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1049465172316979368) (lf 1044959919931719728) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440973) (lf 7305658333195195957270) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 548871) (lf 3457359) (lf 7010555464011580047382) (lf 548871)) (node (lf 6912598055) (lf 7516930076) (lf 8560181066288524214332) (lf 6912598055)) (node (lf 125908377182403) (lf 9371981916323250487348) (lf 125908377182403) (lf 125908377182403)) (node (lf 893027) (lf 1022435875017654328) (lf 893027) (lf 893027))) (node (node (lf 11476787339) (lf 3391869) (lf 118757591285786) (lf 11476787339)) (node (lf 34637770711055) (lf 14228373588) (lf 2097246) (lf 34637770711055)) (node (lf 112713499443340) (lf 9298185946023162839116) (lf 112713499443340) (lf 112713499443340)) (node (lf 13577312605488510795824) (lf 693631313797922828) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220629) (lf 954862082686615559) (lf 6936768495413189017636) (lf 1220629)) (node (lf 101716973625493) (lf 1035941170838618156) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 1035945569556414550) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711436586065690684) (lf 738668409583337486) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 33537319477261) (lf 116558836432924) (lf 855780691592855600) (lf 33537319477261)) (node (lf 4094009373) (lf 95665028546606) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018337) (lf 1022408384810631188) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244315) (lf 90169885884436) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3277145) (lf 7969840199041750106134) (lf 1597587)) (node (lf 3288670245) (lf 1144052852273938460) (lf 104459913527358) (lf 3288670245)) (node (lf 127007486173379) (lf 113262180548666) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056431) (lf 15235334214) (lf 2056431) (lf 2056431))) (node (node (lf 9961448974183116652550) (lf 10604306460) (lf 1153012774809681952) (lf 9961448974183116652550)) (node (lf 8781505959783715651750) (lf 126454441312358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 113813078204559) (lf 9298122896727891165262) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007251) (lf 6789194529629104635916) (lf 2007251) (lf 2007251))) (node (node (lf 118208171532435) (lf 13691297868) (lf 140748494864420) (lf 118208171532435)) (node (lf 3825524759) (lf 123152819290156) (lf 3825524759) (lf 3825524759)) (node (lf 118211661586583) (lf 138546787516506) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358953151) (lf 828740403070435342) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 7010483411371519295630) (lf 360476) (lf 972874282844225584) (lf 7010483411371519295630)) (node (lf 8523341883) (lf 7527109350565335220276) (lf 8523341883) (lf 8523341883)) (node (lf 1892579) (lf 1022418280818081818) (lf 1892579) (lf 1892579)) (node (lf 3326245) (lf 101165002326036) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1171591) (lf 3514795) (lf 1153049058022850582) (lf 1171591)) (node (lf 8560118009301034123428) (lf 954858789118050350) (lf 1044942872669454404) (lf 8560118009301034123428)) (node (lf 7047094345) (lf 123157785346106) (lf 7047094345) (lf 7047094345)) (node (lf 8389501005) (lf 2097403) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 229383) (lf 8560118000500578123808) (lf 1187857)) (node (lf 97318457376912) (lf 11677319212) (lf 97318457376912) (lf 97318457376912)) (node (lf 62128917192721) (lf 1135020364117442638) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389566517) (lf 103363488743436) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893333) (lf 14362402902) (lf 103365233573926) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 810743597954924590) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691792317210304249880) (lf 139653278580836) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260675) (lf 140747018469390) (lf 3260675) (lf 3260675))) (node (node (lf 1008894837821472912) (lf 918836583665713180) (lf 104465953177656) (lf 1008894837821472912)) (node (lf 4228358201) (lf 7896134304032744914996) (lf 4228358201) (lf 4228358201)) (node (lf 8707908163813707907236) (lf 1022408385884373028) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424565) (lf 1044916484390387732) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253521) (lf 3375473) (lf 6936804518712649908250) (lf 1253521)) (node (lf 26941055082509) (lf 963882481047224396) (lf 140750776680518) (lf 26941055082509)) (node (lf 13893214411) (lf 9371873843126332932172) (lf 13893214411) (lf 13893214411)) (node (lf 8523735087) (lf 5903624713299868942348) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879587985) (lf 139646903238700) (lf 108862389141536) (lf 11879587985)) (node (lf 837768498751226002) (lf 102260621656108) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1744981) (lf 126458065109076) (lf 1744981) (lf 1744981)) (node (lf 974935) (lf 140746884366348) (lf 974935) (lf 974935))) (node (node (lf 102815008776339) (lf 1135033558861054054) (lf 828759093828583472) (lf 102815008776339)) (node (lf 9224227824150619963546) (lf 7896134300734210031662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696389844702937114) (lf 1022398488803180558) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260685) (lf 693635711844433940) (lf 3260685) (lf 3260685))) (node (node (lf 29140078370853) (lf 954876376337989660) (lf 12348801080) (lf 29140078370853)) (node (lf 1597507) (lf 963869283820683316) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 124805710479398) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 6789122477532624715798) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3260753) (lf 8560081966206000955414) (lf 286739)) (node (lf 127005338443943) (lf 123152819290140) (lf 1044938474622943292) (lf 127005338443943)) (node (lf 7822338331541218279556) (lf 139650057355316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909387) (lf 1044959920468590648) (lf 909387) (lf 909387))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 140747823890458) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 1035945572643422294) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 129756131000460) (lf 1135019264605814860) (lf 129756131000460) (lf 129756131000460)) (node (lf 958547) (lf 6493974566855176880140) (lf 958547) (lf 958547))) (node (node (lf 83418980840614172431630340) (lf 12080701492) (lf 1153018272636338212) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 1144027563506122796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775721031) (lf 1144031961552912470) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153060609606975724) (lf 91268994875406) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10478020865789331144716) (lf 138549069316124) (lf 8560145030894435418160) (lf 10478020865789331144716)) (node (lf 68723570810925) (lf 1008901981559586862) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585320401457315872) (lf 15234924564) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522845) (lf 91269397528596) (lf 3522845) (lf 3522845)))) (node (node (node (lf 172037) (lf 3440987) (lf 1153024868766679062) (lf 172037)) (node (lf 7046832169) (lf 113260301500460) (lf 1153040264614051902) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 963872580879171642) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859755) (lf 1859664) (lf 1859755) (lf 1859755))) (node (node (lf 96217938927759) (lf 102263507337244) (lf 7231916398394055458848) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 138549069316208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071970524325265550) (lf 113257214591054) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023635) (lf 7305703363693911605260) (lf 2023635) (lf 2023635))) (node (node (lf 963857191877664902) (lf 13825515598) (lf 6789194543922755797030) (lf 963857191877664902)) (node (lf 11437512784544167936022) (lf 15435874348) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1108004270019068054) (lf 1144052852273938522) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153061709118619838) (lf 8560136005003482988558) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 855771900802154638) (lf 918829986595848220) (lf 127555160834096) (lf 855771900802154638)) (node (lf 4228341807) (lf 8412553066105004310580) (lf 4228341807) (lf 4228341807)) (node (lf 57731139018789) (lf 1044959918455324698) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440941) (lf 846758099175309332) (lf 3440941) (lf 3440941)))) (node (node (node (lf 598033) (lf 3506533) (lf 87971265249306) (lf 598033)) (node (lf 3154468899) (lf 95668115734574) (lf 127556503011396) (lf 3154468899)) (node (lf 15638012103) (lf 12483166266) (lf 15638012103) (lf 15638012103)) (node (lf 15906676941) (lf 140753059471464) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957263) (lf 10604290160) (lf 103364830920736) (lf 5435957263)) (node (lf 1466419) (lf 918833285130780716) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461164236816) (lf 9372081009808703979598) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980549861) (lf 855760901323079692) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780629) (lf 139646433181703) (lf 104464745218086) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 7600896323561772761134) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709622509769) (lf 139653412798566) (lf 123709622509769) (lf 123709622509769)) (node (lf 3514795) (lf 17181032462) (lf 3514795) (lf 3514795))) (node (node (lf 123156108083344) (lf 102262098051100) (lf 107764488110136) (lf 123156108083344)) (node (lf 4228325409) (lf 927840486801653812) (lf 4228325409) (lf 4228325409)) (node (lf 57731273252903) (lf 1022425978070679588) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424567) (lf 127553281785876) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646745) (lf 3482023) (lf 1153022670011826202) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 13691502668) (lf 140751984590928) (lf 90673421238059478307651620)) (node (lf 13893197963) (lf 963882476483821644) (lf 13893197963) (lf 13893197963)) (node (lf 16040911023) (lf 7231790286609372577804) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 954858787440328750) (lf 87967239110688) (lf 1812111379)) (node (lf 31339638464533) (lf 1135009369000722476) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623764) (lf 139652204838996) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 139654554501334) (lf 666610815545278478) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 102265185853586) (lf 917511) (lf 1153022671488221232) (lf 102265185853586)) (node (lf 4094124085) (lf 927837188266770478) (lf 4094124085) (lf 4094124085)) (node (lf 53332690034767) (lf 1022413881966198798) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244303) (lf 6051252713483388846100) (lf 3244303) (lf 3244303))) (node (node (lf 88255274414894044227608580) (lf 113257214492700) (lf 140749837156408) (lf 88255274414894044227608580)) (node (lf 14161584323) (lf 1008905279020679220) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227529) (lf 1022420481317765168) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195205) (lf 87970996813846) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 828744800177422358) (lf 1335429)) (node (lf 1035920284480454790) (lf 1144039658134208540) (lf 12617236540) (lf 1035920284480454790)) (node (lf 1630279) (lf 8265060181606887161914) (lf 1630279) (lf 1630279)) (node (lf 614443) (lf 15235252284) (lf 614443) (lf 614443))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 738678305187987488) (lf 80999653353768227677749252)) (node (lf 105015240155303) (lf 123155906297946) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523106831) (lf 954876378217087054) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 87970325725196) (lf 974899) (lf 974899))) (node (node (lf 810731505810817156) (lf 1008908580038639674) (lf 101166076067876) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 1144030862041055276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 123152819290202) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1139548161054703804) (lf 792711605111881742) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 105014166282395) (lf 102258474057756) (lf 8560172052492199690288) (lf 105014166282395)) (node (lf 12685099188) (lf 126455514972206) (lf 12685099188) (lf 12685099188)) (node (lf 15101264032) (lf 1022425977131155478) (lf 15101264032) (lf 15101264032)) (node (lf 3277089) (lf 7231916391796985692180) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1220741) (lf 3244383) (lf 10066984982) (lf 1220741)) (node (lf 12416524455) (lf 123155906297900) (lf 1044939574134685758) (lf 12416524455)) (node (lf 1646665) (lf 9298122885732774887482) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 17181728848) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955787) (lf 116553869918213) (lf 8560081971703559094304) (lf 113810124955787)) (node (lf 3288719401) (lf 918829986595848236) (lf 3288719401) (lf 3288719401)) (node (lf 53331750412365) (lf 8412724217184495861838) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056371) (lf 1153018271025725452) (lf 2056371) (lf 2056371))) (node (node (lf 3825410071) (lf 1144027563506122759) (lf 792724800190939174) (lf 3825410071)) (node (lf 466969) (lf 16912449580) (lf 466969) (lf 466969)) (node (lf 1777753) (lf 1144037459111051360) (lf 1777753) (lf 1777753)) (node (lf 141304291885280) (lf 855762000834707470) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 2214830097) (lf 1135002771930857500) (lf 7305757431078695960632) (lf 2214830097)) (node (lf 105015911243935) (lf 9371783757939645825076) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076771388835266596) (lf 1022420480244023328) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359023) (lf 104463537258516) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1187975) (lf 3539303) (lf 7010510430214329516058) (lf 1187975)) (node (lf 11745452195) (lf 918836589168787514) (lf 13288210502) (lf 11745452195)) (node (lf 1663051) (lf 9372080998813587701818) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 6789041407241773760524) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 98964972404780) (lf 855771895499833376) (lf 3288604689)) (node (lf 483379) (lf 98962086723628) (lf 483379) (lf 483379)) (node (lf 6107619411) (lf 9371909876321398472788) (lf 6107619411) (lf 6107619411)) (node (lf 16443547829) (lf 9395896332) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563942553) (lf 15033491552) (lf 11140726822) (lf 14563942553)) (node (lf 103916399648939) (lf 102266258800686) (lf 103916399648939) (lf 103916399648939)) (node (lf 1008925627905638600) (lf 1144052852273938544) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3211529) (lf 6493929535256949604372) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 927853678659469340) (lf 891813887597920312) (lf 11208532131)) (node (lf 4094042145) (lf 954862083089530932) (lf 4094042145) (lf 4094042145)) (node (lf 131407277777095) (lf 15235055652) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391803) (lf 1153049057888632852) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006739467) (lf 3391859) (lf 1153024869035114522) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 1008919576832639054) (lf 17180639312) (lf 90673421238059478307602444)) (node (lf 42336231399437) (lf 112157702963276) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144045712428351662) (lf 5903633720499123699724) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12013707411) (lf 1135002771930857477) (lf 1153040262600785952) (lf 12013707411)) (node (lf 103916265447603) (lf 1008918473160097836) (lf 103916265447603) (lf 103916265447603)) (node (lf 117112149942421) (lf 14362034262) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007675) (lf 7305586271203111387150) (lf 1007675) (lf 1007675))) (node (node (lf 18143888236565) (lf 17046683653) (lf 846773492338098224) (lf 18143888236565)) (node (lf 33539064504349) (lf 954858786031042606) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701903) (lf 78071970005006) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195157) (lf 720657309608706068) (lf 3195157) (lf 3195157))) (node (node (lf 810740302977712260) (lf 116555749425180) (lf 7969849227131725791292) (lf 810740302977712260)) (node (lf 8338874188302428700867) (lf 1135006070466101300) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608659625) (lf 124806381568048) (lf 128108608659625) (lf 128108608659625)) (node (lf 3260743) (lf 6936714444521079078934) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 8560117995003019984918) (lf 1204363)) (node (lf 2751782949) (lf 917532) (lf 107764890763326) (lf 2751782949)) (node (lf 118211393167559) (lf 7896134307331279798330) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056429) (lf 15235317828) (lf 2056429) (lf 2056429))) (node (node (lf 918813498284261508) (lf 3539327) (lf 6494001599448057430048) (lf 918813498284261508)) (node (lf 131403519221903) (lf 139648580960346) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465414) (lf 8265105228598277226574) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111830139851395718072385586) (lf 90169349013516) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 12482723847) (lf 103365099356196) (lf 1237015)) (node (lf 3825623063) (lf 1144031961552699436) (lf 3825623063) (lf 3825623063)) (node (lf 119311441748119) (lf 1144039658134208602) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544902398014) (lf 6936804512115580141582) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 87421577519247) (lf 117653515894812) (lf 96763332132912) (lf 87421577519247)) (node (lf 16912982196) (lf 1144009971320356910) (lf 16912982196) (lf 16912982196)) (node (lf 827491) (lf 1044959918186889238) (lf 827491) (lf 827491)) (node (lf 3195173) (lf 1153018271562596372) (lf 3195173) (lf 3195173)))) (node (node (node (lf 122887) (lf 3408225) (lf 10067099670) (lf 122887)) (node (lf 15637749925) (lf 138549069316140) (lf 891820484667686980) (lf 15637749925)) (node (lf 5436416069) (lf 12482986042) (lf 5436416069) (lf 5436416069)) (node (lf 7584194605) (lf 140752723837016) (lf 7584194605) (lf 7584194605))) (node (node (lf 7600770206283894702214) (lf 125353251864604) (lf 7231952427191074488352) (lf 7600770206283894702214)) (node (lf 7583703057) (lf 95663551791148) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434513) (lf 9371972923417646891086) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224480056518695862450) (lf 828739302619283468) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972893717) (lf 14228168788) (lf 828753596270444582) (lf 5972893717)) (node (lf 101716906541208) (lf 7527082325669036064814) (lf 101716906541208) (lf 101716906541208)) (node (lf 12691792317210438565960) (lf 9371981942711529554020) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17249059040) (lf 882783598598979598) (lf 17249059040) (lf 17249059040))) (node (node (lf 10625756950164750401552) (lf 98963563118620) (lf 846777891324133432) (lf 10625756950164750401552)) (node (lf 105015844126878) (lf 918833287546896436) (lf 105015844126878) (lf 105015844126878)) (node (lf 128108474179749) (lf 15235022880) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522863) (lf 108861583835156) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1187973) (lf 3457387) (lf 7231916395095520575514) (lf 1187973)) (node (lf 12550758539) (lf 12483543098) (lf 8560262136579375169606) (lf 12550758539)) (node (lf 6107553867) (lf 8412643151291691417676) (lf 6107553867) (lf 6107553867)) (node (lf 8523735143) (lf 639588118269378572) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 125353251864620) (lf 882793493264105504) (lf 10805715087)) (node (lf 12148170915) (lf 1144013269854748716) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 1144030862041104468) (lf 14295916739) (lf 14295916739)) (node (lf 8523800663) (lf 118756651761676) (lf 8523800663) (lf 8523800663))) (node (node (lf 50029725442059) (lf 15301910628) (lf 140748629196838) (lf 50029725442059)) (node (lf 105015911276699) (lf 8265060175009817395246) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008925627905540248) (lf 1022420478901846028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326217) (lf 8559964871516177481748) (lf 3326217) (lf 3326217))) (node (node (lf 12013854883) (lf 1008918473160097820) (lf 140749837041720) (lf 12013854883)) (node (lf 1441185969646010400) (lf 9298113875234985246772) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 131407143297191) (lf 1022420480646676518) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522875) (lf 7010456384819777716246) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10403029131) (lf 3449251) (lf 108861986488346) (lf 10403029131)) (node (lf 34637904994343) (lf 1144027565653999694) (lf 1044953867785846872) (lf 34637904994343)) (node (lf 12249124496039062568972) (lf 123158993305676) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129454063665) (lf 7010438364923710062604) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161207443) (lf 918833285130780677) (lf 140748226543648) (lf 14161207443)) (node (lf 103915996995733) (lf 1144026463994478636) (lf 103915996995733) (lf 103915996995733)) (node (lf 134704470204565) (lf 123159664394326) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072701) (lf 84671925010446) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025429) (lf 98966650126364) (lf 8560136023695180660784) (lf 33537051025429)) (node (lf 68723570860061) (lf 963865985285799982) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418639) (lf 1044959917650018318) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211543) (lf 6493992585651732906004) (lf 3211543) (lf 3211543))) (node (node (lf 1026919682362613892) (lf 1008923970718318620) (lf 107764756545596) (lf 1026919682362613892)) (node (lf 97926681079912863791333380) (lf 9371954894725486215220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1049465172316979368) (lf 140749300326448) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457357) (lf 747680006884605974) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p37539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x217444487b8a7271d3c41953918aaa01ca9c7c647271b15f4379938b0e0222143a9882b11264b029c5c57d08be1994379868b0d1e1c6c9658562a7132224416538788d611a4015538588ae1bcc0ad8bf50afa159c9c1c71b25974b2c4165381804e05b29bfc6bf26fb02341fa810300554dee14b82caa6f30aec34153778bd2174a9bad34d11314dce34a871aa6e316a42d5802aa6bf19443278c0d26be30029b7c6df0afe1c6a9b6c88d0fff21bc3ff536b8dc21c6a9b4c6510e294d9e31f84b908b2025423e53658cb24d8e37986e10e394d8615d8adaa6bf1b0c381535d8d064d6e443888910d14d6694b88668f6f18fc99986830f6e225443353578cb24d56379871ca68b1884233846d0b8a171c36a840ea67f0aec343532ba67e1c7298ec5a50d9e19342e247d78de60eac38e47bf817609641db82aa841f0964155420d8f7e303c9a2820d076a2d22106d31d0f7e303c370820d181a08cc11c86550402083c33a8c0517a230249a7932b0e361d2444c88870e96214c3eb5345841a30349a2864915b54c8e9918892a68b186c312931d047208cc1068c0d268a1efc60786e10de2195438e88930ea62214381935395b60e4c4e053458d821b0c2e28c008faf18ec37886550c4a186c2d085d30bd230042e286c10e011efe1068c0d263a08d403880690caa080448786710ce619ac5e88c091692301431d821b004200a4060842f07521efc5d987d7230b0eec52a47d7981219cc5a4867117a20ae478a9185093a46323dfc6e50de2094416b8291068e126e1be8ada852316843eb87db0e921d343dc885110be0a442ea849b0c311d463a887be841b243c1069345181e19cc335821aa68b4d4c37083ab041a243c9a2821b269e19d45e853538dc20eac336934526974d3c5e853458de64c741198239265e30042cf865504021c8c44c889b0e961d3442987bd268a2d241078c0518124d2c2e95345a68a3022106c20d18114d461e9832ca69f15f45fa420da63a082c5a483a9041a3014372823304724cbc600859f0caa08049a593450ba61eee3dd934d90fe214a9a2c65504024d129a0c25105154cce12582b505154c76100931d03ae2fd49a08b49042219d43398bd1181e117c2be9332a697179c2f4932f18014cce6048c0526561d2441686dd0b42195438d929d11322f743a588530ba617a460086d526654d0648782792682303c3358218867b0cf430c5347883217529a0c27917ea243c9a0857d268d4d262d086550c521c7444c889b0e961d3442987bd0baa0a3c20b80a509594d1e5e8866d04314d065fa86e126814d169a1828b04962b6a9a1c2b515b54d0637a865504022b6c1258c0905720ed4391933fa63e0a2a99ec619106221bc42f533b8dea158c3478704a6730b5c1a353378c16185c343827d09454cd612882d7069d4cce312861b26654cbe312861b265d1c6e379871aa667171495585caa63b243c98e53318da21c3a995c6dd0de61954995532f8d9e1712996c56308fa20ac44a87faa657225c38d532984a20ae414553278aca1c1c992c82b26472254442532190de1ef298fc7bd10de226a98ec2130cde085a98dc04b042619bc970475b90ca1d6a98cc3eb085d0c6601c823303ae07ea187c30f0d520c6298bc0e7039d4c560258235052e084a989c7772623220c3c9530f81f203dc35f530d85ba0d8a985c6b10d7a14aa984d309215208c485b5309845a08bc8635307806e054403952ed8bba113c97645df8b4e177c31a530583ae07e2981c04d07e2119c21653018b4a16a420850e3a602438c21f90f0a603111c22190dea5ff112c24252fd82b2115497b52fb8cda4be62338634a5db012c97640018016000413281eaa5ef012c11b8072a5eb03d408b52f3877e19cc1e152f181ea054408b52ef80d601a402b92ed842e00a421852eb82aa0712974c04d089e01ca973d1010cfe43ca972c5a70df61ba435f52e386060ce204ec03501391e7e441879ea5bf012c96f52e18466012c0eb8216a5bf085c00b80728e131d4c4428708a5bb1bc43ea87dd0ea61d3c44288330aca159c34786090e114b6e1a6869d0ad10e360f4838d04e94b6637c864d0d9e1c4296bd2d70e1222143a987d510ea0d1c30a869ea5af181c305869f068e1ff643c887f0fb109d61fd86c9012a167c2db884b0e961ebc3fe82750c2e11fa2acc0670ab14b5626985390a2d4b4e0dc858ea5a319d425a52cf912a1f52966c89510794b2e3a48896a593109401541cb8566072a13ac64b04e94b1e19983dea58b0b7418b45c38b4a170a961c78110fa1dba960c6f30cca117c38d86950ac53e060848f80a57f227c1f087eb8ea21faa95ed29710794aee383860b068d4ae6202802aa56f169420685caa56b1b1c324838f0e054ace37986e10e3d4ac644b92af91121f5a13ac09504e94ab61698346a557114c30052a98de620ac41687530e92221444b87010c0a1c6a953c76b11022022952c6f30e3e225c3a4882d08b6192c95186990ac54a8e379866704961c74950c619112e0cf6444885c86770cf4036833aa53f0b5c1a6529d8dea13542b1529b8566199c1d683dd0e3a4a663f19297912a224a94ac6d10e2d072e0dc838707c107260e4806703954a4e1f88434a52315cc22c8419093d4a3e033806d05994a36128824d158d17ee1b88373134d17e62fc80710bf5) (ReplayFast.packedGroup 6 0x1cc23a9c7530f554ee6416871aa76f196438d53b590be1862164c20d05924a1a9d9c6eb0e554ec637886df0e3d08361068bf48e931d2444353ad812a3b829c2c4b90d0d4cee12c8b48905b1bd444988970ea61d24442882d26761824383420d94aa083460782c9270a0edc3c5538598122b6c15d93ac8a67096431a420d841a14cc39a815b264e3034164839f27094c9e37e8259077219cc39986b106d514ce1068533181e1cd46048c0d0c764c9c6048b4905720b249d6c2c5235914ce38c8532a75302ec25853a5881a12129c2cc0916920ae456d82c5071245f29b9c4dd0a5d4d4e35486bd0a094d3e37e8259077219cc1b186b10e654cae19883e4a64f1bd416486fd04b20ee433987330d621bac1b18be906da135c9935315912a20aa299c2c92656303429986f5181e4d3c4158753110a4c5430293530e0d4d3e37a85670aca183c9b9532b8dea0834164890d0e6a303c6048659262a225c3a4882d0aca134426a84d717ba2fa42a486d10a0a165c844814f25e94c56164934e841b083452a52a58de61c82487c83f0b21211633287208f7b1bc4324838905661c1c1f0874f910e22243f245338de2224c44b87530e92221441685328e9b1d3c42245338ace1594304868f0e0108365fe820d0a6618cc164874d0f7a303c3c5c3ab24611d363a689c103722b6c1b684570592056c5fa86f50ace20ac3a9878b107a06342c880951782119c5e884bd18111d3631986290dfa243c486836706c6059c35882e30baa4eac6078bd10dc219949c2455b8cb24daa299cbfd05920e841dd8c0f0de61b8438f88930ea61f8c1db8b491382072c56d420d8a66097c0b4820c8a671d342ad820d841a4cac3de8c0f17ea0b2437e853307420edc19d8b490dc247bc7258635254a0da490e82e307a60f548d990ff262a066c9ced15f26970c9c82252a585921bd438f88930ea6221431b836d26be2f049528ada8a671ef460782c90a6508363de8c0f17fa0b24995820d0a670eac91c420d841a0b2419d91ef22be0c9c822819b0a6643fa995c73f0f7b0b2437e83bb06d61ac42ea820d0ce619ac5a487bd1809156e3a68bfd17ea1bd416486fd121e24340ad816726e227042ad8c0f07764cac31a85d50e6218dc35886eb06c62fa41b6870d09ae4c9c606532b8dea0b243388bd11812117c25e856710561d4c41e81b90b21156e5fe8bf51382056c164932b181a4d2c2ad8adaa6574cac9a5c65918114cae4e0815b17ea1bd4164932b06da06e49a5934f87561c829a5c6f51126225c3a987490f1620f4416818b0b1e1594083853709a213545ee93498da21412995cbf526562d241db815b0dea0b2437e890f06c61b8438d88970e9220b42b2856709ae117c5f48bd101764eb2995c15b0dea0b2437e932b0dc20ed439188970e9220b42b2856709aa116c5ee8bc10ca24a52995c2c906aa0eb4918455b8dea19241c987070ab6221434a8753105615928c2c5390a311d3612c8b4915b62ff45fa86f50592461460786670dc20ed439188930ea61f8c3a6518584b22d2412e862b0592243c1dd85d50dd2301410d87bd840e0ea48a8474d839627022adc649273a1c6a2abc55700de156a3a5c4df09c200aa2eac6fd07761cca299c1b913810b265fa82c9181e15ec5f4857d17a214cc56d825916920acc1d686670de618bc31582490dc21ef499542c98a66096412e862b0dfa46145a48adb121e1ccc3748c050436081c15983a922660b161648069058914ce3a585d517d214cc60786fd17ea15b45fe8a5507761ccc39886b10e6a0e7c1b1474b8baa2fa42998c0f0ce22f442bc8bf48bab29542998c0f0dd61bf41dd8733041a19cc3358b49180a081c1d48533181e0eec8a745338de64d3c5e885330cda19d46028c0916921b7415c8207076a4d22299ca55269e2f4429984ab0dfa1d349a5836b27522fa49a78bd10a6605a40b3890d121e4dc420b842b180a12c405d8b490cbe1b742d086f3076a1ef42ea45338e9a1bf49a5836b269e2f449d48be917ea15c452a8bfd0a661d2c29193a48e971d349a5934f17a24ea45f48bf514aa15c45fe8533094e06bc3a68629121a243c37e934b06d64d3c5e88bf514aa059c9d593a917d215c45fe8533094e107c0e081c300e64ec45a4862d07561d2a9d8c20b055d4e960c985968a671bf41b5862927624e94296c5330d5e14b29d8cbf50dfa0dac314845702b61bcc2a48bdd09aa15a44168749112e12cc05d8b49275f199c37986e1076a1c729d2c19f09654d2e487890d05c60b949d293ab26954e969a593a917d21b8417282e30de6243c4868a55275e00ac21284ad01762d241da93a509554ebe3a68a5527522fa435d890f016e0eac9d6874b16914eb617186750f7e12d415782350856085a2eac5d526ea1c729d5c46f08da00aa9d4c57b17e94e9e379870126464e8e37986dd0cbe1c723a5c6e10cce1bcc38e88990e96214c9d193a58cda302460282b9040e4d229d1c7bd0966105c2158c05273f16842ea47bd8402081c9cf8c048e9b29541d083b71692199c370934f17a21bcc38e889b0e9a1ef45fa857b17d22b6c12582b3051608041038c052743169c336939f88561bb42f2539da6461c1a9cdc3b90e594e6611c82330b894d163168071047208cc9a253978b4e16ac10a52a1a5421c6a9cac75310b6186242ec6190516)) (q (ReplayFast.packedGroup 6 0x10ce0268432a5270134949472f8df61cba396c6fb0e591cc637d87308e571bec39547338df61cca10cc04b043107e601c81f886d71bf41b547138df21c4a050c0350141078e2d581e287ef16a41fb411b806e046a08cc0370231045e01b81168183011c06040c5808e03122f2c5a70bc904ae024812a825b0124096412f809204ba061c047018502f602380bc817f011c05f409f806a027a051c035014504a60248128823b00dc08e45c58b4a17122e4c5a50b91178e2d385e28bc3169c2f041f7807207da0ffc03903fd07ee01c81fa83fb00e40fe441180761042207c03b081d105601d8414882700ec20943638dfa0d8a1b2c6fd06c90d9e37e836686d31bf41b452b58de24ad22e3c5a50b8d172e2d285ca8e2f1be438b47158df21c52388c6f90e211c3e37c870e98831bc46204ea180964e5a134c03b2601099613482651d411d0e3a18010a8c7081c5545461817a021ca2fc0890c6951765d082b91aa53f6621885a907e61afa73bce771eaa05f47ec545b8c5e097c12e86bf28b3138c272802aa8af18bc316808f26e140168989161064e4012a2ad0d523860f648c05453808e012c1544c418dea1bdc62054518c8a07a4137544fa3de0f6487f544d833a1672a25cfab02ee41baa24cecd1f6e060c86c544788de02dc047544582ae073aa21c17703063a22a20c159067150fe23384b0a87b3f340c18ee0a4473cdc9138497244550ee00d801d02d94f3e7dd907d02fa3b4a384c6f10e111f562d086630dca1f52443d3cf110d1f5610385d28ea71d4c3ea54398f760a2aa1bc6c30c821c0e37887028f6321bc3d85435a2423ed417791c2a867117c94e5049a0923dc40be8e8ea5334a641ef543184a24f8a382c6f10e094ab612892ac9efb3df40be8e9aa85f3df474d817d20a550b626b857b0ac9201e4378806a85715ec38d504b9d0a3a4c0be904a9d0b05dc0c18e848e131c243ea542991221fac1ee54278a3a1afa3e4c1e90f9150860f49420a84b0b9c35f513d866644f2426c89328391f26322859f0d960e0416883330b660bcc426886f0f91508e126837127c55086365859f0c8a0acc12583810b6609bca0fc84b10fe1eba429c2b310a5507616883330659506e1469419a6421f6a3fec7fd0d3d505e10f8deaa82b4b3c3f15413806e00ec28385370b19214e125828a900b214c43f88048ed721bc42640a9807e22043b580a8a82300fc054540f8cbe17423acc87d0eb201523ccc813037e1f843cc540d899a4fd69fa8054a817212c43f888aa813148c0d7482390461df6440877ca7fb21544184877911221dc34f4d01837e4ff43c0477791061dda678c0ed0241327e64f856d0ade15c46544c9f993e32ec2bc8d00993f15ec2be8c9e995732ac2bf8cf0a80f33ec2b98cb4a80b15d42bb8c9ca62305340944763a6221d8a3e7c87f0f9d500e1c18add870e2b7243cc87f10f21a7a412c87d104950063c893ff91021daa9fec87d0f294fbe9fe93ef19f14ff62bd857f1965202e40593fb91061d8a9fcc15701ce01ca3e6d2af0f991d6e02a875b104d4fde02a84cf27eb1d6443e880ca7e7011c15747a190fa1e829f8d29907b920ce0ac807282e31b7c2bd84d70aca20cc42387dd113a0d2c308872282df05c400f816ea7df15f465353ed826e051428c53eba53a1b143048700a7d30d2c998856a8a17089c0f545038a061a9c28553e587e60fac28053e18c920e24383539b85ca0b8c9c3535f8df619cc9cd53318fbe1fb441a52cd8df61ba4335872ca4a71644415d2cd10551c8637c933085931bd42b883a70e41083610682c91765216e07381cc903f21fc40f420d841a2fd2211d2490b5e449a106d3e5181a19445e0845b15b609343268c010b3e302437b820d0c6e187c30d885b0bd230142118be92542303c374872a88474f946068c090c9a300442d85e9180a179c328820d0c3e187430d890d27661bb460785e30bc20c64215842908462f44208857d24a616bc896485ba7ca30343288bc108b62b6c126864d1802167c60486f7041a18dc310861f0c364d7c5f493b3181e196430c885b112a219c340868309720ad45e88b49096202ec52a535fa7ca30343288bc108b62b6c126864d1802167c60486f7041a18dc30f861b2542303c395935f0dd21f6c602886f0cae4ed2950c6590af61b7c950535f95b6093437b820d0c3e186c39883a105ae0dc41a352db8dee058496d53398fda1f7a449c7d110ab21bc42a485f8dee0ec499c449b85660a32106cc09041a303c1648bb30de618dc9f48893112a22149af93e911262254442849b1802167c44d886f10be0834607865917ea0b245d986f30c6e116c9f0861889370b245d9864d093630329f4c20d181e4f9e1d59364a6bf2f04328935f15b60df4606471d8de61c7434b8346a7b74b3c442420d841a2ecc9ed8c0d27cb126c44288950faa0dd49f093e38dee0e8c99c53e1849a2b6a9efc5830e81126e37b863709361c1a9eec4d70ada158a9edc20d17661cd4328870d17fa30245e08adb06e24f66261920aa7af01c416653d5907a16429e9c6fd0e221aa41b153d18c7e4cfa9e7c889107d4d1e2d09346a79b1b7432f871aa797038405f53c9883217429e3c5e90d054f161208342a787119c242478591021e129e0c75b00a94efe11f8600a77b135c28c53738a924dca9ddc6fd0772) (q (ReplayFast.packedGroup 6 0x5596366833305a2558e08482f498e312dc638556185de3a42aafc22b278155761dc825926be1ac41b555338c8654ca3b3c7670ef1556e03382caaab309641b5555788b611faaaac10909e1554e1c18bda908321042c755519a1614e4674480b9016026aaa7c6470e0d54f61c5953caa9b03ec095554b8d2a183c2b15549984a12dc60c55478c560daaaa2c6d90d7d550e04a847eaa8319b4376842b0bc11b2e22a86028b6707a436585b2aa7f0de443e553d8d8a1c12a9dc6d30e2154e63058702aa37191ca8d553789aa1592a9ac67307721ccaa99c3fb0b6d54c611d82caaa5f0d6435f552da1ba0d54829552ba596159aa82c37f02c25412a94d45b06d153ee39787310d6253eaa61c4670cda530aa93c6d70b8554963728d4a972b199c5ca552386fe54860b08170a93b1b1ca4e551f828e04a2a8ec2070515546e3248af89127224c19655198b421b9443c551785ba0d92971c66925c5545612f8366aa27179c2f1551188be116c630550f87221b1c382550d8ebe2212a85c7590edd46162699184aa13135c26a8cd2aa0f0b5c1a45505a5ba0d22a81c14d025d540632781f8a9ff08dc10c54fd8bce1712a7dc62b06c553e636a844b082153de28285030daa1042a7ac4dd0a0953ce0aa8340a9e3100c28054ef87161c1aa76c2dd062553ae1aa816ea9d31bac39954e7829204a2a72c7770ea9538e0338560a9c3193c20954df872a1c5aa6ec2d30699536e1b8824d0695536633a8634a9af134c27654d58dbe14e438f92bd0b1d534e1aa83c2a9a30b7435f54cfa7ea132aa66c8970e921c02a65c6410d861c02a64c25d298f097c3a554c581020272678c4d519e1530e21584aaa9830fbc20754bd8dd219ac39552a98c920e243814cf18d8a33c49548563112e52f2a5fd2970ac652f6307871aa977008417354b9a7261592a5bd3230e0552d633785e0a967194c31a54b187d610b2a57d3db069120663ff8818a95b19ac374844d08aa1782a55c66b0dd217942f094a98472180aa53c6412719529626e8500a94708e410954a185f6045aa4fd3890ac552761c88702a9370ff43f08054a9331934367870ea92f096415754778c9a51daa4ac0850179524e11e8340a92309142fe548f848a1802a46c673054e0ab412d80bea9170aac1568257042d52261128758a90f054408b548584b20d8aa41c085018952069878116a8ff513c8d953378c864cdaa3ed3250e0533c69c4874919e151ee3be8746a8f31b542e154778d9e170aa3ac46728e7193c9d253cb810a4f2aa38c085017d51be23384aaa8db116c436546b8ce64ecaa34c6730e6120ae415858e903716c4276881b109d519e3238700a8cb193c36a840d0b85220625b8880a8c31934390542d900e20c2a07c6510e214fae33893b2a7d3194438753e188b6158a9eec23b03fd4f2622f8562a76b03ec094533787f616c299ac2430c014cce338872aa65b038406152e38496212a256c62909594b6e1f58430a5af1d0c3a3529d88b64a72148c66905214b0637b93e8a5431bcc95052bb8cd24cda956c6f526594a7e37892d6a5371bc495d5291808e5182742c45b25b505c637b817099e31bc49f547b7856a1eda44ac6f32535222637193c884eb192c13a48838afa4b02440c661252121fe0c28e8490fb1bdc956487b808233c243ac5a1281d21be379942c90db1bd49ee450b8062142a432c6f127c1218e32e933290c30ebc99a4001844e000242cc23d25c5212607282cc86971bdc1a545b18b3e16c2085c02f021517462d085d083db00c40f641eb806207aa1ffc03307fd0ff601983fc813700b404d4097805a025a04cc02d013104860208120821f00bc08740a7807e029a055c03f015502b601f80ac8413010c1044111805e0442200c033080107be01881ee821b00bc08648478dee4a7a20ec0450839106e022841a8e3f1bcc38f45d38b42174a0eac88903a91eb644487ac901f2224424475f912a1d7a3e5c8950f95004643280108f4721943d1476790ca1d9a3b8c8650ee11fde432880e8fe321943fb474590fa1d123f6c87d0fe11e0643e87808fa71fb43e947b58fda1ed23c7c7ed0f1d208642388209037211c40d4801908e20023c6c8470f19212e43793b4907721bc43647c790fe1f1a40bc87f102d1fce43f884a8fc31f843f948298fc220a2409c7e110251fe63f087f88fdf20ec42c47a590761e923d4c8830fdd1d0e44087428f3722043d4469f90f61a7a3afc8750d3d186643186188ebb218430c41d58f36075202ac75f00a91d5e3ae80548eab1d5c02a47478eaa0152008c74700211d163a280108fbf1f7c3f6889f0e454dde32b85a126ed21163798844868f1bdc1a3434f8dee0d3a1a4c6f706910d3637b834c8e031bc438047078de21c1a391c6f30e45159e37a85668ad71bd42b545638dea158a2b2c6f50ac915a637a85688b67167c2d945b58b3e16d22dbc59f0b6d0e36325838ca623012498853cb808e4f2a9ddc67327754ece37d93b2a63708cc98d539981ca027294ac6f925294e5e2d29398a68b018c9a25319809a4c623dfc6750f7d4da637c9368a6df19949b7530d8dfa4c32982c23326094bc601b92f0a5db08e497652f5806e4bd2980c07f0139084e0258212842b012c10a42178096085a10dc04b043510c60268430886b013421a442f809a10ba216c04d0859) (ReplayFast.packedGroup 6 0x5a16a0a83e0986315ec2b88c30987730bc2ba8c3a8eb71d6c2a056838c36188c155568183be0b9aae3c14d2b8d59fe0798116acfb13840965679829a148cb3c567b87d6104ab3cc44d0ab959de09696758a4e14a435f5673846e085ab38c0f3028e04b2b37c1d703ed59b636893e8acd70b8c12e8362acd31794a5185e0accf172c11f85c2accb130c25e8b5aacc7054c97a566181be5252b2fc049008e06c2b2ec0e72889596e26b856a8b630fec2d856598b4e1bb4aa2553b872a54eaaa2c4dd2a89595e2b59393113a4dba444c5a1111159560a4812aaca71c0499293c8aca319c42ea564fa5524d6c9bc531188565504b2485350bca4c4411c80250425593685890d7079a4302b25c0670251592621586ed0a5550ae36f942aa5f7169c97d5647a672227c9aa52b78daa4adab22c5e90cae4de2b21c6710955590615d826eac7f1bb42f053798c7e4de2b1ec1c10aa216722d8c5b108f6213e400884eac7719641d395aeac734e4c4478706ac6f50541ee4871900221c2b1ac2bb07b9264e1268992ac67158c9c9889d07561c7ab18c7350e4158be1228340a98f1af4af994c706d158b63588310ac57103432785cb061a1422b14c30d0a05589e95f9354ac4b0b74962831102a20462b11c63b29dd203e4078868ac4313742af561fa52e4d52b0ec37f0e0d586e2f485b086f31b1c1bc8702ac334d6438d5617881a1422b0ac3750e0d584e36287008247009400f812326e9584698795e8aadf10c421693032add583e096960d81fe03f435f560980fa037404e5607804a0664a73448f891e1884243479981b21e6426455f385c609741b455e9829e0462aefc0d90f2a06faaebc413081e193c97c55bb805a03543a3544f8c4618cc245539d804a00840b9526f83060432259c6d70b9512b625684b29fe719ac399412fabe63fcc937806f00e204bc8d98341289d04be937807100de01ac7f995df059619ccafb83410e6204bc8f78297273949beaf98ff321fe577ca5e858324ee162c94090a70abe57a40368067059a46ca3cec27905890826104879ca14f429c3004ff39fe60aec93795f7147949beafc8ff2a1ef0ae45634ff3abbe3fcc2b984bd21ee575cafb8a92a1ef3fcc24895df297a10cc7f984bd2346497424e96091e8d3fce7f984c324e93fceaf995df0b0656ec7f985890b0e43dcb03926f0abe4a3c8d15607a4de57dc037812f0ce611348d1925d2072581c28a84b314e543de87b960d2baf01ac03895d6ac1b157c03680672baf0b2c8d150f7858a46aa7f9c58321720394879858521ee3fcc16590eb80e2429e036855e9fe752f433995f70e620a5c85390eb0abe05640a690c9064e3fca875c06f08aa1134097910121d63fcc2e78515151d56eeaf995bb037a131c87955bbabe6577caeb95bb2c165834864555b80da556ab06c2c5251e19ccafb812f0e623fcc14b8327214d582e120928f068156eeb0481b90b123b74add8f46ac130b14b03c67305361cc2aebd5f32bae42e2b02c155039d580e0ce84b0ac0319c4a1f55ff8d421abc28255f3abbe160caf995fd82ae57c4afdc06b039d57ce2c181c92bee0b14af995f985720aec56355f78ce60ef439855f58c3618a424555f3a36646ac2c291a2abe3055c2af55ef8bd23422af6d5ed0ada15cc5b455ed96fa15bc5b355dfabbe0aec15c946b27d657b4af7927690b3055442c55ef957215bc55f55edabbe0aec15c946b27d612f455c55eba59e1f8c1ef55e9a4ee579e33f928aabcb115430055e382b20d02af0c77d10f5577ea3595dd858a46c2054c07b0151576e07382cb00da073aaecc0e3288956ae31d95aaabaf16248d155d580e20b2aae9c63b0d8e0e1438155d190761fa2ae7c2290062010409b93c0ab9b091436555cb89e613e435f479b820201fc1ac817284131e6c10445bf8b7e104aae4c1010d7d5706076810c8f4b076c0fd477b8602045a3b4c2330425042e2df860280a713ec08c404f80a2013c02981eb0f4a1dec3b4810b0012025a007c051009e002c00795c0ab8f148c09655c581ea0462ae1c5dd0c01570604b8767021956fe03f809eab7b022c0b655bb80ee504404c876da7f61db2adcc10b0efe0482adbc077015556d6033855eab6701f406e80be8e3b4a5c967871cab631f943f192af252e1c72ad7c6f72b5e212c3ed889b0e3956be349869b2b5b4d549588346a59351649ba852b024e4b22ad5d35d0e0156a69d5956eab4f08f40fc55a5826a5664078876f0f020482ad1c4d709a63372ad0d40b0b61567e34b8346ab3b033406590b0ab3705441828342ab3301eca08559781b2033c7804f83805e00cc0188f82ab2b111471948118fde2042ac9c151062d564603780710681561e0349586ab1f01a40338342ab1b052c1a0558bab162cdc1ba8aecab170e241b88c52ab13303c3668ceea6eb516429748758dba4e8c9ba8874ab0f019c1a0558580de0d0296dc44b25b5265e1b783810706265aac1c023013956061c48375070a2b3295ed2bd0b214b5e1c9881d8c921c1a102c20525ad06460c8878f103955fe0a9811caafb33ac6488c0b1a860e3459a557ba6461c1aabcc095032155de29c810909a613baabac0e3014555ce0a4812eaae3037c061477f8eee1dfaab7c66d0c6955b603f816caad702140b6556981ba028aab3c6d3072a0b74388862306d1)))) (q (q (ReplayFast.packedGroup 6 0x56dabd8c23b03f15676067959cab2f036cacb551b8c76546a43dc13310f5218637b8860af170374bc557af829e5712b7cc0e12df15eb601f8f4eacf7112cb3d56d981ba5b627f9c6e91fe55eae3289294a963112ca58531b83ae4c6a98cc44b26314c1601c9304af5319d405d82aeac8f0ec4b23885eaf4f1ba4b34563786de0ae4b1b5429870a0ae4a1495d2a99b53349b154f985c253e2bd2d4b726c558de1d2963710f95e8e0b08566af4315f42b3579f8c12159abced33106995e6e9658722ab5b181430595acaf3311542b04833848220cabcbc23b05995e5611d81f6af271494096430b82a2047418583088a87103cba684128a7f14fc0288542af23111406d8746af1f1b542e4578d8ca21c5a27bc4f709fe1afabc5c07d2b6619d405e5789833e51c2bc3c04102721d62a93c1f72a4e07e2bc2c07100d60b32055c00d015502b624c80acaf07188425857818b0a1264264577f846205143ac43fd828a151a003c0330fda1d6400383fc809f0394980400f801e013abbec2ef02215deea5585f883c307841305779811a022c31a5777811a11c2bbad397042d53e616f802a8ed3075c3b447cdabfe141428194f90a610cbe16b832f0f9a0d1aa68c6fd29a11cb633983bd0e595dce16f82e127555dc622c847aa6b70aec954935b0d0d5dbe15c8682aedb5274168950caed72a5453f8579153d56d60a781c4855b01acada42a5855a18ac15257698cba0a32bb3c5a10cae4e52b44c64d2d115d9698686d32ec7188c38b54e1a9c2122a243c4870916193cb3d57618b521694209561b8c72586abafc0df28e15d760719300aeb70274247575983d2441aae0c1332b815d5e08c9659022d4c0e25692db2e724c0c33684b0ae8f103cb9c83ed09551d5e3ac97468be71d5c2f9571b885a5c6c21855c982065722baac0c91d515d4e2fc92b78c9e4adab47c06d2d1d5d3632785c4ae2301b403481c4adcb00cc21f93c08f0b1134039407b80f65c420b2c17900f200b406c813500821d1c3aa974d0efa1e149fd812102ca058cb72809909ae508c99893e08ec71d8c04c5751a782209c2a2574faa165662ba6c0d90b120104ba5d3c12e931e5c0df57478ede5042b49c1592d255d160ab8560ae870cec8b045d98bb21802ba0c01f01395cfe2278430ae7b056422a855cae77038c04e573987d6112c207573781aa11e404c573580f20262b99c6eb2e15340609a8d010241073606f81ccae63064caa6572f80ee0324a08572d889a10b2b95c0fb0259276e21f8479030627743cc857913b55ca611f92e8ae4f03cc09657258ce21cc200ec015003a01ca173c1db05cd0c26987811885f30c2417c86beae4710ec24a84c8ae43019c035855f09ba1582b8fc3ed08210fa602283e929355c761f592db085a5c6e33685e2a90f0c14a435719820605ca978c30525e15c5e04080830c695c5624c94108b7f114c2df5713846659bab88c49728215bae01796eaae1f068ca4a405381ea014ab86c6d10e25202e26e85348feb00d40718072899710fc067847900ee202c26547a988720fa420d83fd0f521fd2b85c6710e655b9e2568467095657d433a96e690fb0dbc1d2887cae130ef4109471d874e093438e57078dc20eac19993f126a95c1625384a90c690a7e14a829f0c69570e28981208137099c04d427780da01bcae1426d84da182c13b410b88a6042ab81c03102720104224955eae0310cc21a806b004603022acc06b0ab15bfe01080bcadfb091411e85c4adf7019c035855cadf3021c14a80c0821b06fc989810cadef0c2c1a14e6580f6029a43fc87f1cca05ec73656f58a26367aad2c0cb2b495bce0238057055e0b2a531c3a314c536f633f8dbc979b173c5e656f1907620c2b77c5a72d8a0fec64696ed8bd2322aa0bc5a51801371e6e394171bb15bae9e0877902195ba606e96e780fa02f2af0d5e10e8d5b960688079012d5b8eb718e0307ae37b2b71c3d507b237bab70c06f2bf557be2d285a71a1657bc68156df828e03cc08c56bb829e073a6dbc3bd0e653016b5d8c049b6b36d46db83d31b6556162d385a5048a56142ff55938676564c1a04dc7845608946e3401b8036015c04f56ddad4e36ba71dc3071c755b6e1208340adb301f406056d7adae37f41108deaadaf08bc1128ddcadab1e0c09056d3ad4e393ab68c2811afd5b2e03796caad9f38bcb66c67f1bf15b2e0388342ad9305240cd81c4ad8f053c08e56c58b4a169c67496c399c617a467356c182721444b5fc12110461502b5ec0f502355aee2f48c08ad73209c2a3567f828e59fa3b1c763037d5ade24a94ce9c7716942d58e3a8f8b4b3c3e24da7803e027a6d0cda71b420bbc6c14dbb8b5e36eab5ac13502415ace22a85fead6302c425856af8b4a169c2fc56ad9c5e162c71c481b8c860fec40d56ab8ada135c2b247ef8b4a16a4209966d04d11d5e3f78756909b1b941d487d5040e2132b54c33317e95a4601b9690ad4f16942d396a5942a287c2f48a1aad47054408e47e180aa1f8420056a1912e5a7e9578348ad3b35840c18d8ead37383c1ec8dfcad3336fcb4bce0b07b237e2b4acdbf1ac2060c0bc8d8f2cc636b271dc23d03f532ae38c8c9f195536767148e3b0a263672b49c24506715a4607a807f26e15a3e03481cead1b20d499c8348ad17117c2b356898d9e1c5ab43c3a32846) (q (ReplayFast.packedGroup 6 0x28846a18c91070e09d24f2c2bb22f60e1c50b89e507f64652c19c4e72d7a2ce4c12917b0576302c510833b0bb604247d05825b0666092c17cf81305e0b743699763aec60da2c13d82730670e1c1c18ade9f030e54c17983306aa4a3c9e28f80b067289416285db09ce4a3c08e93c530666064c075833876e471ac18c65d0d0560be59c8d5505760cec2ed916894832904b448738a573193c2e192b90b8960b60f981e2b0575f8cc00840ea703008c9c05829876e5f4ac13c9c5070226aac12c3811389605e2b484570c69290652083950e715ffe02a8813099129062ec97ff148160562e285c908960fac327840eafaf01ac03781c4956342cc7cd817720c12906beb835515620cec2ed84e714824a3cc0c811d1322603e83690c302ee3e9a520c33b0bb6605c52051d3a3a6603c59a45f3888e17cabffc5d91a920edcbebc33b1f03176c8e34d498676176c6a44e0d9f4e41b40be8ec09a930b146aa98171671176e1998c0e8bb338342ec87352ffd17661d08e0d2cd6176427385db1a922cecbeb82592fa60d9c60881fd03d20e0451396bd1f015f5e1d48ba48bb70e84c0a94850d525e3427397d70bb56076026842900555d661c09758afdf01c42ae4e0d8bb23834c0e839f07425fbc55985d384b219ccc1182dd06d6139c0b38ff32a6a1a8436d86ad2cee332c6a685d30402354c3308d450bd24ddc9a6886b26f22cdac11d305054e0abcc10c23b2fd1607670687388b6718e42f49645101e16cac0dc2a7054a19d4a385819a51e604e07381c4a3c7090c16651d385760acc5cf4e0d872a1cd42ec91d29c133834704875ea3a70cec6078d551672351c15d81e9066645a49ee9116a033478c80c851523a560360388216811b023403f848aafe747847d384eb239d176e6078b391a8e28941c68c948bb35fcc39a980d0bb61762c04c4d50ad15fd60248047035d17661d085d92fa660529bfd7390b864cbe22798028bb30e84b35864d0d9e169427397e330026054a428259067660241b3866f265e1764152819f181e355459c8381057640128bcc3cd22f1176ec068735072a606412c83a109ce193436786fd30365f7c0b381690236176c9bf8c0f1aaa2ce4c098a24a6ff1934367939926fe5fd4b89979503e20abc05782cca6ff1934367932f2f0a00a4c0195f5081d176e2d2866f0c6a6074c0f82cd00be015c05782af0bb608449bf581f8bee08ec2e2581d8b4a19bc31a9453054e5c4c2ed82110b961afc01d937cb0370cec273864d0d9e169417197e330026024337932f181e355459c82bb066645a2c0cc7353029605e15d9168b02b0ea45d1581382120aec7cd58119a5a33342bc8d12b01f0ae456545dbae26176c2e2580d8e6a2ad2997c6cf0c9a600499a9795265d602e17197a506d5602601d82590dfa18d41f6840f2736012c9f958078c021712c02c40f3007599c30085c28bb35c4c2ec932eb0035f8c038845303ee1712bf9d7f32fff1ce49a797eeafe75fcc55957fd8bce4de2bfdc63f04e55fe6247848b00764e1a43bc6f509aa21da9cbd3972fef171495585caafeb17142e5845326695fce39c839f05ba5fccbef97eeafe70e840ad816706b6150cbf7c3a91741150e16e86d71fe6169427386732cee54d436d8ccb2fda174c6a686611a56139c26a845f0a85174e15382af251e038408c82cd04820c522a1c6d704025fbc10b80290ba64aac2a1806f02325fc61a083148ba71b5c2e485e70ba64ff42b457ef80da08dc08c8314afdb07d497082a72fd70abcbf4c0e105995f9e410851aafcb02ec0d652b983e64ae2b3bd7df02ce096437e87bf01765ea49478235059a039c0d7967709595f8e2e5966703ed5f8636f8cd4a75319d49d457df84b20edc1b5461988b61864425933910623a12a4fd42b09ae15eca4f8896afbb5e94bea57db80fe0282becd39510cd5f5616e97d4afaf1b4cb3582dd06ca5f56bea80f5258a569c18957d585ba58940fc806d047a0464189432d865a0a2c99087d0ac5b1a84b1657d384b24c32be8c0b1095904ae079812aaf9f1b8494b92cf26aa18449f157cd93f231a404a8b14af9705e41f04d018cba3402be4c03900c600dc0308341061d5f1eac98310af8b00ac026977caf875e94af95439840e50e43ea57c18cb20e0415d9706af7f0e04159824b28a15ef619983a323695eee19983a923695ee61ba8251286e4f6c9f157b786ea1c0c44292cf074e1b849f18611296d5ed6227842ca78f0ae49e357a78cc617a468057a5804200940b6553f8cce0ae495f92a4a96f52dc9aa437986f24f6ca9f47d58bd21f52ad4c5a72b5154a637e9528a99b18eca6657818c765e923e6c4dd0f99043609d810c87d310e41f456f380b65bca531c3ab14c553562ba94d4a8b71bf4a2d4fd9809a3f62956c45b2559591e3709646aeff1114bc0576f88925dfaa6bc6c529ad4d6e31d935a9a0318ecbb7471d86e21c7261dc0f11a0105960788164986330c461d412380c2048aa8fc0f32a3d58ae36b962aabcb0914af250a788aa429a3dbc65d0f6d5df633597a687fb11241fe571d827a5df203dc0cf00f5026e069809aae2b033cb8a45d984721762b7bc44b2e39570e09c95c2a4df0544b7b45a3827649ba0eac5a303a95e4e0a69792aecb0e54bb2405382a6014a085c23f02155ece37595349113198444455b78192) (ReplayFast.packedGroup 6 0x184c993815b0ad10c7e26a9315066218ec36286f10dfe139cc41867304b24c9c9a7935b2a6a056c1ac839f0d421b6c2b498952fda184c327875f30460c7c18a96df200d620e26a8ff30666205c198863b0d8a1bc41628ac716922e5c16e98952c8a54645c9831d0dae193cc418769226561be26a8ff3262a0ac415d8ac715b62cbc3398259264e4d6c15398950cae1b940ad86210c9e0804c2e986eb0af09e4162981787520ae48c55677840e218aa31c7270e520ee41dd83a114a218ec3628701111a4c8451e88632a26518a9adc6730df64c9ca9a815b0d5a605a2e9c6c50dfe139c2e98b2325521d3c446885526770e841d48a9d171219cc12c93271fe64d3ca9a8d2306b20e7c35086db0d5a1bac32b96772fda33dc65882a7083208049cf45d38d8a615c362863b0e02222c3e384d50de23fcc2e9838505a2546417a81091435174e3628ff30ba64cec31d8701110a4c54446885509aa1bec2c184e726b619cc12c9535264e1b6c356815b0ad2115c307845f0c6a083432797ed054e0804c378cc10f7e2aa2c37d377273e32f420b84aaa6b71b1431d87011116205cbde88910fd6223441d88550de20b1447a8ac7172e2d241c482bb0e9e195c37295192c8a0f949bc935b06522e4c2f384470bda03649cf864f0dae170c2e283f90ed213b489b81430a1e5d4299dc6c50c761c04442931511161354378986f1fe64cec2e982d12a32322c5cb98392b13056c993533bb0de1b1431d870111221fac44293150de23fcc2e9989526765622c4acff3262a135427382dd312a0964993815b2fda60e42b4845f18c61efc5375895a62a2d8c5cb845b30725d9c0ad824906d5174e13c82b907520b143a79163165e53fc2e9586f8d8a615e1d083bb0e9e28f2ac4cbc13072056c9938b4905720ea41ee836d14aa0eec1b3540184ae078a3a7d2a90e9e56223b1d401037d01e603c80d102f21d8abf3c3cd07b24362989d313037d5ef6017803309e10ffe40687ed07fd171e32785c6ac6b12e45685589871258d23e2c4472a151d760b08373312517ee37185a108be15e420c97e70eb90dbec2b828a84eb5ef413a8c5509ce17ecac48c0f144a0424c378c0f06de0b4c2ed82f50f8a624ac37c1611a5917eebde85fb1a594cae1e0918a8bf75ef46aa98951ab22ce415d827518aa093432885fb144a1b4c26a816131420d34c4c8691059e2ad45d184d5057618fcc518831105e20d43d888170fd609bcbfd81e50122123cc37810703064cac18a58a38ad2115c22f93a9199962863ed87dd0f624e4cbfd856930e30244c385425804e00a4a12589584ea5ef462a8c95144a0dccc4a8d2cb13f1bdc16b94230dce1ff233cc3fb0d92167c22d863d0ed61ffc42593370cf211eac4ec1613131626e1e790b2b1330e94128834ab12f13ac87a589582c2621c41a933931270e8ca83484f909e555ac48c373074a09440b0988726620d2ac47d389255e62362b4988b8c2e0d2ac44c07f02e5621e0b09838b10b007c08c588389660c541fc810709e162061e983d921a561fe33a84aab0fb036461d587bab9205cac3cc06f30ef01b430158758f6209cac39d17b1f023b1ac38c457091561be1fc84f0b0db4c542b4586782c22a7ac2fc17d09e15ef613a873530be619c1cc8c531aa630341b7833b307a58dcbde83bd174161ae1b797bcb0d30ef47f958679aa62cdc15d8c53049a18fc1b883a328461f6c96787b10fc609bc1ee81e50662619c5d08673077a1ccc1ce962cb0cf4c8443182071a9a19ac37495138cba4c8441d88632a264de2c32d32110760a2c34195138402544ac31c66b0dd2178ac30c451081d617e39a8ab2abbf1d64aef585d89aa117c2b4585b85765a1a960c45f258157aeaf59506b0b33fcc2fc58578402178a23ac4750d0d61561b98371135105d60118174990f18f431c8c8694c3119c2454175804e05d251fca6106e228fac29c69b10956146ac792eab09f58240d6584d812a192c139584b87520f82c24c499231941767ca905d02fa3aaac23cfb11d8e060c86745d98c96212a2a1c241058509d62ec854304e92abe0c490ce87db0fb42384a53955e0ae4529584588be15aa9c2c65b270960f61998c0c8a871cd42a1983d269e5172c1ec735307a150c9a782c523154ae636b92b8b07f1ac439957ed9fe60b74162928f0ce654d4ae286a12fd9174e10391328a8760fc1ad83550e6a0e7c16e98450ce6611c15882ab054e02147f995350d424b842a197a502da085c07a82370629150e0ad81670a86174ac23d8450ce660fc1ad83550e6a0e7c16e84e71fe654d4350918b251e5714bf6d6db062a5fb4c115845b07e0d5439a82c528ba462ac21d6df035d60fe39a839f05ba5564a2e82c5307d61067cd906102fa3acac1fc735307d120624084830c6960fe8c5983d87762acac1dc30522d155661dc9558b0731354c19506ba0d63afc0bc90c0b06f41b486181791d8160d6aad9812b067116c2b4582fae2e027ac12d1b522c60f5c85e427584ea1ce2beec46727513e0607280a29483186c3148484942f5f741b442758bb22904c1282751f020b1450b86d33052139cbee4a1796724a3c50b58259482176413a8f81058a2ce412c928f06d20b7450bd3c50bb660948de49e58ca24f0a13ad82f1f02139cc1986d32faa5e340148025082a58940f28b3913ca))) (q (ReplayFast.packedGroup 6 0x65c61f58410b2df1a649f0596d897a1a1acb5c4c30c7a1a1acb4c63d15f9659e25e8c8ead7f04e4b5f5391897e127a205c6d50a1214142059390822b1b64280850508120452cb2c1851eb9658e28285090aa61042c4dc6473135658637b866704a2212acafc6d30e251e9e41487a6b2bb1bdc126863f1095656e86c81871d99317e25e84c318bd65162288508b1cb65142be98e4822b0454039595987f21422a95d9450afa54aacabc5490b29655699c889f0fba4e4c26b857b0e46183c2b559538a5e65463769318a9cb13742a4852d0a5e1a8437693190a0d043ea72810e841315c49f041edac1206a20e8c1d1041207b2ca7c4dd329d541e0b09506b29f1524b24554388b6192caa1594d82c260caca5c42b0a6965269d18d4ab28f19945e759458cca15f4391593f8cce64fac78c2d7076263c2ca1c6ed0cde178aca0c1811d3564fe3328b72b27b105c25644058c9e4e1c202802ab2771bb42974405880a1212c9cc24b056a6132c9bc7532ff509c612582b504e158fe337963eb26b058454b57818cb25e02179c7c705e564cec0e85e4b26318ec380592f8c5e18ac37e98cd0dd65724ade562585ba0c5c07a9624aa1b167ca8694cab25b10941fb5647849a591ac95c069015e522a3efc1252f310d3e3ef834eb2530dfc3b05927854a08e4a45414b829604b2a66c659299964961289918b2474b84153553b872a4c34311953a8bb31bdc12684590bb1648643792cb2855647ebbc8172b0a70dec126863f30a5647605d8675275218cc155591b814a0abac8cc66908b24e52c4ac45f3129645e05d81aeb22b197c9cf4a8d8af62a32c89d2e31119601e1bf8704b00307dcc009806b2231a942d293050621643e04a8eb6b21b1bac35f590b8e3a1eaac84d2c32821641e01d80372fe50bf617e86beb20b4abcc21833cb2071d04397551d84960acca8e5901a52e1eaac7fc2610c6904ae0a3812ab1fb10ac376866d2cd163ee1d698ecb07f60fc1b555298dda54a242ec5a10cc6081c42e53838e7e1c4a94ed38325395f2ebe58310b1f32b0459382b3171d63de9659432b1eb105c103939ea86715f4a1958f3a562624ac78d5ad2f6d63be2bd8cf0b1db199c9aa58eb84660852c74c6590c7652dab0fd61f1109639e1c58704b1cb4b2c9e458e3870e2252c70c1af0356021406058df95462a5c2be8a76b1bb19241c494b6b1b711442b058d98a5e14b4271842eb1af43f48f583d92361635611a82c2b1a71bec3398532abab01acaea58d1a1fa3f440c18ee4b19f0eec39758cd8dd61752415c16110554be633892f8a8f751ec09058bb872a62eac3dd77930f53a0e0c48e828f971f2c3f158cbab0e5812560c2bb05722b02c64d44502ae01ac2b0482b905654da50bc3952d121b4c1ca976505ba1c5c1dd8623142d61debcc845530ed178633585e0b0630ae4c1858c78566462ac62c6eb1b6d630e41d8842b18319342e558bf8572197434358bd807600e42e558bb87725f4ac5cc3812f7562de375852ab16b15bca194db78ce636dac3ac64925520acc1259875111962ce2d0866108be212ac58c24b05666132c2fd717014160e64429315307213544458817111a1ffcc2f9556b15f025476383551d9962b696798428ec30b5c3628760aea31124ba85853b0a60d32c21c6150d360d1a3b0c4d330851d0e3a18760a46f19fc91b58ab86d60d9c16e839eb1530ea44da58a7863e45a2c52c4472e95628e1d48b8cb143111c3ac586f82fa3a5abb8c3fb2ee15fb637f8738aa3309641db836686370b74bef427584ea1bfc39c8275063654641d183750d8a1c144458885259e5fb45cd8673155a0ef4399986f0dd6134c685589b88b2212ac4ac6691095546613a831b07465462c46c4950ba11f16acc81410f89546636283750c761c0c44292cf2fda5464c4683750d8a18ec381888510c6222cc3784d3171219cc39986eb19ed62361ba86c50c761c0c4428863259e5fb45c483bd1539620e1999562aa331b141ba863b0e06221496797ed11161bc44da867305ae26341de8ff30e66286c375951909a62802c37cff30de20b5ca8c929f172e1b6cc2bc6730e65610e373929eafdb0dd4a1857cb83ca09baa31c16130b94d6e12682bb29b64ceebe597fa90c74b3c98a84d502c26232277c17709dd1ef6025804d0bc90c6e13a831b189e349426a8b330d8a4aa450f8863110a4c5432486f109ce3fcc6a595250b425db460487bd07524cec55647bd96661b149548a1f10c63fcca9286f10c9213546a585a12eda30244429315111a4c843d884e7155a1ef499dcb9b04b24c9c0ad97ed30ba1efc66247bd8c920e2413c82b30496198c16287bd04e5218e1dd8aac8f7b092c3de828d0366060c05298431f291d7e5a382b315b1174e59082b3170d0c6e13a831b0c761b143788c3f09aa1c04446888b264221542e98ff3189a195c372951915da1d7c5ab867314be1ccc3758c3510c64e7c194831d0e9d218e20b8419184e02ec256475f875259da2e9c31b0e521c9c1d086c50c761c044468aed0ba64c844319513040e31322e9cb57077a297a192c6d729a10c6e2e9946306350c7ec4d918a8637615c199863b2c26223441d8855110a222c37f84e706362e245fa8b232676096499382bb2fda462a18dcff306664c5431d86c50de21354c37831f064a0c6ca8c8879172e) (q (ReplayFast.packedGroup 6 0x33b426a87190e6e1aa43508291166e0aec1b7937910d2219c9c4871d2a6e314c0ad97df15650dbe3368d3919da179c3b585e31a22155c29c91ab07560a5c91742919aa619645d0945d075a4a9444d8897264220ec9c498310ac6179c30b836e83a707ac36986d90d420a440e98ced1aa619643d38d110dbe15eca15929d1136324c41d880d1a9a19b440d8ba1075a544c59b481b8da65f74559480d8ec21b4cb228b368f4f1d8436981d31aa618e40f586d919da1c6439c82910ed61e9c64994c31a9a1b7455997dd174260c49ac98fa8f4f13543b086d70db21b0435386a107f6206c29b96490a5617e4b3d92548ed7179c2f495411a99074e0f587610d8219043b594cb110a4a5c0e993e7191a0fecc1c8a1e83a7074c14894c303d61d84a658885252e1e9c5568d4b2fba1b74c7d8b9a8f4f1d8433c94ca83a707ac3b587a70ec2532c446883b0c820a442c182e90d821a8468581d30cb22a4cbee8b81075a4f1c684866d2a262c723d3c6df31dd074e68581d318e51dae0f586d90d8233a4396c3ab29990a460f587610da61b6414881eb0ec21b4c3968ccb0afa63dc0f583ab10891cb6320938d2996331433cc88509df4a5c9f3429199da529c64c41eb89de07ac1488a7d0db22a1c36986a133b64cca0f5c291153a0a4436c8a8703d613bc33c8a510ce61b4c35099db0e5519e63b086410e5a092c51e44ed8bd222220f5c2910da62aca0e9c88b102e22343ff876b09aa190437883fb0cf254cc99b955709e213b40e985f10bde098c09f81eb0f4e1512277cab505230a443698d5909de2e8c4068c5506ea1d84a1b88850746289436c8cef10c634b2406c6d31ab21b6467787610d5260a4bef836d1a5a056ca1b8885262a6174c048ccd08ae4ea2277c2911aaa1b4c6ac87610c721b6467787390d8209e432e82b909de34ecb0995ab111a179c2f4883b1a9e62fc25e8ccd2a82344c2ab82c50a7246aa277c2911aaa0ae432e86d31ab21d8431c86d919de1ce4360886b07422894c7395ab111a222c44288910bce17c42f7883b102e4c543f598bf0bd2353c2c1897b12ee0e2c1ee83e1066e06cc0db87590b3a203429b8d451a5a1354277985c9a8b3334264954107f6535c689486b8522355415c82790da61ce43eac2c507524642148c7610dae1b4c36c86c10d4235141488db704ea33b46748b790cba0ae4bdc8c2b07763fccb6195aa8e5b1bc42cf9895111a532a148c7610dae1b4c36086a10e5a4cccc67872f297a1cac1d085f90caa0a446658cc50faa2dc2148c29110d62e84a2e8c531a9a0944a1c486b8c721f545ab8b970dca54e42f4885110d24a2cc4686808fab1f54bdc8c4c8fab18e49e3886b269a1f52148cd531736313c6a586f10c820dd41289525040e0a449f14d458ec21b4c36c86c10d421d046a293332f0233146748d531a6a15bc26a86412ca55e06350872d0ec21b4c360812f1a722e4432e82b92b5617a4a5e8d329a8b1d04692812f1a311d8636b8d450ec20e2c50a47618ec21b6436b8ce31a8a1b4c3509781300e223441d98f11a621d046a0935f0c762e4cc5f84bd197a594455258f18e3209d4c678aa4af031b5c6a286c11a8e0eacbc08d408ec3351436b86c118920dd43b08d470dc263c23b0c6d71a8a312436c8ce30ec22852c03cd450d821c123b0c3750746601c3b088851a064b3c5529431318a2e4acf1d32531cd678613a94bcb3bf113c11f86028fbf5504b2487df32954c463369310b22b01140219914b3bb18ac39959db84ea1d02b42d4db06e20accb424d458dae1b4c6a2579b8cca15f438d486f8af65e6c43759d9911a20ec68059d78e3209d2ceac5e91a89674e131847eb3a312acce7c44d0861673615c9384b397039c16647678ece5702ce4c45b293d671e32c949ea55b192c04a92acb38b0aec9c259c38aea1b7c9db553f875a54face0c45f0cca527a678c57119e166fe15c824b2ff5488e1d592228faf1b843eb59bda7ce66ee1c5957ab3731d2438359b789ca05cacdac73527d166ce1999428b36301dc05359af88a200ec02380e1106566b60a792f4b3570f448e659a98142028cbed8f812aea007c03381171561669e29084acb34b0284bed825f06d1668e00f878980ce045a008c0110f12058a179d2b5071e07a4179888aa9b30964a6c59a189ae15e49e4599f82c25a2e2b7968aac534adc2069628b33b179c98e599b833a0aa2cccd6bf00061d6acbac37332e9665e28184df0821665607696eaaa730dd4a9c599388b6212aa9cd2af0e9254e49f141d1843e0742c88c6bb3221601e3629806b1630e1cc584aaf83062abac05c25d301561561ba9854aeff033cbbf40ad819e02b2091c05902450c962d28324aa671b24a9959158dba6452cc8c6eb0e5d4cde3649336990f18ec643598f8b265972974d2e900e6011c25649db8b12276abb6c6c72ed966360348602b317638407081aea87b50f487c59898c364eca4c9c2511325178637485e08c2b20bc41a8879267218541a6598788a215720eec1dd0435661636993e8b30719ac37487690bc5660626a84d319f562f632698bca9c701aca7152d181764b42cbfc65b097a1a02cbec14d32f75834094597987f2179ca3b55b981da56e2cbbc251068d4e1631e9384b2eb0dc44d554af86ea52bc382597386e60dd4513594b8dda652aa83c3732a0d) (ReplayFast.packedGroup 6 0x1efcbd482351a6a4bbc1664d35853212b2699cd4b0db62e6c33183a9040e346442b939f16660b14159918d22661454287821b200e462401297929a330ea43a88c7f90a62cca5c8cb91189e311e37b8d552e1633143978ff30e6609d439a8d4b0c3618a432a867319d2354c2d08b9b06ea09441d28c47111a2214c4d92cf191a65dc9d286911a4a35043209524988f09446a585a10dee50dc6a093a5191a191cc4d87030fb61a44cbb4b919aaa5c2c6628b91173619a4623815b0e5e3fcc13a87351a9633a46a98d25143e117c1c585693342134434786951a161c142a4888d316e2154c7a4c478b662e445cd8ff30e66352c315821b040e0dac1d482dd18120cec89e4b919b6e2ab2594c4d72791284626b984480f301e468c43378dc64d1a03cc3371a762ca43708079188e0cdc69d83a714220584a6d9339113e4d5c69a4aa188de02dc25a4955874e15ec36f84d706e605842b59955311525460b094dc866f2ca455086090c1e116c22f8c7f00f2311c4aa89511a6a0aec1b8824d28465a1c3ed92cf0f6220ec3f1964104e64de434383dd01a208ac22384c9066e4fd2550c079188e52a469c8aa1172234c63ed9422972320ec3d88079188e0dc41268d350c7e6574b2093790b3e07942f3931d1a612a8669a8aa10cba195c5c898691a65549637b8703111a2214c56855aa95301e46238b2910ca221496794228e131c241a654198d321a34349869b253d4f362d385a50bfd42f669a8d3b0cb218ec03c8c4707621b849aa88970e92284403c961d188d3e8e31d870286fb0df4324824d0fba223c0b087030d220d3236bd393113a20d499c83a70dad33fe2f285e307e25ed263fc0790746311a5fec3af2862081ca0c828a92af074c3b48213046e0c422d9c2e304ba0daa03cc5b3154201e41db8c7f2fbe0b7419d8bfd0ed70ccc8e3407996522e441598fa300f2255c69d866719fe0e543b54fddae2e4e6267fcd3b0dc2199c59485b31a724d5444b8cb98e9221924abc079154231fc1dd895705ba0e541b58a111a7218ac55098cd19fe2ca45508d19077621944429315334232e4a92965092af2ff419d8aa107762ca45c882b30b660ccc162916280f32e447d18b2905662a8463f85b300f20eec1b2917105ba556c9e297bb17f901e67d18b29056634ec33380790ed75c1c5fe40799a76199c3708fa316520acc12585b303a60b7403c8d390c924d5444a889b06621ec4be5407998fe0b741b281d31a76199c55086e11f462ca4159824b0b66255c4a9876b112a226c44f8331066e1ec499087eb062253b414583e103ca081c193826d04de34cc325952900f24f34b6f8fdc9f472ca41c38a1098ff31fc68c4ebb83a60c5c189823d29e531fe63f8d3b295254ac69c8b2914220e1c2d98d3505763aec8b8839517fa0cec19991629d7731fc69d952b1a7228442d982c5009e4a3cb0598bb25ea4c5c5fe83331d763e8c0c190bcaa57284463f8d3b0dfe640ca92cb290c920e1cb1c86eb19fe1bfccd08cb9252719c4949550d84960acc42e4c7faa1a28445949525070e31faa92c7190b661944a92873f246954961aa8714aa1b284438c85b3165234e41c98737246a0d5490d4c7f942216cc5948c7f2fb662baa7ec4070a114d1639f966c8b670eac69d83a9172219cc1d085b317fa62ec949c7410e6116ce4ab8aa112a60eac69d8d1907522e44c6294fd04b20e8459482e906660cec1cf950d2ab2059c0b493711fe657dc699870d1a6a634c2d98d3125265ea43df9345059a4bbcbe852939a6633fc65c92930af210648eb53478cc24d1aa86c3ab1a760ea45c886b12a6953f61d48b9107564d3c69d54d78e1a53f434154cd88be5e82a5fc3bb0e7d1dae1db876a8e2b1cfc38a54a987762a82a14c3a92851529e03f802aa80f056c22f952aa79b33fc68c83950dfa0b749e684d70af6501c9c9889d28722e44c148aa0a873199c1d68722a80f0e54bd593e118fd4f3636e86df1a66596467f53c79a7614e468953a7835602140d75377b2e627541c58c56a69b074c01c803706294cde64f9406a597074c0318039006e0184bf852bb83e6495698285e533be178a8d5c2bb14514666ae883e09e5715b42b98cb29a8b1a742b24cf18e8204ba670c69d0ad52aa6227842e92f71bdcc9249778c825684a65486b8c661212431d1990b5e443a42fc0e105326352427c1952ebd21165be857f16d1206ea5485e4901b4c54a5f47fda5965e6a102c20304091f7e1d592b28f4f45ec7958281228d1dae9d78b908ec30ec45ab472d8c2e674a36cc24b06791b5e952871f0c22567a369c633094e0aba2adc25131290dbe35386a10a690a461fd884f2a6507ae37982d70ffa217a0e9c1d31a4a0a440f586c10e590ca62f48aa88523074c3698d2a83a707ac36c81d305220ca46748d350dc233c2194c1eb03a60a443b086410de61b6436086a706de15c42be857b154232e46708cff09aa1f7ca658d33111a1b749d388552a1a0ca49bb436f83d60a443b094cb110a4a5c2ad429183a607ac37987610b3e1b4c36c8ced1aa634e431c86590ae20a44665845f097a62d4a4f883127263444403883b1096227424f997f25764f3420b85e7174258fc6a6429183d6074c3698d530ec21c6439b86d7052217e46a685e925110a4633681eb03a61b4c69c85711aa619643b086390db2))))) (q (q (q (ReplayFast.packedGroup 6 0x16ac13c821b1bba0acc59c4dc3ad22015c9804d959b2a0c9c6ef4d659a9e081c5d147efab0a541439c87ef285a370c9fe95850c4a18bc2d2833b2a4a09d4b0594dd1bb237f48e982a92c1235941338b2d166a392458b55258b4a18742d486a50e424fa420a47efab22370ca92873f0fdd379e6f38e22aa53124498c5525ab0a1ceca82ce4f29bb49840c654a9a95211242238e2ca953565471e4de79c66173c6f3542d847a16ac2d281f8a7fb169c2d596729c4305641a080710ac125ae7a597de91fb25ac10388fc9b8716ac2d295a71b8649847105199860a0cea710d5851c85376e2c1873e9b87376c39f8583051d36ee6dd8dc29bb756147278e211bb616bc8cc4f4b82ce05a49b84e159a863d2c6054e1388aa090c9e64db1891610426afcd5f1c2611e470a4d5b9ab636cc1338db0a7eb1b0cc3a42c380c6017c16153a59bf2375c1338d60a6a3169c2d4852308614d1e27d92c6a68305240e24dbb9b7636c2724c61d252a18b435c85a50b521a9418299630916582472452efad9a390a933c5a50b4e35560358d549553169c2d48aa8a4c3169c9334e498c4a18b425885a724c238cc7248d7f09323332963c4512ec149f6b4d8dc2a4cf4664930c5e91a9d46662d28d469c0319fc700513d99ae326c2bc8cde9b6b5b8c6da512d8b4a16acbd8511f81be07122fdc4d70bf54276b678e429b7b370c6de8db29e9707a459a4e9b81c638162c994449bd7375c2d78e1e8b4718b435c85a50c3a16a435284510916141420a40098012168a6dcce051be20f646dc4d5580d217f26a5d6d11bd5350617682ef223d34e626e85492691150e07385429a6b44b48d982671dcd34ce84e8e9b04ce42e2692c7ad0f71132e93a9289236244ac9288ee51e9e4a1c24c867f04ce132a68bd0fd24ea16249434d0ba1fa49f42c5927499d346c4674923499fb0e7c1b24ce987a243f2662c61b2f05323615d90b298ff0acc15d88f0989f114cba3488189ba4d22402c881100a2222623d0fd030605e47e895c5211930269388f4b092e49825fecf47093a49725cdd27724ce125c7a84b918cd61ba43de4b3388be527a556c44d0955287e15c9199317d25be1c88fa292db51b461e99c318851b6632486d890c300e4b94485790ae15d42bd8d1690af33f42b88cf48937092c24d4851871219241d6957b31d91fe6024804d0a691f96a8f852e8fb31054b3d8a610fa758242564785809a1e1234bc66905ae0e8c3738207066e214442b92af0ea21f4ca18935126811076233840332590ade3548362831b34941478a1f0b0606346aa873f0ae2107444b889f27121d243f5913d1aa61fe40ad8161189e559c5998c0907560e1c4b7418d943e0a3c0dc818d0ade15b46628aad1a1619c4c629733319a2e6c1d08c4f02c25a14599418d943e1f6415b818d189e058416b95072a0a21843ee418d856e06345cd83b9259a352c34b8aac856f06345cd87d9051e160c3a0896d189e62ec6048b910fca4e24ac482b69723287c1c1896f851e06e4963496d8fb2287c0b082b7106a4ce4a6d8b32856f06345cd8a1f051e06e42c1856521f2135c0e498c51a1506363ec8a1f051e06e44b7896d1722313c0b0837331321f7496793930e9a1e343f1999f0ace4b4c2c8818b031a0f8422d8445027e035415b94ce97230a3c2c182790fb22e440e495db0776631c5994b91943e0a3c0dc8aad07764362430d3931aa61fe62b3953708b633a4b368c8c8fb31f641d18c4e8fb30e841d48b9b155a1a5c7f98d4a8d2f631468582590ce60a3ca9a8d35198a198420c86971a760804c8d476bab1e581234bc45f10da18469fe8336883b0a3c2b887de865f47fc7d884eb242502ae02a87590ff21dbc055841c851f0cbc5564289851e184414443498cc62ff2197c079143e1dac6278d2502c20dcc19783a706921f7499c9393113e25546858d2502c253346628697191a621c674994f32911a5ea61994886930e9c1a583490c221a7434b9355311e225a197c76b189e0dcc69281611aaa0cbc62386a10dd6624c68587dd2672135c9c9889130663234cda8b90865f1dac62783731a4a05841d083bd17360b5c43087d90f8e0cbc6468c7f1aa61cd4cc2966d27d2302467486c1310531fe1de8b9b02c2218499c889106e634e2197cd2502c2218499c88910fba4e4c128837331226534674869509ae342c3759373023e0cbc1038d4b297a1cd45c8cd391aa51dae6928b91076e1dac6aa8db72f6657dc69a8d0b269e1cd466284d70af20db46a993c9264a34e23b5cb91076e1dac63f8c090e320eac19987390676473263fc76b1aa61b845c883b71a4a5f4c50f836d16660eac3248d39271a22344428cc50f624a5c3df97dd26aa0ac4646861130991dae5c883b70ed60e54be9476b8756302419d876a97232e449778d5317360ed43338d25275e226c99093a51a164d1c2be8cc51a663234a618d4b040e31fa699d3af1136199c37a845b16660acc125864b1a66212cb44859f1a814e96692857b268f2e6c3338b33058a0acc699917d070e287a699c36d072a5c1c6044d1982b664825c8cb9b1aaa0eec7f98d4b0cc6081c68c883517221bac6998d0aa5df287c5cd83b50cce1b84b0f913ca31319241c98702a27b0e2c69c51338e92543a69ccd390e0d34ee22f99a1285a129269cc649166534d612c86eb0dd2) (ReplayFast.packedGroup 6 0x373c0468d9d2d4e01240798daf005601f46bf87631b8e09e4bd88dfd31d6352a046cd9f003a373c6f194a91b5a05ec7178e431c16385c0468231061a4e646eb807d058a00c46be8279007e26426cfc115023a59fc2738d9e9b3b3674b6e4d9f803a373c6f194a92d5a16942d581fd1be53676b5381fb803a387c2d38d9f1b3a30ec28692da822b387c6f194a9003a5ab401d86b90b4a16ac2d486a500de01b402c806702625d84208811509ce1414b3f81fb1be7390c6d2ce391bae36946cd4de3803a387c22981b3279a091412196989b33050c09a8d989adf19fc6b784971be5374e02280431bc5373e0a181411c0d371e01f801d1c3e169c3b181bf04f21e443cb93ff2b32124498c8dc7278200c46e9807b1b9d371e10e8ea11b8d1d8e3b18e649c03125c3cc4dcb805e00c46c24d9d9b5e38cc6cf987d038f38f4b7a8e2a811b4bbc0c6401d9c3e071c6df8dcb011a007406f86ad0d72169c0e281cf033206542c185930a5e4b6c6ce94a90c5a169430e85a92c12122c20a84e72bde38f46d78df11b3d02360468d7c9be303c4b5f4dcb811a35f46e58e1e9bdb1ae435285049b97114c2d285a9082218b430e96090915071e04681c71b8936061229306838f387c0e385951b95071e9a38db1258e00ec312862d0c3a169c2d585a90916071c2a492db09563604023807d2b6637b401541c781c6055c2d585a91b02011c03e802b038e37b635c86bb033206540824c058b4e3014a0b4dcb9b9601e26f4d6af2da5378671984971c55377e09995b89bbb12442bb98de9bb3189431684b09b7304cccca44f189a613c26d8c6b90b4a16a4352841508221144282480981c656d229fc0e302ae0712046c08d1b7d0ece06785a726321244054c4c901522022046c08d1c3e0ecc29f45d19c9e380471b45a380b2073a29fc0a5007618b42d2861d0b4e16a429f9319003a174402e843708a2168ca2b848b01d603cc20a84e72bf6160c6ce8e392d7e366a2e8c62d0b4a18742d48db0803b00ec35c85a50b5201bc036805900ce055cbb0801d082114fe3168625014a12d431685a50c3a16a42258db08767029470f86250c5a169c1d984b126310ece04683b2803b045435c86a5081214140a7801d022d0ece70f83b31c8236e49a38dad0ba211cc7138e2f1c3e16942d4841509ce01ec3b788251c72143c2c2853e8ba337647118e250ba24a9cbbf4dd99c5e01ec3b988132efe38e26dcce1f1c82038c2d285a91b72114420884731b5a389c71780cf00f61dcc40997230b0651126dcc6a50d7216942d48505082a11cc71c8dad1c4e38bcbbf92a700f5174606795988767169c24893191b7102360528e1f0c4a18b42d3808d1b7e12c498c8db90d5a37642e786b90b4e387c312862d014a12c498c853500760ecc7208e270a2a366a1d9c6250c5a029425886ad125a363c7208e2f1b3621ec5398783032e3d2c3b887331c36307c05683b30ba1376670f862d0b4a18742d485a31b6132aea028caa9b7336e471884971c5125de36189769b9738dc72585851c7d36766ce8dcb0a1e14446cb4dcb9c4a14546cc4d7382925cc22e7c04901f635ca046ce411c3e18b405286250b4e12c498c8db9268e1ae435685a7263214ac07a803b0b4a18742d585a91c72389c2878ca1125a4dc4046841100e2114c72185cf042e37a26dcc499093a388a3b6c76d012d36ce22693508a631ab435c8049009a14c26d2d7032d7136566268c350832309a6c9d88501391e76023879c839b06640e64d738b5616a401a94a69acb08d414c8ea09a8f0a6c1624c4b85365c3a598d7870edd287606a875491fb4afc9d147ef8bd206322e8c5d10e722cc22e8cd470ba228741ca8c548ba317441d087ef0c5e1aec2d285ab06c6312c57883a916b235940fe88fd176d3596312862f0d761a94c888311225a0a9a6a3c3a30ba134fe0ce81c48ba31744598c5a50b4e17e4a824b2d846a085a4b5c96b0096189431783b727e625aa2e8c5d10e712646a858e6492d71aec4b5496981be56d23cec0370b5616a404280f500551b961aa839a8d0b619c4c845d192d228741ca879d0c4a18b42d285a70bf2537470e8ba31a8e315459c8d4f031a1914a1186e50cae0aec3ed8dfd10aa20ec14d85d10d0a35fc20b8497095e333250ec5db143a169459685a716621fbc2d581fd1b9638542f485f91c1d28762ed85a50fde16ac0fe8dcb1c2a0aec6f68a1d0fde49847074a1da4ce478a4b4c7ef143a380c70889690d4a1fbc312862f0d760f0c1e085db06226444896999b1b6925a650e87ef1c06176c35d862f06d2380c69f85a70d4a4d3418883131e964b844b44d518666380a69fc0490096365250ed8270d4a1fbc35d83110b4a16ac50e8c0780b607e250ec6bb0c5e1e7450e83690b4e1a943f7831125c21894cba8b59225a36d415482a7033a0f0a50ed9750fde1aec9a6862f143a2d641b18f4b078928763f786bb269a1a9418980f526e202142d3831125c21894317912d055125a6a8f8d948f3b169c2d5827904361e741e08d651bc123f619981e91b951e763ce82790fde169c6ec88fd040e25a450e8f4b078a36e46f89661050235ca50ec5a70b4a081c69f82790fde18bc35d836906d60db41e28ddd1bda369419383331b26301c0cd83951b662cc46a88a1d02f24fd26eec5a7040e0acc5984dd98b4e)) (q (ReplayFast.packedGroup 6 0x17c03182cb007200ec31c889b107660c4431889f0fd6225c95787b10b3e0eb4128887d32c22434be488e306da1c34139935b08ed22c61768f88915705f48324423884625d2246c1d3258911de22b8035007612344588477127d171e455806100be00dc01a88dd039e06e47be952c80a30bac02844e9807200ec2e3442389d235c44518423299600e449392b712bd108e211818d0c761bfc38c80350072250c2618737224e3b746b3888d0e0e09ac4714d67884606344a184c30dfe1c6439b803b249200e489386590c7620ec34085e70b5e359a4a1c4230e3242f2451c885252e4eba211c0350076123c493818d1aea108c36099308847063432c88a30846250a6bac885252e07ac9d788f29ae307ac47948e58d8e243246fc8e50a8e237a6b6c3ab05764fc49f3494b8cb21a0a49fc03b232921e632c93788c1b0ac43df44d3808236e2104d35927cd07ae26981eb041213a649f86c511c64aa444887eb11161f1c1c486490de6018403183410dc25edc1d5891d31ba098c306890d125a0b4417a83dd10f20ac42748d6c83d7238c4ba8d7103d607a41048037007224fc46281091f0d07ae2cf820909a624fc48686c92f920e541b6891d049a252c26a86e103d535c62a3895e9adf05848384d6d806a00e401d91131d7a099c8b24d69837223122d8c095021239ca283c4eb2499108e01b803b09ba15242834209841216c44a184231ad2134a6b5c659339135a60c68659114767244a54423806a00ec247892684c70b74965420984c6228c269871900f2082449385ad007200ec0318065031a180c39b84c3084649e2104c8a3124e134c03c86d1129615c422d818d0cb2130ca4f894309ba504c41f883d27124a5c1048695276d098e6b488a309a61c643798035007200ec03c895f124e151c36a85cb0e6e18dc0c688e30cb2130c76e9127249238d4340847704c65f626b4c0390076179c6b3d78f12bd234603080370076019446848a3806a00ec24744d389a6228c4bc48d18a06588428448a391a2228c6db4d65873a5f226a5d25328d9312e0dc925333412f3631d87069323424c17890ba925b0ccc48648a58d7a1422451c0370076228635086af0a1120a6b4685648f3b00dc01d879c90273de4c37904e8f3b4384c4b8f788ee70dc4c2d44d389a625e23b6ce6d1eea05e47b244d389a657dc46844d38eda24fc48e82750e82134c4a198c511a1134e2a3895f0d92167c269989f11c51db64bc867307720964030805f00c601947f992df054e017c03182cc8ec701dc064876d33611d562cf93950f5651422d8c0370076152428145478d9e62f2298c44b32e10ece0b382e52fbd087e06796e4822b55fc0e98308811b1be437e839a80f713d427e86be80a30bbc7d9403d8c8616c200ec01d248a125c91f401d893a126491d401b80a2006a004d3fb0eee002404c401b803600f4b4b801c803700f4b57807b1c3e006c9a38db1003a14c409d802f08e64b1c2d38e2f011a390c22380790a924b6c977811527ed023601e85a70b56087410b96d680f700f400e80d901ae37da01ece1f003600f430e93471b6218b4245403d807a01462a3801c807b007402a804f1c3e00f400d93471b6211cc00e808d1b1a360c10f8d6700f61dcc9ff88130f2206fc02884c90766125c6c5407b9c3e006c9a385a700f65664a948d8a843f16ac2d297b11c3e006c9a3808d1b0a36340278dcb007a114400e803b0d721aec023807d1aca66bc9b88d871b120414021821f02824d446c5843b2bbd023670f803d00364b1c273801d00760234023807d26e2173e075810c811b013c07285ab0b4a5ec470f803d00364b1c2738451003a00ec2e788330eaa02340778d910b561694bd88e1f00364d1c072803b08a220cc0278da11b561aec35283150c4a18b42d3814d26a201cc2578243046a368c6d48daf092e2f32077c0ef0219023600e813b1c3e006c96384e708a235c46b58d791ada35a411493511aea011421d808c8eab387c00d92c709ce1d5400e45cf803a04ec70f801b258e139c024804d1c5e173c3aac0ed0219173e70f801b268e36c4239801d1b2e35a421d8e008a8f38bc2c48e408a8310ec9e045319c3e006c9a38d8e807b387c00d9347003a5a740278e1f00364d1c01e801c882b038462541fb8eaa4fec0e3c1792e6904569fe8dd2811b05dc07796ea803738e400e8e2f1c3e16942d4861d003618b42458411089610dc20a84e71b625ab40a1808d0a82209c08a80d91ac200b47138045278208c41158e0b1c76375a08ace1f0b4a16a430e862d091610442298e42811b387c2d285a90c3a006c316848b0822112c713850f1c81006e00e801b00ab0364717401b9bc6390cb538e1f0d721a9400d85052ec201ac00e9301007b36b40bb8d8e803704546f1801d0c4a18b4046879d2b8a173cb4884e7009a14c400d84af08e600f46bf81c71bc224b201ec04d0b9e3664a5496ad007a204c41485471c5a35ec7128497099100f63168625009a12bc025803d0b9e3664a5496ad0b4e07ecb6b8055114222944518d6f1bcd07ee2e78d990b4a16acbd88da4811b023419d808d003a0c140fd8dad02f6385a0fdcde32dba023471d8de3003a5ab4b538e1f2952007401d85ab0b5238f40fd8143009203cc6e3802b00fa35fa046ce1f1bc652a400e96ad007616942d385ab0b52) (q (ReplayFast.packedGroup 6 0x24ae0e994ec924f074ca68431183a60c4218bc1d3062d0c4e0e9831292470654b30491d8276276a48cc37b26b5245e37b98529227074cbea490d8de25db2484d7612bad2416376931091f7196c9c848f983a65892479c6cd2ac523c631f9640863f5f9c18f48ef87565f3a1f4c03307d123b602596f291d70dc4b4348e9adde006a473c30d2e25239623c80070eca0264002800d0029150606c8540883704cc076851508365b5202fc58500bd238e51f8375071228aa3f8c38b0fe1237e366957691bb3a5c87688db88f2438246cc0951d29235e1ca968891ab28e451784191465234ea3784ad2f1657d2468c0fb2c965252467c39d073e0d6418ac1d30629232e2488ddd31be15bc54f48c58a2a30ea13dc43d04f501ee0a9807b022907ee01681fa917f032c07747f1870a0e244ca441b8ee21fc4a08800d083522be07695c290c716bc2758bd882a30544a504747805a03243a3479d89f6054cc6d479980d601a4300474f817619d41db94968e03004c33a86ed085617949688aa104224eaca2c81270a69178e3628cda8b8f15fc54541c781a2071a299c43f088e4902274c15309ea0452250c2830502453a211cf191e1e09fc79a438f89c205b2137c63f04960ad4137433980261adc9cd85328587008c0138172850b0a1486e83cd21910a161ec99aa84fb04e409b91e084f700c4aaf42638272048205cc25b0172023a0f5c4c30972308a032d1b11f023b92031c7dd26724e4c44885690c121c1a030d507266260ca02fc13f0a221514411887a80770fc4b9f40398a46571c0138430806f48947668479243d0076362947d301100560198479087e526a009c01d002600546b24035b37221a200ec2630025005e125837b309a1d4ca184013802a07ac00b80630846004c00e85e7006a25c449584e912c217a42f18966806b004c49388e303d623cc00e85e709d2171c1c78035056a092c1614035803a179c27481eb00be018c16585c7002a00e44ad8c7f073e5d6200ec18d003a171c00a897533b2574a00ec1eb0e9e171c00a88f911e223b4363865b2c9e235200ccf1d231e0a1c89c40138e9e24bc6b8803700c20e8413d805f00ca1d3c211801303d6030401a801900763fcc217801d08f2398c24a8e5c84f70e84211874f03d6005c00c806300ca126424b82871fe60854217915480c309ec01b801512e2191c21185c7006a00ec1bc891900c2126446783bb1d9e11e491040618026017c0f5874f0182018421183bb119d018601a803b1e6611e472d403784f6171c02f874f002607ac0608061006e018c13e82851dde0bbc19c8f22850b09ec00a89710c8e171c36386f1119e128414182850e02646444294668e0307ac02f8063059637d2250c01512e2191c21185c706f224641dd922484fb00544b886470b8e1b1c378866900be1d3c211801303d6030401c8dd11e0e233ca33888d110a626c4bd828512320eec891427b80be1d3c211801303d6030400a80170072018c25c827b04fa37446ea8f0711a61284891970922060b2c1409108894318f41418285270a6464433427d84fa07ac02f803700c60b2c15c8f9884fb171c0f5805f00c60bbc13e82cb0572459a13ec06100c60d0a13dc63d0b8e1bc43638701097218f4334845900be1d3c211801303d6030400b8063111a2214403883b0d0e1a042f3827d094235dc20b99190bc209ec10a8f0c84fb12e431e81eb002e018c13e82813232084c6f244898c6612223a7c74f0847108c4bc474f83d623cc3a78755857206323a7c5c7002a07ac030805f00c60b2c3a788f912e21d5419c83330752458c1dd963712451d5600a88d30e9f06340f588f30b8e574c44887eb111a20ec31d806300c20d0c1c281eb00be0b2c2488015006e00d401d8d01317e111c496916f1f22459475383e50e82060c23c813b0b061e622e3c01503d6244c474890907522394496874f11ad151e26b856885874ad444687b128a2257a147d1811d6e09ac887401591c6151c00a97c9007207ac02f8063059631fc4af975912190056147806100be01942e381d3039e0054468856112a607ac16180371ad223143ce88ef11b60e94159968502b62ac200ac28f00c2017c2e381cf03d60b0c1ca8015002623ac48b88d9115e06e4159817310c517fe30d870e8bc7084cc31434984a20d222e3c39700c601841a18755051e151c0f5801700ca171c385860311a215841099863125a232cc8396c31275171e147806100be073c0f582c300c60d0c2a386ff006a00e401d80650bc617fc49691f10b8e42a48498e91217e099c2d788de8b8f018c030834303d60b0c14780650a8e178c2ff892d23e200d401c88bf07a2171c7618267223522fe01b8035007200ec7c88ea722ca44140c185af117d178e03181eb002e084c3aa854700ca19ac37486030bc5232e01b803b0a0607ac496990711de24e4482942111b5218e01b80352091014602891c105e23ea23aac423051e256446581b900c2017c0e781eb11f6239c16182b321650b1e1038336803b007479d8f3f092a3ce2147c54712be07ac4798583051e018c03285470c0607ac02f803900760b1c47182b5235e46542d7910a8c331bd430c46458c8a1d5223bc3712c8d108e6b893af0846151c4af8d7111361ec423b891d11c65efc48683952f9111de0c68d710572108c2a3895f03d6) (ReplayFast.packedGroup 6 0xdc4a11875311e138d616e89d093ab100c0154981b1520b741d189810d620eac6db89d49c6717e42279319300538c6bbe8261004610b2716c4070b9138ae09681a693030e8c16e898095770aec55d494388f6226a340c013128511ee31e883b0ffe11eccbc86809c531b34aaa43398d760ce217ec1d305f9389607a956c9c471bd4261845b0d0e21a49c4996f0679387e064841a9c3b03c4411c4451045132635486bd0a010ffe21f83ff0991386e07696b49c2b074ca6f468b87162034442868a9c231da411c8d969c1f4fb41ef813502861462703c4b92559380e0f1802a9c0334141c68c749bef077c10b45b187f616c4595482982c220a26fac61d0e1d29760b08a5c9be712dc58449ff93fe15ec5024de7804a045a3e2ca211a521f146874b0589862c126f2cc390ada310a6c1d7d11b05300e0708072954757246014a8da74e05ca52dc98b326a296a545ca8b151a2a8a6f1c659328d3786770908902fa3f326eec4670cda12ba6ebd65f036206ac06f8072922f20f42c7467b906220d43ff87b1267211f4c26867b122d3756025823900e5374e7ea817721fd24fe2c1893e9ba3572435f8c03a97605ca5b6c65d0cb6195c5b64bef86c60b940b64be597ca15c42ba8be297cb2fbc2bd8be497ff2ffc5fc856d17d92a5e36486cd18052a365468a96971f2e3c25c8b6a9b9f130c25b89ee941f283c4ef84b913d92c1625c8b049b971ac41b1426b84d616bc5954dc78a22208a60bc1eb2a9231120f5c1eb182e12f46094a9fa0ca421433f9090952b02ecb41461986f61862545ca8b153e15b454a4a8b8aea15c45454d1b806600c40168e9c99575bfc1094c9f82c26482325cc9f0c9525760b0895c927f24fc2b88a748c9732ac3968d1a8c33093432586189b134abc9c481612f46159430b8d889b73074c16e83952ec536c61c197069b5f130c95e4dab85be07e2062c0c50186008403482129b5363cc9f34da583a60e549c148878b22221c3834da3a63262da6d0c6bf0a020fe400d4c4b8af212f46254d9f85ca059c1b2484181ea05b2344c63d09861a2240bc817108111d632c824d05760e9c1b8871d111656bc433847491df0eac370837505ae23bcad688852c292e5611f824506291f0e325933e8f83651428247a18a9201e232fc65f0cb22e52285c3ef0825002e06687c30f821e849ff850b0016029a6cec0e72a61365e18882df0425363601680d32781208e09c85451046098a6c5c3ab25321f7a6c3c2bb05662d824aec8e10ae252e2345c7070e0a181434593b8929315c4470871f254a4e4caa5493d877653ea492c3732861242e11d831091c315c444e92b29117093432c82bb32165fea425c25106ea197415c863b30ca1f6c44699770d223e8a407c161100706e4827480186ea626499c806311221a3c38247f3a5865cba3e2d46d02c25e723dad41904a21bc431d865d05721c1c446888511224c8441d884b259e1facbb4828b317e60c4c4c83e107ba033c24982250f891ece96d84ae8f5f1bd4cc94789822e00940fb46c58c7655ecce142718c7e09c22dbc6471b1516d62bc93b888ff0dd41d39355112e4abc3a487050d224a6a148c2911292230c23f8925071616d449e86c50b6e2572362c0330c9e1b54206878923fd16d63628d87102e222ca9e447f8c8e0e2c016803308fe2522148c96312e60a4449e8949031a1b4401680310066238415d863f11860e1c13687af0f661fcc40085b52aae2574492864d0f125a22148c96312e623844a4802d006200cc4078275031a0aec31f890b124a0a44aab895d10064b643da8d8c921700b4018803326d252641b6895d04da507c6cb480f831a197c4a4802d00620aec407895d0d9e367c492978d06da3674136891b0f5e235c40b890b0d9a361a6cfc63f005a00ccaab87fb89de1fea6cec031049a063438e87ab11e136661d598e4901f16d440796448b6b18e42da4d978d92586a6c8c1c1038601ca6c6c36d04d9362e01680332aad16d601880330bd216d26c4c69d06991e260168033005e103495b8ed31f760c34bf18021004a1e2404e4d8789aa5ef2320c707264a66822dbc641286e502c01880330d8616da138c02d006209c223fc45b0e0e4db423f496b8432086c0388029085d004e009896a9b0b004c7a5478580261e12205c0130815360e00992e89aff004cc994405802610126bdc013303935e600992b89aef004cbe24d7580265dca6b8c01329f120ce00988329ad3004ca644d678026531a6b2c0132b5134ee00992c89a03004c9ba4cff8026516263fc01328b530ee009945697b3004c9be4a3f80264fe24edc013273525e600993aa92eb004c9c3474b80261d2a4b8c01326e125be00992f692cf004c97e402b802600aa039c01300e5258637e816e90df199c437495f9d66467423c91948ec33b2c1339120876b0ed43b0495b8d72656400d49598df664322fdc6610bf51506022854080bf111402f400981a2002208ac1530229254e2bc8d3a8db31bc436c46438c865dc2396c583266d182e305872c90df1b7c437455b8dea156a179c6c705e509ee022827a917f05dc45f44e98d6a13a24a1c6fd29b1087e01f821e927f1c646ee493b8c5233fa49cc6c712dd24be23396b08da71c64cf044e38cea1b4a148c643052102e623780b88073113401c441d89c61072496c0c93361)))) (q (q (ReplayFast.packedGroup 6 0x2a92299c43b0a6517be2f785eb1a79445e8949116a0634afc3c950178d4a256a7ffcfff238a40c4193914c9fff44fc80b83211ffd44fe191832b227d4506191832b2281229635488a490d7188c43551a78bf2469c90f90c6a58b04d40a09016a57f1ddc08852bd820a25c295cc5a928494ace8ff92ad81b2010409a96e52e9128de15d8a3680fb037403e8f3b2b654a6e4bc8634a53342cc33f90faa4cf037403e95b3018248446db50a980d21e6430186e90cd6179436a83f2843f19fc10f8ef2822357040884fe5a1523f94193909ea4930ae452284b91485490685590a92b0260f277ac0411de922fe33f9881117d1de63bc91b907ae459a8e8d00901de46ae15c91aa991b450c25c8c8d145d465e94c9266a32718042fc823f3181450e85890c107a6432a85ec67120bf12c4256846d0861150606c81bf0f2a1e5c3ac85410a653ff60208ffc9f1712748e84f579f163e441938f56a013035c8a14fed9fe619cca454f97a5363dda14fc29f05893d6679f80998132450a79fc40124811dd6ae080ed0eea04343be80d910f6466c28a919e9e0f3e441ea8f9282233fd40884e7bae661bac7f98e7a9d5b04ec7ac4e7ba63214d2077d1551f3603bc83047658df61c9c1a886be880310048728fed1eee3cfc87844018cfe3c1a04cc0db217900160068041000a39ec805900f08024022006d1972325001e0a0895f1d5a00cc003949b0f2a1d940068f9701323ac27cbc14111ca4922756cead03f6417a269d1971f2e134c9568e7a9e1f3dc48578fe51e1e42da953d2a722194ab626988e5201143a60698e949e0f3c1c21d90e8a3c703548f152ab8b561afa953c21d2cde08828cbc43f088e465a886c2290462443294dcf710cfe3dea94ccf070cfe478a7d4cf910cfe3ea245fd0a90cfe431a3d1d155117d1de61ea83d922ed07be85893091fda3ddc878909705de5c743bc82bf05761e8c0f795cea4f362041ea917ea4d30fc421647e1806216bc22187e084f70bbc13d47478e8e4ffcadb5267a1c6134c7f652618a620facab74ffd808a010c7fe4ef5808600fc77a5117a22e08ac8f45129845208c48945249828203640df85891dc149162238164a34f08a4118909a9fef012c11a80729feb3fdc7fa82f120213a36ab08e8c9323264417682ef21293fde17682ef1fed1fb601f8ef88be316242c591a6880311e4b9b88e50eca17c43f6840084af188c12b9526a4833dc484f90b7044a478a4ccc99900f13f9e09e813b02663f9a91fc159244308dc1a0521f8be217b469e4c03808e300a7cbcf991f3a39ac7c8921f1f2d464e8d084432325487e0a08231088623927cacf9524f210f492e4f95888e10ec9344eb58192035478b44c58476090418744bf898e131425f8c5c9d5f04ec08887750efa386c0688f4a9c3739ec75a8eaf0a2a386a72fce5f01a203647584e5f9d1e03548584e519f2a3c040648e8e8197032c7288e5e94cb130c25e8a649ca303540678e509cbf3a540648f048197034406c80cb1cbd461e8b383cf230d484639c8727035547c63a58509020a27528f6d1670646461a8f1d0b1216e3f9422384d2a31f45b41e7918ea00f400c1e790069eb3050409a8f58a3470ef40d75155a35a16248ce47a98a2a1ea28a1d59d2b2e3c5a39dc9590e7544e60d48fbb0359418e11d8241062909ee088827b0ef13e5606880cb1ca93c767c88f95079e3dc245fd0b71f3a3c7445f9062a25f11542af512785760ae455f51238c3e18c4245512185760ae455c511b83a62e549728600a2270aec51e50dd82160c5488985f921ba4aaa889c66f1035025e7d28ebf1e46025c80b4f61826e3d82887c2b128aa0f5c1e990c8a2071abc5c892bb0e95437602d84071ae1206e35884530f7a35c41f58407103542fe2dc8652971f011c04381d90e95096e12d945f05512d7eb328b8f16bd42f60668f04a12718045c88072a09701342258072a09303c4b604ff1803e04b27e0c9590c4a1cca7ddc6fb025a1c9cb064f878cfe3f0a7bec1592e553daeaf1823d062d3d9606b80db21e13bde01f8ef6801f3a64069800e9ebf03340698e50801f426c7f88e99044e099c00784d29e9704ec98981109e87078c3a54f3f887a134a1f9d4b1085a0fcc2844f3b9b6e030279cc047018250043a548c59fa63dac7af88c51f81025e03b809687930f2485d4e57819a034c72b4f3389e60bf2787c44309a507be2f781ee9dd709fc1418eea9e1b05340964f079ef6134c7f84bff8aea15b45064be597ca2ffa3bfc55f0ac21434273887b0efe5702777c44d0a4605342af4ea181be073a74ec6fb0e771be439d4e758ae232c2111c1a52a3d08861118e75045e08848a14e75844644bc112916c8447088c118822d227102ae01f8497087602aa736c2313141399e14c823504253996a8a802a9cc71b3c326932f28ed39768b591db0cfe47b2727c98d012a28f2725cafb191659dc5b1487f8eda061c43f4999831a130c25e8c62928712e44a1475393321d4c4e34995932e26e41b889949c9305fc0c08e668edb412c3b64e3f82f205dc73a441b893a106a71ec19d2ae11d9e21d84950835025e3b380969c3f127470f4761a4ea3b9423c9250851f2e6c24c84951e85099614782650ec138ee8d191df07a64842455c8ab1d6d38de1eb83d9237121de364887693fb15c44fe4753849a) (q (ReplayFast.packedGroup 6 0x26c68678e970302413a4d7c2b9135e130c4d849ad937a26b44dc97b91385263e7f490bb064e42824bfc98f336625fa74ccab11d3219fc87683d920d5128625084229f3b0564b65855e9f33260c261898a9e2f164cafe4e958b2607223bcc77922850f1e1e590c121ae0f1c86544bfa58a044213dc3151f3900360f7848f08e23ac404490ed2626003204bceb103de3ab40d48a5b097e231404b827a94b72ac48358e9507b2296c8264eb1941e2ac433f8e98801b00348cf8f991e2e3ac48cd8e1f20153e7667e839a821f03b40874c5f9c8638bc6f58c5e9f1357241aa991e9edf045cb3f801f018206a265bc111131931f6c31842d0052084a62fcc5f196e317c25c8c7c9ecb49e48e083d722d91dee0a9930f0ef601ea779c3bb02d93b6e03f80f502e538de4c683291a7b414487d4b4983523d5c1948f7b1b92262a462ca0f24e51e8e4da82b9314d027ebad809e8f3f1e8c7b290fb1ede04347e347938bf22ac47bd867f22120e2c7d18faf02ee41ca3bac1ef155e43ec4628775021a0f5c076902c8eef034476d421f91421cca028cead267e17e42f78f0b00a25a9469e9009037e49ccb7587971f3a087c7de40518bf20144088d0fb243206147e74051a2122d241c5867f1c6e3e8a000d6a51d5a469c0df92730f221e4c9ff87770f3e04447d98fd31f123bcc7ce805100025c528d3d0b7234e10027d1d0ab0cfe432a5f7c07f0c561c94394807d2e5606bc5f7816e96931ccc1d0910907163e8c44887eb07ba0ca42ea8333169148ee3a5923aa5a300a4b8493809003288c4da8a0910022742557caaf308e061c0c28e72955f3de45578e96a4d30eec0d75051a432061c7714f7ba1f6422c0bb8fce9eab52b49344ead9d5a3d52507ca0f1b9e12f44eb4e99a5a23dec74c817d20a13dde03c89992d4a3a560dc8e951eed4d0e33f8ffea67f11342195337ab96123a74ad04d02fa3a52997c14d1f754c960a99480a62749241ec906b012d431e39a82ad288a429c98e8f570652431a988c14d0abe59f43e052fdaab657542af52f79fe619ccc91527d865249f28c7d2f70652437e86f918ea5ef17e473e4fe59fca43ea977d5cb09094ba692491c4a4d31becc3185e124d2177a96fc67f238b0f641e891c4a5a3510c7e752cb891e2ac44af89e2a2b73d2c7e74035806a1a1a643cc8716da1a0c43488730e921fac1ee87071e9a456c1438ba081df2ac407752c98b2643b492490b2a58b19fc55852bf8bf2386a94cd72b035d436e7ab83291fcb48cc1e791e89eaf0ca487d4e1ba29a386c73ed2992c99386e1e898a6898302ec26044e389c60f341ec90da89c746341e790b4898319d425684b1009a11b44bc84e3042210c2004cffd1cd207bc7f28ead037e1e443c987950efa1ddc3ac8f571cfa13040048e1aa3975ddc1f691caa55b58d456752ab8daa53f292dc673055548ee36a94fd0055441e883916105de3e4a8f6d1ed201546d680891b5065644ea8e5c4df0a11465e1d49162a23b0ae45af50e989e64ae420850e58652483a7fcc02b0e960fda7d4c3cb2c993e16221843d247504ee09d8f849f4b630c34343cb9ff247141e591b89f0b05047d44f75b14e19fc86f4f73827605047d24f6fab2e3dbc33f90fb021a3f3a7b7d5971f360434859499193223dbc7b982eb1ee90e161c290e91f5e0bbc88e4f05829a5caa600c2ef23b11e8e3d190b2975f463c85b48b1a1de3c1424e90e4870b43a417682eb1f0901461c28051116244621c2c38522112d265a48c01111a221441d92cf31323134bd38bae980350dc60051678cfe42ac8b883cf22c1445631d863f32d14426cea8d4ca1e34d0c5a450e9a22a3e9417891b89e170114021803f1e1541a694c90eca03f08ecbf582c4a01f11549df4f3fa8ee11548c94e6f805e00cc0168e6e8f4b07dc3d292aa8eeb3e743ba900e9cbf3cfc0f7ce5f03dd17be2f7853324b610e49234ff9879e0f548fa4fe7826a050480f4ef7808a3bda7aacfe71eaa04dc7b94a6b94ca29aa73ecf991ff2459a003c1a90651001673e8e5f000a0034003906922cd09ee7cc919b221209ec8b350df87a20f648e55007a51e401a863cdc900f1426e0f790e3232e3e5a834ce7d1cbe426c86f501387f2006cb8f94b2a007087410c82209d7b10c4b214e7da0064b120b2c16511cb04d40a0901a82cb059421f919507b2473a0b2ce5f218e059447292ad1cf90596834901302ca3af286fd16511ca3a9a863ce5f091e0f644af8929000d400e09a8141200619fc80f509b9cbe00140035097a532425c8784ff9ab825c747fc4e5f81ae397a0f7ce5f01b643a2007d0b1001e19fc0f790c08fdb01043f64e69805e00c40168e68801f426c86390b71ef60bbc00744bf897e42c284bd0cb21be3a541359096a00f0ab49eb855e9b9337249394dfd891e257c8aa8a6a812f0f6415d80969bdf618cb4092e49b9316249424dbb895a113485e4d5b9b76356c5954d5d803635746f78dfd04d637221e4c08509610e661cc9007257e0f441e683c8a57f0e6492083cf07964582803c399304a57e4c1e958122e10afe273914d200e0afc8f1c2bd07a21002803c4e721623e6c3ba9006a29b45348c544bfa612100425f90e8a29b48cc33f9224a1634c247cb90b123c63a3a89fc95f14dd44a6afc8fe51e1f455403c4d3d8132100478743298652) (ReplayFast.packedGroup 6 0x1c9445092ab0b824c3c89c8c031c350bf67fc8e7084f70e7416e831504f60bf40b4874a8f131e2400490eb0e8218beb44862e8f1343acaf190eb0012074c3c48455214e0fcc374866b1fe617946db97090ed241323c4c741202e00241ca870d200e57f487581d30df61e243948727077a31f419f987b118b3ddc74c88c48f1357f48038e1a8c5f578c6d5433f83a63cfc799931c80131bec004815325ea045c01380f72e5a264474a833f0aa61cd41cf862f00f61c9c19d87888c5f169431796952d4e5dec1b489951c311e2600484fb091e0cfc2a9899109ea13f40a9811701ee4b9400f87890c024cd43cc85f92cce02fc30d9927235644fa3c4c33f0e6a0e7c0048153022e03dc27d848f13223a5427a84fd25ca1e244c183c68f130e7c2478153022e0094b3f92f51a7a1e242e497132f2a4d0c89f4789a43e26e219fc00902a643ac19f80092cfe13d427e8153022e03dc972912f09f6123c4c8801f055a02fc74a90eb0f125e3c97a8f570df6267c3939325200e0ca4b4d499f800e299491483cf23b9264600484fd02a659fc97a86fb1322164c39a81ab073e48441de9325058a266e19d8db493230024b3f815325ea0ab4afe81ab077a3dba086d71312750036a58840d295500260048f17001a1b4439a97ab200e3e7480b8397091e13cc22894b1081a1d94086498fad4a3722006c00d1e2e0e7c45fcaaf1319003678b8009001a1cd4bd590071f3a0e5c24783bb08a252c4206810daef6386a006cf170012139c1cf87410aa6405c2478aaf09f252c4206977b29565a9419d800d058a4d3c1de899523fa434c1e791c0801b0cec55781ef117e3d941dd932f2612100492040098676002400685930e6a0e7c557810d058a0fc61de898c821b00342c98735073e2abc08689830ef1043600487270e5200342c98735073e2abc80b85530aaa160c27386fb07760ef44ca877907e204340d0932f025a06948bd86d501d619fcbbd879e821b0e7c557899503de263c08643f1a02e0fccb9686d5004600a41f8865331fd263e7568aaf0bca433cb8981bf20623c1a086cead073e2abc4ca81ef267e1de44c890cf2e26403c7838f6504423ff401798a480130cec00687350b260e7c5578ff30aa60f1c00482c5266a4d3c4ca810d1307261425c8982821b0b14339873311421ac47f9933f155e154c2aa858309ce1bec4c7812d01d6433c06c810d1f5a0f3c7d0498fafea2abc2738ead035e4e9cbf4885f2df2087411d8ffd131e404c0f18e6901b248ecba580eb088e04347d94009801a164c39a839f0aa615542c184e7001207bc7f98aaf1336265470d900f0f323754a46899093372abc9a79817136917ee1d4918a801300342c981ef0e6a0e7c5578ff3222a154c2aa858309ce002408f92bd132a386c80787991baa264433982a7049245ec15d8c411342266c4cf85fb134526464c88f071e960afeafc9106801300342c997f503de1cd41cf8aaf1fe60f1c99f85530aaa160c2738ead035e472c4ca8399015e01cc15f821d201e375473480091ffa263cba583d1087647ca8e5d3a72fea3fcc557934f2cd6367cc70923b0f325a9445f400da1d6510400695fd200e3fc64cc8778975f299493993432339003680b82ad288a43ac27386fb0e82401c7ce83970da21c345d795031fe21ca4393835306a20d543b283b90c6a572c26f972d08e2003401097e30d953fc680382ad288a39f67f990a71c352ebe1569445200e1d0438686d1072e3e7480b83bb1fe6429c74381692396634c73e8f671b922b045d74f6780f24b7c8aa4e8787764c9c0d681ab018205347f84e71a1da3a1c73881791ecd3a1e0bb81831d0d4d361098ffea68f097c06053139d66060c7cd530f86b65ddc31a4fa38c3a18b42424e5d9e0a49a26d5cdab06252646187899121e242aa4e1c7f113520e044e145339f46434a269ce6f0a663974269497d857625f27fccab10cfe3dea4eac97513aa3fe2962c95b266d4af66cf812c9ccb59ac6cf8e649b5736ac1875279a1da482c0c38ed6a49f41a48bd9245830e3aca8d3c3550739466e8de9143879a45ea603c287226909ee1ce827b0c5e62aa13dc39d073e0b742d998ab124e572c13d86231ad251e46034ef38df65724779987aa1c71aec35c92bca1af05fc82750cb9ae20c4a85bd6710355173e2e78f069f533d948344f59985661ac5ee48bf9f52437c45f90b685e33c2c11087792b2e3ab47ac974b005e3c1a176d10705e20bb48824a778e3229ae13a89f894cb299453584b914ed3a467498e8f07a63a42860d0b3219e0f4c86150a18306283a84dd0df20d141ce0a995c4a0d709d45434ef780823bda7c2c5411f0a5d2a7cbc0711f2d414633987290ce26382826c2df062924767719273250a493c48e8fcea05b11543008f9780da15724c3c275130d3d8e0ac97ef2bc53a0eaea955b0ab931f6a568c7d0bc139de1e891c69cbb4f043cb83d9037e162472e4e4985fa1e9243fd4431ed205e4739476d90fe1db47248e831ec5043e984909b1d5a07bc73793091f2e438c73b8041021d26e62fc8d3d22120e2c4dc90ce9fd33fa403d4ebd8b523af2805c6fb0b4e1ba49728fe985fe4c927e9c10d1e0f3c1c1ec83d71f413f1e1ec91d89f7b4b6c4504faf92fe26d225fc4bf0ef13af63168ebc937b061c74449b9a4163b1c83a92452051))) (q (ReplayFast.packedGroup 6 0x1d0204bc0c5012e00240a5c66b0dd252b40e983f30bc217940a58982818b025c33586e9295a00240e980c507e617842f2814bab0e259a062c0970cd61ba4a56800903a63fcc1f980c50bca0a5c16240c5812e002400a8ff30cd61ba4a568e9503a60fcc2f094ab0bca17dc0a585550e6a424c1ce80e9077203120a5c0970dd219aca56800903a60fcc2f285e1002a3a547f98b910df61d0438683950b4e0efc10882a10c6a26341708bd902950b862d381d30a121afc40d97790297299452d4097802a3a5445f80970aaa052cb6d814b2bca002418180970e6a0e740e980151d2a0b8435784f32a6a1724af2833106da561ca7f80c3060226d4b5282b9190d0c0613d82fd234e5122170c0151d2a07bc0a595e5012e1cd41ce800903a6405ca818583267e0ba427387652bc648fc8a6821d04f6397c8f18eaf1f3509ee4cf83d120d1052e00480970e6a0e7416e80152a06160c99f8e9505d2139c7568315201e052c73788a12a6a0b1497081ef04423ff470d91a705fa043c134c5411f0a49ca0a5c009012e1cd41ce82dd062a403c0e98015202e3a5437d84f32b961d9439292e11c360b1412c901e812f025c8758009114a052caf18312829743acaf18015012e002445290a7055a3a5418a979703a61d0479f839502de231205fd2e11bee0c5204bc4510abe056487580090e82025cb448daa812f401c3a084510abe056400480152a06429c87582ad267e3a54273839502961044011802902ea02fc0fc809682971d0422882690df60cfc98e872725c22eba00ac0150296074627d848e829700540a594ad001a123a0a5c01500120ba4273933f0296160c2aa85530b261cd4247840d2ef6074455796a504f6582c0f7915b21f509ee5578dab061e0c4c10e84c504660b840968f651cbd074699f848f081a5deca27839d05ba0eecc5597f502ce05a4b9589d524d20744181923f03c5074618a98211c35052e00a8009214e51940a5418f9f9e060c771414b855a43ac0e986fb1e2e1d04328848f2bea513c2458451080611ac2af95e300b205346b892c5062a1c9cc1198e0802b00240e982e90df6052c27a827b0aa6164c39a9115002a179c0c785a70b9a1ba4335900b1fe64b946db877b0baa0e8416782fb05be3844718893b0c6a194c2d681d11c6a264cc2a83470fb620ecc1889b483a31c1c162830122f60f6415c913b03a244420c7c01504f61cd4004814b09ea054cb9385930aa6044c27d81d3267e5794300900f0bf24cd402d821d0472600c310862307ee063cb1683111b6e0c941e38e3530aa1ddeafc917a878f49e41e3870786e60e2c1c38aee878f07bc2738301036a0f1c1ec9121237e12548db43c792be45cc1f491748603425474890ab04ce43da0c7c2ff073a078c1dd93a700550056004814b09ea09ec0a997270e6a164c2a9811309f6074c27386fb06024cfc00a8305060e0becaf19587247e582c0c7821d1ffa0f1c39386bf1aba1c1c6de83d72d4a3862383c01b03de34f4884838b0a6606d46af87e11b990f1ec7097d3078d0c062a984f503a61bec2d386e930c64b944938db70f12077c3298e311ea9005600a8009029609ec0a997270e6a164c2a9818f060258b41888db705be0b1410d85ef2d4a3ea22f7c7791a7a442433f838b20090f1e9d3817303550c060a5827b0b261cd400a80090aa6054c27a9727031e074c37d8301078e1c9c4c88db50d7d0f1e0d79821134634f4884838b22ce0f1a0c7c11309f6074c37d98030f12188c3939211261a2a3200ac27b0e6a4454004814b09ea054cb9385930b06044c27d810703a6139c37d836d061a402c1ce8d1b0b924cfc1dd92690bde194cbfa93a7035625c40ad8fe90e4a4c3c1f38e1b2fd2217c10e8ffd002a5a9487d8fe70a821ddcba540159fca4424383888f0f1a062c0c781b7036a00548ec83cf2449005600a903522a60c9c8e749a3ad4a426a13dc27b05f12646896877a8f1313ec2d2877b2f1d0be68758f17200e578c7f8427b8012074c0a58153225e13ec18685c905fe13d437d82f90e4e09ea17cd0070012052c0a9912f060a0ab4a22909b13323d9cb26427b98be1afa0a5c00903a61e2480b827b02960eec1de932f05f2260c12295e293070c3c189810b11490be62c982c503de2abc00481d30aa60fcc39a858305d2139c17c95e3247e087472f8f4b1f363e1c7e742f9858a2abc18783130ef2079471a875330aa12e4890917a829709ec0048ff302965794807830e82971e242c9827b0012260c0a586b11ed5052e27380090f12164c13d8aaf1fe6260c80b858303a60ba437d8db70e660b1430d862b03de4c3417c96a5029614244528317047a549c0109719259643ec1eb8f4b1f65052e37d95cb2b0e0b840a5905085f3074c2e2947909e60be24c1c3130d62260a13dc7890e6a164c2a9800903a61bec1ce82dd07763fccbfa827b060657944c889a30e4a2284ac3901306b63a1a4d1c7890e6a0e742c983bb04f6175431598ab1efa561c828499fa62642ca4c8c3bb0b8a38b431198ab247e059c0b48e0284f71e2439a839d07763fcc00482dd03a6154c2c986fb062a403c13d89910d5e1c9445099632026009c1ad9793035526461ce83bb130736dc1628e1a84f71e2439a839d07763fcc00482dd062a403c2c997f503a6154c80b85550df607d40f9827b0d5e) (q (ReplayFast.packedGroup 6 0x7c006425b891e24720a5c0ef029a5cac05580012df61cd42c98a771d0e0e7455740ef8296000405596fb1f2e0b342c9825b01de51c40d18f631c350b861ce88cf04b24bda12dc00101565bec9808f97059a1cd42c9871908aa5cf48168603279a3fcc33586e9234e2abc170848f002a193c2de8ef281df03bc0a5800101565bec9808f97059a164c38c825a857b19fc3bc425b931a096c4cf40ef8296000405596fb26023e5c16687350b261bec38c81af24d21c9c8d38f63155e0af422a860305c203bc2de848e85c309d43bc89e70972276215ec14b000202acb7d93010b261cd40d791a7155e3d8c8d18f97059a160c38c8c7d267e086413a877913ce12ec178427b873e0e7416e83b90ed20c520a5c14b000202acb7d8f97059a164c38c8a771562096e13a82bb1461052e00080ab2df61cd42c98e8703520e74933876d14ed04ae81b91d9064e455a086c183030a3aa2077c48f258e1144ae4801502e503165078008815700042ab40978c461222040d2c71f45014679d81a8802b123c011846b29c10026b2691c5230d001e235808e80030024b04800102a65c9c003975d00fe03d40b6926902e5001e000815309ea5c9c27e80092c121bec0038e9b035200542d394ad0dd24b942af877b264a0bec39a82dd00a24adca55972d004602749cc80690d96238c90c87790cfe45ea028c00102a613f427a801525ca5c9c00496091d3606a47f986fb0b4e1ba499282dd295a157c1df82790e6a0bec2e6800709f6028c0508f81018e008cb96805111c626340da877923fe45ec01983d9057a46dc0558f1e80a3238c64690ab057628b200ac00102a65c9c00496091d3606a40038015043e51947ab8329131a48640bd908a802b4cfc003800102a65c9c004960901460284aba8f81055a1e6400f81a90e6a045c0e888e300a24394194917b002a0aec51740518f3214cc27d84fd0df61e24bc795870e4e4b8486f934322f5001e000815309ea5c9c27d84fd0012582437d900b00a221ac7d1821f1fd25194358872706d606c474a8f57000e372403c87350739014600084f509fa402c0a9972709f60024b0480a3014255d47c082ad0f32007c04081a90e6a521c08b839d061a62acbc7927d0ec900567978497240d000600480150aa6025c06280ef260201a400086e91fe6052c08686cb2956618c968972c800303bc00a85550012025c2c9972b2602031c034804f018a1cd42c1960909ce4cfc10f946500a25e94ac381f900020ca40884051818a087ca3280ef002a155400480970b262fbcb95930100d2013c03f815b202e1cd42c1960909ce1bec72e81af234605cc3939587043203ac08095c91b560884ae586c100a103be0628097002a154c004825b0dd2052c077810d0d9652ac03495832e59043695b810d28e503be12d8015012e04ac2c9800909ce1784b968023013a4e64ac380c7097e41a44be80ee84b704ac0628097002a164c10f9465065232da10fd00f2ea504ae04b8015202e1cd42c985550b060024b0484e7001a06b489c8027004a007c07583bd0daa5cb404e93992efa35543c996a50f3d031604b80150e6a164c2aa80092c12139cbed80a11f02008c00f972d001a04ac2f0814b2d260314537412b8146031c0348f812fb61e6409581d111c614cc88980ee83a30b74cd2412b94de0d0c062ca7d09721de204bc015202e1cd400486fb073a0e7c16e8097018a469c1ad812b0902087a095c6fb0c3618a439292ee818b025c00a85530e6a0e7c0e983f3073a0b7480b85930aaa0024b049139264e0314374866b0bca52ac3b492b6818b03145ca8600818b51944c683291ef5025e00a85530e6a0e7c0e9839d202e164c2aa80092c12139cbed80a301423e0489c932700d2031cac38021042642a496491d101de3fe47e3401580120ab404e80232e5a0ab4051809d08d6007c9809609288a0034156944521d651cc36585e121d61b2ca818b48801b3c340d44009802a263404b944f03a2003439386b10d5e00240e987c122361ba439280151d2a5124062960b04f5031618a92e1203e386a006c097002a3a5400488bf03a61bec0068735258a0b741ce400da02e074c37d90eb2bea1ccc247944f258a114420182df05ba1d04803800d042e0efc328945304b635c204bc0c5002a025c00484fb09ea3a540e9812b060e0bec97295e50b9238da095c097018a005400484f51d2a04ac2d386e9124e05bc150c98d052f26c412bc2e11d8e05e483a412b812e031417c855309f6005474a800902560b1499a8673052e1c9cb1692e10476095c80f42978aa64cd414b412ba67e025c06282f90e6a005400484f51d2a04ac80785f92c5a0c9415042e182f626f2150c8e3219e45ec1ec82bb11aa46da095c097018a0be439a8553002a04ac27d8e9500120a84393962d25c20b842f789a285c3074cc0181f503e6188c97b934d2492629a150c097018a005474a8009052f074c37d87891c6d031604b84f50012074c80584fb061a0c1400a8e95018a154c39a839d052e1c9439382a1266a172486d42a18e6a0a8430087990bf208e4b33862331560a9ca3882e125d2629a170d0ed2492257c84f90ad1e020a1c52142a18b92463a14bc0c50e6a0e742a9809709ea00240e9900b267e1bec7f49535064a0b14bbd909c818b025c27a800903a6402c1868015218e) (ReplayFast.packedGroup 6 0x32c1ce825b8eda2632006c0010196405c0028e950ce24c9c006946f091e513c96d84f909e660fc37489270eca0e843b68fae801b4c9c0008741202e154c0028e95001a07bc12d86a70d52074c36a8105073e17e4bbd95f306d2109c12f8d7684b71c9c33880cb202e154c37d825b008e0af41cf835104f62e54af142bda02e57cc6b385090d7e42fc1ae82e5253509ee39386710df60e7c1a8876506a62e5418a84e10c02180c95d85bb1ac9096e80b85550aa619c437d80e9095a12c46dd87851baa218402686210c6611b423785f724c2658c4528f4283df4c9c33886fb1fe660fc6dd87990c464a42006d3270002032c0028e95202e0bf44da8113001a1a840e9970b074225fa089c6710df6561c91f98631b764a4405e862100466742006d3270002032c0028e9505fa26d470d83a1001a24ac4bf400d8e4e001474a8ead264e00043a080cb05fa07bc80b85530b06139c13d876502260884279800d1ffa39bc7c284d324e505961cf836882270e7c1a88112801f03fc3a0400d83de10048584005801a054c0b295c50009003615e83bd058a00040658165001a001407f91a7155e0eec0d1867109621884316825b1ec6074c00742bd82ca00347f9902d1f2e5bec7b182cd1c3507668bd9245216504360ec810d1cd6061c7c941d9a1563a3c0c48f7082cb00040028f171e0a05940a980f525ea09849d381d92eca05ca130c67103460eec258846f02e5076600080051e0a032c78b816502a613ec27e848f0e82160c2a981d9009a03d47f981af0982673c05882c507ce09849788d812bf2257c92789e284c30b140f784911c3617e42d680092bf2257c13083ff23060f3c8b2426183de257c1ff90ae83b34bd407a86712fa22a8425684ab02e6011c0d180bb0c4218cc98680731fe60b149789667257d0596002800102ca119c0ec425b8ce21becbbc8f051b7606bc3748ef282cb000433880051e2e3c1437d901703b218842368165252a1b4412d84a7339e06bc3748f8884b7000400281d902ca1cd487595e3200e3c5c25681a31cf9076633884ab0962068c7f98fbd0e65059600080050e8215542a98f1701963c140ad8165094e06bc93491a3234e2abc400416588da18cc31086712fa212b402381a3017601cc39986a10d621abccb196fd02ca07d418a4165858a0e7c1b18398800b001400080cbac1219c4258960108de0282002c0cb000a3c5c00081530df6047408c96df03a603e407b81a903564b9405d8727205a0b1484e811482271bec18a99831fb1032e00280cb01ff1cd42ab40cb8df60004338800501d63c5c065814d025a009c07f80fd02963e5cb7d8f632cf2157416684ad08aa41a40d28f75079503ae247944f08ce114448483eb0955032e78b800103560eec1ce876d035202ec1628727008e001433886fb1f2e3d8c00781d31b560c4c18786bd1aea079425580ab0ea65ce42dd895f20d20af412d400f873a2654867839d132a46f41ec917a800b3c5c00086fb000a160c2a985550e6a003c27d84fd2e4e06a40d59211008e02c405b80bb077601cc162839d043a0a5c065811312e201ec17d8e350ef2615486792b32051032e4cd9324801f00142aa80010ce2003c09680ff01fa032c247946f09f24b9401c40cb9e2e000400287350aaa003c096802701fe03f40a5876d01d6160c273867102ca1a840e9970b1b6e175419d8995034a0b1486780cb1fa5059600287351e2e00042aa800f025a009c07f80fd02961db402490170ce244e47dd92e532c602c405d99cf08160b1425586212dfa1e8a0a5c671073e0e740e983bb307e4b9431999d0801f001480b87351e2e000433886fb035206ac9088047016e02ec1dd82c5073a1db4007848f28ea51bc20195cb25b635c492a833b132a0afc4d6400f9e2e001439a800103560eec1ce876d0352011c2aa8553016201cc10e80bb058a02dc80b858309ce1bec00781d30daa13e419d8995135a194c17890cf0ef25c14783826103b24acc7fa400f800a1cd478b800103560eec1ce876d035202ec16280470aaa154c0588073016e484480b85830ce21bec0a586210ca612ac00788a50a123f643a585f703e25e3a007c1ef09ce1bec2dc84f32b96101c2e092db2dee35c411b8def0b9e003a0a5c0050e6a3c5c00081ab07760e743b681a9008e15542a980b100e6087405d82c52422405c2c184e70ce21bec0a588a50a12599c1789705171e0c5c19d8995219e05943bc42f18eda5deca5596a50ee9052e1ce876d035202ec1629017029626543bb40059e2e000433886fb0e821b4400281532e4e157c0d58aad0e4e18843168fe90e2d00163a086d1262200120f0c4670ca2122a002c7410da2256c8758f17000219c437d81a9035602dc39383bb000a115485386032d1219341cb814b021f142488185ca800b000478b81ab077606a405d874121d6401c002876d0c5e2654afc8f0f0a6500160008f1703560eec39381a901761d04368895b21d6578c80384e70ce21bec386839705d2052c452810f062a1da41108e992bf200120a5c1a90176011c27995cb1aea02ae0d48047016e438c35f81e10c6900362c9855680030004055800d01df1c64835400d801a054c00080ab2df61cd42c995c502325b7c908801f00a10036077800d2c12052c077d50301dd003600080ab2df6164c0a59301013a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16cb048dba80b7003402d95b3000252f499f828f14f914cea5e82fd8b360bf227ad4bd09e90a3e1478bfd1735016e00085332bee52f402d4533801a55a4213800d2fb606a2213d575001b16ec187800d0b7a14cc00094bd047e519421345bd8a66055cc0985bb801a16e600094bd047e0be20c7c18f21f514ce00095f7297a003402dc23f0b75003600094bd001a016c27ad7251a8e36ea187cf972df60b3202dc30f09e90036000830f297a166c853805b001a2632262c5330e5d0c5e0698eb4861f055c02d8001297a0714c0982658f320be202dc05b000257dc741814ba97a40b417c405b80b60004a5e814b04ca115499a95e50731099600095f70002166c97e82f8829700040a5805b127a57dca5e8157032e248c39787312e4a1a8435886af11424cfc18b87c1067657c40e182c308220c3c99a900f04ca38ec95684c505d50c3e30d82f92a6217120a5c00100b652f40a58455266a403caf2830f000224f425f8995230250d49b044f386760b141cc43178626524c18b414b800257dc2dd405b8002016c33894bd2666228496d86af0d425c943588dbb0956068c310846d0e1e052a211c19d1b750036211800c87cf50bc71f83e71ed9016e000805b09e513d600084f38b360ffa270c3bb072d016e00084f311421cbc0cb800109e6228439586290c561cbc0cd95f71c7a2294a5e933f0b72074c284808f09c2016c3b084f5051e12fc4eb45b991421cbc39583bb0c361c841cd44f38002114427984f90b7216f4afb94bd073a51842fc85ba8b7b57dc16e911b0b770b1417c45b980020e5c1dd87310c361c3c1cf45418776633c299c7310d62551a27acf9520723b747e4925d24ee387c7a344d3a40211e476444c5851e448206bc0d71ca10de63b0828f18ca2d6c60983791771130624e8f44897f42347e8817d1dc912be1af86fb154509ae8bd910b04d64652250d03922b20c9c8ef42eb85d6441a244c5312e3e12ba213c98d06523ba488081831fad108e1a181830649016e22a86012ef640b4807805b0472078c91d4415a3d648d41e790fc8543267c150440181aa036c0678e5487d311e41f441eb96be07ac15c8eab215a060c78e41eb83d60e945af416b80fe0d640b543ffa1fa3b9493a90a11fa10fde27d9986847f11548168601047e5d4a1f9c27b131904ce099813d20410bb685c83cf22dd0bae1768f9105d63dfa06bc0d71ebd0f9e0c18e8a8133402404c43cb932e0e1c56643c981c657d21e3d04124660c8c8f443bf85364cb21ccd10f28aa42e41ea916e86bb13f47f443439d6e3ba433f8edc820b1ac40824325864a3e7a19fc6cb05f10c967eb867f1f910c067cc927485fb429c17cd275236219fc94442f1854632aa172c5a70b4a5acc2e842e1a24a30047e142bf858a4d7c1ce425b873e0e74192892705ba169c12d42bd90fe204a156d0811f8605dc87642a192be277a13dcfd121fa05dc846425b8ba22e542fe41ef8942108c603918a822762ac1ce410f9f3e05dc83240ff9f863b5c0be9080801b4b9c85c4005a02e4cda000c10f001a054cae28001021e00340a980ff2df6001474a811d0232364c0e9801f01f203dc9728dbb017a4c9c156410f800200340028e9509ea13f437d827b04b6154c0898727021e1aec7f480cb0541044e006827b04b61cd42a9800109fa13ec0a980050ce23fcc3998ebd022607bc2fc948f201e0e74c01962d0c42045c2558027339d044e000800d04f6096c0658735000a3a5408982ad873a0a82089c001001a09ec12d85531fe63af40028e95264e0b140898e1a84f7000427a84fd02a6001433880f525ea05bca1d97a5270205b416e8979010a4b94ce784ae84b700340a9912f09fa13ec00280010ce21bec065874121d6401c2af8aad0c4218b494a8fe92b361c9c12d8f671bfa372451b425b801a054c2af8741000a44bca5684fb28ee3a547ab40ef924e4c92006c00d000a05bc07796fb000a00347cb82cd01fe3d8c12d949507720b849a7425b800203bcb7d8005001a03fc3a085932c0236ecadf8ff30dd20e8412d83550772074c13d425b8ce254d4a4a84b10c4218b42378ef281df001400680010df63a54065825b0e6a405c0b797a5055a02141c7816d02020af439391a70772105407789272b96525436a833b00d207e410986cb212e618c1948f64857b0034000800504b60ab4042816d02020e3c338816f2f4a4e0439a85531d2a3fcc39999cf0d4251bc25599630c4218ccbba8363073e446c2e2901f0606386a156c0010ce20034002825b02de50ecbd290170e6a032c74a84b11b762f647f986e90742469c1dc892704f72abc7d7425b8e82401c15686d101de1ba4393825a821f1bec35f92e51d7903be33886fb202e5724bd2943b001f05b44bc83c8801b0034007800501dd003e006800e81730d5c12f825d23e100360068735200e43ac15680051d2a000413d9503057a1154853912f279a180c0ac864d01961b443389689057e0e5c1df80b921ba043a15fc64d0ce21bec9939291095a177489442bd8002032c0068735200e43ac0028e952bc63a644c6427b8002003439a9007000a0ab47f9825b9b76429c33887330d5a1abc7f986d10df622843e092db09565b9c31086332e3e4a4497b931c801b0014000800d058a4c9c1ce8e950196096a006c0052a0600040028e95001a) (ReplayFast.packedGroup 6 0x14637c81a5008e0af439f86eb0e52538c0288021003e021c04497f90c6a283c717413b9d62002206bc053057a035c46287410df21c340d48631024a149428f8523024e30ec35f873f1b6e1584bcc807108a252b46fb8e6f0b861d948018f0b2d4a031609d8dc904d1014e0298195018a068c6744075b1a2187c943405391ba031403a80532cda5f6a029c07500fe237412d80f500a613f40b983552bb2028446a85d084b701d4aec88dd0a961374062895f0a4a096a03ac8dd018a01d437c86d12cda5264387861b0c3a188425084b511ba01d437c86d1018a59b4a4c870f0c3a128417281930872202a250c4dd0a4214c47f4850885cb031403a88dd0da21c3c30e94990df20b947f484398dda1282172c8dd018a01d4b3683fe80eb237406282e5123a01d40cb879e80eb153497a84dd12ce035c029854d25ea0c3468d84fd01ea5eb424881af06aa05cc03a8e471c8a410c87e8f4f23d646c49288fe9026a504411685210ede1d6421c9262923b031417284910a1a247406282e512b60684176495b892214343f942e591ba152c06282e50dd66644a5e83550342202c161842e85cb23742a684dd09ce03144ad805325ea25c40c9944500d21d8417282650a421f824b8c8dd12b6153497a84dd018a257c4b3c5251c8a1f824afd1a7035d256e4af8193018a14344ad495f818a634430f947e92b71fcc7a79287093249d246ed4e32602237249dd87705f124760c987f291bb031446e890982ae238ebcc82f891bb41cc06298d121fa3b943b191b091b73acc8068f9b0e763c623f9cee51fa23d3c821873b8fe621ea176c28505da4642062c0c5032a068c0cf80850e76152c39f86fb0dd65c2c6db8ff30e6601f440580c10c4a57d421780690f320b0c10c835900f6063c5078ffe8e77031404281a30e7e1bacb858db729c60302062c0c5032e055c462873b2f5e4bd426e82ff0e7e1bac7e0473b818a23140cb81930e7613742848e7b0e7d1ceec6480c483d712b46ec9426818b03140a992f520e6074c17f84dd03d6054c97a9073234e152c18681d300a621fc2d385a51b86464c6ad873b114f06e403c473b8b4a169cb52969a83d723547e0873e818b031480b887f281212b446280c5202e21fc46a84dd0a1207ac3cd873b2b9507ae06284dd202e21fc46a886b1d3a1cfc6db87332bea229c0f581de914f283c4539224818b0314130c6eb0e7d031606288c51d3a236c6ec95c904c21cfa46dc0c51d3a06841aa873f0e821ca438682c31f12169c35c8535089a10ba062d40911aa12b406248d58a4a06ba062c0c5118b1c2c3a040c5835e012409280fb0a3e206c2b0979902e6114403f848f0189229e35f8981154503160c780c491435ccc39f487f8e7e1d0437d86eb0e521c2c3868f8890d71bf4a97481b8dfa0d646c286be8007000cb5a48138eda187e30f881313e615c44f548138ade15dc506461f942627b42be8a048837406c7928fa723d2475420d91e6887b0c8c190900081d72984afa861f01d5106e21e841a90030a04751476385760ae41ec87631e491f86493839c8f6749dcaf391b28d6f1adc35d8fe88f530c8c91c47a3a47247bc1e691b28f3f48d48f58793879a46c21bcc4ad06f11e261e4892e8f0b1b54b0b477ba4e23b8423c924c827704ec7b943b5876a1dec1d78c548ef70ed45d14777813a01a40fc4775a18a0f4c868476d89c645ac8e483d121890d06b7e83408ecb123c46e830f21f51d4ec0887530afa15ec6524753996215fc67b472fa6ae4d644a54721a44e48dc8c645c58b8a420233fced70cfe3b8a383d20d23b60f5487746c1ace206a2329c2b905762af2318c0490352229a317c62f14262ffc501462f93fe2ffc4fe45fd8b26663ca2295d9018e18bc2fe84228c5f171407f45fd807e56643b780ff0c5e05f42fe8ec08c5f3e6c33f8fce8bfb00bc0be813d1cda3b8a2f7d5d91bc106162f781851ef205ec7b441858bde061486b45ef9f62433c0bb90748bcb42247e6817721f117467d18fe90c3e18c424245cf9dc242240bc90f88b931da410d82df06211716830867f2115052e6ee814a8b83013c55745bd91b63a5a0efc5bd21d9012e02581df13a9063e4cf818f0cfe41a42decfc303063b5a299cff9055913d6b0c8686898336ac0ff44239de239840be8efe8297119cafa87b3091d003687e8ee502f24232000c14b000213d400680010a650c3eb768c84801b052c00680012e4a054ca5e8423223e36ea0a5c4c1061e052a260c001029613042cd9006898300040069671098257640a581532db603942a98ff70b73410c8ae832723d5130600680012ce213eca5e933f09ce0bf63b08265a4ea410c943926324a212543d4423f9b4e57a20a5c23f0002052a11fc0010a66099400094bd05fa08fcaba43798ec20a3c4eb4265800252f413282fd0b36429a17ec00105f1099600682fd02a60004a5e826503890bf600684fb091e0004a5e82fd000252f426082f92bca0de2260d4bd293212862fc82f886f30004afb84c10c361cc471e83bb0742003439586372ce213eca5e933f02a60be422a8799201e37541ce962d06f21282260c001297a003427d84fd05f2109e22a98030bf109ae260925680b746bc1358eb2801b0034213805b029a04b400f9398884f16e400094bd084e0bf22ddc4552669016e0068001297a)) (q (ReplayFast.packedGroup 6 0x12caad95d50ac11d9665d8bcb0cb25c1a3b1c499092a3c0a318c631250d0a7631d935d179901d6b6f807485270a4c14e86348e4b02ec1624329a8ca0ca4a75904722021c9484840358c7600d235bc6d10ac11746261813a85c70b8c16f83968a7f22ac7cf4533a9c64c0227cc6311c990fce0c18ec2863305f454f4301ac124c040d84221845608c4110831922090ab607896b48543119cb2141dba81212b2080c2b90691012e156804a818b193c530404b818a012c080814d1dde076c150853f2ad212b49da92752a3e09ec50742a18202053402593b5009607240ed80c504cb003418041db820205340ed8525018a012c13283f30a660a8427c4533a8ea1ada27cc53f029a56cc27c81d31c8e65ea27cceef051e59fc13d898487e7031417c42a181f655b2132c14d0a4a123c89184f932f5076e06288e282030314025810104ca076c27384fb09fa0a844b08fe90a425f6c17e42a1809603140e482650a1a0c04006956921fa410c93a908d1e9e299424895a484cb0404062847303b6139c27d84fd0ba2148413241018096072406283f3054214cc2a584dd05f21d8c13d98d112c256fc08080690f32596430186ed07361b5443547638096031418042a187e60314a4c893b0a961374368870f0a12186c2088023004e00a417c86cb0bf208e415043f38ec613743c280c507e60be435bc6cb0d6e17e21f9c76309ba1e14062804b07e605bc1aa82f92b9a616431887a287e7031402581c907e51d8e062804b0a67072417c85332f311c96ad28f528d6f08e49d0453382b2635a062c0c5055b012c2d385a50bf2087e1948e42831f1bac37d997c818b012c0c7873f0a661adc26e86eb0df6072446287411fd2031438682bd055a087c0658a64843f1bec10f87850cd61b2c03480aa8d6f14cc2a684dd0e7e1bac37d818f08aa012c4628fe90d6e2614cbd994b043e0b9e7cc82e68d6f262c4c484bd0c3f15bc93845338e7e063c22a804b2f3201b402c86010cd61bec375811529c6072446287410e1a263405582bd2f4a5de430f418f8e7e1bac37d818f09ba012c0e488c51fd20314299898c831f012c39f86fb0dd60454a7181c9131a063c98085328bfb17f403d46319196637c49f8a7e8c3f33fc06245fd8d521ada2e4d4ff0b91178611a937a8b8f1bd4c5944758c7a11d20a8c0f702a1147e2be85c6847f0e0cab2416b81c608fa080c10102d51476116910c89d31b5471644b5833e2342259c6af09d1128632e986488731b3ca6b433f827266620fdc0d103f50bde1d4950c85431bb46bf413b997612e464040dd82f23582062c86b02dd02aeb8b809c8097012c8cc804b0156137480b80c50a96012c19d82f705f2523c7239658818b231439f895905ee0cea055ce210095014e37c813b1fd1014629281a88097012caec98d70e82012c02986f90e16014426e854b0e7e1bac05584fb1fd2402c15040ab8e161c3437c9609202e1cfc37584dd0a12572c3fc95d9035a1ca41dd9717072e617c2018d7080a3012caec805301560144b6f80dd035102ae385870d0df2012caec80530e7e1bac6db80c52ad201f423396432ca219c4291851d0155031639f86eb1b6e014c02595d90e1606a409285232f3215842f0853300e2114479f900304323c2c19f90fb018a372445e433f8a665a92062c5330132031487d405182a6364a025c04b00a2139c27e84fb067e1d847238e451fd214842928264867f0cfc3a044278c4a1c947f4433f8df213ec27e854b04c23fa42d382a1a3264272028c04b02a6238c3a080510096076e0a988e280a3012c0a9979904c24274028413b8d4a37d2028c6f90229012e09d804b00a2014c0ed854d039e0be4150879908565f420edc13b0096014426e8785288a01a419f413b8096635a074c6d129321c3c284971f0c3614c4255404b80a2405c26e80530a1a012c24880e9288a231439f806901be1e24be889590dd636dc291842b0f3237dc09d812b135e236a074c04b00a6014404784dd118a1cfc74e87410dd65c2c6db86712ca21c3421381a5094e02aa047c4ad0a4606a2025c05300a2405c26e804b01d25114462873f0e8201a402b80df12b21bac386843903623fcc39981270f3218ac314813b011e283c0ed96a523ba46841e6922883b75fdc0ed923a88730144074873f0dd636dc02580530a9615340cd843901fe4474c204439941e0b9a074c04b00a60af4507800900a2014c074804b057a283c2a5854d034a0b9e7e1877f206d03a60258053057a283c876919d0ec63b5a025c05300a2405c26e848f289e57d427c84030096511439f82e700ae63344ac800701d1012e0288053091e100c27c84dd0f0a513c80b804b05cf011cafa873f0e821bac39983bb12b21c34245824788d603a66b883968097152c2a684dd035a001c074873f0dd606a41dd89590ff2148c0938d7100960b9c039977b048d109e375970b034a202a028c05112120b9668b8078854349d425f8a0e84b73efc12d907e84d318ac258425b82fa3b52028d8c900a104ee6f085fd01d703fc24c842280a3014c02881ab024a5e6429288a1057a04ec40995f50e650146028874081af3f0c6ef903680a3231406b8053057a1c3402880bb0e7e1bac39485d501d60e5c12d8269054261dc21384b3257663f2150d5410b86263c834426995820a8212dc4512e8d) (q (ReplayFast.packedGroup 6 0x1a461bf8691031e33da348c37f193a0ec437081610d210c961928955199e315c6978991927e263a4aad377199a063431d86411a5916d61d19928864b0c94629837327de1b5c4aa8d2a864b0c942da863b0cb266eca15936f184116d66128c3d071616d2192c3a706fe1b7ca918325195e199423f4325864a4d5a348c63b0cb24d5ca5b88970d225a7a4c7c57912e1260e4428bcc8b6b1b7c33285b490970e94425495f8cc6260219bc2d1066d24362bc92c08e07678c0b0979f0e05224e4af8c228c9f193c4c143378dce081c1d48893066d1c2619994288e071c0c442931502c2159c2b286170d3a1c223dac3a50f69184e36383910e062434442861330d9262ece2887126cd262622f933d3341261626f94f09307103436a97e28153033c054468188ce1a024c0d8b11a4a54724bfc86910e64abc3d687eb123125f622c82f68c2b1bdc30a497182c228424b3c4d732992586958875c91431ab4450495fa8622daa4adc201066d252626b8060927f20d499c875c90230ecc08b4097a5b6025a2fad0ed210205e476b44cf888e17d440884ce81df1bf4077493b8736061248ecfb521aa05dc83b4909857236c2476c3a72d424a92471d439320262c246ecdd3211d18c61ea863091b74a640d648c58d7a23123a3c03f0e8d0a1e1418287226d235691891ad079a479a468c633307d134e269920e8417082c1524711a0e23eb40be8ec48a3b466c8fc444f8da21c421a1ceb91f4205f483342218a3a088488c822722d90c9631d957a86330c9418c834286a30d4482e43d587aa46fc1ec917c84ef113c13b8dd4844308bc11048cb8e964d22462cd6906d522f68618f7905de4262455d997269122968bb91f5079a46e2450c6a50d761ae46d0488380e201b4441488797ba14e45f44175925605d486540c588260314a60488392de5c6a229c4531ba921fe224844524e50f5e09c813f1eb50f561eb83d522d521268be8f2d05024522419c53918d1206697f93028e6f1cdc90e448795ee2c14593414b890e052a409c4d708be595a400d1ad234a161c85943bf941e0efa3f0c06b33191e8603a83788f3f2f8429c8bec8b1748b4912858b21b11e264ce89bb2f8227da3c2d8fb16a51dfe637847516311dd632c99208b77116c2dd4765a78e335c29c8cee8e4b01d469b44f1903213c2382d213219e162c90545d18e0a17442c3858924d51c1687a90f90b0a43b2318c77521691746938858b24f516ee2cf86392541153683d8fb902fa3b3a041d6090142020c25844519faa3b9c0c190fe882b37040bc8d6287ff423c773817d1fa90fce7db907902fa3b321dfcdcf13c10de664884b719910d7676c8fc502fa420a1a8c35106ba09fc1418e5286bb200472d435186a205f41ae827f05063bea1aecefd0502415a1a8ceeb1f1a0a0477641ebb34e07aa194c31f21860bf618f8e77314d0b9e80d8ddf1f4d0afe8aa90b2853710ec21f923c84cb011c02684ac848f0eeccc8423b8c8e12dc443421f8dc236620edc1af06aa06a20c7d38b0e0a221498a813ba52e220a074c3331b15035e406883c802b36241d3801480a720b43ef404ba75e2e1a00ac8971291001602580050b4e59742dd8015058a63142d285a7043d005639f8dc500f206e46f44005800a005420a8053002a012cb2e8005082a1b442a6854b0df21c3439f86eb0ce25ccc7f48fdd10fe298415e80d7031e0b9a06bd8c50589014eb3686d109ba152c38780e90c3618840298521095501461f98faa802b0054375804b058a615c028804b1f02001437c8415002a1bac1ae965d0da2023c43f82bd141e13744ac83510a1a0b141cb98c505d2063c06b408fb3121c3a028c0050df2105400a86eb06ba1b4426e8959114a1fe402584030ca20afc7ee873309160d4412340158096597420a873f1a2e1e82002c7410096001414d82e4800b0014025965d002a1c940ed401580960014392804b2cba00148d3808e800b012c0028015077e5be49e58112802b00143a0801500a20d5497993b3078500560028741002a0146cc88630802b0014025965d0e8200547c08264802b0014025965d002a1d042a6854b0a1a0144072939910920b147fb839f0046090ca35994303a610bc09d828f0651014668b800d1315001602580150e82153426e854b09ce001402380e1180620cc11d8051009e5e241cf839d119e249c27d852105f9014602580052df2351c0894005802a1d04025965d00a2013c002837903a60ffc7238d1709f63fa43b08521051e31721bcc54d011a0e6c97a86e506b2502446a95cb31a20de2002c04f2cba137400281d3234e2354435839c800b1534046839b25ea1b941ac88d500090146025965d002a137402887e1009659740d6874105620db41cd83bb1a2e114227cc3b7058911460d48523051e1d9220ac159009500563a08014857f19cc16240158096005420a86eb057d105639e86308537055c42d4159a51e538c9eb85608277149427c997a802b012c00a8f810efe631439e87852cba49d47728a0f082a056462340758ba204ec25e8c66802b012c03a80e1288a005414d80b5318a4e6424799af0e7a105200ac0e12baa5b6400a80c080eb1d0403a43498692330a03ac04b0f0a1dfc228999100e9114602795d9035901d6afa848f289e23b41578451046a28fc03a81ae8f0b1dfc1db839c8eff) (ReplayFast.packedGroup 6 0x2d5460c88e315d5134e32c87230697225c9c493e11835034606a97fe802f01e41d7803b01a219c439a872b2bee52f435099b5002e0d2c1b98c73163a19ec0c6434b99e60dcc5be810119e9005e39a86710e561a84cda8731074252f4afb801706e60584946818d06961f6c3ee93212726259c72540178e6a19c439586a1336a57dc63c818d17122c8cafc801681a303442698d128cf70aec330c24d309a1eac98a92cf1d09134e01d83af09a603441b98b39031a093415d867b192a5f743288a610cc20244c9b467b8c7e09340b0896708b6025433d4619912e4f9a118d985072e4da20b8c45b0c320dec0b840d180760ebc2698491031a196464f8b1d128a25041b983a7049a18fc15d8475111625fc43c95b107ba0f8434380d10462111c0a097fe89a7063434d84e709a61c76328846713ca2984b04881909591b8e1bd96468daf0e3468f46c3adf6165a34dc69b19b51b06c68966300191a6e26986438df21944a3a89e514c20fe4204801b2c1212b4a1f862b24c1134e63c8d2d08ea2c8a1d7c03b00f20ebc2698735297a3134afb8c3f184e30d4cd0883110aa0b1c5ab463791364f9a269c3af09a630946288c330cca1b7c2bf871b112e4e245948c3c89a70ebc6138c3f18aa117c32d949f18690ebe01d807909a60ebc0c68735297a57dc31b86c10c861a6c67b46c18d82339c14880a719a91b065ba8cd10d2e336231bc735297a57dc1b98b710b8f040466043af8e6a52f4afb86f72c6259b4b86861b0c6e0db439883a10b2a00041d786c102c21b0c1a587db0fba171c9c9898f1a0d1b0e126825115891b065c38b2118ee25f469043af994a32bc1d78c608cfb44f466f8cd7162e31b426b8e068c8724fca3145b58cca19f2278c3fb09e2190a269c18d09a6344c66689911a59134e01d865909a632942da867d82c2117c2be867c8b6b2c643bf8373049a18fc44586510ad361c4b1d44d389a615fc9b7889b112e227c3d89389255e1fac4b883a712322c8a269c6df0cb2327c32c8b0306f6093438e83a72b621eac9aa92b11231127e1b983a72a41108613a8cea864b2c2cc588c6284ab5ff4a3241718d1a15a2030c57b253900ee01d825518a500ee12a832500f205c438c803b2bee5f742108d1104ea568c66e8c6b02c20182210cdb70d5e1a841de8ff3017612b46dd92db0a0100ee03c817104aa00ec1b985b50c2100ee12a832502e201e424f83a308420dcc36080010d86070c24f8671007606740ca970b0d421abc28092db095647e43198112807719c437d84b1198a12b485e8dd9007660bc96d95d528f212941ce84d322fe361c57e46d3a1aa3b2c0bc90768d8705c412a832500f2127c1d186c288430dcc5c88ff30da6070c0ce84ad0842364436b839d28ba45ea36bc5e10486618a369c49f1fe60e84361c6c10002165a360cd0d1a4e0ebc6474611974206340808d4c8b6b1b4c676455b8d820af20b8c25502e112968848d52807312b401c81a882e33564695837302c205c2030c3a300c10ec60d79671289105c60b88d1084ab01e4192825507621294b00849f0e32063461580010b69145e13a8c2a894b0ec433884a5077a3fcc1c58c4d01761bc40c68c35183630fc31d8bcd09ae116c4429767262a0924c1982ab2f52056c11a82172fca06c401281c1025912961d8838b031a306c5ab954f111a1ec4c9c8aec87631294bee83b1094a580405297dd0a2e156a2dad9db289a5c922adc37f031a16d41d18b7904a2197415c941b2861145e24f84a58c220dfc0c68bcd110a4c54967851712ce129228bc75d18f1127e33886fb2c0224bca378265016e5d6c1fc840325b6006c3748ff3033a068c2cb95cb09f635c449d43b18ab606321d7c161129105c61d8817084ab0c9424f82551a1e31441bf82d70dce0e8c2da8ceb1a52058426b929f00c21b0c64894751a85095624f8c55093e4ddc192863b04aa145c67d4255875e5f7412a954f110a4b3c3ae8d2c84ab095463d43af875e09545c643af84a20ebc36b894d0dc5127e41688ef18660eac61e838b0af6127a416c63b33791e1636f83ab26ad1a2e36f857b09ae1a2a391c72331f62d42391c6df28561e12371c37f04a20e9436b8d29129e1ed236bc37f09ae0584031834a8d372e2434b8d228d2710642d084d72792254c4c48831014a092442a895b055d19f61b986d719c223b2029c38b00a5185626b86df31c915a634c86930d3618542b44661b13a2e8a0c7c38b031d127e41693b0864b0c9424f8c530cc2331c68689911a4d198633083bd1fe6344466589731a56029c6a646619a2219f43308b8b16e623dc0538b988cc30e94330467d9fe60e843308b8b13222dca330c37304a2332c69584d702c2243224fc49f186a18460c6863b0a2e33da2adc37f128a25043da8b808a2f1d749ed94ee893f127c0c6863b0716309c3208c3e897766841038610893f063431d837f093e19045e68885259e1296a118b22893f0dfc658825589ae0584031875c814f106433086e30b42135c2bc845f131e20c4417880710aa207c252849f11f6222428b851b0cfa12ec2f697870ab6171c3b78255014d1a4690292030a224092192c3250d2230e467d8d1506fe343c4c192cf0eb91a463488cf927de329c3328c3707621b844b087228d231a4467a8c3319460dfc0c746918c761a44617938d183d)))) (q (q (ReplayFast.packedGroup 6 0x2e02115c2c506765aa45c3912722c106d611582a119162f040c68291125206d2150c38b0c8e116caa7888d110a1ffc42a93150b6e60cc2b385470d32136426d8581106e0a8433187af04a6093c3a2804500864e7a150c5471a1108ae1c596a9045606341798bf484573484a148bf0812f0a840658096821f0eb4c76931f10a5012e00b801d00961ce4167945d058a46cc6ac8d2b0af63442025c10f002e0074167822b00961a2c5c0422b8dc2214417b8b22821f1ce400e8017059e2e8c0c6838b045622443f5888d10760b148e980170c7660c42f387d523020e841aa83e1021e2a7a025c3ab00950bde34582f6821f056c0d9810f02f259c40f68eb6864b223444887b10fd64cea167c3b701761efc167874e85ef0bdc3c28b1a85ef0e2c4518bcc80972e1c5be962326461b7c9ab804a859f4a3c11a99cb11b50a26167801705121ce4688833b307a47bc2bd8d2717ee196419b85e285130b3c6ac41b78572081c144939f014a64f20dac65706660b441c182b90752213410385ed0bd6507419687d10f9e094c99087e705120f6c0db81b50ead0bce19982b90752081c1ee87cb28390b3e179838b0dc20c9434582cf075e0bdc5f343afaa1e221494b93e703190cde1d583b723990c965fa838b0d8e0c9437083ab31d233d2192c18d0dbe1b1c1c582f7875663a2179c73907160cec2ed839f23850b3e3638be883172c64be08be2806b2fb43848b84803b005c03c801d07763fcc01a818b059e57dc688945d058a0bcc6938cc7173a15e417ac3a923190bce6958ccb1a9a2cdc5d086f508be18fc17b42cf87763fcc0e987191a5634440c68ccb1a9a2cdc13a84d7000215e420c83871c0e33b464982c7240a58a42fc84a524c90b1e9f284348317007400b818f006a007400b83bb1fe634446068ccb17423534c1e8336806b007403c801707763fcc0c595f707664d3c993836d02b605a416382f3059e32940c68d09128e2c745e6865b0576223401a883b097259149bc8c730d36340a179ccf71fe6063438c80011962348c59182750576336c32d836d05ea00d444684b910aa31e427696291a390b1e00b801d0316063e1cf934e83171bc400e8079002e0eec7f9818b031e24f4262836d02b60b3c1638b7f1946341c58d845f0c920bda167c18d0c760a44320893101262c2a0c7c3bb1fe6063c0c682c7994a117c31d86f11702342458e838b179a1684c89418f87763fcc0c6871916da18ec1c58275179a190464c888d16e2330458587b110764de4b2283250bce519465e418b99ee32c41dd8ff31712348c59182c70f761a7a00ec01d1ab2005c0c58739076e0eac91a418b803a0ebc39c818b199e355c5d286691a2a1bd415c8b3b058a18fc1258dff1311062e9f7818b1706343415c95dc831764fc5998609161900761d78739002e01e433c801d031e062c16e97df30520db46548b1f1a1e056c22f865b179a0aec4428035262a159c24c8f4f032a166a0c5c2dd2fbe056cc14836d031666849c9888f30520db4115cbcd103a2cd20c5c935126e2c3c66480938c92135c15d881d111a221444788910f6220ec98a878d0fd6151cc1986170c1e23c413993790d0e08ac04984472ffe06d40c5813d07c9063e345818f1949007600b8679076e09641d7868d31560e7c3f8815b290a59ac167860717da32a458f845f0c924ad4199801d111a0bcc66b87ff1a0a193c63a93671a1d181ea4282cf0dea135c30999a12726223c39186e70c0d184e26b8bd5161e192437386128e47207456f468d875e063c3458bc72a1e221494b83ab26ca328a33cc3af0d1a344c666857933424e4c4478b390cf22e8a34fc3a90cc65472346c68b031e1a3233cc45f0dea19248c486790d1e20c49e4468d96ce1e14580467b8ffa5332303c88f0d8e5274303869e8cf3462434692e2875f0ebc69545e3971634bc4848d26875f34b41d78679196219eca9e85e28cf332c41c58679112e1d2444d883b0cca063412ad4371646095468e46798cca1f5a1d7c0170e7219e41d7877f0cf7199444292970fad0ebe16e8c5b193a0e2caa786df110a4a5cc7d8b69076e5f7cbed83af07563b4233ccd2d0e7219e43ee83a11032225c3a487230cf62fca391c723103319949b147dd87560cecb5491cc8cf332bc5e486c70cf2639a3d5d393113a1f7a304c38709ae64fc5b9942b075a092c159889b112e227c3d893890fd60f842b1860904e605e4c9047858dc221422f1cb110bc64aa23bfc38b05eb20745e68b2082ef117c19982d10fbe03a444c88970f8e4e242b1868f05ea05dca664723a266225a38ec27519351a6e2f38d788cf724e45fa46438142028cb04801f00ce38aa269c66f05550ebe62d8095160500ee60786c71ab1005e03c803b075e005c03086710e6a1cac35099b501061cd4afb82c50ce21cac35099b5297a313439883a109a63064575895f16a9134e60d8aed0576643a032c2bb012a01921a5c0951dc9018600b8c35002e315401d83af002e190c38e834b00760ebc00b86430e3a1b7c0308c3d2a12134a030c6df0cb21c8c44d87b10cf601841c382bb316261345a98617293d19ee1628c1515c2361c2bd91ac80c31b7c573806115c9190e01d8017075e190c33d834b8cea020c61f857b069630649d68aea869730fc2bd84d706961e1233dc6df187e135c269c57b09a6) (q (ReplayFast.packedGroup 6 0x1b3408484f080bb55f433e998100ba025ccd08579105e381c3e3823f1789025e7008bec80bb2a5c56f8b1f15fe2cac08484b909e1004e03c8017003a024c009809700ba04340ca8197034e0964a4286a90e2e186c1d89682834f0cec162875323ce46b41e983cd23f5043619d81a7021a5eacb5e8aaf0d864c02086c2c502b65f6c20081d880bb01e400b801d0126004c04b816904ea5a240ed81c10b265d740cb92f5021a59ac11588ab00ba232a0edc01d0026024c00b8097067635240d3c3b7290a1aa4bc697db08a62aba086d78d289e0ada04bd519021a06cc6a483370dc20a8404b9216821b5464162833b0ea618c2009c01d00f2005c049810d034e076c148819506b60d540ad81b30e160db419d86e105420f54009875323ce46b4b5499cb046a0abc32a866f0e361bbc44b886b271213442b243d5858a025c8d6429183b65d740ca81b30e1a1c2c158835b06aa056c1b6833b0dc20a84148801305560a9426986552bea5c4c377939710d617e4268875326d6225c9c491e7079a5aa439095110ad50a46afc829083b707040e181b30e1a0db437e81db07aa55d4b9d801f08d61b84096848506020fe41d0801b2e2e1954b1343d58ea637841b191ac83b707040e181db2e76007c0968301076e0f520edc1c103b6045c1d983d483b71d4c6f041a7821a005c04981db076e0f6c0d38421009e106a210c017012604340ed83db034e0edc21092f108a70d8c19444218ea650f20d3c3b707661084b0481a72cfe04b49478ab088430af41b1826887b7005c049810d07b6076a20cc4190afa15ec6514419995e15fc67a43db876e0cec158832883b7005c16283db03b60d5420c841ba602563c1944419802e0d54162899f25e20ca20edc3db058a005c1348ab12c12076a200d5f905220eb41598b211612185458d4291812e095c148881316dd0f6e1b683d587aa06320edd67f03b5028605099a301450f5687882b92242449c04b817686c70b14947881084d342cc83081791d65043603c80170126007413a833b0bb604341aa835b1a9209a40e181c12eba06540c992f506c657d410783b1855e0ebe11a99ca86c7164c115850329620d8cce597972f0a090c98e88aa86c70a942298362862f0c5c2008ebe86c745a472b841a84d301e400b801d012604341aa833b04d20bf6027832884d3176c19d826903073e9c86181831d8109a697a928f065108ae210867d0e3904363868d4907660edc2d9810d0456070c0e0812d2cbe0c04bfc422b876e06dec2782f6821b3524bef83b70766176c19d8275021a07042c99575022e37849a9913c821b190cc1b4097908a15ec2be8b668127005c00e80392eca38546dc81a3198900e603c801d002e00e417e8093059e13cc19b822a81271bf404980392e1a0b3c0db91d3058a043404b819502ce065cb358265198a25e413493d2812f5c340db8097021b0e64b51810c864b2c945fc8c7b0dae337a17ec36d00f2005c00e8039064a0bf4115c1b3059e1b84150822b250d0cb66c38af885fb01e400b801d059e0b1417e832c86a70acc58d432d8dfa024c00681b7810619b40db432580f2005c192801c812f5b1c29f40938126025a192c039059e474c162833b0bb645ba17ec35506760bb217bc1ab2cfe0af2148c65316fd095e8938b868073095c04b86fd0dde00e414896092fb6028ccd295751bb206a403386a92c1d0a4601c82cf04ae025c6a4865f065a0bdc192822b33922adc1c3921684570bdc2bd832480730b3c12b809704565824bed95750072165a115cd490cbe08ac17b832533922adc59f97c116c108ae32f86e106da0b1419d83ad04560a84c7d81b311360a4499080a509362c742bd876d06aa173a179c1990961095e33686fd0126020c16782f30c460bf46a483630dc24a5419b82a10366095cb5e8aae85fb0bcc167836d06a6352437082fd05ee0c942bd878a85fb0b1419d82a103660bf2179c2cf0cda1bf4049808305e63524196836385ee0c942bd8337242d0cb637082c506760cb419b82a103660f540ec857b05660ae458d433787060e1c56d432dad5208acc71838315ad0bce167866d0dfa024c04185a70e1a18d422b8d490dc20bcc17b83250af6135cb194325957a2dfcbe08b4285ef2afc5c397c116890bce370836d059e199c1d698fb11364c8411582a103660a44052849b0b2e0954b3185cf0af62c72150d8fb113e1fac1d6875507c10a460ed83b10342156a12ac2bd06aa5122115d8fb113e1fac1d696a9112a0f748938b20836f55d4b0497db0072167204bc65113ca298496d87d2812719b4328943f25f65824a27401d802e007402583bb059e0b14049945d0bf62e82049c017003a01e402583bb2e4a0b3cb2886db1fe61c6413a822b036e0e2c3388491031a0a44afc8ac7170223d45e68093111a056c3d8983f0492025cc268b62836f09541c5818d179a223499088550cc60ea40db42558922258c1c5818d2bf22cbc684896501262f341d4824b064908ae5c48d230cc60e2c0c68b2319b60ea434f89810f721d4463c874910e609520dac04b003a005c19d81b5307a08ac1cf82cf28ba0b145a5838322c108ae1dd983d067609e4a2e82c5232d06d603c804b003a005cb2886b1077633f40ad86db1fe61c64248838b073e0b3c1b180972a3606d411594ef110a4c545b1845b0a8e) (ReplayFast.packedGroup 6 0x2fac0298be2802b004c1448039002a0e2c34586c517e5005636f8013051200e42c18be5002a06e45fb84d7101a20f49698591088a14f456e8bf733821b7c26b880d0fc611cc5e98911122a0eac6c5833507c20ac406d87bf299e54fc5a5401580ba01d45f18015175501d6049868b00ea2eb2049cbb5093e2fda03ac6df074e11fc9d88605112e1d24b0e405d86e60e2c5da403980260a2401c85710aea062a01cc01309e20a22009c0750026024c9b4970d00724b6402e80750072004c049826f2e1a4da46f18097034e0a2c5f38bc713162eea145d49f3392117c5dc41a7834e2c8a137c38300ea004c049970d26d2018401c8097052204247da96a306c65b1c1cc405780ae168a11fc17d1f9508ae26b88288397155c866415f8b06221c2ab927a82bb0dcc00a40e998f2127c60d4075837208ac074807517da302c5fc8c4b043e2f545e282d3169a2b7c1c383a903961fa43d899bf0122078203ac0e9045601d46878d290ada0574648946d106a4c543c787eb107a0e0c0dc859106f2057c5cf833307520f7a0afcc9107061efc3a782b11f0208d4b898b3507ca672c04a957906623a320aec0e900ea34a4687856d037210846758583268901d61c180e9045606e403a815d170a057c63a863d09860ea450f415f81d201d40dc822b02ba2e1415c83830b060b4419983e50fce1f1c479934519ad05761db815d0f7e1d3c169823518ea2c7c15b99cb098623620aec3b7076633ec3968ca9097a196c22f8591108620fc403938909465a2c052815b035a06c40a4812c80eb0e0c07481b900ea057c0ae8c95043f15b42618d4a82bb06e45c68c7b0c7a130c0ae415f81d206e42c1815f0ada10849a28cee82bf01d41c180e903722e3415c98a307c21fa4592863f057219743d8883b04de5efc34181e5333a347a0aed8a3143d01d6074822b0372160c0ae815f0ada01d43df874f046a4a3c1b1971333964f1445e407580ea49c20afc15f059e1cb20afcc7b098649c20aec0e90456160c16993450a7d03a611581b90b0603a45f2815d17ce2f8c32c813b178e057c5a1953f070e2b520afc7bf05620b4c5dd863d059105762c180e917ca1b7c0ae8bf309ae20343f1815f168e0eb40e58ad882bf03a40ae8bf30b062f940af8bbf040b1eaca36415f82ba03a45f984d704561944340821f179d05762c180e917ca06e432c99c311362274990874d047e0c943ba949f33924b4c2c8815f02ba185c231853b0a7a131c200890111fe2cfc1d682b9040a0a2a200d9c3113a1d3496985390372227c3f583ab08020db41c397ab15a5100687883e0864b670c44d883b0cb206e45a283ad2a7e0ae41b6996b177a5eac252423fb386226c41d865901d208ac11f8c4b33922f04328868117a108fe1db8659075608fc3df82b132d62ef4169c6510d0108fe2c18be5179212f491340e98372160c1c1823f10ae03a211fc4f3070608ac2c1865909e215c432582d30cb208fa169cb7d0c1a5c1a164c4c30a8d08fe15c9706845706e4115823f17da30e467d838309d908fe115823f0b062f9c6198cf510ae0e0c00a423f8456160c32c823f17562f945f183731b12225c164423f8372160c1c1823f186203a209dc4bd0b2220fc41e9389027508fe1c1865904560b4c0c5857102c223b2115c1b90b061004115823f18162edc5e28be517f20dcc2618d89121d08fe200822b03720c94200822b07060e5c20d823e845710046ed81b90b0659b41158bb717c21e7c5f2882b17f108ae0dc853f08ce08ac22944019bb613142798400898b15d4b3684f309890c966f28c51183a0c9426193d48a8f3e942c844ed82c213b229fc1b90e5a108466f8ceb1896326a279c57509e306e41c180e889db0e8c19995ea898b06e436f84c5175a2ea426b8539101a245a262c1b9093e0e9c252d4d517ad10060dc84a5093e2ec42008ba6894b2fcc2008bbc88a737942108c2c84570e0c0dc82d30456237c21088150ada4b3c43e93a9171908ae66f822b162d108646f8539102d106e1c182d308362cd412687c488370e0c9ec423f983a2bfc11f8c7a880315d46d799c287b70f6c62c84c319450f6e25e8c7087ab14e464c43d382b65a2a1d8d271096e659a163d33f058d0e463088c5286ef0e441bb8c52871b15b4b54401d80f2005c00e83bb0e6a5c92192d297262a25b460e427baaea028413d42b7afb655d432142a1a2be4d2c8f7423f85a608ae1268161069a4cc4b5541dbad8e12fa0bbc39f0e6d04362878515204d024e00e801301260db40ed966d047e0a840bb818d0456117cce3810c8457329432c99c918c505de115857d02ed0a86591818d19620aeccd48c79012a12e476e423f9a5a2ce46668d1309ae15e40c68e07192905de115823f02ee2b5211fc665339205dc567422b96122c046b58af28317062c67a41db8026005c04981db047e069c148822b0cca15f4a199393113a4daa115c22b02122f42115c22b05760632148d7e11932117c2be979b112e4e242b184d719a9069e0d38b0a847f2c8c66d8bf5031a0aec084822b9fa20d8c8d841db812634b46668d1319de668441787c7047e303a02ec32500ba32fc5ea8c67161e0e3464d41a7b3822c72086c98b18e5025e6588097031a262c63c4097964a025c3328b2115ea2c6422c894326dd025e5908ad715ea2cac5888b190972))) (q (ReplayFast.packedGroup 6 0x24e01c819b077600ec00998c50dd601d638c809300bb01740bb40398076004c3758ff300721cd4b7080752d8e6324c6c819303320f6c0e5420586e60f2a03ac03900263fcc39a968f318a0864aed86eb0e66189430d803b0df61374368828900ea066494a9349000a07bc5a340758df61bac39986250da20a2426e8e7b0a1100e600986eb0e6618ac7f9833b0076631438c80750e82164c0bb8039032601741cf8366839737840758bd080bb0174ced8bdf1752241c48187b517b500e600986eb0e6618ac7f998c531b214b429780392baa25ac35e836b032a07ba0bbd9db168100e600986eb1fe663141cd805d007101d637580932cfe1d042c98074807700ec1dd819b0676025c39a81772d8e63241cb8383066646ec8df90111f42017c8ec417780760eec0cb819b012e1cd4b70801306761bac37d84dd0da2202c29792b92bb210bc2d3828902ee06d6002818c82ef0e0c1998342812f0cec00998c50dd60e6c1c180932d8e025a0afc3332379025e8148fb1237a35041938769228d024e9b987408077004c375833b0076024c39a8097032659fc0af409780263fccb4796e10dd61ccc31286fb31b2055ca2285612e421adc6eb880b079239ec077886b1cc61e944cc8384812700ec19d80130dd61ccc312862b0c363fccc6286fb0e32640c2c981c3012e064cb3f81990b660dac1b3807504361aa435e930b263238cc2e18a4104ea024c038842f0046027c6f080eb1931024e1658e4903de024c17040978dd6640c2c9833b0e6618a430d8ff3318a1c649b998d90a5a14bcaea896b25fe1af467e8195025607bc13a809396ba2ddc25c8b6480770cec00986eb0e66189437d803b0e6a5a3cb7080970e160a24049819302bf0f6c16440939fe61bacc6c80932e89025eb708013318a5a3caed833b0dd6025c0c9967f07b6265c11d40978dd63fccc6c81570ac21adc049c6eb0e66189437d84dd101614bc6e88157089a375a01dc33b00261bac7f998c50e32640c1bb839b0b2600e4b3f803b00eb13746d185028077676c7ac4039b1b2575428e4035879a6102009c0350072004c01d8205002d00ee0098039012d00d60da8039006a004c01d839b077657dc09782d107be48e201dc1b5006a00e400995f7025e24f402e82d117ce0f7c5f98bb105ae08aa01cc035064a00ec1b9801317660e1c1d8803915a900ee03a8325006a06e401d8be880eb05dc00983250b060b3c03a95fd0e1a1c2c01a80930732138415b82568127160cafe876b110e057c8f0838d17d101d619281b9006a01d40498177864a160c01a876b037205dc5f496a91782087c0c64093859e0c940dc8583006a072cbd5876b2bfa057c04981490336073c073826e8127024c5f443e5a42a144c815407580ea2fa21efcbf30ada2f9a1edc0e300fa073c0a481b087632b6456a8ad118962b5a0e5c5832f56221c0e5423b868608ec1e6871085a30ea45a341b782fa3ec201ac013006a06dc1688097002e4fa435098ce85a3004c0db8097036906de0db832503720cec19990c2836f0c942c181b7006a004c37d876b032e065402b968f1fe60b44167865107b60d6c6c299cb1fda086497c83330762479a1edc39705a10ec60f795ec873366b40cb8ff32d1e015c9a995ff0a0636dc3998219081a18ac1cb816903fe078c46542d1836e35cc19285830ed657f401a8383059e5eacb6382d0859f4f7c19241b7802606dc16783358a82005a167c013012e06de19d838300260c940dc82cf066a13840db43798666603a19ac33321750bde0d6807d05ed0c9600980790e6a06d2167c013059e0eec1cb82cf00261c9c2c1833b006a0e0c37d83252d8e053c0e781171aa2038c07b84f7091d0c96167819b0b0657f419d803527be5eac1c182d1866646fc7d0809302123352167c58306760adc16480e3039e052418042c98666383212bc6fb1bda57fc12b970b0e6606c4314807d09150adeb3f814f1d4206c2148cfab20de05f4761428bb08238341e683f28513053ca40426f8ab222942c291bb22f247da12bc1492c1d08ee7c98ea902fa416a0c5c4810a0500d60098035031601e400b8735040b0eecc6787310d4217fa0d3cc77096e32ba0c5c1b906760ccc0bbc583218657f48f391e10b0a476204bc12f0319024e19d856d2d5246ec288901080eb0cec868838d217500ee19d90f9071a430a01cc3bb059e0b1419d88d50ada5aa48e391690752095a01ac1b5037200d401c803b19f20f6c30f8ca680773cac1d88cb3198e087c6324039836a160c01a803907b61d0493a4039836a543c44286c7006a06e41c1833b05a20ccc3738e0909ae31e401c8cb0806b06d42c1801325260eec1cd81b90b060e0c86783330ed646f200ac7712e5d004e01a801500ea2edc009828918220e2c2c18be517f200ec381407580260a240dc8015006a2fb4608838b17f2302c5e6888511224c543f596ab02b6014c5a683b704b262aa029c2b9309500e62b9823a806b004c1448583070605dc009801500723454a878885259e33ec1c18035187225441268b1e806b005400982890e5a00e468a8d0f059e00d201cc0130512005401c856d1a5900e600982890072004c1cf40398706160c39b401580260a242c1803917ca014c00a807507161a2c5de954f110a4a5c3ef4075978608145fb40538072004c144858317ca) (q (ReplayFast.packedGroup 6 0x844f2821b07f2048c0499135064e4032091c109032238a2046cfe1064e4162038c5830076164c01b80390e721c2c386804900e2004c28685830382070c69c852d0676406c8ec906d1f4e4784020827d10f603c401784452d7e1df4bf993192cf6412cc0f821d2f2245a2038c0390026143412b92711f9a49ec81f80ed10450126009803b00721ce43858037011a164c024819900e212b46ec85292cea048c1cb82e306ae511c69d4123809200ec0cc8071095a004c20f8d91043a124419d80370b26048c0e5d1d920da3e9c8f08f25005e04fc222803f019e5d3a091c03b033201c40cd80370386164c2c1812282cf0ccc5ee41238072176c24880a308e60eac83c92251e6a48b422280a880e30cec01b803900e2378412b8e0c80fb0b2c12b8c0880e300ec009819b033200e439c8d390e1a1c2c01b808d038607042c98583072e0274a6280a3004611ac1b58473090a1aec985844b0902412c98c84130cde01f410e85ad303e0cec038825723b241b48f48f25088e048a038d1ad24e24a1406d95f9099d00de01d80390e72164c00981930a5a01c420f8425032a33141378a610f9a103c215870b232601346c88197038607042c1839702ce0d6c1ac8169005600dcbcb8ff703c500de009852d1cc60874105833b02ee004c28682b70396462c01b9233061e0cb20e5c3cd036b0c8c8064071807600e439c870d0e16064c00994e504de164c2968195032e056c04681c30382160c286839702ce0d6c0b481cb045606d4ce58243046a01c410e817732863bd4c6c86db06760a4c76097f32036478479280c9067d06d601d8013067600e439c85930a5a160c28682a509a606d411d8e63044205dc19d82b72d5209dc2ed42b7afe6406c18b91e100820cfa149d6a90bb619ec165422b845635220e5c04d2e72112c1f5904b2632104c20285f7039508ae009852d091e0a4c115896b00525ddc2ef429386760eac1354277859615f446a426faeba00ea135d1c720660c9c8a7425784ae5aa20f8c7390a025a24bc68530839707c4ba64127982e0e9c02e4111a1b205e476640979dbe05e487a40818ca25f6a01dc0970072004c2cb85492afe15440408aaf057a50f401d93c503061ce4385808d072e0b141ac96a904ae02ec0f5403b8026165c04085492afe00ec15e82cf155d00ee00985970a92020419d957f0075026629094268103004c2cb85492afe00e404c804f030a3e049cc8739058a023404086512c1211ac14981ac8133004c2cb85492afe0264088833b301d044609380130b2e1524abf809907b22ac204cc33b0652068c04c81a1024e0adc1358110800701043c887950efa000c3ac41118026165c2a4957f04ee5a24756850d2fb64c040e5978d0fc20dbc08891172cf63e0c02087791e0e111caf0426b859e0ca20f6c26f04d5049e16482d10676004c2cb85492afe1794c07812703d9095e165857d0bb5049e09381a52b8e12b412b82ca85a30b4419d90c085a30b24167c355072d0b2e1998bd085930cec19442b780721ce213bd965205109be24a84991e81095e3b188b0839713040fe8069004202720bbc1cb02ee49b42219242847709dc2ee8798845735ec10d41cb888a072a10fc21b0432008403480c0820b33fc69d8105005501d69b98074839710fc223924a836b1da498d820e82ef1104224924682471264054409f8fe2500a04bc0390e7d01f62eb867680bb1e84392403980266314375803900fa5cccb28812300ba1cd419d809700ea01e40dc90c32d52027c0d0939d1fde63f410d83272149027e82782c502c22ac45d882b91679025e04f805d802601f409186eb2ca2631438c809700b9048e00986eb00fa59441cb8122813f1cd400986eb00fa5944b9980390df6137436887f9013e06846e8852f202e5a44b4a409f8da2004c26e86eb0df605dcb3f852f03524c943ce80b1016e027cb4a417789ba4d240da818480fb01f40bb80390e6a01e40dc833b218643e45e8856f2d5105de0bb807d0e32676c5ee417780fa004c37586fb09ba025c36881772cfe202c2979325180a2aa47214177812e1b4439a801309ba1bac37d81cb077614143e08509036a05da0e5c0970da2004c37584dd00721ccc115862504ad025e00980390e8215242cb407d8072004c37581cb0e6a01f403a823b043e0eec0d08397155e01fc2998096843f08ec00986eb00fa01d401c821e8477004c375807d00ea0cec01c837880fb072c01c80130dd61bec26e86d1047659fc2979663264a06a403e96948477072c368801309ba00e4375901712b208ec25782578dd61fe437d87330c36374440d871684770cec1bc422b80261bac17b421f86760ccc106c2fd0305072e1cf812282bf11143ad412386760e0c0af40978dd666dc2974075823a046cabf81228077267ca2483cd030500e600986eb00725cccb28819d033600ec03a4093a1e21d7a03ac093002600e4b99819b0dd65944c6280748127004c01c9733033606743759651012e00ee39a803b319214bc3538cc5072e1c5a01dc7350dd61374368852f198a06d438b40398076004c37580390776066c04987350396632429786a7072e083438b41cb81261cd4b7080130072066c0cb83bb00761bac37d84dd0da2202c95c852f085e055c2d394810a1217bc0bb800517e62f3c2b78bfa82ef1b44bd5968921d1) (ReplayFast.packedGroup 6 0x10bc28685491b3612446ec8135000606fcab480dd20e605ca001c135003610fc02a85a50b4e1e5c00187f7243e1332177ce410c5a189471384ab1c5e1254721801b07f23e8c2d285a7031a0c3c17796c307f632f2177c54900021ce2150c5a50b4e384c22a8df929220a82176ce410b4e16942fc8e431c721ab435c852b1c4e143caf742e39c8a169c2d285f91c861acc45096c533ae1ce2170c5a70b4a17e435988a1003638e47218d8f09d65b12168d0632fd10b3e0cc951e859316949d28b2a83fb16942d5830d03f90ade7208e2f0b1236fa152c77706290a861ec8e0a8527004c0e2429186f61982137c0810e2d03766df80dd1b5909763b4904d0425095e9ce97f8848f0e7408982dd2fbe4d1a121c1791d4908fe1ea8ca484771d2c28242319dbe08fc843420b843216e20edc013031506868d5818c82f705ec19183211cf23f6c0bc8fe282f705ec1938ea3214605e482b418b866629520bdcfeb1cfe05e47ef4173ad3a36fa099d7a5042d046e177886280b3016452f40ef800a0002047c17b0da501b67278a6e80bf4bfc217405982c22a7202bd0170315014663f836a807739940b4802a807313f407740138676004a01bc1331ec1004e01b80130a1a00e401d99572d8e01440c98197032a5d74cc881a100ae12443f9405784ae1ea48224051806e0adc01c803b0026655c02881db2e7655d401193e90ca2279436787d880a3004c01b80390076655cb6384bf0076004c01b82b72aea08c412382d0807700dc2cd803980a200dc009803b27d612442868057032666b40ca975d00b200e419240599faa3d44822873b1dcd015e02880572dc25a3c01b801300764fac15b86f900b25b1cc6482e101c65824b9d9575298a1fd4662802125f6049410b82a100723eac81091e500be477a02cc01300760144b47803727d60adc37c966d0da255d4170967f029e09bc08b8025042e0a8401c91ea80a300dc009803b27d6046c02896bd05c608ec03c4051823600dc009803b27d60adcb3697db05c6137437c967f2cc64bd407a994b0a5a14bc0368059084a1ac43568051274e06bcc8b8173005612a4253824304ba18d40f1864d03fd01460d182cf198a113a01dc03b011e064c0098037032e6644bae8195056e0144286833f041606868f78fab20423ca476191df10f6126403b80cf3211023e0098037056e00ec02880572dc25a3c047999105c2038c3fa81250601023e01d8037056e004c028808f31925a3c0cd80710e260e5c12383b705c25cec01082130591023eb36957507fe0c5c1484051ad1e1be4b3f96c7029e1b4408b826f004a023c10b82c8807700dc009803b3322068417e8051009e0bb20d0c037002666440d5967f052500ee08d81a3034200dc009803b318a52f41238397040a0a9201dc03700750bf6b31835682370adc01b801302360a4c1f3824705f9046e01b82b7023600321abcd0b00f10146228825700a10d0e2c291de867f48e401c91cc852700dc149803911b90c967d58ec320421cec7944317ad5201e42b782ca807701e40dc90ff007643220bdc17b3282414a0bdc17b030e3a2a17ec397040a046c48e42f7a19241bc0bc8ec285c7114401c805085a30b448f542e1806e0ffc01c829085a3095c94342b7873e0ada164c2a104ae47aa15bc09f006e486a028c05121910a968178f312386487419382cb229612744b592088527512c86441f183e246d48118327228900562c08015107109f691c922f0b0a48aa13bc5771ce909be2d386ed0511090e10c821b00da379a11dd30129c6342a115cd2d0ade333208dc0a12cda046a105c3ab0bb507c68da832306423fea0e5c4dd1b421404ca8852c8237047408d80672e8106de8a0843d2035064603894f482ff02348364123a37a41b40c08ec0816f513c24589db06d500ee2ed8577059500e6b5485db0ae201e201bc039002600ec01b967f2d8e02dc39f84dd0b2601c40f8852c816f00e439f803b016e0e8401c80372cfe004cb6385930a5a01d437684dd00e2140498c86db06da06cc1cb83630f7e352432f9355113e1fac1f08105abf2063205bc0372cfe004c01d85930a5a01d437696c709ba01c42809319335a06c405d858309ce00e46a483ab2462489483c9033245a02a62229048812714b40268d00806f00e401b873e80fb123c5209609287d01c635086a70a5d012676381b720e900de01b803b00721ce4b4480131a72164c19d80492cf614b40c98199095a01f48de8fa702fe41b2024c037007600e439c9689002634e42c980710bf2024c0b3804904ca4e842158701294614b4b0384ac812700ec19d8037237a3e9c0bf818920da5d74760407186765a2400980712a82024c0b391bd23d25b0caa94093866e0cba038c33b0092059c8de91d91f4e479c0bf8c9920da12640ca8f2480930cecbf982571f9a141c93d40378076164c00980490a5a013401b833b00e2107c6c8821d0126383424896090395024e01d8593002601242968071085600e439c8d390e1a1c2c01b858302ce048c53080ff26fe5ce42fc93cf02ee004c2968425092201341cb8093033a02dc2d9810481270e5c0d8842309f20edcc2080930b6204240548f688247004c01c87391a72059c0388049006e582401d96a909aa00e439c81c30b2606cc00981b1012214b4215836d072e027405184f9076e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a6c52e908c83cb06a42a48583002e05bc368800f0e1e59b4a30855503ca0b840069813038a037c3f08cc5056e0d2c53642b780021ecc23582b685c3160c00b82e11642000459241e5835215242c18017001e07941efca3505c305bc8468161145507960d485490b06005c007966d069629a4533849f14ad06a62a4847f0da2003c389966d28c2152451280a1072a063450089a713c6285450489d1049a16ea050c4491449003e050800f1319028600780a1141103a60f28438814306341ef8549001e028437080e90b2614dc32c82e114021c6c44d8899112e4c8440f92af277a047c0d581a90742029424d89b5076e508c4e843df801e269a074c00f0e6a15245048a25031a28040ad87748143003c030c7351449003e39a85930da215242c1800f0142004c03084a3072a09bcc1482c5089e0762050ca9d001f1cd42a48583001e128c55a85490b261cd420c800f0b06128c050865107be11ac2f284fb090a115cce3818c81432ad42bd85cf0bca02846dc80e90af6672432c8a5d2111003e39a85930da215242c184a502de003c027808104de5f6c9808e1529d60f7cac7846b0ed9003e2c185490b261cd420c84a50aa6155400784090af62ad2007d43b270205bc46b8e15072a186c3288aaf082203d4007846b0ef629ba252c01300c238541ca808130521076162810503b1106639a86d10a92160c20c841d04de2a4c009839500c1107639a85490b06129220cc7350b2615242c1841d0832129654984a3802636e4030441da87a13ec247877b18e5106639a85930a92160c20e801300c238541ca9765076e186c31081a3058a12c40ec86530832474a20ec549152510262e792f528790f7e2a481e12c120f7a03ec07d2cda655c4da85830806655c2ca859b0aaa447c1ef4403803a012a03ec4030982530c26e85490b2e06cc25189b500fa102407180cb2eba58242628483095a004c20e8529070a2d545ac8c4d076a0aec1c388fc883b06c439c8e150781102626085490b2e064403e8409083a119c53081e12bea331425580df038a129439c4191829e0642251d4751656130456294c3158617a403e83f9099a25dc25144cda8ea2cac2608ac529862b0c2f480cb2c122b2c2568417075621d2262c809038a06460a48190898313045d0840316ae19440f08e15136a582400983de89831bfc39c96010dfe1ce426096e9058a28a452780010576165c4da80df124607140a798408983160c00e89b487bf51d423388d30962331497f86270c560f7c52044b38d461ad428244af97261fbc5cb440394a20d142c184030df20784b3686d12f561cd44da8013002e58242a48597110212b41e081c305fe0ddc180440388060dcc1ba89b688072e2420180cb14a20d142c184af002e26d2257c403068a15242cb975d07820ed41ce8d6f1369100e528834508ce298424795f5198a102420184ab094a26d42c180170a921ce42ca44a58b0612940ce85970a92007400089b2894b3fccb99843089470784564449d8a2614448eb4481810a0aa223fc001031911f611b981a81335dac04c846baed6147c2bd8a7288a7074cbe3445194e215e4540444fa24e174a225c6f5031a278c50d82b908b618f442e4449831a269cbe089c088870ae455d444185760a4221ec735277510869c097a5305510361ca97c30819107e438847c881b4b64206441b9d263e04855440d9226559a203c16114b10f9650d89d113e21a5c500410d8d2204341f24405998e0ae45b9440189ba62da04cc51f14e9000e00180988073000c01c428980060a221ffc00329010fee00185fc8157000c05543df800649821edc0032c1d0f560018ef28797000c7c4429f80060a7a1e4c00326490ec6001991e8737000c4ac4399800612ca03dc00300f504560018114871b000c7ee430b80060c2a1c2c003124d0dee001971686f3000cae4430980060c221bbc0032ce90dbe001954486cf000cb064363800658421acc0032add0d5e0018634867f000c35f405183a60b7402843259b6e263218bc6711fe660fc96d86332c8505c60b0817085fb101c0fc42ef84a2092c51542e185c22822176c449166100eeb35803a85c70e2c559400faf4a003a170c57b14010b26338970b1aea069425842b782de0adc621868521090ade63d84b919690a869af89b4840b4b8480f92f6821f199c08741fd848a220a0dfc5830ec900de198803680bf08b402f4185840a265200dc65d003505ce1b8888a81730d6c05c416b8c7a388a06ec6bd1e71017e19892a680ab17040c2401b874a4ca2001c01b00be5abc7218e450006663c00185a50b565a3caec81f900a9006e00d83f91f461acc450800300365abc72182e102d605cc6b0405f80360fe4316861d0b4e16a4b578e43037e03749e1805f05d906fe00185931c89037600d80dd1ac206fc0b9c1730d66228400197af1b5a5b1c00d83f90b4a278c0c08e17061a37ac64241bf9c721acc450801b1b1e13ac634817388f238ba06ec6b31142000c0b582e080ab006c1fc8deb0591000e00182b700f1000e001801b07f23e8c2d385a50d4a17e430e87170d7216a47178e411c86015423c8d612ad235f46ec849901ba37ac47481fd32c503762d28cbc80ab169c2d2830f19061fbc644400380360fe47d182e30b06169c2d48dbf1c5e01541508e430b360bbcce7844d1b66) (ReplayFast.packedGroup 6 0x4c51844cd84f20f1218bc54913f102ce21580b2808f011c18b403b808e00ea028c04700a1095e02382568477011c11d40b7808e02da262c0471b2112de02388c482eb011c0ba44ab808e5fe2252c047219502e602380b888db011c7324339808e0ce222ac0470e01102e023840a8897011c6ba4405808e35c2201c0470fe90d260238d6885eb011c6b342e1808e33fa16bc04712e90a7602393068057011c0154073808e01ca0ddc5f1233d018e29e81bb0b1d014e16b804d00a61d042c1801b0e32676c0318ccb0cae004cc6280170636056cc14836d003618ec5858ca519620aec26b94ef053a22142f385e9262a32f4c1982e128ca3262031c01b1981014e0268053058a0eec00d806307522dc2031d1212315014e026801b184e013400d805305ae018c5b984050691018e026801b00a60b5c2e3806316d10b5e026801b1fe60eec1de8c270cd61ba4665884b16e1014e1c583731851013639a804d1fe60e841dd83bd0cd61ba4058912105ea014c16b87db0fd2224c0dc83e080a72ae40298ae285af544c16b8b4e85eb0dcc1c38ae2809b1cd402680790162309c1648b0a80a70dcc4538052809b004c0e983bb31760e5416e807906ca4c34b3582c50162255cc978b71009a32845838cad0ada0ad417a404d96e20b1458582b5040e3294658856d226d011e2018047009a12b44994403809a011c0f643cb8e7e54ea0f2c16103c90c4e03d8312878f196427a40d781ae16321c8c5eb03190dd632d996c86a715bc9e44239abfe53d4281852b0daa14c20f6c1ed1811075e39a94bc81670d4caa08455274208e4376866d0f7a075cca5814d00e612b4be880b31209075eaa084dd2f32137427286a72a824e84376866d0f7a12aca618c4f0c4225e40eb85cb30f10d4eaa08455274208e4376866d0f7a653ca3785510d96360c03984ab095a313c31080b3120a1da435385ca861f0ccc24b426590ca288a100c2b3134906161a98b7e8163063400d80b127d60994c6282c52e660e8433898cd0dd60dd437d8083061e06144da84032742550410085e70f6e269a0c2c01303a60614b0181971aea0dbc1b1984086fb0ae44da430f81626314afc42f38e6a01e20c2c1d904d21c341e540b1803602c47f983bd297a1cd4000818500f107c680691ad0a2246920c2c2c52bf246948ce8585235902c605880bb077a6474bc290bc816300041ba801b094a1cd403c80b10c4211b42e896e12d1e10c485e82190c0253ccbe88199033a3ffc0e7970b0986053c35086af18e653dc4199805061e0df2058c01b06ea129439a8079000219c437d84b72e161a8417986230e1a193422584b10ba202c40cc968f2c0a073c10c814f03e236ac0c242f3872201e41ab81dd09825b84b4782f32326600ca798fff09860c3c1e344c18ba201e225bc01b06ea129439a8079000219c4b0185d0894b000400d86710e561cc435083a107761c3c31084a5003a100e20189b4894b580c685444baca20eec6e5440393a209442258a0886fb0b1493f925f23520df43294391a5b612aa1bac671125e006c32886fb08ce0d5ca6281e100350b5e03c82c98576129200dc01b0319018e1d182d706ea1d740b0806280370b2400d837f87222214967942306fd0e4631d961486ff269c3ae8b228037100c00d801d1445014e492941500a50c5e0e98d71067d006e33893b3318a0b2418b871930aa1d04ced801b0b9a0e4200dc01b1732653c5bd401ba8620dfc3ed9321003512960dc88ea89470414aee42c98592100e2c18cf085930c5c38c82c91856676c9f5801d13a10b2603c84a3062e1bec49089d108061bac9b982c906dd128e18b801313a1127e2b68c3c876303d41d8449d858a0ca218bd6510d5e1a8433883bb2e4a3fccc6687190e82160c00e849f093a29ac2808505062e4b6c20c84ac893f19c4c66847e893b0eecb9285970e81125e52a80131381018ea57868f00c505ce31f824d06e215a40b940d188f20342038c52d00e21374ca994a4892b062cc1b4367a9ce55cc3758366874f1d049dd41fb8cb20e9c0fd9378890b010ca44446b85fe0cfa22bc5110b0a38720e6c149039910e607d819329cd106607a81952ad510262048f2723b6125c8eb440988123c8424a8f22881312647c543d1893a40621a7c16112ba238434a869d27265e8c30b860f069d0dfe1008207274235321bec5150a1e40f219ac33504410d369f580010b31020611a8080869717a4624432d89ba1b441cd41fb88ea07ea18cc39500250b86c62934f06da44546498c7313c631e4320801d18c50ade39a95f684f70aec57d42218946012a09dc577316a4e4c09d83d111c107ee32c863f06e209340b982bb29b623c41ee868707c208a4223814103f507961bf92dd049a0df41a693931a8905762b8815c834f069c26184bd18b506a688e98f9065a12dc58482b316dd02063b48d96806f06a4368800f0e2607941ca80130e1e59b4a3085530aaa15242c180810d82604c0e282b700d2031cac780df0fc21d840ff97ad044213ec208853123d639a40139381051e3e54b2a9275063200dca064081810209ea15bc1a90da2003c38981e5072a004c387966d28c215542a486c13026071403480df0fc207fc66282b70132000453642b78f6634d457c41e5835215242c18017001e59b4a30816f03ca3e0405187e105f2)) (q (ReplayFast.packedGroup 6 0x210c504898d0ade0d4ca36858d0b221344500853703661bac2978707024a0d020b5c65b02d620ec0fd416b80f220c42cf88c7118618f44c6820910ce0844c6289b5141225ec2b7816a84232804a368a088413196c0fdc7c3134d078609a8a2482c7050c03c89f10142187c504414386da27c422c865b026a289403094991412285437a89a70b3e0aec0a189d1072a125c322824b0f920a8437496a48287176469841358056269a087c9a100562832067c56d13d5028625c89f080c710f41cb402b8c3232e40158a0104ca010c03c99c31136225c3d8883b255e04d40508063119207ec4e9406380f218fc15d86df0aea0f1c26199c311361ec441d8897255e033c25e8143021e196423b8062821f194437c84670c7e0db40f0809104e666fc12489b50cea0d5a031c8ad00f218fc15d86df0aea0f1c26199c311361ec441d8897255e033c25e814308ce135c44e874d2712226440f84c70666111cbd584e525aa4614436856500c6105c078846530fe058c4da8787090a043a067c9c7116607ea050c0430e3202840674135808601e4ce18897255e226c41d87b10c7e0aec36f8575078e130c25e8265131a04d44da82091416277416989ea8413273445d81fa828722d40fd89c8826b1c6413c80cf8e7e107a021c265066619642c18211136a08249e88a090cb20eb436f98fb11364c8424d80cf0f6209c444c881f088e225c087822500860aec2bd84d7026a0f8c9f693c1104e0c9cb3b831d0a3217cc1fe859f10ed04d6ba58143026a4ef2108c21101430a344c6871904a60282146c21104b226341db865914163464c55426589de1f8a015c02b0666179c13289f12a82286a132d3e7113620ec44f87eb112e1d2495788550f620ccc38c85cd322a07ec4e896a50142235c132402b8cb21bcc01589b5058a0eb431b824b0c7e0aec990883b051a4f4424984991bf64b8a015c98d0056084632c847713a100ae19985e70e3200ac50d86dd014228241d59407063500ae1db83b30dda52d4ca18429042200ac0b4805108910cce31f82bb0412252a192c0f11b8d00ee6cf803a85131ba41924253872a60a20c8cab50026289205cc0371b72139c00486d10df261440c897d705125eac3288985336a55cc12980b906b2234c0c8830f0665094e27380091b721b4437c82528513139c0048db90da21be41e9825385121ac412943d3aaea139c0048db930a2263419cc18b1c190646368803709ba34e4a5281912cfe202408b8071038a14b4ca5802503c201a406f8531198a6002199c09923cd094e36897630da20db40c68db9067626340c58a3d057635b455a99b5264e66a403682c51d4d081e0d881ab01be0302004c04f034600246dc801280130024a8c8207077628844da82b9058a36e44d589c506660e04ba1420780125464a8b82c5136a0cec129837d040d094e4df98b9134900260c68395002600241dd8a248013094c1e997df0d620ecc25b839500261b4437c80b10ce60adcaae833b01de1c342828339022e0a24507928f00110f4e1ca80130141094e1ca8013136a0df4162833b040f0ea41879162834736e40098448809f094c6dc804f07a6094c1ca826930522ddc1d68cdb02b6068c4378cd2834727dc1ca88f930522ddc1d68769058a2c4c1598387226245c410381a319ca21249d0857d192d0f4e1e99315107a09a4129839503a6013c66d8ceb081a0eec05880792a2e4c3464b89f7325e15bcaa892d287a709a41298395009e336c675840d077602c403c951707a6325a134c04f1509094e02783f513ed013e0278a1713f2004c1298a8304d211cc20342698c9a1b3c009804f08424c9c162844304d1013e22d804f13f6004c544404f88b61e2419d8167009e133c238404f80264a3cc09811d0306013cc07447188b6094c67187890c9a1b3c26a826980261084cd482692d8e610222dc25311ae338a129c47119de094c03c873527761cd427a440d8e6a54ec1dd840c84a711c46778cdb162a18e415d845b0772101c239849f2f9a094a24fc5ad1fe65b0a22dc2bb16f2197412584070c72167c37a845b2fb265aa238ccdb0c72167c58a84e108b6134c1ca8a8730522de41d586e125450fd60098a84809b11c462984d909b613e41fa849f186a15cc52f804d13a1127e24f8c3287eb13e426c83f508e613f460b85010dd236dc52f4501989a063461a8c271b2a201492c85e7069652c4a3b44fd8162297a27cd8c514bd13661fa807888e31bfc1fa874109b50fd623983f509b2160c4e8801714bd0fd626d87190a2d0fb61f6847107ea140227bd283208e144494544dbabee297a26cd8c509ba152437587e50471107e15d95dc80eb59fc03a425388b6130c20f8688849f62d4b78837482d718f426198bf10d24e2415c865d08b605ac9f08567049e094c26c84db002100f62f4803c89db14e467b440789c231a427689f900262a240b3833b0026101c03c81c90372430a203c735336a1a84203935f09eb110caee440799b605bc203906e89db138463484ed13f113ce0e4880089db074c27683952f1913c63158729261913b6615998509da1cd467744ed80f206e466d873f02c213b402681c902de413a276c4bd333e15bc92944e5933a22e40fd89ca89c331a426a8651185605cc58a44d58ca238544fc8013150d133e15d84ce89a75f0424b44cf933a) (q (ReplayFast.packedGroup 6 0x8841fd86ed0176087c02d40dd806a105414b800f00160374083c5970b361c9c1fd40dd801e00d4c1b800b2a3e039c1e280bb8546016e193813e8063003c01a8415306e00c414b800b0b2e0fec02d859b03160f0c6dc873880b71c9c2cd4031806a0a5c007800b0026069418680e7020e04dc11480b1006a002c14b8013061a041c018800f034a039c078804105fe074c5308583082a088428681210f061df42fa859702a6000c2a48119004e618414d93c12b76016a04dc15307ed00d6007800b01be053c69f401d94ba2a6a007c01d00ee002c01a801d2cfe0c14007885f0651007601a800f0016007411b959a803b003c01a817d003a60dc07383230221020611488e7020d016e06c8e96803b002c06f814f1c0a07140e780130b06074c17f801d00b61aac35a852e80b7053c06f81c51c0a14b4064833f0dda016c05d84a9094e07741ab870d0225016e0a780c9067e1bb429681cb2bd2009c012980d085d00d6005829701be053c1498035001e048c14c8080806b002c14b80df001e08dc0a892eb24de004c1839592801f05f4005815503a6003c06f814f01ba545c1678035008203c40bd82fb060e581497585830b26005c04d850d0a5a04e4090962f0f061df443f8df109ce57a4c0a95932db656440138413043a016c68d97911b1a3b5a091c12304e206048a191f882f70374091800f00ee00d4191826a81bb002c0078155060a01dc05ac0b5036e453a05ac1b720660c9c8e3400f82f6002c0aa8297060a60dc20a817d046a039c18f96df01e60bfc18681d3001e03840a387410e72160c00e80c90735003e38680e1058a0a7cbf480bb016a0a5406e81e3067e0b5c1f68525001e43aa11ac11f035505ee0058155052e0c14c1b951f02f505560aa833b002612520aac155001505f60be9234844f28ac0b08a3482fb002c0068ee50302486c0aa830523d60b3c191904282ab053c06f8292827f090c8524129a1c205e47694107a13205e474f40e79d0205e47f740c98d5e1374184409b9dbe060490940359d020604814400b80160af406f8077013600d40ce83f306460cac7068155017e3a940be8f8e803b004c00e9517002d00d66f082bd01be002c03b809b006a03fa04dcf5d02fa3a0201ac2bd038a055c11884450392160c192401d8026005c1109765003a091a005cf691d12041c04882bd02fa002c06f803507e6026c7f083230656383482c8155017f56444b7409b820e024400582bd00ef037c0cc9340806b0af40ce81288017041c04882bd02fa108c005803501363f8403b82268137066c129407782fa041c04880350ede1e0443d850d00ee0a341184077820e024415e958725d6581470280c8806b041c04882bd0016108c0be8e0d006a5b247f0809b017e1dbc3c0807710f608c428694450b2603262c18334817f041c0488de1084603acb97409b82fa02440838e0d057a002c01a96c91fc2108c0e28157046201dc3b7823480ef05f41939059019200fc0488107005e1e04bb7887b115e02fa01ac091020e383409e82bd031201242118077019200fc0be802f01ce00d4c2080ff0b06070c150813f20b205fc1409573125a14343b7809b0eb208c421d852304b504fe083809102fa062402482a101fe04f421180c9007e00bc11a876f27fe1d64736813f2f2210ec8458fe10462096c29192ec846b02442118227ae5e03ac844413f827a032401f817d0122041c01787810eb239b443d843b017f0b3484540358122041c15e80ff00d2383409e800b084601dc064803f02fa00bc0e48de10026066c0758fe102fe50443b380bf0ede096c73685dd2115002e083809108460af40be83f30016383409f83231fc2052401a81070122073c15e400b8122041c1f9818900920af40be8155044e071400982e90606415400596db20c1002e0aa80c905620a0c005422781220af40aa80c901ce563cc2082e906060a0c82a800b844e099c00582c12c5e171209fc091020e0fcc21182bd1c1a04fc01ac0e7006904fe0838091057a05f470683231fc205241909059027a160c0e28013079a41847fb8235086e097413c831b125a005c3b7850d0a9e20942a2823082530af406f9711038a4bac0a48e0d1fc20c9c191905905e20fca04dc10701220af4beb813f02fa00bc0a482530252604c706802701fe6104116975104a2057c84593fb09ce13ac9e7840f0b7e11cc04d9054859b096c28692ec85430af411682271c1a216482a428d8a224222144d58f038909c67598ecd079a3b02132c44d0abd094eac6806925d5094609f802f088a2872125c6eb26e50926b6f967f09fe0bfc1bb9670805300a417e423989ba08e2112c59700f1084683182cc84130244cad91f883f71ac417f83fe82d7137429785350a9610ba0b1c07903722632050c3bb131900f64f8803d0142058c512938f021d058e513802b135102864c689f1007a02840b189b514461684ce6886908b2196c36c89a682c727c401e80a10c7a0ef4c6286731402288c32d86f1141215e434940a18142286c374866b0baa2632050c9d1014226d41448a1a8143286c374866b1fe60e8415c82510dee116432d863d270a128443487db067a562cc21403d83c2058c4f88459014205ac39a92d92e1a28544fc86c9007a075c50d416b83c2058c4f884590cb6028403c816b142a1b3c326847b1062) (ReplayFast.packedGroup 6 0x71436a802501be1f84109986320bd06260e9846a830f06ec85a4185a97e004cc1484a283030724009817baeca065c6dc417998361b8c57d4177898637ca0afc3bf00f1052e4ee803d140d034e0b08c16805b08bc01680d305da24b20a2d2d903f1050e03c82770455033e2b980ce827f41e4766818123f10476188824508a5046e0c390fe81f307e422940f7850e3c4413f8f1a805300a4a9340ed846e08cc18840d18482242a066c3ab144902e61ce921a815b345c2cd80788153004c0c684972f8228f204cc2e31319020626e839a803b089c15d801c805f00bc1cf80cc80b700bc09f81db23d500be009813f005e062c8f3402f802607242c980a9038a037c06397d72e22100c09f981300b60204cd68099087200ba04cc013302604fcbeb81c92e22100c0e280df0152164c02d8081335a026421c850d015a062c7d391d91d8245a443d87830ee23c9424c82832b6d02b680d900d1d023be481b903b027a08b414181448133004caa681db1f4e47647928ec123c2406c24c972f01da14449618262805f1fb47db9033245a471c91283d7231600bc0768511088a08b4a3d40818026020404c84ad0516045c07b8027086219b4258863306d6076c53191c68133004c04c4081851659fc08b80f9004a64ec02fc2170169016e00981c90b2602a40e280df018e5f5cb888403027e604c02f805b02363834c20813d045a0b2c00981c901fe61042c982310b065f5c2568cc514c2034401f83eb0172020201fc44501ba00fc7379791281a4ffc15c80ac81a308c422280dd007e143411c97391cde4f3c0af80d10285046e00980a9023a02e60e483c301721ce202dc0130922015cb3f811d00b6026202fc0130392164c06f97112fae66b49c094d300be12440f6842d0e725a2444081770786062cbf9826880bf017c7d38ec1031246f202fc013270204f439c96890fc207fc02f817902ee052c08d417788265eac208414b82ee13343a340a98026071406f813f3026052c0bd80a882fb124421781ec82f7004c0e497110b060bcc0ed815482f33acc33f818c82ab004c792916902a61b947f691c7050629420a9c09f237902a600981c90296160c2c997d72e22100c09f8151023a139cb3f81db23ce41b480d91d9015247820a8c0130671052e00997d730265c44a5e860105f206320a2c44509321d1a09ec145027a3f2a08dc5031e923bc479e8f0902363d320a1c4eb1ce504fe009828881030204207413980d211f209bc45119b504a68f2834323dd033604f921a811b033408691bd2426023490c412783da29f2091c123195e15b465141238ae615bc67a4049aaea5f5c1cf809f00920cbc9c0840e82230c6400b410f835a2632055c0a3090602aa059ca0700562682032c0b11319003e21580b30a5900360c6800d001e043ccaf839507bd0036007810f32be0e54cc282bb0019003ecaf8395021e04440078583002e074c387861b2766048c59c998500c9048ecaf8395021e0444cc2812300ca2bb2091d95f021e04441b6847502422c8a088c10f32be0db41ca99850222325463c8c1b024305846d44111b30a09ecaee800f330a09ec087995f072a0adc006c16f23624a3c7c098130019043ecc289e3031a047c007995f02860444a358001021d04460f0818c821f06340e9811f001e52641a682b728d652f405f8a010bf25a9427b400f82220e840e9870f0c46188430d995f072a6614a4c81210786003c4f1818d007a580c03c810f000a342a087c0791402043ca36939311c22892007c3c307820b940cb968f2aea580cb7099cb033a066c30182a9260a048c25f84cb0a62003a091c64b250d048608894bd00f2345c0e4968f29e6066cafb820a823f0b1408c91b0822301e40888d16823326d41be8200822307240e9870f330a0464caf8395023d002e088800a823f5a3cce5923524ea0ed454a81268233074c387861b0e6104460ca81c8819b0444066975482233c4c0698e58820f45448c682811e6d03ae329818481cf047c1e840e184aa2aba06ec00b0845032635380c881ab1aa40fd40c58ae20d3a05fc6fb06cd00e61cc8038817701a40fe40978ca2095a046c1452ea10206233814a80af002c07540358966015a019c6f51311002eb04800a801f1e74296400b8016003c0198013006a413c14b830520da02041118fe107b2418407083270bc24162040c00f006a413c005803300260a5c182906d079e41e201ac0330016003c06f82cf033a00d483c405b8a9201c201acfe1029e0c8c195906d017e4162019c00b12d200d4007800b052e00cc182906d209e0f6483080e1053202f40108e66806b003c005829700660c14836951f011900ce00780330016003cabf84fb20fa3a24840848f08f229ba019d089209e421c2c38224801f002c01a82972332003a018c3ef0189003e01a8031012e003c00582230bea039c22b85ce8063002c01a8415052e0fec0a980310066016c2908264806700d4005800f0446039c0189837006614542e740338bea0a5c3ce8129087e123c0198137008202ec74b85bd01aa31cc1938005027e173c04096b6817704dc020829701b20ab41938783027e0204b724031806a00c405d82970b361c3439c40bb806a105414b800f020e002a02dd0e702f23b52018c035306e00c406e8035001e0694073800b052e160c20a81070b2e)))) (q (q (ReplayFast.packedGroup 6 0xfe4b581ee805b070c10881c10e6a006c2c9803f005a564402481ed08661bac049404980a62dba016c01b062a00b4430852d005d00b68f4901b1e4a4784760802d22d100fe01d831503e617e425791e880770c0ca7f81e2803f006401481c303821cd400d80151fe6164c2d993270436007c0d8803b05ba545c10881130c565314a74812d03de009c4da84351bc2096c11898410a1e03aa01dc029003200542c98735002633f49a98a76803f00a4993801903861cd400d80150b261c64060808706d60b749a9801314d5006601481c10e6a006c00a8019264e00c40d882070046007c043846d022e0bfc1b54031ace259fc3758050803300a439a801b002a3fcc2c98193032a66b4bd781d305ba092c163802f25e20c1c02b803b0b9204742a184e9003206340f68052805f01ac2048ca300a627a2014c015005200c4024802f2cfe06ba017c029005e00fc02480151fe659fcb3196bd25ea4e04125806f086201ac549404980521cd40c7803f002a00bc0148049002626d41d491c6809308344c6403f806200bc00a803f301e043a01fc01500521cd437d8cfd0d521ac41e48596806301240178719006200fcb7498370b2e11fc2a48986807f005401880290e6a1bec38c8013035600fcb388cfd0d521ac435e83db029a1414535403f8052004c2cb8719007d00c600a804900521c6401897332906165c009803f84ea0c5a018c02f0e6a012425a80151fe600a401f801b006100fe04280bd2dd2019c01f40498092165a035c0e720324074287901480935ecc23f403f931a4bd40c1402f867600a600a802f00523fcc01f804900d6015a024c1a1058a263402481d9060a267a024d587260100fe01480151fe600fc01782dd06220c541ad80f52ad63894bd2804900ea19cc59682ae80eb45a492d81a080e7210418a406bac16561ca4a82590ce60a9cbd28139042d015e12c86732c160aaa024c2c5131a06844cf92f122d100fe00a802f005200e401f835b011656f407a81752b0e4c0445f403fa61a0c0c0104039802a0964339982303e607d47f9867325ee085c80f4029802a3fcc01482590ce60814014934f2f6619cc12c8735002a3fcc017801b05ba165c782933f234602bc01c90731f2e578c4674039ac123c1427385530aaa01cc10e8039119e0b4491f82a680734bc404d91d921863b048e791d501b223941f44029805e05a439a801505ba074c1628029035e00e4c668081073664bc09284f12dbe0b8401f88cf2442078a01fc303065100e600a8029035e00bc01acf050b2d00664da81192d4a0062014c02f02d21cd400a8ff300360b740e980c10b2e01ac03480670f3200d4986966b0076114c311992f0052157201ac735003600bc2cb819f02d2030400a96091fe60ba437d95870062143437583fb03060b9a018c2c52e0245a407591e7203614548ea402f85ba005439a955906d6545c162862b04be00bc00d94e9040e06b4b389609048e0af4ac38048805f0054a8b82dd2ab20b144c681a130762ac2012c2dd1d75008616281a122d1005637d83a10776005401087350e4e263401283b906be4e041aa82c5013200bc01895872b224c0407081d900f60c2c14e91ab049602ec0868a9080631bec1898596805f0cec0c591bc804b547c07d956d01c1008600a8597014200541dd83b90e4e1bec38c8275004204545428a4705720b14558402187760ee401c854900020b145278ab1056628ea00ac3bb0e4e1ca439a86fb0b265c44a798025002a0084017818b131a016c033814f0a0602ac706402f87720eecc1a8e3d2e2253ccbeb858306aa4e0421c99ad04965d7421697a51dee07dcb348e690c02400c017809f011900be24b811905d500861dc83bb306a00540128e3d2e2253cc39a8021031605540244021802a0eec012971129e6164c3938021131a016c0a4852f0e32076c01791e680430054b6383bb0e6a1af4b8894f3131a016c0338151073e53141b44015877200941dd971129e61c9c39486fb03a60b7400a836312560c541aa8d9d00422634c208de100ae00c2010d73b2aea0084a80837a805f09d409b4015804a164c2c183bb2fae1c9c1c284df05ba1bec1b7842d0692074c05f83b91c7a1ca438c82c5005e07b400a8031a35629ea017d575101200d2012c3bb2e225f5c2c983b90e4e1c642c18491004a074c16e8385017e00bc26f82c5019600c408280159d663c648d681f1002900c637d836f29e6037c05e95b501120c5412e85032c86042cb8d402f8776074c1c282dd09225c44a7997d707721bec2c1836312560c541aa8d9d019600c401781c502622634c208e0d0462378407f822d01b600fa017c0c7131a610470682311bc203fc116813d007d00961dd971129e60ee439a8025005e604c1878049823245a2012c07507720eec012971129e6164c39487352ab60294a1f839f2f86084c06e81530092059a06ec39f136a270c3d340a58772556c03383bb004a5c44a798735014a5ba4a4a80dd0232270c1cf830f22c101d61dc83bb004a5c44beb85930e521cd49a9807500ce069405e9495010e05920d2c503287e12c4244846f08161b5411d838f073e57ca03ac3b9077600942c985032fae1c9c3948735038a037ca1f84ad198a12c424483eb08de1b54a7b83d5073e0bd2012d7112fae1c9c39486fb00ea053cb6383ff022e) (q (ReplayFast.packedGroup 6 0x4c00a4037806e064403580a9006f0034014c18d0052010c13a801919de1b4401b800900c2004c1ca826f00ad00de0218275003233bc0c68c55006e5eac59c8c95057634b41488060806f063401480430b06013400c80431a5a00dc666836d18aa09d4677818d329e353c32b8101007e32540308043003205c459c40378086160c01b804d8222018201bc45f031a196c2488043003209d4677803700e234e4079814700c20064021827519de34e462a818d0df21d7406a97570fb6353c59c85a132b9010e0c693e70086016402f818d00ce01ac2c18017187e15f4028898b0922013438586f9112e4e24a198407006e52940388d390b2e092403b819b244501ae09a818c80cf00a40c6405f831a014402f804c80870144026818d0086017e02f80288087019c0c68059184e00a402c891f12360144026836d031a160cbee8c1b187e010c62683ab0dba18fc15d8659274623f4397889b113e179c1a583910bda1ffc41d87eb28ee4f441ee83f901b20504aa1974a8087014402c804d031a160c37f8455186a04440214067831a014415d8059009a0064162802900be2d5c1d6932a80bf0e54009802a80a30164026818d15da0e5402889a680b301341b6818d0cb2591c591818d009a0db46d48161026901360c68135009a063432c80290026074cbc687170c36020c02c805700c6017c0bc406386e60e1c576405f9d8e02540908aec80af015c0094059802606345918c7905760e1c23a8095187e3aa4c1482c4809b0634026978d03a601460098028809b0634014818d009a004c02881d100af60a40bd841c80a32bb4613898b1835013632c834502f211d458585b5164500f601e89e2807f5f7403e403b807e0424273803b092d00fe2738079037200ec00981c91ef25a8c0ed90c28077285c6d24039803246c201ac73900321d02018c02d156600c455a882d131900c6014807919e200b60188a3d057600a403c802d14de130c39f91b1251e216c0b190f28063263451e82bb005201e40168a6f02c60e1c04a81c9083603bc2e8402d947a0aec014802d0e7e00c401a815901de5eaa01ad28f10b61302018c2bb0ca200a403c803503a600c438b4035857600a403c8497070245ec018c0ef09e500b651e800d293246c424b8aa527ba07a48954029805a2acc00ac02914de194400a8ab5147a05cc52f8e1509a500a600a8ab527ce226c41d87b1131a18f42398029005a2acc00a8ab50cb228f40368031070e0aec552826d01d261ca018c83b0f6226340188473002a2ad432c8a3d00da0e1c15d937904da61342d7860a806300543fd8ab4805b00a400a97ec805328f415d91b1303202b200ac015131a00a45598a3d25ae2214967802d005f4eec251402d956628f41c98a5f00b209344234029802a263454e8029092e66142518a3d14de10f4220804c805300544c6838324360ba403184a2804f562c05c402181621cfa00fc1052361006e256842503a6149c09283770a52064c0238403089612c431594468033063400ac019002a1cd4ac5801b166e0e8ca11824d0ee618fc15d87db03661ec4139809114460e740ec820915660ef4162401b86fe006600a8735031a00642c18aed2b160aec1ce89d1002e6314162917a8033297c00ac019002a1cd400f802900360084013802d318a662c18f402d803e11fc2cb4027806a631401340218e6a0054014801f00320c3c0d59327003606b4b6c82dd058a0dac01080310c4618ac15e80b729d228040a5857909c500a600a8019003e00a4198818b05ba556424e40298032062c00a801f00320cc4014802d010a00bc01c96e9020a26340b680f5133d00e616e8019066200e4039402f810a0b7442082d0805b19c47f9849d04b200b2014c0151fe600a4a4193cb28e2096433982a700d204ca014c0151fe600a412c8673005b0abc01d97a5165900a600f80150032009e198849c804b03dc083401f802a007c21c802529ce0144ab94025802a007c21c81491fe61cd400d8199004262ac31594e9025a009c21a81ec803f006400a801f061e0b7401483652fa606540124029802a006400f830f03861cd400d8029109e091a014c015003e06c4012835b0ce60abc1d7803a804b005400f80190e6a006c010818d06620b14afc91ed036a612478a4021831a014c4f8401f802a00641988ff30e6a007c9c097d70042606401297111fda086405a402585ba00641988923083200e418a4021802a164c00c99ad0042213cb8595ff33ae059a010cff3004a05f4165401f805e00fc7f997d70316545c089862b0e661bac2198126803300a400c801f2e2253cc010401f803200a401681d3017e00542c987352e22606400f94f31fda5f4c01c8419119d007e4918ff327025f5cb88802529e6007a016c0190052005401694e72ae610e4028c0fd0dd667741b5402d80520cec00c8015005900869938020807f19c446884b0805f4c9c06f80c3017a19c4043983e805b3fccb88980b00bd00967f997332179007e217852d00d6102453940198052006400f8193032a00940098593067629dc39a801b0496140ca58802e804b0054014801f032a00640e182dd042200ec0b48193004a0d6c016403b8ce6083a016c1d30e6a006c7f98593005a092c11d82c7007600ba016ca7703860c04108873500363fcc2c9802d007e14b401794ff03dd) (ReplayFast.packedGroup 6 0x67402886eb007e1ca4010800f001a1944a27848f0916001c2348047080a1374285982d05c10036007801d0016014400a81c9319602c403c819b001a069c095400f803a0054028800b0392632c00f98c50dd65a3c01686f92e1209743b482df029e03240c48452801b007402880150012002c0e498cb0162065c0cd812b01a605fa005c00b001a007c00a801d039202c4c629991006e008c16182068017002c00a801d2d1e672c008400b801a007c0048015003a5a3cce581c9001602c4c8e800f31f2474c2278571003606c49ce8215004a2d5c1da80c4803700741da802a8017006c00e8009002a002a00dc01f003600f4cc88028807b005400e81c9001a06c416180368037005400e81c9001a06c4161801b006f003400f8015003a5b8439f86eb1fe663640b598c88037005400e968f3396632c3d1400d805a006c0064029802a050a00dc015003e00740e4873f318a013400a8009003a072400f873f318a5a3c7f982190dd601e4b70814908061be40e6802d0036064c01480c9031204fa014c009002a5a3cce581c90a9a41741a88029089d00ae00a80090392582406f81952d761532010c0e30079007e0c6802b003e005439f8021001200740e480792d1e672c02984bd233e04140048015003a5a3cce581c90ce60ef47f68ff3325658240ca81cf029e0d72010c009002a00740e480790246014c2b7857316320b24617401f802a00740e4968f33960084afb801e804300ac00a801d2dc257c403c968f33960044325927725020174b368021031a01840df813b047d00ae00a801d039200b405880448043005439f84732cda101c0c6401d802a010400a8079004200749ce816f005a074c37c800d00561c3402180ef0092109c01b4049816200b40e98009002a1be40ef943d02461bacc628379058a12ac0d482be8087005426040298ade0122010c009003a05bc00a8021005201e40588043058a4a3cbc298c50abe015493c870501ea025c00a80588087002400e802103b200740b78029002a01e40c68043318a0412021c0010ba100fe006802c8053002400a873f00c6486a010c2c3005a3b6c03f93012b0e129200ec01d058a00840148673007e039401e403f80420a5c0044029805a074c00480150e7e503c7c0808e804300a400e8021002a0b1401680090df2003415e870d0e7e19cc1c64021803a014400a802d05fe5e1494785d102b20cb42af401d803a46c40348009003a06e4859401d8012008401f9609002a015c5758c450566010c00e8b5680af00b40068009007e582403480570086113c00ec06500390086010806680d30054179873e80cf010c0144021857600241138029007e58240108161089e019602883bd0359014600a8041808a00b2010c02d001a00240dc82bb002a43b425e802115c500fe0208009005a00fc1f3808f060a0bdc1ec806520a605845914041807e0104004801500a20aec62281b9011e0196016800907ce0c34699405180ca00b4004801515d62ba415c81b916ae0f9c0478305050a0ef4578857121fd00fe01f8aed002a010401f82b316ae1cfc00480510579019657382bb187900fe00482bd0082005401f807900ae01442274057901e0022028d8c5077a42da021c8030011010600a816300120074827402d8012004c016403d8df2028c04e865106f500de37c83b0805700249ce8013002a5f6c03f93010f36622476d85d100d2040caf194e32c560a92004c9a7008200f402789cb005627ec00489f5002a01e44fb88b9116e263405898c513ce00dc4da403d807a00ac512403d801228040c68043131a02c401e40458e7e0032015c02b0319010600a8a0900f2063431f813505762894127806513e100de1d28056802300540284009806e0114008801500f2063450489a709ae18fc15d898d016227c41ba845f10d24e24c5a856b02b600240204045802a01e4286862f00ca033a020c3a313a100de0668011941200dc2868011031a005403c8001134e0aec8c58015251e4c5c2c54037807e004400a80790ada48e2008c9a7006e019c26b801500f223849c9946d0dbe15d438f8045131a227c3f58897255e2084020871900562784328871506da383c03585392a6e535496a9185286621b406b81bd01e2185c231846500da10ec1a283b71c2a533c00889b5092e079c10182d503a901ae00a80370e3201e403388e1272651b401589e10ca21c541b686df0aea1c7c4c68897255e01ac0368355034501b630b802b27c6273a035c0370e32005403c806711c24e4ca36802b13c2194438a836d131a1b7c2ba871f112e4abcb2d815b0012273c12693e2808b22a401588c080830114020851a80cf02cc01bca09144a005403c856d006e0fc428682c5023227440c6800100ce269c0d9877280cf00540c38078806f005403c856d07760ee40e48163058a00da030c4ed19b5017e00a818080bb005460b8015034e01740ae815e80b3305c1b8848702ee2bcc25e8af880af09341b886f70cb612f415d93d10c7e21a443992af0f5a64143f594db068e5fec22c845d08c20f8416d82d90e86071a016c02d0319014639f91b0809b0e8c1d48b568087137419686eb002a1be4bd580ef080214bc4408249099100fe00a873e806f046485a402980f2005601b8029001a0054a4c81d70bf25a94187833b23d100560c68029001a))) (q (ReplayFast.packedGroup 4 0x2a9c53d84bb1521000600c9991259a00942c18001000e005c1f289b480030064cc880010b3260d400c99910b06001c00d8017023d006e0038019259a66440128029003628cc15a80388037009400c9991259a001c0148b6d0042009400c9991259a263400d85a105de18ec01c82b5146a00cc517401b989a28e400d8a9914f22a3c2bc81e480532d5c5248a4d1496233452280a71319008601091b0800f001c00c802e800f001c013c00b0945009600c9724803f007caee4007800e0e9a011c007009500860038a52803f001ca2e401d800e1cf200dc0071555005600389c28023001cac5400f80620632006c007073d002e00380348013009c003c02d000e36e40038009002a002c01d804e8017007400d802d000e00241ca8015030a0f14003802d072a002400a801d030a006c0068a8b003600b40038009072a003c0e8800b002a1cfc90d811b1dcd0036003802d072a002400a801d030a5f0c1b0801b05ba1be41b7800d11ae1c5400880f90c36210406880ed0901007600d802d000e00541e5401b805a001c00d86231c29006e003802d072a00249a782c5001e0744005930d077606840ec4011805a001c1ca892b091a08f40a2400f800e00b43288e14801b0054130400b800e017c0044007805a005437c801d03925b8400f800b032e) (q (ReplayFast.packedGroup 3 0x8400181c305ba08445ca82f88007000c01480788007000c00e803100260c6c01340038062004c0e9802f032a007437e82dd006657f4b2e81eb00060014c148024806701e4018802f032e1cfc13e98cb2d1e04a4ce5879280630724017c0790016345a016c3fb06c61662015c18d0032001c0f0400d80160032014c00b025d009639f828f224246c200ac15700b5003600683370029007600e80088043160c262854f00450036006921a80370e241c589a68033002c004400187760064a3480193322006c00392cd004a00042c18017140227bc4e789b50d2e286200dc01b00022a6a00dc00100324b34cc88025149e) (ReplayFast.packedGroup 2 0x2b031a002c0008011003600341b6801f3052003a000d21b0002000c2c1800d03a60bfc00286fb000e003c00b80810dd600b2002c00d0002000c2c18019000a003c01180272c7a571418d4005801e000c2c1995700450006001859b0b2a005400780090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37539 : (runProg 6 (evenMask 217) (s37539,get4 s37539 0) p37539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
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
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h32 h46 h60 h64 h78 h86 h91 h96 h104 h109 h110 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37539 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R (R Z7223 u46 46) u110 110),(R u1 Z4 1)⟩,⟨Z917,(R (R (R Z4873 u60 60) u78 78) u124 124),Z7746,Z917⟩,⟨Z1738,(R (R Z5405 u60 60) u124 124),Z1738,Z1738⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6490 u64 64),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3866,(R (R (R Z7384 u46 46) u104 104) u110 110),(R u65 Z207 65)⟩,⟨Z1135,(R Z5012 u15 15),(R (R Z7847 u64 64) u111 111),Z1135⟩,⟨Z1957,Z5692,Z1957,Z1957⟩,⟨(R Z2880 u64 64),(R (R Z6760 u46 46) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4267,(R Z7488 u64 64),(R u65 Z430 65)⟩,⟨Z1322,(R Z5139 u86 86),Z1322,Z1322⟩,⟨(R Z2183 u110 110),Z5801,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6934,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z660,(R (R Z4737 u15 15) u78 78),(R Z7651 u64 64),Z660⟩,⟨(R u32 Z1511 32),(R (R Z5282 u60 60) u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2426 u15 15),(R Z6098 u64 64),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3425,Z7085,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R Z7247 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R (R Z4900 u78 78) u120 120),(R Z7773 u111 111),(R u4 Z976 4)⟩,⟨Z1797,(R Z5534 u109 109),Z1797,Z1797⟩,⟨(R u117 Z2740 117),(R Z6626 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3930,Z7413,(R (R Z279 u78 78) u86 86)⟩,⟨Z1166,(R (R (R Z5039 u15 15) u60 60) u124 124),Z1166,Z1166⟩,⟨Z2000,Z5720,Z2000,Z2000⟩,⟨(R u121 Z2930 121),(R Z6805 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4412 u60 60) u124 124),(R Z7530 u64 64),(R Z515 u15 15)⟩,⟨(R u27 Z1346 27),(R (R (R Z5168 u86 86) u109 109) u120 120),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2223,(R (R Z5828 u109 109) u120 120),Z2223,Z2223⟩,⟨(R Z3235 u64 64),Z6985,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z743,(R (R (R Z4760 u78 78) u86 86) u109 109),(R Z7676 u104 104),Z743⟩,⟨Z1553,(R (R Z5310 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6238,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3491,Z7118,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3760,(R (R Z7288 u46 46) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4920 u15 15) u86 86),Z7801,(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),(R Z5564 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2758 53),(R (R (R Z6690 u46 46) u110 110) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z330,(R (R Z4033 u78 78) u120 120),(R Z7438 u104 104),Z330⟩,⟨Z1205,(R Z5066 u86 86),Z1205,Z1205⟩,⟨Z2042,(R (R Z5744 u60 60) u124 124),Z2042,Z2042⟩,⟨Z2946,(R (R Z6835 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4609 u60 60) u124 124),(R (R Z7584 u46 46) u110 110),(R u4 Z563 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5198,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2264,(R (R (R Z5857 u60 60) u120 120) u124 124),Z2264,Z2264⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R Z7018 u46 46) u110 110),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z791,(R (R (R Z4796 u60 60) u78 78) u124 124),Z7695,Z791⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5360 u60 60) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2605,(R (R Z6336 u46 46) u110 110),Z2605,Z2605⟩,⟨Z3545,Z7156,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3808,(R (R Z7339 u46 46) u110 110),(R u68 Z165 68)⟩,⟨(R Z1070 u86 86),(R Z4977 u15 15),(R (R (R Z7827 u46 46) u110 110) u111 111),(R Z1070 u86 86)⟩,⟨(R u53 Z1887 53),(R Z5659 u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2818 53),(R (R Z6727 u46 46) u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4177 u60 60) u86 86) u124 124),(R (R Z7464 u46 46) u110 110),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),(R Z5103 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),(R (R Z5771 u60 60) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z6878 u46 46) u110 110) u111 111),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z609,Z4686,Z7633,Z609⟩,⟨Z1487,(R Z5254 u120 120),Z1487,Z1487⟩,⟨(R Z2294 u124 124),(R (R Z6014 u46 46) u110 110),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3372,(R Z7052 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4845 u78 78) u120 120),(R (R Z7723 u46 46) u110 110),(R u65 Z854 65)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5381,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2660,Z6414,Z2660,Z2660⟩,⟨Z3613,(R (R Z7184 u46 46) u110 110),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,Z7230,(R u1 Z12 1)⟩,⟨Z940,(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),(R Z7753 u64 64),Z940⟩,⟨Z1749,(R (R (R Z5412 u60 60) u120 120) u124 124),Z1749,Z1749⟩,⟨(R u53 Z2724 53),(R (R Z6517 u46 46) u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3875,(R (R (R Z7392 u46 46) u110 110) u111 111),(R u65 Z214 65)⟩,⟨Z1150,(R Z5020 u15 15),(R (R (R Z7851 u46 46) u64 64) u110 110),Z1150⟩,⟨(R Z1973 u104 104),(R Z5698 u120 120),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2885 u64 64),(R (R Z6775 u46 46) u110 110),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z459,(R Z4298 u120 120),(R Z7506 u104 104),Z459⟩,⟨Z1329,(R (R Z5144 u86 86) u120 120),Z1329,Z1329⟩,⟨(R Z2187 u110 110),(R (R Z5808 u60 60) u124 124),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3183 u46 46),(R (R Z6955 u46 46) u110 110),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z669,(R (R (R Z4743 u15 15) u78 78) u109 109),Z7655,Z669⟩,⟨(R u32 Z1515 32),(R (R (R Z5289 u60 60) u109 109) u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2463,Z6126,Z2463,Z2463⟩,⟨Z3446,Z7093,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,(R (R Z7253 u46 46) u110 110),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R (R Z4904 u15 15) u86 86),(R Z7785 u104 104),(R u4 Z984 4)⟩,⟨Z1805,Z5540,Z1805,Z1805⟩,⟨(R u117 Z2744 117),(R Z6642 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z3977 u78 78) u86 86),Z7423,(R Z303 u15 15)⟩,⟨Z1178,(R (R (R Z5048 u15 15) u60 60) u124 124),Z1178,Z1178⟩,⟨Z2022,Z5724,Z2022,Z2022⟩,⟨(R u121 Z2934 121),Z6819,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4503 u60 60) u124 124),(R (R Z7562 u46 46) u110 110),(R Z540 u91 91)⟩,⟨(R u27 Z1352 27),(R (R (R Z5175 u60 60) u86 86) u124 124),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2235,(R (R Z5834 u109 109) u120 120),Z2235,Z2235⟩,⟨Z3246,(R Z6991 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4766 u78 78) u86 86),Z7680,(R Z753 u111 111)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z5330,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6266,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3498,Z7126,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3776,Z7295,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,(R Z4928 u15 15),(R (R Z7807 u64 64) u104 104),Z1023⟩,⟨(R u4 Z1838 4),(R (R Z5574 u60 60) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2762 53),(R Z6702 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4043 u78 78),(R Z7443 u64 64),(R u4 Z335 4)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5071 u86 86),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2052,(R Z5749 u120 120),Z2052,Z2052⟩,⟨(R u57 Z2954 57),Z6846,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4637 u60 60) u109 109) u124 124),(R Z7594 u111 111),(R u68 Z577 68)⟩,⟨Z1470,(R (R Z5205 u60 60) u124 124),Z1470,Z1470⟩,⟨Z2269,Z5862,Z2269,Z2269⟩,⟨Z3331,(R (R Z7027 u46 46) u110 110),Z3331,Z3331⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4815 u78 78),(R Z7702 u111 111),(R (R Z807 u78 78) u96 96)⟩,⟨(R u32 Z1608 32),(R Z5365 u109 109),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2610,Z6354,Z2610,Z2610⟩,⟨Z3568,(R (R Z7162 u64 64) u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3827,Z7345,(R u68 Z169 68)⟩,⟨Z1090,(R (R Z4994 u15 15) u109 109),(R Z7832 u64 64),Z1090⟩,⟨(R u117 Z1903 117),(R (R Z5669 u60 60) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2822 53),Z6734,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z384 u104 104),Z4190,Z7472,(R Z384 u104 104)⟩,⟨Z1288,(R Z5108 u86 86),Z1288,Z1288⟩,⟨Z2145,(R (R (R Z5783 u60 60) u120 120) u124 124),Z2145,Z2145⟩,⟨(R u121 Z3036 121),(R Z6883 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z639,Z4706,(R (R Z7639 u46 46) u110 110),Z639⟩,⟨Z1498,(R Z5260 u109 109),Z1498,Z1498⟩,⟨(R Z2320 u46 46),Z6034,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3378,(R (R Z7064 u46 46) u110 110),Z3378,Z3378⟩⟩,⟨⟨Z882,(R Z4850 u78 78),(R (R Z7728 u46 46) u110 110),Z882⟩,⟨(R u1 Z1663 1),(R (R Z5387 u60 60) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,(R (R Z6434 u46 46) u110 110),Z2667,Z2667⟩,⟨Z3617,Z7192,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,Z7238,(R u1 Z18 1)⟩,⟨Z956,(R (R (R Z4886 u60 60) u78 78) u124 124),(R (R Z7758 u64 64) u104 104),Z956⟩,⟨Z1761,Z5417,Z1761,Z1761⟩,⟨(R u53 Z2729 53),Z6534,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z228,Z3879,(R Z7397 u64 64),Z228⟩,⟨Z1155,(R (R Z5025 u15 15) u120 120),Z1155,Z1155⟩,⟨Z1977,(R Z5704 u120 120),Z1977,Z1977⟩,⟨(R u57 Z2918 57),Z6782,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z466,Z4305,Z7512,Z466⟩,⟨Z1336,(R (R Z5149 u86 86) u109 109),Z1336,Z1336⟩,⟨Z2196,(R (R Z5814 u60 60) u124 124),Z2196,Z2196⟩,⟨Z3206,(R Z6968 u111 111),Z3206,Z3206⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4750 u15 15) u78 78),(R Z7659 u64 64),(R Z678 u46 46)⟩,⟨Z1519,(R (R Z5295 u60 60) u124 124),Z1519,Z1519⟩,⟨(R (R Z2478 u46 46) u64 64),Z6170,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3469,Z7107,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,(R Z7259 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4911 u15 15) u86 86),(R (R (R Z7791 u46 46) u110 110) u111 111),(R u4 Z990 4)⟩,⟨Z1815,Z5552,Z1815,Z1815⟩,⟨(R u117 Z2749 117),(R (R Z6662 u104 104) u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z316,(R Z4002 u78 78),(R Z7428 u104 104),Z316⟩,⟨Z1182,(R (R Z5053 u15 15) u120 120),Z1182,Z1182⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R (R Z5729 u60 60) u109 109) u124 124),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 Z2938 121),(R Z6823 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z546,(R (R Z4543 u60 60) u124 124),Z7568,Z546⟩,⟨Z1394,(R Z5186 u86 86),Z1394,Z1394⟩,⟨Z2239,(R (R Z5840 u60 60) u124 124),Z2239,Z2239⟩,⟨(R Z3261 u111 111),(R Z7000 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z757 u111 111),(R Z4777 u78 78),(R (R (R Z7684 u46 46) u64 64) u110 110),(R Z757 u111 111)⟩,⟨(R u27 Z1566 27),(R Z5336 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2581,Z6294,Z2581,Z2581⟩,⟨Z3531,(R (R Z7133 u46 46) u110 110),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3786,Z7305,(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4934 u15 15) u60 60) u124 124),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),(R Z5583 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2787 117),Z6716,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4110 u15 15) u60 60) u124 124),(R Z7450 u111 111),(R u4 Z345 4)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5077 u86 86),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2083,(R Z5753 u109 109),Z2083,Z2083⟩,⟨(R u121 Z2978 121),(R Z6855 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4661 u60 60) u124 124),(R Z7602 u111 111),(R u68 Z586 68)⟩,⟨Z1474,Z5226,Z1474,Z1474⟩,⟨Z2275,Z5868,Z2275,Z2275⟩,⟨Z3339,(R (R Z7035 u64 64) u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4823 u60 60) u78 78) u124 124),(R Z7712 u104 104),(R u1 Z814 1)⟩,⟨(R u32 Z1614 32),(R (R Z5370 u60 60) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2634,(R Z6377 u104 104),Z2634,Z2634⟩,⟨Z3577,(R (R (R Z7169 u46 46) u64 64) u110 110),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3831,Z7353,(R u68 Z173 68)⟩,⟨Z1099,(R Z5002 u15 15),(R (R (R (R Z7837 u46 46) u104 104) u110 110) u111 111),Z1099⟩,⟨(R Z1919 u109 109),(R Z5676 u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2846 117),(R Z6742 u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4238 u120 120),(R Z7477 u104 104),(R u1 Z398 1)⟩,⟨Z1305,(R Z5114 u86 86),Z1305,Z1305⟩,⟨(R Z2161 u46 46),(R Z5789 u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6897 u46 46) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4714 u120 120),Z7643,(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1502 32),(R (R Z5265 u60 60) u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2404,Z6058,Z2404,Z2404⟩,⟨Z3386,Z7070,Z3386,Z3386⟩⟩,⟨⟨Z894,(R (R (R Z4856 u60 60) u78 78) u124 124),(R Z7732 u64 64),Z894⟩,⟨(R u65 Z1698 65),(R Z5392 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2679,Z6458,Z2679,Z2679⟩,⟨Z3635,Z7200,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,Z7243,(R u65 Z23 65)⟩,⟨(R Z968 u91 91),(R (R Z4894 u78 78) u120 120),(R (R Z7764 u46 46) u110 110),(R Z968 u91 91)⟩,⟨Z1782,(R Z5528 u120 120),Z1782,Z1782⟩,⟨(R u53 Z2736 53),Z6562,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z250,Z3883,(R (R Z7407 u46 46) u110 110),Z250⟩,⟨Z1161,(R (R Z5031 u15 15) u109 109),Z1161,Z1161⟩,⟨Z1986,(R (R Z5714 u60 60) u124 124),Z1986,Z1986⟩,⟨(R u57 Z2926 57),Z6791,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4406 u120 120),Z7520,(R Z488 u78 78)⟩,⟨Z1340,(R (R Z5157 u86 86) u109 109),Z1340,Z1340⟩,⟨Z2212,(R (R (R Z5820 u60 60) u109 109) u124 124),Z2212,Z2212⟩,⟨Z3211,(R (R Z6978 u46 46) u110 110),Z3211,Z3211⟩⟩,⟨⟨Z736,(R (R Z4756 u78 78) u86 86),(R Z7666 u64 64),Z736⟩,⟨(R (R Z1548 u86 86) u96 96),Z5305,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6214,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3475,(R Z7112 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3754,(R (R Z7282 u64 64) u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4916 u15 15) u86 86),(R (R Z7795 u64 64) u111 111),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),Z5558,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2754 53),(R (R Z6674 u46 46) u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z323,(R Z4011 u78 78),(R Z7433 u64 64),Z323⟩,⟨(R u32 Z1191 32),(R Z5062 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2033,(R (R Z5735 u60 60) u124 124),Z2033,Z2033⟩,⟨(R u121 Z2942 121),Z6829,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4566,Z7576,(R u4 Z555 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5191 u60 60) u86 86) u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2243,(R (R Z5850 u60 60) u124 124),Z2243,Z2243⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7009,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u32 Z774 32),(R Z4785 u78 78),(R Z7691 u104 104),(R u32 Z774 32)⟩,⟨Z1594,Z5352,Z1594,Z1594⟩,⟨Z2598,Z6314,Z2598,Z2598⟩,⟨Z3538,(R Z7142 u111 111),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3799,(R (R Z7328 u46 46) u110 110),(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),(R Z4969 u15 15),(R (R Z7820 u104 104) u111 111),(R u117 Z1064 117)⟩,⟨(R u53 Z1874 53),Z5654,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2808 53),Z6721,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4134 u86 86),(R (R Z7457 u46 46) u110 110),(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),(R (R Z5084 u86 86) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2100 57),(R Z5763 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2982 121),(R (R Z6871 u104 104) u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4670,(R (R Z7622 u64 64) u104 104),(R u68 Z592 68)⟩,⟨Z1479,Z5234,Z1479,Z1479⟩,⟨Z2290,(R (R Z5872 u60 60) u124 124),Z2290,Z2290⟩,⟨Z3353,Z7042,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),(R Z4839 u78 78),(R (R (R Z7719 u46 46) u104 104) u110 110),(R u65 Z843 65)⟩,⟨(R u32 Z1623 32),Z5376,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2646,Z6394,Z2646,Z2646⟩,⟨Z3593,Z7173,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3837,(R (R Z7366 u46 46) u110 110),(R u1 Z180 1)⟩,⟨Z1129,(R Z5007 u15 15),(R (R Z7842 u64 64) u104 104),Z1129⟩,⟨Z1937,(R (R (R Z5684 u60 60) u109 109) u124 124),Z1937,Z1937⟩,⟨Z2865,Z6751,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z422 65),Z4246,(R (R (R Z7483 u46 46) u110 110) u111 111),(R u65 Z422 65)⟩,⟨Z1316,(R (R Z5134 u86 86) u120 120),Z1316,Z1316⟩,⟨Z2176,(R Z5794 u109 109),Z2176,Z2176⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6913 u46 46) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z654,(R (R Z4726 u60 60) u124 124),Z7647,Z654⟩,⟨Z1507,(R (R Z5274 u60 60) u124 124),Z1507,Z1507⟩,⟨Z2412,(R Z6078 u104 104),Z2412,Z2412⟩,⟨Z3417,(R (R Z7078 u46 46) u110 110),Z3417,Z3417⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z4865 u60 60) u78 78) u124 124),(R (R Z7737 u46 46) u110 110),(R Z913 u86 86)⟩,⟨Z1712,(R Z5396 u109 109),Z1712,Z1712⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z6478 u46 46) u110 110),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3651,(R Z7209 u104 104),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3679,Z7227,(R u1 Z5 1)⟩,⟨(R u27 Z922 27),(R Z4875 u78 78),Z7749,(R u27 Z922 27)⟩,⟨Z1743,Z5407,Z1743,Z1743⟩,⟨(R (R Z2718 u120 120) u124 124),Z6494,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3868,(R (R Z7385 u104 104) u111 111),(R u65 Z208 65)⟩,⟨Z1137,(R Z5015 u15 15),(R Z7848 u64 64),Z1137⟩,⟨Z1969,(R Z5694 u120 120),Z1969,Z1969⟩,⟨(R Z2881 u64 64),Z6764,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4273,(R Z7495 u104 104),(R u65 Z431 65)⟩,⟨Z1325,(R (R Z5140 u86 86) u109 109),Z1325,Z1325⟩,⟨(R Z2184 u110 110),(R (R Z5804 u60 60) u124 124),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3180 u64 64),Z6939,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z663,(R (R Z4739 u15 15) u78 78),Z7652,Z663⟩,⟨(R u32 Z1512 32),Z5283,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2454,Z6106,Z2454,Z2454⟩,⟨Z3427,Z7087,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,Z7248,(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R (R (R Z4901 u60 60) u78 78) u124 124),(R Z7779 u111 111),(R u4 Z978 4)⟩,⟨Z1799,Z5535,Z1799,Z1799⟩,⟨(R u117 Z2741 117),(R Z6630 u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3954,Z7414,(R (R Z280 u78 78) u86 86)⟩,⟨Z1172,(R Z5041 u15 15),Z1172,Z1172⟩,⟨Z2001,(R Z5721 u120 120),Z2001,Z2001⟩,⟨(R u121 Z2931 121),Z6809,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z523,Z4414,(R Z7533 u104 104),Z523⟩,⟨(R u27 Z1347 27),(R (R (R (R Z5169 u60 60) u86 86) u109 109) u124 124),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2224,(R (R (R Z5829 u60 60) u109 109) u124 124),Z2224,Z2224⟩,⟨Z3237,(R Z6986 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z745,(R (R Z4763 u78 78) u86 86),(R (R Z7677 u64 64) u104 104),Z745⟩,⟨(R u32 (R u27 Z1554 27) 32),(R (R Z5311 u60 60) u124 124),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6242,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3493,Z7119,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3761,(R (R (R Z7289 u46 46) u64 64) u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4925 u15 15),(R Z7803 u104 104),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),(R Z5565 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2759 53),(R (R Z6694 u46 46) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z332,(R (R (R Z4037 u60 60) u78 78) u124 124),(R (R Z7440 u46 46) u110 110),Z332⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5068 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2044,Z5745,Z2044,Z2044⟩,⟨(R u57 Z2951 57),(R Z6838 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4610 u60 60) u124 124),Z7586,(R u4 Z564 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5199,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2265 u60 60),(R Z5859 u120 120),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3317,(R Z7021 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z793,(R Z4797 u78 78),(R Z7696 u64 64),Z793⟩,⟨(R (R Z1602 u91 91) u96 96),Z5361,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2607,Z6342,Z2607,Z2607⟩,⟨Z3547,(R (R (R Z7159 u46 46) u104 104) u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3809,Z7341,(R u68 Z166 68)⟩,⟨Z1082,(R Z4978 u15 15),(R (R (R Z7829 u46 46) u64 64) u110 110),Z1082⟩,⟨(R u53 Z1888 53),(R (R Z5660 u60 60) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2819 53),(R Z6728 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4178 u60 60) u86 86) u124 124),Z7466,(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R Z5104 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),(R (R Z5776 u60 60) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),(R (R Z6879 u46 46) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4697 u60 60) u124 124),Z7634,(R Z620 u15 15)⟩,⟨Z1495,(R (R Z5255 u60 60) u124 124),Z1495,Z1495⟩,⟨(R Z2316 u46 46),(R (R Z6016 u46 46) u110 110),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3373,Z7053,Z3373,Z3373⟩⟩,⟨⟨Z859,(R (R (R Z4846 u60 60) u78 78) u124 124),(R Z7724 u111 111),Z859⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5382 u109 109),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2661,Z6422,Z2661,Z2661⟩,⟨Z3614,Z7189,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,(R Z7232 u104 104),(R u1 Z13 1)⟩,⟨Z944,(R (R Z4881 u78 78) u109 109),(R (R (R Z7755 u46 46) u104 104) u110 110),Z944⟩,⟨Z1752,(R Z5414 u120 120),Z1752,Z1752⟩,⟨(R u53 Z2725 53),(R (R Z6518 u46 46) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3876,(R (R Z7393 u46 46) u110 110),(R u65 Z218 65)⟩,⟨Z1151,(R (R Z5021 u15 15) u109 109),(R (R Z7852 u64 64) u111 111),Z1151⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z5699 u60 60) u124 124),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z2914 57),(R Z6778 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z461,(R (R Z4301 u60 60) u124 124),(R (R Z7508 u46 46) u110 110),Z461⟩,⟨Z1330,(R (R (R Z5145 u60 60) u86 86) u124 124),Z1330,Z1330⟩,⟨(R Z2188 u110 110),(R (R (R Z5811 u60 60) u120 120) u124 124),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3197,Z6964,Z3197,Z3197⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4744 u15 15) u78 78),(R (R Z7656 u46 46) u110 110),(R Z675 u46 46)⟩,⟨(R u32 Z1516 32),(R Z5290 u109 109),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2472,Z6142,Z2472,Z2472⟩,⟨Z3451,Z7095,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R Z7254 u111 111),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R (R Z4907 u15 15) u86 86),(R (R Z7786 u64 64) u104 104),(R u4 Z986 4)⟩,⟨Z1808,(R (R Z5548 u60 60) u124 124),Z1808,Z1808⟩,⟨(R u117 Z2745 117),Z6646,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z304,(R (R Z3978 u78 78) u86 86),Z7424,Z304⟩,⟨Z1179,(R Z5049 u15 15),Z1179,Z1179⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5725 u109 109),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 Z2935 121),Z6820,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z541,Z4506,(R (R (R Z7563 u46 46) u64 64) u110 110),Z541⟩,⟨(R u27 Z1358 27),(R (R (R Z5180 u60 60) u86 86) u124 124),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2236 u111 111),(R (R (R Z5835 u60 60) u109 109) u124 124),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3258 u111 111),(R (R Z6997 u46 46) u110 110),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4767 u78 78) u86 86),(R Z7681 u64 64),(R Z754 u111 111)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z5331,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6270 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3527,(R Z7127 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3778,Z7297,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4929 u15 15) u109 109),Z7810,(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),Z5576,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2763 53),(R (R Z6706 u64 64) u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4046 u78 78),(R Z7447 u104 104),(R u4 Z339 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5072 u86 86),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2053,(R (R Z5750 u60 60) u124 124),Z2053,Z2053⟩,⟨(R u57 Z2955 57),(R Z6847 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4638 u60 60) u109 109) u124 124),(R Z7596 u64 64),(R u68 Z580 68)⟩,⟨Z1471,Z5206,Z1471,Z1471⟩,⟨Z2270,(R (R (R Z5863 u60 60) u120 120) u124 124),Z2270,Z2270⟩,⟨Z3333,(R (R (R Z7031 u46 46) u110 110) u111 111),Z3333,Z3333⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4816 u78 78),Z7703,(R (R Z808 u78 78) u96 96)⟩,⟨(R u32 Z1609 32),Z5366,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2611,Z6358,Z2611,Z2611⟩,⟨Z3572,(R (R Z7163 u46 46) u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3828,(R Z7347 u104 104),(R u68 Z170 68)⟩,⟨Z1093,(R Z4995 u15 15),(R (R (R Z7833 u46 46) u104 104) u110 110),Z1093⟩,⟨(R u117 Z1907 117),Z5670,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2843 117),Z6736,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z387,Z4198,(R Z7473 u64 64),Z387⟩,⟨Z1299,(R (R Z5111 u86 86) u120 120),Z1299,Z1299⟩,⟨Z2151,(R Z5785 u120 120),Z2151,Z2151⟩,⟨(R u121 Z3037 121),Z6888,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4708,(R Z7640 u111 111),(R Z646 u78 78)⟩,⟨Z1499,Z5261,Z1499,Z1499⟩,⟨Z2321,Z6038,Z2321,Z2321⟩,⟨Z3382,Z7066,Z3382,Z3382⟩⟩,⟨⟨Z885,(R (R Z4851 u78 78) u109 109),(R (R (R Z7729 u46 46) u64 64) u110 110),Z885⟩,⟨(R u65 Z1689 65),Z5388,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2672,Z6442,Z2672,Z2672⟩,⟨Z3619,Z7193,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,Z7240,(R u65 Z20 65)⟩,⟨(R Z964 u91 91),(R Z4888 u78 78),(R (R Z7759 u46 46) u110 110),(R Z964 u91 91)⟩,⟨Z1762,Z5521,Z1762,Z1762⟩,⟨(R u53 Z2731 53),Z6538,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z242,Z3880,Z7400,Z242⟩,⟨Z1157,(R (R (R Z5026 u15 15) u60 60) u124 124),Z1157,Z1157⟩,⟨Z1981,(R (R Z5705 u60 60) u124 124),Z1981,Z1981⟩,⟨(R u57 Z2920 57),Z6783,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z476,Z4306,Z7514,Z476⟩,⟨Z1337,(R (R Z5153 u86 86) u120 120),Z1337,Z1337⟩,⟨Z2198,(R (R Z5815 u60 60) u124 124),Z2198,Z2198⟩,⟨(R Z3207 u110 110),Z6972,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z732,(R (R Z4751 u78 78) u86 86),(R Z7661 u104 104),Z732⟩,⟨Z1520,(R (R Z5300 u60 60) u124 124),Z1520,Z1520⟩,⟨Z2499,Z6186,Z2499,Z2499⟩,⟨Z3470,Z7108,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,(R (R Z7261 u46 46) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4912 u15 15) u86 86),(R (R Z7792 u46 46) u110 110),(R u68 Z999 68)⟩,⟨Z1816,(R Z5555 u120 120),Z1816,Z1816⟩,⟨(R u117 Z2751 117),(R Z6666 u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z317,(R Z4003 u78 78),(R (R Z7430 u46 46) u110 110),Z317⟩,⟨(R u32 Z1184 32),(R (R (R Z5054 u15 15) u60 60) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5730 u109 109),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 Z2939 121),(R (R Z6825 u46 46) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4544 u60 60) u124 124),Z7569,(R u4 Z548 4)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R (R (R (R Z5187 u60 60) u86 86) u120 120) u124 124),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R Z2240 u111 111),(R (R Z5844 u60 60) u124 124),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3263 u111 111),Z7001,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z758,(R (R Z4780 u78 78) u120 120),(R (R Z7686 u64 64) u111 111),Z758⟩,⟨Z1568,(R (R Z5337 u60 60) u124 124),Z1568,Z1568⟩,⟨Z2582,Z6302,Z2582,Z2582⟩,⟨Z3533,Z7135,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3787,(R Z7306 u64 64),(R u4 Z157 4)⟩,⟨(R u53 Z1039 53),(R Z4935 u15 15),(R (R Z7816 u64 64) u111 111),(R u53 Z1039 53)⟩,⟨(R u68 Z1860 68),(R (R Z5584 u60 60) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6718,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4114 u15 15),Z7451,(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R Z5078 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),(R Z5757 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2979 121),(R (R Z6859 u46 46) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4662 u60 60) u124 124),(R (R Z7608 u46 46) u110 110),(R u68 Z587 68)⟩,⟨Z1475,(R Z5227 u109 109),Z1475,Z1475⟩,⟨Z2279,(R (R (R Z5869 u60 60) u120 120) u124 124),Z2279,Z2279⟩,⟨Z3341,(R Z7036 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z817 1),(R Z4824 u78 78),Z7713,(R u1 Z817 1)⟩,⟨(R u32 Z1617 32),Z5371,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2635,(R Z6378 u104 104),Z2635,Z2635⟩,⟨Z3579,(R Z7170 u111 111),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3832,(R Z7356 u104 104),(R u68 Z174 68)⟩,⟨Z1100,(R Z5003 u15 15),(R (R (R Z7838 u46 46) u104 104) u110 110),Z1100⟩,⟨Z1924,(R (R Z5677 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u117 Z2847 117),(R (R Z6744 u46 46) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4242 u60 60) u124 124),(R (R Z7478 u64 64) u104 104),(R u65 Z415 65)⟩,⟨Z1310,(R Z5127 u86 86),Z1310,Z1310⟩,⟨Z2164,(R Z5791 u109 109),Z2164,Z2164⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6899,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4721 u60 60) u124 124),Z7644,(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1503 32),Z5266,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2406,Z6066,Z2406,Z2406⟩,⟨Z3390,Z7071,Z3390,Z3390⟩⟩,⟨⟨Z899,(R Z4858 u78 78),Z7734,Z899⟩,⟨(R u65 Z1700 65),(R (R Z5393 u109 109) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2690 u60 60),Z6466,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3641,(R Z7201 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R (R Z7244 u46 46) u110 110),(R u65 Z24 65)⟩,⟨(R Z969 u91 91),(R (R (R Z4895 u60 60) u78 78) u124 124),(R (R (R Z7765 u46 46) u64 64) u110 110),(R Z969 u91 91)⟩,⟨Z1787,(R (R Z5529 u60 60) u124 124),Z1787,Z1787⟩,⟨(R u117 Z2737 117),(R (R Z6586 u46 46) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z251,Z3884,Z7409,Z251⟩,⟨Z1163,(R (R (R Z5032 u15 15) u109 109) u120 120),Z1163,Z1163⟩,⟨Z1990,Z5716,Z1990,Z1990⟩,⟨(R u57 Z2927 57),(R Z6792 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4409 u60 60) u124 124),(R Z7521 u64 64),(R Z491 u78 78)⟩,⟨(R u27 Z1342 27),(R (R Z5161 u86 86) u120 120),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2215,(R Z5822 u109 109),Z2215,Z2215⟩,⟨(R Z3232 u64 64),(R Z6979 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z737,(R (R Z4757 u78 78) u86 86),(R Z7667 u104 104),Z737⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5307 u60 60) u120 120) u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u111 111),(R (R Z6218 u46 46) u110 110),(R (R (R Z2504 u104 104) u110 110) u111 111),(R (R (R Z2504 u104 104) u110 110) u111 111)⟩,⟨Z3479,(R (R Z7114 u46 46) u110 110),Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3756,(R (R Z7283 u46 46) u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4917 u15 15) u86 86) u120 120),(R Z7797 u104 104),(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),(R Z5559 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2755 53),(R Z6678 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z327,(R (R Z4019 u78 78) u109 109),Z7434,Z327⟩,⟨(R u32 Z1197 32),(R Z5063 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2036,Z5737,Z2036,Z2036⟩,⟨(R u121 Z2943 121),Z6830,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4574 u120 120),Z7578,(R u4 Z557 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5192 u86 86),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2247,(R (R Z5851 u60 60) u124 124),Z2247,Z2247⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7010 u104 104),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u32 Z777 32),(R Z4789 u78 78),Z7692,(R u32 Z777 32)⟩,⟨Z1595,Z5354,Z1595,Z1595⟩,⟨Z2599,Z6318,Z2599,Z2599⟩,⟨Z3539,(R (R Z7148 u46 46) u110 110),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3801,Z7333,(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),(R Z4972 u15 15),(R Z7821 u104 104),(R u117 Z1065 117)⟩,⟨(R u53 Z1879 53),(R Z5655 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2809 53),Z6722,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4150 u86 86),(R Z7458 u111 111),(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),(R (R (R Z5085 u60 60) u86 86) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2102 57),(R (R (R Z5765 u60 60) u109 109) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2999,(R Z6872 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z599,(R Z4678 u120 120),(R (R Z7628 u46 46) u110 110),Z599⟩,⟨Z1481,Z5247,Z1481,Z1481⟩,⟨(R Z2291 u124 124),Z5970,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3355,Z7044,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),(R Z4840 u78 78),(R (R Z7720 u104 104) u111 111),(R u65 Z845 65)⟩,⟨(R u32 Z1627 32),(R Z5378 u120 120),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2648,(R Z6398 u64 64),Z2648,Z2648⟩,⟨Z3594,Z7175,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3840,(R Z7367 u111 111),(R u1 Z186 1)⟩,⟨Z1130,(R (R Z5008 u15 15) u120 120),(R (R (R Z7843 u46 46) u110 110) u111 111),Z1130⟩,⟨(R Z1945 u46 46),(R Z5686 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2869,Z6752,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z424 65),Z4250,(R (R Z7484 u46 46) u110 110),(R u65 Z424 65)⟩,⟨Z1317,(R (R (R Z5135 u60 60) u86 86) u124 124),Z1317,Z1317⟩,⟨Z2177,(R Z5795 u109 109),Z2177,Z2177⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6919,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z655,(R (R Z4727 u60 60) u124 124),(R (R Z7648 u46 46) u110 110),Z655⟩,⟨Z1508,Z5275,Z1508,Z1508⟩,⟨Z2413,Z6082,Z2413,Z2413⟩,⟨Z3418,Z7080,Z3418,Z3418⟩⟩,⟨⟨Z914,(R Z4867 u78 78),(R Z7738 u111 111),Z914⟩,⟨Z1729,(R Z5399 u120 120),Z1729,Z1729⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6481 u111 111),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3671,Z7217,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,Z7228,(R u1 Z8 1)⟩,⟨(R u27 Z928 27),(R (R Z4876 u78 78) u109 109),(R Z7751 u111 111),(R u27 Z928 27)⟩,⟨Z1744,(R (R Z5409 u60 60) u124 124),Z1744,Z1744⟩,⟨(R u53 Z2721 53),Z6498,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3873,(R (R Z7387 u64 64) u104 104),(R u65 Z212 65)⟩,⟨Z1143,(R (R Z5017 u15 15) u120 120),(R (R (R Z7849 u46 46) u110 110) u111 111),Z1143⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z5695 u60 60) u124 124),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2882,Z6769,Z2882,Z2882⟩⟩,⟨⟨Z436,Z4274,Z7501,Z436⟩,⟨Z1326,(R Z5141 u86 86),Z1326,Z1326⟩,⟨(R Z2185 u110 110),Z5806,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6940 u104 104),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z664,(R (R Z4740 u15 15) u78 78),Z7653,Z664⟩,⟨(R u32 Z1513 32),Z5284,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2459,Z6114,Z2459,Z2459⟩,⟨Z3441,(R Z7089 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3727,Z7250,(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R (R (R Z4902 u60 60) u78 78) u124 124),(R (R (R Z7783 u46 46) u104 104) u110 110),(R u4 Z980 4)⟩,⟨Z1802,(R Z5538 u120 120),Z1802,Z1802⟩,⟨(R u117 Z2742 117),Z6634,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z281,(R Z3958 u120 120),(R (R Z7419 u46 46) u110 110),Z281⟩,⟨Z1176,(R (R (R Z5044 u15 15) u60 60) u124 124),Z1176,Z1176⟩,⟨Z2003,(R (R Z5722 u60 60) u124 124),Z2003,Z2003⟩,⟨(R u121 Z2932 121),(R (R Z6814 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z526,(R (R Z4501 u60 60) u124 124),(R (R (R Z7553 u46 46) u104 104) u110 110),Z526⟩,⟨(R u27 Z1348 27),(R (R Z5171 u86 86) u109 109),(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨Z2225,(R (R (R (R Z5832 u60 60) u109 109) u120 120) u124 124),Z2225,Z2225⟩,⟨Z3242,(R (R Z6988 u46 46) u110 110),Z3242,Z3242⟩⟩,⟨⟨Z748,(R (R (R Z4764 u78 78) u86 86) u120 120),(R (R Z7678 u46 46) u110 110),Z748⟩,⟨(R u32 Z1555 32),Z5312,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6246,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3495,(R Z7122 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3762,(R (R Z7291 u64 64) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4926 u15 15),(R (R Z7805 u104 104) u111 111),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),(R Z5568 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2760 53),(R (R (R Z6698 u46 46) u64 64) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z333,(R (R (R Z4038 u60 60) u78 78) u124 124),(R Z7441 u111 111),Z333⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z5069 u86 86) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2046,(R (R (R Z5747 u60 60) u120 120) u124 124),Z2046,Z2046⟩,⟨(R u57 Z2952 57),Z6839,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4611 u60 60) u124 124),Z7588,(R u4 Z566 4)⟩,⟨Z1447,(R Z5200 u109 109),Z1447,Z1447⟩,⟨(R Z2267 u60 60),(R (R Z5860 u60 60) u124 124),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3321,(R (R (R Z7023 u46 46) u104 104) u110 110),Z3321,Z3321⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4798 u78 78),(R Z7699 u104 104),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5362,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2608,(R Z6346 u64 64),Z2608,Z2608⟩,⟨Z3563,(R (R Z7160 u104 104) u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3823,(R Z7342 u64 64),(R u68 Z167 68)⟩,⟨Z1087,(R Z4991 u15 15),(R Z7830 u111 111),Z1087⟩,⟨(R u53 Z1891 53),Z5661,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2820 53),Z6732,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4182 u86 86),(R Z7468 u104 104),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R Z5105 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),(R Z5779 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4699 u60 60) u124 124),Z7635,(R Z621 u15 15)⟩,⟨Z1496,Z5258,Z1496,Z1496⟩,⟨(R Z2318 u46 46),Z6022,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3375,Z7058,Z3375,Z3375⟩⟩,⟨⟨Z864,(R Z4848 u78 78),(R Z7726 u64 64),Z864⟩,⟨(R (R u32 Z1632 32) u64 64),Z5383,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2665,(R Z6425 u104 104),Z2665,Z2665⟩,⟨Z3615,Z7190,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R (R Z7234 u46 46) u110 110),(R u1 Z14 1)⟩,⟨Z947,(R (R Z4882 u78 78) u109 109),(R (R Z7756 u104 104) u111 111),Z947⟩,⟨Z1755,(R (R Z5415 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u53 Z2726 53),(R (R Z6519 u46 46) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3877,(R (R (R Z7394 u46 46) u64 64) u110 110),(R u65 Z219 65)⟩,⟨Z1153,(R Z5022 u15 15),Z1153,Z1153⟩,⟨(R Z1975 u110 110),(R (R (R Z5702 u60 60) u120 120) u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2916 57),Z6779,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z462,(R (R Z4302 u60 60) u124 124),Z7510,Z462⟩,⟨Z1331,(R Z5146 u86 86),Z1331,Z1331⟩,⟨Z2189,(R Z5812 u120 120),Z2189,Z2189⟩,⟨Z3199,(R Z6965 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R Z676 u46 46),(R (R (R (R Z4748 u15 15) u60 60) u78 78) u124 124),(R Z7657 u111 111),(R Z676 u46 46)⟩,⟨Z1517,(R Z5291 u109 109),Z1517,Z1517⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6146 u104 104),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3456,Z7098,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3735,Z7255,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4909 u15 15) u86 86),(R (R Z7787 u46 46) u110 110),(R u4 Z987 4)⟩,⟨Z1813,Z5550,Z1813,Z1813⟩,⟨(R u117 Z2747 117),(R Z6654 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z3993 u78 78),Z7425,(R Z306 u15 15)⟩,⟨Z1180,(R (R (R (R Z5051 u15 15) u60 60) u120 120) u124 124),Z1180,Z1180⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5727 u109 109),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u121 Z2936 121),Z6821,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4520,(R (R Z7565 u64 64) u111 111),(R Z543 u91 91)⟩,⟨(R u27 Z1363 27),(R Z5182 u86 86),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2237 u111 111),(R (R (R Z5836 u60 60) u109 109) u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3259,(R Z6998 u111 111),Z3259,Z3259⟩⟩,⟨⟨(R Z755 u111 111),(R Z4768 u78 78),(R (R (R Z7682 u46 46) u110 110) u111 111),(R Z755 u111 111)⟩,⟨(R u32 Z1562 32),(R Z5332 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2560,(R (R Z6278 u46 46) u110 110),Z2560,Z2560⟩,⟨Z3528,Z7128,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3780,(R Z7301 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4932 u15 15),(R (R (R Z7812 u46 46) u110 110) u111 111),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),(R (R Z5578 u60 60) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2784 117),(R (R Z6708 u64 64) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4053 u15 15),Z7448,(R u4 Z340 4)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5074 u86 86),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2055,(R (R Z5751 u60 60) u124 124),Z2055,Z2055⟩,⟨(R u57 Z2956 57),(R (R Z6852 u46 46) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4645 u109 109),(R Z7599 u104 104),(R u68 Z581 68)⟩,⟨Z1472,Z5207,Z1472,Z1472⟩,⟨Z2272,(R (R Z5866 u60 60) u124 124),Z2272,Z2272⟩,⟨Z3335,(R (R Z7032 u46 46) u110 110),Z3335,Z3335⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z4818 u78 78) u109 109),(R Z7704 u64 64),(R Z809 u96 96)⟩,⟨(R u32 Z1611 32),Z5368,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2613,Z6362,Z2613,Z2613⟩,⟨Z3574,(R (R (R Z7167 u46 46) u110 110) u111 111),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3829,(R (R Z7349 u46 46) u110 110),(R u68 Z171 68)⟩,⟨Z1097,(R (R Z4998 u15 15) u120 120),(R Z7835 u104 104),Z1097⟩,⟨(R u117 Z1909 117),Z5671,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2844 117),Z6738,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4210,(R (R (R Z7475 u46 46) u104 104) u110 110),(R u1 Z389 1)⟩,⟨Z1300,(R (R (R Z5112 u60 60) u86 86) u124 124),Z1300,Z1300⟩,⟨(R Z2157 u46 46),(R (R Z5786 u60 60) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3039 121),Z6892,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4709 u60 60) u120 120) u124 124),Z7641,(R (R Z647 u78 78) u109 109)⟩,⟨Z1500,Z5263,Z1500,Z1500⟩,⟨Z2402,Z6046,Z2402,Z2402⟩,⟨Z3384,(R Z7067 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z888,(R Z4852 u78 78),(R Z7730 u111 111),Z888⟩,⟨(R u65 Z1692 65),Z5389,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2673,Z6450,Z2673,Z2673⟩,⟨Z3620,(R Z7196 u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,Z7241,(R u65 Z21 65)⟩,⟨Z966,(R (R (R Z4891 u60 60) u78 78) u124 124),(R Z7760 u111 111),Z966⟩,⟨Z1763,(R Z5524 u109 109),Z1763,Z1763⟩,⟨(R u53 Z2732 53),(R Z6546 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z248,Z3881,Z7401,Z248⟩,⟨Z1158,(R Z5028 u15 15),Z1158,Z1158⟩,⟨Z1982,(R (R Z5706 u60 60) u124 124),Z1982,Z1982⟩,⟨(R u57 Z2921 57),(R Z6787 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z482,Z4307,(R Z7516 u104 104),Z482⟩,⟨Z1338,(R (R (R Z5154 u60 60) u86 86) u124 124),Z1338,Z1338⟩,⟨Z2207,Z5816,Z2207,Z2207⟩,⟨(R Z3208 u110 110),Z6973,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z733,(R (R Z4752 u78 78) u86 86),(R (R Z7663 u46 46) u110 110),Z733⟩,⟨Z1533,(R Z5303 u120 120),Z1533,Z1533⟩,⟨(R (R (R Z2501 u104 104) u110 110) u111 111),Z6194,(R (R (R Z2501 u104 104) u110 110) u111 111),(R (R (R Z2501 u104 104) u110 110) u111 111)⟩,⟨Z3471,Z7109,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3741,(R (R Z7268 u46 46) u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4913 u15 15) u86 86) u109 109),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u68 Z1002 68)⟩,⟨Z1817,(R (R Z5556 u60 60) u124 124),Z1817,Z1817⟩,⟨(R u117 Z2752 117),(R (R Z6669 u64 64) u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z321,(R Z4007 u78 78),(R Z7431 u111 111),Z321⟩,⟨Z1186,(R (R (R Z5055 u15 15) u60 60) u124 124),Z1186,Z1186⟩,⟨(R Z2029 u111 111),(R Z5731 u109 109),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2940 121),(R Z6826 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4549,(R (R Z7574 u46 46) u110 110),(R u4 Z551 4)⟩,⟨(R u32 (R u27 Z1399 27) 32),(R (R Z5189 u86 86) u120 120),(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R Z2241 u111 111),(R (R (R Z5847 u60 60) u120 120) u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3293,(R (R Z7005 u46 46) u110 110),Z3293,Z3293⟩⟩,⟨⟨(R u32 Z770 32),(R (R (R Z4781 u60 60) u78 78) u124 124),Z7688,(R u32 Z770 32)⟩,⟨(R u27 Z1571 27),Z5338,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2583,Z6306,Z2583,Z2583⟩,⟨Z3534,(R Z7136 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3789,(R (R Z7316 u46 46) u110 110),(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z4949 u15 15) u60 60) u124 124),(R Z7817 u64 64),(R u53 Z1043 53)⟩,⟨(R u68 Z1864 68),(R (R Z5585 u60 60) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2806,Z6719,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z347 4),(R Z4122 u86 86),(R Z7452 u64 64),(R u4 Z347 4)⟩,⟨(R u57 Z1244 57),(R Z5079 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),(R (R Z5758 u60 60) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2980 121),(R (R Z6865 u46 46) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4663 u60 60) u124 124),(R Z7615 u111 111),(R u68 Z589 68)⟩,⟨Z1476,(R Z5231 u120 120),Z1476,Z1476⟩,⟨Z2281,(R (R (R Z5870 u60 60) u120 120) u124 124),Z2281,Z2281⟩,⟨Z3351,Z7038,Z3351,Z3351⟩⟩,⟨⟨Z833,(R Z4825 u78 78),(R (R Z7714 u46 46) u110 110),Z833⟩,⟨(R u32 Z1618 32),Z5372,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2639,(R Z6379 u104 104),Z2639,Z2639⟩,⟨Z3589,(R (R Z7171 u64 64) u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z175,Z3833,(R (R Z7358 u46 46) u110 110),Z175⟩,⟨Z1101,(R (R Z5004 u15 15) u109 109),(R (R (R (R Z7839 u46 46) u64 64) u104 104) u110 110),Z1101⟩,⟨Z1928,Z5679,Z1928,Z1928⟩,⟨(R u117 Z2848 117),(R Z6747 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4243 u60 60) u124 124),(R (R Z7479 u46 46) u110 110),(R u65 Z418 65)⟩,⟨Z1311,(R (R Z5130 u86 86) u109 109),Z1311,Z1311⟩,⟨Z2166,(R (R Z5792 u109 109) u120 120),Z2166,Z2166⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6904,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4722 u60 60) u124 124),Z7645,(R Z651 u109 109)⟩,⟨(R u32 Z1504 32),(R Z5269 u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2407,Z6074,Z2407,Z2407⟩,⟨Z3412,Z7072,Z3412,Z3412⟩⟩,⟨⟨Z905,(R Z4859 u78 78),(R Z7735 u104 104),Z905⟩,⟨(R u65 Z1703 65),(R (R (R Z5394 u60 60) u109 109) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2692 u60 60),(R Z6469 u104 104),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3644,Z7204,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R Z7245 u111 111),(R u65 Z25 65)⟩,⟨Z970,(R Z4897 u78 78),(R (R Z7767 u64 64) u111 111),Z970⟩,⟨Z1788,Z5531,Z1788,Z1788⟩,⟨(R u117 Z2738 117),Z6594,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3885,(R Z7410 u64 64),(R (R Z275 u78 78) u86 86)⟩,⟨Z1164,(R (R (R (R Z5033 u15 15) u60 60) u109 109) u124 124),Z1164,Z1164⟩,⟨Z1995,(R Z5717 u109 109),Z1995,Z1995⟩,⟨(R u57 Z2928 57),Z6798,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4410 u60 60) u124 124),(R Z7525 u104 104),(R Z492 u78 78)⟩,⟨(R u27 Z1343 27),(R (R (R Z5162 u60 60) u86 86) u124 124),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2217,(R (R (R Z5825 u60 60) u109 109) u124 124),Z2217,Z2217⟩,⟨(R Z3233 u64 64),Z6980,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z739,(R (R Z4758 u78 78) u86 86),(R (R (R Z7674 u46 46) u104 104) u110 110),Z739⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5308 u120 120),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R (R Z2505 u104 104) u111 111),(R Z6222 u111 111),(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨Z3488,Z7116,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z7285,Z88⟩,⟨(R u68 Z1010 68),(R (R (R (R Z4918 u15 15) u60 60) u86 86) u124 124),(R (R Z7799 u46 46) u110 110),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),(R (R Z5562 u109 109) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2756 53),Z6682,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z328,(R Z4021 u78 78),Z7435,Z328⟩,⟨(R u32 Z1200 32),(R Z5064 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2038,(R (R Z5740 u60 60) u124 124),Z2038,Z2038⟩,⟨(R u121 Z2944 121),Z6831,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4577 u60 60) u124 124),Z7579,(R u4 Z560 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5194,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2249,(R (R Z5854 u60 60) u124 124),Z2249,Z2249⟩,⟨(R (R Z3314 u96 96) u120 120),(R (R Z7012 u46 46) u110 110),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4793 u78 78),(R (R Z7693 u46 46) u110 110),(R u32 Z778 32)⟩,⟨Z1599,(R Z5355 u109 109),Z1599,Z1599⟩,⟨Z2600,(R Z6326 u104 104),Z2600,Z2600⟩,⟨Z3540,Z7150,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3803,Z7334,(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R (R Z4975 u15 15) u120 120),(R (R Z7822 u64 64) u104 104),(R u117 Z1067 117)⟩,⟨(R u53 Z1883 53),Z5656,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2810 53),Z6724,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4162 u86 86),(R Z7460 u64 64),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R Z5086 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2112 121),(R Z5766 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3010 57),(R (R Z6873 u64 64) u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z606,(R (R Z4681 u60 60) u124 124),(R (R (R Z7629 u46 46) u64 64) u110 110),Z606⟩,⟨Z1484,Z5248,Z1484,Z1484⟩,⟨(R Z2292 u124 124),Z5982,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3357,(R (R Z7049 u46 46) u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4841 u78 78) u109 109),(R Z7721 u104 104),(R u65 Z849 65)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5379 u60 60) u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2649,Z6402,Z2649,Z2649⟩,⟨Z3595,Z7178,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3854,(R (R Z7373 u46 46) u110 110),(R u65 Z202 65)⟩,⟨Z1132,(R (R (R Z5009 u15 15) u60 60) u124 124),(R (R (R Z7845 u46 46) u64 64) u110 110),Z1132⟩,⟨(R Z1948 u46 46),Z5687,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2871,Z6753,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z427 65),Z4252,(R (R (R Z7485 u46 46) u64 64) u110 110),(R u65 Z427 65)⟩,⟨Z1319,(R Z5136 u86 86),Z1319,Z1319⟩,⟨Z2178,(R Z5798 u120 120),Z2178,Z2178⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6923,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z657,(R (R (R Z4733 u15 15) u78 78) u86 86),(R Z7649 u111 111),Z657⟩,⟨Z1509,(R Z5277 u109 109),Z1509,Z1509⟩,⟨Z2415,(R (R Z6086 u46 46) u110 110),Z2415,Z2415⟩,⟨Z3422,(R Z7081 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4868 u78 78) u109 109),Z7739,(R Z915 u86 86)⟩,⟨Z1734,(R (R Z5400 u60 60) u124 124),Z1734,Z1734⟩,⟨(R Z2715 u120 120),Z6486,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3674,Z7220,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3684,Z7229,(R u1 Z11 1)⟩,⟨(R u27 Z935 27),(R (R (R Z4879 u78 78) u109 109) u120 120),Z7752,(R u27 Z935 27)⟩,⟨Z1746,Z5411,Z1746,Z1746⟩,⟨(R u53 Z2722 53),Z6514,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3874,(R (R Z7388 u46 46) u110 110),(R u65 Z213 65)⟩,⟨Z1146,(R (R (R Z5018 u15 15) u60 60) u124 124),(R (R (R (R Z7850 u46 46) u64 64) u110 110) u111 111),Z1146⟩,⟨(R (R Z1972 u104 104) u110 110),Z5696,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R Z2883 u64 64),(R Z6773 u104 104),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z440,Z4275,Z7502,Z440⟩,⟨Z1328,(R Z5143 u86 86),Z1328,Z1328⟩,⟨Z2186,(R Z5807 u120 120),Z2186,Z2186⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6953 u104 104),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z666,(R (R Z4741 u15 15) u78 78),(R Z7654 u104 104),Z666⟩,⟨(R u32 Z1514 32),(R (R Z5288 u109 109) u120 120),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2461,Z6118,Z2461,Z2461⟩,⟨Z3445,(R (R Z7091 u46 46) u110 110),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,Z7252,(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z4903 u78 78),(R (R Z7784 u104 104) u111 111),(R u4 Z982 4)⟩,⟨Z1803,(R (R Z5539 u60 60) u124 124),Z1803,Z1803⟩,⟨(R u117 Z2743 117),(R (R Z6638 u46 46) u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z3976 u15 15) u78 78),(R Z7422 u64 64),(R Z302 u15 15)⟩,⟨Z1177,(R (R Z5047 u15 15) u120 120),Z1177,Z1177⟩,⟨Z2016,Z5723,Z2016,Z2016⟩,⟨(R u121 Z2933 121),Z6818,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z532,(R (R Z4502 u60 60) u124 124),(R (R Z7556 u64 64) u104 104),Z532⟩,⟨(R u27 Z1349 27),(R (R Z5174 u86 86) u120 120),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2230,(R (R Z5833 u109 109) u120 120),Z2230,Z2230⟩,⟨Z3244,(R Z6989 u111 111),Z3244,Z3244⟩⟩,⟨⟨Z752,(R (R (R (R Z4765 u60 60) u78 78) u86 86) u124 124),(R Z7679 u111 111),Z752⟩,⟨(R u32 Z1557 32),Z5328,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6250,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3496,(R (R Z7124 u46 46) u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R Z7292 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1018,(R Z4927 u15 15),(R Z7806 u104 104),Z1018⟩,⟨(R u4 Z1837 4),(R (R Z5569 u60 60) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2761 53),(R (R (R Z6700 u46 46) u64 64) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z334,(R (R (R Z4039 u60 60) u78 78) u124 124),Z7442,Z334⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R (R Z5070 u60 60) u86 86) u124 124),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2050,(R Z5748 u120 120),Z2050,Z2050⟩,⟨(R u57 Z2953 57),(R (R Z6844 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4612 u60 60) u124 124),(R (R Z7593 u46 46) u110 110),(R u68 Z574 68)⟩,⟨Z1469,(R Z5204 u120 120),Z1469,Z1469⟩,⟨(R Z2268 u60 60),(R (R Z5861 u60 60) u124 124),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3323,(R (R Z7026 u64 64) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R Z806 u78 78),(R Z4814 u78 78),(R (R Z7701 u46 46) u110 110),(R Z806 u78 78)⟩,⟨(R u32 Z1607 32),Z5364,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2609,Z6350,Z2609,Z2609⟩,⟨Z3566,(R Z7161 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3826,Z7343,(R u68 Z168 68)⟩,⟨Z1088,(R Z4993 u15 15),(R (R Z7831 u64 64) u111 111),Z1088⟩,⟨(R u117 Z1900 117),Z5662,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2821 53),Z6733,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4186 u86 86),(R (R Z7470 u46 46) u110 110),(R u68 Z377 68)⟩,⟨(R Z1282 u91 91),(R (R Z5107 u86 86) u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2136,(R (R Z5780 u60 60) u124 124),Z2136,Z2136⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6882 u64 64) u111 111),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z637,Z4702,(R Z7637 u104 104),Z637⟩,⟨Z1497,Z5259,Z1497,Z1497⟩,⟨(R Z2319 u46 46),Z6030,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3376,(R Z7062 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z875,(R Z4849 u78 78),(R (R (R Z7727 u46 46) u110 110) u111 111),Z875⟩,⟨Z1659,(R Z5386 u120 120),Z1659,Z1659⟩,⟨Z2666,(R Z6426 u104 104),Z2666,Z2666⟩,⟨Z3616,Z7191,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,Z7236,(R u1 Z15 1)⟩,⟨Z950,(R (R Z4885 u78 78) u120 120),(R Z7757 u104 104),Z950⟩,⟨Z1760,(R (R Z5416 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u53 Z2728 53),Z6526,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z225,Z3878,(R (R Z7396 u64 64) u111 111),Z225⟩,⟨Z1154,(R Z5024 u15 15),Z1154,Z1154⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5703 u120 120),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2917 57),Z6781,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z464,(R (R Z4304 u60 60) u124 124),(R Z7511 u64 64),Z464⟩,⟨Z1335,(R Z5147 u86 86),Z1335,Z1335⟩,⟨Z2194,(R Z5813 u120 120),Z2194,Z2194⟩,⟨(R Z3205 u110 110),(R (R Z6967 u46 46) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4749 u15 15) u78 78),Z7658,(R Z677 u46 46)⟩,⟨Z1518,(R Z5294 u120 120),Z1518,Z1518⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6154 u46 46) u110 110),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3458,(R (R Z7103 u46 46) u110 110),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3737,(R Z7256 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4910 u15 15) u86 86),(R Z7790 u64 64),(R u4 Z989 4)⟩,⟨Z1814,(R Z5551 u109 109),Z1814,Z1814⟩,⟨(R u117 Z2748 117),(R (R (R Z6658 u46 46) u104 104) u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z315,(R Z3994 u78 78),Z7426,Z315⟩,⟨Z1181,(R (R Z5052 u15 15) u120 120),Z1181,Z1181⟩,⟨(R Z2026 u104 104),(R (R Z5728 u109 109) u120 120),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2937 121),Z6822,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4542 u60 60) u124 124),Z7567,(R Z544 u91 91)⟩,⟨(R u27 Z1367 27),(R (R (R Z5184 u60 60) u86 86) u124 124),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2238 u111 111),(R Z5837 u109 109),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3260 u111 111),Z6999,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4772 u78 78),(R (R Z7683 u46 46) u110 110),(R Z756 u111 111)⟩,⟨(R u27 Z1564 27),Z5334,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2576,Z6286,Z2576,Z2576⟩,⟨Z3530,(R Z7131 u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3782,(R (R Z7303 u46 46) u110 110),(R u4 Z154 4)⟩,⟨(R u53 Z1036 53),(R (R Z4933 u15 15) u120 120),(R (R Z7813 u46 46) u110 110),(R u53 Z1036 53)⟩,⟨(R u68 Z1854 68),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2785 117),(R Z6710 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4106 u15 15) u120 120),(R (R Z7449 u46 46) u110 110),(R u4 Z341 4)⟩,⟨Z1235,(R Z5076 u86 86),Z1235,Z1235⟩,⟨Z2056,Z5752,Z2056,Z2056⟩,⟨(R u121 Z2977 121),(R Z6853 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4647 u109 109),(R (R Z7601 u46 46) u110 110),(R u68 Z583 68)⟩,⟨Z1473,Z5224,Z1473,Z1473⟩,⟨Z2273,(R (R Z5867 u60 60) u124 124),Z2273,Z2273⟩,⟨Z3337,(R (R (R Z7033 u46 46) u64 64) u110 110),Z3337,Z3337⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4822 u78 78) u120 120),(R (R Z7708 u46 46) u110 110),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1612 32),(R Z5369 u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2623,Z6374,Z2623,Z2623⟩,⟨Z3575,(R (R Z7168 u46 46) u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3830,(R Z7352 u64 64),(R u68 Z172 68)⟩,⟨Z1098,(R (R (R Z4999 u15 15) u60 60) u124 124),(R (R Z7836 u64 64) u104 104),Z1098⟩,⟨(R u117 Z1913 117),(R Z5672 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2845 117),Z6740,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4214,(R (R Z7476 u104 104) u111 111),(R u1 Z392 1)⟩,⟨Z1302,(R Z5113 u86 86),Z1302,Z1302⟩,⟨(R Z2159 u46 46),(R (R Z5787 u60 60) u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6895 u104 104),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z4711 u60 60) u120 120) u124 124),(R Z7642 u64 64),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1501 32),(R Z5264 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2403,Z6054,Z2403,Z2403⟩,⟨Z3385,Z7068,Z3385,Z3385⟩⟩,⟨⟨Z890,(R (R Z4855 u78 78) u120 120),(R (R Z7731 u64 64) u111 111),Z890⟩,⟨(R u65 Z1694 65),(R Z5390 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2678,Z6454,Z2678,Z2678⟩,⟨Z3633,(R (R Z7198 u46 46) u110 110),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R Z7242 u104 104),(R u65 Z22 65)⟩,⟨(R Z967 u91 91),(R Z4893 u78 78),(R (R (R Z7763 u46 46) u110 110) u111 111),(R Z967 u91 91)⟩,⟨Z1765,Z5525,Z1765,Z1765⟩,⟨(R u53 Z2735 53),(R (R Z6554 u46 46) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z249,Z3882,(R Z7405 u104 104),Z249⟩,⟨Z1160,(R (R Z5029 u15 15) u109 109),Z1160,Z1160⟩,⟨Z1984,(R Z5713 u120 120),Z1984,Z1984⟩,⟨(R u57 Z2922 57),(R (R Z6789 u46 46) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4394,(R (R Z7518 u46 46) u110 110),(R Z487 u78 78)⟩,⟨Z1339,(R Z5156 u86 86),Z1339,Z1339⟩,⟨Z2210,(R (R Z5819 u109 109) u120 120),Z2210,Z2210⟩,⟨(R Z3209 u110 110),(R Z6976 u104 104),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z734,(R (R Z4754 u78 78) u86 86),Z7665,Z734⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z5304 u60 60) u124 124),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R (R (R Z2502 u104 104) u110 110) u111 111),Z6206,(R (R (R Z2502 u104 104) u110 110) u111 111),(R (R (R Z2502 u104 104) u110 110) u111 111)⟩,⟨Z3472,Z7110,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3753,(R (R (R Z7279 u46 46) u104 104) u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4914 u15 15) u86 86),(R Z7794 u111 111),(R u68 Z1004 68)⟩,⟨Z1818,Z5557,Z1818,Z1818⟩,⟨Z2753,(R (R Z6670 u64 64) u104 104),Z2753,Z2753⟩⟩,⟨⟨Z322,(R Z4009 u78 78),Z7432,Z322⟩,⟨(R u32 Z1187 32),(R Z5061 u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2032,Z5732,Z2032,Z2032⟩,⟨(R u121 Z2941 121),(R Z6828 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4551,(R Z7575 u111 111),(R u4 Z554 4)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R (R (R Z5190 u60 60) u86 86) u124 124),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨Z2242,(R Z5849 u120 120),Z2242,Z2242⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z7006 u111 111),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u32 Z772 32),(R Z4782 u78 78),Z7690,(R u32 Z772 32)⟩,⟨Z1593,Z5339,Z1593,Z1593⟩,⟨Z2585,Z6310,Z2585,Z2585⟩,⟨Z3536,(R (R Z7141 u46 46) u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3792,Z7323,(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),(R Z4967 u15 15),(R (R (R Z7819 u46 46) u104 104) u110 110),(R u117 Z1062 117)⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨(R u53 Z2807 53),Z6720,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4126 u86 86),(R Z7455 u104 104),(R u4 Z351 4)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5080 u86 86) u109 109),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u57 Z2095 57),Z5760,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2981 121),(R (R (R Z6870 u46 46) u104 104) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4664 u60 60) u124 124),(R (R (R Z7619 u46 46) u104 104) u110 110),(R u68 Z590 68)⟩,⟨Z1478,(R (R Z5232 u60 60) u124 124),Z1478,Z1478⟩,⟨(R Z2289 u124 124),(R Z5871 u120 120),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3352,Z7041,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),(R Z4838 u78 78),(R Z7715 u111 111),(R u65 Z840 65)⟩,⟨(R u32 Z1620 32),(R Z5374 u109 109),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2645,(R (R Z6386 u46 46) u110 110),Z2645,Z2645⟩,⟨Z3591,(R Z7172 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3835,(R Z7361 u64 64),(R u1 Z176 1)⟩,⟨Z1102,(R Z5005 u15 15),(R (R (R Z7841 u64 64) u104 104) u111 111),Z1102⟩,⟨Z1931,(R (R Z5683 u109 109) u120 120),Z1931,Z1931⟩,⟨(R Z2857 u120 120),Z6749,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4245,(R Z7482 u64 64),(R u65 Z421 65)⟩,⟨Z1315,(R Z5131 u86 86),Z1315,Z1315⟩,⟨Z2171,(R (R (R Z5793 u60 60) u109 109) u124 124),Z2171,Z2171⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6910,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z653,(R (R Z4725 u60 60) u124 124),(R Z7646 u104 104),Z653⟩,⟨Z1506,(R Z5273 u120 120),Z1506,Z1506⟩,⟨Z2409,(R Z6077 u104 104),Z2409,Z2409⟩,⟨Z3413,(R Z7076 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z4864 u78 78) u120 120),Z7736,(R Z911 u86 86)⟩,⟨Z1706,(R Z5395 u109 109),Z1706,Z1706⟩,⟨Z2696,(R Z6470 u104 104),Z2696,Z2696⟩,⟨Z3647,Z7205,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,Z7246,(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R (R (R (R Z4898 u60 60) u78 78) u120 120) u124 124),(R (R Z7772 u46 46) u110 110),(R u4 Z973 4)⟩,⟨Z1796,Z5533,Z1796,Z1796⟩,⟨(R u117 Z2739 117),(R (R Z6614 u46 46) u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3886,Z7411,(R Z277 u86 86)⟩,⟨Z1165,(R (R Z5035 u15 15) u109 109),Z1165,Z1165⟩,⟨Z1998,Z5718,Z1998,Z1998⟩,⟨(R u57 Z2929 57),(R (R Z6802 u46 46) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z493,(R (R Z4411 u60 60) u124 124),(R (R Z7527 u46 46) u110 110),Z493⟩,⟨(R u27 Z1344 27),(R Z5164 u86 86),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2219,(R Z5827 u109 109),Z2219,Z2219⟩,⟨(R Z3234 u64 64),Z6982,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z742,(R (R Z4759 u78 78) u86 86),(R (R Z7675 u104 104) u111 111),Z742⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5309 u120 120),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6226,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3489,(R Z7117 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3759,(R (R (R Z7287 u46 46) u110 110) u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4919 u15 15) u86 86),(R Z7800 u111 111),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),(R (R (R Z5563 u60 60) u109 109) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2757 53),(R Z6686 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z329,(R Z4026 u78 78),Z7436,Z329⟩,⟨(R u32 Z1202 32),(R (R Z5065 u86 86) u109 109),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2040,Z5742,Z2040,Z2040⟩,⟨(R u121 Z2945 121),(R Z6833 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4578 u60 60) u124 124),(R Z7582 u104 104),(R u4 Z561 4)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5196,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2263 u60 60),Z5856,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7013 u111 111),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4795 u78 78) u120 120),(R Z7694 u111 111),(R Z780 u15 15)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5359 u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2602,(R (R Z6334 u46 46) u110 110),Z2602,Z2602⟩,⟨Z3543,(R (R Z7154 u46 46) u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3806,Z7335,(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4976 u15 15) u60 60) u124 124),Z7825,(R u117 Z1069 117)⟩,⟨(R u53 Z1885 53),Z5657,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2817 53),(R Z6725 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4166 u86 86),(R Z7462 u104 104),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),(R Z5087 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),(R Z5767 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3011 57),(R (R Z6874 u46 46) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z608,(R (R Z4682 u60 60) u124 124),(R (R Z7631 u64 64) u111 111),Z608⟩,⟨Z1485,Z5251,Z1485,Z1485⟩,⟨(R Z2293 u124 124),Z5990,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3359,Z7051,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z851 65),(R Z4842 u78 78),(R (R Z7722 u64 64) u104 104),(R u65 Z851 65)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5380,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2658,Z6410,Z2658,Z2658⟩,⟨Z3596,Z7179,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3861,(R (R Z7379 u46 46) u110 110),(R u65 Z206 65)⟩,⟨Z1134,(R Z5011 u15 15),(R Z7846 u111 111),Z1134⟩,⟨(R Z1949 u46 46),(R (R Z5690 u60 60) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2878,Z6755,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),Z4265,(R (R Z7487 u64 64) u111 111),(R u65 Z428 65)⟩,⟨Z1320,(R Z5137 u86 86),Z1320,Z1320⟩,⟨Z2182,(R (R Z5799 u60 60) u124 124),Z2182,Z2182⟩,⟨Z3158,(R (R Z6928 u46 46) u110 110),Z3158,Z3158⟩⟩,⟨⟨Z658,(R (R Z4735 u15 15) u78 78),Z7650,Z658⟩,⟨Z1510,(R Z5281 u120 120),Z1510,Z1510⟩,⟨Z2418,Z6094,Z2418,Z2418⟩,⟨Z3424,Z7083,Z3424,Z3424⟩⟩,⟨⟨(R Z916 u86 86),(R Z4869 u78 78),(R (R Z7744 u46 46) u110 110),(R Z916 u86 86)⟩,⟨Z1735,Z5402,Z1735,Z1735⟩,⟨(R Z2716 u124 124),(R Z6489 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3675,(R Z7221 u104 104),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37539 ok37539)
