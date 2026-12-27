import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s32833 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359035) (lf 1153030368606601272) (lf 90119)) (node (lf 96218610196643) (lf 11543511084) (lf 96218610196643) (lf 96218610196643)) (node (lf 14161633475) (lf 963869282344288308) (lf 14161633475) (lf 14161633475)) (node (lf 15638241449) (lf 140749300523056) (lf 15638241449) (lf 15638241449))) (node (node (lf 2885787659) (lf 3441003) (lf 2885787659) (lf 2885787659)) (node (lf 103915728511117) (lf 125358150811726) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 9371864826031473524794) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906709713) (lf 17181728988) (lf 15906709713) (lf 15906709713))) (node (node (lf 10403094675) (lf 15301910628) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 86867459080222) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839167571) (lf 139646433230932) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 6789077440436839301140) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375596055) (lf 117656670355510) (lf 6375596055) (lf 6375596055)) (node (lf 9224227823600260169882) (lf 837765192095285294) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332689936415) (lf 1044959918052671508) (lf 53332689936415) (lf 53332689936415)) (node (lf 3260681) (lf 1153024869706203172) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335435) (lf 3293509) (lf 990899682778054716) (lf 1335435)) (node (lf 3825606697) (lf 138550143057966) (lf 3825606697) (lf 3825606697)) (node (lf 1630279) (lf 1035930175722176566) (lf 1630279) (lf 1630279)) (node (lf 1941707) (lf 140752723574840) (lf 1941707) (lf 1941707))) (node (node (lf 9887797105876965343236) (lf 3219847) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91277957943850287122169894) (lf 15435874394) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 1144016568389943354) (lf 130305886822541) (lf 130305886822541)) (node (lf 958515) (lf 972881982512414732) (lf 958515) (lf 958515))) (node (node (lf 98966046916740) (lf 783720902088310828) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002857884217955877012) (lf 9298185920734395400222) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110882003) (lf 1135033558256894042) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072827) (lf 1153012774138593302) (lf 2072827) (lf 2072827))) (node (node (lf 122608365592719) (lf 1026922978548154426) (lf 122608365592719) (lf 122608365592719)) (node (lf 103916332548268) (lf 9297996778346138517550) (lf 103916332548268) (lf 103916332548268)) (node (lf 122609909481630) (lf 1022413882771505178) (lf 122609909481630) (lf 122609909481630)) (node (lf 3227925) (lf 1044956070969933862) (lf 3227925) (lf 3227925)))) (node (node (node (lf 188423) (lf 3375445) (lf 1044953873557291070) (lf 188423)) (node (lf 3959808043) (lf 13825065014) (lf 3959808043) (lf 3959808043)) (node (lf 1646665) (lf 1135020364117164086) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 1044959920737026108) (lf 1941733) (lf 1941733))) (node (node (lf 96217938911371) (lf 10604306462) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 783713200205316126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644899552838074382) (lf 112156629221452) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023603) (lf 1153003977508569102) (lf 2023603) (lf 2023603))) (node (node (lf 1677910037) (lf 810743599364210734) (lf 1677910037) (lf 1677910037)) (node (lf 3825655861) (lf 837764092583657516) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 1022418279878557708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9335178535360133824700) (lf 999917874599149590) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11476983971) (lf 125353251864672) (lf 11476983971) (lf 11476983971)) (node (lf 34638576148511) (lf 1035923578652672046) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678076773038304280612) (lf 1022420480512458788) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277089) (lf 8191210149419573297200) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1384583) (lf 3375457) (lf 140751985573968) (lf 1384583)) (node (lf 33538393350181) (lf 126456320278586) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638143177) (lf 138546787336246) (lf 15638143177) (lf 15638143177)) (node (lf 7449731119) (lf 1022431477910601798) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957261) (lf 12483338298) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 1134993975837900830) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125265038) (lf 1144027563506221134) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852564565) (lf 7010609502809062080526) (lf 7852564565) (lf 7852564565))) (node (node (lf 10404224882845061103626) (lf 918833288956182580) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 33539064487963) (lf 94564443127852) (lf 33539064487963) (lf 33539064487963)) (node (lf 104576584825607806998102042) (lf 1022424877082640398) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445881521099197104318) (lf 972891879056736282) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125906229469349) (lf 117658348077086) (lf 125906229469349) (lf 125906229469349)) (node (lf 516157) (lf 7527109350565335220276) (lf 516157) (lf 516157)) (node (lf 135805324288167) (lf 1022431475763118118) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359023) (lf 1153049059767681072) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286731) (lf 3506491) (lf 120960776077368) (lf 286731)) (node (lf 8486285992611741450374) (lf 139649520484396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412161093) (lf 1035926877187555380) (lf 46734412161093) (lf 46734412161093)) (node (lf 893003) (lf 1022421581366280248) (lf 893003) (lf 893003))) (node (node (lf 9597722763) (lf 3359091) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 737364) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 963872580610719802) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248886993) (lf 7674485122781442850828) (lf 17248886993) (lf 17248886993))) (node (node (lf 12013723795) (lf 15436128358) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 8412679154799943008286) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 117654187360342) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 1153022669609173012) (lf 16577781975) (lf 16577781975))) (node (node (lf 17044242358287) (lf 126452763508790) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107771) (lf 963865983540707374) (lf 8389107771) (lf 8389107771)) (node (lf 52232909938719) (lf 1022408384944848918) (lf 52232909938719) (lf 52232909938719)) (node (lf 3195149) (lf 140751985213476) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3227975) (lf 120960776110140) (lf 1597603)) (node (lf 11879653543) (lf 112162266251316) (lf 11879653543) (lf 11879653543)) (node (lf 98531217785703672605851654) (lf 112155823800374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958059) (lf 882808887701962812) (lf 1958059) (lf 1958059))) (node (node (lf 774698310208405636) (lf 3441021) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524510375) (lf 15435874400) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707800064226900869260) (lf 8486529196882861523002) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811091) (lf 120960775716876) (lf 811091) (lf 811091))) (node (node (lf 84022336846697872777953286) (lf 94566925910060) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930775) (lf 783720898799976492) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653084887) (lf 1135033558256894048) (lf 135804653084887) (lf 135804653084887)) (node (lf 1711436586065756268) (lf 6936804516513626652694) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 999903581552459918) (lf 1026932874152804428) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 138551150149804) (lf 7896134300734210031662) (lf 138551150149804) (lf 138551150149804)) (node (lf 193520556818512) (lf 1022421579353014298) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211543) (lf 972878686393401392) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1237127) (lf 3359063) (lf 1153043563148984382) (lf 1237127)) (node (lf 11745468587) (lf 786486) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 6443139126) (lf 5436416069) (lf 5436416069)) (node (lf 16980484325) (lf 1022424880303865918) (lf 16980484325) (lf 16980484325))) (node (node (lf 6420178585566483398790) (lf 11543830572) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1450033) (lf 810734800385507358) (lf 1450033) (lf 1450033)) (node (lf 122609573945543) (lf 9298194953222417596492) (lf 122609573945543) (lf 122609573945543)) (node (lf 1859795) (lf 8191048001141289992206) (lf 1859795) (lf 1859795))) (node (node (lf 3825410069) (lf 927837189676056622) (lf 3825410069) (lf 3825410069)) (node (lf 3825639465) (lf 1135001672419295276) (lf 3825639465) (lf 3825639465)) (node (lf 9076798001593970114710) (lf 1022424876948422668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902398014) (lf 140752253534230) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351717) (lf 1144039658604183652) (lf 1351717) (lf 1351717)) (node (lf 69823216672815) (lf 8486529190285791756334) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108474179749) (lf 1022431475628900388) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227941) (lf 1153030368069730352) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384581) (lf 3375461) (lf 140752388292702) (lf 1384581)) (node (lf 90671650296583557193433100) (lf 13690896460) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107537483) (lf 138546787385398) (lf 6107537483) (lf 6107537483)) (node (lf 1958063) (lf 1044959921408114758) (lf 1958063) (lf 1958063))) (node (node (lf 9731956877) (lf 13691297868) (lf 9731956877) (lf 9731956877)) (node (lf 3959840803) (lf 837756397747126302) (lf 3959840803) (lf 3959840803)) (node (lf 53331750412361) (lf 9372081009808703979598) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980549813) (lf 1153024868229808142) (lf 16980549813) (lf 16980549813))) (node (node (lf 837756402512576650) (lf 98964972716084) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124557991190806554) (lf 9298122878036193493036) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16913244364) (lf 1022407285298987028) (lf 16913244364) (lf 16913244364)) (node (lf 3162371) (lf 140752253567002) (lf 3162371) (lf 3162371))) (node (node (lf 8412526037914533249156) (lf 126454441230366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 499769) (lf 9371783757939645825076) (lf 499769) (lf 499769)) (node (lf 8781695141208057757862) (lf 1044959919260631078) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178801) (lf 990895284463042616) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 999920075904106552) (lf 1138821)) (node (lf 1384489) (lf 112161863598126) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 1144013269855109172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909387) (lf 118759604641848) (lf 909387) (lf 909387))) (node (node (lf 10403045515) (lf 3539315) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486540) (lf 16912449620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 1144016568389894202) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153052362330144976) (lf 972874285930905612) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 7748434236364146507923) (lf 16912539772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 1035914782559649822) (lf 103916265447573) (lf 103916265447573)) (node (lf 1531287650685304852) (lf 1144031961552781398) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 206716105818168) (lf 140751985082388) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 105014032031895) (lf 138546787041287) (lf 105014032031895) (lf 105014032031895)) (node (lf 4094074925) (lf 1035923578652377134) (lf 4094074925) (lf 4094074925)) (node (lf 69825364418639) (lf 1022425977131155478) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162383) (lf 990893084231794726) (lf 3162383) (lf 3162383)))) (node (node (node (lf 172037) (lf 3457357) (lf 1153043563014766652) (lf 172037)) (node (lf 12416524453) (lf 12080332852) (lf 12416524453) (lf 12416524453)) (node (lf 118211393151171) (lf 1035940071326974006) (lf 118211393151171) (lf 118211393151171)) (node (lf 1663147) (lf 936852083230507068) (lf 1663147) (lf 1663147))) (node (node (lf 918828891648401540) (lf 3359103) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524477583) (lf 138553766936676) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 927853679062138956) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 5682272792713718054926) (lf 2023669) (lf 2023669))) (node (node (lf 118208171548823) (lf 94566926155820) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855654) (lf 9371729710346070769708) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 138001326563388) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675347516) (lf 1153022669743390742) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 794649) (lf 8926265428) (lf 794649) (lf 794649)) (node (lf 4228341791) (lf 963865983540953134) (lf 4228341791) (lf 4228341791)) (node (lf 811043) (lf 124809066528794) (lf 811043) (lf 811043)) (node (lf 3326231) (lf 7010609521500759752752) (lf 3326231) (lf 3326231)))) (node (node (node (lf 204817) (lf 3490135) (lf 140751985475652) (lf 204817)) (node (lf 11745452195) (lf 17046683702) (lf 11745452195) (lf 11745452195)) (node (lf 14027399367) (lf 117653784674358) (lf 14027399367) (lf 14027399367)) (node (lf 16980484269) (lf 1022439173955239998) (lf 16980484269) (lf 16980484269))) (node (node (lf 7600842271574514024582) (lf 12080685108) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702701) (lf 918821190502891550) (lf 11879702701) (lf 11879702701)) (node (lf 122609439695047) (lf 113256140800078) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007157) (lf 972874286065123342) (lf 2007157) (lf 2007157))) (node (node (lf 14563877015) (lf 95666572099630) (lf 14563877015) (lf 14563877015)) (node (lf 101716906541208) (lf 837764095133827116) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311374549144) (lf 124809334849548) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358953151) (lf 7010591495007622332442) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88255274414891845003001860) (lf 94568603549726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866527) (lf 918833285130797108) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003056068993060733092) (lf 1044959919126413348) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211559) (lf 1153035865627951152) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646737) (lf 3506533) (lf 1646737) (lf 1646737)) (node (lf 97318390292645) (lf 125358016593996) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 1135033558256894006) (lf 13893214411) (lf 13893214411)) (node (lf 17114718415) (lf 1044959922079203408) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940557) (lf 688133) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 9371783745845017919518) (lf 12148170899) (lf 12148170899)) (node (lf 14027448525) (lf 6443188308) (lf 14027448525) (lf 14027448525)) (node (lf 1040503) (lf 1153025967741452302) (lf 1040503) (lf 1040503))) (node (node (lf 102264984453258) (lf 1135006071070359604) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399583387) (lf 1026915279752134700) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690034775) (lf 846758100450377748) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326211) (lf 990888686051000356) (lf 3326211) (lf 3326211))) (node (node (lf 30239724216359) (lf 98967589650476) (lf 30239724216359) (lf 30239724216359)) (node (lf 1597507) (lf 918833286473154612) (lf 1597507) (lf 1597507)) (node (lf 7047274597) (lf 1022420481317765168) (lf 7047274597) (lf 7047274597)) (node (lf 3391797) (lf 990896383974686776) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1153049060304551992) (lf 1138823)) (node (lf 7046766631) (lf 11677679662) (lf 7046766631) (lf 7046766631)) (node (lf 8412634141899923931268) (lf 963872580610506806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 614443) (lf 120958628094008) (lf 614443) (lf 614443))) (node (node (lf 13624369291) (lf 3424633) (lf 13624369291) (lf 13624369291)) (node (lf 34637904994343) (lf 138552827412566) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960662733) (lf 9371909862027747311674) (lf 130306960662733) (lf 130306960662733)) (node (lf 1153052362061512880) (lf 972878683977482252) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 99516071190675) (lf 837756401035460638) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 1035914782559698974) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232641372183) (lf 126450683084890) (lf 52232641372183) (lf 52232641372183)) (node (lf 1024123) (lf 7010456384819777716246) (lf 1024123) (lf 1024123))) (node (node (lf 122608365592731) (lf 927843786745823290) (lf 122608365592731) (lf 122608365592731)) (node (lf 103916399665325) (lf 7896044228741662457902) (lf 103916399665325) (lf 103916399665325)) (node (lf 122609976598687) (lf 1022439171270885398) (lf 122609976598687) (lf 122609976598687)) (node (lf 3293455) (lf 1153025969352065062) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1220741) (lf 3178833) (lf 990906279982137406) (lf 1220741)) (node (lf 15637881001) (lf 138550545711156) (lf 15637881001) (lf 15637881001)) (node (lf 8486430125394151096454) (lf 963883575726948406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693613) (lf 120958896332860) (lf 7315693613) (lf 7315693613))) (node (node (lf 81604190059559036492267526) (lf 3473791) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105904783) (lf 139654889193596) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232104534031) (lf 112156629172300) (lf 52232104534031) (lf 52232104534031)) (node (lf 2007219) (lf 7010438366023221690382) (lf 2007219) (lf 2007219))) (node (node (lf 963853893275631750) (lf 1035922481221517356) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730988573316399126) (lf 7600869300864496861228) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068487) (lf 1022401787203895308) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104127525053) (lf 1153024868766679062) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2617548835) (lf 139646903238740) (lf 2617548835) (lf 2617548835)) (node (lf 8523341879) (lf 8412679163596036030510) (lf 8523341879) (lf 8523341879)) (node (lf 1859747) (lf 1022408385884373028) (lf 1859747) (lf 1859747)) (node (lf 3277083) (lf 8191201142220318539824) (lf 3277083) (lf 3277083)))) (node (node (node (lf 79791760605869320014184452) (lf 3473755) (lf 140752253927494) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 117660227125306) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 1135024762163740726) (lf 14564270277) (lf 14564270277)) (node (lf 7449927759) (lf 124809335308356) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473615) (lf 1089590) (lf 3288473615) (lf 3288473615)) (node (lf 11879686289) (lf 86867458834462) (lf 11879686289) (lf 11879686289)) (node (lf 131405532684431) (lf 8412679181188222074958) (lf 131405532684431) (lf 131405532684431)) (node (lf 958517) (lf 7010591488410552565774) (lf 958517) (lf 958517))) (node (node (lf 1269787) (lf 1144009971924451374) (lf 1269787) (lf 1269787)) (node (lf 12416516248) (lf 918828888426643500) (lf 12416516248) (lf 12416516248)) (node (lf 12765696389844703002698) (lf 1022413881966198798) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 140204310257855) (lf 1153022670011826202) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 99517413499043) (lf 102265185058846) (lf 99517413499043) (lf 99517413499043)) (node (lf 139650796044446) (lf 98962489393204) (lf 139650796044446) (lf 139650796044446)) (node (lf 108203214782563847118798918) (lf 1022420480646676518) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244331) (lf 999920075367235632) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7379454317793767374980) (lf 3457383) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460059277) (lf 13825114190) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197963) (lf 7896125300132025040954) (lf 13893197963) (lf 13893197963)) (node (lf 17248936145) (lf 17181728984) (lf 17248936145) (lf 17248936145))) (node (node (lf 1812111379) (lf 1089626) (lf 1812111379) (lf 1812111379)) (node (lf 31339638579221) (lf 8486421095098641645598) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432137) (lf 139646433181780) (lf 14027432137) (lf 14027432137)) (node (lf 8523800679) (lf 999920073085534222) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228112411) (lf 113258623778870) (lf 4228112411) (lf 4228112411)) (node (lf 9224227824150620029098) (lf 9298194935630231552044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690001999) (lf 1022431474555158548) (lf 53332690001999) (lf 53332690001999)) (node (lf 3383707) (lf 972878685588095012) (lf 3383707) (lf 3383707))) (node (node (lf 88858040197222780681601030) (lf 113261241024556) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624713411) (lf 98962086985780) (lf 13624713411) (lf 13624713411)) (node (lf 13282128667113555558440) (lf 124809335144496) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408183) (lf 990899682509619256) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 972891881070002232) (lf 155655)) (node (lf 127004935774371) (lf 125355869110316) (lf 127004935774371) (lf 127004935774371)) (node (lf 8338874188302428700867) (lf 963869282746941492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1049465172316979368) (lf 140754334122032) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812062219) (lf 3457387) (lf 1812062219) (lf 1812062219)) (node (lf 130304812916909) (lf 138552290541646) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928820162573) (lf 927843784262795322) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248919761) (lf 1044959923018727518) (lf 17248919761) (lf 17248919761))) (node (node (lf 12013707411) (lf 15301640199) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 86867861733406) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107603027) (lf 1135033558256894036) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 1153018271562596372) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228112399) (lf 8926216246) (lf 4228112399) (lf 4228112399)) (node (lf 1548349) (lf 918829986595913774) (lf 1548349) (lf 1548349)) (node (lf 69825498701855) (lf 140752723279892) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293449) (lf 972881984123027492) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3342661) (lf 1153030368875036732) (lf 1597579)) (node (lf 7046832169) (lf 139649654702126) (lf 7046832169) (lf 7046832169)) (node (lf 47834058006599) (lf 1135009369000722486) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941675) (lf 140749837393976) (lf 1941675) (lf 1941675))) (node (node (lf 9887797121270329483268) (lf 3375485) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91277957943850287122169870) (lf 16912449626) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629901) (lf 1026922976333529146) (lf 130306960629901) (lf 130306960629901)) (node (lf 974947) (lf 990896381021896716) (lf 974947) (lf 974947))) (node (node (lf 98966248267908) (lf 810742494416699397) (lf 98966248267908) (lf 98966248267908)) (node (lf 9002857885867424645268) (lf 9371972897029367824414) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 1144040757645852762) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089211) (lf 7010555464011580047382) (lf 2089211) (lf 2089211))) (node (node (lf 855771350710796430) (lf 1135009369605242938) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1135011022429913260) (lf 9371783754641110941742) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139652943757470) (lf 828747000475746330) (lf 139652943757470) (lf 139652943757470)) (node (lf 3277077) (lf 140752253665318) (lf 3277077) (lf 3277077)))) (node (node (node (lf 319495) (lf 3391829) (lf 140751985426494) (lf 319495)) (node (lf 3959775267) (lf 688182) (lf 3959775267) (lf 3959775267)) (node (lf 4899528773) (lf 1144027563506122806) (lf 4899528773) (lf 4899528773)) (node (lf 2072813) (lf 140750105632828) (lf 2072813) (lf 2072813))) (node (node (lf 113810124955787) (lf 11543085061) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959783715651726) (lf 9297942726354516951070) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858300615) (lf 1026932871938179148) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056419) (lf 6789095451536813932558) (lf 2056419) (lf 2056419))) (node (node (lf 204823) (lf 95666437537838) (lf 204823) (lf 204823)) (node (lf 3825655849) (lf 918828887084285996) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571222) (lf 846753702403866636) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089087) (lf 140751985098774) (lf 2089087) (lf 2089087))) (node (node (lf 12013854883) (lf 126452897726560) (lf 12013854883) (lf 12013854883)) (node (lf 69823216705591) (lf 1135002771931217966) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076771388835266596) (lf 1022421580024102948) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326241) (lf 1153025970023153712) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1646727) (lf 3408225) (lf 1044956073788506192) (lf 1646727)) (node (lf 26941055082509) (lf 138550948364346) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 139646433181750) (lf 1663051) (lf 1663051)) (node (lf 1958119) (lf 124809066889286) (lf 1958119) (lf 1958119))) (node (node (lf 401425) (lf 12482723847) (lf 401425) (lf 401425)) (node (lf 3959873587) (lf 1144001175226859550) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092016033906830) (lf 1035941170838765646) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852564533) (lf 972880883134988302) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404368998033136959498) (lf 918833285130780679) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 94905178124558541550665770) (lf 1135001672419541036) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16913244364) (lf 1022431474152505358) (lf 16913244364) (lf 16913244364)) (node (lf 9408965512754617893054) (lf 999917874867585050) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229502117) (lf 10603937822) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228325425) (lf 7896044232040197341236) (lf 4228325425) (lf 4228325425)) (node (lf 128108608413863) (lf 124809066627110) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408175) (lf 7010609525898806263864) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548875) (lf 3522875) (lf 999917876880851000) (lf 548875)) (node (lf 1035920284480454790) (lf 98967723868206) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 55531042054213) (lf 1026919677798645812) (lf 55531042054213) (lf 55531042054213)) (node (lf 892971) (lf 1022424879901212728) (lf 892971) (lf 892971))) (node (node (lf 10403029131) (lf 3391859) (lf 10403029131) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 786516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301387) (lf 102260621869114) (lf 121510062301387) (lf 121510062301387)) (node (lf 17248886961) (lf 972867688861040652) (lf 17248886961) (lf 17248886961))) (node (node (lf 14161207443) (lf 15435874311) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995749) (lf 9371909846634584522782) (lf 103915996995749) (lf 103915996995749)) (node (lf 117661905731730) (lf 1026938369496268886) (lf 117661905731730) (lf 117661905731730)) (node (lf 139654554501334) (lf 1153024868632461332) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 52228882915351) (lf 126450682740743) (lf 52228882915351) (lf 52228882915351)) (node (lf 33539064504365) (lf 95663551856686) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451407) (lf 1022418280549646358) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 990888686185218086) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 999917877149286460) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 113261777895476) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821732469624815622) (lf 963882476215304246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859787) (lf 1022424880169648188) (lf 1859787) (lf 1859787))) (node (node (lf 918813498284261508) (lf 3473789) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015240155307) (lf 16912449632) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707854109071898132620) (lf 9371972912422530613306) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811059) (lf 140751985016844) (lf 811059) (lf 811059))) (node (node (lf 84023517438318590189256710) (lf 837764097616855084) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772698647) (lf 7895990184446622285868) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 1144052852273938528) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020088513050675347516) (lf 7010591492808599076886) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 999903581552427150) (lf 113258623828046) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1564735) (lf 927837186790375470) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 1022424877887946778) (lf 827491) (lf 827491)) (node (lf 3227927) (lf 990893084902883376) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1368199) (lf 3408215) (lf 972891881875308612) (lf 1368199)) (node (lf 11611234467) (lf 15301640246) (lf 11611234467) (lf 11611234467)) (node (lf 7047028805) (lf 126450682986550) (lf 7047028805) (lf 7047028805)) (node (lf 15906676941) (lf 1022431477373730878) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600770206283894702214) (lf 11678031918) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288719405) (lf 810734800788160542) (lf 3288719405) (lf 3288719405)) (node (lf 114912858267791) (lf 9371981929517390020684) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859763) (lf 1153006176531857422) (lf 1859763) (lf 1859763))) (node (node (lf 466969) (lf 95666437783598) (lf 466969) (lf 466969)) (node (lf 466997) (lf 1144008871808253996) (lf 466997) (lf 466997)) (node (lf 14564376776) (lf 1022425976460066828) (lf 14564376776) (lf 14564376776)) (node (lf 14093884496544365527102) (lf 1153043560464629782) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 55528894341157) (lf 1144039658738401380) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216607263) (lf 9371972905825460846638) (lf 69823216607263) (lf 69823216607263)) (node (lf 9003074085041039229124) (lf 124809066610724) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260709) (lf 972891880533131312) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646725) (lf 3391845) (lf 1044957174105440350) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 117661435084876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107553867) (lf 1035953265466703926) (lf 6107553867) (lf 6107553867)) (node (lf 17114718439) (lf 140752723689542) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456911) (lf 13690830855) (lf 11879456911) (lf 11879456911)) (node (lf 3959840787) (lf 837756398149779486) (lf 3959840787) (lf 3959840787)) (node (lf 101553310987325458780586000) (lf 117653784674388) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16443547829) (lf 972881982646632462) (lf 16443547829) (lf 16443547829))) (node (node (lf 86871821664394) (lf 98964972765236) (lf 86871821664394) (lf 86871821664394)) (node (lf 105016045559979) (lf 94564443177004) (lf 105016045559979) (lf 105016045559979)) (node (lf 16913244364) (lf 1022408384810631188) (lf 16913244364) (lf 16913244364)) (node (lf 3195139) (lf 6789194542823244169252) (lf 3195139) (lf 3195139))) (node (node (lf 8412526040113556504708) (lf 138549069316126) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 499761) (lf 918833285667848244) (lf 499761) (lf 499761)) (node (lf 9076843046387410583718) (lf 140752723427366) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260721) (lf 8191201146618365050936) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1044956072177893432) (lf 1204357)) (node (lf 2751782949) (lf 113261375242286) (lf 2751782949) (lf 2751782949)) (node (lf 125907840311491) (lf 918836583665713206) (lf 125907840311491) (lf 125907840311491)) (node (lf 909355) (lf 124809066774584) (lf 909355) (lf 909355))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 17046683732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849485) (lf 963872580879171642) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153052362330144944) (lf 990888684440387596) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1220629) (lf 17046683653) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1134993975838195742) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 8486529212276024311894) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693418338862825528) (lf 140752253517844) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 122606218076311) (lf 139646903238710) (lf 122606218076311) (lf 122606218076311)) (node (lf 8389107765) (lf 1135002771930923054) (lf 8389107765) (lf 8389107765)) (node (lf 69825364418591) (lf 1022431474689376278) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211535) (lf 1153022670817132582) (lf 3211535) (lf 3211535)))) (node (node (node (lf 303109) (lf 3490125) (lf 1153049060572987452) (lf 303109)) (node (lf 15637749925) (lf 12080382004) (lf 15637749925) (lf 15637749925)) (node (lf 127007486173379) (lf 1135019264605519926) (lf 127007486173379) (lf 127007486173379)) (node (lf 9224444023323630321834) (lf 1022431477239513148) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 139653278580836) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232238784583) (lf 7896134317226884448332) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056437) (lf 6493929531958414721038) (lf 2056437) (lf 2056437))) (node (node (lf 118208171532435) (lf 963864887183458348) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 810742494550982700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631495) (lf 1022395190134030348) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304224719069) (lf 972880883671859222) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 794641) (lf 125353251864660) (lf 794641) (lf 794641)) (node (lf 8523341883) (lf 1135002771931168814) (lf 8523341883) (lf 8523341883)) (node (lf 1876195) (lf 124809334964250) (lf 1876195) (lf 1876195)) (node (lf 3162395) (lf 7231970450385677025328) (lf 3162395) (lf 3162395)))) (node (node (node (lf 335889) (lf 3359067) (lf 140752253911108) (lf 335889)) (node (lf 12550791339) (lf 112162668904506) (lf 12550791339) (lf 12550791339)) (node (lf 14564270279) (lf 117654187327542) (lf 14564270279) (lf 14564270279)) (node (lf 15906480301) (lf 1022425980218163268) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 12080021511) (lf 1187857) (lf 1187857)) (node (lf 11879702697) (lf 927828389891850270) (lf 11879702697) (lf 11879702697)) (node (lf 113813078204559) (lf 1135020364117213262) (lf 113813078204559) (lf 113813078204559)) (node (lf 1024117) (lf 990888684574605326) (lf 1024117) (lf 1024117))) (node (node (lf 12416393365) (lf 1026916381478387758) (lf 12416393365) (lf 12416393365)) (node (lf 12416614568) (lf 9297996777246626889772) (lf 12416614568) (lf 12416614568)) (node (lf 119311374549144) (lf 1022439170599796748) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358887615) (lf 972878684917006362) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88255274414894044026257412) (lf 95668115193886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200551768223) (lf 98961684086836) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003074083391570215076) (lf 140752723410980) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227943) (lf 120960776011824) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384601) (lf 3359079) (lf 1384601) (lf 1384601)) (node (lf 103915728511147) (lf 126457528238156) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980291) (lf 1144040757645852726) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 15235514584) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027202705) (lf 688135) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 918821191039942686) (lf 12550824099) (lf 12550824099)) (node (lf 114912858316945) (lf 125351037190228) (lf 114912858316945) (lf 114912858316945)) (node (lf 974951) (lf 120960775733262) (lf 974951) (lf 974951))) (node (node (lf 1302559) (lf 1144013270325116980) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 1035922479141093420) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034767) (lf 1022420479438716948) (lf 53332690034767) (lf 53332690034767)) (node (lf 3416479) (lf 1153018272636338212) (lf 3416479) (lf 3416479))) (node (node (lf 56628540153895) (lf 11543167020) (lf 56628540153895) (lf 56628540153895)) (node (lf 4765294659) (lf 8412634130898297126964) (lf 4765294659) (lf 4765294659)) (node (lf 7047274537) (lf 1022424879364341808) (lf 7047274537) (lf 7047274537)) (node (lf 3424565) (lf 8191210153817619808312) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 972881985733640252) (lf 1204359)) (node (lf 3288670245) (lf 11677728814) (lf 3288670245) (lf 3288670245)) (node (lf 1026930679425286276) (lf 102260621656118) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 109412288176133264657432618) (lf 999900280601165880) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 139652339056726) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301325) (lf 102261024571450) (lf 121510062301325) (lf 121510062301325)) (node (lf 1153051262549885104) (lf 1153022669072302092) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 810731505810817156) (lf 86870344761374) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 1134993975838244894) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672326) (lf 138546787385434) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1040507) (lf 990876590483390486) (lf 1040507) (lf 1040507))) (node (node (lf 105014031999119) (lf 102263507550266) (lf 105014031999119) (lf 105014031999119)) (node (lf 139100906021045) (lf 837765194242801710) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579551) (lf 1044959918186889238) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326223) (lf 972891879862042662) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1351813) (lf 3244369) (lf 8191291221909447508030) (lf 1351813)) (node (lf 1400875) (lf 139650057355316) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 113255738097718) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501005) (lf 999902478013808700) (lf 8389501005) (lf 8389501005))) (node (node (lf 81605370651179753903570950) (lf 3506559) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015105872015) (lf 774706003769131038) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104501263) (lf 1135019264605585484) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056439) (lf 972859992413749262) (lf 2056439) (lf 2056439))) (node (node (lf 963857191877664902) (lf 1135001673023848492) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1515577) (lf 810742496564248620) (lf 1515577) (lf 1515577)) (node (lf 135804653068439) (lf 1022407284762116108) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445872513900345131228) (lf 1153025968278323222) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2885984291) (lf 117656804655190) (lf 2885984291) (lf 2885984291)) (node (lf 4228243487) (lf 8486466139891008454702) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 1022413883442593828) (lf 1876069) (lf 1876069)) (node (lf 3178785) (lf 1153024870511509552) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1106053) (lf 3490139) (lf 1153043563685855302) (lf 1106053)) (node (lf 6862972516324592599178) (lf 12482986042) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012101) (lf 6443188278) (lf 15638012101) (lf 15638012101)) (node (lf 7449927727) (lf 1022439174357893188) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957263) (lf 442375) (lf 5435957263) (lf 5435957263)) (node (lf 797232803100295312) (lf 86867861487646) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8781650092566125297862) (lf 9371909873022863589454) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389566565) (lf 990893082621181966) (lf 8389566565) (lf 8389566565))) (node (node (lf 50031738740763) (lf 98964972421172) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716906541208) (lf 9298077842039919706156) (lf 101716906541208) (lf 101716906541208)) (node (lf 12765696389844703002650) (lf 1022418280012775438) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140203773386943) (lf 972880883940294682) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125905692565667) (lf 112160789856286) (lf 125905692565667) (lf 125905692565667)) (node (lf 139650795946142) (lf 1035926877187260468) (lf 139650795946142) (lf 139650795946142)) (node (lf 108203214782563847118798886) (lf 1022421580158320678) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391789) (lf 1044956071641022512) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1138699) (lf 3539303) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 117661569302606) (lf 103915728511141) (lf 103915728511141)) (node (lf 927853687049044106) (lf 918836584605384762) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17248936113) (lf 124809469722718) (lf 17248936113) (lf 17248936113))) (node (node (lf 3422724115) (lf 1106010) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286629) (lf 927828390697353246) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027432081) (lf 125351037239380) (lf 14027432081) (lf 14027432081)) (node (lf 8523800663) (lf 1044956069359321102) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375596059) (lf 113254932594695) (lf 6375596059) (lf 6375596059)) (node (lf 9224227824150620029082) (lf 7896017207143898185774) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 124809066479636) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178761) (lf 990893084097576996) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 11543412780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161584323) (lf 98962489638964) (lf 14161584323) (lf 14161584323)) (node (lf 15638257893) (lf 1044959919931719728) (lf 15638257893) (lf 15638257893)) (node (lf 3424567) (lf 1153029269094957112) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548871) (lf 3440955) (lf 990906279579484216) (lf 548871)) (node (lf 127005338427555) (lf 126455380754476) (lf 127005338427555) (lf 127005338427555)) (node (lf 1613893) (lf 98962489688116) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 846777891659677752) (lf 909421) (lf 909421))) (node (node (lf 5033287691) (lf 3285391) (lf 5033287691) (lf 5033287691)) (node (lf 130304007577741) (lf 139651802185806) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124497688531386436) (lf 9298086856935755857978) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17248919729) (lf 140752723886174) (lf 17248919729) (lf 17248919729))) (node (node (lf 14161191059) (lf 15301927012) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 1134993975838146590) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107619411) (lf 1144040757645852756) (lf 6107619411) (lf 6107619411)) (node (lf 17114783975) (lf 6936804515414115024916) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375596047) (lf 9060483126) (lf 6375596047) (lf 6375596047)) (node (lf 4094124085) (lf 927837185984872494) (lf 4094124085) (lf 4094124085)) (node (lf 52232909938767) (lf 1022401787874983958) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326217) (lf 972891879727824932) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3162439) (lf 972891881338437692) (lf 1335443)) (node (lf 7046897705) (lf 12080037940) (lf 7046897705) (lf 7046897705)) (node (lf 56630687948871) (lf 1144016568389681206) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958115) (lf 855787289937690684) (lf 1958115) (lf 1958115))) (node (node (lf 112711552835723) (lf 3391869) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122137102) (lf 17046683738) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898132676) (lf 1035930175722487866) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974931) (lf 1153025967607234572) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 810742499852582956) (lf 1237015) (lf 1237015)) (node (lf 31339772796951) (lf 9298194927933650157598) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748119) (lf 1144052852273938522) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056379) (lf 972874286601994262) (lf 2056379) (lf 2056379))) (node (node (lf 999886538786652302) (lf 1144016568860000314) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 138551150198964) (lf 918829987132964910) (lf 138551150198964) (lf 138551150198964)) (node (lf 139652943691934) (lf 846761398985261082) (lf 139652943691934) (lf 139652943691934)) (node (lf 3326229) (lf 1153043561538371622) (lf 3326229) (lf 3326229)))) (node (node (node (lf 581639) (lf 3424597) (lf 999920076306759742) (lf 581639)) (node (lf 3959775243) (lf 14362001462) (lf 3959775243) (lf 3959775243)) (node (lf 5436416071) (lf 117653516222518) (lf 5436416071) (lf 5436416071)) (node (lf 1941709) (lf 140752723607612) (lf 1941709) (lf 1941709))) (node (node (lf 113811198697611) (lf 11543814188) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781505959783715618958) (lf 9371729702649489375262) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609573945547) (lf 1035940071327137868) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056403) (lf 7010456380421731205134) (lf 2056403) (lf 2056403))) (node (node (lf 3825410071) (lf 837765197128482862) (lf 3825410071) (lf 3825410071)) (node (lf 3825655833) (lf 94564040228908) (lf 3825655833) (lf 3825655833)) (node (lf 9076770979996205891734) (lf 1022420478901846028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544902529118) (lf 999920073622405142) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013887651) (lf 139647037456480) (lf 12013887651) (lf 12013887651)) (node (lf 69823216705583) (lf 1035923578652721198) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307766132901) (lf 1022424878559035428) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178789) (lf 990899681972748336) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1187973) (lf 3490145) (lf 122060556402782) (lf 1187973)) (node (lf 33538393350157) (lf 139650460008506) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 125351037239350) (lf 5302231115) (lf 5302231115)) (node (lf 2089199) (lf 124809335324742) (lf 2089199) (lf 2089199))) (node (node (lf 663569) (lf 12483354682) (lf 663569) (lf 663569)) (node (lf 3691405347) (lf 7527109338470707314718) (lf 3691405347) (lf 3691405347)) (node (lf 1712209) (lf 1135020364117311566) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 990895281644470286) (lf 7852433461) (lf 7852433461))) (node (node (lf 102815008776339) (lf 927840488210939956) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124558541550665754) (lf 963864884700430380) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810636) (lf 124809334865934) (lf 1810636) (lf 1810636)) (node (lf 17249067261) (lf 140751985131546) (lf 17249067261) (lf 17249067261))) (node (node (lf 6641602578041397330052) (lf 10603986974) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516153) (lf 837768492777685044) (lf 516153) (lf 516153)) (node (lf 9076870068535266394310) (lf 124809335062566) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440943) (lf 7231970454783723536440) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 1044953873154637880) (lf 286739)) (node (lf 1035923583082487942) (lf 11677384750) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 55531042086981) (lf 1035926877187604532) (lf 55531042086981) (lf 55531042086981)) (node (lf 909411) (lf 1022425979412856888) (lf 909411) (lf 909411))) (node (node (lf 11476770955) (lf 3424627) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 15301640276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 102261024522298) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638077617) (lf 1153011673955860492) (lf 15638077617) (lf 15638077617))) (node (node (lf 12013756563) (lf 15436144742) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995733) (lf 86867861782558) (lf 103915996995733) (lf 103915996995733)) (node (lf 46734814781461) (lf 1144031961552732246) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716105818216) (lf 7305766418486741418004) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 52228882882575) (lf 138546787041285) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570860085) (lf 95663954509870) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909873183) (lf 846759199962005526) (lf 52232909873183) (lf 52232909873183)) (node (lf 3260685) (lf 1153018272770555942) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3293511) (lf 140751985410108) (lf 1089541)) (node (lf 15637749927) (lf 12080283700) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821735768159698950) (lf 112156226453558) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859755) (lf 891816086956720188) (lf 1859755) (lf 1859755))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524510351) (lf 17046683744) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 9298194943326812946490) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 679987) (lf 140752253452300) (lf 679987) (lf 679987))) (node (node (lf 84023517546404981246148614) (lf 918828890909671468) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 783720899605282860) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 9371981942711529554020) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436586065756220) (lf 972878684648570902) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 253969) (lf 113258758144078) (lf 253969) (lf 253969)) (node (lf 4228341815) (lf 927837187193028654) (lf 4228341815) (lf 4228341815)) (node (lf 843875) (lf 1022425977399590938) (lf 843875) (lf 843875)) (node (lf 3277079) (lf 8191183127821809025072) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1630343) (lf 3424599) (lf 120960776175684) (lf 1630343)) (node (lf 12550774955) (lf 15435874358) (lf 12550774955) (lf 12550774955)) (node (lf 7047094345) (lf 138546787287094) (lf 7047094345) (lf 7047094345)) (node (lf 15906676909) (lf 118760007295038) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842263877932630150) (lf 11678048302) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3288702993) (lf 8412526032412612132894) (lf 3288702993) (lf 3288702993)) (node (lf 122609573945487) (lf 9372081008709192351820) (lf 122609573945487) (lf 122609573945487)) (node (lf 1728691) (lf 990883187016384526) (lf 1728691) (lf 1728691))) (node (node (lf 10268893333) (lf 95666437832750) (lf 10268893333) (lf 10268893333)) (node (lf 466985) (lf 7527109346167288709164) (lf 466985) (lf 466985)) (node (lf 119311374549144) (lf 1022431474018287628) (lf 119311374549144) (lf 119311374549144)) (node (lf 115457101795695841518534718) (lf 972874286870429722) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88253503491431971867082756) (lf 1144040758115811430) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911243935) (lf 9298194936729743179822) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003074085041039229092) (lf 124809335046180) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309861) (lf 990906279042613296) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253521) (lf 3424613) (lf 140752388325470) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 13690945612) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107521091) (lf 1135032458745249846) (lf 6107521091) (lf 6107521091)) (node (lf 16040911055) (lf 124809066971216) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940559) (lf 13825064965) (lf 14026940559) (lf 14026940559)) (node (lf 12550840499) (lf 837756398552432670) (lf 12550840499) (lf 12550840499)) (node (lf 12396576851988690042896) (lf 117654187327572) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 138554908639412) (lf 990896381156114446) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 102265185853586) (lf 1026919680013271092) (lf 102265185853586) (lf 102265185853586)) (node (lf 105016045559963) (lf 1035922479141044268) (lf 105016045559963) (lf 105016045559963)) (node (lf 16913244364) (lf 1022413882368851988) (lf 16913244364) (lf 16913244364)) (node (lf 3260675) (lf 7231916400593078714404) (lf 3260675) (lf 3260675))) (node (node (lf 8412526040113757855876) (lf 139648580960286) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 466993) (lf 7896125296833490157620) (lf 466993) (lf 466993)) (node (lf 9076870067985174806694) (lf 1022418282294476848) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309873) (lf 1153024871048380472) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 140752253812792) (lf 1335429)) (node (lf 3288670247) (lf 11677630510) (lf 3288670247) (lf 3288670247)) (node (lf 125907840344261) (lf 927843783054671926) (lf 125907840344261) (lf 125907840344261)) (node (lf 811083) (lf 120958627897400) (lf 811083) (lf 811083))) (node (node (lf 13624270987) (lf 3375481) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 14362034262) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301381) (lf 963872581281824826) (lf 121510062301381) (lf 121510062301381)) (node (lf 1071986469257216176) (lf 1153018271025725452) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10182836929063844724740) (lf 17046757502) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025301) (lf 1144001175227154462) (lf 134702591025301) (lf 134702591025301)) (node (lf 1531287650685190164) (lf 9372081014206750490710) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 206716105719864) (lf 1153043560330412052) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 105014032031887) (lf 139647037456438) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389107757) (lf 1144009971319881774) (lf 8389107757) (lf 8389107757)) (node (lf 69825364353055) (lf 124809066496022) (lf 69825364353055) (lf 69825364353055)) (node (lf 3244303) (lf 7010609516003201613862) (lf 3244303) (lf 3244303)))) (node (node (node (lf 565253) (lf 3457359) (lf 990899682912272446) (lf 565253)) (node (lf 12416589993) (lf 125356405981236) (lf 12416589993) (lf 12416589993)) (node (lf 127008023109831) (lf 1144026463994478646) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501029) (lf 118759873077308) (lf 8389501029) (lf 8389501029))) (node (node (lf 43433863553039) (lf 3408255) (lf 43433863553039) (lf 43433863553039)) (node (lf 131404458762415) (lf 138553901154406) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535523106831) (lf 963882476215369804) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007267) (lf 6789077437138304417806) (lf 2007267) (lf 2007267))) (node (node (lf 711652314142883974) (lf 94566926204972) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104703966975552176150) (lf 6862999537914772619308) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122609976631447) (lf 1022398488668962828) (lf 122609976631447) (lf 122609976631447)) (node (lf 141304224522429) (lf 990895282181341206) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1297089471254298640) (lf 126452763508820) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 4228309039) (lf 963865983809404974) (lf 4228309039) (lf 4228309039)) (node (lf 1892579) (lf 1022439171539320858) (lf 1892579) (lf 1892579)) (node (lf 3195163) (lf 972880885416689712) (lf 3195163) (lf 3195163)))) (node (node (node (lf 598033) (lf 3391835) (lf 120960776192070) (lf 598033)) (node (lf 11745452171) (lf 113262180548666) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 1026938369496236086) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 1022431477776384068) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 12080701492) (lf 1140973581) (lf 1140973581)) (node (lf 11879702673) (lf 86867056181278) (lf 11879702673) (lf 11879702673)) (node (lf 122609439694991) (lf 963883575995449422) (lf 122609439694991) (lf 122609439694991)) (node (lf 958565) (lf 1153018271159943182) (lf 958565) (lf 958565))) (node (node (lf 14563877013) (lf 1035923580733145134) (lf 14563877013) (lf 14563877013)) (node (lf 12416614552) (lf 9371783753541599313964) (lf 12416614552) (lf 12416614552)) (node (lf 14564262040) (lf 1044959917515800588) (lf 14564262040) (lf 14564262040)) (node (lf 141304358756543) (lf 990893083426488346) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88255274414894044227608580) (lf 98966650126366) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 105015844126878) (lf 963869282075590708) (lf 105015844126878) (lf 105015844126878)) (node (lf 1892455) (lf 1022418281623388198) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 999917876343980080) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1646745) (lf 3408231) (lf 1646745) (lf 1646745)) (node (lf 97318390292621) (lf 138552156323916) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 1144052852273938486) (lf 13758980235) (lf 13758980235)) (node (lf 16040714415) (lf 124809469689950) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 1106004) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 918821191845249054) (lf 12550824083) (lf 12550824083)) (node (lf 14027448521) (lf 126450683035732) (lf 14027448521) (lf 14027448521)) (node (lf 974935) (lf 999917874062278670) (lf 974935) (lf 974935))) (node (node (lf 2080595991) (lf 102263507337270) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276699) (lf 1135001672419639340) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 1022424877485293588) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 6936804524210208047140) (lf 3514795) (lf 3514795))) (node (node (lf 30239724199971) (lf 102266124582956) (lf 30239724199971) (lf 30239724199971)) (node (lf 5033730115) (lf 927840485727911988) (lf 5033730115) (lf 5033730115)) (node (lf 7047258185) (lf 1022431476434206768) (lf 7047258185) (lf 7047258185)) (node (lf 3522869) (lf 1153025970560024632) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1153025970828460092) (lf 1335431)) (node (lf 3825541157) (lf 125356003328046) (lf 3825541157) (lf 3825541157)) (node (lf 1026932878448541828) (lf 102261024309302) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958125) (lf 1044959920468590648) (lf 1958125) (lf 1958125))) (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 34637904994319) (lf 786522) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323533) (lf 1026922976333479994) (lf 130306155323533) (lf 130306155323533)) (node (lf 974965) (lf 972880883000770572) (lf 974965) (lf 974965))) (node (node (lf 83572884127876) (lf 1026907585385365534) (lf 83572884127876) (lf 83572884127876)) (node (lf 9002857885867424759956) (lf 1144001175227203614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672278) (lf 139646433230938) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007707) (lf 8191048005539336503318) (lf 1007707) (lf 1007707))) (node (node (lf 122606218043535) (lf 963872583764852794) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021037) (lf 837765194645454894) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699514015) (lf 1022407285701640218) (lf 140202699514015) (lf 140202699514015)) (node (lf 3178773) (lf 120960775929894) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1613957) (lf 3260753) (lf 120960776126526) (lf 1613957)) (node (lf 3154485291) (lf 12482723894) (lf 3154485291) (lf 3154485291)) (node (lf 8486466157489772093574) (lf 113256140750902) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389500973) (lf 1022439173821022268) (lf 8389500973) (lf 8389500973))) (node (node (lf 113810124972175) (lf 3539327) (lf 113810124972175) (lf 113810124972175)) (node (lf 7010555477762724118670) (lf 9297933719155262193694) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465414) (lf 1144026463994544204) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023651) (lf 990874390923231246) (lf 2023651) (lf 2023651))) (node (node (lf 963857191810515078) (lf 1144008872278605868) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825655861) (lf 7896017206044386557996) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 1022408384273760268) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345131196) (lf 972891878788300822) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11208532131) (lf 1026938371710943318) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 9298122879135705120814) (lf 8523341871) (lf 8523341871)) (node (lf 57731139018789) (lf 1022418281489170468) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211553) (lf 972881984928333872) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1187975) (lf 3539291) (lf 120960776274000) (lf 1187975)) (node (lf 1417261) (lf 12483035194) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 125351037190198) (lf 14564335817) (lf 14564335817)) (node (lf 8523735119) (lf 1044959921273897028) (lf 8523735119) (lf 8523735119))) (node (node (lf 139277) (lf 1105974) (lf 139277) (lf 139277)) (node (lf 1466419) (lf 1026907583170396190) (lf 1466419) (lf 1466419)) (node (lf 8781587041621250719886) (lf 113256140849230) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566549) (lf 8191183109130111352846) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738707987) (lf 837768495663366196) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 927836087681400876) (lf 1531963) (lf 1531963)) (node (lf 12765696389844702937114) (lf 846754801915494414) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445881521099734106334) (lf 1153024869035114522) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229436579) (lf 113260301500446) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228358201) (lf 1135006070465806388) (lf 4228358201) (lf 4228358201)) (node (lf 108203214782563297027211302) (lf 1022424878693253158) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440941) (lf 140752253747248) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1006739467) (lf 3260777) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 13825163342) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 918836585008037946) (lf 1679437) (lf 1679437)) (node (lf 16040730801) (lf 127558584336488) (lf 16040730801) (lf 16040730801))) (node (node (lf 1812127763) (lf 1089632) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286613) (lf 927828391100006430) (lf 33538930286613) (lf 33538930286613)) (node (lf 941365585509941392) (lf 126450683084884) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800631) (lf 140752253468686) (lf 8523800631) (lf 8523800631))) (node (node (lf 2080563215) (lf 5637586949) (lf 2080563215) (lf 2080563215)) (node (lf 9224227824150619963546) (lf 810743596881182766) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690001951) (lf 124809334915092) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211529) (lf 1153022670682914852) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120682653817520134) (lf 117659287601196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624729795) (lf 1026919677798547508) (lf 13624729795) (lf 13624729795)) (node (lf 15638257833) (lf 140749300326448) (lf 15638257833) (lf 15638257833)) (node (lf 3473719) (lf 972886383511781432) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155659) (lf 3473723) (lf 1153035866164822072) (lf 155659)) (node (lf 783718705347707014) (lf 138550008840236) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 55531042021443) (lf 1026919677798596660) (lf 55531042021443) (lf 55531042021443)) (node (lf 893027) (lf 1022420481854636088) (lf 893027) (lf 893027))) (node (node (lf 5033385995) (lf 3482023) (lf 5033385995) (lf 5033385995)) (node (lf 103915460010125) (lf 14362001492) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124496039062568972) (lf 9371873833230728282170) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906513073) (lf 140753059471464) (lf 15906513073) (lf 15906513073))) (node (node (lf 10403111059) (lf 15435874309) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740197) (lf 963857187716382750) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134467) (lf 1144052852273938516) (lf 14430134467) (lf 14430134467)) (node (lf 17114783959) (lf 990893083023835156) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375858207) (lf 125353251864630) (lf 6375858207) (lf 6375858207)) (node (lf 4094124077) (lf 95663149203502) (lf 4094124077) (lf 4094124077)) (node (lf 69825364451415) (lf 1022407285433204758) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178765) (lf 999917875538673700) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3211591) (lf 1153035866433257532) (lf 1597587)) (node (lf 11342766245) (lf 102266661453876) (lf 11342766245) (lf 11342766245)) (node (lf 98530627489893313900199942) (lf 927853678659469366) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958091) (lf 1022421581634715708) (lf 1958091) (lf 1958091))) (node (node (lf 112711552868493) (lf 3416479) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943849737030778894) (lf 15301640288) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8117504253868195217548) (lf 1135009369001033786) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974899) (lf 972891878117212172) (lf 974899) (lf 974899))) (node (node (lf 47832447049751) (lf 810742494416699399) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930791) (lf 6641611587432091074604) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881991) (lf 1135032458745249888) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072701) (lf 1153018271696814102) (lf 2072701) (lf 2072701))) (node (node (lf 999903581552459926) (lf 112159112200268) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 138551150198956) (lf 918829987938271278) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510338129) (lf 1022420479841370138) (lf 6510338129) (lf 6510338129)) (node (lf 3162391) (lf 7231952435987167510576) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1171591) (lf 3490133) (lf 140752253861950) (lf 1171591)) (node (lf 90067113590792198824411146) (lf 737334) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047028807) (lf 6040485942) (lf 7047028807) (lf 7047028807)) (node (lf 1941677) (lf 140754334220348) (lf 1941677) (lf 1941677))) (node (node (lf 113811198828687) (lf 11543085063) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959233624260750) (lf 810734797969588254) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858300559) (lf 1135019264605683788) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056371) (lf 990876589946519566) (lf 2056371) (lf 2056371))) (node (node (lf 204821) (lf 918829990421299246) (lf 204821) (lf 204821)) (node (lf 466999) (lf 94564442882092) (lf 466999) (lf 466999)) (node (lf 9076798002144061472918) (lf 1022421578413490188) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884496544902529086) (lf 1044956069896192022) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8338730055520019054755) (lf 1035953267547095140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705567) (lf 1135002771931267118) (lf 69823216705567) (lf 69823216705567)) (node (lf 134705812644005) (lf 1022425978070679588) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195173) (lf 1153029268558086192) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253509) (lf 3514795) (lf 17181671640) (lf 1253509)) (node (lf 33538124849165) (lf 113263388508236) (lf 33538124849165) (lf 33538124849165)) (node (lf 5167996995) (lf 126450683084854) (lf 5167996995) (lf 5167996995)) (node (lf 1958095) (lf 1022439174492110918) (lf 1958095) (lf 1958095))) (node (node (lf 5436219409) (lf 13690830853) (lf 5436219409) (lf 5436219409)) (node (lf 3691405331) (lf 7600896314765679738910) (lf 3691405331) (lf 3691405331)) (node (lf 53331750412365) (lf 1144027563506270286) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980549861) (lf 8191201123528620867598) (lf 16980549861) (lf 16980549861))) (node (node (lf 102815008776331) (lf 98964972666932) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124558541550600218) (lf 8486466138791496826924) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2064605) (lf 140752723230734) (lf 2064605) (lf 2064605)) (node (lf 17249059068) (lf 999920073890840602) (lf 17249059068) (lf 17249059068))) (node (node (lf 8412490009117514285188) (lf 125354929586206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 516145) (lf 837768493180338228) (lf 516145) (lf 516145)) (node (lf 9076870068535266394278) (lf 1022439172344627238) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457327) (lf 7674692312553558081592) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 140751985377336) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 102266258800686) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926090784102505085681668) (lf 1135006070466150452) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1007727) (lf 1022431476971077688) (lf 1007727) (lf 1007727))) (node (node (lf 13624254603) (lf 3506547) (lf 13624254603) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 15435874388) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849541) (lf 1135009369000935482) (lf 121509793849541) (lf 121509793849541)) (node (lf 17248690353) (lf 7231916387398939181068) (lf 17248690353) (lf 17248690353))) (node (node (lf 14161240211) (lf 16912523388) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 1026907583170691102) (lf 103916265447589) (lf 103916265447589)) (node (lf 1531287650685304900) (lf 1135024762163822678) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1693418338862825528) (lf 7674701299961603538964) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 87421577519247) (lf 138547391594550) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860077) (lf 1026916379263418414) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451359) (lf 1022424877619511318) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293453) (lf 972878685722312742) (lf 3293453) (lf 3293453)))) (node (node (node (lf 106501) (lf 3342663) (lf 140752253845564) (lf 106501)) (node (lf 11879653541) (lf 117659824472116) (lf 11879653541) (lf 11879653541)) (node (lf 118211393167559) (lf 112156629106742) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056363) (lf 1022425979681292348) (lf 2056363) (lf 2056363))) (node (node (lf 918828891447050372) (lf 3539325) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015240155303) (lf 126459138850916) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898083468) (lf 9372080998813587701818) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111830139851395718072385586) (lf 7010429358823966933006) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 87421443301523) (lf 927836090164428844) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633159703) (lf 9297942734051098345516) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 9372081023002843512934) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065690684) (lf 8191183113528157863958) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 794655) (lf 117656670355540) (lf 794655) (lf 794655)) (node (lf 4228341807) (lf 9298086850338686091310) (lf 4228341807) (lf 4228341807)) (node (lf 811075) (lf 1022431474957811738) (lf 811075) (lf 811075)) (node (lf 3293463) (lf 1153022671488221232) (lf 3293463) (lf 3293463)))) (node (node (node (lf 139271) (lf 3473751) (lf 999917877686157380) (lf 139271)) (node (lf 11611234443) (lf 16912449590) (lf 11611234443) (lf 11611234443)) (node (lf 13490512069) (lf 139646433132598) (lf 13490512069) (lf 13490512069)) (node (lf 16980484301) (lf 124809335259198) (lf 16980484301) (lf 16980484301))) (node (node (lf 7600842271574581174406) (lf 12080021509) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11215841098488869093392) (lf 9371756724247253647390) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405666967695) (lf 113255738146894) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224480056518695862450) (lf 7010555459613533536270) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393367) (lf 95666437881902) (lf 12416393367) (lf 12416393367)) (node (lf 466969) (lf 837764094328520748) (lf 466969) (lf 466969)) (node (lf 14564376728) (lf 124809066414092) (lf 14564376728) (lf 14564376728)) (node (lf 141304358953183) (lf 1153018271965249562) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 88255274378863047984037892) (lf 1144052852743716988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866543) (lf 837768490630168628) (lf 140200551866543) (lf 140200551866543)) (node (lf 8707908163813707907236) (lf 1022439172210409508) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162407) (lf 8191291214212866113584) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384593) (lf 3457381) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307602444) (lf 13690994764) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107521035) (lf 1144039658134208566) (lf 6107521035) (lf 6107521035)) (node (lf 16040911023) (lf 124809335406672) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456909) (lf 13825531982) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 8412553054010376405022) (lf 12148170915) (lf 12148170915)) (node (lf 12396644407632368042000) (lf 1135024762163740756) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023543) (lf 8191210130727875624974) (lf 2023543) (lf 2023543))) (node (node (lf 102265185853578) (lf 1026919677798285319) (lf 102265185853578) (lf 102265185853578)) (node (lf 103916399648923) (lf 1135001672419590188) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 1022418280415428628) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 972874287541518372) (lf 3293443) (lf 3293443))) (node (node (lf 1368103) (lf 95669054717996) (lf 1368103) (lf 1368103)) (node (lf 1441185969646010416) (lf 918833286070501428) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1908841) (lf 846773493613166640) (lf 1908841) (lf 1908841)) (node (lf 3375413) (lf 972881985465204792) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1153043562746331192) (lf 1597573)) (node (lf 3825541159) (lf 117659421818926) (lf 3825541159) (lf 3825541159)) (node (lf 918844288368394372) (lf 102260219002934) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811051) (lf 124809335210040) (lf 811051) (lf 811051))) (node (node (lf 11476885643) (lf 3408249) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 14362083414) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 8412679170193105797178) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153052362329948336) (lf 7231952416195958210572) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 10182981044251920580612) (lf 86870344515614) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103915996881045) (lf 1026907583170740254) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 125351037239386) (lf 1761367) (lf 1761367)) (node (lf 206715971502136) (lf 6789095455934860443670) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 122606218076303) (lf 918836587491065914) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570810925) (lf 7600896323561772761134) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699579599) (lf 124809334931478) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260687) (lf 990896382766727206) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1155205) (lf 3490127) (lf 972891881472655422) (lf 1155205)) (node (lf 15637815465) (lf 126455917625396) (lf 15637815465) (lf 15637815465)) (node (lf 7896134315035445444742) (lf 113255335444534) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693645) (lf 124809066807356) (lf 7315693645) (lf 7315693645))) (node (node (lf 43433863667727) (lf 3441023) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221903) (lf 139653412798566) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232238784527) (lf 112156226519116) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007251) (lf 6936651389728249266190) (lf 2007251) (lf 2007251))) (node (node (lf 7895918115861830975622) (lf 1026915281966759980) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407757334) (lf 7527082324569524437036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 1022399588180606988) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664527069) (lf 8191201127926667378710) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1335331) (lf 138547391594580) (lf 1335331) (lf 1335331)) (node (lf 4228309023) (lf 963865984212058158) (lf 4228309023) (lf 4228309023)) (node (lf 1859779) (lf 1044959918455324698) (lf 1859779) (lf 1859779)) (node (lf 3244315) (lf 990895283926171696) (lf 3244315) (lf 3244315)))) (node (node (node (lf 598057) (lf 3440987) (lf 140751985492038) (lf 598057)) (node (lf 12550758563) (lf 12482936890) (lf 12550758563) (lf 12550758563)) (node (lf 14027399365) (lf 1035945568885194806) (lf 14027399365) (lf 14027399365)) (node (lf 8523735143) (lf 124809066872900) (lf 8523735143) (lf 8523735143))) (node (node (lf 139279) (lf 442373) (lf 139279) (lf 139279)) (node (lf 11879686313) (lf 963857187447685150) (lf 11879686313) (lf 11879686313)) (node (lf 122609439662223) (lf 963883576398102606) (lf 122609439662223) (lf 122609439662223)) (node (lf 958549) (lf 6936804512115580141582) (lf 958549) (lf 958549))) (node (node (lf 14564139161) (lf 1144009971790233646) (lf 14564139161) (lf 14564139161)) (node (lf 101716906541208) (lf 918828888023990316) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232909840411) (lf 140752723214348) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388959) (lf 8191183115727181119514) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 99517145063587) (lf 10603642910) (lf 99517145063587) (lf 99517145063587)) (node (lf 139650796044462) (lf 98962086740020) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731273252903) (lf 846767996055027750) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309863) (lf 140751985311792) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646761) (lf 3424615) (lf 1646761) (lf 1646761)) (node (lf 95119232770189) (lf 139651667968076) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198019) (lf 918836584202731578) (lf 13893198019) (lf 13893198019)) (node (lf 17248936169) (lf 127558584303720) (lf 17248936169) (lf 17248936169))) (node (node (lf 1543675923) (lf 14362402902) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 8412634118803669221406) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 138546787336276) (lf 14027448465) (lf 14027448465)) (node (lf 974903) (lf 140751985033230) (lf 974903) (lf 974903))) (node (node (lf 2080595983) (lf 112159112134710) (lf 2080595983) (lf 2080595983)) (node (lf 105015911211163) (lf 1144008871808598060) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034719) (lf 1022425976996937748) (lf 53332690034719) (lf 53332690034719)) (node (lf 3547567) (lf 7231952429390097743908) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 112161729380396) (lf 56628540203047) (lf 56628540203047)) (node (lf 13356277955) (lf 963869282075836468) (lf 13356277955) (lf 13356277955)) (node (lf 7047258153) (lf 118759067770928) (lf 7047258153) (lf 7047258153)) (node (lf 3359031) (lf 972885284000137272) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 972885284268572732) (lf 1204363)) (node (lf 7046766629) (lf 126455514972206) (lf 7046766629) (lf 7046766629)) (node (lf 1026932878649892996) (lf 1026922976333217846) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941731) (lf 140749837197368) (lf 1941731) (lf 1941731))) (node (node (lf 9887652990688889487364) (lf 3187075) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34637770711055) (lf 15301640282) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 1135009369000984634) (lf 121509793800333) (lf 121509793800333)) (node (lf 958547) (lf 1153024868095590412) (lf 958547) (lf 958547))) (node (node (lf 810731505810817156) (lf 1144001175697211422) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 8486529181489698734110) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419007622332438) (lf 1035953265466703962) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007675) (lf 1153006177068728342) (lf 1007675) (lf 1007675))) (node (node (lf 122608365592727) (lf 102263507599418) (lf 122608365592727) (lf 122608365592727)) (node (lf 139100905971885) (lf 8412553062806469427246) (lf 139100905971885) (lf 139100905971885)) (node (lf 139652943757518) (lf 1022408385213284378) (lf 139652943757518) (lf 139652943757518)) (node (lf 3195157) (lf 999920074696146982) (lf 3195157) (lf 3195157)))) (node (node (node (lf 122887) (lf 3342673) (lf 999917877283504190) (lf 122887)) (node (lf 3959791659) (lf 13690830902) (lf 3959791659) (lf 3959791659)) (node (lf 8486466157489704943750) (lf 1026933971449659446) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315497005) (lf 1044938474623098940) (lf 7315497005) (lf 7315497005))) (node (node (lf 113811198713999) (lf 98964972404743) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715651750) (lf 9371720695450234617886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 8412679180088710447180) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023635) (lf 8191029986742780477454) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 1144008872412823596) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 810742497369554988) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571270) (lf 1022413881831981068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513899808129212) (lf 120960775798806) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11476967587) (lf 9060483162) (lf 11476967587) (lf 11476967587)) (node (lf 8523341855) (lf 95663954804782) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076773038304280644) (lf 846766896543399972) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244321) (lf 990896383437815856) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1253511) (lf 3318163) (lf 1044953874765250640) (lf 1253511)) (node (lf 24741897609229) (lf 125356808634426) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638077641) (lf 126450683035702) (lf 15638077641) (lf 15638077641)) (node (lf 8523735087) (lf 140752723673156) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473613) (lf 12482723845) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1035914782559354910) (lf 3691421747) (lf 3691421747)) (node (lf 8781650092566125297806) (lf 1135020364117262414) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389566517) (lf 1153022669206519822) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738707979) (lf 918833285130780677) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638710399003) (lf 963864884029325356) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696388194831515674) (lf 1022420479036063758) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445881521099734106302) (lf 8191210137324945391642) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99517413531813) (lf 10603888670) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228358193) (lf 1144013269854765108) (lf 4228358193) (lf 4228358193)) (node (lf 135805324288199) (lf 1022425978204897318) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457325) (lf 1153043562209460272) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1812045835) (lf 3391851) (lf 1812045835) (lf 1812045835)) (node (lf 130304007577765) (lf 13825212494) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 9298077849736501100602) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248919785) (lf 17181671523) (lf 17248919785) (lf 17248919785))) (node (node (lf 10134659219) (lf 1106016) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 8412643126002923978782) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 138546787385428) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 1153043559927758862) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228112407) (lf 8926167094) (lf 4228112407) (lf 4228112407)) (node (lf 9224218816401005428890) (lf 9371756733043346669614) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701903) (lf 1022439171136667668) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227913) (lf 972880884611383332) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120685952419553286) (lf 11543461932) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14161600707) (lf 1035926877187506228) (lf 14161600707) (lf 14161600707)) (node (lf 15638241481) (lf 140752723509296) (lf 15638241481) (lf 15638241481)) (node (lf 3522871) (lf 990900782021263416) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p32833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46de01b803b05a2092414751a1859646828dac2df067a0cc28d9c6290d2d46c63f38806a14b429435751af83963702688cd1100b146b615682b30701028e02c8d11014546ae332875ea35300dc01d86930c520a3a8d3c6630bcd46962cd914aa347427440751a1847a0a82429c853116621842d4486f910e21ba3c8c03f113e1e4405d483f8e461c9415983d68eff224c3bf80588f8720fc0da880d0f85461e8c3805890db21b444d88a8a33f053c03c47a7913e1e9a8cec87910b1222e453888b0d5d463e0da918f0f551e7e450879e9a231e243be4cdb81ee04aa66bccd70ae215cc2ba8cda99af335c67385851a21335e2c3858b19ad466e66e85911a114666686857919c133562bd857f19a9465e0a881348ff7226c3fd51958dc6223644d888d0d5d1fc645387f0a3271eec8c8c89f0f21463e44987bea31b0ecc1dc8c22a3171bfc28d90eb0bb11e264508788a31301043d4812a99b3161c2c58cd8a30f1dfc449883aa30b0bdc1a85183808e0b1a3e4c8930f91272e4e489cb00f146060768078a0e741cc1f7416f82ae01e20b6c16f003e05b28bfc2d122fb19a4161517b828a14728bcd0790dba1824394517786ce202c2b05175843607328b9c63d072a1cba8b8c2f505e6443a88ec7230ce64472405c80b102e21728b7c7230e0a19ac3af516d8e3e0f0c4324243847e090c0e6514da29a1d7a426c89b109945ae0798078a2d3205c40551678ffa21e64438878a1cb1c7c1e190e4a2cb0b2c15148b1916220043a3c71b0e8e1a9c1b15163a13a228a856c71f075a439283bc71f0762056c83b83650c3242b28b0c5050ae215628afc71f02b615dc2ae5077876241da876c5ad21d9457637c86570e89441607580ca8ef31de4882515b846a0d6a8acc8b3101d455e27884dc8f67227c3d947818f0201628aac46100f1454e282851ca2a31c941e78760a29f1914348514d8d820de2441c8830c35452e332875ca29319a415f48a58e0e1d723b9c773114943ee38e84690c7643ea8a3c2530c6545162389143818e137a8a0c72504a60f3c33983790d821d8a89fc8b310a5441638e855d0ab61844882474b8e361d2a89ec65d0e95425e3929096a27719943b05139914a229c40848658dfa1d223bcc719116222d43bc87731146215489c47758eea219289cc55d0ab6182434f8728a26f041c09e454f8c8618ca2a5c54b00ea153a89ac72507a21d8a899c23705b544c639283d10cca1d8a2a3c201058d15062a386bf0a8144be32f871b0dfa0f243a3512d8cce136a895c6670c6544a623c84770055449e87991258e361be432b87468bbb16b42ee51238b6a19b421a87090bd9448623890fca23f1d943af511d879e1d7a88dc22d044e173288cc5b50b72082243fc61b054221fc45387e2a0ff16cc35c907f216a08b42e651178c8e433414682d10411216e3ba885aa22b162c38d91130e52228c3bc885311622052889c58b08d6197438d869d0d3e1d1484d8558a223229c42a510f88ea11cc015509ba1362152886c02702d5442e367910981321004087802aa20f0e74328828c90ef21dc45b51058d4a1d12881c5b70b7200aa880c6fb0b221d12418c887106143fe0b28167005543f632990c8a1f722d43b9885511621de445187290d3e156287cc71b0e8d43de0638253079a0b0a87ac253058543ce87088b0a1d31c6c11e90e8a1e31f9443bc89b10ed43be12082a0a1db10942ee50eb90f2221c42750e9877a0b2c3a690dd0541439e30d8859110e220a872c2e306c51d1638d8744a1c7214c870c8b31145437e38d874d21ba0a923f3c8870fcd43763f388871171436e02582070cde42d23c0c8850f0143661fb8438864700ec11381bd03d10c6618c86b906450abe0258229055e081a054c037050202a286bc10502061b3a86ac2ed06f1434e33480b10152191404782550c65148629085290d9d434601c815300f1433e0de81e6a19b08a4113828c89a313441fe8436a197432c866843d087613241fb84a4a19b113c22884a4a197134421f50c98e4a093431950c582ae118486250c78cda11c431950c5809608ac03c411b8202046a299c5390a661b3a861c04d08aa01e2860c72507b142fe2da87230e0a1b3a85ec287216d42ee85b80ab2173194c146416986da05a285bc03701511f1e45087c6a163012c85850b5844e012c0de820aa1670abc85750b18416005403c50af809608a41064825913e2092398c77911461cc2856c6ad0abd42ae39086490dce1cf2854c45f00f1429e853873111461de4400888906c6185c35750a78c0e182c3578363214b223444d8804a14703fc09050a18a02146a84fc67509c542764598800a12342442d4509b8ee622d284cc2ed0641172e2d985caa12f0dec1be86b90c461d0284ac7ab11261e52849c1c9059209aa40ac71b0cba11ac3a286a50ab11dde3bb8814a12341c4430508f882600aa846c6df0c7a0e5c395508b916a200e4538802a1130b841b150878e36214c42a87790ee6228c45a87290c0a1d12842c71b0e9222d43b9885508d218fc84186a90ab1420e38d865f047a1d1c1aac61b116a229c43f435386aa01cc1a950818da618ec395507f85e6082a83ec6f520f71b641a58710a0f31c742818558a0ef1c740ad8366a0eb0b2c32f83bd07de1d1c839c80f20e322cc458506f8eea22ea21fc3fd087d) (ReplayFast.packedGroup 6 0x4382912c63d0e55488e888877320fd48863b58792a43f04b43d38770a43b0244065521b88d2221290cc6730ec13d960ad8f64a42f16fc287884710e148562b2873aa42718ec3945211a1c61cb2907d0e30e51483607680cea417193c39e52058ce222928eec7750b5146b62348558a34b05fc760518b88d615628bcc50f22ef208c42b5175820e04d28b9c6d70e19458620685bea29b19c43ae511f909a146a88bc0eb019d3ff611e88449f1f3e3c2eb8ffca1d30fdc21d50e188d241e2051c02f0145437e38f9176a1a71c6485350cb808e481285dc5b323b942262d6918aa0ff1c648bc50758096445a66dc65f21bd22ce01b90d2914f00dc85d48a18e3641d244fc7232299226e32f90e89133013486548158b16205241bc48b106d224e39291ac91231c7c844488f8082336a444c7232349221e38d90e0848700cc12148858e3a4582441c03322e9220638c917290fb012c83f4873829e0d422a3c2510a8d21ae391911e90cb1c6c43243678e3e0d9a2dfc5ab0b7d045601881148bb316b42ec41d38066074a0e7c033039d074601981d0839b00cc0e64411806a1042207c035081d027e017809e814300bc050412d808204b2095c041025504a60208128817300fc05c40bb807e02ea0fdc04303f507f602181fc83f3010c0fc41d5806607520ffc04303fd045e018811688530114214442b808a10aa213c045084d10b6022842c8e931c6c3a445db8b5a176a3edc8a70fb5210e453884290cf229c435478391661e0a42fc8b310e5212645988488fef22cc3fb476d910a1db240fc885103d1f5644287d48f9722143e5478d910a1e3241ec88510f91fae44287ea8f2f22143cb482b910a20f2414c88510552076449881c8fa7224c3e947ab91261eaa3d0c8930f41205e44988288fff205c3ff47f5902e1fd2428c86710a1211e43388469067219c4194845910e220a417c89b11311fce44d87f29047226c422480d901a208a40dc80d105d1fb642f87ec8faf217c3eb47cd90be1f323b5c8a10ed51f66450881a8f6b22843da4769913e1da23e7c89f0f9d1abe44886ae8f0b223c357478391121aba30dc8810c35091e3ec824680b31e1402c477d8f0601623bdc77d00b11dc63bd8058801f1dc4007476d8eda003a3b7c76f001d1dae3b5800ea413103431b86e1090e027414981c90b85215645388550ac144f638d913c86c71c7c1b143698e3e0da21b2c71f06c91ca638c87288e5f1c6439750818e3242023a6c71b0e99157638e855c8ac31c742b045598e3a15622adc71d0ab5157e38e855e8b8316ac2e045c38b56170a8f9c04d23e547c602391f085b3191c16c51978092465a8d5c723235544160239104a34f16d48d34f0d89e23c328efc64523bd45fe124917ea2771c8c89d514b8e46452a8a8c67322a1229639188a4a1b7089c86d40a981de02a288dc5b32235436602690d8a20f093488350f78cea43da89bc049226d440632e9100a1ab1c9486a44d1809a1342867c227219d046e01c811aa40f022c85e42078096081a104c04b0411082e025820a841f012c107443b809a10ea21cc04d087110de0268436887b013421e443f809a10fa3afc7230ebd1d8639187608ebb1c8c3ae47638e461d8a106c04b0419079e01d81e687031c941c040af806e02ba055c0370155071e2dc81c6880716dc20141218072048208ec0390239033602380cc81a3011c06845ed8b6a17b2851c039214504de02481368273012409c413d809204f209dc0490275033e02380ce8193011c06440cb808e032a056c037015902c601b80b0823f00e408f4135809204d2091c039024517362d985cc8ba316cc2e845eb8b6a17aa2f4c5b50bd1179e2da85e68bcb16d42f241e5807607920f6c03b03d907a601d81e883d700ec0f54419807a106220bc03d082d107601e841c883700f420d441f807a107a1bcc72506f10dee392837a86fb1c941be437f8e4a0dfa846c7192119173e2d985ce8ba716cc2e947418e421d0239fc7210e7d1cf6390873c8e771c8439d51f5808e47d28dbc647236d446602591189d1b09941308e8c8ed31da400752058192024c901c0950c65480602c81150f3e1df28ffc43b0b6e0ffc36751fd8d9e04448fb51fb8c5a096412b86cf23f3141c284802aa3ef18b4315809b220541be7f683ed1f7520de26284fc897f1c6c32e84bf0e9a41bc41b51f581da131c8f851f389860ff421c51f1812a032a8f7c04700960b028f6c639039609aa8eec5b90c5a07a414742d985b247728f4d1e923d715fc2ba8cdea3d333942c58d1aa3cf11e4061809a9e1f055c1a844e18cce1382786c66708e2137a757ceaf1e1e12d478651e58032006c0b551e393d647860d78aaaa3bf199c2788696a3bb199c27b86968e631c6439851d98b5a196c38091d8a3b709048ebc3c523ad47660fb85daa3af197c458c7191161475636d86350e571c6439551d3849a0a3a8e8c5ef05921a4a3efc8870fbd473e3fd88a8a39b11ac83c51cb884a399a8acc3b9077a250a3f0d1590fc147263d98160a38f0904856472d8e321cb2844c241211109ce1398632a38b198c34950e18a0a161c2ad48b18e5643844584835910e20d28e1c3bd07662512400c5870e891cc63988800a38322bc3bb83eea24f1c64893872aa37f148c36751bd85c20c0a8ddd167236946e611f83872159)) (q (ReplayFast.packedGroup 6 0x4d9e037806d06b51f8632284f10cce1d441a9830726de1a52183d0e9009a08e422a86030dd60c1a366c04d0baa11c432284f10cce4d9c34a85ef0472115430185b30e16137c9bb87230eca1d4431983530dd61b348748307a3fe0c1c2e946cda6f2024c15c83530dd608ec059804d084211c49a883ab0a864d5c3668257037e092c379833b06b2054c190838326f64df438786d716c61f845d9537d913a225c43c88030bb2196c5c990ad17414dee37986d30e1e227444b88790ee61764302872aa6f3053c1ac47e18cb60b2c15187e107dd4dde27886670c8a4d9c34a85d508aa08e435d8602a6e749243965357a3f2150a35dc4710e16137c2d9804d26a20d4c1ac86eb00da053c0a9935708621aec36086cd0a851aee9b986bb0d7e18cc04982b921960f5c0ca825726eb044401553738a861b1431982b923f60f5a9abc3530dd643a421d84a90ba6008c0f190b68e1716cc23887550ece1c84373863306a64dcc874870b0ba60c1c9ab53738b3214cc1b983d8a6cf08d49b3937180da0d629b3c68b0baa1914278866726ce4dbe11a84710e461d543a884df05664d549ad90e9095209d4044863301924d3e9a7935d80ea0d62874c44f21d14d6e11a804d08e24d44218842f00f2053c2a186b70d9a1b249ad935d26db106c254536b8df2449491e9369905e22da9b3c2350baa11c432284f10cce1d9c390835306b21ba403a8153055616e42d986cb0d7a4d3c9a683d905a20e6c0f38320855718cc15583d721920b6a9b2c1b903994d8e13e81e6a6c336041808dd0a6bf0e141c889f4a6bb14cc31984df04ea4d529adc04d0b66173429986330d9e06fc26f809323f14d6639986e7083612929abc721009a47fc874873309494d5615980eb05b54d4e1ca838907262cd29a8c03d006e12a29a6c235009a11c41eb83db0e4a4d349a7863321fa0dcc1b5837705b647fc03292f0a69f16dc364843b0b32137c0cd8542a69b08d4026806b00e201d422782db06a212a4864824d07320bb4052827d22060c84080837ea6970bb494fc37f253e0dea9a4c24d268a4c7a9a3c15502454d1635c837ea6870bd41bf534185920b0299fc5010a214cf608a933b8f3e1ea299cc66d0c654cde045816aa66b02440b5533381d202c2998c6e907360bb439e862306fd1f6e3ed8810a65f0f3c129911d0d820e02996c6d30e594cae36e9224a65318dc97d532784a60e02992c6f10e914c8e0ac837ea643043c285802302d54afe1e792bea63f19441ce873ca63b041c09b531b8d4a18442ac5319917622b43a587490c0a1a7439453178ca21cf21e3c85d10b645a445d83c6a62b19b438484350bc94c4e0e586e30b814c4616f888ca61f18641b443c7878e1d2c3a486130d4e0da2986c6350e514c2e32f874aa6131b7439652c18dd21cf244fd2c1113e1cf2983c60b0e554c161248290a60709241615301849218ca97fc5030ab54bf633983cf0ec54bee20685c2a5f3078c19052f785da47ec86a52f5a25218ca914c6eb24514bce39490f30e914bc68fd837ea5df16d438486cea5db11c4944c66d25114bae37585caa10f18542ac4779a10e1de2974c14d02694b9e37592e583c61732971c1f705414b8643b91d8a5bf1c242f35167a2ce0cc296ec2ed06f53ff63308ffca2bf09641be43c187820b8c0ad83690c32457a96dc6df0e594b664178710a5af02dc33082a2a5ab1e0c45152d380ee01cc2aa52d18dee48e2967c5010a394b363699212a59718c414852c9824e1c0c8a9436585c60d92963c15102754b163fa86aea58708ac106489f8c3a188c44f52c18d621ae43af862906f14afe3398253113d442e3a987512216432295ec2cb07dd4aee871855ca5730bb418e52b786da05b277acf4102fa3bd295ac79f0ef54ace0f1864d0ba54ac636e921321c64382957c6090e514ab61cd8740a5570e1c11f8366a55319d431952a7905e2012952c5010a1d4a8e1268378a5430bb4367529f84a60f6a94ec823105e223428882f90e214a6e2268225230f461c276529990b622ec3a452838de24a0a94bc8b50ee61ca294ac6350db61ca2949c09301a14a4612690d4a51f023485b527d8de249f2946c1d905194a2e2819276a51310d426d528787f6105a942c7050cd61d72941c6d324fd4a0631e83950e5549fe84385590c12184439490f30e8949de36e9223210e156445a9276a4fb0efc3a4527b8e5218143a25279a0e2156493bc6110e8949c62f784210bc9446e42d855a8bd717942f5861d0cde446c9388206a4eb43cc3955273908e22b2938c1bd0b9949be1fb8436a3bb484c27391dd115949b60ba851ca4ab1cac8b183648f0b21443c252338da61bd491990790842215c92a85e4a4d71b54282924ca4d3223442b8558a4cf08b4103526582a60d42931c309023d49868888558a4bf103c4068058a4bb22d488891cca4b71924373873aa4b3432c26e525790be225292ac82f24a717bc38644158c9610542e5525184a60b1a927c85b0f094936206922aa497024406452498ee6225a923c23106b149160839243829e04d2920c1570aa548fe0ab8554a47b1b542f8870ea47720bc42b52398da6488c44b8710a46f1df43eb81f8a46b0b0c1628251041548ce28290792463146c4268856a45f094c1bc522d8be2458631b9160a45745e4870522983c60c6a913c8b52222) (ReplayFast.packedGroup 6 0x4f74a148a2328562862a16c1cb258950ae28286fb0ab2215c42d882f11761a6e34d8748a85315bc9ef859d0eca28645098a21284f1414a1053dda846274c9ee8a2307a216748b78a130cb2287a9eec56f14325054282861127b91a6e1f287108d331a6c30e8698a84b0efc979527f8a0a1bec93f5423835e286aa10c72921c6462aa0fc6710b3a44d2a0ec8532315506e37a8729283349243865417886a4c54a0885490bda465c1168025040d50563818a0ca827053c09d485f90be228aa08c4350e1214fa400c6fb1001503e9458a18a7f7283451183b9068e288c37e8a1b27f622dc41793fea18f16d4863540d82b63da2a05d169117a43e2a04c7650e79501e43385c0a80b0e5431e93df280a288c1dc9281224e228c50f9071213a21948dc8a0f0e4a1b3c3848a170b0e2862a02c3950c7a4f7c39186cf0dde0d1c3959403a5b222a2a00c22f05b54ffe9ef8710a7fb11f42b253fba7aa1d222ecc70d24ae17629fcc2f121ae0c829fbc6430e7d4fd687c861306c546f61a591bca7af22dc41793d70e1d4fce24284e50d214fc62fd86630d214fbe33288a4a58b1c2c16f92c490e321bc42c4833890e20cc43853ed88b6107a9f5c2df0f054fa68c593e790b622b439753e58eca1cea9f1c347075a46e48d1d1a307dd4f8611f8362a7bf1b5c50a53dd8ab2216c45d874927b70ee450653d98e224f5e1a38a0ca7ab15d450c53d384720d629e8c6c106354f3e17690990636054c08e53cd83c61934146486790ce225a9e5d07121f14f2614a829103b2093c01553c7a0e21d12972c64d25c94bde39292f6a78b1b7439441098216042436753c3811203a485b80ab26ae03249e0c4710cea2eaa3cdc81b0f35094612882050cde0afa257c1510a5e04da253c4af0c42129a251c4a3092618ca3e1c0e50f8613aa9dfc2f304ae0dfa8aac23922a94ef62eb81faa777053c11583568f9f1e9c3e7812903f205cc14b80c8a773188c31884aaa76f00940108170a2ab007400a815722a94ed637585d28f63206c3d847ed8cd61d8a3bec77d0fda0b3a612c3bd075e0ed461253b380ee01cc2a953b1825200340fc53af8432028a5dac67307a61d825d5c65326012ea65d485710af22eaa5d4cbb50ae62ea29d6c15706b11e460418790a757041c8cb53a99fbe169c7e853a7888e1dfa9d2c6210c620a3224ec6510dd21d02246c48d093a18ca9d1c21d006601040a28780a743172420d410d821a1b3a08bc0f7022d171e2e381e8a73f14b42a6539d844e081a9cdc115000e027a9ccc52f02714e5e28b854ca72b040408e539381f2045a9c8c08b01554e3e04b816aa71b01f405d80a127171e243c9537f822a4cec095536d81fa058c09587ab0f6d4d5e04480e901951d1e408880f100641c43a346a38d461aac9a8d0f9269b422c1b15339845e07a28ffd12926711f8611881e68e170b7c19e83028d9b05f40a1934f01fa1e543d5812a8d7706e40e881fd0b76175430143738b92107a155c66709e211c438584df05561c94391830787ae031c1ec42ab8cce13c4238870b09be19143f086330572136c1558695047211549a6860306e61b3435d830706a530862878843112d1b363a883d68d77199c278864508e21c2c26d84df05561a5411c87e10c66024c9bc804d26a24d5c2a181bf038a1adc1a9866709e21914238870b09b6137c1558695047211543f08633269a180c1b982b9047617bc36683d707561d9419d835902a60c841c186bb0da61cb445488a3105e427438786a70dee0d8c61046bb995a31c468190ad0dee1b5c9c54373809a11c49a8837306a61aec375875123f647fa9a6c66709e211c438584df0c8a1f84319809309b60aac34a8455047210cc2fd936d083612949a6937ea7174a9c387537f85724dfc1eb538996a20e5465353878dea15c428d537f8eca159a812d02b0b4e40929b7c60521f1434e8528890a1831e0c44a48b385c6434a3edc7db07dd20fe35383628557199c27884710e16137c26d87e10c8a1a2c11a80eb26aa20fc319824b05560abc3a885e726dd20fe33384f108e21c2c41f84de8e1713c433386450e161a5411a87550fc211c41ac806d05561c843b3470b88e2191427886670472430426e84550e1613c42388667218213743aa84330bf622ca9adc0fd02514d3e04180ba916711c433386450fc21d9c390863309e2137422a8239083612a4046934d06b20f5c036824911654d36864835900da42da860c1a10eaa1f8432284710cce43023f0c47109e2199c2da85b30d921af43f082390c06115426e84db03424dfa3f0c6bd0d8616d42dc86b509e2191423893510cce1a549ad934f008e03ac15981a10186066c26d93570fc24d329bec65f048222c29a7c66709e2191434a935b0b6a08d435e8471269e13729adc47126fa4e0c9be935b046a11c426f87550b7216cc9b187670d961ad41a983d906b20e6c9c2c15306414e0e2d985b70952113c20d535b8d7a1b0c2da847109ae03ac159935b019243a404484a8a6fb11c426e84db05661d541ed46cd89e2191423886670d9a137426d875503424df436486bd26fe1a5415983daa703398c6f185d71ced4dfe3aa823926f215142d1537d89e211c433386cd09ba136c0d087550c8a430686081a10eaa18cc15c83daa6f71f343be537780ea01dc1ac470b8e16180a9b8c06f26e1))) (q (q (ReplayFast.packedGroup 6 0x37a62da85b304724d74301490b893602aa481c90b0ca21ad43a3873d0e8218943658de912061a5411a827d1b4d39a62d985b52175369e1a9938506b136869bd81d49adb00d40198dc49abf11342258e54920718b4347849b051a510418982f701e202ac044939128ce06c40d981af120635cc6f88da71abe00c411180f9007e04543ce87a3232239a43c0490381e24e441f58d6d1b42051c018946701e202ac04480f9022a1e743d1879f232206cc1f581af12063564734d34f088212c44dd4de98ca21d1c35a873d1bd21a3ca3b4de98e8e390448586510d6a1cf431687650c4a16d42dc825d0d2a08d413e90751ba237a41098043037239a29b5c153272939a60198e7101ca0cec2d985b526d639dc2d381571d060d6ca2a82f71cd2073422287c703621dea9b5caa9154e2ab41f0936a9a9b4da4892490b8ca21ad43a3873d0c5a16d42dc825d05260a44118944106261a3c16882f70412242c1ac813f02ae39dca4380e5089a395c6f18d4f0086086424080a2921716e432887470c5a0a4c11885b50d6a1cf414882d10412510434783130c5616cc2db825d1a9a11f49c1841b0882116473b8d7b028e2abc2da93811bc6353c48593ae9a9b16cc2db841c955f03740728d4c920716cc2da948912062abc2f98780a91317c42fb890b0ef5521ea3f8d791caa35346f08147089603740218219290b1dfc3bd878b27371e7c9cd4a7394e617c4538548382a60d62a40c49f083951fe01880351ae951f61899440a8f708d41ac547981120332a3bcdfb07d63902a2ac45328a939d673685a71ce951d60ab84530aa951ce3d6812aa8e301d403b835aa8df0404090546d868e2f62a35c45728ad51a62d985b50472180c03a835aa88316cc2dc9440a8cf16cc2da945f955217c4553544d8e6a39f2a25d09d0fdd270e7078e0b090235023a3c5b30b6a1d1ca2f845d289a270a85dca370be228d26b2c1430255270e3a3945f08ba0e7c2d985b90ca215549a3807302ae07a44e187350b6638846c18dd328960bfc51a49c3873e16cc2dc874728be11742aa807303d2152c28b815702a21ad4328873b0b6e16cc20d862b1aca12b414089c29acb42ec31684fd0d1e12c414780ab011602246fc8db31b2e359407186cca89b1a24a268602a8c31a3c73c4a1f951e17c454647478ca2517c3a386250b6616d4348869705ae287623086028e8f517c1ce839f070618942d985b50ca21cd4a308e7d0eca1a5416882c9143a2adc51b8a61143e0ecc32f834b04821d1c1f74a1d8be21bcc51a8ab314be287432b83b321f2422c4485465817a137aa31c5b50b72082aa30c5b30b6a1a2c23086030472270aa2fce790e6a39caa2ec5b30b7208cc0f452178c6e103490b545b899a4d5aa2cc5710a0a156aa2bc5b30b6e106a85dc06500de03c407990baa8ab16d42db85270875514e14d877ca8a3200c1b151bb8e020ed48ec81f72375235646888d500f1513e46588cd00f1513616b8239287d512e31285b30b6e1a443498e8704f6374c2de8e5f2893125422b8418a88f0b5c11c8692a87300e4a1c54459cb237342de8e7ca887054c09151cb9b7a16f470549c39c2e0fb46fc49bb81e213f24d6c6bd0c4a18ac36485b50092011c02689c30a92138c4dd91cb1359510611881e8a3371d0c66b919aa87f38841f68dfea87b0b44349543b84720d42a1cc1010116440a8e5c591239550de3b2914aa86b1b9c3a052e58dd64b92a15c5870aea3252649cc930af6326aa11c61d0c460b0a9ccc151273114f60a8852f0a79503e1fb841a8a7b114c2a845378a6e14f436754058f3e04529ffc22b04154fee07f814d02714f660de81e4a7af03bc85b53878a0a4e1a9eac2f304ae0de29e3c5ed24ce1792508c5d30466172a343c653052519f6343867d0c65274e4e98a2314364f545088a170df64f7c9738a0ca61b14142b052e7877221941a389efa5b222da4e9ca11142e274c9ef8665141a1c0ca11913507a21ac436086bf0d7a44ec3b2834714421c44a02889713de1dcc126837907061cb2508ca11143549de281858b24ed28465088a14a4f711c4278928894274f1c44a4a119422282c9ec8a2114260e4c9844a13a7f6288c9ea93df1152228c417907122ba287c37887450e1a19742f79315142528469fd8a2327aa4f6451093df0de24ffc3b992cd1422191497385ef27ae4fec51193d527fe1dcc37893d914424f7c93d52e7a7fe1dcc50a93df278a4c3431e8a1d25ce27ba9ffc6f127be225c45a874522ba197450f8a1324a7494c98a53fb93a61994383913528454f664e993d914464f763b293eea7b31d0c9fd52f782a215524e9d42b14464f7450b856f25ee282c378834b27fe225483893250e8a0efc32e89d30b32284a97bd2f714422854a158a230ade1bc4a0752f785da50ac9ee8a1711962334392864307361ba43a093d9143e1c248fd92f725e215948639433833216929ecd42b14461bc42b7915d116e20bc9ec54318f2e1ee2a15d3dd142e166ca11d42313a550a6321941587364b029eec56f27be508c4e993dd14460f442ce8a1b1432284ca158a210eca5054a148a0d10920d1ca17c8950e2150ae28293df2316215c42d882f115a1cb437a83e90e2150a6282916f143e10949c353dd8df64f742b78745116e20bc37d93d9a7be4f629eed42313a615bc9ef86050c22) (ReplayFast.packedGroup 6 0x449276ec17d03023b72a93c2f12a4d55a61a3870ea37b1b648de5567875e468ca46530585a24c12ab2d169115e1cb2ab1d09d06c510562ff8414aac30e7c960555f8dd21d9498f555da9aa1792aadc58b0ab955662fd93f1092a172aaabc2e318915556302860b26a1554e2cd87ec82df08d40b755518cde17a2aa7c22f03c955369df837f04a6081aaa5c88b0ff20cc218ac15302460c54a575501882e540420d554981e202c2a73c45b29cd551e0c7921caa8b067490652eb83ca4bac0f3541d80ee01c433482daa40703ac066941d2405550e2cc8540aa83178c21c553f81da1334a9ec19724390dce22d8372aa77191c34a440f806a20743bf8005081d54e6077950caa6f03ac92555358c5218c4271553381e2126c9c8553182ee4e12a97c61d0c520a32a96c5230a9554ae07680cc8f231e443ce50a9846e42a204bc099012e18caa94c09908f5549e177802aaa4b149c2d055238052079a9cec1bd27395486266951f81da13f2a8ec66708e2546e3228632aa331c1c8d552a18e4a4a82a8bc67307a61d7a9f1c38727c5545632284711e1a544e15680eb219512162328484a12b114421c42c5a93a03f484a42bd858a18a415e551195da167464154358c9250d2a87c6230e81543604590b6aa1733ec2fd8cfcaa13198c2f25089884a17c484441178282045aa83c41729aa0fe426d55058c821732087c6410b9d0436087810caa0701f406a80a0aa03192c2e654ff84ee18caa7ec48d015553ee01a84490f0153e62298078a93f020ca4f54f580fe00bc072814302ea01043b8877b29ea1e9c3d98789025204ac0b1816128ce028428294f7a372202c8d6545b833a516aa74d4e9022953d607285a700820604a79c7810f8206d2485c0f1121550ee0ab943a852b53bc6b2428b8516188c14a54f188c21552a77c5170a9553b63d8842aa12b425409454eb82ea04aaa74c2f706a5539e2e48602a9cb19042e554e3803e42daa70c5e30415537e22d841aa9bb115421d54db893e02aaa6cc15729af11842a85405a80a209aa6ac3f7089e105aa69c4590a99534603f80a0a99f1c1c2cb948ea99b1114213518f828605d48c7812aa99708e403c54c980fa035405d54c7821204daa62c1972785530e0838138a983022407480aaa97f146421354bd81fe066c09b54bba6ae0f34a3c54b98ce21d82a5bc45d0aa5229e04588a6a96b0404a4553a7808a4e9aa59c013003601e2a58c011003201e2a57d0d7023952860c994a0a7371e249cd54ad80da52ae0388554a9530fe420c54a788ba13242938436a94b127c20b43098472180a08fc11f06120c543675393828e4e4aa51c08d011e18caa50c52b263912de25b818501754e8622d93a0a7b3089c9ec549f896a02eaa4ec189269d526e52f8a35071a2ac2a4cc3f30bae10a2a4bc19524954c760a8931ca92b27744f1858b13d9524e07490b6a923131c2678632a91f19c43b1548d870a0ebc44852058b2e481226cc6fd07720cf483990f8893b0e7c24e42b789a6136431942ad855a0adc319426f81f20bfc08a426984d2182c137548b82aa0472a44c21303720742a43c23904621732a3bc06d00e21542a0ec093055a0332854c0f321514e1604180b8a707068486541e98dd21b9c0f44e27a6c20f947135365851a0a4c07780aaa6c30fa41f08e08a17702448814e69a6c23902366c0d70d993686281941c9ae735cc6de8e07060235ba6b1c0d71ac535a683887489abf0bf40a48114938b050407b812892df357c72e84491ce1240e18093648e8f051c6bd42d78e8e240c16b938085f703a404480c885af1b2c3a3890305f609f431682d706fe16dc2d9938508364e0ca3b86cb0d6a0c6c2d98e071c3a472c734838514bd0bee16b93851206194435a87470c5a1b2c149829126f60c74a3b935d1c250b5e3a3862d0ca20bec16b8293045e0a4216bc6510e8e0bec03786b50e824e0c312939109360b5c117869485af18b416b828c85f7194435a87470e824e14481873d0c5a1b2c17d80190036017402f89c52722126c2aa91e502e20de43b2819912dd271602f801b0ca21ad43a3862d0d9616cc2dc829303d226b608e831c92df39d44d689c485f716cc32886b50e8e240c31686cb0b7242ec17d806d01de368217dc6510e8e240c85d85b70b661ad43a0938508364e0c316947f00f235a413e93912872126c17d896f1abe0fa470e4d698ca21d1c48185b30d6a18b436585b9052607a418e81551ad151fe01d803705254e169c189030ca21ad43a387410c5a1b2c2d985b900c601c403a807708824e1485d82fb1b430a4c0f49395063935a670983e91c6d0bee36586b504fa50e418d896f05f60fa470e8dbd060239a24b7c6cb0d6a0c6c7208e071ae639a217dc6cb0b661ad412e827d272250e418d8d69093e126ca3f8d811ade35e46ba821d05f616f40a580e512de368285dc62d0d9616cc2dc86b505220a34a1c90baa70b1b2c316874706fe240c32886b50e7a4e14a3b8e070eca0b441f083d71c1151de365862d0e8e0dfc32886b50e7a1d9416883e507d20f5c713546781ba4ebe03f809ea70b1d1c4819380a707240c32886b50e8e1cf43459381a702381c1f58deca7030fa41f68df0a6f716cc2dc9338a6bb05542aa50bb863a07a283ac14d01fe04726b9d0751ae60bec6b4507585fa0bfc6e049039206)) (q (ReplayFast.packedGroup 6 0x8f4b0188aaa127190434a90930b9959b6b079647ac8e143ab04c1e3276a582497c566b90461b74b34c40d0a1d599e08a876d0f4522ce1c483ad11654af61da92bcaccb19a41ed56638bf64b92053c4710cce191426d8f0d281e029c2545661872628eab2fd49309b9029e05280a70191597608a87a11075596e36e95f310b622b439483eb0c164b5ab2cd4d50b95595e1a3956907de17bc1648694a14f0e2438c83ad05c61c0c85356558c2e1aac1b1565382b62a92b28c3b51325593e1c0837d05da0ea2b26d6271f55592e2de8410ac9311343bf56478bde10142e544eb889a13aab22c2ed2b45590e2c291ccac83119442247eb859e1fac3d6563f8cc22112182c33d060958f636e9636a0ef427489f838920ed58ee025804d0bd958e6318828e8fab07e43ea87acac6f22a4b1ac82f2c670d1c37b871091671bdc459563191521cb2b17c7b502c158b61a595c0ac5716348e656298dee4b62b13c3e51f7d5896ae9817b21c1193632685ceac47464c0da562181f20452b0fd33d0251144e01880350a25587641d881d0821586e0ad95aea14b1c7c17191b90e064292b0cc1130a21585e1d7824106cd58568dc92a72ad1584e1d68364ac23198ca9d55a9868e1bdc17183ad2372201440487fb105e216c19995c1231e574a209c029082656a2b07c6d72c0d570636b95c0abf31b5cafc51bd870a46f2b06c08b02e1582e00f811c9d5341742408ea8ac1310140898512ac0f1bd43865605821a05c2b01c7df04d93d561b295f5100a157c30a888c9e0f3d54a378f06ac030e1451d55ffabea574aafec5ef2ad157ee96c8804a1e30a8487885daabf316b437995b08edf1f343b7558385de560aafbc66b0e0a179aafac71f10ae217444691690c2e0da296cc6d725b157ce281846b0abd560e1259582abcf0fecaf355cb8b66193495995cb2bcd57c601d8037051557be40883eeabdb07bc2f34417a76a105c2e655eb870e281aaf4c6f50a39579e95992e5082f116c20b55e588e212aa97cc6eb25f1578e3108694a6231bdc98855e18e12469aaefc07300da0b6aaeec0ef0159576e11a95d9a6e20b6aaebc64127694b5e96b95af22221f8a79bc63f10893b9e11a82da9d6f0764149447b87d63ada1fcc3f908f53ade7738f37030a3ada773c18102fa3b9a76ecedd1e5e061475a55d5849a0bb41cc837ea5230e6494855af8a0616342358560a11f0d1cad744a18dd6423a248c491094218ca993c3cf264d1fe63fc833290e31b8420688712ba7140c234855eaba3528c05555cf866657363fb8894a6cb4d94045829290e321c42e155cb87f218caae4c3f90839543e22c841a9e6b543c1bf4ee59dca05f479a508f8c96172c84785ccab8f0774015510d80464432ae2c3cd2b2d570e51d8391141117462e685d1089e0fdc3258416ab831bd438855bf8bde07242e655bd80ee154292cc6290c5a18c492c4fa987ca0f9c7d455bb86960d1c5ef55b98a06157aadbc049008e06aa200c4010a1556d615f9105058d56ce17993e1070154060139500ab631c74281888aab5f0d2c5ee55ad86b20c7aad5c0730456047418f508f83ba423aad4c5d314220792ad3c2d121ed5696322866708e23c3426d9493281e12a28a1c6752285568e12983cd070156861df858f0e91567e23886451e1a524c2555261900214142c392611169567604580aeab370e1c4fd49ad85da26b408090990fc20c724d6c2ed279e079c03982311359026604c816aab33191c34b47fd86620a843f387fca7a31ac49e8528d84964a3209bc14f026d313eacc83b3075a313aacccc910772305aacbc25321a9565605e84e0ab2703fc09b55918dfa41c484e90f90c2642b2ac7c6350db617021a2c8b70ff60d140a18332aad31bdcab4558d807601a401c806706b20c62ac5c46925764a52ac4cda70635561e015804d2ad5561601483ff2ad5560e0ec81c6ab03191c126828caaff4f849df557d8c8621ac358873ca8970e140e5838b289646f28f6c391059608f48f6557b871209048ea91632159459e0fb91672af317c48ec557787121cac451909d07661bf4856861324e9558e45186132ac555d612486470c654ce622a84368d0f194c343933905214f86010802502d549d693a90f887170b841c593e0aae70d0437b870e8d77084c35d51ff8b6a47fa978c72525e10d5638d8354823f054c08f52e78de24b9a9f4c57327d14d663279358a3f71c948fd540b8dfa502aab3c3852acd55663259558a9eb1b7495242c583120b128c7c0fd231d50ae07e94f4992750ac64952e981fe4ba2351c60d0d4548ae281922aa49b1b84926556d85c655b2ab5c66b2ad509be0a4826ea93f036ca4f44b781b612daa4cc44b2931240e1098902a88f191ca234e278676389a9c6c0d527194ef610c93bca73f11849cf523d8de648f2aa9c7052aa5539e11994e6aa8b1334aa2554188aa55022e3c2330b8d52ee07494baa97b0534a5e54e1845a5382a52c45929494fc632093f0a6930e749a45363845e4d8a447c141111d2226383888890d719944354a0f93a6283aa49c0892925503e227940ea8f303a4a3c557188b2515a3f6c7050fd94ace37592b2a4df113c93751f388a247ca86dc1bd21b5436622790d8a19f00ec867556f8cea031c163540b8786502c872556d847e0f0c1b1556b8e0a4f1a1aac5ad06aa) (q (ReplayFast.packedGroup 6 0xecc378834b05c20e1496c86af900a2bf230bc6170d5e22348b48afd916e4fd2351d1252bf222d230bc6170d45165684d92fe8b1b2bf42c685950b1e33722c6cd1d0b1a339a823c567208d3d560d581a7012203327a9c65d17592246ab28890963b3014608858b17e92c365868c0f07222dd2586c393072a2cfa57ecb1d161a162c57e4f2d8cd2451a726c63d072a49d2694c6692ae9343e22c855499cb150c2a085070871329e11482da992b54548ef4c83a3be0acc7864b9d87120e1c5ba4b518e4619cc8a34aed912e570250dcc0f262231a2459cacb26222b6a09dd2d9115102de45980b702762794444854b06a651b4807413b816e474445986450cca1b5c09d8a1b0dd2505439e8c9b15da30741cf850311121bdc1a38b510a9632546538b9d076a08f41658ce519061614330964310b2215c3f3884d105e0a8428d871303de07dc21085ef0bd23292641c6450cca320ca8884f123be3c34ad286910c024d52672cfef2bb63ef2653c889192a140c1e99145176a45bc641856f1ea6329250dc567194e2c6cb5d83d10a96343c3b0916f0b3a34a444c8ce5084a415209dc0b723a222cc32286d715561ba439e873b073e58ac2a58f2d0a06279454b8e4d14920d1c500813b1435393637a88b30a061b5c1e99145176a45bc2b78e4d075a30f46338f53a39a10949184e4d9c9a29248528a009e5b34245b5850118b642942d585ad1a2e556468c4df78bde469a09dc2cb214a37dcaed8e10816f474445986450cca1c8c0b992d71eaa2a748f18a5d282a0d4ca369151016e13c423891df0d2204ec7a9910d2a6e1374796916f29b93cb6322837706da547435a873c8277152c0b9815926922a5c52495df024e04ec79640b794ba50540b985a10eba1d8435883ab0e7a0db47a980b714fd4546459817325ae3d5452e87232c36454412986bd2a3a16827aad2d702e64744459864506ba47840b68a9d02b63d547a9c54b06a651b47a94f5582b6140c36b86e90e7a0e0c7aa8a48a5af47444598645240a546438383ab2bea2a7496b961b1556297453f85030e3a1b5c05b95af10ae51b41a98a331492387c98840b7a8da05649a48a0f1466292450082df0dee02dab0dd11d14b94b5e555941514b902de33080b7047a0b2c8b292d70fca1fec0ba8332abeb22cca8c83ab240a1b5c54e8a4914fe140c0ad86f705c657d4b0d51d191664744b15965aace30d4ca369014acb7152c393963d8ace419ab15c88913c9474639388b30ace4744a06c54b20cd47464598645281a47441c98a32a81b22cca8c83ab240a503439385670c8a2a748e8839507d6280452e8a7f1fba575416881592cb6283aa06c7270ace05cc1ae816d281a2a728e8d5190756481433286d70e5a22a445188af105e44fc3bb96b9068e55a48e883ee91671d944598aaa814f13c405348b3ad5e22cc36b8a33152e0e4c1a596710e5922ce45986652c565ac44f2562bad5e2a7445986450cca1b5c51983930e5a22a445188af2c7a20bc89f8777141e58ac1dd8a7f09e2595c52456afad5e22a441786d72c662922b5bc3710c655ac6b5d8a5cab3f13c4acf56af91025ac4500563d8e0e228c89f962b2c7a4bf452e563d8b2e29fa459c6d72d5e58f4b5f89e507121b5c8a296c70a061cb445988a3227e5adab63c6d71a1214048538c5aad7f1b5cb5f96afad8e140cb5756c787122efc62d82412aca42b2b5fc7f92d7d5b16b2a888aad87165c93d56c18bf61a52b5fc6d7161a2b6cb5ec503116558f61c486d70e5a228cb1e907718b55aee383859b22695ae662d962b187958b664a962d17cd579632284f12bc95ade629964318794516332859d09e24512b5ad2810e5218ec5ac56b3872a4af2ad4d3e3059a56a2610c6d7184258cab58c7650dae2aac54e85032d621d945558a9d2d6629bc47f88fd0c8e1c8c176839925225754b4a8a490eaa0f440ac8a1b068e55fcb5a8aa70b661bac88556b5a52a22ac45488a310f220bc89f95792b8257cc5548a9724f629fab59c5030dae18ec39488a3227e574c0ac95d52d632974b57c8b314915ab627896ab88e212a286fc46b02b60ec42c690dea0431b5c660863b0e5222a441788ab106221bc38383472ad217bc9728d17081a48f468c93152d223374a6a8465204248241c4824d19355aa622b841ead4f1ca494a863b19855a9628191110ee6574c2af92af198d587e07b81412c3d5a8e1e9969b8b3a523a7aac71f0dee0eb41718f54ac275a6cb095605812e5812b50c4a305215a7e1ce92a2ad3b50d4553569ba54e58cab4cc38714014fae9f59632ad2f48ecb4053eba7d62252b4ac3cf245d4fae37b93eaad2722140ae815f2311430638f82e30dee4304b1956918cd61792980c65105ae4c02b47c459083d5a3627284e0a313140c36b83ad05c61bdcb198897112a210cad887f70a2614442d785b106620ccc021876b028246223fcc7070ce61fe2b45c6e70c92174ab44c59b0ec55a1e2ce87ec8ff3166c3fc55ff8a0657fab42c79d02295a0e01e803b0ba5571e0d78ad0882f571c20b4b7196e20e44605546d869651b2b40c573239959fe33987f987a61d8a0c5c18b0ff159f62bb924d8a064932b3dd471247d59e676e83b70eaa3b640be8f2aabd31404af45677868e2942b3ac1bd051d59ce1a98fe8ace322a4b37c82f2b81580e31e92810596) (ReplayFast.packedGroup 6 0x21fe0ae86d707060bb49938a49068e274c95e881115561dcc90945cb8cc6172a2e6c651220e1a2c2e6487d85ea1b04126872505a23cb433482912252172ca5d887d0581062e556887f031629bc0ae86d70eca227c95f90ab07560d4ca368e1f1c463fb45b5850308d22dc4126865126920564ae9885910ae21bc418920918152dc6a368353016e19943218ca51ff610345b84b6ba8da0d4c05b8ce71a2e19442068665194a3fea43fcc7d031520ce38492f08b2b16b432d81f710fd0f7e3218740831729bc0ae80b70dae158c2ca883303162a741a9946d1c2a3fa458683df2be609347d586f7076a0b444509213178d20ce3b38d2b18220e4c817418b816e158c0ae86d710661c74281835328da3fa470a90151fe22c34af9875507a2093437b90111142484c6078a1b16360b7c42b95b10316574a450c5030e3a22a4451888d227e0b7499195d29067346c6028393069659ca2cac0b70ac629bc0ae86d70b2a20cc3b38d2b205e18ec1ca872916ee228caea913f02b2574a419c59514de20cc0ae80b708d21c9436b866514020934aea86472b960564ae9885910b621bc41888ad24125a9c69348339d0209740ae8a6f016e165417696951066158c7f493711dce3edc16589d29067140c17686d706760d1c6348b8d0c761ca445588a911461f7c411913f2cd2574c63281590dd648a41bf831b168e08ec0e48395059609aa2cac15d05da02dc2b18a6f0dae347468d96950c762efc39488a9115e20bc3bb8c5b068e570468496b316d6191c81043c78cca5aea1b0c5652869057652e859523c205742ca836114de0e7c50083c72b5229221e3c8a118b505762ca836114de20cc234850315fa0ecc37886d718fa2f64a3682e32bfe057c0ae83c70c1a43021e3c503078e49848c44c3d8bf64c525f3c435262a1a2427045cb8bf655742e54aa9818e0af2450c2e307661bc436b823f070e5854a0586170bde195c32e85011a32337498a8d08906702dc57e88551809027631b840d0c861c8433482d12602092423193a50522072404e883325f52156374864317cd0f1e0ad858f078e156a1b0c59507661bc43a180b70dae158c3b38ca3198e140c1b083830c2e0b8c634872d24ee18ec8938aa9115230f4633882f24a50d8636b80b70de21d0c3b383b31cfe1c6c817885507120d8487c865f11422f1a1b0c503116e22d444683612d49331e68d863b2aee316a651c0b7198e3304ad78c2e8b2b16545564c7d8c8602dc3748be78aca1d022cac5950eca338c05b86650c8649745f3834b06a615943218c7d24b63294651840d1ff1338e2ca87650e3e02dc36b864324ba0d4ca368a9d0a064b6492d873b0d6250dc2b78a6f183a438470a8ce294df02dc53752d9816e159292ec6e92429307631b840d08d2199432194370ade438442c886f106230748b04ce390ae302e6329311181532969f6841f08ae1a4260ec5ef27e52fd642d90e0955302dc47ec5632819228616883eb1fb921565ce93888b2b29245558a5d2b5e2a7205bc8a10b2a0e4405b925d17ea292416f8aad07721bc41c18721153a23f447f8a010a061a8c12682d7155254743318a7f21fa162c23591710e920dfc45a815910a916562ca8a3297eb02dc2ca91e11559228692e864f0e421654a368353016e3074aed86f114920ee44508bf51c423fd4b14836b116e219487c86550c6611c42c683cd1ea52fd6524859528da497460e95db0de20ee44508a33073a02dc39a92d9116e219487c91250ade1974acf8cdd19ae597c67148a1abb629241dc86f10e36307492e864f0e421654a368353016e1b5c7038e05114258a445b90f90cbe19745fa850327d52fd65df8cdd08e23cb2450cfe31c0e1c846028ca516fa197c45090f9167e22d412691112a3a2eb45fa4ca59c0e094c1e6951d163a16947f54c9b9fea1cd47f84c1d8b2a51b436b95db0de230741dc962d15fa0b7c64d95750d463294b2fc70905be0ee43788df725b2183445b90f8acb70ee47028df6ac5b2f9c60282e30a06185a60ec59517b22bf460e55f397b20e4c634525d8b2a0d4ca3680b70ece159c80a50478a96403a740c395155539360fb85dc975b162c8e64aa7975a3d4c2c5925d21f116567268aa714920d1caed83b90de21b5c54e859513a6197c87c88b9116e22d43f3882f222255a4ae08e810bde2a5c50082cb047a0a840f781f72bc22aa2740c725049a0b5caea951d02b257cc53f45959c9a2a7405b8aa70736576c17695c513ca4a7c0ac85949c9b02dc3b395db14920ee43788aa70e4a1b5c2b39047153a2aac7409277251629fc2c789e5079a274c32f8e4d14020934a8e4aa7954e2972b15c88d2222421ab0dc66709e21a52553d5db0dae29245538a9d152e161c9734aa785c60ecc37886d7153a140c3518aa90e12185cb4c8df70b56598c5534df78a060d1c378871b0dae56c4aa5889703de37dcab446178e36185aafad5552aed576e05b8aac95db140457655af8dae5af28a8c6f114660d2c8a855758de258b46498d699ad22252576caed2a6f1c7c40196c4aa23161c94c8886a08f1d9c82353f5818e3c329e5c65f21f14b5e1f4966ea3db13c4b2f95e49ea7197c7a951e194ba2bf451951d1a796228a2cac6f10b1e1654ad0515193a62804852c3911141339e5df8c051a2e2dac1a587db872247b416587da95fb))))) (q (q (q (ReplayFast.packedGroup 6 0x368c36886d5068e0cc40f793e3059208fca05865d0cae1954a8586430d2a33ec67e8cd109e2300a70ac57b0aea33ac67a8ccf2bfa4c526fbc6d71b470e0c1e186f705c658d43574d2b86ba0e82693c4350a9112fe1e1865d0afe502c30c84be9a370b8c1e195f49a3309241604d17a9820b02684c7090cde179a13fc27104fe18ca673c6630bd1338e2d882e50f0533760998110994b1bdc1a082df19492d1e36b8b46998f093416d44178c821bac20b4cc5aaaa49d2303c5030c0d330e33a93009983078c959849f05152dc687992948e631cc41b1460796e2181c30691d10e513296ae795c0994719ac38295ec86071fcc1814c7d8cc62612633c6d7267d31960cb933498b716b432d90e698a70bb41908101279d30be88885030abe1854ad84c118b564b5494a4c0f8862100a606c049008e068a601c6410bf6300a605c3c9279530160fb88050ff60cc2601d6590bd1223645488a3111a44fc8434bf1821204f25e2c13129e12efea60828e976f09249e64ba7a2da2d7445b860d11192df61cd90d50c4650525bbc4651e6d2dce36b922c96e31c64445888d116a22a455d48878cbe221c84d880096cb025c0b84b5d8e3a1d1445b962b11692d6627895a4968f1404b3645938b2649b259fc3c50cbe09049a84b2d8a2245dc2ac4b1d818e19d48a1863105852c6e05982c690d342744344b1988d658fa586c72b0c1256e257ad11f116d2b6e31482908c2f0b8430b4acb8c8e0a3a55dd36f0e512a9e323829094df17c498945dd8cae177250dc38f047e18f48eb49efa2221dcc95795b8937f483c8e649858dea1404426882f0a3649c4b074891871e4caa1c6c38d112125ae35a85b3219e0c6a4a8ca5d07122aaa459c7070d9d21fe32193e490e30d2c37890a48e673ea47f74417ad06105a351c45709b5172e332876286fb08f416592e286c318f4abb4355a2725aca0c5d09d07150576b3d8fec816f0534ac9409d816e1b5c0ae818b0de221fc1aa839d049a194404e815914de2a7423495d310b2215c42d886f106220bc45d920906c20ee41a3956921f24494ae085ef0cbe0df47a98bc5262a2eda1bec0b702ba21fc1aa839d013a062c3788a6f153a2c340ac95d310b220c4328824d08d221bc9048361068e0ee442d88bb10ae208c28186d70b960df21b0c36118c90df61a986f10e3643e41be860d079a22ca2e5c2ed2c12571458b437d8aca3fc204ec35510fe05741ce824d0ca251fc16b818b0de21d0c39286d72baa4efc1bf837d28da0b7417a83ab0b96027458d86a30e6621c432f887d93de43e2438c951154e47fc5e24733849a1c941688f2d0cd20f348f791290b1902762e5815d10fe0d541ce824d06fa0eac1bf86c12baa51b40c593bf0de202dc36b8c0518b602745df865f21f222dc3fd882f236a1c3c0f781f70bde469c68c409d937e1ae41ce824d0ca251fc16b809d10fa345a2e5c15d10fe0d541ce824d06fa0eac1bf86c105ba1ae40c58651016e330461786a3198a37dc2e585ab19850d5643f818b0de2057454e8a1b06a651b41aa8a6f0e6605740c58a1b22a11cce586873307722922399cc9b079a27921aaca1b28da0d4c54e887f016e26141aa81590aca5a747838fe90c6e21c41808a3286ab261450d8a9d03161bc40ae93bf15761ccc58d83550b0e162c59f8b4716ca2d7416f86a316e610d4384866d278d1cce1dc83bd17190d560ae818b0de221fc50d835328da2a744c28469157618fc56593bf0e862c6c2c3858b06aa0b7436086a30e66429458e8c03181a19b421a93c68e6751b41a98b7d171a2bd45e243558c7e51b41a986f106fe08ec56d90a5210625ac70f8da30e660d5256dc37f04762df44a78391165a1ccc7f64acb9c2a3fa484b83910756420c5be4abb83161bc454e8985161a286ca36835302ba094c1bf837d05ba1b041d583cd0d462b6c55d8acb16322bd61c8965a930b286ca368353153a062c378815d016e1b5c5ac8bf1185e26141c883b905be38147f195b1079a22d4ad08af496d70ef49e549858de22d645f88ba7069642921aac37b07561bc432f90f9116e1fec45c87e70c7e459484183550d5626141a386cd066526164c28c531066319a596c37b07562cb44a8863f176e20cc5e2865706a92c6e9138748961b56842c79226943721fc0ae80b710ab0e6c42a48a19e4605f4767487f83161d0c0ae80b70ac61d9c43f88a1073259c2450c87f07522aac0ae887f05da0e0c5378a9d0a06062c37886d70c764a0c909858f114644fcae9815913ca568c4508b47165a0ee432f92749143484c457877714920d1cb5989d290ff2a7453780b70ac6062c3a187671cfe1bc40ae86d7205e21fc586824d1142484c607834b06a6405243fca9d14de02dc2b1818b0e861d9c73f86f102ba1b5c43f824d2522575445083ab02b2484cb5288b52b4243e458d865f2b8a2f1a43fc0b70ac6062c3a18767205e3a04500418b955a062c0ae80b710fe0e6c3b285652ce121fe0c5838314de057405b86d70ac621fc5b5824d06a651b470a8e1916e219942818a1b2ba643840ac856f17b20f445bb872d23c52f661c086c10ec52dde45485030dae0f44b1288b29437215c42d8a1b115a484a5b8c6d71a36316c909962911512dae0c58a6f075221fe0ae83991402057405b8399153a1b5c43f81592ba6216c45696b51555) (ReplayFast.packedGroup 6 0x1914ad186cb22e23cb2846c253218d0c0e846839703960c0c454514f89e2199c8a751e184a64aa28ebc5050b0a462a8e8d58f10da4a525dfc66904920b445df4d119a22519a68bc66904920b4468b8290a3130e1c5045177859e09145494bbf977e0b028b6c4691089458628290a6a2a31b4cb19889710061dcc98390ac94df18e4537496b8d9625aa796c7251e59449e225964a8827192c209511f84ae56ca885c3892bd5441e2ba927e9b4719046d150f38dc24ca22eec6f90bb9439e36e9212a1cb1914b5650cf8e424c02860c6e122c1429631c9312a12f1d94abe50878e4a442a5e6c6d9253917062f885c124792ebe5de8bcd084a2eba602c2e3180a471a810c6b1286d3fee22e84fc9f6f1c14b484f53a92643a4b564f3789e2136a70ac1572b7a0d5a2e8d39d0ba1349e0e0820e99e7444444246558dae222c32a451f808a010428f4b47904620bc5a34bb7976e4a52617c6492d0512162068484981717ec2e74be780da13f2433c5f116e6219c8b94bb78be22eda5e3c0c7213d121627384849787190c334872105ae12741688249073e5a825e0c5ef105e45ca5dbd24922e5217e94a885f2af12db692b917295db19243738ac98dae208c41783c08f0720343d281148cab1e0c44b88410783591c8b942458caa0f04122809c87832bb43b28643068e0e0c1c2873d0dd20d4c04e83c1201e06bc2a5888915912c9e07b937e95db02741e082cf1549195604e83c1048a0e2455144bf84820d8a199c389157109161e082e30dee0eb41a38e23112a1fdc199889710061b5c25f81af2c260d8c0a1824526d90f067118897100644441a386d70dee0b8c1e095b1185e1854b4944bf8dae2bb2167cbc3097e2edc8b683c30dee43e432a8c0b224a0b3c171809d164e160c2bd8be70c860d1c57e8e23112e225440187f723720cc40f78b6d17822f1c39e4ccf8e12349a5e0c6b10dd217b421a8c0096db2f045888b6d018e0924641c2d105812f9e5db916d178602741e186f721f219745ce4bc397860f0c37b8bb721f2197432a912522da0b8c1a38c8319fa33c42c38ced187a1c2421a931519f617b42f786d503de2f9cab44c838dee15d42bd8cf519d630f4384843519e617b436a81ef1c2a2f9eae68330978f15bc2c185750af62a844f18a19152a031c5f34bc3976e45b41e186f721f219744a84b9d8aea29f24a8cccf0aea334225fc4bf176e0f0c4a88bc322da15bc167874306ba1d9c8f48b9d203a0f5c6418568973b2e741c3857516dd2f0e25f89510dee2edc605916d0e861d9c2b491e923be0b445e18bc68b83219c2e049518e861d9c5db916d059e0d7479b857512a240ba79bc4bf154533fe67f857519ed3b3e168953a976f22dc4178e23116a200c8dc89fb1d9e0b3c3288f370da21b5436b86d90e7a28b454688b910f24b942f785fb0d162a3c5db91d927bd3cdeb1a88b69d9f3b3c25fc389097d3b3e45b88b5100620bc8dc8ecf1c462d8a767c8b7105e1fec1e182e30dee0d1c19881ef1d9e0d1c5588a910daa48f4ae09569156a2a642f795e09d9f3b3c45b882f25ca17bcab486d715213c1e12582069d9f0b3c3a18353068e3a043b38fec9d030e1451c441987ee10625d3c80322222e9a73fc6d92c6533be67781271609388e36b96329c3f191c334943c9c33199c26e4ce78842339a6fbc5ef22e52dde32e8b76978745b460585751785368e33196c09577225c44a877320e22aea661c66725e9300e2ba92f28edf00cc3b79488974f4c3c2b04b398c765902593c6f70dae1faa555c5992821280636c95728fd70b8c38f85750a062e9a357c82f0d5d18de3908cc28b831b5431b85c086cb1944ab042cf859e0e0c25f91e314020e0c1e182e30dee2aac35787fb097e2cfc167817306ca2c9c2ba916d116a22f4401877721ca08ec1a38a2106620fbc33a80c703de4d021b2c2cf14020e0c1e182e30dee2aac357882f109a1fec25f8b3f23d645b445a88bd10061ddc1b2834706660cc41f780fd042a06cc5518a2116721fac6b24b3983de4e1c38a84210bae17bcaa88ab495570b3c1c184bf15552c9e1c183c305c61bdc35787fb097e2cfc1678bc316de0d1cac88675018e0924198880f03de4d041f74a01859e0d7412e83a693f30d1c1994927849219a416882be924745a445e880910b614142c3874d0fd318442b044bf8dee1b4c68d43458aea46b2167cda30d3e0e0c1e182e30dee1abc3fd8b3f180628041678667068a0e7c1a3833103de564440781af07de0b249ef89d1018e0b0411d90e52816202430889ff10b615d42ac43459b461b646fb8a2c859f2804601838307860b8c37b86af0ff62cfc1a2839f068e56441998331101e01040d783ef042a050c07182cf13f2230c3f4865d0efa4644a0584e9048a02e425f43459402300c6d186d907060f0c17186f70d5e1fec59f8345068e56441998331101e01040f783ef059208540a180e314564f7c4678669049238621a2c3c305c61bdc35787fb167e2ce44918b27124e19741a395910cd2502c87c8331101e08ec1a281ef07de0b2410a80e31c330b043be80b309d212fa500cc031c320e7c5004e199b461b645194c0387060f0c17186f70d5e20bc3fd823f2ada502c8b48657117a45b41a3833103de300c2bd85750e2a17bc54a95e11541300e1c183c305c61bdc35787fb1bee)) (q (ReplayFast.packedGroup 6 0x17c438640b58de22dac45b882f117220d43f386e9000a0ef432f898d132233dc1df847d0e861b4435885d50cc634b438687110bde17d42fb834f262a469c94e85e5188207bc164842105420a9430c80b518c212f43bf883b19a613ba67bc6f10dd233dc3a483b9189933de1df86450de21d0c00286e90d721ad435986b1116e22d445e87fb22221ddc83f85ef0be2340c33191a7253a07bc1648229189a0aa416783b9068e18cc647833107de33dc23186ad070615840ac954ca0ff22dc41786e90da24dba83cc6e9188134b66388c7d18b133be89f927899a75a04627d09b26fd0efe1df8cd30dd231341df8cd3000a1ba4619924d18c10efe66983370de2001435c83bf189e33bc614958b21f605645b595a3170d33be6278cd3188d313e66986f12516291a1dfc005077e18d466986f10da2313c9458c1a877f1bc41c483be989f1bc43a18c4f25e5334e36892e6978b18e47fe4337978a027419b4c978be255a260fc47527ad0f2e1e583c913ad2c1621884da877f4754451907107661d2219bc6e9183e2c1493e88b7116a1fec4179111189a1ba458283bf0de2001436886b1068e55a491e85ef1a06469c0f78331066e1ab4677931519a6462c67b4c1f8de200143688635183e4bcc1dc8ad4987f03bc8994c1f8de20014368863528492f160d786d125ce2f1434dc00516e2307c41786f10da21a6a60fc00511524a525e2c6e915c12e7e1dc886486cf16641b34b8f877a4c2a58cc63527892c260b69391049a0a4212fc61904bd20fe3a587490c2620fa57fc24116312bde94a88a91046140cb3447318ae209042818635075e0e2494a9223214e1cc4454884b03621a9c41192cf15561442577d65d09d9029e0538b5895bb101487246bb8fae1f3435d4aab938a03dc99e47eb8dfa1faa4f7c577259120f6860886d0e55207e38c85ab163222ac94a47838a0618d4a1045f98a0617e2394c59d229917e62b9942086ab0d5494045918712585c8b1872e800b1bac5468005013a1bc49d845578da2494a289d1010b22261445b4005800a02721fac6d10d6248cc4c2860911521ca2043d3150d124a22002c0050dd6155c04386eb14bd0d9e98a8aab178a333a002c5f90a26021c9c486eb0da20014873930906ce488c44b83892c66307a1b3c3f50fda19ac9c486eb0aee15cc2b8878307a60e241b38b9e8f072c2457f927b15ed001604393890dd60bdc36887830aee4f9436882f727121e0c454882f0bf20fd428987ed0cd61bac1e98b8f000a0d9a289d38905ee1b442b785130f07228c89f87828a271bac9c483f50bf2021c2899309035e0e2457745138ade19ac358859b0a264f143049233192e091462a4513a446218c2d480e525621b442894087a7120fd42fc866b0dd61ba417b86d10d620d7440f8173226a5aec1e8856f0a96159c81e8a9f07c206c4043872c8f07140c911907f25fe43842ac8863115211b42d488230a1e144422480f9028e1e0c208481f8dd64fca3c8c66d282d17e63758ab28b97159caf243f5813a0fd46964515806200d428a4557848a3172289c5031152228c411913f0a1e462c83c844909da11b4b0e43f5987e4e2437582f70da20274332940d000a06bc0d883672446021c44b93092c660fa438886f318d50d9e04e81b1035e06cc28193890dd60bdc36886b10ade15cc2e583670756388c44e88970fce210c3b989ef0a224f1498480f90c1618141f581150f220a8a1b3cadd183d00162818719075e09041c483f5261222ac45488a3104620bc84e85130a22143cb2a836306ce03e4353855722e61c44225834d069e04543d1883d103e17e432d88450c76104400281b30f012b7689a8adca81b1bac54f53f3835e279a8e4c1b3035e04543ce87a30f661e040008162810f140c45488a3104644fc28892ff20f203e408a808723921e721fad22310c616a40d892b10a0609041c493091152228c411913f213a1444287907906c603ec08a844907ea1e8c40f8410987f30fc04e53ed8c8a3cb29f2caef048a2b7261fcc3f1a5b34b437986eb15664ec69c493070dd61b4462e8abb9c460ee455d4d2da7121bac69686f1260e347a61fc6eb187e2f246358e2324924ec29e6c52b0a9530fe36886f30dd61ac49e688a9114620bc89f8711171e0d1c9f285cb0ade06bc56e859d18ba473461f53e587a606bc56e4b8f9c462e3a9e6c6d127121cb41c48a0f27631bac9c486d10e5a0e241c186b92d2a297a9c4c6eb0dd22ac29bfc65d0b161d129b7d56918994d4652d8245148d097e12f8486a41f18ec352869d241e46b298cd0fb26321d2442d86a506894d0622f94ca9dff3bfc0be8f4aa66b0d2c36c870ea65716a4210968ca6531dcc94a532388d6197493053138de21d1239dc6430e754c3e2cd93dca60f15d4945530185be1b9444552fb8e96488c45a52f5a0e22daa971c5750aba426c43242a98452070415482068fa71eac3e993b0a5b301f405c52d5850254e295fc6d90fe620bc38595bf14014abe1db8acea5530f9c7fa529d8c8a4a0e3b38692a4ff3df439a8f7aa4e322a4936c82f1c4538461a98a3b013a388c44b82df068e1bdc88886d7154a56c4afc96810b56384455b8a85156630f42a5525788e213c4252522d81ca461a913c2ed0e4a094cae2837f012e05aa904c67b294547fe1ed90d4a3d71db43dc8160a3d3) (q (ReplayFast.packedGroup 6 0x7bc9ce8c391f123e0c3308755108a0a9c25c8f8690c71ba454c45579632228c89f81af15b25a0456942a5958602d404e82a50aae09145c48c51000a02d458c88a3227e20c404686d115ee5a040d7825f1872451456b4557854a001456180b5013a2c64451913f115220bc04682f70da21ac4b198c5117123064b408ad525f9097e12f8c30854b2b0c05a8ae90aae0a945c5824517350a9600280b5013a2c64451913f115220bc41882f70da21adcb4082a50aee218c5c28b9106ce2b02431c0b50dee09144a88a608aaf001405a809d1632228c89f88a9105e20c404682f70da21fe45758af72d020a942bb886315be1bdc1228a610aae2b9a56fcad32d862b7a575c08d0ff202d404e81af15d6091456c4ae9800a02d404e8b19114644fc454882f011a1b4435c86b115d21fe499392fd02b215bc97f81af2c662b62574c005016a027458c88a9105e023436886652d7606bcb198ac0958702d404686e915d22e4c5de82450cca2e8404e96bb035e2b0a577c1af15c12ba604686e915321fe48f14ad58ade0a922dfc40b0bea16fa4bec769069e5a12431c25f15f10a9628188230a1e102c288924d252a488c451814710c644fc2d492ff01ca03e4577415b905613b205ac0b5000a4a54454882f172e1b440ad9633182d056e05a800515aa2edc0ad86350d6e0a9435286f30dee1bd46228c4b07120d9c9f48c36854b02d40028ad5176e4a544568775114644fc454882f109a18d438c86d1054a15c4282921b23ae506c5e285a90e22147c8bd85f50bee25f491642a5816a001494a88a9105e1b4415280b5000a2edc94a88ab02b618d438c808d0b561adc5d28c4518961fe41b38b8715fe30da56ac0b5172e32341c491511891056e5db8005016a18d45cb86d115aa3234581815b07120ec4aab925495ab02d45cb81af15d22e9456a4bc5915220bc42686f70a0a454c388832511192ede62380b5174a2e5c52b4ba5871245425ccc6f5084a19642ec4b97816a023400286b11512199494a88a3227e2dc4a0f96bb14f2475c5434b71951606bc4ef40b58dd22a42046c08d016a2a4a59cc0f923912bce33193c695cb16ac5e24ad18c8e4c1241ec61d09b520c63798bb68d674304437889d22e61a9490b4485837e096a046c09d107a001431a93c5090a22ac43786d11152208c41787172b1e16fc202870d0d4a1bdc28881c90676044c18c838310621ba43b3808d016a310c9f48c62811b1ad4359951d21ca477c04680a8907b02d43748c75048a32bc04e8d25090a00143688503242e333435a86b30ece58cc44b9111107a5a0467486672a3a477c8a7912104a630fa41ec5032222210cb40850f15ba33a2337c66f218120c60028635090a02d4368883d186916069948896890b001405a8581090a20c4568825f15762a4a568c5f11996341455dc50321ce59ac4544485800a17c405a8d23157620c412f85810bde02d40028485262a2c04686448595761604418825f016a12146704abb816a33e2534c631094926fe32286b50d6613c4a8e90e50d2a0704a51827504b520c62f780050b0218d405a86e90da21d9c8a78a93154a02742fc8a848e633f1c2de8f728b031ba43b380b50dd2341c04e80050be234bc33185ef1a4a160467485732d02493489f825f10c2191434884e50b51160698a914f1a2a33342b8926a8a2703ac1588ca6890b001431a9295115620c4242809c87eb1604670425f816a0fd465e825f1902091461a43f584be001436886b10a2618d453483f518ee2bcc61489bf0fda554cb4d856f0e6126fe1e9957b17491cc665a8cb1284e32da1faca6904be0fd4572824515a10fd62898abb000a18d433586d10e6215bc2cd859d137e0fd465947318d6259fc0028abb0a264a54451913f115220bc534825f05ee1b4435b809d2d02388c6138c1317060d9c3988c2a9577097c63d8245185929a60d7809d035e32e234dcc79048a30aa289c25f0dd232ec63f82451865097e3748a75016a29dc00286350da219ac534825f0a261fb42b783f5137e299ca678a6a8a2729a400283d108c9121e35b86b10b2e1e42232d295115220bc04e8e232b8d097e534825f00090cde2108fb684bf30b4123d271252906ee0d7809c810320c443786350b5610342328b39218243cc24381bb04be17dc04081cd0f92091a05ac337016a144c2c1809c8a27144c19b86f10dd21b4434d8ad915762c4a580c40d21ce49cca7a45d98be21762289c6e90a261a6c551499187723534ab4469b866e1a6c05a4951972e155c5cc4513866e02d4289869b8aea0272337c86d21cd144e19b80b50de2001436886b7013a15fc2bd8abb18a22edc61d836718bd0cde05a86e919fe144c002833723a9144e454882f016a001436886b70a2615d42c5858f0b0e2c0c6688ced06ce312464b8cfc8a2702d400286d10d6e33c42c1857f0af62c044a88ceb06ce311c64b8cf4866f02d41c18389066e12f46788c8b0b06571458044bd8aea2a2a19bc6f1000a0cdc50a43bf87720ef45c3433796e22daa05ac69b0da24b9c67b83bf0de21ba435a86b1016a2e4c25e8c710cde191419b8c591a5a144c45b8c410e9211c4796918c866f1ba435b833719ee12f463886f1013a0d9c6208cd318c112f637880050da217c48ae88b7105e1c3205ac6f1000a1ba43688b6b116e20bc05a8c71054b) (ReplayFast.packedGroup 6 0x510a659ce871cbe16f46e94cb182ca059c8814ac583320dfa4accb95076e2b12434c62d0d9616e42db8957172a25641d68ba321fe0e021c5d0a510d20e2a656c461193d1ace37086b2994f189430f86930d2e50fc22fc23908bd327e11b89be992f16cc2dc8c26990b372469d84811b8931fe1a5956698f71dcc8ea4c799a8a38ac2408e3298ef11844df4c6380d2019416d4c5780e201bc4df4c519bda36f41318d40989737542eb8e0c988f0e54b01452f8b6a16dc297843a988736e42de8ddc988317bc61fc61f0c4a4a0a61dd1c123a930e650481cb156530de17f8dca986b398472984811a9530b66e98e2105fe360a614c5b30b7209ec613c22f03cd305e6a48dab01ba051c6884c15820e42ea22fc45f137d304655985f1156d2f1631186290d252ef604e8d00976f11742aa487788ba46022eed15d10ee17725d3c09d13612e6e1cb88d49733116ca834b97a5ea22525c3c6f10aea1b5c677942e8abb15dc2ae4b198d621adc58c4b858cce0134023847122ad2db632e9312967319ac382963a81f703ec8284b25847a459258dc6fd077246d2433c6f310cd2c66024804d0a912c4691080ba960702ac058864729452bfe1f583e720392be619581fc95ef0134a7c4aef81de03cc9dc4aeb8ca21d02574c1ef16352b9e2358885233a1ba256fc8b510062b661d9838a95af0b7c372833d2a952b561e28ad38cbe22c2561c3531fe9248e1cd95968e9b19441ce824d268a1d02309c1771ddd0da62c3850512462e9c1b488b50c261d32560c45108751ba637f86e895571c0460244e388f2030c27149ef875e3f0a4dfc5b50b66180a436d0e710da43ca4c5c6db2aed22c6458898b0d424d324c5d0f90d3a22c241fc85b117621748b483b3107d26162f685e707fa4ce24bec23303cd0bce1798257070125ee9eb8ea492a311cc9f64863863608ac6d348499e7205f4774481f9dae05f47944595847a0b2c2ca47e9a0e244fc28285870fd22002375c76517691ba632c90ec8d4b11acaad469b824251bc9a145eba9aa173a2e8c5650e7d16fe1cc95d505da4be49b592288b23022c0154589a53215722abc6ad0d4a1a7c1c483b32aaa3314ab1872a8a3f0ccc5324515800a00ec01c831e89e713cca32448799ae4662232c00500d200ec01c80672b590c56002831b062a0c82203c2272b55097e2d390368377103495240fb8e6a407a05ac5fb0bd617442f3408da2c612fa002c2f70da200140dd80b50dea1404046871d04be18d494a8c11115622a4451886f10462134417913f0b7e143c28887110e1a590c20380fb029217c423284870ae20272243c51b22a610a419287b102511196b2185010b12146ca02842884bf02d404e8465035e1ba412f8ae088cb02d404681bb0ae21c7428086f5000a16ac3688245184258cc01a8407112e225488895b11092338c2ad855905ce147c4f7846f23d50d9e2109386811b1ba455186b1011a0d9c05a81bb04be0014335809d048e2c6445489850afa2b621b3c0b504be02741b381af16210d9e05a80050dd220c455142e98cb2422212fc0b50376145c04680050dd21b4435882e916021194338941f2d46167404e854b163220c44548823105e4a94b0784050bde091c1b3825f18be26fc2f3446585d205cc0dd80b5000a0bdc04e8b191152208c633882f2b82052442685010dea091c2328aab0a3911962b8857918750ba605a809d016a06ec28b808d0dd21ac42a582e9283e16741b38c9f048a31821b3c5710ace4192174c1bb000a1ba436882e906ce34845cc8cde86cf02d437484651c46225c888836688cb41e417486e9037600143688b9918e10ba637481bb054a02d43588c7d10ae0ba41b3d68115050ba63748aa2854b15c42bc8cde837702d4002869b048e001405a809d0d3620c431a81bb011a1b4417482a515ee17e40d78adf08c90a961748005016a027434d883103760a9414b808d18be121c2ab42e990c606ec35b83670d62023400280b50d361bac04e8b19114644fc1748c152d02306a174c1bb0d6e218c1b3808d0b361ac43688005016a0a9434d86650ec60eac04e8b191152208c28a8635115621bc2df88a3213a20bc17b82410b220e241b186ad0d4e0ba4175850f0a221c3438884070bee0d3c59c82410c6a207c0af897b2ccd218e0dd808d0b361ac43688005016a0a9434d86650ec60eac3758b191152208c28a88a3213a20bc418863505ee29844c582410b220e241b18c5f0d5a1a9c17482eb02be143c2888711080e25f234dc6e9016a1a6c1228a4e908b11c479b469b8dd2023405a81bb013a1a6c3588c2315de1bae2cd91308d3706ec04686b10d36166c89881bb0d36001405a82a5013a1bac37486b7195a0d9c6428e23112e4444b408c9e8d37001405a82a50d361bae37b85f116da55e234dc6e90d362a0c05a809d0dd206bc58996971c451a6e05a809d03760a9414b808d000a1bac3748597090e2c940538cc92cfa348225cc24d073242e2153c6f30dee31c20ddc863000a06ec12380b483770a9c0468863016a00143589295114644fc0dd941f013a3144b408c38837702d40dd8ad6854f001443180b50d6216ac04682a50c6a2c64451909d115220bc41188ab0fce091c60c82411062315c2a586650e320a5c3688389075e0d8c35686a70a1e45cc202840d0b7a17bc34d91a7137e)))) (q (q (ReplayFast.packedGroup 6 0x2f7c14092d505b636ac14b8083028e05dc3bf879501712f7e2dc85b326c6371411a8ce11bba117c3e3879f02261b2c35a8e2b06420c04481825d27ae022c6d580f9022a05044398d8e923f03e448f4b2388be1f1c6708ddd12d61e7c0238bdf1b8a051c59180370112440c07a80a91c562fa61808114964733846ee845f0f8e25ac5ef8ae3028e18ac30f84a916460b5c2b58e589647371410980eb046a0b6c9aa82971c922c8c1968be91b1d2f7e023823508be1e242d985b9007651040f3936305ee09746a4939b275e05046d58c151b1d25ae72a85b30b72039c06d80e11be635846a480a926c625ac7158dc504ba240a571c441187d117e6708ddd15c6363c0a08bdf0062010c3d4845f0ef6039472a8c4108ba395a620ce571bba2b8c6c7814117be00c402187a908be1dec0ab939701ee0504447812d065a39245aa80e31be5117e6c785b50b6e110461f845f1cba111c72984390876132426585171cb635840c6888e987f16cc2da8c3e95c72b8c5f48df295c7038c6ee82151bba010c01885b30b6a051c3bd844115c60c2472e4c3f861225ba5f4c14f28f52f7e10a82191be6265472e4b5582fa358407582b3292e05d46d54b4b808608643bd4b318012027a591c0431b8a35b40dc923695e317c472e4ae38882338c223852f8a5e394a567c6cb0d6a30a418e937a957f03dc90049958d16397a4b9c441193e25ba4b5c08927ad25663478e5e81530224054493fa8fa51046ba82f7123f051c08a4869992e097404f41f9842e0cac0fc43e387722e021eec0d701c635621ddd3611c4e381a199c3dd066633fc6888c3e86670ccc1d586250c5a25ac4348959058e25cc49f83bb198a1b2c1db83e3123e2b3c1c0833d182a362c1968dd492e71894316804700960b1a434c333077621a449f83dd198a0eb45f48caf07260cf41d28e0690d325ac19983ab10d224fc1ee862d0d960de466491b7075125ae1dd83b5066524fe1dd8333076a24fc19983ab10d2256249fc3330756189431685b5127e42d415f82d1192d24fe66283dd06660eac312862d127e0b4415f8cff1882348249fccc50d961ad418f831b07ba0ccc1d586250c5a24fc0258d110586321c1c083a6927f331436586b5063e0c6c1ee83330756189431682bf058e011c65e43e3876e0eb457843dd87ba0eec199893f064e0f8c6f58d111bfd24fe1ee8cc51c410f7616b83bb06660eac66286cb0b6616d41ee896b127e14541cd8a6119562d541db83b515e22e8c63989731852341a4b9c62d0b6a25cc688868b2ade387462590d9239525ce312862d18a20b0a49fc2d7127e0eec19983b5166124fe1ee83bb06663314365893f12e62fa466492ae927f16e416b85b303d60f744ca862d0d960ccc1d58381077633141db8ae31a0224fc55f893d19612b8e2d989c919922c8a4cac3bb198a16cc6558d0116a925ae1dd83330756331431686cb0b6616e41bc8cab16aa0ed45d1896b03d634045f4496b8c4a18b436586b512d60c6c64b82be87bb0ccc1d683bb87ba31d419983ab0c4a18b45718d1107762e541638995198a0b445a58c97072a34542d98c6f198a1b2c35a831b17bd345664b86cb0d6a34543658cbd990e224c1d343dd95c633141ee868b1c4231ce1f2833287bb31cc1998cc51c3a0f7465e8e8698e716d463985b30be231ba571c5b518e616cc6378333198a2b8c2f88d219c3a0f8c6fd4ae386660eac312862d19fe0afc5ca83bb9326265419983ab0c5a1b2c61283bb070232c45714333866629425efd1af17bd345618f83a886670ccc66283471c4134462da85b90452082a664ccc90096189431683cd23063322199c3330ecd3146a498c5099931b2c66449738a2a25ca683c62d0c4a47bc36486cb0b6a16e42db90b5062e0b0415f83d90182066c0ca93749a0b189430f8692990f00e42dc85b7012204040154c3986da0e925e5d65313d92dfe36f872a96632cc42d98bcb198a16e40f58d0116fd0cce1a3833318720e6c66286250b66187c7048d05190e38743498691185251ac8e591771955321e682839b19fe0f5c66286250c5618b46838d5b05821a3464f8e0f08aa137470684b522ee321a683c2b3287d341639a8cc51c2d30e62d982d7198a16e40f583471b7a30e451d4d038336044261cc2d70b6630e267fc5b50b7231ee116820a86670ccc66283471c0d0cce1998c7b05ae570a63dd6611571288e6c48d9b0bae3642199c9150d9631ec3168a2306fe0ccc393851e86671b2c3168c7b14460dfc35a8cc506360ccc65782d7192e4e02511ca2319fe0cce8c482d7066533fe66286cb0a2a18b467f8ba306f232c41ed4cff998a1b2c28a86b5063a040488180910b6a0c6c85a86250c5a0b0464b82d71571288e66286cb0d6a0c74a1c839514462b445044c7b852e31ec1eb8cc5068e382263dc5b519fe31ea680c33d039636f263dc5b50b720a5c1078cc51baa0cf4365862d1a020dfc1c185b3156e2acc51d865b07320e6c5048ab9234231ec3f14d018b6a16e414b820f198a34046ea8ddb06da0fa46ec4d018b6a33fe0fb8ab699f329448bb8a6499ef39dc2268e6c99d316cc2db944899c7112c72b4ce18b6a16e49ff4cdf9ca616f46e34ccd8b7a372a662ccc50b6616d46084cc5998a332e0ab835900ee1552664ccb12b4533166f48e76997b51347204cbb8622) (ReplayFast.packedGroup 6 0x133426586cb0d7a1894316876307020ccc413868f1cd5209e02380370112440c07a83dd0fc216e42d99363009e209c3478dea904f000c1f985b50bae5264530882702be370c1e283c31721057e00180350b6616d40dc85bd0ed6057c68f4ae38d960f743f0804f01a6000c01a862d0b6616d46f38dcf1b6a36647338e8303722b8c1f985bd0bae526458f8d1f104e066c3b5838102be32a2571c17302f203241598e5094e70f740448047006e440c2dc85b326c603d44858a7295830fcc2134a7387ba1f84028805301a637346f28db3037205d43bd80cd052e0acc727832d0fab1f54094477b824a014402a8003096213342658a731cca04ac1f987ad1052109a1eec0e301ca0f7467f8df50112242c6fc4447888a1e0220ec4470f01079e70783e91c65000e0019571000616cc2db94df03ce107473b821919c2378a3a3c0eb15c510760f380031ce633a467b85b30b6e39b420e948102a6353c9ca8db1285641d46ca441d9582398c0f38c37000639cc6748e6d01ca39dc67b85b30b6e1d1c6bd8031274e1dec3c5879f083a11f424f8d4f03ce000c0508007022a0bdca389456986f338467141e7800639cc0f385b30b6e107424f8d4e83cf33540018e7319d233dc2d98e771a2235ec70981e7281e398a0f3c22501ba00bc0018045274e1e2c017877b0f3e16cc2dc85b728ae107403b847d0142028c003825d022a079c61b4ac19582000a688c0dd005e335400185b30b6e515c20e940f00ea11f49ca8db100fe02843c58d11274e398a688c2251c25341e5438a8f084a29e2441c0491105340e0bb949e9a0301844df4cff81c6037469f4ce3808a010c6ef4cd58296384a662c1772c4654c265ec0e51ac532be04e8bfa990f189431594790192068426d4c7587662982639c6250c3e1a52637c23921a13146312861f0d21312e5128c41859e289a60bc8e5059e23725efc3c306652c9e0a08b26964712c42bf858c8f331f5c3cc4af18eaa1692560c5b3281d29ce73d8e650a32365a4cac3c5066525be66a919a8b230124083859092d7082c6f2409fa716027a4acc49b0ad924fe0aa94b6910703fc881400380063962434c5b30b6a29ca001c0031aea18ac30f8e5726ba159ca45807108ba0b5c2b2801f216e12a23bed60b216d15161af832d147914be35e86c90b4a167c0ce854488bf0e1c52d4213893655220e6c45d26b904b60238c8681bf16d42db8ac0801b126c2b240038006084c7058113044208746f98acf1b89000e22f8e550426382c0a480031b1e03dc06f8d49025a04543d1800d0f9621a2096c2131c1616cc2dc82f705fe0bf46e28e2b050e07aa06fc0031b1e03dc22f8e550426382c0a481130c4a187c070800d022a0bdc17f8dc5159e517434a400d81ee010472a82131c16052401885b50b6e1e743d187a70f0211044b784451ca610ec28b812d065633fc6ee400388be39541098e0b0292044c01886cb0b6a1ad4024852f0efa1e8c07280031ac200fc3bd87c701be371418f82ff04de04546d580f5001a07340e885911a92098c6f98a37132a2bc22c8c5b90b6e00dc2c840df88be395407280310a5e084c70581490006358401f877b0f121df43d18049022618942d9861f0b7216dc01d8acf01be0bdc08a80f5000e03e40158dab0116352404f825d12fa1a5206fc21302262b3c6f9803f1c16052401885b30b720c8c0f58ddd04ba514a001c45f1caa03943be87a30a5e01241098e0b029200c42d985b9110637cc0018dc5007630546d580f9022a0bdc17e832328ba07ac7158ddd1cba09741438b4b1a921e2406f40038efa1e8c4418df308be3954072852f0092084c705814900620bfc13781151b56000c0068c150ef600dc3e38d4904c60732441c0490426382c0a48113159e371417f826f022a36ac07a8b2318291df622f8e550f961df4434c0e701b625ac6f98d611bba1f8611482b122311df6018845f1caa14bc1098e0b02921e040218ddd0426382c2d9877d0646371417f88d28efb044c36585b50d6a42d418f452f888211142978e5681bf01fc06f809e88bf084c70583ed10d1084e22f8789042625646f980e317be051c3be87c70f3e0f9c1f58e491c560db43f0950d240e097416b8dc5074a0bdc441800d02291f863be89591be60fac71583e71c920db4071814708be1e7c3c4862d0c3e35243f0809f2736001c17b893f051e0e825efc0f101da35246b087e116ab01f404f4b2380ce063c09a4ae38566525a4acc959042521a64ac8df28efb36ac07c845f0f3e051ca74421388be1f1c08980310d921b2c2dc85b719c23774021896b042637cc10a814707ce39243be829705363584023886915c600dc07480890056340c0644ae390d233846ee82131be608540218ae3006235243f08c1690d3084c6f98ce11bba00c4021845f0f8e25ac10a814707ce39243be829b1ac20a5ca4b807100da155472b477d95c61dfc3ca862b0c3e1df41f5825d0fc2397c7158d4929263584a988dab2b3a0db42528735074d1f862d985b904ba098c3f08dc484272c8c6b08bdf1a9201f422f87c719c237744b5804315c639543c48031028e21a46e2950304261dfc3df8795187e060c5aa8e48987f02ec27381b496ab05cc5aa81771b1e49146d54bdf9646358411a845f0f8e33846ee896b00862b8c01885b30b724d8c0778dc50426)) (q (ReplayFast.packedGroup 6 0x1c5a227c6e7185d1066124865128fd0f761c2861686d3012c02386310c4e0b1a1afc44f08310c1e0b282f52b450ace06d94fa83ff4d1c00294ae83cf01cc03b8123023a0014a804055813a2a2a028ca5d00a229940028a2714ae296c2818055170d06b69838a5a82bf09d4947412d8dfa28f2028ca5714ba001451386d100a2298c1c9815f26122954454882f06965704388871714b21bcc2f7812c80a3297436886b10dce50dc3b28a5f14b6014460e8a5282bf0e4c98488a3227e5a0452d412da62a298207ac34125a1037e2c5878280ab0d0451e40518a061c742b785ab000a289c368805114ca015452c86f5179a215c2ad91cd14aa16744ec817502f2329451e40558a061c749028a552d02215c9888a3c80a3140c3788cd319de295444a8df7229d013e2648ae2801f015400180dd01ae0f740288aaf1a661a343f08d551a7a07fc6a583f30bae003c69b80df1a7203f40ba804f01ea10ac3d88d6481eb145c49f8d4e809f014406e800f1a6e2abc06b8d3307ba1f8469e868d1aaa07fc6a585d7009e011c06986cb0b6a1ad469a8d4f08ba05bc5678d41063e34ec17f832b17b5037e00181ff1a960fcc096953f1a6a354c0c08519015353b4447400f81ba01441ee8aaf0d1a355406b8d330fc234f40ff8d4b0bae013c0238c15001d013e00185b30b6a00ec05489c6801f014406e83dd01ae34cc3f08d3d155e1a346aa81ff1a96175c02380030d7a1b2431686cb0b6616d469c800f007205340278d4506fe29841af8d470566066ca5e95450a7e354c43b817b045e2c7c054c5bd1a75013e00780391106014406e83dd01ae34cc3f08d3d155e1a346aa81ff1a96175c00185b30b6a30a469d85bd009e066c0d68b1e809f34e435e86250c5a1b2c2d985b51a8e0e040bc8a61163e06740608763132a2f22007c0dd00a234e41ee80d71a661f8469e8aaf0d1a35540ff8d4b0bae034c00186bd0c4a18b436585b30b6a02a46148d3b0b7a003c61b8d47070205e45308b1f033a1d8c5ef8c6a801f014406e83dd01ae34cc3f08d3d1a7606e40018aaf0d1a35542de8d3501f207fc6a585d707e6013c02a80350b6616d400f807b01be351c0bc800f0eda2c7c40d87b9033a526421581630b0a354a06fc0030d1a355469d85bd1a6a1b2c2d986b50566066caa292431aa6350418f817b05fe2b32054cd390fc234f43468d550c5a1b2c35a8d4506fe02a400f80df1a8e0acc0cd95452486354c567831b1ae605ec4ea40df8b6a0d7c0bc8a6113b2175c0618ae31a9502a63f08d3d0d1a355402385b5186e351c1af817911c229844ec91030bae04cc06f8d4a80a30f7407280d302be32f4054804701121f847198de100a2079c07a8c3707c2392a0f3c5b90b664d8c6e494391af2240c12e953881eb03940af8d9307ba000c2dc85b326c637240f385bd1ce232f43f08de1008e00dc0449103015238cc06986c90c5a1b2c6d7837f022203d42a28e4a81eb08dc04480370d7a1b242da85b70566032464381a129ba430c0aa854280a303940af80030b720f742d993631b92079c2de8e71197a1f846f081b9008e00dc044910301ea02a402880d30d7a18b436587c50f961e8c1b48d930b22392c159868b292e0324066872906fe0c1a1b4ce33006e1dea0f3c0e50b720f742d9936302be372465e87e11bc206e402380370112440c07a80a91c6601440f38e4b06d21f143e587a30b22364c3bdc88317d235e22c8c05100a6034c19687ce86d306e402981cf04ba4f5a0f3c3dd03ce08d4072815f197a011c01b80892206034c36486cb056630dca4b8c87022243442298e6c83cf057c07283dd197a02a40f343338372014c3eb87cd03fa0d04a44415f87ba035c0af868f1acd057e0af81ff89962b8a0afc3dd02be54cc023953f0b2200dc044910301ea1a340ff8d971cf606043bd41ff8d7a1b242c8854907ba011c0ac80370112440c3f080d3220a03340b2967f066607fc6f28e7d0bae39920ffc5b907ba16cc9b18003080a16d453094450b6616d46358d131a3e0f0c37e82e306d1057e02380370112440c1ee87e10d1a16e42d99363009e034c35e86cb0b6a29cc0ff9105019a0a5c1598893104e2b8c0af945b105a59fc6dc8dc71b860ccc2eb8c7482bf03d400185b51b0a361c6c48d91144606e41f993bd14c2057c3e84ae38b6a16dc84a482d8006209c2de808901a607fc06683dd220a011c01b91030fc21af42d985b51106516c099967f01be0ccc4168d7f1ad62b8c6bb482d8112441435e80d3019a59fc19980030b7a05cc0238037220603d43f085b30b6a20b418080a91c7a37647178ae399b2175c68f482d80a2014c2d981150f3a1e8c3d987cb291207446cf8de7001233640b1482787ba1a3441341ff87ba1a340ff88278d1e3a1a0ffc5b907ba16cc9b1868d0112011c01b910301ea29cc25884cd09962b8c069882702f607fa413c7e100061af4312862d0d9616d46cf8d9d1b0a36b4a4c81b9186e175c4168763070236a453087d706660f149de41ff8b720f742d993630d1a02240238037220603d453984b1099a132c57186cb0d7a1f8402980d300061014312862d0b6a2e4461b87630702209c19980c9052e2c3c62185bd19be52646e185d7105a29843eb83c303fd2c3e2d98b0f0aea2c5a61bc19b056603225c8c90b1b2d209e06383dd0962) (q (ReplayFast.packedGroup 6 0x563220cc3030c7604ec20c85cf0bf2181c1c4937c8c0f191c303838328fe09341c9895c8c0f04ec2fc85cf0cbe1064181863b0de249d22fcc6df12cd173e20c83030c7602044a086df0de22534601894e883302048ac430382760c0c30589a7083202041de894a88331064040803b007a181c31a894b1366173c2fc85ef136a449445c887923b225fa303c037007a43943038965222a25a2303c6df0de24a5c303460b8606020401d803d08324ed43058947135224b41de86db0c6a56341c1839926fa265a305c03b007a10649da87b12b1a0e0c1cc864b0c16181431a89a12816261a325c037007a4394040864b0cde090443647b1806e00f487287b1125e445449a44d984822b4a181c13b06061362436c949222a2532337cad50cdd20b61e288b08cdf020401b803d128e470c87288b10cba25221b0c953128a250c36d83608c97266488a899e860700144d3830313661b6c040894b072a0b2c1de8a1b1876266c19d82ed0a29136609d80811296259c32f8397059613644bf46178c8217e2303c081006e00f49e590f9128e19748728948827704ec46c45f9807600f460544d183ee2c6a20cc6450c8e24b209dc13b11f20ee437e86dd00ce0194034806b0c0e0b7c46a413b82762674470413b8dba04ea1abc13903550c0e01d803d0c96174a09dc6fd0712346a07dc037007600f47b68e8f1f8a099c39a8fb281bf15d441f83448103134407d86d3010204ec06f897f059e266c4ce830312cd037e09d80fb010213441ab841912ea08fc44888ab0bf2037c4bb45f990de16ac38d8b010cde2dcc5bb89810bde262498a897881bf1b4c01b803d21ca25e406f898288330d5c09d808109a203ec3788037007a26744ad81cb10da25dc872898324ee25e21abc08101f6019c032806900d60d5c5cd899d09a20b3c4704357868e04ec07d84d123aa22a441786f106831b4c388413b89a203ec04086d3250222a441786f12c6600ec01e89870c82173c9da85ef0bb21c3a040d1b709a203ec369803b007a020409d89370b9e17bc2fd8939132224a209dc0fb0c6a46dc1ab84d10da61bc44948245068e24ac4ce8925072604ec3954081a36e0d5c26880fb0e360a5c3208645068224b48738b010cde22ac45489330bde17c43fd8939262a3424494891903de091432e8b1b01010d5e8db8930868346dc49b40fb81f60d041ab84d10de217e420c892d068224c42688037007a24d4872891919a602722fcc3410bf2185c41691b7125520b626882cf15fa25fa30bd1b7124917e61ab834109a25634286c39b073e26544954357868246dc49d434189a20d044db825d06ae268c57e882d12e10d5e1a08357133a25c21abc341136e0974033806905ee0e441ad83a906961b5c268871b007200f47028fe51e0a263c28693ea868303ec1a0806900ce0d5c17b835b039600ec2fc834b07223dd22fcc03b069649fa1abc3572b1a259c4d7896086af13441ab89610736265c167897686af0d5c2fc8617135f13443788037007a256c1dc90e512ca197487c926d116d185e1cd88e08bf3259c1cd899a86af0e0c12e823f1a56134423282cf006e00f416e83b306c645a487288bd12f2224c5d34341889e240207dc617089e24041a0840d00d2019c1ac803d00d646dc07d8929068e15547fb40fb868203ec4ce88d9048a238207dc40d00d2019c1ac8037007600f4035835712b60d1c7bb8e9704c6099c2aa80fb0bf10d5e01d803d039617647bb4341889e1344033803b00d226cc4bf82cf133626744b38357068246dc4988391039649fc7ba47d18766512a2fcc5f920ce1a3c7e94617936e11f403380690fa226741ab861700ce01ac2aa856d201126ae020921e933b0bb42324995859e24a248cd1b7125d245e1dc8903868e0fba449c57f16d90c0e16f83410605220e2d59194905b0e9cac648278a0a4fa22ecc3470696256a2c8c3891d01134626885d90b211f86033806b0aaa403a3e2c34b201117e601b803d0bf1176626885d9002600440b845f99d5241322ecc4d100ce005c03585d90bf215543e2891b0ff20f4c5da89af22de16744da843b105a26aa2fcc09d00ce005c03585550bf2209c28b84370fc209144bc882d13121c14a8b81af122d1f863f08974905b109482b47e180ce01a43f04827904e26743fc81af1231209e12289810ff2245c7b289828bf348142fc8981048a26722fcc06700d217e44ba87e186b20d1c80745f9848a260c2b8824520d206bc2ce89168bb313442ec803b007a1b5c8db8765174e1f443f089751252220445488a3105e17e44bb882713021bd4580907b130e575c4ad48278ff2245c83b89828bf300dc01e90e50bf11f86122892b1c46492444045f9925225e431e85f913051f464c7824513451f3e4d0844f13451f160d789b08bb3266c4bf8765174a26da268c54309a24cbc3b285d889a30f3c12987c50eca13422ecc7cf09a346dc26892fd22821b0423283a889a3094c1e787c50ce6004c008801500d201ac3a785d9058e0b0c10594630d0a1a2c5a885e509a25aec0b547cf879e094c8db964e88330e7420c47c58ce6019c032806900d645bc3b090b10bb20b1a3d8c6350c7a24da3bdc6d32835185e4c7834112e117660098c648a8726e44c985431c2116464c989b9048a26922a2c6d50bb1150e4c9846522ee0bb44d244c9a492) (ReplayFast.packedGroup 6 0x181e33395148bf31c243c845d9800a314a1c6c6df071917362e6931e896f0fb4b13440f800a4fe214ec005279d004e25b85a723260a72005c0f702290006240840f0f160284000800b0025173e13e9538888f0394223455f890203120c6c18d028203dc28c830328e5150e1f28fec8a2b0e74a1a450d8c9e431a271cf4903123bf226cc1771d791326384963a88ff0a6c77d446582961c42227d14f23be08dc278866708e2136c64a8455137d0c7e002831e884f020c06b817b0f3a1e7c8c887b30f7a4d3c0b185730539106629592c6882f17f48e24093a3ea033c06584fd012619a4a8d439780224d021a7c0d719890d361c9839513e10c0e3cb88290176002c21342a182a6498a14ec185036909b626580ca8413055468741ff884a4e1a09dc0c70cea0f34928410f802219d438484350bda2f1c2718205225247e40998548818b0374a68409b82aa07fa042c29d05363e5a040ced31d9a0a64776406b80221b1c8b8914680d3008c013817080cf0fb49544065800a0bc4190405b84aa031404d403d8736426201dc80922d2216c457855f007318243974037802201248cf402d8652271200bd0391d46120481a4013806a1204224925e802302040098011002e2382008c05b00220e241d786d308ca0b74ab284be802f267400840158c6212a2008c8d1005a0044040806700ca01a4035835b002a255c4e7834b072600ec2f78017139600e48ea893d1146191c84e948d134a00dc1649651187500ee0168011139e0e4c1a586df007a272430b803a807b00b400889cf07261b7c8ea88a9105e55a44c9403b802200b44e789cd0de64dcc3874037806e00ec8e94017807600f4087401580d2019c1ad805b07261b7c1a5801523aa22a441780170bde1c5a00bc34b002a0e4c8ea88a9105e48f41508908802b00ec01e8085021e02141a583930cca02040338015002e01a4035813b054208244e386f304da10ec2a98f8f201909b604089532d7626844c383af180904ee13689c0810b2e9c1a585ef07261b7c040808512961b7c1c9834b0bde021409d834d137a4dccb03413b8dbe0e4c1a585ef010a199409d96bb06060d3630b897f237626d2181c9a1130e52349538a00827717bc042813a84db06bc48e413b835e246a042c4c92611016e016890e8073020401d825d0596072c6318f6a805b00b403480852b1a019c1ad826d00b500b6390808100ca01a41818643010a04ec84b8c6305ae1994136873d0d6250dc9c1806700d61554ac6835b04ba113c01c8037005a00f44b688bf12ce1f848288f111d563bdc1a6834f08160354a42438f9f763a541338f7286070c0c042826d00ce01a4ac6835b20de0e444684303810a00dc01d828b04da019c034958d06b6249402dc34b00b63fb2136c7650275021609d876504da0e6c09d8081002a005c03580850cd61c14942916f06064f1a042c085089e01a4035860286c30eb45554085827609b4040839f18c60212150c081002a01a410395f684db09b409d8081002a005c03582a10cd61c149e3876510d650dc181c3d50e52166c21b42a184da01a4033835b070604ec227872700d6180c32187650cca1a4c16485d906060a843e7895d12ea29842f891ba85431764150956712b50c0e035844f00d2180c040895312aa17c480c42a1875a468c8e3426d82761d94034806706b602041ce8c6300d6113c13686030bb2406401b803b0542231474d82631ef90a8601d803d1f4e3dac2de890084db01a40408015073a318c033835b02761c84032801700d616d43358705250a45bc9e3836b0c861a5c31994a7106e1764804413b8022150a07dc1f70dd1021632186650d25016e01c803b1efa0c0478440118276016c00882cb06061bc45b588bd0eee02144b8958d0706245c4c74085889e2404181806700ca01a4035808507060d82042c05b077a197c09d86f116d622e43f38b250b5618e484180850c8608f416582a1117a1ddc3ef830304ba0204631806700ca01a4035891704da09ac06b80fb06c3563446a40fb807600f4034806b01f63f1c398847f1fc2028435d878e81f7118c01b803d0e6a12b4474847f01f50c0e09d887100b504ee02d801102760c0c3218361071e51fc12688e0871f04ec02d958d124a1bc45b588b7105e41ea1b0c8c5027657c4ac688d10592016c09d958d0bb2559a181c93b2be2191c164947f2b1a09344b88c7f134504ee09d8011121d04ee1c1806700d61434462839d02761cd42aa830300d2019c1ad87c512b904ee1ce838300b604ec164830312ba1bc41a583bd20e64f2a09dc643235217bc09d830391a2016c17086f1167d04ee02d80110f9e257437886d506962e5c387405b8102004e033806500d201aca274011860618ec09d8081083200442fc8967129624c41cb86f10cbe49d41e4897e80231064181847d0102004426c801306c22482009c419060611f400884d90c76197c0098937134208f41c7882c80271064181847d0022136431d86db002624ac1c491da80271b6c50d88e08023016c0098011002e105a26cc081119624041de82ed0a2a0cec0028039007642641c1813b18760b2c4984419807200ec20c800509b20e6484c44d9883200f495983030c7602042e784d9128a268432f83bd0db649d437e897489b300f495983030c7602048e184d912a6262c4a145cf8706)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5322586c14f29852c2e2dc861f0d964bac18f441d808a1072583c2bb27392c06322925695f715ec2b88aa495ef223c99d81168aa705442a943f58aee0fd2571c7550ecd2b5e28b87708f37187c31584a88ee312d4a4f879b0f61028607087710efe46443c594c909ce028256ac27d2bb9232e4658fab04363dea465c21d04423dc2157c1bd055d14de29b88ca95a70894b244acd8452081a560d15f00552abe2818b869557140c3ea4a97a6be289c1c389f094e73c640be8ec494bb05e40bb81751d71001e14d8006949305dc0ba817b1d7d063625d818c946727540d78a3294033b5425a8fc891b308741108f7280031124000438f871e3a3446c49f98ce2165c58248538ae6214c8eb484393f2185442183650eca45da4fcc61510860d9438f82dd14921d944fc8a009437091453c4843908618541d886c105ba1ae4321873d0706286c5008a5d13e6292411f83631012216c0d789d711121ca45228a4123ae291a52ec6151086286c5008a5d0d8209144fd89df2a2e4f8c1658a1494bb0914511c1af1515286e321861507621d0c8bb86b90e7a0e0c16e89f3149208fc1b19169117a286a421c61507620bbc17882ed05ba1d945008c17108627cc524823f070e1bc41b19169117a224c8928749148229342b7857b1202021c5224a1b8172291a446c57515290c2e18586150d72190c39e8765111a28068bb8a50911b185438f82dd111a29244fcc6f11486291c36b89cf8a0615d43068b5c911b0c2c35c86430e7a1d94421d1770c2b0ec417682f705ba185451e47f78aca21fa30aca5d0dee295c52d8e230dae140c38e8897112a222c88888430fee1854288888d035e22145934983852e0f521d8c2ed130628f41d886c107560ed41dc8a0f14ca5a8c3fc886b14aa296c52c8a630da658cc91d91d693070ec436082dd139e27e4b3f87f90ade286c50083ad148a260c5234a1b8d82273c1d5886a94030eb452749f9875a0ebc50649838da6141437a866b1305273e1d683b314a10ec64e783b1075a275a4e7c2ed13b20edc51e49cd8a0a48c48eb49cb927620b24e4c8f921f9271ea0f86710d7a4482035c6cb00d51f2e970912e8f1b040499b41d58eca0d92008c0470021074e00587a30f1a1f2c0ea81d300a62cc24e0c445297d26fe0df81e4829308940188149274d26f6315862509b926e624f9390872f03b40238157072d26de1589202826f041c09b49b5800a4ab24d9c50307831b5c1e049b188ca16a24d7c70314a1070e0e1820a935b05d40be8ec693532a5c2c38a9c934f32642b88ca0934b03ac03c49a388e219b426e49a1809608b403c46a386be1a8c20f499fa41615924cec5050a062d7a1e4c3c9141d266e13389998b7a280a4cbc2631d3926564ca85830afa15dc6864995932a2c542b88b0a932b15ec2ba8b069327169c830498f8dfa0cc24c5c2252855121e66b84868fc31f842ba858315f525be78e817d1d91121e4b784871a390ae615c91f50c6526264be831a930f0014176839b1e692616304869f0ab1260e36983890e5926062818ad692ff1b74586497985c20e141b1497799de21024bac59727b925c618a800500e608c4a57831c92db0bd40b2837a92d3196c72649678dae1c4245fc469117d25961198239063d258631d93e72435220e170888292bb01fc0b0495b84923c1a4abc23504620a2a4aac0f104ee254ea5194fc92a30384a68470d8de215d43a2446581ca1c44386846525351836308860d24d1062607e818902c51f564a5857522351f4e4a5857517e902e62ba894b0e921d2c42d931a801300c40a380e30ee1001e10a87d30f2a02e400380090fa9253e0aa94d2929b08bc18d44cb88a2132ca8f494b8aea22ec9924949ac5e1e4a2a7c7210cc6153a01dc3892c2e45a401d88af0d3e1cb24a3c4f728c902b6a5180ac8e271b54a0387128bc3178485a49458e3a45b22e1c033006a18d42e149438e32140c92791cc92831b7c38545c38db6170a49ec32b2c3d21de106820f00ee00a421c4011802221da49dc011199124e60088cb0926f004457b4935802247a2499c011198520ce00888328943004425049318022561a497c0112a4d05be008816e925b0044854492b80224f22494c01125e1249600891f892430044843491d802247ea48dc01123f9246600891f6921f00448844909802245c2480c011225123e6008910e91d3004488148e180224312015c011005501e6008807891b33a7c1318f8091a31994b3248b38e4622ca465c6c90d7e1b1435b8bf083d307a439e48c5802211748b5441b830646920f3c1450251009e0f3807300ee0474091802703c2106a05ac663016922fe1dc92e2888f011422348b1999a000a3c1c6e10f0522462ba9318911b1bdc4fc41b9808606e2436c647177d20de3238d168c97199c32546178c5e185a203c005080d043e2cc810e905b1c948f042b3807e0aca3f0c74316451f3e313898489e711c427945cd8dce1732005c14100151f1607c8d5e84db03b413647b188862b0202dc47900b500f6002803c8f23035ca9845b78b6e25423c7c507181d1dbe06a92d88e63001495c46ed800a4a8218dc00506350c860028320863b001418e46c7800a1bb22e3c0050b8d1aee36c93ea8cdf00144d641b983721dba335c71d1119164e37d85928c9711c48f646178c464962305c70122cd) (ReplayFast.packedGroup 6 0x581c21085ef0be254245ff4ad997e60ecc37d857b0e9222dc45a882f15b214045f58c072c0e31f42f88c0895b341ec5fc41bb95fa06ec4afc00507bd220eb0f933e83770ecca1a81bb0aea252c42d888312be438405c8b5f15be2fda4afccb5197e1b844af48838766252c42d85750df6141490d8749116e22d44018ad911062cdc1c3902883772fb40dd8d0a97db0ecc37d857b0e9222d44018d4d03771b540dd4afd876650d4575849d0da206ec2ba894b10b6257c870921b1889257e4af8cb515fa2fb24afc57507661bec2828749116a257c5f5c2e1070a54da4afc95f17d506ee5f781bb17e733ac57e8c0083770ecc37d857b0e9222dc411882f20f62fe40dd8c0697df32dc57e8bee91071c7c4414ad995b22fca6a6cc0715b32b645014c45a2ee31124cac5a3132a4192647c3e907c235a43884b6396c60e1c6474d4ba16a06fc15e825a9a9341942d3905c9a8f13ec27c807897cf01d45f340ad8cf202b26a0c1d9062934fe041934f01fa2522056c68301e202b269ed5d503324a4269dc4630ac134e63b390669a6f279c2f889e8896f19e425b4d358c8e44aa699c5a7208934ae33384f11a56477a057d493015e552404784de966303b424593ed019929a61778b30895b1914318825914d212b427d90b68d5f1bc41d982e10d5e41ea049c0ed012512de3418632850712dc141964c9a5f3c5c0be8ec28bfb198c2fe85e49363038c06e8e9284030af43348205040248d24b1c46108ba1a624afc5750a061bc4677889519a61b5c4a587d30eea258c4af89b09a5b29845e786f320f534aea8984dc9a4b011c02684e0965b140c5964cdd99ba00aa169c2d305aa01e2405d48d10165a024c2c72f130a1cb241fc6672bc6136a2abc48b0d2d00e62ab83b30aea02e441f88b50ab21dcc01c4d238c8a586a690c3af097d347e28191792d012056889872d114644fc83888149a3b33bc4304d1b916a02e2684c635140533a68f882ac9973540c9c5876e97bf159c255458d8b1a3d140be8ef892330124099819b12312ab622280a8934710d44d14a9d813a32e2524ca8514aa0b3c52040138106004a4fcc5a7036925be524896f03022f7a49cc5731b410c0e44783030f59228607e89388aef15dc45049bd99d23bfa2c7c107266d160e83681811e9115de2bb8aad0b1e2a722bbc5770b062a92070c9ed13b20b3c4eb400181c20002009c0e5002515163798544928f4b0c68442a18cce251a081c103054124e60a194ea924326f449c447788ee27e22a7c5b50a9d211633388448f1f11dc3c7437586ea248261fc0d7187d16561da85949143278c4f6857513c91f86450818302fe3aca2c6c181030a3af21fac58d0fc20fd268bc1ab2b6e041c0154d1593ea344e16789f2973b1c1cb444afb9f863c9c1948fae90ef019c6628fc28bc7178c43b49398c56189426f436f8e4a0dbc49c86ce94ff29fc57d8b9d15092bee2b9857f154929fe5568a7f0b162a720c4c083031120f657d8c031079244e31881c71201235e48988d7059e237a688cc17122930166028fad07ce3fca31bd35705f65304a4984710c6d2bee601828f0c52136a4d4c049034a2302446c88d155a2bec54d488d93522bec4464d0d948e0b3c52d431986320c2c18e4d09a73a083c177831a996332c40bd81811e3533fe076924a99ef12b431881c711f133a60c281811d81338e15c90ca938327040ab831c93830c749238320896712cc4e04cdf846a3c3a1afc45906be52a426e4cd99e4e05fc7e14cd7ab0a142a66ac9df13ae09144ec4ccda21627d41ca8a629993070410345d78bae3f82662c3e51f5d330e35a86cb0d92246a2ebcf8d0bae3f22629c65304960a3a4adc95b273a0a3a61bc32d06563fd2193cf3b1e420c9c7984b77867a559a3adc75b0c65138e2718f68961f2c3c83783e91f5d26b64d68ecb02fa3c7a4d6c17702ea3b0226ccb771e9d021661b89ad09b10206042808118a63efa65ed64f074d32c67b381751e8932a665489d10c7a27aa654c9e10ef627aa652c4a90ad132662388562992b4e7418f4145828a001a00ac6230029321e9d6831c838742d40e1831e98ff08e49d64c758c3e18ac252434d869a281c1c88a3895834f544b68ac098c70db41d34c53853e3e2a60ec723021a3074b024c43863a0c643658288800f0cac0034c3b85de0c7a61bc9ad1e350a0e1f38ff084e70a0c1394085810a02024ded455137930be11481c2850b187c316829284eb09d41428632983b0f440b54c15811604040b84c0f8c424b2a56dc0792966479489a81708c3b187456d471787a206aa38ac45308791a7638a869d0e2d302ea6181aa980b0fb41f28fc085130a24a7f4c038c4258e25fad0630b4e41aa5e4c4e108a62f225f8c003051634fc6f88dfb133636ea5f4c2fb0b3a51e2534c62314d12f7e0c28eb0979319c45dfc4df09c211dc21d47ed8fda19cc91a4ba79e5e05ec78b4b23828e2c8a5cdc04b045201e25cbced902fe3ad25c8ced502fa3c9a5bbc1751e4d2dce2d38fd48837106c778817d1e75264e4c99068934b011c4d24a739e9e3a542af8fc694bb2974539818302fe3ac25a8c901213d2cfe06e80e501ae3a22598c1d7063d2c8e0a581431e012c7e7ec85a71f992c6e02380e900f12c5e1178235063d2c560bf961e961f0b241f5906e9333098c4cc409f813e)) (q (ReplayFast.packedGroup 6 0x1af436486cb0d861ad49bc9355123531e663c831c8003000c73880011aa935be64b86cb0d6a35b611a8da693b327ac1c489d89ad71b2c1908d73144e35a65168d67848a28926abc0031b8216f4720499b85ae3292142c285000616cc7228e871aae266c6e94d639c8a360c1808dd29ab315dc7424d45828e052c6b74bf18d9601cc6ac499993322fc2558cab10712297a4ccc3eb000616cc6a28dc113323902458ce370c5a1b2c1bf85b306422a5c16b949b116239da63cc003080a187c2dc823125d529c60cf941289530a1400184050c56187c25485b318f237045388a29039627da6b0c3b91485357ea3e9380924353044904d5b84660c6a4c4c6cb0b6616e416b873513113566119831b02350f7e14483de9aa7067c1bd4b0384fa50020afc0ef02be2c0a6a7c0f109362c0a6a6c643281134ee86a937116c134e627885649a5f33841634d2b8502084a680c0631a01329600184050c56187c6524d0b82ae2eda684c19302d930ee9ce8c3b040d2fde25a8bf69917135433384cd2a261a5a39dc0050e750ca60cc92b6864f0c9c1948c8a8aaf19142ab86328383188c0e04cfb86220a0a67ac15727660d62678c48b0ad133ae0c181791d951d6e39283770eb52b1e1a58347158d3326697817702ea3ad2663c4cd241932fe26284b6996f008400c801f049e24ca61bcf99186e3cea65ad67b10ed26ee24d89ba882f08b466441c18382105a2efc9790bbe3862655c5a12a321692650d0e508e243a46954c458cca199c2d244e389c6311264ec91d07012b065608167005521f6378887c992701d43014c8d86da0e82645c32d1f2532261e6825322f92b1607294fa86f32b141bc4c81849a4a3a3b8c7711fa10a3ea11828e8547197c15147719f923b547e387711e9d105e20b8206989f188c8d9495b8c8e256a624c4bb269d256e5ca895b082f105c1074c459e923e8c80a8fdd01b23bf2612c72105ae03bc6124c2785a20b5c9014c2582be57425cac1c12ce9048e321872117290486091812100da538a553c24d154d2e8e9339611041d2e5633c895381e2254a255d3b9095624241c043e387c630945ca91771745302e2ba95ba98133e547d8829b1dc12f4e39296b69677142417a811088ff11fc7d04b3586962f4a147c249166a0a3a296c52d237d2cd698190db05790ade59a8b3b048a2cca12dc0cd04b60ada30ec2d70c390f8e1d983e2980f092c4924c03842a1e025d9cbb3172609145d0461d849a194430e8c0f0c652f4e1a38bd298030d1c5ea415f81de057c2514bf9905e41f2248c64f09212f9603880aa97af2fe45f2824517ad2ffe67a824518bd1deeb03877b112e18246794bfd87a2507c360969e97f7471c8b1932c8cd714142b8866a97ef11148c34bcd979a22da5f9c0c722fd20d61a38834975b0ef49e590dd234102be33394931e1a02ba4a2c5ad0cb625125b6c3471fd92ba61a5834717ad20d61da83ee86fb0ed432d837c8dd3313c35244c18cb2109441a887909822ba437446a387520de22c5c58b175a216c45d8b6c8a03572435143e3877a0f8a170c5010e3e0b8437290d287fb0ff4a944bef85a245fc4938d29298242d46014beda1ca43a4422493b88de11b48f5436992760f349f683691269272e49d8307079a4fb49ea836911f1124623889ca816319147868f531089023e05890b70fa2128c2488645011e12925f5c56905052f8e44b877326592ef61a38360970f1b4ca0c932c96c3094c6634b5f891612da59bc66905a2566257fc5432039051660581a881b303640a24997932e3fac1f68fb895fb00c495a87c495d7085c1108f8c8f37000c202879a95bf1b2c64b832087c30fac1f08fbe95b30e1c9d74ad58c0217fc03c4a13837e309a22bc457250d26d60bc903e934f188431386948e671ccc7d483ed1f79265e1f583e91f5902b669480ac8c27265c0bc8612932f3d7c0c18ec8932b1874a9d49798c4618a434a488395aa09f4010954e908f2bfc7dd83e11f851fae0c494312939079e19481e68fd303940718fca813f01f404f47d181e21f44aa4426184c23dfc4cb8fb48fa34a3c246470fa7b226fcab746e18df61bf4522426581e24e42130c2611d22099c7b7426184ca098474546d181c6035c76840079fb6404c7d08efb1e8e05f400346b9a4124f5a30cc45708a2100a2a7c63d1a110f7e31994a309090f763788a130e1d06ee69c81bb07ba153ca1a864307be2ef404e86f1136a1b4438d8cf119da2fec67d8b610a0a0e442d5942d1891153ea1a8aeb0e9a127412686b902b24a8c5de809d0de20eac6788ced17f633ec28287e90b0e0d2c44a8749247a22d467e91111a76153a1eec61915d612743688bbd013a1bc46788c8d19da2fec28283b307b91866a1a83df177a001404e8c8d17f633ec3e88b60837734e40dd8643136a0d4c81483e9201106ee69c9435132a06ec30c8ca1134e32ac648902920ca49342cf83e907c232048339009055640f230cc95f037618643708c8917c6140c1a58b868dc306ec64986fb07be1b4464790288c33324ca1a8c9d19161b849738c1a8377257c0dd9601205106ee0b994350376193c3a086b10da2001456c87eb0766252c42d8575188a140c05c8559116a18644018979145d1fae1d9894b10a2211c2ba86fb0a0a1d2445b88b5105e2fac56f87eb11064b3a56fcbfd270e) (ReplayFast.packedGroup 6 0x229e0008d2890d30004901485f80025472303c0010c0d1bb600086ec8f370004a51477d80025242156c00105591cf600094c4821b000408646cf800252ba08fc001023d19f6000867c82130004084440f8002103a365c00127851b260008baa89470004251448d800212321bac00106e91b0e00090ca8d7b000486b46b5800243f2299c0010a65148600085208d5f00048644633800218ca34dc0010d9d18b60ac96448c57330434592e48c4b00141768c9c88570fcc2154465912a119230fc641257d184e36994208c1f0ef49ed43c987860f2226ec0010cce188c31884dc8c1b188c31486908bd319a476744dd991613722dcc1831e5516d661d85ec8b6718f431d89f68b0b4f54560454982a60c4c8ad453f974a289a256c1ef0bd107ce0f985da895344744e943bba22e00040758ce887673bd40c281811d750dbe5498e1114a10b5e1d98a3c855327541c989ea85230a440c386128523184c0bd81851d890a161a58c0085032b345d142718cbe2eb20e0c24d0959035615481c0813f035404f4039871200e2133c3850d5d07ae1388a12824352c456d40a1807e0282038c07116b9046e68b81a880e3183c306404f8dba250a007c0471351000e2c289cc8003000402f80630aaa013a000c001001e01c400184050a9652b496985170236048403c845d18ea16d42d9800125a631dc73e945f1cde000c434840d09ce120454089211aa10486001800118ee39f422580350b6a16e409f815502ae05446be8e171b2e03dc11289ab065625aa08dc07100024b4c63b8e7d0b6616d450f40719ce60006000805f00c61554000804f9a0216cc2da8905121a17c473b4001809e01c43478001023501c60008e78809f159c0f5873505ae013c109812100e107ae0908d04809f04846394001809e000435e86c90a964d7422990750a9104860278d7b0ace187c35a8d790e7a1a2408dc00103d501c60278d5f0c5a187c14885b31331013e0008121009e0a04038828505ae325c56f811b1ae616cc2da8a35146e27c46ab85f104cd046e16b8adf192e16cc2da811b19be39d4a2f8e69195d0a160008121009e01c4142868f19490a161408c511cf214bc567828480e3048461486cb07760c7c0388001009e0ea439a86250d7a1d7436486b507423a14254836f0aed12a631686cb070229fc2bb888d23ce246459d88e8877704840388001009e0a04312861f09521cd41dd869089530a0435e86250d921ad44c483a718c60dbc3b187671ab10a0600184050d7a189431586c90b6a32b43468c9f1cea1e6c22a809d19fa2a7429f84db186a33b42128cd080e3048461486cb05020c7c16b804f000610142d9807113361a3c6598c2d14690a0609082810d1e0eee2978e7885030b5c0278ca480e31a34652404f800204842d985b926c60a041dd86cb0642000c20285b5009e54e41098973095235cc51a8a3711a617c403844a98c5a1b2c1bf82351e1e2a5c71b404f824216cc2dc936305021b2c19082d706a635cc02743bb8d960c84656868b0d1a39d46b18cae8503048407785b30b724d8c00086bd0c4a1b2c30f828104260eec34887350ece0ea41d3831f25fa3b9a1ddccad03d739d402a41218c5a16cc30f81211af20eec14881eb13310eee6bc81210c4a187c1dd81eb05ae25621ddcd7902421894316861f051a084c34a41219af2329c34481210f3635d42b441218b6616e4090897d05ae159a090cd7918ae000435e862d0d96187c1468321114e02bc1bf8567286e2a5c53f8e3c8237187c35a877c80e3390470e8dd11b0236dc0078d45043a2bf2027c5b30b6a28e451a8a37144a217c1688a0a800301c402786c30001013e000804f00e222c408d82d7192e1b2c18d8121095218b434d8a968237013c08d88b118a22b8c1dd48b18002013c03886cb0d6a51f46b64001809e01c430f86b50002159c3bec68f0e79099e6e882671aa914be079852e800301c4027811b000610142d985b50ace0b5c64b8adf0efa1e6c6b78d731a8a28d451b8a290be2219c4e18c85043a00023bec2d715be325c31686cb2a720dfc6b58cdf1161013e038804f0efa1b0e0e69460809f01c43be85670e6a013c194953f0d7a18943af82d718521b2436586b50d860c7c1d0836f1a721692361c07101e618943168d2f1dcd14be22e816e809f159c39a82d700e21df46958c290c5a1b2c027831f07420e0473c86bd0d864f3496993551985013e038877d1a56159c16b80f3009e1af4312862d046a246c6708ee710d60b1c266852f02ae00424c4c003080a18b436583a9197a2c5c48d8b0a8efb046c312861f0efa1cd4348477d823601c43be8ca50c4a18b430f92d50d222b8c65e477d80e20a04652411b80e21a2c6568e7880e3159c6bb807102360b5c3be8213270216cca3e89988efb01c4639411b8c4a187c39a869280e335dc2b38c790c3e1ad439e85b50b6601c43be898917e2324c08d40719aee159c63c80710c3e1ad439e86890b660b5c2dc897d0c5a1b2c1bf8d831afe26226c1ca97095135fe6bb877d82a64f4a038c61f0d6a1cf416b85b30b6a04844c48153061201c43be4d7b88c24d726bbc5671af2187c16b86250b6635d434a81eb1aed35e62b38c798e6a329a0f5c6cb0b6616e463c81ea9aef084c4cc495992b21a526bac2d727021b2c2d985b912fa0c84a34491b846a))) (q (q (ReplayFast.packedGroup 6 0x3f7c0b0819f13dd004e08b8f271e06051cb1082f700260dcc4398876822f3c0c07c814700620564137808301ae00fc05981731bfa04940d183ab065e1eec3de87c123221e9c3d9879f017622843b881610cc21c0c08b82e303ea09043e287fc865f3c0c07c814704de020c06b8173036a0c443ca87b7017605840b1832f0f521e7c9c9880b2c410cbe13782410cc20564059812503460eac07c81470062020c06b803f02e622843b8870305c62ddc48f87a303ea43bc3fe87e307d251420fac517096207c40fa87810eda110421183f1064b10dc7e443119e06051c0b987a10f565884450877105ee0cf428b8fd71c2a3eba137c159016605cc7008dfd0f221e543c987a10f561ed413781ef065e3c9c0d1814311421dc41d5870306223c0c9c9962113020622188c1031f5e1e443c9878904de0fa47dd831111b23dcc1978f2702e61e543d58771064a228438181590166068c1d581a50ade03f40a187b50106035c01f818902c20cf4282824286230c5c9ec828784ba0a1ca338e948487145c3e4803304861dfc1b188051fae21344a7851b08863f1a081c37302060d44189831116ad0cbe83a826f0f221e543d08f03028e588417b832f277621da197cf030027067c7ef80131fa23f5c22e92f684df1e443c987b50f2a1e8404180b306e605cc7c68a15057a0f4c4dd8f03028e03e4b10834f02c60bdc1378f27033e21cc7ef8c0b1f5d09be0b98f03028e1e543d096210f261ed407c8161070a4e4c37281630a061eac7008dfd138a0cbc13792c493770dcc4dd8b07a9063eba4ddcf8d0f221e543d5817313762b161958770937741d4793435182a60dcc1a8426f8f261ed43ca87a102e638046fe8f03028e03e49c9962104de05840b18503070a4c041d695ee8ee3050c9ad4601a73a3dca277c45d08b2114c3b844d98936127c7e88ac51f8d1336a6a8fc6883b0114108841d0f023f842218fd71f8e1804b47445b9a1e3f1a1c7c045006a110ca794373a5a63f5a180d0751e05047e2988525023d0866112841c8027051c00941d3821a583208ac0e501ae3f440088ed48147327464b8b911e4e06047ef84d92a7e3f4464f81730122133466c8c93035e26ec1948c650202045464b84d917223c9c0c08fdf1fba31940808f0319b20ca47dd817327c205b44dd8e95193a3284a9f8fd1193e0244266804119261e043d1800b05ee0e4418080a31ee611f411881e5141e15aa08ac2191fc23c0c07b8e95194604543d184ef08fa12041b98fc71ee60e3c22d841f0b76074a1b9c47d09020dcc7e34219843e08645838f7299473eec78183011ee6328c7f08219160f2c1c7c64ca385ee50ec7eb49bb992e26ec5c84c9d992e3c9c0c08fdf09b2327466c4ca19c0600bc3658e94993f11142248fd71f923f1c26b852724dd325e64b8fd6993b0ca45874c9782e6106464b44cd81a6039406584cd1fa1325e0a881731fbe05ec8ba8f4e9927050c0a38f2725d23c0a645c6cb1da926ee0b98e030d95084e4858213137632163238a1289df20ac2774c7d9d36027c76f40a1843202821fac3f5292931e62d3900298ef40846a64c758c8623a2639c08506da3b92468c3db11a20b02581c3231a312b6632284710cce477c3cd827527ad0b860778b02822f020c07b87bb0f7a46443d387b30f3e4e1444781610016045c38182e092bb2b644ae40a180fa00fc06e802f014253ca631c09702d5315e32d81f721e1314669b8ca8986b158c0424c2d8212465a40fc0470092207a614d2a7266904f6084813c983b2d6c5a18ba5169930069928c7d116d1c3e38793d9045e2aa25f8c38917f52fbe2fd8ca295fb4a4c57e80d097a71bc4992936922e50e2e1c58a4b048a2a321c5cbd3048a28941c589f297a728b41c589fa97970e249088558977f15c428292cf2c3e144257acccd1c8d1e663cc876e90031bec40085870a0a2bd24d7c6e1135e2a6a5d6d687299e10ea5d5c1511a1d125e24b8ec702f63be224bc177030a3d9a244c497091218ca5d1cbcb14c92d9653283ad14a12d7e3338bbe96bb10940014b57800a562259dc6470d5d2cc61c98a24960b2404582802a9617229c8fa917e961318f431d8b5695fb02543194adf973e2892510c24517a128661c192c1152d285e0ac929e941f0e74abf8651049a4d249b281e900de08bc5844a0d9442285c50793df141a458450c4adb812254aa50dca411436295250aca15141e09145064a59948a2a1c1228a58959f4434a944a8186da2a02560cb610cf92a061b8867d10ed287e076921c80030004645475b80021d6a509c001196d282e0008d4e93e3000465f415f8002057a4a9c00112a5155e0008556939b000465049c980022d7a4e1c00117a514b6000852c84b7000412d41238002048a047c001011d26de0008bee815b000405646b980021ae24d5c0011a8109d600082748fa300043e844b7800212da4d4c0011a69266e0008b3087bf00041ef49998002531a4c4c0012ba125f60008ce284e70004139497380023072144c001051114de000853692e300044e442b980020ae24b5c001136d25660008b6492ab00044b8494380022552416c001105924ce00093ec84ff000413f40938002024a459c0011165026e000809a862b000418a49218002489a48dc00112652466000912091d3000479640978002025a458c0012781) (ReplayFast.packedGroup 6 0x3d3ca5a8f0301ba004464980a301ee045428b812b0f5a1e5c05d84b1295a3fea08ac45d0a9a49045f384b1161e21dc1b681f48207260c65c40cd8022380c3658fdd1daa004c7a78fd701460044a998fd113ca169c7ef80cd002212c4a928a00819b004c7a795331fa23f5c00880a313ca169c7ef910d294a3f1c22494a11e4e05b4a5a8f0301ae277406685170a4e0c0c7e440cd8b4651dc338939112325432009c1591fae004464980a3002603340ab81b71e4e03f42a585551a1e51d428b845d1f8e3f24277812b1fa20fcc9ab87ad096220a4a6640cd819a06dc79340cd9f5e004c0c68fd70022324c02081030882117422c846108a63f447e38fe11f9200d41128ad307e601643ca8b0f101a340c0668ed4820706347d7804100263f747eb80111926028c701935d1e0600c44f286cb04263b547e881030ee2587c16287ad069213a43c041038062004c7ee801119260cf41a1962102061e8a009cfd700223a54009815525d23c9c08a8faf0aaa3f5c220845d08c23f444c58fe0822b00447eb801325d23c9c07e8e95014632ec7dd81150529004e0c58e9502b23f5c0088c9301463c0c07c81b71e4e004c0a4844108ba3f44539942b0f161eac08b8128829348fc7eb4013836e3c9c78180f903163f1c74a807f005e3f740c6801302b23f5c0088c930146380c7d783e502923f0c587818f14e653447e8847d081207943df87950f6e058c0da89390ac652b49a7873909fa3b54333897c83cb010407c87a10f561dfc48f833f0251063e3c5818f0f561dc20a4c18d02b23f5c22e846108a63f447f08fc914e605243c541b79fae054402a8555279a11749d4418b9d2a3f5c0c58bab1e4d062e7eb8459080a004c0088c9301464d742a585551e06145c0ab8cc50315063e3c587a1067a247a0c5c0fd00fe04ac9b68b270f52140c37287890f6a143ca338161031621020c6c0111c06037406b818c822b04543d4418d99163a5208bc21106864eb47d741158f121ed406e895c8027028c4ef80119fae004c76a805500223f442d38fdf0342045479381971e9e03f40b98143022e1ea40948afb06e64eb208bc0131daa01540088fd10b4e3f7c0d083730fb2045c0aa818d01d22c6c49b845908c23f247e38fe107e60334423418d822e1e240098ed500aa00447e885a71fbe065c1048a72822f1ed43cf8789022a3c9c0098ed500aa00447e885a71fbe065c7a780fd02e63c0c9c9891f0dca0bdc08b8e9500fe25442af922b02c5045e0098ed500aa00447e885a71fbe06847e183e51f5e055c1b994711635033604480e9298242f423e91271ee500460098ed506e600440aa81571f5e21dc78181151e4e004c76a819503423d3c7ef8fdd019a132c23e849b1d2a0314188878a819b004c76a80ed022a3c9c1b981731c063f2428c888f164e1ebc3d482f705fa0bfc3eb87891f763dcc14393d903da07944df8f8d15d600840db832b03fa07e42eb82970b8a1df406641158602045c7eb837302a2045208bc11700263b540a3819d1fbe066c1b98173036a21dc2d3814f1fae00447e841178f7a3f5c0098ed5031e3d3c3cf9393033a3f7c1b9815100223f442d3809c8027004c7a78207022e3c9c0c88846822f045c7ef820700263d3c7eb94b51e06035c58781570aaa1104229818d1f91045e1038013022e3d3a103c0131e9e3f5ca5a8f0302e6081c28b8243294206647938b2705ee32d2121c2070a2e004c7a78fd71fba52d4781814701ae02cc0b98fdf04863c9c0d5888f164e1ea43d382f70f121eec0da85a7191a3f4412e953316aa3a52121cfd700263d3c1b98191275a21da103c54b1fad07d6a64809f0f2a09743d083a105ee002a0c4c4950ac9045e0cc8846820700fc22384d9056613347e44013869e0cbc793801304de0a5c04180d706e605cc08187b70f721eac3cb88a10ee202ec58384b10a2e0dcc19d832b161e3e3418b82071ee600a49d1844108460c92081c34f05ee0564059832f034a15bc79380fd0286045c1d580130106035c01f8173031205840fa86cd269e0b1438185050f2a0b8c0818faf161e0fa41a1831704863dca0fac173065e3c9c0a180d703ea06d407e808302c2004c1b98b0704de19841a78005065e3c9c0ac80b3034a045c1d5801301ae05cc701833b070a2c3c3d6830d062e3dcc9d184e91fa23f5c290893e83eb09bc1978f2701fa020c0b9816104820d3c0a181170756004c06b803f0f761f048c887a7017622843b8866105c60e1438186611f5e1ff418981f500663dca1a7c32f1e4e004c1b9817324ca3ebc1a787b70f560d1c3b8434f8026045c1978f27069e09bc1a880fd0756020c0b9818902c209041b992651f5e19841f483f121de1f8c888880323ae42b4a468bd487e30dcc9328faf06560fc4a468a2487e3202442d91d714890e163b882e3158a0fa487791b1097d0d4608b832f1e4e056405981a50ade03f40a183ab002609bc14b808301ae00fc0b986cd269e0b143f585050f2a1e4c38187ab0f6a05841a88b7705c63ebc56283e906863e341218600869f0564059832f034a3c9c07e811704de0a5c04181730a2e166c45087a90f6a05841ae83d6865f41d400941178026056405981a9034609bc7e1829f1f1a0a5c1b993fb0b36081c17983e2802709bc04181731e06051c07c81171e4e004c3ce84270f66)) (q (ReplayFast.packedGroup 6 0x40f2051c0870b3a00ec3388723226a523ca1b83ab054e31c461980a318da219c626411398525232051cb930cb616b461186410e3e313404e800502b6195416e81130d360e1c0518b4882b731342818c608227001417b8c33189a16ec35682dd05d61a6c0518b49159218fc16582410e3e1f743f288052c2e2c948d0826b0c36020c23381b88147579c959409d97ba423cafd948c810f19c43828087013a19042fd85e50bce4e742f5409d8b3a4a143b2803b010e19c46368c330a023134359840d0bde4c542a5856d2099021e2ce92850eca00ec634884524f6108462c8087109a4e1c63040878b3a4a143b2803b2d0e0f4438286710e46308c5c98805291a2f7400280b518da31a493d84f1131a152c0ad8c4c80771674393803b0162044c0438b8107121b4c5c6809d17062114b188421171221349c38b8a813b044c393803b010e2e345c480b117020e244b08b8a810f015439383d30b3a2ed4b518705228a028c08980b10ce22914063917f010e0e2436980c722fe00140cd88a9114622b4426882f227e1dd4b03809d0bde45fc0cd88ab0fbe2d1462f8b09047e17c462e9505212642d434782bc810f2d041ca80871835028e08987270162028cb5183d3018e451435886ef22fe4d4c387819b03da22a460c8bf9179d07b60cd88a9105e07b4454882f0fe628948de9335039641f42f7950518a907b683d8b3283371b4c91290811685044e3fc80a38e4e00ec50a409d8ae24e1c44285a90842118c272912c810f306499689611152304c4268367108900ee521809d03da00ec08980b1010e1a242789315106229845ff8abb1861021e01d811303da533c383859d016219c439184771a4a18d49e288ab10de170c454882f0fe6208c1d585bb0d8e1b7414b815b295a4b4c043820d033611c423c8c99143a269c5fa82db03ea028c34d41f589fe24942879583081a16f45e891bd1825021e31a93c5115220bc98a80870bde1a2c64c8b1f07da1a720cdcd25225a137c291852d0186028e0c782dd1662028c696415b8b7612c40b98d49193244b426f81f5281e06540cd85a701ca3d047b1904f0ee2102c206815b0f5907d62dd8173225a137ca0781950336412c7b08f3d08161034020877102861ea43d68789018a3a9c0fa86450c8e4cca0fac63307be3e142de905f0d16105c3f48fcb18063e6a0f6c03b0b76044c31a93c5115220bc2a581ed0d1e13c4b54856b209a3f4c20683ed2b8230aa0f6c59d00aa152c0f2c5671a91044e902859d250a1c8c2a590670ada2b645f6403b816228f401d8c5d016200ec1c4930911464274a46811304820ebc1b186a70d5a22a441788230c820f02089c00517ad00ee12086dd075e0e2401d838d0e5a0564451909d06c60b7435380550dba1cb4454882f109a208c4558503052e167405884b102e61c8c5df81e503ea07b40fc8a4b0dba1cb4454882f1046140c3208b870782143c28885ef0d6e001458c840502260adc3c7864d1426076c66e41f98cb61f9c31e8c47164a25149c641ed98aa07b45ea41e58e0a079462a8bd5000a02d20facc6b17b607b63208005078107966fb9314831711c40c541b795322a8c2b89064831f0014497869a831b194c12586328317194c31941498ca618cc1278c06817b28dc73f8a4c816302f44e383d1016102f602a80bd142a05242ce91412b4e0ea205ec569052e0f442ce867102920d4ca5c941f0d825a1c39180bd049a4a8c5ec89a902ca062c141827b0d1e3494489418ba15e0a0a05ec29707a20524a0f86c10b3a19c4b4396bb017a349c35140bd86a6063457480bd0ae20a1205ec297208a3e7c0c5829f1df202f416d93b320c9063614b8f911fe20a7c14c8edb1f5602f416d93b32011062e8228f9f05323f620a4c18b029228520c5c18f0315052633896bb07a206340c78055252216cc2b4829702920f84141872f114644fc67a903d076a291c522921b147d05260c7859d07a252e42b486712d760154948868f0292352405e93b305b5063e1e8929101631674b4386712d7602c20c6c3d12522167433896872d7602c4551871d07a24a445039687156a293c53a84690c7e16544e9818ba1ee031c0a4c59d07a252e4b4386712d761a3c02a85691792352209cc59114c60e4c1c48a26823f503c26e411782e632c42c68a1f1a92015208acf5902f6405a02dc79b00b5040e0638599079a0c1c9ea858508622d4207fc7210c86246a066c39b269503266168531258d028e046872a812303fc08f813880270aec0de9266802302440088fd718fe1a62008c1b7019a2bec58780911fa2004c7a780a300220ca406440cd9f5e06dc7938fd700263d3ca5a8f0301223f440668e9501ba004464980a3138a587c3d382fd0f763eec0da85a710ee0ca47ef40c99fbe169c4f240919fae02446858b0e81233f5c22e85551fba045400880a300263d3c4ed84991fae11740668e951c0601b40ab887706da040c76a80910126133c15c80c8822b3f5c0098f4f296a3c0c22e80cd1d2a037401780111926028c701847d022a3b54023809101da0324a9f826d23ea229c7ef8fc9036e3c9c07b85191aca2c9c3d682f7083a01e40ab8b0f15020e8208ac0cd1d2a004c7a78fd70022028c08a8f2729424c740838151095e3f7c28b8fc9097653243ca88170f62116a08ac0cd1d2a01f423e8fd70026) (q (ReplayFast.packedGroup 6 0x4e4488805f00ba018403183d1079a0e741cd8915142a232443888d48033051400d801902d20124460804712de05140ad89150eaa26b20adc139122223040ad839b182d056e02f805d008e0124030806311aa0d6c1a58cc8828b051400d801902e2011c0248a5d181a23020a2c145118256dc606815911f6056c48a86f102d61ba4477416b809604ec2cc8a15110e23da0adcb390b36167448688f711de052637f8b5c828b011c024814514b904e647f8139122a052448686f911f64c1c47a41498272245433184c90da623dc88388fa828b05cc8f2413982721c9c0a2804700921c5c46e8ba511c904e639381451672243409c88f70dfe167447d8b5d11dd051646091e5008e01240a24139803600640238049027223040b5814594ba26b4571896e8273006c00c8173078e166c0b8800e822711ac35086ad0ae62f2a06ac7230eca113a05fc70112d102a65d3818102ea3d5a043d31508c2448c11687090cda58ec0438ccf02a201e405484e12b2a02fc2fc40a9810e333c0a893150e1219b4b1d8461224608b427b8078810f4c54a7885250a121b1435b931508c217bc891822d0e1219b4b1d85170baa01b409f815702aa035426d84e125da2e643108901040a06f43618c3b02e602a43458113286e021c2b188cb068e3ffc7fc9011200a169c7d580e3071d044e26d862109c206f42e981ef0ece15943a094c1172a0e844e9836f0de209c450189f70d6627ea06ac6b7262a175493d8c3d0d121a0420f8517015348542b18f1320a641642c18f4908860fcc05440c3815a0f4c5f940bd8076167405e80b1176a19c43b0875d0d8202b404e8723068e285432382d913120eac061811301aa0d840fb8a5314c60804164895b1f25035655a8ba514c1030e50a80c30706251c06a82e3022648a4558860b07122ad2089d447275a066a06ac38314a629840fb8f93288e2d5c0e481e30b822ac2061c353074a0d1c09c8fec817b1c8c338803b015a16743b28c7717fa07549428bb5286e1bbc0618383142a0d1c04e864705b226243b083ab06a6097406a82c921663e4c1f781f7102620bc05e40d582e612c434b84c718f9030e50a834706a626a413980d5178a17bc7c981f7146e044c530409d8b3a02743b2815a813b172c061859d108a2e1405684710ce21ad4391818d031622c43238a13051209e40a2814921d20fdc383809c82931c8c0568647142622c43388471031a167442280c30512062c13c814504ea348c22a85ef09e21ad401d92b306120c6c62182f1291601548128149068e1a720a4c8970ee6227443c8a151562476494a8ab4828b1c8c3828433081e24c2061c0ad08e219c435a8723031605142e582790272030a0a2c3470075030e2ce84f106a607f2056c03b0b3a19c439180ad09e6451478684f10c8a217c42280c303f21d94058825b038a05240a283a3152e0d1c0fec0551fd6169c7f34149815a45142ce8f0d01861c8c33884f3108a19140fc87650162096c0148ee726ee052469141f9815a16740add28502b505265d691550555051624283a7063502b62ce8145029202b41c18c76829305240a240ad83f216740a280ad007619c43b292850ec20f441a38a61002242ccaef947b1f2607dc50a41f983fa00ea0a2c03b016207e40a28389048a2d8a0a2c1450ff200ec0fc81fd875a02b40fe909d101e240a0fed1b9238e09020a2c145007607e41d682e3016202b41a393e3183a333410083ef165e20444018d20828b167433896a307a62ed4382814483f300ec05881f903f90516063814500ea01cc5af868f246908061f79139210107e636981f92c66225c3b98881210230720fec0b114c507d690d871d08d208f462d41b9a76651dc16d40ad83fa5a1c0dc80b1059200ec0fa80ad16a62de41d6834704022cbc666836084031674b4394cf018e2aa43f6820127fe4ecc7f740ad83ea16740fe94b92d0e533c0dc80b1059200ec33887230596081c5d080c705862aa43f68b1d068e080431882551a964ffc9d980ad1ef2098c74c42078b3a523c377803b05c646e41d688050ff60d1c19881ef155228520fac20d037202c40fa803a83fb089410381fd037202c401d8243169a4204454882f1c462d3a121c225040e07f41e9803b17f609061228b28844b081c106c03b04131b4cb1b8880840f0f4c0dc8207059602c45d9420783fa0f4c1d581b9016200ec5a98b2f16b60b8c8e386f7068e201440483610ff6216c5bc833103de2dbc8918b7524362da20fec1b9016233320fcc39503eb1b4c60e81edac6e484a0dcc59d007619c43b28c77250a1d845da838307a2285416589f5177a281201dc59d010e2ed401d81b90eca31a20dcc59d010e2ed43b2859d010e031c3fc803b18b245146198c610ae2486c42b913f109a218499593868293167437540a38cde4b7204ec18f125e0c540a48484810f00ec2ce86710e46021c051847109e219147868b85108a030c0ad876501620a9c63881b90e0e10c45ef8b9318460f7c32d8c690842313404e8545031e31b4a9693b5093e35220dccb9318e2196c1538c23108a1084322847117da43a41ef854518da4ed404e8c4c82b73c3423886710e46453c3b091df240a08dc9aa827517d9028e051815b0d621fda0adc0a300762e4c0ad870711f9066e2b1906682b702c401d8c23075e1c1c3a8854b0ac6) (ReplayFast.packedGroup 6 0x7544f589d70da658dc9124203840e3354101823da5221d443a992912baa00143918647012e25ca101c9d503aa27ac36f823d115220bc101423d83aa4cb44f5422580c21b22106c6d30ef5081e0ea89eb13be1b74332820713c2481445289e313ba01542b7968110b622b499687832502347c4f389d1080a4acc154420793be335433281d513d61b744eb9633112e44443b9888121ce27444ed891913ba590c4f141d58eca075438389d7068e152c66a900f28520d4a0eac2070cca1d943af83ab10fe4fdc92d800503aa279c4ea8ac713a20e843ed84a8840f15944ef820713ce19943b2875d0ade1c8c4f1871d023e277423591cd10b216ac332876503aa274431c8ffd0952335208fc85f09e22b6408f8014840f277c33287650eba015432187230dce1594aac89e313d2140c3798aed10ae5a044ee8ad90b2e2732101d63313ad07560ea87650ca2335498f839d049a0d4c37393f7161e3094507957f0d0d080690d818fa47641f2007c00f031d040e007810281ff003c07f41fd801e2c120fcc00f0a5d07a60078ad483cb003c6a341dd801e0b4a0e3c00f122507160078cf68383003c4b8406b801e01aa0dbc00f1189043e007810e831b003c6374171801e246a0b7c00f106505ae00784a082d3003c497415b801e05ba0a2c00f125904f6007892a8273003c4944135801e249208bc00f06e9042e007891c8213003c48740b5801e242203cc00f1201018600788f880bf003c868402b801e00aa024c00f00f1001e322804d000e1d543a7804900c2152c02f4061801e191402680070eaa1d3c37680490eca0bb400286650e4616742b38061016a24d41c0825902b60fec285810903462fa4a9584aa816b270c086840080c3003c322804d000e1d543a786ed00924a443b282ed0cca1c8cb4a93d506f643544b6829d012e19bc0ad8cd729ce128202fc04d000e19143aa874f00921d9439185a109e2217c2b38061207a2bbc9b88fa88093003c37686650e460f1c0248624800f1914332872300be44d497e810b000e4dc49bb86c31e1a045c6658ce5001e0134003805f0dda045c1768723000a4bf405a85090cca191448e863311f244d402a876326e21b0c19d810b0eca04d42f695e1038e560c29685ef0d1207241879025076604e45708abd16421bdc31c871282730e548e88a02826b0bb4002939d0406369c1b6896f13ce277c4eb824713d5045e332805f0ec644d432292fd0e46013400393710d863c349bb810b0dda1d941768005022e561421b85ed0bfa3edc9ce85ef0d1612e46d3836d12de32a208bc64526e24b0c67a86c3022e09347738567142a3f4c779829b1f39045e67a864526e21b0c3768005028a0434aea896f1dce159c09a40078216017c97e86650ec644d402687650e46001c08b81391e1a0bec5f641398dda001409e86bd028a04e41fd815b8ace07020a2c645080218ca09ec54b0c8a1cc41b586330ace10fc82a900920ca3cfc28c804a822f001c02f92fd0cca1d8c37682ed0e46561409c885f022d04e600782ed000a096412b836b00561af418e4117800a191433287230c66335c3e786bd1929001e007810b00be4bf433287630dda44d4026876505da00143228723123a142442f863315fa11d447c800712e6575408b809b0a464b4c2da41178ace015408b8d490d1e04d67e989d105962852003c005000e026c67280750d9d001e02a82ed0e620c7c5348383073242d40ee8567164631cc09a94ad143a42dc16d89b11a6e001a09acce50a8211446a4410b801e017c97e86650ec61bb489a804d0eca0bb400286450e464ba409e810b0a6e032448e813524862114319807500e61cc418f8afd11f230ec1cc836d0ace07742f695df0c063f4c50a847f092e34da090cb731f9d020663c900a80c7097c81f406199024ee202fc04d0e0e01542a5805f0eca079202fc04d0eca159c026868f09e21c143a8870700be09641298d272a56152c02a80811752419202fc707009a152c27c870509e213ec3b2868f0d121d4494886ef05da0014332872321aa593c244838329ca015402f816519f601847aa8b0d050501868a4840703860cec0db854f0e5e22a4417834080bf024c89b858d18a101767568cb91df9013617680050e46013402e852127dd01762a5804da85258f2025c347148901262848c62808f1994319401d9a3a16a200dd0910e89006637d9510801f05141d5813912221c8402f805d009a00740308063003223740078651008e42ac98b836503d21cfc48286b111aa0d1c00d82df142a182c579890c808f003c09c89110096011c3b28d11049a01243348c828093237409c8911068e1d9448a86fd142a44bc45b882f12ce23d200dc249051a0a4c15a815e801f003c48a88c911ba00640a2805f00ba01840318d1106b20d1c00d88d5072221c440f88cd079a230200dc06100be00641ac81391222017c00d811d0631003e46e814500be0174023804900c2018c1ac834702b61d543a987512cf20484007415b80c2017c1ac8b39121a00640a283ab0272244402e8b0f21560b6c48283cf1a9a17c447280050715006600c815b11ca0e0c09c891100be0174030806311ba05a4464839f11aa0cf4688814516720f4c4868361142905a646e801902b623940a291b9100e1f9c0b48b3907a624341be8a1482d30064688815b828a))))) (q (q (q (ReplayFast.packedGroup 6 0x5d46ae8ad729ad01160aa8d31273e026a01fc0570892110c7188e2d0012363401f817502fa06046d28d5d2a7e38ea01fc155028a37bc01f8d5d072e074201fc155028a37bc23080091b1a00fc0c689a11c0a03646eb403f8b6216b40788d43007e375c14d879903f500fe27b954100525382016c035001236344108819101a1f5c8c887a5005a110402b84490896110c71a8e311c7e38b401f8def008a35c402980ed01e235746a1817d0ede532414b829b0962178c6eb40458f4e00246c680410b6216bc07b80450ed205cc0be807b04da3572029c0091b1a16c42d68155031a26847028af91bad01160048d8d138a002c17b833d2876381201fc02d089638fc224868d1c6100b640c87a710421f3440680350012363471a8013005a35c40aa803f01a6038c072813f008a37bc7188dd71b4a07e45628e04807f00b46b88035101a38d40048d8d0082024402c803f1bde088410a8223043638146eb8e3f1b7e23841899366807f00246c680410122203401a8059042238d40168d7102aa1f640db8e31007e35744d284611c7e2d2c10f8dd71b7e0ac49ce403f9c6a00b46b88155103a1e2c40c8825006a014c716803f01de350c2af94b51b49014e2d785ad01b900b601a880d002638d440c87a7104a00246c68041012216c42d785ad01ee1da4447851700a6016407580e71aba37bc03e8d4301de00b470281f902b638c42298e2d01bb12d4214402d8012363410e8217005a36fc6eb82af1c49014e40687a510421f340048d8d00a6038c06e80e51bde350c71881f90016381417b8e390296126c4418dbe81d700246c68013111e145c4e287a50082024402c80e71bde03ac71287471b4a247c17b833f1c2a3812075c0eb001236344e280f703ce0cb47028dd7056223849ce8e3f043e36fa073c22104463814a6c8e3e802700246c68041012205d40be817f1b4a357471287471bde038c02c82150446086c6eb8e3f002636fa022c5b10b56014c07180dd1bde350ca8685cf04ba073c6df403f901a20840048d8d008202442d685ab08a624dc108805901ce37bc5cd815b045e375c70283331b7d00261558e29006a16c42d782a902e641d46b880091c7606740cf81931aba38946d2803f01ae020c07c91eb0ed61e4c1d793848013002402a85a71c6238d422e8552801341d46b8805505520aac71485ad0a2e04cc09882b51c76169c7188e351c864e647168045088610ac412868f29e237bc71f822300110ad62958e348567035c62442a99c6a4eac20c8da5055238ea155cbab1c690aa60bd812283a30fb470241838d1e390a0a5c5b10b560bfc0e8414781ca27e209fc0e501c638c46f78229036d02460a18d8d028e35c40a58e051c6a04fc698809082f305e40c18ec2854f15e4235850517950a76417956914a10a662b88a7c852b1b4c37a8517052a0e0c99688a9105e58cc52842958e4e1b4c14a851f07260e5451d8a090b7e2accb3b85810e210a563938767205a294467a8b6c852719c448c428d87365712138c2d104922b2a053c8b1014d05be1a3834b144903864e98a5118ae2ada021c295051a0e6c07095c5077e0a34002839b0c861d0407080430aca2a2c14a8a891296216c0b7839b02ca571494893d50cde059c2fd827082df010c0ac8a89051a00141cd86430e820a5435285650e420ddc42f8a7880872a2414a828d000a0e6c07095c505da575496e83ab008605bc138ca150de22a3c52181f704e227ea021ca8b0de20a4c50a89fb151602e445c87e71296214437885750cbe09c4592804314862a1c47881f10a0a4e1c0d8801d03662fda149c94b10b615d41a2921b05250a5614680050736353454940e1851a288c0704293976242144ce428d851a0a4c51686d925ce290a149c28d097a2a22146ca9315120a341ce876505261b9c92d856516e21054aac8413013a0d4c59a83c70872341c8004293873a2dc41e883c7015a44ec8b78a8714f22a342b78a8f0a0a0ba2146c765113e0f445b8416b88e220b20b3c16702d619ba13dc6d304f50a2602a8287835e048a13dc57923b909e6356851c84e71b4ca01928084df1b543788503249a33bc232801c84d709e49dc426384963ada12fc947216a092414690cd185e2d5a12dc93b0ab1091e699903a84871bc4992936912cd09062738852847b03b44be42038c861d9492e41db8cca2cea0ead2911585021e21a8086839718a431180ed0d85048e0e5812313d607544f68203114641c45cf89d6824707544f680e100aa048c50a81db13ba15fc1e5913d116e20bc56386f112ce277a0edc1d513da048c50a865f03960f2c3a588b7105e03844ea86f1266a41f42f789e1262a07544f689e90246285407089d50796449445b87fb09a2275a091c12319a9072e0ea85768247072c4e8823d073a42ac129866918ea0b4456885cd024618dc0ed89a71b4631ec68c423d839627441ce80e10cd231d41688ad1274a18dc58141cb81c227540ea89ed072209044f386e30396275c38587ef20e208f2120c6490dce03844ea839103aa27b44eb92bf116e08f62bb8b9e81c3210c0ea80e103aa27b41cd805513be278c11e83ab079648bc50a423d83aa27b450b8aaa84071c9c440929513a2279c10185bf13be276498442038e4e275415492da83ab080c10381d513d60e5415489d9047a2742101c20313a2) (ReplayFast.packedGroup 6 0x1ee03d8599146501ee519807b00a2021c51b9123262a043c20b856700fe1592043c0bd1476289402a8a310aea02cc2108087188102ce05e8a3b144a0b3c05e8a3b146201542ba915d116a444445b87fb144a04940b98051119e234c0598bc708e21592059c6fd0aea28541e481f706721ab417382e504b61f5203dc055017a28ec518857500f628dc37c915d1ad222ec5138775144a021c21085a909ca138405980c7142a0f243e581f70bde336c164883e810f457445c88790bba02fc0f7813b142901ee21a80872a850146028872114721c945138a31017a28ec01c805480a3199c03d80e914720354278885f123209ac02840d5817a28ec0748a3900f6035428a8c4a81ab28c4514846900aa02f451d80e914721bc42ba807b01aa16240ac874d1895035605e8a3b0756035432388a7049245fc16891490efa135426994c1064620f2074c055017a28ec518857500f6191c0748a29112243ec90783ab22ba1d1451b865f142a229c124917f05a245243be84d509a6530441e8da3064503a602a8a31017a28ec2ba807b0cce11c448c86c9144e285432f83c525f628b203dc055017a28ec518857515be22d488888b7017a28ec518857501d228e403d8a2921c228b203dc0bd14761bc4321882f104628c403d84f108e25794580959f0c962b6444c8431085e503c5169359136503a645a80bd147628c42ba9223145902f605e80e9145e1bd43b28a3900aa03ac5158a31041a2d7400185ef066e28da075c289017a1d9451c803b016214fa05ec0e9145e0a245128703017a28ac0758a152a2e1c1451b8b5d146103ae02a80e9145e0a2405e8a2b144a03ac51b81f715ce28c2075c289144a45bc1e88a27048a28b205ec7290e0a02f2074c0e9111228ca074c6650eca28e451987070b3644d451387f9142a2fc451240d58792289203dc4f108e219b4390807f145a01ec35a8a27048a03a451d803b0eca03549f8811e81d3015439086c9142a1b5c37880eb16d609d445b8bc12a7501ee3368a2d0dae015403f872109e203a43b28a3b0de203aca49803f01b202bc03d89a326ce52b42b78a2f1f523002075c015080a28c42ba850312ee143a074ca2d00aa01fc39084f10962233c4698ad927e2005451a8b59281e28c42b784dd04de16741b740518ca61d0424e8a2d1ace0142073ce1f0b8e09c2067c0cf0cce1b0a071c4030055037650c8ccc81b7194461240778e4201da06cc6850d71034e278899a818b05ec15940ab8db21c2a02dc09700b5026e38081f281231c9430e408f8c5e072a044c1750ee101fe390850c80fb2ff4058407b8c62177a03bc651184d016638e89ce80a7250c3e84045864e30da01fd28f011d003e0b4800f135604d2005d02d007e3ce40058181206205d47ae884902e60164723873d205e159c02990ab0aca443439b94ad2a1e5aaca9e400b80b200fc79c80451e1601ec03a807708a61184811800b29de223a005d033204e00fc79c80451e16050401887a90f5a1e7c07282191fda4614005407b80f63d7402c902700aa048c2d39031033240742aa81570a8501ee0228f0b00b2409c072803f1e7203dc0a080310a96145c0958b27231e1eb417b85a72062149c81184470692057202cc45d00f63d7401f8f391c8e40bc1098e9f29de016203dc54b0a2e11740228f0b007e3ce42aa81571fda01ec1a58b2680f700fc79c8849030254fc8184045808a40b202cc8a10f521e249fe80c480af014c002946e80a7267c2b340458a96011472385290135011681880550b4e409c0e6902c807f40b40a8803f206201542d38bb7204d00fe022803f14e240740a783e728f63eea01fc03f05110116295902c807f067c57f40358bc20432016c7250e420e9c57a401384661724a9193a0801300240168e29031238e2004c02d1c5234c42d68e3508b2002401889071ae2055404d87090aa1002671880e51c6a00b471480091b1a02442d78013007e38ec2d380451ae203dc0da87bb0f7a1f0441287a70f8e20ac2598d651c5a145c01a404580b2014a01fc053002638d4a5a8d710a9638d471880091b1a145c29380451c59004e72180091b1a060471d817f1c4a05cc01f8e310b5e16b43aa8af10b4612c426b85171c5a1114216881b002500d61fb926f29aa12c423e87c309d6015c71f93a129b200d201fc0531c6200246c68d5d02fa01646b880f7007e01f46a18e391c6a38c40168e290012363424f89b929aa38b4022851728ed0166a5a8e3480a738c40048d8d1b4a03f40ba80531aba020c01f40539b4a014c03d807f1a8603a401680591c51014e0048d8d02ea03f4718802d1c52010404885b10b5e1aa43b587690eda1ef43d487870f721dc40298d4301d2022402cd4db1c71014e0629467028e0584a7b8162808b16bc2d68aac807f036c0168e290012363402080910b6216bc3b5803f0f5212c425a812b1c5a145c937403f8b6216bc588402d805a38d201ace05029636fa016c02d1c62117401a923f1c0900d60168e3107da060c6f7402d8b5e16ac0168449082212046a1803f1ae200d423e80091b1a03dc02080910b6216bca608d5d02fa52b4055807b0ed61ef43c98c3e807f16ac2d7802d007e38fc225841108fa159471c403f82aa00fc5db8e30807f011471685ab0b5e00b401f841108fa05540048d8d0902350c9ca8da52982)) (q (ReplayFast.packedGroup 6 0x25946434047808e0bb4077805702aa52d41bf94ab16c1015e833804705da03bc02b854916ad015e02382ed00da015c1bf406d805a50a4176831b04a618340f582e10b9200542b4404785da0c74077802d000a011c332969500ea0d649bb95df0b7e191c0368691217e180a03ac2ed063a03bcaea95d8808f0bb418e80ef008e57541bf82532bb1011e176831d01de34eca14872506ee01d402390672866217c2b4404780ea00b4023407585da0c7407793ac808f264c02a402d85da1c9407b802d008e014ca14807501e603bc5608cf1037501d6029800b07d60042029c05305da01d403c8d5300ea011c029868f005a03dc03c80851e4a0fac799408585da0dec0d086d1011e021476883eb1dc501e603a804701ee00b403c81ba811f3d6c1f58f4c810b05cc1ae80fd010605843dc8797017612c42cf4075808e00b42d1805280cb1c948fa80ed11d2033a029c047005a014c347888d132d014e02382ed00a601940a99395253d0196023805301ee00b40dd82ed00ca0dfc12c93fb034a034c2b2406580a60c4c2ec4053808e03dc01681bb0ece1a0c344868f0cf20bb439283210462014c048806500ea01e62b28165008e03dc01681bb0d121c9406589c880eb4efc0c492ea80cb1a0c33c82ed06421c94118806506f608f49bc80b880cb1c94023802d0ece1a3c09b807500f2021425b837700ca048a042c63123fd01e6392804701ee00b40dd82531392159203ad1f518ea33fa039c9bd0245019623d87e0808f011c039875121aa096431893d525ba1d3c34782ed2d2a1c1435f8007000a35340168075011e019427a9535221a10ea032cbe700f200ac080806506b20c7203cc61909fa4dc45f54075816225b456d8be706ad01ce00380051a9a03dc0cd40478e4a0014176869b0cca001c22b804707a24a4486a92dd27aa1d7c4aa85d90c461a2497540478e4a0014176869b005a011c311932106fd011e01680050e4a01cc023814f1331011e0028d4d000e158c07b8047229640a434783eb1fa5011e01680051a9a001c39282ed0d36158c22b96950cca168466384c5008e2cec12b80750d121d54a7280a280eb46ac3ad8085040d01ce392800505da1a6c0038d4d005a1cc418d81050a1610041ff8047024a01cc5f3811c80e75a5404780b7273a54d42b1807306f62b8c271407386ee0a0a016c0f705da00140168d4d000e5a541e388b30e0e141c2b1810b027233fc2ec80730e624ba403a80472a52130c2cb854080eb0bb4002802d1166001c38381390cca0f1c03685d91a9a158cb4a8cff00e603c43418b0e80e74dc41189377006e13f42cb80d480db0bb40028b3b021207644319582805b0bb4016837f21aa01b407b872500e613dc27d8075096e50cc1fe8541032245d203ac07301e601bc036942906b20382039c07305da00b41bf90d501ee1c9433c8689096e01d4ae2819100f2176203ac725005a0bb41bf806d0d0612dc00287670e82272456784f50092043403281c703ae03fa016c02d05110196080806504620c72016c24d00ea25b496e82ed00da04643b38125178a047c1ac802c824b0bb407980ef16c10466002862328521d0434485650197095c126816680eb0bb4002810b0e121bbc129824d04b2188c11d806d09ca0eac1bb80cb0e620c6c07880e10e8241d402a856503ca034c0f081a50ade285403a865f003503863b38b0e81970014036947b0c4618a41ac82390d260bb41188321290e0cec1bb83ab02161c243778253049a096411d87670e82010c2b2907501a606942b7824300eb28546088a0905960382036c06d00e750a407b963c80db01b407b82ed000a1c9433c868f0d121a0c03a8153029e0c8408c807321aa0dfc25b809700f2571406582c1037a42d409a92ee80f34e741ed92df06f201e2039c073049a095c9758be70ece12543a04119800a1a0c3b38d390e8101d6344807301ee0bb439287310636053408c812517ce4c5403a81bf096e27c403cd1f30a8101d634186890cf201cc03a872500f205c459d92eb29aa1504aa19521271e048c2b289871869049634186790e4a014c344868f000a1d9c3a080911392125412b92ea823f08e46ad410d8456089c18d40f788ba0bb49ae89c081df08d44a6402d801633341a6802d2b8a1cc483a80ee81e303cca0040ef801633341a682ed06364e740228a4f072a27ca016c00b199a0d3439882ed02464ba4077802d21aa565c047841a81df0dfc4d68253011d00b60058ccd069a1cc41bb8101005a026433e8b0e81d72d941dc82d68083285430783b514a100c60208031157d03a63e9846481cb31142ab40d58b1a048a023c723008d02fe5108be0817325bc09140b3852206a4091409b874e001c1d440878e4a197c32b865d142a2a8453e8645211901fe37880b9117221e44a588510aea1414991801924c24e1c237846d0a3a006c222814301fa03942c981610f6e205c3d5877f085204a42f9809a80f71bec2828cef11461cbc302860924c101465188051145602f451d858b1459014651880bd1476233c469805100aa15d403d8a2f0df6141467788611ad2289c51685670aca01fc32785a9088a05ac0d781b30362285432f83bd16d6221c930894b116e11bc23688510ff64b3c07e816123d61edc3d5877f011207c41a182e5131d01fe37d857521422004425861119e5) (q (ReplayFast.packedGroup 6 0x40ac07783e906b2402a02bc00f0371014e2a58fd480933b4469f8f24807b008c001815900b2014401e80cd174500f61e68cf880071d9402a800300670f4c14340038062003c01980ad00aa1bd42b885170a96286c83488530006068425a8ef6806700c41ea40238a0a01542b8800f0ab621748b48023006628249558a648067141402a85710ab621748b48859001e0a2405683d3142a1f9c38e800f0c861d9406e961713ea28f452a837d08d619845308ae523422fbc52f4023804600c61e88288804701542b885050ab6008c50a8857105e21343fd88590fce003c5048a510e060df455b8663270e0d1cb1984210d3a1a842f784ad0661008e1e68286801f0084019805900a212741cf83650c5601640288bc3142a003c1b28765135e223402a8023154a2a545448a9f16d60ef445b8bd3036206cc411884d0bee17d463380312bd1008e007805900a20d943b289af111a152c1cf805508fa008c2818085153600f42cf8a852056462c96b8856807b016402883650eca01541cf80850ca211c433386af19f1008e54388f111e62a4c54685052646007436a8cef08c9003e007802180b2014200fc3d12545006e9878288801f003c421803c801f19441cf802106ca1d9400787210046007c642813d077619ec04b801a807b0e7c0108ad106ca1d94007849d07b64a440b680491a7200f2024c0d1003500f6007839f00422b441b287650e421944131813507b6001434d849d0cce1594238818b007a1484299861726e201a201ec6071982029a010c39f093a00143908021007a3214333890b01b654ec421869b00921c240ef81e304ee180c2518be4807b0084007863706ca1d9401e801b05da05b2010c39f093a1c8435f85090a0e008401580a50ac900f6007863706ca1d941cf80050ca21c8434d870904be006c0b6878d2522093401e827d11a1006e2d280cd07b202ca007c39f093a1944390800f00a6015c31990cf00360f7c13a8a0b12f2210c024401b893a006c69c800f003616641b287210ca2015c319824b049e433c029876507ae0f8c002912d03fa0bc4296806280371c84328800f00ae18cc867805306ca1d941eb839f000a022c00d80770d821c24294806926ee4dc44ab805f1b4e09fc97c830912f101a69e8827f0e65006e04587210ca2003c02b86330496093c09a8365000a1a3c00d80690d35006e1b2800f00ae433c272856f00a61d943778055142a2924330801b19f1022e3908651001e015c319824b049e433c02983650eca0f5c045952b011e06a2045c7210ca2003c02b90cf00a60d943b283d7073e01dc360808b12b204cc080831d26e23d52045c3d707c6069c298806380c6015203bc7210ca2003c02b86330496093c09a800510861a6a034c39f06160a2a02bc62900a6003c1b2839f000a1c840348765114e26a425b80570cf60f5c4ca952f28f206a40d1853b0a6a0c2c34d406980a601a41cf80cb0c52003c0b98365000a0bdc28b87210eca229c4d484b700ae0a0433d83e307ae26540e98c152c1a022ca3c8133023614e450a8a4918123abc59383eb1e45014e0078365073e1944390955f05da0934aea8d3d0d5e014c4d4867b00aa02448128a7f07d60482007c39f093a003caea80cb02ca01842b2400f8c4e118c24e839f001e1b0435f86ef0e0e032c019847100c211d42398493178604cc60783e307ae01dc07b8111023605642b78cf90b12343207bc101034500ce2b2849c801f127400784750ac9003e390839f093a003c2398564804300a4010800e805f06c40d986ad0d42147428d871101e60fb4019802f04d2230a079c6a105d6581c388812904321eb2078ca85156e109454d40ed800a4a4408b95d481d30e2440187731a421a84396407d878655b4845886480eb01f4056405980b20bdc144834b00e9035628286f50b5a1e140ff40758eca22241a9904680b30bdc144816f00aa03a437886d900b24cd444a907116d6285403a80ed14fe22342ba80d51322291a076c2f7051203a402a86f100b24cd444a907100ea0d745b58a15112605bc36c83dd22ba2e7c07880d5148101d607580752649016607482670bde0bdc144816f00aa03a437880ed0cae197c32e8a1501e203cc06a8a7f14fa016402140d5821e040c87b8a4d15420e0c16483b90aea0352079ca61262a2922078c0e90db2223407892e7147903c6446828901d2197c50a865d00aa1b649738a47148a29041008491147d03b602a80e90de21b6483d80cf112a291c838870c81d30bdc1b740718086324202cc6f10db22abc02c82f900e2184459640e587422a5c00540e187220142013d5df05b607a45088027162d0356839874881a73cac0c08ff2819f0ee41a3887c81970bbcac181d9063608ac5ab40bb8ce643d205cc1791ea205dc76c40b7972e05f42dc40b1891a0992051c96f034a048a048d4b51381023e034811a810b1b5c378857500b2140c55782dd19de0cec18e88412c3101c636c86f10e3615d4281870d179a1aa4355807080f351645a3885680eb15d4686406f8af20a62036c6f10aea140c6698aaf0dae33bc00e83e501d1015e33b867f0c65012618d823916ad011e02482ed005a011c62794290e4a0154833899306f203942b1404985da00b4023869912c6015c0aa804900de4eb40238b0e809301240c68d5a80af0bb401680470d32) (ReplayFast.packedGroup 6 0x94c1c084f9245e23a423a8725091a003c18380610022551c0b982d112d60ea40e282f7062e0c3c53f8fa5202e3c5449e8f4a80230004129866922fe06ac64482c70a8e0ea401b81dd040a05340e1400f91d2094c39286691616024cada82c30452000488f83a90212082c37687090a9658f2001c6690c8a12942538697166e307a000c0110036000c000800f13f9004602a80110006003c68980130022000c00789f500b201441cd808513f5004e001800f13fd0046001800f1411000e00780030086295cacd823f00222a4c5448001150e016405e8005108622cc4ba876509fe29e444490df0245004602a8003001e2a24021857514ae566c03e8a428007000c327800100aa004402c805100262964a0a839b010a1d9454d40138512005402c80510dae015400880030c9e003c0099415143602b467c88d70aea4b9c46d806c8027005402a80110a06000c00985750ade0164028800f003229fc52880af15ba308200cc00f0031004e00a805900a2000c0078013003302b40038a1a80271b5c00a801d00b2014400280030c9e003c3908843003211c4278959f108a450c5ac80af05421cd4296802721ca09840098d22803b16642cd801994824b9c542401580aa0044001968110ae216c41788bb112600547118a50802b016402880010036001c52c4011800601640288011000e4d42008c6d700062a949a88087019e291a001c01100b2000c9a8401180220154010801510aa080c67c40158e861f4c42a80ea8023004402c8a9d017e159447388eb0e761d940368a7680230164001c85500a10006001801500020f9c00840158eca005400140018006000400a40178982213c0ff401587560104075805912460142000c7650006145c00780010cd2198c3338665283a2854243859f087a0ef4078905a8003190c00183ab00aa003c00c869109ca005489d8017000202b400e83ad14b6214c52a401d948e214c520401580060eac00a80ea8033000c1d58019142a0ebc1da80151479006611b80030756005c00c80eb22de180c50e937707ca403a00cc017000603ac390868d27e2003c00b80e50c860374005800307620bdc11b83ab00aa145c435913b0d7e1bbc00080ad003234249db89590416040400e831f19ea3d0c7888b15075a0cb452d8a6115ce295200cc68d27e217fc16a81e90c86145c21e873b00060ec411b83ab001e1c8400c819d0a260304156801d2d16123c1fc401d861e01145238a4116ba293200cc1a327f600dc09781c3063e0b1ca7381bf0c62095407140018c860eac3908cab024605b40008cea802f000c1d5801596fa0082001c0190a2e223400180232092167c333864320860054008869329b2019a00ac0230006410c28b80570592006428b888d002a2a9400180232092168c0b9859f0df61d2445e87770c86031c77880170ba20e0c1f780190a2e223402a8015154a000c01190490b4605cc00789ff15d200745be8a5a8047145c2a58015001e0064552805900a21bec28b888d0e9222d440188b7109a27fc001903f0b3e168c25880231f7a0b341658a15051a031c52d8eeb070e08fc1b192ab0fd609e2011c0190a2e22340018055002a003c552903f0b4605cc02c80510df61d2445c87e713fe1c8416480d90d161a3c7509041206e113400e8a5b051a0e6c86a8a15047606c432f82a30142468200ec6fb0e9222d440188b7105e213445c87df070e08fc03e802f06c5006600a80030a2e1d9484b8a4720860d1c67a8c9a802f19d4258800f0e4211f4327938d00b625ea00ac0030a2e007402a80150006145c0078765002e1cd400c854b203500661c39189118e230c03689fa802f00543b2917700b2014400280550a0a15c40018517001e1c844af83830032167c2d18667004640f4a3b803f2bca00cc3458057018e28fc90d80df002e216481c8ea314120d7c3ef8483047e424a019c6430d2a536414140238eca145c02a80030ae200642cf868f09ea40f4001851724820a0a00cd03f048e1a3c22e92411809005602a801511be238c0018517003229943b2801d8a96410a00cc94b00fe216c3088884802b008432180550006210c5be839b245e0dec3b293d5142a0564443815907360014007807100f219ba001c01500aa000c2bd894b10b614142ac846f23ae006414481730df61d2445a8803243621448a9801d0a36111407e80550366003c276883b10721eac3d9808902c20d748dc8d14802b003c4ff800300aa15ec37d8749116a200c45c87e7002a285416588bd0eee22dc417884d004620d45234023801e27fc02a857b0df6226c0f78a4707d2323c1be869d0d3e2a842f78ce70a35005600789ff05120f3422f83cd14b6291c11f90ac8007000c552800f13fe01540198a1505960a241e88a5b27c6291a001c0550a2e15c4282802302b2000c01e805900a2014c2cf85a3033e068425880150092261c1eb4049801e282450a82cb002205cc39a854b1f6a1b448c48048802b168c0b981a1033e167c02c805102b2015c02f801526620f5a00ac7210b3e199c0af805900a2210c0ac868f0e6a0f5c021837f14a230842b284050029017e258805900a2056400787210e76261c06c868f14ca2cfc7799177269e1e5479f87ab0111014e02c805100aa003c5048a150596014caef884300ae017c83487350d1e352202fc05900a2)))) (q (q (ReplayFast.packedGroup 6 0x9341cc90d500160f6a025c2d1009500462ba8010809f041c04c404da7aa4a8c17a81c080970f3c05d404982e62bda022d017022a06143a38ede80771d1c5534039800244c201ac5a7202d00c600083d1235500ae1dc88b7117a1fec3bb898f07de07bc1649148804f438c4424011800a004468d401b90ba22bc4c24005803e0e4c1ca83890706009c02880550c2a001401589ff13ee4b34451913f243627f40188001078e04e400d81228063007c013839300a20154015839513ee27fc1c18a0905122244ae2804080570e0c01895d500021bb4065810903b5006e0ac801a804f007c013802b000e00c601f800e8057009c00f8395070601544fd89ff010a001c504402787260142012c58700f5007e012801f00660914013402580aa0094143802b003e030c3fc803114b100ae01a83d50055009600f9177004a294201ac01f142a2e941d78389007629045238113011a4cb2018c6d3174a29041538a4680572854332801f050e2e7452c802b01d2225c4258ba50ae205cc01d81b107121b4c37a932d270e0a9c8a9866b036623b4079402b974a291a012c039148d007e02a82870062009400f8a65005600ec04e81ed14a500c6369802a804b009437b8a3c804b295452d802b0ae628f41a3923914ad007e0158a57025a06b200dc4690ab9005e00b8b9d000244d42b7801b0ade01d400080070dda29ac27f863b14f6184c54a401b945e2a5407a8a86802f2e740174011a2221dcc4c2400180aa000414480350e0a01d45238a4102922932000c03500021c1c008854b0095004601a80010e0e01d400e806f0a964192005c0312521000600086d30e9e1d6400086ef0d820134016834725461c441c193728003010c03a80110eb21d5c2b780350e0a006c0008371008a009401e802308d6005a000c74f0d82007c005804700010116012803d0046285407d90eb03fd006e021807500221d3c3ac87050e0e1b049938381049a0d1c022835300361c548074045806a1c140038025007a00dc50a80490041006e7fa9001076a0112008c035002215f42b8801b00ea0162008c0350e0a1c1c0278751008601d40088007002a41148328cf507ca4042008c35300a2004416f86d9004a00f40118e1b01a9013e89d83d10085012e38381230afa049c8348f410ea244dc4da8f62809318fc0fa403580aa1c1c01781af024600d4383804b00a20e4c12686c107a201d454a838114f64cb40ac846b0ae64aea01ac0350e0e012c36982850092013c59e835516f5013e383804b009e012401a86d3050a1c1435882df00a64a041aa88ab11522eec4378a6f0c3e2ee2029c7070096013c02480350da60a1438286ef16ce2cac1da81f70662473c396404f872a0e4c59e404b806a1b04027804b003e0a22025c6c1009e5a543838053072a012c44040538e0e27f2027c70707060e64024932d009722bc3bb805b13fa012c95e40498d825a5401a83830e0e4cb4454882f1c462a1a01ac707148900b600980010015000e528803500061a2433482d1009200b2001c669049a1c9401a88a714a200b4244848b000500d601a804f14a100d62f482d10cd200d4acc404f8e4a00b44588063009d00d66d18053156500b600c8a770c7600b441b806107060e643f9805111522dfa016c2d10cd21c94453864700ce014400283992baa00b49d28921006a17a2033c647003229dc31d82d10cd2093439286df07261cac45488af0fe620bc3bb870b03922b2ca60895322fe0eacb2b406385a22adc38085ad049a006438c887510f644443b987f10ffe018c552806706d2272c0b983cd02b20e0c1cc914912fe01440f786df05be0cf402f888b066a141457b4067956e1c94031887b0ffe21d43f882d10cd21c0409183b700ce34643658ad104e20e0c1cc81c901560142033c1ef216a46d425c805080c721ec3ff88750fe20b4455b87010e4a00644db83ab00c207bc85a91b52b020e640284061906e21b41c1839903922504028404f85a219a455b8701150a19640308063124e3464a5d8ad10732013c028406385a219a4323824d0e4a07bc85a85db159617bc4a985e8809f0b7c00c8701150a16b455283f5009e2a4a030c2d10cd2093439283cd060e26dc8a4822506d207bc85a8c530162176c2f785e880a717bc00c868b00c20e0c029958103924742030c5ef00321b6c8ea829d1151017e16f830480bb0a5400c400180020d3202dc0011419016600082a480af000461c40538002147a024c001253901160008bae808700048f1403f80021d9a01ec001154500de0008a0680670004527402f80022a62015c00114c5009e0008a90804b000455a402380022a0a010c00114e90076000856680370004589401980022ae200ac0010ad1004e00083a880230004847400f8732011a001c0030c8a23a423a866904a616dc03587251602123400783cd079e08f42d283cd04a61c94008957f06fe00ac08380728023000495b80a320ce03248cb8005004a039c1d4400f84a619a4392848d0c8a01ac1c0922f001e000490c809b2a7e0b44147400f88fa1914580866904a623a423a84f90e4a12340358381245e003c0b98297002254fc02e4011800219144748b010cd2094c23a84f90e4a12340358381245e003c183806100221a4c15f8251045a2e540de83a9276a180a008c001160213ec334864500d6) (ReplayFast.packedGroup 5 0x7a000c28900aa000400f8003000900060008743007e002c007801f00061b844fe86d31102228c8388b6b111a2a5450a862d0ef10016000857b000a00944ff8881114641c45cf8a46801f0004008801f148e000c378800f13fd004600080550aea0a243a18005002220541dc80411ac22904958859927ea28fa000c289003e0054000800714a2000c1048a08801f0d1c139400180aa0054002801f001e00fc01c83c700ea00042b78d3d0dda4cb42d984ff114644fc00b8a6b14da209c5334017a35a2a5413d8a7c801f007c0188015001e282444088a9105e294400f80311c462a4a00ac01f00060014009801d06a605bc7f4400d8006007a005c01f005a000e0058015001a002c1a9816f0006048c00b80030246061c001800b02de0d4c006801b024605ec3238f5100ca4eac63c80548037048c0c381851db1005e2b7818701a50036005835302de000c2b7800d2146005c091801b007602a200dc0170246002c00690a306a605bc001856f1db9005e0058015800615bc01c835302de00fc00d400d85120f34006800b06a605bc1268725002e005425b801b803a405200bc0030ade00e4005835302de015401f8035200d005604a84c72a5500361448003001a002c1a9816f0ade00e40b9835d007e3d647848edf01f2020c0b087b90f2e3b7c7ac856f034a0314807853d20010036006819500750036005835302de000c2b7825d002a05cc01c805514fe00fc25880351dbe027c8038e9b001a405200ac1230016015c1a9816f000615bc02a8edd275602042c78aa70d1e0112001c00b0006005c0ed8075052605bc1a98015003640443aa84d5009d005e3928003002e2854458800b02de0d4c01f801b802a405200bc0030962002c1ae829702de0d4c01f8041202e07541ed81730332067c0d08f591e623b7c07e80d701062524a4e4003801605bc1a98289000600fc33281db07a200e400d819700962854014800b007e0f1c02a805107a21994026838302b2076c231802700a6005a013c033148a291c36980270e5900a6a94801507fa00a476d8ff12ad6083c14f8f908037191c005835302de0934392838105e602d400a8ff105060b445668869142a3e4414f8eda80070a2401880031482008c54286d325cd000e018800b06a605bc80b805100b2294400c8e1100ba000c36c800500820754552819f00363cc43fa804900bd016602886f10cba1d1445b88b5105e1dcc02c8e7f0065016636980050e59013e09180b7009e02e201dc36d0e4a1b2c01d405380a600f40c7930c80a72f8c83e400b801e191c1cc800b251a03b401f400b801e09341cc90d505a2002c1e8803e8017)) (q (ReplayFast.packedGroup 2 0xee45cf88bf1296008442d893308c615843568347005500160068013000200dc0708051000600640b7803306a621c41dc8fe3079a2852001c001001a00dc01e871d0006007c02880e10026002414483c7005e141435d8032800700040218003003e001c0008021005e00f402a80750482008a001c289078e) (q (ReplayFast.packedGroup 1 0x154002800d006e15d40038a1505962e3c45e8777006600fc48b8383008d001e0008055000a0bb4ad183cd02b200ccacb838304a6000400180190aea) (ReplayFast.packedGroup 0 0x144801f000200f400080030032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32833 : (runProg 6 (evenMask 217) (s32833,get4 s32833 0) p32833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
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
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6523 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h44 h46 h60 h64 h78 h91 h96 h106 h109 h112 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32833 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R Z7717 u64 64),(R u1 Z8 1)⟩,⟨Z944,(R (R (R Z4761 u14 14) u78 78) u112 112),Z944,Z944⟩,⟨(R u65 Z1703 65),(R Z5382 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2705 120),(R Z6491 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u1 Z181 1),Z3805,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1116,(R (R Z4853 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1937,Z5531,Z1937,Z1937⟩,⟨(R u120 Z2897 120),(R (R Z6698 u46 46) u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4026 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1305,(R (R Z5013 u106 106) u109 109),Z1305,Z1305⟩,⟨(R u57 Z2086 57),(R (R Z5773 u106 106) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3014 57),Z7042,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u16 Z712 16),(R Z4334 u91 91),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1499,(R Z5208 u91 91),Z1499,Z1499⟩,⟨Z2410,Z6162,Z2410,Z2410⟩,⟨Z3355,(R Z7530 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R Z7744 u46 46),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R (R Z4782 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1765,(R Z5426 u91 91),Z1765,Z1765⟩,⟨(R u117 Z2740 117),(R Z6530 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3868,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1151,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1151,Z1151⟩,⟨Z1969,(R Z5565 u109 109),Z1969,Z1969⟩,⟨(R u57 Z2918 57),(R Z6851 u44 44),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4122,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1339,Z5045,Z1339,Z1339⟩,⟨Z2216,(R Z5830 u109 109),Z2216,Z2216⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7226 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z751,Z4398,Z751,Z751⟩,⟨(R (R Z1547 u78 78) u96 96),Z5233,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6246,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3415,(R Z7628 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3707,(R Z7789 u44 44),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1818,(R Z5462 u91 91),Z1818,Z1818⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6562,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z321,(R (R Z3976 u14 14) u78 78),Z321,Z321⟩,⟨Z1178,(R Z4922 u91 91),Z1178,Z1178⟩,⟨Z2003,(R (R Z5680 u109 109) u112 112),Z2003,Z2003⟩,⟨(R u121 Z2938 121),(R Z6916 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4190,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u60 Z1398 60),(R Z5088 u91 91),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2237,Z5986,Z2237,Z2237⟩,⟨Z3209,(R Z7284 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z849 65),(R Z4650 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1565,(R Z5287 u109 109),Z1565,Z1565⟩,⟨Z2582,Z6362,Z2582,Z2582⟩,⟨Z3472,Z7657,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3758,(R (R Z7836 u44 44) u64 64),(R u68 Z162 68)⟩,⟨Z1087,(R (R Z4821 u14 14) u78 78),Z1087,Z1087⟩,⟨(R u68 Z1864 68),(R (R Z5486 u91 91) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2822 53),Z6630,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3994 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),(R Z4964 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2028,(R Z5731 u109 109),Z2028,Z2028⟩,⟨(R u57 Z2954 57),Z6992,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4266,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1453,(R (R Z5150 u106 106) u112 112),Z1453,Z1453⟩,⟨Z2321,Z6070,Z2321,Z2321⟩,⟨Z3261,(R Z7383 u44 44),Z3261,Z3261⟩⟩,⟨⟨Z905,(R (R Z4742 u14 14) u78 78),Z905,Z905⟩,⟨(R u32 (R u16 Z1609 16) 32),Z5328,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2648,Z6426,Z2648,Z2648⟩,⟨Z3536,(R Z7687 u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,(R (R Z7723 u44 44) u46 46),(R u1 Z13 1)⟩,⟨Z966,(R (R Z4767 u14 14) u78 78),Z966,Z966⟩,⟨Z1723,(R Z5392 u109 109),Z1723,Z1723⟩,⟨(R u53 Z2724 53),Z6498,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3833,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1121,(R (R (R (R Z4860 u14 14) u78 78) u106 106) u109 109),Z1121,Z1121⟩,⟨Z1951,(R Z5542 u106 106),Z1951,Z1951⟩,⟨(R u120 Z2902 120),Z6725,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4030 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,Z5023,Z1317,Z1317⟩,⟨(R u121 Z2125 121),(R (R Z5789 u109 109) u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3039 121),(R Z7127 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z716,(R Z4350 u91 91),Z716,Z716⟩,⟨(R u32 Z1504 32),(R Z5213 u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2414,Z6182,Z2414,Z2414⟩,⟨Z3373,(R (R Z7560 u44 44) u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R (R Z7759 u44 44) u46 46),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R (R Z4787 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1788,(R (R Z5444 u91 91) u106 106),Z1788,Z1788⟩,⟨(R u117 Z2745 117),Z6537,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3876,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1156,(R (R (R Z4884 u14 14) u78 78) u112 112),Z1156,Z1156⟩,⟨Z1973,Z5572,Z1973,Z1973⟩,⟨(R u57 Z2926 57),(R (R Z6874 u44 44) u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z514,(R Z4130 u91 91),Z514,Z514⟩,⟨Z1347,(R Z5063 u106 106),Z1347,Z1347⟩,⟨Z2221,(R Z5845 u112 112),Z2221,Z2221⟩,⟨(R (R Z3179 u46 46) u64 64),Z7238,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z755 u80 80),Z4490,(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5259,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6258,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3424,(R Z7638 u44 44),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3716,(R Z7795 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1831 4),(R (R (R Z5466 u91 91) u106 106) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2784 117),Z6570,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z328,(R (R Z3980 u14 14) u78 78),Z328,Z328⟩,⟨Z1182,(R Z4944 u109 109),Z1182,Z1182⟩,⟨Z2008,Z5700,Z2008,Z2008⟩,⟨(R u121 Z2942 121),Z6929,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4210,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1405 32),(R Z5100 u91 91),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2241,Z5998,Z2241,Z2241⟩,⟨(R Z3234 u64 64),(R (R Z7289 u46 46) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z864,Z4690,Z864,Z864⟩,⟨Z1571,Z5298,Z1571,Z1571⟩,⟨Z2602,Z6378,Z2602,Z2602⟩,⟨Z3491,(R Z7672 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3775,(R (R Z7847 u44 44) u64 64),(R u68 Z166 68)⟩,⟨Z1097,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1097,Z1097⟩,⟨(R u53 Z1879 53),(R (R Z5492 u91 91) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6646,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4002 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1253 57),(R Z4969 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2035,Z5752,Z2035,Z2035⟩,⟨(R u121 Z2979 121),(R Z7000 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4282 u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1473,Z5163,Z1473,Z1473⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6114,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3317,(R (R Z7394 u46 46) u64 64),Z3317,Z3317⟩⟩,⟨⟨Z914,(R (R Z4746 u14 14) u78 78),Z914,Z914⟩,⟨(R u32 (R u16 Z1618 16) 32),Z5339,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2662,Z6442,Z2662,Z2662⟩,⟨Z3545,(R Z7693 u46 46),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R Z7727 u46 46),(R u65 Z20 65)⟩,⟨Z970,(R (R Z4772 u14 14) u78 78),Z970,Z970⟩,⟨Z1735,(R Z5402 u112 112),Z1735,Z1735⟩,⟨(R u53 Z2728 53),(R Z6513 u44 44),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3841,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1126,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1126,Z1126⟩,⟨Z1957,(R Z5550 u106 106),Z1957,Z1957⟩,⟨(R u120 Z2906 120),(R Z6824 u44 44),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z436,(R (R Z4044 u14 14) u78 78),Z436,Z436⟩,⟨Z1326,(R Z5031 u109 109),Z1326,Z1326⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5801 u112 112),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7166 u44 44) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z743,(R Z4363 u91 91),Z743,Z743⟩,⟨(R u32 Z1511 32),(R Z5217 u91 91),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2418,Z6206,Z2418,Z2418⟩,⟨Z3382,(R Z7584 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3675,(R Z7767 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z4791 u14 14) u78 78) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1802,(R Z5449 u91 91),Z1802,Z1802⟩,⟨(R u117 Z2751 117),Z6545,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3880,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1161,(R (R Z4892 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1977,(R Z5653 u106 106),Z1977,Z1977⟩,⟨(R u121 Z2930 121),Z6901,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z526,(R Z4150 u106 106),Z526,Z526⟩,⟨Z1363,Z5072,Z1363,Z1363⟩,⟨Z2225,Z5914,Z2225,Z2225⟩,⟨(R Z3183 u46 46),(R Z7247 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R Z4562 u106 106) u112 112),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u32 Z1556 32),(R Z5268 u106 106),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6274 u44 44),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3430,Z7643,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3722,(R (R Z7811 u44 44) u64 64),(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1851 68),(R (R Z5473 u91 91) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2788 117),Z6590,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z333,(R (R Z3986 u14 14) u78 78),Z333,Z333⟩,⟨(R u120 Z1212 120),(R Z4954 u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2014,(R (R Z5710 u106 106) u112 112),Z2014,Z2014⟩,⟨Z2946,(R Z6977 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z581 68),(R Z4228 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5108 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6014 u46 46),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3244,Z7344,Z3244,Z3244⟩⟩,⟨⟨Z888,(R (R Z4733 u14 14) u78 78),Z888,Z888⟩,⟨Z1595,(R Z5315 u91 91),Z1595,Z1595⟩,⟨Z2610,Z6394,Z2610,Z2610⟩,⟨Z3500,(R Z7677 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3782,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1103,(R (R Z4843 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u117 Z1900 117),(R Z5501 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2846 117),Z6666,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),Z4978,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2059 120),(R (R (R Z5761 u106 106) u109 109) u112 112),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7008 u64 64),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4306,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1481,(R Z5172 u112 112),Z1481,Z1481⟩,⟨Z2402,Z6129,Z2402,Z2402⟩,⟨Z3327,(R Z7508 u46 46),Z3327,Z3327⟩⟩,⟨⟨Z922,(R (R Z4752 u14 14) u78 78),Z922,Z922⟩,⟨Z1659,(R Z5356 u112 112),Z1659,Z1659⟩,⟨(R u60 Z2668 60),Z6454,(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3564,(R Z7701 u46 46),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R Z7732 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R (R (R Z4776 u14 14) u78 78) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1761,(R Z5422 u91 91),Z1761,Z1761⟩,⟨(R u53 Z2735 53),(R Z6519 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3860,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1134,(R (R Z4874 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1964,Z5558,Z1964,Z1964⟩,⟨(R u120 Z2910 120),(R Z6834 u44 44),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z469,Z4066,Z469,Z469⟩,⟨Z1335,(R Z5037 u112 112),Z1335,Z1335⟩,⟨Z2207,(R (R Z5818 u109 109) u112 112),Z2207,Z2207⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7179,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z747,Z4378,Z747,Z747⟩,⟨Z1531,Z5226,Z1531,Z1531⟩,⟨Z2445,Z6222,Z2445,Z2445⟩,⟨Z3388,(R Z7604 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3689,(R Z7783 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4797 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1814,(R Z5455 u91 91),Z1814,Z1814⟩,⟨(R u53 Z2760 53),(R Z6553 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z302,Z3884,Z302,Z302⟩,⟨Z1169,(R (R Z4903 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1992,(R (R Z5665 u106 106) u112 112),Z1992,Z1992⟩,⟨(R u121 Z2934 121),Z6908,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4170,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1367,Z5077,Z1367,Z1367⟩,⟨Z2232,Z5966,Z2232,Z2232⟩,⟨Z3204,(R Z7256 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u1 Z814 1),(R Z4586 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1560 32),Z5279,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6350,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3446,Z7649,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3738,(R (R Z7829 u46 46) u64 64),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R (R Z4817 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),(R Z5479 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2818 53),(R Z6614 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 Z1224 120),(R (R Z4958 u91 91) u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2022,Z5719,Z2022,Z2022⟩,⟨(R u60 (R u57 Z2950 57) 60),Z6983,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z599,Z4252,Z599,Z599⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5131 u112 112),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2316 u46 46),Z6054,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3256,(R Z7352 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z895,(R (R Z4737 u14 14) u78 78),Z895,Z895⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5320 u91 91) u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2634,Z6410,Z2634,Z2634⟩,⟨Z3521,(R Z7682 u46 46),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3789,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1110,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1110,Z1110⟩,⟨(R u117 Z1913 117),Z5523,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2893 120),(R (R Z6686 u44 44) u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1291,Z4997,Z1291,Z1291⟩,⟨(R u120 Z2068 120),(R (R Z5767 u106 106) u109 109),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3010 57),(R Z7031 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u16 Z708 16),(R Z4326 u91 91),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1495,Z5185,Z1495,Z1495⟩,⟨Z2406,Z6146,Z2406,Z2406⟩,⟨Z3341,(R Z7517 u44 44),Z3341,Z3341⟩⟩,⟨⟨Z938,(R (R Z4757 u14 14) u78 78),Z938,Z938⟩,⟨(R u65 Z1692 65),(R (R Z5374 u106 106) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2689 u56 56),(R Z6478 u46 46),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3574,(R Z7708 u46 46),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R Z7718 u44 44),(R u1 Z9 1)⟩,⟨Z947,(R (R Z4762 u14 14) u78 78),Z947,Z947⟩,⟨Z1706,(R Z5383 u112 112),Z1706,Z1706⟩,⟨(R Z2716 u124 124),(R Z6492 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3806,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1117,(R (R Z4857 u14 14) u78 78),Z1117,Z1117⟩,⟨Z1940,(R Z5535 u112 112),Z1940,Z1940⟩,⟨(R u120 Z2899 120),Z6702,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4027 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1310,(R (R Z5014 u106 106) u112 112),Z1310,Z1310⟩,⟨(R u57 Z2089 57),(R Z5781 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3015 57),(R Z7117 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u16 Z713 16),(R (R Z4338 u91 91) u109 109),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1500,(R Z5210 u91 91),Z1500,Z1500⟩,⟨Z2411,(R Z6166 u64 64),Z2411,Z2411⟩,⟨Z3357,(R Z7534 u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R Z7753 u64 64),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R (R Z4783 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1770,(R Z5429 u91 91),Z1770,Z1770⟩,⟨(R u117 Z2741 117),(R Z6531 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3873,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1153,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1153,Z1153⟩,⟨Z1970,(R Z5566 u112 112),Z1970,Z1970⟩,⟨(R u57 Z2920 57),(R Z6852 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4125,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1340,Z5046,Z1340,Z1340⟩,⟨Z2217,(R Z5831 u109 109),Z2217,Z2217⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7229,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z752 u80 80),Z4414,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R Z1548 u96 96),Z5234,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6249,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3417,(R (R Z7629 u46 46) u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3708,(R (R Z7790 u44 44) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1822 4),(R Z5463 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6565 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z322,(R (R Z3977 u14 14) u78 78),Z322,Z322⟩,⟨Z1179,Z4935,Z1179,Z1179⟩,⟨Z2004,(R Z5687 u112 112),Z2004,Z2004⟩,⟨(R u121 Z2939 121),Z6921,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4194 u91 91),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u32 Z1399 32),(R Z5090 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2238,Z5989,Z2238,Z2238⟩,⟨Z3211,(R (R Z7286 u44 44) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z851 65),(R Z4656 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1566,(R Z5290 u109 109),Z1566,Z1566⟩,⟨Z2585,Z6366,Z2585,Z2585⟩,⟨Z3475,(R Z7659 u64 64),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3759,(R Z7838 u46 46),(R u68 Z163 68)⟩,⟨Z1088,(R (R Z4824 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1871,(R (R Z5487 u91 91) u109 109),Z1871,Z1871⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6634 u44 44),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z3995 u14 14) u78 78),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u57 Z1248 57),(R Z4965 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2029,(R Z5733 u112 112),Z2029,Z2029⟩,⟨(R u57 Z2955 57),(R Z6996 u44 44),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4267,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1469,(R Z5155 u106 106),Z1469,Z1469⟩,⟨(R (R (R Z2395 u106 106) u109 109) u112 112),Z6078,(R (R (R Z2395 u106 106) u109 109) u112 112),(R (R (R Z2395 u106 106) u109 109) u112 112)⟩,⟨Z3263,(R Z7389 u44 44),Z3263,Z3263⟩⟩,⟨⟨Z908,(R (R (R Z4743 u14 14) u78 78) u109 109),Z908,Z908⟩,⟨(R u32 Z1611 32),Z5331,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2649,(R Z6430 u44 44),Z2649,Z2649⟩,⟨Z3538,Z7688,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,(R Z7724 u44 44),(R u1 Z14 1)⟩,⟨(R Z967 u91 91),(R (R Z4768 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1726,(R Z5397 u112 112),Z1726,Z1726⟩,⟨(R u53 Z2725 53),Z6502,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3835,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1123,(R (R (R (R Z4861 u14 14) u78 78) u106 106) u112 112),Z1123,Z1123⟩,⟨Z1952,(R (R Z5543 u106 106) u109 109),Z1952,Z1952⟩,⟨(R u120 Z2903 120),(R Z6801 u44 44),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4031 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1319,Z5028,Z1319,Z1319⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5790 u109 109),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7136 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z718,(R Z4351 u91 91),Z718,Z718⟩,⟨Z1505,(R (R Z5214 u91 91) u109 109),Z1505,Z1505⟩,⟨Z2415,Z6190,Z2415,Z2415⟩,⟨Z3375,(R Z7574 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R Z7760 u44 44),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R (R Z4788 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1789,(R Z5445 u91 91),Z1789,Z1789⟩,⟨(R u117 Z2747 117),Z6538,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3877,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1157,(R (R (R Z4887 u14 14) u78 78) u112 112),Z1157,Z1157⟩,⟨Z1974,Z5576,Z1974,Z1974⟩,⟨(R u57 Z2927 57),(R (R Z6877 u44 44) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z515,Z4134,Z515,Z515⟩,⟨Z1349,Z5064,Z1349,Z1349⟩,⟨Z2222,(R Z5852 u112 112),Z2222,Z2222⟩,⟨(R Z3180 u64 64),Z7239,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z756 u80 80),(R Z4514 u106 106),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1553,(R Z5260 u109 109),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6262,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3425,(R Z7639 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3718,(R Z7803 u44 44),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1834 4),(R (R Z5468 u91 91) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2785 117),Z6578,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z329,(R (R Z3982 u14 14) u78 78),Z329,Z329⟩,⟨(R u32 Z1184 32),(R Z4945 u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2010,Z5701,Z2010,Z2010⟩,⟨(R u121 Z2943 121),(R Z6931 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4214 u106 106),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z5101 u91 91),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6002,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R Z3235 u64 64),(R Z7291 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z882,Z4692,Z882,Z882⟩,⟨Z1573,Z5302,Z1573,Z1573⟩,⟨Z2607,(R Z6382 u44 44),Z2607,Z2607⟩,⟨Z3493,(R Z7673 u44 44),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3776,(R Z7849 u46 46),(R u68 Z167 68)⟩,⟨Z1098,(R (R Z4840 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u53 Z1885 53),(R Z5494 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2843 117),(R Z6650 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4003 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1254 57),(R Z4971 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2052,(R (R Z5753 u106 106) u109 109),Z2052,Z2052⟩,⟨(R u121 Z2981 121),(R Z7004 u44 44),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4286 u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1475,(R (R Z5165 u109 109) u112 112),Z1475,Z1475⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6118,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3319,Z7501,Z3319,Z3319⟩⟩,⟨⟨Z915,(R (R Z4749 u14 14) u78 78),Z915,Z915⟩,⟨(R u32 (R u16 Z1620 16) 32),(R Z5353 u106 106),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2663,(R Z6446 u64 64),Z2663,Z2663⟩,⟨Z3548,Z7694,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R Z7728 u46 46),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R (R Z4773 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1744,(R Z5419 u91 91),Z1744,Z1744⟩,⟨(R u53 Z2729 53),(R Z6514 u44 44),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3854,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1127,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1127,Z1127⟩,⟨Z1959,(R Z5551 u109 109),Z1959,Z1959⟩,⟨(R u120 Z2907 120),(R Z6825 u46 46),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z440,(R (R Z4045 u14 14) u78 78),Z440,Z440⟩,⟨Z1328,(R Z5034 u109 109),Z1328,Z1328⟩,⟨(R Z2161 u46 46),Z5802,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u60 (R Z3076 u44 44) 60),(R (R Z7169 u46 46) u64 64),(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨Z744,(R Z4366 u91 91),Z744,Z744⟩,⟨(R u32 Z1513 32),(R Z5220 u91 91),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2420,Z6210,Z2420,Z2420⟩,⟨Z3384,(R Z7587 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3677,(R Z7768 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z4792 u14 14) u78 78) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1803,(R Z5452 u91 91),Z1803,Z1803⟩,⟨(R u117 Z2752 117),Z6546,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z281,Z3881,Z281,Z281⟩,⟨Z1163,(R (R Z4893 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1982,Z5654,Z1982,Z1982⟩,⟨(R u121 Z2931 121),Z6905,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z532,Z4154,Z532,Z532⟩,⟨Z1364,(R Z5073 u91 91),Z1364,Z1364⟩,⟨Z2226,Z5954,Z2226,Z2226⟩,⟨Z3196,(R Z7252 u44 44),Z3196,Z3196⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z4566 u106 106),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u32 Z1557 32),(R Z5275 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6278 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3441,Z7644,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3733,(R (R Z7814 u46 46) u64 64),(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),(R (R Z4814 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1853 68),(R (R Z5474 u91 91) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2789 117),Z6602,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z334,(R (R Z3987 u14 14) u78 78),Z334,Z334⟩,⟨(R u120 Z1215 120),(R Z4955 u91 91),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2016,(R Z5715 u106 106),Z2016,Z2016⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z6978 u46 46),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u68 Z586 68),Z4230,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5113,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6018,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3246,(R Z7348 u44 44),Z3246,Z3246⟩⟩,⟨⟨Z889,(R (R Z4734 u14 14) u78 78),Z889,Z889⟩,⟨Z1599,(R (R Z5317 u91 91) u106 106),Z1599,Z1599⟩,⟨Z2611,(R Z6398 u64 64),Z2611,Z2611⟩,⟨Z3501,(R (R Z7678 u44 44) u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3784,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1104,(R (R Z4844 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u117 Z1903 117),(R Z5502 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2847 117),(R (R Z6674 u44 44) u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4011 u14 14) u78 78) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),(R Z4992 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2060,(R (R Z5762 u106 106) u109 109),Z2060,Z2060⟩,⟨(R u60 (R u57 Z3001 57) 60),(R (R Z7027 u44 44) u46 46),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z705,Z4310,Z705,Z705⟩,⟨Z1484,(R Z5173 u112 112),Z1484,Z1484⟩,⟨Z2403,Z6130,Z2403,Z2403⟩,⟨Z3331,(R Z7511 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z926,(R (R (R Z4753 u14 14) u78 78) u91 91),Z926,Z926⟩,⟨(R u1 Z1663 1),Z5357,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u60 Z2675 60),Z6462,(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3566,Z7702,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7736 u44 44),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4777 u14 14) u78 78) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1762 u106 106),(R (R Z5423 u91 91) u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2736 53),Z6523,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z225,Z3861,Z225,Z225⟩,⟨Z1135,(R (R Z4875 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1965,(R (R Z5559 u109 109) u112 112),Z1965,Z1965⟩,⟨(R u120 Z2911 120),(R Z6838 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4082 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1336,(R Z5040 u112 112),Z1336,Z1336⟩,⟨(R Z2210 u44 44),(R (R Z5821 u109 109) u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7184 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z748,(R Z4382 u106 106),Z748,Z748⟩,⟨Z1533,(R Z5227 u109 109),Z1533,Z1533⟩,⟨Z2446,Z6226,Z2446,Z2446⟩,⟨Z3390,(R Z7618 u44 44),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3691,Z7784,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R (R Z4798 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1815,(R (R Z5456 u91 91) u109 109),Z1815,Z1815⟩,⟨(R u53 Z2761 53),Z6557,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z303,Z3885,Z303,Z303⟩,⟨Z1172,(R Z4914 u112 112),Z1172,Z1172⟩,⟨Z1995,(R Z5670 u106 106),Z1995,Z1995⟩,⟨(R u121 Z2935 121),(R Z6912 u44 44),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4182,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1394,(R Z5078 u106 106),Z1394,Z1394⟩,⟨Z2234,Z5974,Z2234,Z2234⟩,⟨Z3205,(R Z7264 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u1 Z817 1),(R Z4596 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1561 32),Z5280,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2560,Z6354,Z2560,Z2560⟩,⟨Z3469,(R Z7651 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3739,(R Z7831 u64 64),(R u68 Z159 68)⟩,⟨Z1070,(R (R (R Z4818 u14 14) u78 78) u109 109),Z1070,Z1070⟩,⟨(R u68 Z1860 68),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2819 53),Z6618,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1229 u96 96),(R (R Z4959 u91 91) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2024,Z5724,Z2024,Z2024⟩,⟨(R u57 Z2951 57),(R Z6988 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z615,(R Z4254 u91 91),Z615,Z615⟩,⟨(R (R Z1446 u96 96) u124 124),Z5136,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2318 u46 46),Z6058,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3257,(R Z7357 u44 44),Z3257,Z3257⟩⟩,⟨⟨Z897,(R (R Z4739 u14 14) u78 78),Z897,Z897⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5322 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2635,Z6414,Z2635,Z2635⟩,⟨Z3528,(R Z7683 u46 46),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z175,Z3792,Z175,Z175⟩,⟨Z1113,(R (R Z4850 u14 14) u78 78),Z1113,Z1113⟩,⟨(R Z1919 u109 109),(R Z5524 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 Z2894 120),(R Z6690 u46 46),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1299,(R Z5004 u109 109),Z1299,Z1299⟩,⟨(R u120 Z2072 120),(R (R Z5768 u106 106) u112 112),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3011 57),(R Z7032 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u16 Z709 16),(R Z4327 u91 91),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1496,Z5199,Z1496,Z1496⟩,⟨Z2407,(R Z6150 u44 44),Z2407,Z2407⟩,⟨Z3351,(R Z7518 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z940,(R (R (R Z4758 u14 14) u78 78) u106 106),Z940,Z940⟩,⟨(R u65 Z1694 65),(R (R Z5375 u106 106) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2693 120),Z6486,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3575,(R Z7711 u64 64),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3593,(R Z7719 u46 46),(R u1 Z11 1)⟩,⟨Z956,(R (R Z4763 u14 14) u78 78),Z956,Z956⟩,⟨Z1712,(R (R Z5390 u109 109) u112 112),Z1712,Z1712⟩,⟨(R u53 Z2721 53),Z6493,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z188 1),Z3823,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1118,(R (R Z4858 u14 14) u78 78),Z1118,Z1118⟩,⟨(R Z1945 u46 46),Z5540,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2900 120),(R Z6706 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4028 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1311,(R Z5019 u106 106),Z1311,Z1311⟩,⟨(R u57 Z2095 57),(R Z5782 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3036 121),Z7118,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u16 Z714 16),(R (R Z4344 u91 91) u112 112),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R u32 Z1501 32),(R Z5211 u91 91),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2412,Z6170,Z2412,Z2412⟩,⟨Z3359,(R Z7552 u44 44),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7754 u44 44),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1782,(R Z5430 u91 91),Z1782,Z1782⟩,⟨(R u117 Z2742 117),Z6533,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z264,Z3874,Z264,Z264⟩,⟨Z1154,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1154,Z1154⟩,⟨Z1971,(R Z5567 u112 112),Z1971,Z1971⟩,⟨(R u57 Z2921 57),(R Z6855 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z493,Z4126,Z493,Z493⟩,⟨Z1344,Z5049,Z1344,Z1344⟩,⟨Z2219,(R Z5837 u109 109),Z2219,Z2219⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7233 u44 44),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z753 u80 80),Z4418,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5248 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6253,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3420,(R Z7631 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3710,(R Z7791 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1825 4),(R (R Z5464 u91 91) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6566 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z323,(R (R Z3978 u14 14) u78 78),Z323,Z323⟩,⟨Z1180,Z4936,Z1180,Z1180⟩,⟨Z2005,(R Z5688 u112 112),Z2005,Z2005⟩,⟨(R u121 Z2940 121),Z6923,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4198,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1400 32),(R (R Z5094 u91 91) u109 109),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2239,Z5990,Z2239,Z2239⟩,⟨(R Z3232 u64 64),(R Z7287 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4672 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1568,(R Z5293 u112 112),Z1568,Z1568⟩,⟨Z2599,Z6370,Z2599,Z2599⟩,⟨Z3488,(R Z7663 u46 46),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3762,(R (R Z7843 u44 44) u46 46),(R u68 Z164 68)⟩,⟨Z1090,(R (R Z4825 u14 14) u78 78),Z1090,Z1090⟩,⟨(R u53 Z1874 53),(R (R Z5488 u91 91) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6638 u46 46),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z3996 u14 14) u78 78),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u57 Z1250 57),Z4967,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2030,(R Z5736 u112 112),Z2030,Z2030⟩,⟨(R u57 Z2956 57),(R Z6997 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z637,Z4270,Z637,Z637⟩,⟨Z1470,(R Z5158 u112 112),Z1470,Z1470⟩,⟨(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112),(R Z6086 u46 46),(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112),(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112)⟩,⟨(R u120 Z3292 120),(R (R Z7391 u44 44) u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z911,(R (R (R Z4744 u14 14) u78 78) u112 112),Z911,Z911⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5332 u109 109),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2660,(R Z6434 u46 46),Z2660,Z2660⟩,⟨Z3539,Z7689,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R Z7725 u44 44),(R u1 Z15 1)⟩,⟨(R Z968 u91 91),(R (R (R Z4769 u14 14) u78 78) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1729,(R Z5398 u112 112),Z1729,Z1729⟩,⟨(R u53 Z2726 53),Z6506,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3837,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1124,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1124,Z1124⟩,⟨Z1954,(R (R Z5544 u106 106) u112 112),Z1954,Z1954⟩,⟨(R u120 Z2904 120),(R Z6805 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4032 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1320,(R (R Z5029 u109 109) u112 112),Z1320,Z1320⟩,⟨Z2145,(R Z5795 u109 109),Z2145,Z2145⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7138,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z723,(R Z4361 u91 91),Z723,Z723⟩,⟨Z1507,(R (R Z5215 u91 91) u112 112),Z1507,Z1507⟩,⟨Z2416,Z6193,Z2416,Z2416⟩,⟨Z3376,(R Z7577 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3649,(R (R Z7762 u44 44) u64 64),Z35⟩,⟨(R u68 Z1006 68),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1791,(R (R Z5446 u91 91) u109 109),Z1791,Z1791⟩,⟨(R u117 Z2748 117),Z6541,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z277,Z3878,Z277,Z277⟩,⟨Z1158,(R (R (R Z4888 u14 14) u78 78) u112 112),Z1158,Z1158⟩,⟨Z1975,Z5579,Z1975,Z1975⟩,⟨(R u57 Z2928 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z517,Z4142,Z517,Z517⟩,⟨Z1358,(R Z5066 u112 112),Z1358,Z1358⟩,⟨Z2223,Z5856,Z2223,Z2223⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7243 u44 44),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R Z4528 u112 112),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨(R u32 Z1554 32),(R Z5261 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6266,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3427,Z7640,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3719,(R (R Z7808 u44 44) u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),(R (R Z5471 u91 91) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2786 117),(R Z6581 u44 44),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z330,(R (R Z3984 u14 14) u78 78),Z330,Z330⟩,⟨(R u32 Z1196 32),Z4946,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2012,Z5707,Z2012,Z2012⟩,⟨(R u121 Z2944 121),(R Z6967 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4222 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5103,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6006,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3237,(R Z7338 u44 44),Z3237,Z3237⟩⟩,⟨⟨Z885,Z4706,Z885,Z885⟩,⟨Z1593,Z5305,Z1593,Z1593⟩,⟨Z2608,(R Z6386 u46 46),Z2608,Z2608⟩,⟨Z3495,(R Z7674 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3778,(R (R Z7850 u46 46) u64 64),(R u68 Z168 68)⟩,⟨Z1100,(R (R (R Z4841 u14 14) u78 78) u109 109),Z1100,Z1100⟩,⟨(R u53 Z1888 53),(R Z5497 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2844 117),(R Z6654 u44 44),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4005 u14 14) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R Z4972 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2053 u56 56),(R (R Z5754 u106 106) u112 112),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7005 u46 46),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4290,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1476,(R Z5167 u109 109),Z1476,Z1476⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6122,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3323,Z7504,Z3323,Z3323⟩⟩,⟨⟨Z916,(R (R Z4750 u14 14) u78 78),Z916,Z916⟩,⟨(R u32 (R u16 Z1623 16) 32),Z5354,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2665,Z6450,Z2665,Z2665⟩,⟨Z3550,(R Z7696 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R (R Z7729 u46 46) u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1750,(R Z5420 u91 91),Z1750,Z1750⟩,⟨(R u53 Z2731 53),(R Z6517 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3858,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1128,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1128,Z1128⟩,⟨Z1961,(R Z5552 u112 112),Z1961,Z1961⟩,⟨(R u120 Z2908 120),(R Z6828 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4048 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1330,(R Z5035 u109 109),Z1330,Z1330⟩,⟨(R (R Z2162 u44 44) u46 46),Z5816,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7171 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z745,(R Z4368 u91 91),Z745,Z745⟩,⟨(R u32 Z1515 32),(R Z5221 u91 91),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2421,(R Z6214 u44 44),Z2421,Z2421⟩,⟨Z3385,Z7588,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3684,(R Z7772 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4793 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1808,(R Z5453 u91 91),Z1808,Z1808⟩,⟨(R u53 Z2758 53),(R Z6549 u44 44),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z291,Z3882,Z291,Z291⟩,⟨Z1164,(R (R Z4896 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1984,(R Z5663 u106 106),Z1984,Z1984⟩,⟨(R u121 Z2932 121),Z6906,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4158 u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1365,Z5074,Z1365,Z1365⟩,⟨Z2228,Z5958,Z2228,Z2228⟩,⟨Z3200,(R Z7253 u46 46),Z3200,Z3200⟩⟩,⟨⟨(R u16 (R Z780 u14 14) 16),(R Z4570 u106 106),(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨(R u32 Z1558 32),(R Z5277 u109 109),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6282,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3443,(R Z7647 u44 44),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3735,(R (R Z7823 u44 44) u46 46),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R (R Z4815 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1854 68),(R Z5475 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2806,Z6606,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z3988 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u120 Z1218 120),(R (R Z4956 u91 91) u106 106),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2018,(R Z5717 u109 109),Z2018,Z2018⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z6981 u64 64),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u68 Z587 68),Z4234,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5114,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6022,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3247,(R Z7349 u46 46),Z3247,Z3247⟩⟩,⟨⟨Z890,(R (R Z4735 u14 14) u78 78),Z890,Z890⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5318 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2613,Z6406,Z2613,Z2613⟩,⟨Z3503,(R Z7679 u44 44),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3786,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1105,(R (R Z4847 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u117 Z1907 117),(R Z5508 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2848 117),(R Z6678 u44 44),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z387,(R (R (R Z4012 u14 14) u78 78) u106 106),Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z4995 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2062 120),(R (R Z5763 u106 106) u109 109),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z7028 u44 44),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u16 Z706 16),(R Z4314 u91 91),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1485,(R Z5176 u112 112),Z1485,Z1485⟩,⟨Z2404,Z6138,Z2404,Z2404⟩,⟨Z3337,Z7512,Z3337,Z3337⟩⟩,⟨⟨Z928,(R (R Z4754 u14 14) u78 78),Z928,Z928⟩,⟨(R u1 Z1666 1),(R Z5366 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u60 Z2680 60),Z6470,(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3570,(R Z7704 u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7740 u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),(R (R Z4778 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1763 u106 106),(R (R Z5424 u91 91) u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2737 117),Z6526,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z228,Z3862,Z228,Z228⟩,⟨Z1137,(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),Z1137,Z1137⟩,⟨Z1966,(R Z5560 u109 109),Z1966,Z1966⟩,⟨(R u57 Z2914 57),(R Z6843 u44 44),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4098,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1337,(R Z5041 u112 112),Z1337,Z1337⟩,⟨(R Z2212 u44 44),(R (R Z5822 u109 109) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7185,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z749,Z4386,Z749,Z749⟩,⟨Z1535,(R Z5228 u112 112),Z1535,Z1535⟩,⟨Z2447,Z6238,Z2447,Z2447⟩,⟨Z3412,(R (R Z7623 u44 44) u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3692,(R (R Z7787 u44 44) u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1816,(R (R Z5457 u91 91) u112 112),Z1816,Z1816⟩,⟨(R u53 Z2762 53),Z6558,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z316,Z3886,Z316,Z316⟩,⟨Z1176,Z4919,Z1176,Z1176⟩,⟨Z1998,(R Z5671 u106 106),Z1998,Z1998⟩,⟨(R u121 Z2936 121),(R Z6913 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4186,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1395 32),Z5079,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2235,Z5978,Z2235,Z2235⟩,⟨Z3206,(R Z7278 u44 44),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z840 65),Z4598,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1562 32),Z5283,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2576,Z6358,Z2576,Z2576⟩,⟨Z3470,(R Z7655 u44 44),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3741,(R (R Z7833 u44 44) u46 46),(R u68 Z160 68)⟩,⟨Z1076,(R (R (R Z4819 u14 14) u78 78) u112 112),Z1076,Z1076⟩,⟨(R u68 Z1862 68),(R (R Z5482 u91 91) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2820 53),Z6622,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1235,(R Z4960 u91 91),Z1235,Z1235⟩,⟨Z2026,(R (R Z5725 u109 109) u112 112),Z2026,Z2026⟩,⟨(R u57 Z2952 57),Z6989,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z618,Z4258,Z618,Z618⟩,⟨Z1447,(R Z5141 u112 112),Z1447,Z1447⟩,⟨(R Z2319 u46 46),Z6061,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3258,(R Z7361 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z899,(R (R Z4740 u14 14) u78 78),Z899,Z899⟩,⟨(R u32 Z1607 32),(R Z5325 u91 91),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2639,Z6418,Z2639,Z2639⟩,⟨Z3530,(R (R Z7684 u46 46) u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3797,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1114,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1114,Z1114⟩,⟨Z1924,(R Z5525 u112 112),Z1924,Z1924⟩,⟨(R u120 Z2895 120),(R Z6694 u46 46),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4022 u14 14) u78 78) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1300,(R Z5005 u112 112),Z1300,Z1300⟩,⟨(R Z2078 u112 112),(R (R Z5769 u106 106) u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3012 57),(R (R Z7033 u46 46) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u16 Z710 16),(R (R Z4329 u91 91) u106 106),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1497,(R Z5201 u112 112),Z1497,Z1497⟩,⟨Z2408,(R Z6154 u46 46),Z2408,Z2408⟩,⟨Z3352,(R Z7521 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z941,(R (R Z4759 u14 14) u78 78),Z941,Z941⟩,⟨(R u65 Z1698 65),(R Z5376 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2699 120),(R Z6489 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3577,(R Z7713 u44 44),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3594,(R Z7722 u64 64),(R u1 Z12 1)⟩,⟨(R Z964 u91 91),(R (R Z4766 u14 14) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1720,(R Z5391 u109 109),Z1720,Z1720⟩,⟨(R u53 Z2722 53),Z6494,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3830,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1119,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1119,Z1119⟩,⟨(R Z1949 u46 46),Z5541,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2901 120),(R Z6710 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4029 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1316,(R Z5021 u109 109),Z1316,Z1316⟩,⟨(R u121 Z2123 121),(R Z5788 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3037 121),(R Z7124 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u16 Z715 16),(R Z4346 u91 91),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R u32 Z1502 32),(R (R Z5212 u91 91) u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2413,Z6178,Z2413,Z2413⟩,⟨Z3372,(R Z7558 u44 44),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R Z7758 u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R (R Z4785 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1787,(R Z5443 u91 91),Z1787,Z1787⟩,⟨(R u117 Z2744 117),Z6534,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z270,Z3875,Z270,Z270⟩,⟨Z1155,(R (R (R Z4883 u14 14) u78 78) u112 112),Z1155,Z1155⟩,⟨Z1972,(R Z5570 u112 112),Z1972,Z1972⟩,⟨(R u57 Z2922 57),(R Z6869 u44 44),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z512,Z4127,Z512,Z512⟩,⟨Z1346,Z5057,Z1346,Z1346⟩,⟨Z2220,(R Z5841 u112 112),Z2220,Z2220⟩,⟨Z3158,(R Z7237 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z754 u80 80),(R Z4474 u106 106),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5251 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u16 Z2463 16),Z6254,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3422,Z7635,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3713,(R (R Z7793 u46 46) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1044,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z1044,Z1044⟩,⟨(R u4 Z1828 4),(R (R (R Z5465 u91 91) u106 106) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6568 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z327,(R (R Z3979 u14 14) u78 78),Z327,Z327⟩,⟨Z1181,(R Z4937 u91 91),Z1181,Z1181⟩,⟨Z2007,(R Z5691 u112 112),Z2007,Z2007⟩,⟨(R u121 Z2941 121),(R Z6928 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z4206,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R (R Z5095 u91 91) u112 112),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨Z2240,Z5994,Z2240,Z2240⟩,⟨(R Z3233 u64 64),(R Z7288 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z859,Z4674,Z859,Z859⟩,⟨Z1569,(R Z5296 u112 112),Z1569,Z1569⟩,⟨Z2601,Z6374,Z2601,Z2601⟩,⟨Z3489,(R Z7666 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3763,(R (R (R Z7845 u44 44) u46 46) u64 64),(R u68 Z165 68)⟩,⟨Z1093,(R (R Z4838 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u53 Z1877 53),(R (R Z5489 u91 91) u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6642,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4001 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1251 57),Z4968,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2032,(R Z5737 u112 112),Z2032,Z2032⟩,⟨(R u121 Z2977 121),Z6998,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z639,(R Z4274 u106 106),Z639,Z639⟩,⟨Z1471,Z5160,Z1471,Z1471⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112),(R Z6098 u64 64),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7392 u46 46),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z913,(R (R Z4745 u14 14) u78 78),Z913,Z913⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z5333 u112 112),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2661,Z6438,Z2661,Z2661⟩,⟨Z3540,Z7691,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R (R Z7726 u44 44) u64 64),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R (R Z4770 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1734,(R Z5401 u112 112),Z1734,Z1734⟩,⟨(R u53 Z2727 53),Z6510,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3840,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1125,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1125,Z1125⟩,⟨Z1955,(R Z5549 u106 106),Z1955,Z1955⟩,⟨(R u120 Z2905 120),Z6821,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4042 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1325,(R Z5030 u109 109),Z1325,Z1325⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5800 u112 112),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7139,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z742,(R Z4362 u91 91),Z742,Z742⟩,⟨Z1509,(R Z5216 u91 91),Z1509,Z1509⟩,⟨Z2417,Z6202,Z2417,Z2417⟩,⟨Z3378,(R Z7583 u44 44),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3651,(R (R Z7765 u46 46) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4790 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1796,(R (R Z5447 u91 91) u112 112),Z1796,Z1796⟩,⟨(R u117 Z2750 117),Z6542,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3879,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1160,(R (R Z4889 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1976,Z5586,Z1976,Z1976⟩,⟨(R u57 Z2929 57),Z6892,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z520,Z4146,Z520,Z520⟩,⟨Z1361,Z5071,Z1361,Z1361⟩,⟨Z2224,Z5868,Z2224,Z2224⟩,⟨(R (R Z3182 u46 46) u64 64),Z7245,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R Z4554 u106 106),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R u32 Z1555 32),Z5266,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6270,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3428,(R Z7642 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3721,(R Z7809 u44 44),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1848 68),(R (R Z5472 u91 91) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2787 117),(R Z6586 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z332,(R (R Z3985 u14 14) u78 78),Z332,Z332⟩,⟨(R Z1205 u56 56),Z4951,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2013,(R (R Z5709 u106 106) u109 109),Z2013,Z2013⟩,⟨(R u121 Z2945 121),Z6973,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4226 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z5105 u106 106),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z6010 u44 44),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3243,(R Z7342 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z887,Z4730,Z887,Z887⟩,⟨Z1594,(R Z5313 u91 91),Z1594,Z1594⟩,⟨Z2609,Z6390,Z2609,Z2609⟩,⟨Z3498,Z7675,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3780,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1102,(R (R (R Z4842 u14 14) u78 78) u112 112),Z1102,Z1102⟩,⟨(R u53 Z1891 53),(R Z5498 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2845 117),(R Z6658 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4008 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),Z4973,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2056 u56 56),(R Z5759 u106 106),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2999,Z7006,Z2999,Z2999⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4291,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1479,(R Z5170 u109 109),Z1479,Z1479⟩,⟨Z2401,Z6126,Z2401,Z2401⟩,⟨Z3325,(R Z7507 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z917,(R (R Z4751 u14 14) u78 78),Z917,Z917⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5355 u109 109),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2666,Z6453,Z2666,Z2666⟩,⟨Z3563,(R Z7700 u44 44),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7731 u64 64),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),(R (R Z4775 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1760 u106 106),(R (R Z5421 u91 91) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2732 53),(R Z6518 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3859,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1129,(R (R (R Z4869 u14 14) u78 78) u112 112),Z1129,Z1129⟩,⟨Z1962,Z5553,Z1962,Z1962⟩,⟨(R u120 Z2909 120),Z6831,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4062 u91 91),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1331,(R Z5036 u112 112),Z1331,Z1331⟩,⟨Z2189,(R (R Z5817 u109 109) u112 112),Z2189,Z2189⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7177,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z746,Z4374,Z746,Z746⟩,⟨Z1518,Z5224,Z1518,Z1518⟩,⟨Z2444,(R Z6218 u46 46),Z2444,Z2444⟩,⟨Z3386,(R Z7601 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3686,(R Z7782 u44 44),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4794 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1813,(R (R Z5454 u91 91) u106 106),Z1813,Z1813⟩,⟨(R u53 Z2759 53),(R Z6550 u44 44),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z301,Z3883,Z301,Z301⟩,⟨Z1165,(R (R Z4897 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1986,(R (R Z5664 u106 106) u109 109),Z1986,Z1986⟩,⟨(R u121 Z2933 121),Z6907,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z541,Z4166,Z541,Z541⟩,⟨Z1366,Z5076,Z1366,Z1366⟩,⟨Z2230,Z5962,Z2230,Z2230⟩,⟨Z3201,Z7254,Z3201,Z3201⟩⟩,⟨⟨Z811,(R Z4582 u106 106),Z811,Z811⟩,⟨(R u32 Z1559 32),(R Z5278 u112 112),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6286,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3445,(R Z7648 u46 46),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3737,(R (R Z7826 u44 44) u64 64),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1857 68),(R Z5476 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2817 53),(R Z6610 u44 44),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R (R Z3989 u14 14) u78 78) u91 91),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u120 Z1221 120),(R Z4957 u91 91),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2021,(R Z5718 u112 112),Z2021,Z2021⟩,⟨(R u60 (R u57 Z2949 57) 60),Z6982,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u68 Z592 68),Z4250,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5130 u109 109),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2310,(R Z6026 u64 64),Z2310,Z2310⟩,⟨Z3254,Z7350,Z3254,Z3254⟩⟩,⟨⟨Z892,(R (R (R Z4736 u14 14) u78 78) u91 91),Z892,Z892⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5319 u91 91) u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2623,Z6409,Z2623,Z2623⟩,⟨Z3505,(R (R Z7681 u44 44) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3787,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1108,(R (R Z4848 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u117 Z1909 117),(R Z5522 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2890 120),(R Z6682 u44 44),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4016 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,Z4996,Z1288,Z1288⟩,⟨(R u120 Z2066 120),(R (R Z5766 u106 106) u109 109),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u60 (R u57 Z3003 57) 60),(R (R Z7030 u44 44) u64 64),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u16 Z707 16),(R Z4322 u91 91),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1487,(R Z5177 u112 112),Z1487,Z1487⟩,⟨Z2405,Z6142,Z2405,Z2405⟩,⟨Z3339,Z7514,Z3339,Z3339⟩⟩,⟨⟨Z935,(R (R Z4756 u14 14) u78 78),Z935,Z935⟩,⟨(R u65 Z1689 65),(R Z5373 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u60 Z2681 60),(R Z6473 u44 44),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3572,(R Z7707 u44 44),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R Z7743 u44 44),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R (R Z4779 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1764 u106 106),(R Z5425 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2738 117),(R Z6529 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3866,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1146,(R (R (R Z4877 u14 14) u78 78) u109 109),Z1146,Z1146⟩,⟨Z1968,(R Z5564 u109 109),Z1968,Z1968⟩,⟨(R u57 Z2917 57),(R Z6847 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4118,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1338,Z5042,Z1338,Z1338⟩,⟨(R Z2213 u44 44),(R Z5823 u109 109),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7187 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z750,(R Z4390 u109 109),Z750,Z750⟩,⟨Z1544,Z5229,Z1544,Z1544⟩,⟨(R (R Z2448 u109 109) u112 112),Z6242,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3413,(R Z7627 u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3696,(R Z7788 u44 44),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1817,(R Z5458 u91 91),Z1817,Z1817⟩,⟨(R u53 Z2763 53),Z6561,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z317,Z3911,Z317,Z317⟩,⟨Z1177,Z4920,Z1177,Z1177⟩,⟨Z2001,Z5674,Z2001,Z2001⟩,⟨(R u121 Z2937 121),Z6914,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z546,Z4188,Z546,Z546⟩,⟨Z1396,(R Z5081 u112 112),Z1396,Z1396⟩,⟨Z2236,Z5982,Z2236,Z2236⟩,⟨Z3208,(R (R Z7283 u44 44) u46 46),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4624 u109 109) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1563 32),(R (R Z5285 u109 109) u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2581,Z6361,Z2581,Z2581⟩,⟨Z3471,(R Z7656 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3756,(R Z7835 u44 44),(R u68 Z161 68)⟩,⟨Z1082,(R (R Z4820 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u68 Z1863 68),(R (R Z5483 u91 91) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2821 53),(R Z6626 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3993 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),(R Z4961 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2027,(R Z5730 u109 109),Z2027,Z2027⟩,⟨(R u57 Z2953 57),(R Z6991 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z619,Z4265,Z619,Z619⟩,⟨Z1450,(R Z5148 u106 106),Z1450,Z1450⟩,⟨(R Z2320 u46 46),Z6062,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3259,Z7367,Z3259,Z3259⟩⟩,⟨⟨Z901,(R (R (R Z4741 u14 14) u78 78) u106 106),Z901,Z901⟩,⟨(R u32 Z1608 32),(R Z5326 u91 91),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2647,Z6422,Z2647,Z2647⟩,⟨Z3531,(R Z7686 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3803,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1115,(R (R (R Z4852 u14 14) u78 78) u112 112),Z1115,Z1115⟩,⟨Z1931,Z5530,Z1931,Z1931⟩,⟨(R u120 Z2896 120),(R (R Z6697 u46 46) u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4024 u14 14) u78 78) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,Z5006,Z1302,Z1302⟩,⟨Z2083,(R (R Z5772 u106 106) u112 112),Z2083,Z2083⟩,⟨(R u57 Z3013 57),(R Z7035 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u16 Z711 16),(R (R Z4330 u91 91) u106 106),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1498,Z5207,Z1498,Z1498⟩,⟨Z2409,Z6158,Z2409,Z2409⟩,⟨Z3353,(R Z7526 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z942,(R (R (R Z4760 u14 14) u78 78) u109 109),Z942,Z942⟩,⟨(R u65 Z1700 65),(R Z5377 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2704 120),(R Z6490 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3579,(R Z7714 u46 46),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32833 ok32833)
