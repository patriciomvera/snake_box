import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s31692 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506545) (lf 855780690384781338) (lf 90117)) (node (lf 10773096719422698307588) (lf 963886874261880860) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15638012101) (lf 7822338320538517733428) (lf 15638012101) (lf 15638012101)) (node (lf 16980484301) (lf 972867686110003236) (lf 16980484301) (lf 16980484301))) (node (node (lf 1006739467) (lf 1144001175697211422) (lf 7674674287159932289060) (lf 1006739467)) (node (lf 90673421184014633310388236) (lf 1134993975837900830) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5704933443) (lf 1135023662652096566) (lf 5704933443) (lf 5704933443)) (node (lf 8389566517) (lf 972854491231764492) (lf 8389566517) (lf 8389566517))) (node (node (lf 5570224147) (lf 131950321729614) (lf 936853181466918972) (lf 5570224147)) (node (lf 828761849185206420) (lf 8855247897879028072492) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8120901719) (lf 1135019264605536332) (lf 8120901719) (lf 8120901719)) (node (lf 3293449) (lf 7674566188674247294990) (lf 3293449) (lf 3293449))) (node (node (lf 50031738707987) (lf 94563234840604) (lf 50031738707987) (lf 50031738707987)) (node (lf 139650796044446) (lf 116553870131246) (lf 139650796044446) (lf 139650796044446)) (node (lf 134156257886372) (lf 8486484176279750525014) (lf 134156257886372) (lf 134156257886372)) (node (lf 3473723) (lf 7010591491709087449108) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597575) (lf 3391869) (lf 120959567183898) (lf 1597575)) (node (lf 56628540203047) (lf 1135026961187029020) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 9371900851529957670964) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718439) (lf 138001863180348) (lf 17114718439) (lf 17114718439))) (node (node (lf 81000834017446539126980612) (lf 112159112134702) (lf 990893084231794726) (lf 81000834017446539126980612)) (node (lf 34637904994319) (lf 918821193455861790) (lf 34637904994319) (lf 34637904994319)) (node (lf 48933972254741) (lf 1144040757645852726) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 7010555458514021908492) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136316053) (lf 1144030862645379156) (lf 8560262132181328658494) (lf 117110136316053)) (node (lf 93696104730988573316399126) (lf 8486340038001930223660) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126020867820241098) (lf 9371981929517390020684) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3326229) (lf 882783596854083598) (lf 3326229) (lf 3326229))) (node (node (lf 18144022454295) (lf 139646432821276) (lf 18144022454295) (lf 18144022454295)) (node (lf 13624729795) (lf 1144016568389681198) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 9298239996915272777818) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342663) (lf 82467398828054) (lf 3342663) (lf 3342663)))) (node (node (node (lf 122887) (lf 9060073500) (lf 7969786161343779700768) (lf 122887)) (node (lf 3825606697) (lf 774706005379743774) (lf 3825606697) (lf 3825606697)) (node (lf 130306155323533) (lf 1144013269855305780) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145169) (lf 1130522267685158992) (lf 16175145169) (lf 16175145169))) (node (node (lf 81605370723245044590043142) (lf 1080962875541815348) (lf 855780690384879664) (lf 81605370723245044590043142)) (node (lf 132503030833297) (lf 9298113863140357341214) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307415701) (lf 1080966172667134010) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056379) (lf 7674728317161321299980) (lf 2056379) (lf 2056379))) (node (node (lf 118208171532435) (lf 1144040757645852677) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558541550600218) (lf 7896161321232462676012) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 745503) (lf 1135024762163740750) (lf 745503) (lf 745503)) (node (lf 3309861) (lf 675621311992741908) (lf 3309861) (lf 3309861))) (node (node (lf 34636696838159) (lf 119852807667740) (lf 34636696838159) (lf 34636696838159)) (node (lf 14295867589) (lf 1135023662652096558) (lf 14295867589) (lf 14295867589)) (node (lf 892971) (lf 1130491477332590612) (lf 892971) (lf 892971)) (node (lf 3293529) (lf 8560036930209727168534) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1187975) (lf 139647037456412) (lf 7969849211738563002400) (lf 1187975)) (node (lf 3959791659) (lf 7527082316872943042590) (lf 3959791659) (lf 3959791659)) (node (lf 62127843434573) (lf 1080976068271767606) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023669) (lf 7010429357724455305228) (lf 2023669) (lf 2023669))) (node (node (lf 5436088337) (lf 102263507845178) (lf 7969930285327948841008) (lf 5436088337)) (node (lf 33538930286629) (lf 1080950780041494558) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839052823) (lf 981886981401952314) (lf 5839052823) (lf 5839052823)) (node (lf 2089201) (lf 675618013457858574) (lf 2089201) (lf 2089201))) (node (node (lf 5973155865) (lf 86865042718748) (lf 5973155865) (lf 5973155865)) (node (lf 68723570745373) (lf 9372026947921477763116) (lf 68723570745373) (lf 68723570745373)) (node (lf 663585) (lf 8486466160781729382484) (lf 663585) (lf 663585)) (node (lf 3244337) (lf 7969714097152671875092) (lf 3244337) (lf 3244337))) (node (node (lf 2214846481) (lf 112155421147164) (lf 2214846481) (lf 2214846481)) (node (lf 4899528773) (lf 139646433427502) (lf 4899528773) (lf 4899528773)) (node (lf 2056363) (lf 138002668584986) (lf 2056363) (lf 2056363)) (node (lf 3539303) (lf 990906277297782806) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 855785088431357978) (lf 155659)) (node (lf 99517145063587) (lf 116556286296092) (lf 99517145063587) (lf 99517145063587)) (node (lf 1663051) (lf 9371864822732938641460) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 96765278126128) (lf 7584211047) (lf 7584211047))) (node (node (lf 9597722763) (lf 837764097616855084) (lf 972867685371576356) (lf 9597722763)) (node (lf 97318390243469) (lf 7896044219945569435678) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 1080981565829988406) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 6789122472035066576908) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013723795) (lf 138547391594574) (lf 972885277557686332) (lf 12013723795)) (node (lf 1098977826827436180) (lf 918828887084285996) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441764553) (lf 9298113888429124780108) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244301) (lf 747675607495917582) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 94566053412892) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564833) (lf 131948911968302) (lf 1564833) (lf 1564833)) (node (lf 108203214782563847118798886) (lf 9371927891819419615318) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424579) (lf 936830091722719252) (lf 3424579) (lf 3424579)))) (node (node (node (lf 1335443) (lf 3506557) (lf 1044949469739221018) (lf 1335443)) (node (lf 92370185240710) (lf 1135039055815114780) (lf 92370185240710) (lf 92370185240710)) (node (lf 12248998395249496195084) (lf 9298122882434240004148) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129454063665) (lf 138002668585020) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552868493) (lf 126452763508782) (lf 972868784883204134) (lf 112711552868493)) (node (lf 91277957943850287122169870) (lf 963857187447881758) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308436063486623764) (lf 1144052852273938486) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 66527500640313) (lf 7010591487311040937996) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 954862087049461892) (lf 117655797940229) (lf 990910679236673616) (lf 954862087049461892)) (node (lf 66524279136281) (lf 9371783753541599313964) (lf 66524279136281) (lf 66524279136281)) (node (lf 137453652033738) (lf 9372081008709192351820) (lf 137453652033738) (lf 137453652033738)) (node (lf 3277079) (lf 7231979438893234110478) (lf 3277079) (lf 3277079))) (node (node (lf 18144022421519) (lf 98961281417244) (lf 18144022421519) (lf 18144022421519)) (node (lf 46734412161093) (lf 1144026463994478638) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196226605859799080) (lf 9372081016405773746266) (lf 13282196226605859799080) (lf 13282196226605859799080)) (node (lf 3490125) (lf 6125039690877872898070) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1171591) (lf 102263641554972) (lf 7674674284960909033504) (lf 1171591)) (node (lf 11879653543) (lf 86865042849822) (lf 11879653543) (lf 11879653543)) (node (lf 8117504253868195217548) (lf 954865381221548086) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8892402629997261095088) (lf 6051171644292049518604) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 79174434898054) (lf 1144013270459334708) (lf 972874282441343024) (lf 79174434898054)) (node (lf 1466419) (lf 8855401012569777553438) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 7896161328929044070458) (lf 134705007206549) (lf 134705007206549)) (node (lf 1711436586065756220) (lf 6051198666989325418510) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 963857191877664902) (lf 1135039056419192944) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 137451705688242) (lf 954857687056285740) (lf 137451705688242) (lf 137451705688242)) (node (lf 1040463) (lf 119854821228622) (lf 1040463) (lf 1040463)) (node (lf 3260711) (lf 792714901499101204) (lf 3260711) (lf 3260711))) (node (node (lf 88521357582479) (lf 138546787041308) (lf 88521357582479) (lf 88521357582479)) (node (lf 98530627489893313900199942) (lf 117655797940270) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811083) (lf 1130517865612050452) (lf 811083) (lf 811083)) (node (lf 3473755) (lf 828744798835245078) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1187973) (lf 810734803405406238) (lf 7674737335355692335136) (lf 1187973)) (node (lf 11611234443) (lf 810734802398773278) (lf 11611234443) (lf 11611234443)) (node (lf 101553901283135817486237712) (lf 117653516173366) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056439) (lf 8559955859918876213260) (lf 2056439) (lf 2056439))) (node (node (lf 11879456911) (lf 954875280114745420) (lf 1044956071641022512) (lf 11879456911)) (node (lf 33538661720085) (lf 1144001175227400222) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 1035930176930496570) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195139) (lf 720654007852548110) (lf 3195139) (lf 3195139))) (node (node (lf 14563877015) (lf 954849988058529820) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705591) (lf 98959670804526) (lf 69823216705591) (lf 69823216705591)) (node (lf 811075) (lf 9371909876321398472788) (lf 811075) (lf 811075)) (node (lf 3424565) (lf 7010501419716539875348) (lf 3424565) (lf 3424565))) (node (node (lf 88521290481808) (lf 1080976068271767580) (lf 88521290481808) (lf 88521290481808)) (node (lf 5436416069) (lf 963869282075590708) (lf 5436416069) (lf 5436416069)) (node (lf 8389533805) (lf 87967574491168) (lf 8389533805) (lf 8389533805)) (node (lf 3309929) (lf 855771894291628058) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 118753161871386) (lf 548899)) (node (lf 99517413531813) (lf 1035945568885194780) (lf 99517413531813) (lf 99517413531813)) (node (lf 5167996939) (lf 1080962874132250676) (lf 5167996939) (lf 5167996939)) (node (lf 8523735143) (lf 972874283179769904) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624270987) (lf 981879285692973100) (lf 7969930278730879074340) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 837756400163045406) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698602707) (lf 1035947767908483126) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 990879888347234316) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509587) (lf 981901275925528660) (lf 120960238354492) (lf 46731190509587)) (node (lf 34638441930791) (lf 981879282806997036) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311374647448) (lf 963882478497087564) (lf 119311374647448) (lf 119311374647448)) (node (lf 3244303) (lf 990883187016384526) (lf 3244303) (lf 3244303))) (node (node (lf 33537051025429) (lf 102258474074140) (lf 33537051025429) (lf 33537051025429)) (node (lf 1450145) (lf 918836583665713198) (lf 1450145) (lf 1450145)) (node (lf 135805324288167) (lf 1080981566367072342) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260741) (lf 7674701299961603538964) (lf 3260741) (lf 3260741)))) (node (node (node (lf 106501) (lf 3408255) (lf 7674593220167616217120) (lf 106501)) (node (lf 1384489) (lf 1144052852273938460) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 981883682867068980) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312604388730732592) (lf 16846127164) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 918828891447050372) (lf 139646903238702) (lf 990896382766727206) (lf 918828891447050372)) (node (lf 62125695688749) (lf 86869472296990) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307530437) (lf 8855355991966666555450) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872496542763149099064) (lf 936825693676208140) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 84022336846697872777953286) (lf 1080983766262743130) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11511308765289616048152) (lf 918828890037256236) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139103053717709) (lf 1080980466318344270) (lf 139103053717709) (lf 139103053717709)) (node (lf 3244315) (lf 990896381156114446) (lf 3244315) (lf 3244315))) (node (node (lf 2214846479) (lf 98964099989532) (lf 2214846479) (lf 2214846479)) (node (lf 11953868503918762827780) (lf 126450682937390) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 132506789404873) (lf 1135039055815180400) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375445) (lf 7010483406417541988374) (lf 3375445) (lf 3375445)))) (node (node (node (lf 204817) (lf 126452897726492) (lf 855771894291857440) (lf 204817)) (node (lf 12416524453) (lf 963857187447619614) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898083468) (lf 102262634922038) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958515) (lf 7010402336126691033100) (lf 958515) (lf 958515))) (node (node (lf 1140973581) (lf 8926462006) (lf 7969849220534656024624) (lf 1140973581)) (node (lf 3691405347) (lf 8486484145493424947230) (lf 3691405347) (lf 3691405347)) (node (lf 9002984002601856041108) (lf 9371900854828492554298) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980484317) (lf 666610814203101198) (lf 16980484317) (lf 16980484317))) (node (node (lf 2214797335) (lf 138547525812344) (lf 2214797335) (lf 2214797335)) (node (lf 33539064504349) (lf 9371909854331165917228) (lf 33539064504349) (lf 33539064504349)) (node (lf 6107619359) (lf 126451891093582) (lf 6107619359) (lf 6107619359)) (node (lf 3440941) (lf 936830091722440724) (lf 3440941) (lf 3440941))) (node (node (lf 855771900802154638) (lf 954865381221548060) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 118210990497987) (lf 1080983764853276718) (lf 118210990497987) (lf 118210990497987)) (node (lf 1958125) (lf 82470016352278) (lf 1958125) (lf 1958125)) (node (lf 3440993) (lf 855766396733718550) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1253521) (lf 963857190736281630) (lf 8560226086891635212320) (lf 1253521)) (node (lf 1417261) (lf 918821190502891550) (lf 1417261) (lf 1417261)) (node (lf 114912656949392) (lf 8053702710) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056371) (lf 675616913946230796) (lf 2056371) (lf 2056371))) (node (node (lf 14026940557) (lf 112159112495180) (lf 120958627577912) (lf 14026940557)) (node (lf 93091568007182266614972436) (lf 94566053429292) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 972895731106496662) (lf 9298239979323086733370) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3416479) (lf 78069352316942) (lf 3416479) (lf 3416479))) (node (node (lf 12416458905) (lf 1080950779503951900) (lf 12416458905) (lf 12416458905)) (node (lf 34638307647519) (lf 963869282075574318) (lf 34638307647519) (lf 34638307647519)) (node (lf 16443580613) (lf 9371927890719907987540) (lf 16443580613) (lf 16443580613)) (node (lf 3506487) (lf 747678906030800916) (lf 3506487) (lf 3506487))) (node (node (lf 11476967587) (lf 116553870327836) (lf 11476967587) (lf 11476967587)) (node (lf 7047094345) (lf 837768491972378676) (lf 7047094345) (lf 7047094345)) (node (lf 8389500973) (lf 1130512368859136032) (lf 8389500973) (lf 8389500973)) (node (lf 3457387) (lf 1044923081459761178) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 972881979022753818) (lf 1335429)) (node (lf 6641602578041397330052) (lf 1144031961552699420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758980235) (lf 7896161325630509187124) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 972878681226281016) (lf 8523735087) (lf 8523735087))) (node (node (lf 42333143965709) (lf 1144008872278605868) (lf 990888686185218086) (lf 42333143965709)) (node (lf 26941189349415) (lf 7822338308443889827870) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698569875) (lf 1144034160575987766) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 7010510422517748121612) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840614172431630340) (lf 1080980467727859796) (lf 7969930293024530235454) (lf 83418980840614172431630340)) (node (lf 65424767508503) (lf 1144008871808253996) (lf 65424767508503) (lf 65424767508503)) (node (lf 1794139) (lf 8855419052257054507084) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 7674638246268285353998) (lf 3178773) (lf 3178773))) (node (node (lf 33537319477261) (lf 126450682675228) (lf 33537319477261) (lf 33537319477261)) (node (lf 97322144410151951708749891) (lf 1035930175722176558) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1071984270166769830) (lf 1144031961552978006) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3211591) (lf 990910675210141716) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155205) (lf 3539327) (lf 792721499374354464) (lf 1155205)) (node (lf 7046766631) (lf 6862963501421172195358) (lf 7046766631) (lf 7046766631)) (node (lf 121509793849485) (lf 9371981916323250487348) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194289) (lf 1130517868833275972) (lf 16175194289) (lf 16175194289))) (node (node (lf 43433863667727) (lf 98964972617780) (lf 1044956070969933862) (lf 43433863667727)) (node (lf 11879686313) (lf 8043735266125826129950) (lf 11879686313) (lf 11879686313)) (node (lf 121510599237829) (lf 954865381221711930) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007675) (lf 7674701295563557027852) (lf 1007675) (lf 1007675))) (node (node (lf 84023517546408279781031942) (lf 1144034161180262490) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 1080958476085739564) (lf 1531963) (lf 1531963)) (node (lf 138553297895628) (lf 981902372551442510) (lf 138553297895628) (lf 138553297895628)) (node (lf 3424547) (lf 990900779202691086) (lf 3424547) (lf 3424547))) (node (node (lf 2080595991) (lf 112155286749212) (lf 2080595991) (lf 2080595991)) (node (lf 14295802051) (lf 139646433083438) (lf 14295802051) (lf 14295802051)) (node (lf 1080992019110232232) (lf 16845135932) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3490133) (lf 8560009908611962896406) (lf 3490133) (lf 3490133)))) (node (node (node (lf 598041) (lf 138546786828293) (lf 972865486348320800) (lf 598041)) (node (lf 15637881001) (lf 1134993975837835294) (lf 15637881001) (lf 15637881001)) (node (lf 5302181903) (lf 954875276826345526) (lf 5302181903) (lf 5302181903)) (node (lf 811091) (lf 666609712409772044) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 102263507501114) (lf 7969876242132420296752) (lf 2214731789)) (node (lf 12550824099) (lf 9371927861033094037534) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587207) (lf 9298122885732774887482) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783935) (lf 675618011176157198) (lf 17114783935) (lf 17114783935))) (node (node (lf 3825410069) (lf 1144052852877934716) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860061) (lf 9371927868729675431980) (lf 68723570860061) (lf 68723570860061)) (node (lf 5839118367) (lf 1144046255204073550) (lf 5839118367) (lf 5839118367)) (node (lf 3440943) (lf 6789122476433113088020) (lf 3440943) (lf 3440943))) (node (node (lf 855771900802154638) (lf 1080966172666970140) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1035937878814244998) (lf 1080990361923141678) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056431) (lf 137999446966298) (lf 2056431) (lf 2056431)) (node (lf 3359079) (lf 120956345876502) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1646745) (lf 1080950781048127518) (lf 792723698397610020) (lf 1646745)) (node (lf 26941055082509) (lf 981871586225602590) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080978823225868432) (lf 981901273039798326) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389599349) (lf 720652908340920332) (lf 8389599349) (lf 8389599349))) (node (node (lf 1204243) (lf 1144026464598868044) (lf 7969930289725995352120) (lf 1204243)) (node (lf 99517816152213) (lf 7527082324569524437036) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108003719927611542) (lf 9372080998813587701818) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178761) (lf 6493974567954688507918) (lf 3178761) (lf 3178761))) (node (node (lf 50029859676187) (lf 810742494416699420) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 1144013269854748718) (lf 12819325087) (lf 12819325087)) (node (lf 134156258181316) (lf 9298239993616737894484) (lf 134156258181316) (lf 134156258181316)) (node (lf 3309881) (lf 7010555462912068419604) (lf 3309881) (lf 3309881))) (node (node (lf 12013887651) (lf 131948912164892) (lf 12013887651) (lf 12013887651)) (node (lf 14564270279) (lf 8855274923874838855732) (lf 14564270279) (lf 14564270279)) (node (lf 16175177901) (lf 138003474546720) (lf 16175177901) (lf 16175177901)) (node (lf 3408241) (lf 120957419438106) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 548869) (lf 3539313) (lf 936845484885409818) (lf 548869)) (node (lf 10773132748219717271556) (lf 981901273039798300) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14564335817) (lf 7896125296833490157620) (lf 14564335817) (lf 14564335817)) (node (lf 16980484269) (lf 91266109374502) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812045835) (lf 1144001175831429150) (lf 990893084097576996) (lf 1812045835)) (node (lf 90673421238059478307651596) (lf 1144001175226859550) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5704933395) (lf 1144030862041055286) (lf 5704933395) (lf 5704933395)) (node (lf 7852433461) (lf 120955674509324) (lf 7852433461) (lf 7852433461))) (node (node (lf 10134659219) (lf 131950455947342) (lf 972881979022753852) (lf 10134659219)) (node (lf 1098979476296319140) (lf 9297969755648862617644) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120901717) (lf 1144026463994495052) (lf 8120901717) (lf 8120901717)) (node (lf 3326217) (lf 990879888481452046) (lf 3326217) (lf 3326217))) (node (node (lf 50031738707979) (lf 981879282806915100) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819308705) (lf 117653515976750) (lf 12819308705) (lf 12819308705)) (node (lf 1892455) (lf 8855419057754612645974) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 7674674278363839266836) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3416479) (lf 1044943972181000218) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 1144034160575987740) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 8486466143189543338036) (lf 42336231399437) (lf 42336231399437)) (node (lf 139654084813030) (lf 108858295500860) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 81000834017453136398098436) (lf 8926117934) (lf 8560118003799113007142) (lf 81000834017453136398098436)) (node (lf 34637770743823) (lf 9298077834343338311710) (lf 34637770743823) (lf 34637770743823)) (node (lf 64327403610133) (lf 1144046255204073526) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114783975) (lf 7674638245168773726220) (lf 17114783975) (lf 17114783975))) (node (node (lf 810731505810817156) (lf 1035945568885194759) (lf 1044956072580546622) (lf 810731505810817156)) (node (lf 1515577) (lf 8855274919476792344620) (lf 1515577) (lf 1515577)) (node (lf 137453719216338) (lf 1080976068808933452) (lf 137453719216338) (lf 137453719216338)) (node (lf 3162391) (lf 936826793187835918) (lf 3162391) (lf 3162391))) (node (node (lf 18144022454287) (lf 98959670804508) (lf 18144022454287) (lf 18144022454287)) (node (lf 14161600707) (lf 112155421147182) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642313) (lf 9372026973210245202010) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391821) (lf 855766396733440022) (lf 3391821) (lf 3391821)))) (node (node (node (lf 188423) (lf 9060139036) (lf 990888685782564896) (lf 188423)) (node (lf 7046832169) (lf 9297933719155262193694) (lf 7046832169) (lf 7046832169)) (node (lf 121509793800333) (lf 9372080995515052818484) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145137) (lf 120960238510160) (lf 16175145137) (lf 16175145137))) (node (node (lf 81605370723245044522893318) (lf 98964972961844) (lf 882802288551755824) (lf 81605370723245044522893318)) (node (lf 16174686377) (lf 9371900839435329765406) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771093) (lf 102262635085882) (lf 134704738771093) (lf 134704738771093)) (node (lf 2072701) (lf 990906276626694156) (lf 2072701) (lf 2072701))) (node (node (lf 711652314142883974) (lf 1144040758115811430) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 94905178115550791936065562) (lf 8043735273822407524396) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 712783) (lf 1144031961552699470) (lf 712783) (lf 712783)) (node (lf 3162407) (lf 7010438369321756573716) (lf 3162407) (lf 3162407))) (node (node (lf 2080563215) (lf 126450682740764) (lf 2080563215) (lf 2080563215)) (node (lf 7822338331541218279556) (lf 1144030862041055278) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909411) (lf 81370504724500) (lf 909411) (lf 909411)) (node (lf 3342681) (lf 792716001816215574) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1253511) (lf 774706006386376734) (lf 990896382364074016) (lf 1253511)) (node (lf 3959808043) (lf 810734799580200990) (lf 3959808043) (lf 3959808043)) (node (lf 7583965263) (lf 112158239719478) (lf 7583965263) (lf 7583965263)) (node (lf 2056437) (lf 7674512144379207122956) (lf 2056437) (lf 2056437))) (node (node (lf 5436219409) (lf 1135009369605242938) (lf 990906279042613296) (lf 5436219409)) (node (lf 33538930286613) (lf 9298239963929923944478) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748119) (lf 9298140900131284402234) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072817) (lf 7010438366023221690382) (lf 2072817) (lf 2072817))) (node (node (lf 10268893333) (lf 837756396002066460) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 1135001672419835948) (lf 1564735) (lf 1564735)) (node (lf 5973352481) (lf 8855401042256591503444) (lf 5973352481) (lf 5973352481)) (node (lf 3309873) (lf 990879888884105236) (lf 3309873) (lf 3309873))) (node (node (lf 10625473221738958618640) (lf 954875276826345500) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5436416071) (lf 1144052852273938478) (lf 5436416071) (lf 5436416071)) (node (lf 1663147) (lf 16846127130) (lf 1663147) (lf 1663147)) (node (lf 3178857) (lf 792721498568917018) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 286731) (lf 3506547) (lf 120958627545114) (lf 286731)) (node (lf 99517413499043) (lf 1135023662652096540) (lf 99517413499043) (lf 99517413499043)) (node (lf 5302231115) (lf 963869282075787316) (lf 5302231115) (lf 5302231115)) (node (lf 8523751535) (lf 138000520937520) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476770955) (lf 918828890909671468) (lf 120957285400612) (lf 11476770955)) (node (lf 130303739076749) (lf 8043618172535514284062) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 117655797940278) (lf 14698586323) (lf 14698586323)) (node (lf 2007253) (lf 720652910220017676) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 138547525812302) (lf 936857579513495612) (lf 14161207443)) (node (lf 1098979476296204436) (lf 94563234922540) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311441764505) (lf 9371900864724097204300) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260685) (lf 7305658328797149446158) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 1135001672419213340) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416589985) (lf 8053506094) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563297027211302) (lf 1035945570093285462) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178821) (lf 972858889278554132) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 3539325) (lf 120960775290906) (lf 1597587)) (node (lf 1035920284480454790) (lf 1144046255204073500) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124497688531386380) (lf 9371909858729212428340) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312605488510992464) (lf 118753900298300) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 774698310208405636) (lf 131950321729582) (lf 120957419618342) (lf 774698310208405636)) (node (lf 91277957943849737030778894) (lf 981871586225799198) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308434414017740820) (lf 918836583800078394) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872496543863466164312) (lf 7674674273965792755724) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 954862087250813060) (lf 117656804851798) (lf 1044956073788506192) (lf 954862087250813060)) (node (lf 11511025036863824265240) (lf 918828887218683948) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733455565) (lf 963886874261880910) (lf 121510733455565) (lf 121510733455565)) (node (lf 3293463) (lf 7305766415188206534670) (lf 3293463) (lf 3293463))) (node (node (lf 34636831121431) (lf 981883680853491740) (lf 34636831121431) (lf 34636831121431)) (node (lf 97926090784102505085681668) (lf 116553870327854) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175145191) (lf 9298240003512342544486) (lf 16175145191) (lf 16175145191)) (node (lf 3457359) (lf 6493974572352735019030) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1237127) (lf 9060335644) (lf 7969822190140798730272) (lf 1237127)) (node (lf 12416524455) (lf 837756396002197534) (lf 12416524455) (lf 12416524455)) (node (lf 8707800064226900869260) (lf 981886979388424246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974965) (lf 6124958620587021942796) (lf 974965) (lf 974965))) (node (node (lf 86871083442310) (lf 8926117942) (lf 120958090706992) (lf 86871083442310)) (node (lf 3691421747) (lf 963857189729648670) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 8043735281518988918842) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711436586065690684) (lf 6124985643284297842702) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 963857191810515078) (lf 1144046255673950320) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 137451705688234) (lf 9371900847131911159852) (lf 137451705688234) (lf 137451705688234)) (node (lf 647199) (lf 1135026961187029070) (lf 647199) (lf 647199)) (node (lf 3309863) (lf 828743699054936084) (lf 3309863) (lf 3309863))) (node (node (lf 105014166282391) (lf 139646432886812) (lf 105014166282391) (lf 105014166282391)) (node (lf 98531217785703672605851654) (lf 1135024762163740718) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811051) (lf 120956211978260) (lf 811051) (lf 811051)) (node (lf 3539291) (lf 7010591492808599076886) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1253509) (lf 86870478733342) (lf 8560181050895361425440) (lf 1253509)) (node (lf 12550758563) (lf 9297969747952281223198) (lf 12550758563) (lf 12550758563)) (node (lf 132505178579145) (lf 119852807864374) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023635) (lf 675616911664529420) (lf 2023635) (lf 2023635))) (node (node (lf 14026940559) (lf 981896878013235276) (lf 855785088431390776) (lf 14026940559)) (node (lf 64324987297813) (lf 9372080983420424912926) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 9298194943326812946490) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260675) (lf 747675606019424270) (lf 3260675) (lf 3260675))) (node (node (lf 10805780629) (lf 963857187447488540) (lf 10805780629) (lf 10805780629)) (node (lf 34638576082975) (lf 837768490630152238) (lf 34638576082975) (lf 34638576082975)) (node (lf 811043) (lf 8855419056655101018196) (lf 811043) (lf 811043)) (node (lf 3522869) (lf 7674584206371291693076) (lf 3522869) (lf 3522869))) (node (node (lf 2617548835) (lf 112158239719452) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 981883680853508148) (lf 5973286981) (lf 5973286981)) (node (lf 7584194637) (lf 137999447195680) (lf 7584194637) (lf 7584194637)) (node (lf 3342697) (lf 936836688792256538) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 14764441626) (lf 77978150488493595035746308)) (node (lf 11611218085) (lf 1080981565829988380) (lf 11611218085) (lf 11611218085)) (node (lf 6107553867) (lf 98964100202548) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 138003474677808) (lf 7449927759) (lf 7449927759))) (node (node (lf 909820592747806859) (lf 1080958477495304236) (lf 6789194543922755797030) (lf 909820592747806859)) (node (lf 1062946280693907596) (lf 9297996769550045495326) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 1080983764853276726) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 8560009903114404757516) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801187861) (lf 981901276059746388) (lf 1044949469739221052) (lf 46732801187861)) (node (lf 34638441930775) (lf 1035922479140749356) (lf 34638441930775) (lf 34638441930775)) (node (lf 977398781112287384) (lf 9298122895628379537484) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3260687) (lf 8560036925811680657422) (lf 3260687) (lf 3260687))) (node (node (lf 33537051025421) (lf 5234868252) (lf 33537051025421) (lf 33537051025421)) (node (lf 104465954111648) (lf 102259816349742) (lf 104465954111648) (lf 104465954111648)) (node (lf 128108608413863) (lf 9298239994716249522262) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293509) (lf 7969849205141493235732) (lf 3293509) (lf 3293509)))) (node (node (node (lf 172037) (lf 3441023) (lf 7969741125347505913888) (lf 172037)) (node (lf 2751782949) (lf 774706000413687838) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301387) (lf 9298140896832749518900) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175194345) (lf 127550328954940) (lf 16175194345) (lf 16175194345))) (node (node (lf 918828891648401540) (lf 139647037456430) (lf 990906278371524646) (lf 918828891648401540)) (node (lf 11215841098488869093392) (lf 1134993975838097438) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530389) (lf 918836586618650682) (lf 119311307530389) (lf 119311307530389)) (node (lf 1024123) (lf 972854491232043020) (lf 1024123) (lf 1024123))) (node (node (lf 84023517438318590189256710) (lf 119855693889626) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416622761) (lf 9298077842039919706156) (lf 12416622761) (lf 12416622761)) (node (lf 121510666338508) (lf 116556286296142) (lf 121510666338508) (lf 121510666338508)) (node (lf 3391773) (lf 8560145012202737745934) (lf 3391773) (lf 3391773))) (node (node (lf 4228128799) (lf 1135006070465789980) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342723) (lf 131948912164910) (lf 112713432342723) (lf 112713432342723)) (node (lf 132506789404841) (lf 1144046255204139120) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391829) (lf 7674566193072293806102) (lf 3391829) (lf 3391829)))) (node (node (node (lf 335889) (lf 131950321729564) (lf 882793492458733600) (lf 335889)) (node (lf 15637749925) (lf 981871586225537054) (lf 15637749925) (lf 15637749925)) (node (lf 5436465223) (lf 1135009369000722486) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 7305550241306580729868) (lf 974947) (lf 974947))) (node (node (lf 2214731791) (lf 138547391594550) (lf 990896383437815856) (lf 2214731791)) (node (lf 12550840499) (lf 8855419026968287068190) (lf 12550840499) (lf 12550840499)) (node (lf 9003002017000365523092) (lf 8486466146488078221370) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1139548161054703836) (lf 7010429358823966933006) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3825410071) (lf 139646903238776) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860085) (lf 8855419034664868462636) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523571279) (lf 1135033558256894030) (lf 8523571279) (lf 8523571279)) (node (lf 3457325) (lf 120956211380244) (lf 3457325) (lf 3457325))) (node (node (lf 87971601760398) (lf 963872580610506780) (lf 87971601760398) (lf 87971601760398)) (node (lf 127008023060679) (lf 119854821228590) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056429) (lf 1130517865746268182) (lf 2056429) (lf 2056429)) (node (lf 3473761) (lf 891795194289553430) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1384593) (lf 981871589245796382) (lf 990910676015448096) (lf 1384593)) (node (lf 26941055131661) (lf 86866653528094) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080978823225868432) (lf 138546787237942) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1728691) (lf 7010438364923710062604) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 1135019265209892940) (lf 7674701319752812838968) (lf 11879587985)) (node (lf 93091568025196665124454420) (lf 1144008871808188460) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108004270019068054) (lf 9372026955618059157562) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3514795) (lf 855761998686928910) (lf 3514795) (lf 3514795))) (node (node (lf 14563942553) (lf 86869471903772) (lf 14563942553) (lf 14563942553)) (node (lf 69823216672815) (lf 981883680853491758) (lf 69823216672815) (lf 69823216672815)) (node (lf 16443580581) (lf 9298194957620464107604) (lf 16443580581) (lf 16443580581)) (node (lf 3522871) (lf 7010510426915794632724) (lf 3522871) (lf 3522871))) (node (node (lf 12013838499) (lf 117653516173340) (lf 12013838499) (lf 12013838499)) (node (lf 7047159881) (lf 7896044232040197341236) (lf 7047159881) (lf 7047159881)) (node (lf 7315497005) (lf 936836690067718176) (lf 7315497005) (lf 7315497005)) (node (lf 3539307) (lf 792724797103849498) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 120959030247450) (lf 1597573)) (node (lf 1368103) (lf 1035947767908483100) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 8043735278220454035508) (lf 14698504387) (lf 14698504387)) (node (lf 7449731119) (lf 138003474743352) (lf 7449731119) (lf 7449731119))) (node (node (lf 42334217805837) (lf 1144008872412823596) (lf 8560081975002093977638) (lf 42334217805837)) (node (lf 26941189349391) (lf 7896125284738862252062) (lf 26941189349391) (lf 26941189349391)) (node (lf 1744981) (lf 1080990361923141686) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 7674593209172499939340) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980840616371656237060) (lf 1080980467862077524) (lf 990906279982137406) (lf 83418980840616371656237060)) (node (lf 34638307581975) (lf 7527109346167288709164) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586587) (lf 981896877006602316) (lf 6107586587) (lf 6107586587)) (node (lf 3195157) (lf 990888684574605326) (lf 3195157) (lf 3195157))) (node (node (lf 33537050976269) (lf 131948911902748) (lf 33537050976269) (lf 33537050976269)) (node (lf 13356277955) (lf 1080966172666970158) (lf 13356277955) (lf 13356277955)) (node (lf 1108013067185733798) (lf 9372081014206750490710) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3227975) (lf 720658405899059222) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1220741) (lf 86870478536732) (lf 7010555469509138186272) (lf 1220741)) (node (lf 3288670245) (lf 774706002561171486) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301381) (lf 1080962874669400116) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177961) (lf 138003474841668) (lf 16175177961) (lf 16175177961))) (node (node (lf 81604190059559036492267526) (lf 954862085975212084) (lf 828759092486406192) (lf 81604190059559036492267526)) (node (lf 132503030833321) (lf 8486457123895660675102) (lf 132503030833321) (lf 132503030833321)) (node (lf 134705007239381) (lf 963872580610670650) (lf 134705007239381) (lf 134705007239381)) (node (lf 2072827) (lf 7969849200743446724620) (lf 2072827) (lf 2072827))) (node (node (lf 87421443301523) (lf 1080990361923141637) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638710399003) (lf 94566053691436) (lf 34638710399003) (lf 34638710399003)) (node (lf 745559) (lf 1035945568885194830) (lf 745559) (lf 745559)) (node (lf 3178789) (lf 990906276760911886) (lf 3178789) (lf 3178789))) (node (node (lf 34636696870927) (lf 5234933788) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111747322053) (lf 981901273039798318) (lf 117111747322053) (lf 117111747322053)) (node (lf 909421) (lf 76972458213388) (lf 909421) (lf 909421)) (node (lf 3539285) (lf 747680005542428694) (lf 3539285) (lf 3539285)))) (node (node (node (lf 598057) (lf 138547391594524) (lf 120957016965152) (lf 598057)) (node (lf 8560118009301034123428) (lf 1144001175226794014) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100949364581849158054887438) (lf 963882476215304246) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 811059) (lf 5903624713299868942348) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 954865384510095418) (lf 990899681972748336) (lf 3288473613)) (node (lf 12550824083) (lf 1035914783767707678) (lf 12550824083) (lf 12550824083)) (node (lf 5973401671) (lf 9371909862027747311674) (lf 5973401671) (lf 5973401671)) (node (lf 17114718399) (lf 5903633721598635327502) (lf 17114718399) (lf 17114718399))) (node (node (lf 5972893717) (lf 774706000279355420) (lf 5972893717) (lf 5972893717)) (node (lf 33538661785629) (lf 9298194935630231552044) (lf 33538661785629) (lf 33538661785629)) (node (lf 8523472927) (lf 138546787582030) (lf 8523472927) (lf 8523472927)) (node (lf 3457327) (lf 720657308266528788) (lf 3457327) (lf 3457327))) (node (node (lf 104464276177038) (lf 102262634922012) (lf 104464276177038) (lf 104464276177038)) (node (lf 8486466154191170060422) (lf 131949449314350) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958091) (lf 6644269082) (lf 1958091) (lf 1958091)) (node (lf 3408231) (lf 7674701301061115166742) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1646761) (lf 86870479274014) (lf 7674638258362913259556) (lf 1646761)) (node (lf 33538393350157) (lf 1035914782559354910) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728595) (lf 1035944469373550646) (lf 1728595) (lf 1728595)) (node (lf 8121131093) (lf 828739301008424972) (lf 8121131093) (lf 8121131093))) (node (node (lf 1543675923) (lf 117656804573262) (lf 990906279579484216) (lf 1543675923)) (node (lf 101716973625493) (lf 810742496161595436) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 963882476215320652) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 6789122473134578204686) (lf 3211529) (lf 3211529))) (node (node (lf 32437539397643) (lf 94561624227868) (lf 32437539397643) (lf 32437539397643)) (node (lf 17114325179) (lf 102258474139694) (lf 17114325179) (lf 17114325179)) (node (lf 134156258181284) (lf 9372026969911710318676) (lf 134156258181284) (lf 134156258181284)) (node (lf 3359035) (lf 7674638249566820237332) (lf 3359035) (lf 3359035))) (node (node (lf 801734203301724323) (lf 8053702684) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 15638012103) (lf 9297996781644673400884) (lf 15638012103) (lf 15638012103)) (node (lf 2072813) (lf 90166597746724) (lf 2072813) (lf 2072813)) (node (lf 3441009) (lf 1044926379994693658) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 90119) (lf 3359091) (lf 120958090608666) (lf 90119)) (node (lf 10773132750418740527108) (lf 1035944469373550620) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15638077641) (lf 8043699249423435006004) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 936839988602601510) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812062219) (lf 94566925844524) (lf 855774093315112996) (lf 1812062219)) (node (lf 90673421238057828838834188) (lf 7527109338470707314718) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839151171) (lf 981902372551442486) (lf 5839151171) (lf 5839151171)) (node (lf 2072821) (lf 1044912086343434252) (lf 2072821) (lf 2072821))) (node (node (lf 12013707411) (lf 8926462030) (lf 120959030247484) (lf 12013707411)) (node (lf 1098979476296319124) (lf 9371756731943835041836) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8120901657) (lf 7896161338824648720460) (lf 8120901657) (lf 8120901657)) (node (lf 3178765) (lf 738668408241160206) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 1035922479140667420) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564857) (lf 119852807667758) (lf 1564857) (lf 1564857)) (node (lf 57731273252903) (lf 981902374564741206) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 990893083023835156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3441021) (lf 972891874627551258) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1135033558256893980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 8855401024664405458996) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 138001997414460) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787531) (lf 116557158711342) (lf 855775192826740774) (lf 112709673787531)) (node (lf 34637770711055) (lf 9371864810638310735902) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308436063486623812) (lf 138546787582006) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114783959) (lf 990888684440387596) (lf 17114783959) (lf 17114783959))) (node (node (lf 954846693886673028) (lf 1035945571099918422) (lf 7674737355146901635140) (lf 954846693886673028)) (node (lf 66524279136309) (lf 837764096744439852) (lf 66524279136309) (lf 66524279136309)) (node (lf 137453719216330) (lf 9372026965513663807564) (lf 137453719216330) (lf 137453719216330)) (node (lf 3211543) (lf 972855590743670798) (lf 3211543) (lf 3211543))) (node (node (lf 34636831121435) (lf 837768490630152220) (lf 34636831121435) (lf 34636831121435)) (node (lf 945866985711370435) (lf 981896874993221678) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 13282160193960348811304) (lf 1135026961187274842) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3440973) (lf 936831191234068502) (lf 3440973) (lf 3440973)))) (node (node (node (lf 319495) (lf 102258473926661) (lf 8560081971703559094304) (lf 319495)) (node (lf 7046897705) (lf 9371720695450234617886) (lf 7046897705) (lf 7046897705)) (node (lf 130306960629901) (lf 918836583665713206) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789224625) (lf 138003474939984) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 711647915559436422) (lf 1144013270325116980) (lf 891809487940714544) (lf 711647915559436422)) (node (lf 16174686353) (lf 8043744273325080887326) (lf 16174686353) (lf 16174686353)) (node (lf 134705007206597) (lf 1135009369000886330) (lf 134705007206597) (lf 134705007206597)) (node (lf 1711436586065756268) (lf 8560226075896518934540) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7895918115861830975622) (lf 131950321795184) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124557991190806554) (lf 8486457131592242069548) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1040471) (lf 1035947767908483150) (lf 1040471) (lf 1040471)) (node (lf 3211559) (lf 7674521155976508391444) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 131948911968284) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 981902372551442478) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 137998641889300) (lf 909387) (lf 909387)) (node (lf 3359067) (lf 7674638250666331865110) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1384583) (lf 86870478667806) (lf 7674728328156437577760) (lf 1384583)) (node (lf 11611234467) (lf 7822230222052832739358) (lf 11611234467) (lf 11611234467)) (node (lf 7583965261) (lf 1144026463994478646) (lf 7583965261) (lf 7583965261)) (node (lf 2007251) (lf 7969660049559096819724) (lf 2007251) (lf 2007251))) (node (node (lf 9731956877) (lf 1135009369739460666) (lf 8560226095687728234544) (lf 9731956877)) (node (lf 31339638464533) (lf 9372026940224896368670) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 9371927876426256826426) (lf 135804250415303) (lf 135804250415303)) (node (lf 17047716080) (lf 7674521152677973508110) (lf 17047716080) (lf 17047716080))) (node (node (lf 10805780631) (lf 918821190502694940) (lf 10805780631) (lf 10805780631)) (node (lf 34638576148527) (lf 1144008871808794668) (lf 34638576148527) (lf 34638576148527)) (node (lf 193519952724000) (lf 963886876543598676) (lf 193519952724000) (lf 193519952724000)) (node (lf 3326257) (lf 8560009907512451268628) (lf 3326257) (lf 3326257))) (node (node (lf 10805829785) (lf 963882476215304220) (lf 10805829785) (lf 10805829785)) (node (lf 5973286983) (lf 837768490630168628) (lf 5973286983) (lf 5973286983)) (node (lf 1126030764565676202) (lf 1130500274231050272) (lf 1126030764565676202) (lf 1126030764565676202)) (node (lf 3211625) (lf 828750296124751898) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 104457765879834) (lf 548875)) (node (lf 11611185315) (lf 1144030862041055260) (lf 11611185315) (lf 11611185315)) (node (lf 5167996995) (lf 981883680853704756) (lf 5167996995) (lf 5167996995)) (node (lf 7584211023) (lf 936845486160740400) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 94566926106668) (lf 7674701308757696561188) (lf 13624254603)) (node (lf 792728653582860428) (lf 8486340030305348829214) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 1135024762163740726) (lf 14295916739) (lf 14295916739)) (node (lf 2007221) (lf 7674566187574735667212) (lf 2007221) (lf 2007221))) (node (node (lf 945853788350218387) (lf 139646903238734) (lf 972886377069330492) (lf 945853788350218387)) (node (lf 31339772796967) (lf 954857684640120876) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311374647496) (lf 8486466156383682871372) (lf 119311374647496) (lf 119311374647496)) (node (lf 3162383) (lf 7674593210272011567118) (lf 3162383) (lf 3162383))) (node (node (lf 33537319477275) (lf 1144008871808172060) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515697) (lf 138546787041326) (lf 1515697) (lf 1515697)) (node (lf 131407277777095) (lf 9298194958719975735382) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195205) (lf 120956211658772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 3359103) (lf 747685503100567584) (lf 1597603)) (node (lf 126455112851590) (lf 138546787581980) (lf 126455112851590) (lf 126455112851590)) (node (lf 12249124496039062568972) (lf 8486484157588052852788) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312605488510992432) (lf 138003205521468) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 918813498284261508) (lf 8926461998) (lf 1044926379994873894) (lf 918813498284261508)) (node (lf 1450033) (lf 1035914782559551518) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486509076) (lf 7896125300132025040954) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 13872496543863466164280) (lf 990893082486964236) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237015) (lf 1135024762902249558) (lf 1237015) (lf 1237015)) (node (lf 94300641405253634983526424) (lf 7822338316140471222316) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 139103053766869) (lf 981901273039798350) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326231) (lf 7674701296663068655630) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 1035926877187244060) (lf 2214846487) (lf 2214846487)) (node (lf 11953832472922519257092) (lf 117653516173358) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257865) (lf 9372026979807314968678) (lf 15638257865) (lf 15638257865)) (node (lf 3260753) (lf 6789122477532624715798) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1368199) (lf 116553869918215) (lf 990893083829141536) (lf 1368199)) (node (lf 15637749927) (lf 86866653462558) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132620) (lf 1035930175722176566) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958563) (lf 6493893502061884063756) (lf 958563) (lf 958563))) (node (node (lf 86871016292486) (lf 116557158711350) (lf 1044931877553012784) (lf 86871016292486)) (node (lf 3959857203) (lf 9298122870339612098590) (lf 3959857203) (lf 3959857203)) (node (lf 8117540287063797563540) (lf 8486457139288823463994) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14020088513050675347516) (lf 6493920524759159963662) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1253401) (lf 1144046255808168048) (lf 1253401) (lf 1253401)) (node (lf 137451504287914) (lf 8855401020266358947884) (lf 137451504287914) (lf 137451504287914)) (node (lf 1040415) (lf 1144034160575987790) (lf 1040415) (lf 1040415)) (node (lf 3375405) (lf 81367887200276) (lf 3375405) (lf 3375405))) (node (node (lf 105014166282383) (lf 918836583665713180) (lf 105014166282383) (lf 105014166282383)) (node (lf 98531217821732469624815622) (lf 1144031961552699438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 614443) (lf 138003474448404) (lf 614443) (lf 614443)) (node (lf 3318163) (lf 7674674279463350894614) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1384581) (lf 837756401169678366) (lf 7969930276531855818784) (lf 1384581)) (node (lf 12550758539) (lf 9371756724247253647390) (lf 12550758539) (lf 12550758539)) (node (lf 132505178579089) (lf 126450682937398) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 5903633720499123699724) (lf 2023603) (lf 2023603))) (node (node (lf 10805715085) (lf 1035940071326973957) (lf 936849882932019256) (lf 10805715085)) (node (lf 93091568025198314593337380) (lf 94561624244268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 9371981919621785370682) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293443) (lf 792711602964217870) (lf 3293443) (lf 3293443))) (node (node (lf 12416393365) (lf 981871586225405980) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705583) (lf 98961281417262) (lf 69823216705583) (lf 69823216705583)) (node (lf 15906709701) (lf 981901275053113428) (lf 15906709701) (lf 15906709701)) (node (lf 3359031) (lf 990882087907393556) (lf 3359031) (lf 3359031))) (node (node (lf 87650737709102135901454371) (lf 1135019264605519900) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7047028805) (lf 1135006070465806388) (lf 7047028805) (lf 7047028805)) (node (lf 7584194605) (lf 1130507970812559392) (lf 7584194605) (lf 7584194605)) (node (lf 3359083) (lf 972865486348091418) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 127550328635418) (lf 1138821)) (node (lf 12148088997) (lf 117655797940252) (lf 12148088997) (lf 12148088997)) (node (lf 13758980291) (lf 1135006070466002996) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 101161714024504) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 94566926450732) (lf 792724797909237798) (lf 1155085)) (node (lf 1062944631225090188) (lf 9371783745845017919518) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 119854821228598) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 7231862344203410636812) (lf 8121147495) (lf 8121147495))) (node (node (lf 83417800140907063963435012) (lf 1035944469373550597) (lf 120960775290940) (lf 83417800140907063963435012)) (node (lf 65425170178103) (lf 1080958476085542956) (lf 65425170178103) (lf 65425170178103)) (node (lf 119311374549144) (lf 9371909871923351961676) (lf 119311374549144) (lf 119311374549144)) (node (lf 3293455) (lf 792711603769704462) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 117653515911196) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 954865381221548078) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365787996358) (lf 9372026971011221946454) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3342661) (lf 990896381558767636) (lf 3342661) (lf 3342661)))) (node (node (node (lf 303109) (lf 3473791) (lf 8560036935707285307424) (lf 303109)) (node (lf 3288670247) (lf 6641602572536254922782) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082829) (lf 9371927873127721943092) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192074449) (lf 1130517868430622782) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1171471) (lf 98964972421172) (lf 8560226090190170095654) (lf 1171471)) (node (lf 11216124826914795094032) (lf 1144001175227056158) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510330785989) (lf 9298077849736501100602) (lf 121510330785989) (lf 121510330785989)) (node (lf 1040507) (lf 120955674787852) (lf 1040507) (lf 1040507))) (node (node (lf 84023517546404981246148614) (lf 1144034161046044762) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 9371864818334892130348) (lf 12416622745) (lf 12416622745)) (node (lf 138553297944788) (lf 1135023662652096590) (lf 138553297944788) (lf 138553297944788)) (node (lf 3211553) (lf 7305793436785970806798) (lf 3211553) (lf 3211553))) (node (node (lf 17044242358287) (lf 1144013269854748700) (lf 17044242358287) (lf 17044242358287)) (node (lf 117111747289283) (lf 8053702702) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175145161) (lf 9372081028500401651824) (lf 16175145161) (lf 16175145161)) (node (lf 3424597) (lf 7969714098252183502870) (lf 3424597) (lf 3424597)))) (node (node (node (lf 598033) (lf 131950455947292) (lf 891800691847692320) (lf 598033)) (node (lf 12416589993) (lf 1035914782559289374) (lf 12416589993) (lf 12416589993)) (node (lf 44535523106831) (lf 1144016568389681206) (lf 44535523106831) (lf 44535523106831)) (node (lf 974931) (lf 7674485122781442850828) (lf 974931) (lf 974931))) (node (node (lf 3288473615) (lf 138547525812278) (lf 8560145030894435418160) (lf 3288473615)) (node (lf 12148170915) (lf 981871588239163422) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834291348) (lf 8855401027962940342330) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2089087) (lf 7674512145478718750734) (lf 2089087) (lf 2089087))) (node (node (lf 5972893719) (lf 139647037456504) (lf 5972893719) (lf 5972893719)) (node (lf 33539064438813) (lf 981879284820557868) (lf 33539064438813) (lf 33539064438813)) (node (lf 6107553823) (lf 131949449314382) (lf 6107553823) (lf 6107553823)) (node (lf 3522861) (lf 6125039689778361270292) (lf 3522861) (lf 3522861))) (node (node (lf 104464343359638) (lf 981886979388424220) (lf 104464343359638) (lf 104464343359638)) (node (lf 127008023044291) (lf 1135026961187029038) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941707) (lf 120956346195990) (lf 1941707) (lf 1941707)) (node (lf 3490145) (lf 936831191234347030) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1646737) (lf 1035914784774340638) (lf 1044956070567280672) (lf 1646737)) (node (lf 24741897609229) (lf 954849988058726430) (lf 24741897609229) (lf 24741897609229)) (node (lf 131955422757008) (lf 139646433083446) (lf 131955422757008) (lf 131955422757008)) (node (lf 1126035163149123762) (lf 7674521151578461880332) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 14027071633) (lf 1144026464464650316) (lf 7969849224932702535736) (lf 14027071633)) (node (lf 101716973740197) (lf 810742494550982700) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 1135009369001230394) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 120955808727054) (lf 3547567) (lf 3547567))) (node (node (lf 14564139161) (lf 1134993975837704220) (lf 14564139161) (lf 14564139161)) (node (lf 69823216672799) (lf 1080962874132037678) (lf 69823216672799) (lf 69823216672799)) (node (lf 15637979301) (lf 9371981933915436531796) (lf 15637979301) (lf 15637979301)) (node (lf 3227961) (lf 6789194534027151147028) (lf 3227961) (lf 3227961))) (node (node (lf 11476983971) (lf 119852807864348) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 8043618184630142189620) (lf 13490512069) (lf 13490512069)) (node (lf 1974509) (lf 1130517866417356832) (lf 1974509) (lf 1974509)) (node (lf 3285391) (lf 91263491948570) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1044939574134423578) (lf 1138823)) (node (lf 56628540153895) (lf 1080983764853276700) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698504331) (lf 8855392017465150701620) (lf 14698504331) (lf 14698504331)) (node (lf 16175194343) (lf 104460248924220) (lf 16175194343) (lf 16175194343))) (node (node (lf 80999653353768227677749252) (lf 98964972404782) (lf 828753594928267302) (lf 80999653353768227677749252)) (node (lf 34637904994343) (lf 8043699237328807100446) (lf 34637904994343) (lf 34637904994343)) (node (lf 48933972369429) (lf 126451891093558) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800631) (lf 6789194529629104635916) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516071190675) (lf 116557159006292) (lf 8560226103384309628990) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 837764093925867564) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388194831515674) (lf 9298140910026889052236) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277077) (lf 828740400788733966) (lf 3277077) (lf 3277077))) (node (node (lf 10478020867438799962132) (lf 8053440540) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13624713411) (lf 102262634922030) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720617126) (lf 9298194960918998990938) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260743) (lf 747680004065935382) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1351813) (lf 94566925828124) (lf 7231916398394055458848) (lf 1351813)) (node (lf 3825541157) (lf 7822194193255813709854) (lf 3825541157) (lf 3825541157)) (node (lf 114912724033677) (lf 9298239976024551850036) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177937) (lf 1130517868967493702) (lf 16175177937) (lf 16175177937))) (node (node (lf 81605370651179753903570950) (lf 981883683739484212) (lf 990893084902883376) (lf 81605370651179753903570950)) (node (lf 11879686289) (lf 8855392005370522796062) (lf 11879686289) (lf 11879686289)) (node (lf 121510599237781) (lf 981886979388588090) (lf 121510599237781) (lf 121510599237781)) (node (lf 2089211) (lf 990896381021896716) (lf 2089211) (lf 2089211))) (node (node (lf 118207768879251) (lf 126451891093509) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558541550665770) (lf 1135001672419491884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 745551) (lf 1080981565829988430) (lf 745551) (lf 745551)) (node (lf 3195173) (lf 8560226076996030562318) (lf 3195173) (lf 3195173))) (node (node (lf 2080595983) (lf 116553870131228) (lf 2080595983) (lf 2080595983)) (node (lf 13758963909) (lf 1080980466318344238) (lf 13758963909) (lf 13758963909)) (node (lf 893027) (lf 78071969841166) (lf 893027) (lf 893027)) (node (lf 3211609) (lf 7674593214670058078230) (lf 3211609) (lf 3211609)))) (node (node (node (lf 79791760605869320014184452) (lf 138546786828295) (lf 1044923081459990560) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 810734797969588254) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 981896874993221686) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 6124985642184786214924) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 981886982274367546) (lf 8560172052492199690288) (lf 5435957261)) (node (lf 837768498751226002) (lf 9298194927933650157598) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5973401623) (lf 8486484160886587736122) (lf 5973401623) (lf 5973401623)) (node (lf 1148555360443678910) (lf 6124994650483552600078) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3825475609) (lf 86864505847836) (lf 3825475609) (lf 3825475609)) (node (lf 68723570810925) (lf 9371981911925203976236) (lf 68723570810925) (lf 68723570810925)) (node (lf 729169) (lf 139646433427534) (lf 729169) (lf 729169)) (node (lf 3522863) (lf 7010483405318030360596) (lf 3522863) (lf 3522863))) (node (node (lf 1318945) (lf 1135009369000722460) (lf 1318945) (lf 1318945)) (node (lf 1035945575462789254) (lf 1144046255204073518) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958059) (lf 16844816410) (lf 1958059) (lf 1958059)) (node (lf 3424615) (lf 990896381692985366) (lf 3424615) (lf 3424615)))) (node (node (node (lf 7379454317793767374980) (lf 1134993976442454046) (lf 990888686051000356) (lf 7379454317793767374980)) (node (lf 59926403915789) (lf 1080950779504148510) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 1080980466318344246) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 76969840689164) (lf 8121131061) (lf 8121131061))) (node (node (lf 1812111379) (lf 126450682937349) (lf 882809985133166652) (lf 1812111379)) (node (lf 134702591025317) (lf 7896017206044386557996) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401685) (lf 981896874993238092) (lf 5973401685) (lf 5973401685)) (node (lf 3227913) (lf 720654009731645454) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 837764092583575580) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325151) (lf 112155286749230) (lf 17114325151) (lf 17114325151)) (node (lf 129757942939812) (lf 1144030862041350228) (lf 129757942939812) (lf 129757942939812)) (node (lf 3391803) (lf 990888684977258516) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 138546787237916) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 9371783757939645825076) (lf 14027399365) (lf 14027399365)) (node (lf 1941709) (lf 936838889090973732) (lf 1941709) (lf 1941709)) (node (lf 3457393) (lf 828759092217905178) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 548871) (lf 3391859) (lf 101159096746010) (lf 548871)) (node (lf 95119098552483) (lf 1080980466318344220) (lf 95119098552483) (lf 95119098552483)) (node (lf 15638143177) (lf 8855355988668131672116) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 96763667513392) (lf 1957999) (lf 1957999))) (node (node (lf 5033287691) (lf 94566925910060) (lf 936838887815741476) (lf 5033287691)) (node (lf 95119232770189) (lf 837756397344473118) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586627) (lf 1035945568885194806) (lf 6107586627) (lf 6107586627)) (node (lf 16980549845) (lf 6493974566855176880140) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161191059) (lf 9060679758) (lf 1044939574134423612) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 837764092583657516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048106303450790821912) (lf 954875279242330188) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3195149) (lf 7674584203072756809742) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957988797898440714) (lf 1080958476085461020) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564849) (lf 126450682740782) (lf 1564849) (lf 1564849)) (node (lf 108203214782563847118798918) (lf 9298140915524447191126) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 855765297222090772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3473789) (lf 120960238354458) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 1144040757645852700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124497688531386436) (lf 963869284357554228) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129722499121) (lf 114355853721660) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 112711552835723) (lf 119855693643822) (lf 936839987327369254) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 954849988058923038) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544182333624451366932) (lf 139646433427510) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577781975) (lf 828739301277106188) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230218758660702340) (lf 1080981567373705302) (lf 990906280519008326) (lf 7822230218758660702340)) (node (lf 66524279136297) (lf 9297996777246626889772) (lf 66524279136297) (lf 66524279136297)) (node (lf 1126020867820241098) (lf 1144026463994839116) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3227927) (lf 120955809005582) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 918833285130780700) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1080976068271767598) (lf 1613893) (lf 1613893)) (node (lf 13282196222757367775272) (lf 1144034160576233562) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457357) (lf 120956345597974) (lf 3457357) (lf 3457357)))) (node (node (node (lf 581639) (lf 102258473926663) (lf 828750296393383968) (lf 581639)) (node (lf 11342766245) (lf 810734797835321374) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132676) (lf 102259816349750) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16174948529) (lf 120960775381080) (lf 16174948529) (lf 16174948529))) (node (node (lf 711647915559436422) (lf 1144013269854748679) (lf 936845484885508144) (lf 711647915559436422)) (node (lf 1080961228892078224) (lf 8486466131094915432478) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 121510330671253) (lf 1144016568389845050) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020088513050675347516) (lf 990910674673270796) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963853893275631750) (lf 131950456012912) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126004372998078634) (lf 8855392013067104190508) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 712735) (lf 1080983764853276750) (lf 712735) (lf 712735)) (node (lf 3227943) (lf 720657306387431444) (lf 3227943) (lf 3227943))) (node (node (lf 4228112399) (lf 8053506076) (lf 4228112399) (lf 4228112399)) (node (lf 56630687948871) (lf 1080981565829988398) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 936830092997951508) (lf 909355) (lf 909355)) (node (lf 3440987) (lf 990888685111476246) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1646727) (lf 810734803271188510) (lf 8560172043696106668064) (lf 1646727)) (node (lf 12550774955) (lf 8855247890182446678046) (lf 12550774955) (lf 12550774955)) (node (lf 7583965201) (lf 116553870327862) (lf 7583965201) (lf 7583965201)) (node (lf 2007219) (lf 990873291277369356) (lf 2007219) (lf 2007219))) (node (node (lf 10805715087) (lf 112159112151116) (lf 990910677089189936) (lf 10805715087)) (node (lf 64325255864341) (lf 1134993975838441502) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441649815) (lf 8855473085556978401338) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 990874390923231246) (lf 3162371) (lf 3162371))) (node (node (lf 12416393367) (lf 86866653331484) (lf 12416393367) (lf 12416393367)) (node (lf 34638576148511) (lf 9372080991117006307372) (lf 34638576148511) (lf 34638576148511)) (node (lf 843875) (lf 9298122900026426048596) (lf 843875) (lf 843875)) (node (lf 3391797) (lf 6493992585651732906004) (lf 3391797) (lf 3391797))) (node (node (lf 10805829777) (lf 981896874993221660) (lf 10805829777) (lf 10805829777)) (node (lf 7047028807) (lf 98961281433652) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 828750299010629664) (lf 1941613) (lf 1941613)) (node (lf 3228009) (lf 87964957016090) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 114354578489370) (lf 286739)) (node (lf 12148056227) (lf 981902372551442460) (lf 12148056227) (lf 12148056227)) (node (lf 6107537483) (lf 1035926877187457076) (lf 6107537483) (lf 6107537483)) (node (lf 7584210991) (lf 936845487771353136) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 954857687928700972) (lf 7969849213937586257956) (lf 11476787339)) (node (lf 1062946280693907620) (lf 8855274911780210950174) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916691) (lf 1144031961552699446) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 7969714092754625363980) (lf 16443416757) (lf 16443416757))) (node (node (lf 1220629) (lf 139647037456462) (lf 972891874627551292) (lf 1220629)) (node (lf 31339772796951) (lf 963864884029079596) (lf 31339772796951) (lf 31339772796951)) (node (lf 977398781112287384) (lf 8855401037858544992332) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3211535) (lf 7969741115451901263886) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 3624255516) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515681) (lf 139646432886830) (lf 1515681) (lf 1515681)) (node (lf 135805324288199) (lf 9371981935014948159574) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227973) (lf 1044916484390223892) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7010510433512864399392) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 139646433427484) (lf 126455045701766) (lf 126455045701766)) (node (lf 12249124497688531337228) (lf 8855419039062914973748) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13577312605488510795824) (lf 14764761148) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7527046280383705464964) (lf 138547391594542) (lf 7674701309857208188966) (lf 7527046280383705464964)) (node (lf 26941189365777) (lf 1080950779504345118) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510599237843) (lf 8486421110491804434490) (lf 121510599237843) (lf 121510599237843)) (node (lf 13872496543863466033208) (lf 855760899175579660) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 47832447049751) (lf 1144031962157006934) (lf 47832447049751) (lf 47832447049751)) (node (lf 11511308765289750265880) (lf 8043699245025388494892) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139103053766861) (lf 1035944469373550670) (lf 139103053766861) (lf 139103053766861)) (node (lf 3162395) (lf 7969849201842958352398) (lf 3162395) (lf 3162395))) (node (node (lf 34636831121423) (lf 1080962874132037660) (lf 34636831121423) (lf 34636831121423)) (node (lf 11953868501719538221060) (lf 119852807864366) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638257833) (lf 1135033558257041510) (lf 15638257833) (lf 15638257833)) (node (lf 3342673) (lf 720658407778156566) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 119855827861532) (lf 8560118000500578123808) (lf 1630343)) (node (lf 11879653541) (lf 954849988058660894) (lf 11879653541) (lf 11879653541)) (node (lf 8707854107422429315212) (lf 1080966172666970166) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958547) (lf 639588116927201292) (lf 958547) (lf 958547))) (node (node (lf 1187857) (lf 131950321729590) (lf 7674701315354766327856) (lf 1187857)) (node (lf 3959873587) (lf 9371909846634584522782) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 954865383637680186) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980549853) (lf 6789068429939049660430) (lf 16980549853) (lf 16980549853))) (node (node (lf 1677910037) (lf 138547391594616) (lf 1677910037) (lf 1677910037)) (node (lf 33539064504365) (lf 963864886311043116) (lf 33539064504365) (lf 33539064504365)) (node (lf 6107619407) (lf 1080990361923141710) (lf 6107619407) (lf 6107619407)) (node (lf 3391789) (lf 855765297221812244) (lf 3391789) (lf 3391789))) (node (node (lf 105014031999119) (lf 102259816349724) (lf 105014031999119) (lf 105014031999119)) (node (lf 98531217821735768226848774) (lf 1035947767908483118) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176133264657432618) (lf 1130491477466808342) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3408225) (lf 990893083158052886) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1646725) (lf 86870478929950) (lf 990906277968871456) (lf 1646725)) (node (lf 837764100167843978) (lf 837756396002263070) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 131955422757064) (lf 131948912164918) (lf 131955422757064) (lf 131955422757064)) (node (lf 2056403) (lf 6124994649384040972300) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 1080976069681348684) (lf 972878680487854136) (lf 11879456909)) (node (lf 93091568025198314593337364) (lf 837764092583591980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108004270019068102) (lf 1080966173204283450) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3326211) (lf 828740400520052750) (lf 3326211) (lf 3326211))) (node (node (lf 14563877013) (lf 1035914782559158300) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705567) (lf 954862082686615598) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906709669) (lf 9298140914424935563348) (lf 15906709669) (lf 15906709669)) (node (lf 3424567) (lf 6494001592850987663380) (lf 3424567) (lf 3424567))) (node (node (lf 11208532131) (lf 1144026463994478620) (lf 11208532131) (lf 11208532131)) (node (lf 5973352521) (lf 1144013269854765108) (lf 5973352521) (lf 5973352521)) (node (lf 8389501005) (lf 1130511269347491872) (lf 8389501005) (lf 8389501005)) (node (lf 3391851) (lf 120957016735770) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 936853181466918938) (lf 1204357)) (node (lf 12148121765) (lf 1135024762163740700) (lf 12148121765) (lf 12148121765)) (node (lf 14698520779) (lf 1144013269854961716) (lf 14698520779) (lf 14698520779)) (node (lf 8523735119) (lf 882806688678707256) (lf 8523735119) (lf 8523735119))) (node (node (lf 24740957888523) (lf 1135001673023848492) (lf 7674638259462424887334) (lf 24740957888523)) (node (lf 1062946280693858444) (lf 918821190637289502) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 1135026961187029046) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 7674584201973245181964) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980732527781374738436) (lf 1035944471454072916) (lf 7674737351848366751806) (lf 83418980732527781374738436)) (node (lf 31339772698647) (lf 1135001672419295276) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311240331416) (lf 8486484170782192386124) (lf 119311240331416) (lf 119311240331416)) (node (lf 3326223) (lf 7305703364793423233038) (lf 3326223) (lf 3326223))) (node (node (lf 33537319477269) (lf 119852807602204) (lf 33537319477269) (lf 33537319477269)) (node (lf 5033746499) (lf 981886979388424238) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365787996326) (lf 1135024762164019286) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3162439) (lf 990906277163565076) (lf 3162439) (lf 3162439)))) (node (node (node (lf 565253) (lf 3506559) (lf 6789194540624220913696) (lf 565253)) (node (lf 3825541159) (lf 774706000950558750) (lf 3825541159) (lf 3825541159)) (node (lf 121509793849541) (lf 9298194940028278063156) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194321) (lf 138003474792510) (lf 16175194321) (lf 16175194321))) (node (node (lf 43432789811215) (lf 918833288956182580) (lf 990910676418101286) (lf 43432789811215)) (node (lf 11216124826914660876304) (lf 7896161313535881281566) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 121510330785941) (lf 9371864826031473524794) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007707) (lf 1044912086343712780) (lf 1007707) (lf 1007707))) (node (node (lf 84023517546408279848181766) (lf 1144034160575987719) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101716906541208) (lf 981879282807193644) (lf 101716906541208) (lf 101716906541208)) (node (lf 138553297944780) (lf 1144030862041055310) (lf 138553297944780) (lf 138553297944780)) (node (lf 3277089) (lf 7674728318260832927758) (lf 3277089) (lf 3277089))) (node (node (lf 34636696870935) (lf 102258474139676) (lf 34636696870935) (lf 34636696870935)) (node (lf 13758931139) (lf 138546787237934) (lf 13758931139) (lf 13758931139)) (node (lf 16175145129) (lf 1144052852273938552) (lf 16175145129) (lf 16175145129)) (node (lf 3473749) (lf 990879889018322966) (lf 3473749) (lf 3473749)))) (node (node (node (lf 335897) (lf 9060679708) (lf 936836688792485920) (lf 335897)) (node (lf 15637815465) (lf 86869472034846) (lf 15637815465) (lf 15637815465)) (node (lf 5436465167) (lf 112155421147190) (lf 5436465167) (lf 5436465167)) (node (lf 974899) (lf 990869992742436876) (lf 974899) (lf 974899))) (node (node (lf 5435957263) (lf 139646903238710) (lf 7674728336952530599984) (lf 5435957263)) (node (lf 12148170899) (lf 9298140884738121613342) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 963872582892437562) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529086) (lf 990873291411587086) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214797333) (lf 1144052852743716988) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860077) (lf 9298140892434703007788) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523538511) (lf 1135039055815114830) (lf 8523538511) (lf 8523538511)) (node (lf 3359023) (lf 6493974571253223391252) (lf 3359023) (lf 3359023))) (node (node (lf 104464343359630) (lf 1035930175722176540) (lf 104464343359630) (lf 104464343359630)) (node (lf 963880284776317062) (lf 1144034160575987758) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941675) (lf 138003474464790) (lf 1941675) (lf 1941675)) (node (lf 3514795) (lf 972859988790181910) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384601) (lf 1080950780913909790) (lf 6789194542823244169252) (lf 1384601)) (node (lf 33538393350181) (lf 963857187447685150) (lf 33538393350181) (lf 33538393350181)) (node (lf 131955422724240) (lf 963886874261880886) (lf 131955422724240) (lf 131955422724240)) (node (lf 2007157) (lf 990874390789013516) (lf 2007157) (lf 2007157))) (node (node (lf 14027202705) (lf 1144026463994478599) (lf 990896383974686776) (lf 14027202705)) (node (lf 101716973740181) (lf 6862999537914772619308) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270018969750) (lf 1144016568390189114) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3383707) (lf 1044913185855062030) (lf 3383707) (lf 3383707))) (node (node (lf 32437673631771) (lf 1144001175226662940) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823216607263) (lf 1135006070465789998) (lf 69823216607263) (lf 69823216607263)) (node (lf 16443285669) (lf 1080980466855444564) (lf 16443285669) (lf 16443285669)) (node (lf 3277113) (lf 792714902304587796) (lf 3277113) (lf 3277113))) (node (node (lf 12013854883) (lf 126450682937372) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 8486340042399976734772) (lf 14027399367) (lf 14027399367)) (node (lf 16175177933) (lf 1130522264463933472) (lf 16175177933) (lf 16175177933)) (node (lf 3375473) (lf 855775192826560538) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 120959432949786) (lf 1204359)) (node (lf 30239724199971) (lf 119854821228572) (lf 30239724199971) (lf 30239724199971)) (node (lf 1679437) (lf 954862085102796852) (lf 1679437) (lf 1679437)) (node (lf 17114734831) (lf 107758783856700) (lf 17114734831) (lf 17114734831))) (node (node (lf 81000833945388945089052676) (lf 102263507337262) (lf 7674674288259443916838) (lf 81000833945388945089052676)) (node (lf 26941189316623) (lf 8855355976573503766558) (lf 26941189316623) (lf 26941189316623)) (node (lf 46734814781461) (lf 1135033558256894006) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 792710504258076684) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283283) (lf 1135023663256404052) (lf 990910678028714046) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 8043618180232095678508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 9371927886321861476428) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293461) (lf 855761998687207438) (lf 3293461) (lf 3293461))) (node (node (lf 1302559) (lf 138546786975772) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 1135009369000722478) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 1080983765390327898) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 792716001010728982) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1613957) (lf 8925855772) (lf 7674638256163890004000) (lf 1613957)) (node (lf 7046766629) (lf 8855211861385427648542) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301325) (lf 9372026952319524274228) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177905) (lf 972891875365814352) (lf 16175177905) (lf 16175177905))) (node (node (lf 81605370723237347941498886) (lf 1035926879268028468) (lf 8560118009296671146032) (lf 81605370723237347941498886)) (node (lf 16174686381) (lf 954849990474891294) (lf 16174686381) (lf 16174686381)) (node (lf 134704738771141) (lf 1035930175722340410) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056411) (lf 8560145011103226118156) (lf 2056411) (lf 2056411))) (node (node (lf 118208171548823) (lf 1135033558256893957) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124558541550665754) (lf 1144008871808450604) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1040475) (lf 117655797940302) (lf 1040475) (lf 1040475)) (node (lf 3260709) (lf 990910674807488526) (lf 3260709) (lf 3260709))) (node (node (lf 4228112411) (lf 117653515976732) (lf 4228112411) (lf 4228112411)) (node (lf 14295834821) (lf 116556286296110) (lf 14295834821) (lf 14295834821)) (node (lf 893003) (lf 936826794463068174) (lf 893003) (lf 893003)) (node (lf 3277145) (lf 990883187553255446) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1106053) (lf 138547525812252) (lf 7674701306558673305632) (lf 1106053)) (node (lf 3154485291) (lf 6862999530218191224862) (lf 3154485291) (lf 3154485291)) (node (lf 5436465229) (lf 1035940071326974006) (lf 5436465229) (lf 5436465229)) (node (lf 111830139851395718072385586) (lf 666609714691473420) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288604689) (lf 1080966174076698682) (lf 7674737344151785357360) (lf 3288604689)) (node (lf 1482805) (lf 9371981904228622581790) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 8855419042361449857082) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089213) (lf 6789077437138304417806) (lf 2089213) (lf 2089213))) (node (node (lf 5972959257) (lf 810734797835190300) (lf 5972959257) (lf 5972959257)) (node (lf 68723570810909) (lf 9298239971626505338924) (lf 68723570810909) (lf 68723570810909)) (node (lf 729121) (lf 1144052852273938510) (lf 729121) (lf 729121)) (node (lf 3178801) (lf 7674566191972782178324) (lf 3178801) (lf 3178801))) (node (node (lf 2214846493) (lf 1144016568389681180) (lf 2214846493) (lf 2214846493)) (node (lf 1646665) (lf 138546787581998) (lf 1646665) (lf 1646665)) (node (lf 2056395) (lf 138001460477978) (lf 2056395) (lf 2056395)) (node (lf 3457383) (lf 8560145016600784257046) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1138699) (lf 1134993976576671774) (lf 7010591500505180471332) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 86869472100382) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107603027) (lf 116556286296118) (lf 6107603027) (lf 6107603027)) (node (lf 8389566549) (lf 936825693675929612) (lf 8389566549) (lf 8389566549))) (node (node (lf 1812127763) (lf 126452897726542) (lf 891817184522125372) (lf 1812127763)) (node (lf 134702591025301) (lf 8043591158634331406380) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426882133) (lf 112158239735884) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260681) (lf 7010483402019495477262) (lf 3260681) (lf 3260681))) (node (node (lf 50031738740763) (lf 918828887084204060) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200551866527) (lf 5234933806) (lf 140200551866527) (lf 140200551866527)) (node (lf 134155989450916) (lf 9372081013107238862932) (lf 134155989450916) (lf 134155989450916)) (node (lf 3440955) (lf 828743699323617300) (lf 3440955) (lf 3440955))) (node (node (lf 88253503491431971867082756) (lf 139646433083420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270277) (lf 918833285265195060) (lf 14564270277) (lf 14564270277)) (node (lf 1941677) (lf 936838890701586468) (lf 1941677) (lf 1941677)) (node (lf 3482023) (lf 96761050169370) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p31692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bee380805c8df31bec02e46ef8df20172009c6ef00251bae37580128ddb1bb400946e98dd2004a19ec6b906790d1635c8344867f1ae419f43438d720d0a365c6b30d9544de35991368a3b1adc28e5217809e485a90ac049242946460259190a3ab01248ea51a7809a469a913c247045144ce35d91328617013c185513d8d7e44f28c7c6bf231d46263609188a2eb09348ba422b809a08aa117c04d045d0f6e02783da87b3013c1ec43d7809e0f5a1eec04f07b91b7635e86dc845b013411645258d7e1492291c6bf0a4514a635f85288a4f1afc29345218d7e14828a7c52f229d02c601c80b0815b00e40564129807604a2092c03b0249048e01d81228193012406440cd809203320a2c04b0289051e02581468297012c0a5414980960522065c0490195031e02480c6815f00e405740b3807202ca093c03b024d050e0258142a44b00ec0954219807a08621e1c03f07850d1e360834686931b041a4434b8d820d2a1a6c6c10699451e35991468da71aec369521980924862898c6bf22611b9e3738012818b0314047922381221792910c26d04d619d490fc493092a00ba90ed09521760c5c7e1521b8c22162290cc0eb2429485e1d083d8a42b024406352138a9215146a052118a9214fc6a5520f87f20ffc1d2520d9fde3edc0da8f02a2cf1acc8b3520b8ace185435082210b11465e15f82968ef71acc8cb46f78dee1dea363c6b30d8d482615f826705211d4e3ff87528d931acc364514384c6450a8cbc6c70caf465c32b47ab8ffe1eaa745d2071d16063c7f352078312065473e5167a2ce1dea902c6b904c60d9419e52038eb61e023abc82f0ead47ee8fd805ca40318742cb46fd901a1bf402e51df80ba477c0ff472390361c8a403c823100e197a8ffc7bd0e37207438d51fd960a0d4c59451fba3da1bea8fcc0fb026547d635e91f523ef14ec29e853f1a8547d635f86bd1a7334e46c485431a9934e62a285491a7146460b481428e0f464438351f386e62e7a8f3cc5323ce32a23b7c8150edd202640a88090cbd1d9e41187668e1b206c38651f18fbe1e028f7c365195147b640e8706a3d705cc079807ca3d30da48f3c36d1719479607a807ca3c70e9c25251e18f6212a28efc73d0df547760ba807c89ab0b14161807c899b133433284d4a3af1afc29285230bb6475a8edc2db05b246ea8d0c0f700f9459635c817d22c91e0e3c387828fbf1ffc3ef519f8b9e46843c0482d8d720da48cf46d78d720b3c1b3833c8caf20b43bd86b50dae195c19e51d9a27e207a8ebc66b0db9475607480c6878f0f1c2c351d38be6026c8ad51d186c244128e7c40100f944c620b848b0a56149a410c6c110420d34898912f85b20b6c8de472f90361cba39bc7370dff1bfc02e48218d82178c135826d225d1dd640687748ef3094c2dc474d8f9a1de237bc6f70e991fc63f885ce8de31bc441051cd88c218ba8e5c3c1088d47263338673099d471e27d84ce8f8b20bc3e2515380ea01e40f447d58d82454a379c6f30fa9144636a86e48a1b143403c8510a38b1234247802e89ef1b0489e44f189ee19ac27851c38c321ad434e83730dad1b1635a86c50eba470635a869b0c221b5a2c5c5670b1546fe12682470af51fb637b87ed0b9d1b3636685cf103e20bc3f651bd883a106c01751bb8832105401751b98fba20ca3d3c7ff0f4d46de2f684610816026c21551b58c5a46ce41088230ff146c689a87f6a35f18148be51ad8c1646ae35a86d6a3531a142fd857aa34f07dc11751a5856218ba3aed19710591bd637a875c8fbb20543ee51a384be0ac415347ef8fde173a8d0c7ff0fe1467e167833ca33b098c1678344a33717a48ccc6b30d8914862458520a32f20bc40f475b8ffe1d6a114c04d04511bfe3fa86fe86170e6c1ec43018602199c1855195809a092411451938e36464640e8734a31f1244291518d81b2078a8c5c107020a19d28c4c2d3068d461e336867309dd413e8279037048a4112827c2410486413a8c2c03b02da01f28bac59307f645d28c1c68d060946060279180a2ff45fc83383e920e146061d083d6a2ff0fc41f69064a2fb1b0413385e4a2f705d42039178a2eb01348ba5179809a092c03e517784820caa8bac22b005a0f6a8b9c3f708ed45c63208478a2df013c1fd807ca2db1af43518674a2d702ac0568605051d40ee1c2838d207502ae01c80aa8e7b207439e438b848e45aa1c1c383071643028b5c04d03de08aa8b4c04d049208b2000c00d000a000402e83c90df21e5e40d8796a2cf1bdc40f86cca2cb0d0c32e851ca2c7101403e5161a2c21b3440f86f70ef6201419e85cb0cbd45862de85c10cbe0cf440488150efd457e1bc9158a2bb124435f852908360f6289fc82f0ef536b689f8dac88eb1ad4167869d068a451436b446f88de01d423a515b88be102c215512da25a14a28acc6c104ce0d2a8abc603052545561698308a2a70d241a586670bae1b4a8a8c6bf082e149a8a7c6bb0c02105c36986650a4d45361db802ea297085c8a4c3c10b01451e34085f106ba1b1a8a2c8310efb208c3be5143859a0cf28a0c4010b7144fe2a48d4ea27b1244294513b8d6a186412f86d72273173c41887ef90461fba89bc6790bde1b1a89ac82f105944ce34386d2a263149c339834ca25f149c896c497093200ba290c52d0a412bc6131826115e1) (ReplayFast.packedGroup 6 0x4d5e3c4872ca6ab12841ca83aa8e77188436e47038e061cea9a9c5b926a301dc28a534f81ee11e29a6c0f108ed003e098800f04454d2e2e885db08992d069a585030a022d029a5cb4909fa2d3a9a4c7850e414d1e0b98514978b2f1429d8543175d2f165e2853d17594d1603d807308ed46d62f491b4a6870f9c37e53418baa178c147533f8c06110634486d2886b10d422085e4a67b056c07d84df02690cb602880530d520cb225fc4b1097e19d299dc43b08e14ce616b83368e071c0c1125337887a11c299ac02b07ad4cce07d8116a663139c28a532f85f2048a996c4e50a254cae2738146a65303f40c78116a64f0f642d58476a64b0f642d584728e3f1d0438f5323862e07ac1135321a3da1c3a98fc07108e14c7608a92cf02654c6e16b802ea633190423b5317897a049298ac477262701c428a473181fe061409987270e614c4604480e5018d4c3e329865b261b46ac8a2d14506794c2e04580f1015946d68da9198a61306a40a892f301fe1c443938132a60f07ac10151cf807e473a982c49109e54c0e887856120b14c0634791c509a14bfe2dd91aaa5fb1adc35a8da6a5f71c0440752f98aba38a297bc0ff02614bd606a80d3207d4bce04280bc9df3038406b8ef8a1b30fbc1f490d8a5e31bec977c7630b514bb69758c410d0635f2975c67b0cfa3082974d2350d914b9e90f84f2a5cb19b433984f2a5c71ed441952e183d607fa96fc03f0072112a96ec3610be21b2a96dc16f24494b6616d834ca5af13f4089847d09514b5607680b2a5a705940a452d181ce032a967c71b0e494b360da8efea597044c17752c988be343a963c6790d914b1633f9228a58702e479652c19aee358c2818d909aef140427e8d76a57f17bc36552bd85960c7a95dc25f05514ae6660845f19614ade0fe83a70b014ad63478674a56701c409252b1822628aa957c3530fe94ab633f86c8a5571a5440452a98b821b1a953c2170611301e603845f18214886169922123114a9634091f8a4571a3491552a3852a110c2c052a18d4e19d294fc5fd253b1a342bc529b8be246625ecc61917b14a660b18142a52f0b4c1a65295842e15ea8dcd1b924154a4e3538596a523159c3508808a51f0b4c1a4528d84da0d2a945c59f0b2d452e345914aa5130d7c34086c8a50f1ed435742a98172186c15447378e6e078a942c6fd0e214a0e03d80770a2d4a061cd84d0a4ff19e48fc527d8bc60a4a93dc2cf067d49e60b48148a4ef03b42255275a4ea30f41a88cf0a4eb0d7c1ac8bf8a4e7092c116527180e601dc0f4526f8b3e15ea936c07108f149ae0bb833ea4d30b4c18252678d4a1b72932c1650285498e10b92618bfe160253eca7d0a9631ba92fc0710a2d49761bd9254a4b7099c1a3525985a619d292bc08f019949561339188a4a709ac13691c4a4a3022c055524f84160a3a926c39f0785492e41886f12331491e2ca859b0ba246fc92382288ebb1d74363524983e60862923c1ef0af549161cd83d6a487188435183f9080e1652920c489099548fe0a18023019948f61268228a47719fc8fc523987561e1402e43c7878e1aac91bc7d7101d0ef62fe83bd0af1481e2fd9206a46b1bc4408516588164592919c167028548c60ba85168e971d2c37d522f878213448c58122a45b1bec3a582b4a457085c18152298be21b1a3ffc245046e1ffa90dc6e90e1d48263458578a40f1a142bc51cb8bfa472a8fcc5ef2331468e2fe868b078215e28ced1d90681465e07580caa2d703d40f451658d66098c1ac86cca2c30af415c807ca2bb19ec28186aaa2871bec3a582b6a25b1244293503b8a021aaa417c2630689208e07480ca903b1b9c377481b89fe1aaa40ac6b322c1031602480c49027103c8b2480d8d7e44b2405c03922d50f1e34f83c6900b013c8ae447586d211d23ffc56724351ff60cb92068feb1ae48a147f3808647e23f8c5f9232d1fae2fc92088fd3183c8d147e786ca4672095c03902551f661c7903a86831ae41a04115806604522c3c5670b0d081601a8204840300d41004203806a080a0ffc03503fd0eb601b83ac875700dc1d543af806e0eba050c03101410276018809c813f00c404f40a38062028a09ac043026904ce02181328273010c09c4137808604da098c0430261046601981188177010405d40bf808202fa05ec0410179030e02080c2818301040604225808a0892113c045044d088e0228222823700cc08d43b1806e0ec208bc033022d0f2e02383ca879b011c1e643c9808e0f221e7c047079d16262b385888e9f208c3a7473390461cca3d1c8230f451ece41187b28e0320bc38047d7905e1f623b6c82f0ed91bae3fa86ea8f231fd43c847498fea1d2239fc7f50e7d1c2e3fa870a8e271fd438947ad8fea1eb23cec7f50f391e6e40687e68f1f20343c74747901a1d1a393c80d0e4d1e1e406879a8ee71e1c3b9476b8f0e1daa3aac7870ea91ee63eb87b88f531f5c3d447cd8ffe1fc23e1c7ff0ff90e6640a839883db20540f647b5902a204a3b4c8150ed11e5640a87b48f0b1e143ca47af8f0a1faa3d0c7850f851e363c287ae8f131e143d047638f9a1fa23a5c7cd0ec51d0e3e6874a8e831f343a046e9903a1ba239cc81d0f191b9e40d86e68e07206c3a1465f9016197a380c8050cbd173e3f985ce87331e241cc41ed8e7207b202ec70300b9)) (q (ReplayFast.packedGroup 6 0x16b419b807102e240e42b18477218d536e0ba8336a8ab0f34a2a83aea9b308c4a6bd0cd0472533aa6ac5930455534e26b83d6a84b52b4a12855f219153462b190c707ee0f5aa67c229212953362218e9f2997063ca4a54c982ea531e2038514a98b501c10c54c3831e3a7c07694c1888602b2a5ed4bd1d3d52e62038512a95708c4a5c90bb02ce52aaa5fc01f002e0ff48f254bd883e52ee07680aca97308f483c8245219a382c1188029046e42541158591294952de0c49038a95752ac19b54b5822a464c0f154b381ce031aa58c0ed015552ae70594ab0d1a4e02a57c0c71e2952ae16f81031eee3ffc08480f90cc20c14a5594ad871e40e2a55c05700a6062408a871b0e6a069c0f154a9883e1094a53c0ad1d3d52962b99380a94708c4391879701f200a426f8135079e160c10e822b212952860d18ffea93f126c25083c3218552761cd83f50785526e1ff850ea9330374212809ea92f1aa4a4954958106027aa49c38f217552461f183c8a91f096403e548d8e9a1caaa45c3f907ad52269888f14a90f022407280aca90b13841e4548384a645baa40c103028d220e24585229103220c440807ca8ff100c28a547d846e08cc85d82fb20f14d0e0239342a8f7005c00f807ca8f307cc16e401d802a007403e42fda316049217ac2fd05ea19d2a3bc04303421cdaa3ac40301ea11c23edc8070fb6162aa39c44309720f0aa38c047072a48e28b8c40522e1049e09382f705fe19d2a37c1ad28314d6e0ab935aa8db022c04685e4a8d7115c0d880bca7ff091c9ff546988aa02f2a33c07300f602bc01383c2a86b00cca1a54658066056c1f79434a8c7072498840a181021094050546192ce25b42a98976a8bf0394055545d891213e2a2dc03901da01f2a2cc40308f1515e1f0839507920eaca2ac7390f31514e33c86c6a6ab0f7c03a878b26aa107c056545189be04caa27c0fd05ca0452a1bc237286d513637d874d0655512e01380c8a62f05bc98b544984664c1aa23c47708e251162fb844ea887023c064524587ea49128b1c0f722c551062028473083e0eb2a1fc03707d61bfaa1ec3fd0876131c1e14e59810a02ea3fec7fd1cb2063472f543b81a64c22a1cc4bd285d50de188832aa86b1bfca19c71d022d0a5601e803905291dde37f86a90eee0cc2a18c16f097a145aa17c16302060492a16c43f0159477e0f591dea8571be438d811aa28718a48a15429803a0184056542781120322a12c17507f2145aa11c729026550865048d6d02fa333aa0fc16b244950160b19404a83b1c3405d541b804602b2a0cc1510265505e3c88728a82b008c09154138b9a147298ac40326291d2e1fe80f1087a11e2159c74b056550460788470a81f12f496d4645880a1914a06c0f708ed502e34286d2a813182c34991aaa52b1a3494a47bf87ca0e5425083cd0a0e1e743df54078bfe15e2995c169265550160818122a80713ac2768674a803040c0b18146a7ff07bc10c53fd81de02aa9fdc2a521294fe616c826b068d4fde0b58122a7eb167491e8594a7e716041298578974711942318ba2a7e317f41db8580a7df181414a53ed81de03dc225527781ea49da9f5c64707254fa6025804903b54f9e89793e5a7c60d1a897c673225d4f8e2f1826b04da20329f0c69d23550f1e1e393a9a75226829e5c6a7107d4ad62688443099d20fe24492b4878f0f1c370899a8d3f05940a243c7907e4f2c4cb8491132a19ac9d489a106f64e6c39d8999133a264c34f83c6907f20fc4cb93cba79614ec4ca53dfa33248d691a86aaa7bb1ed49eac5870d560f1427d84eea79726749ea89990b4218244c993a913424e6c36f899f0bd2118c9e553d5a752268435293d4a7b700a411453d9a76218aa1e3c501078d4f5e35193d586f61cea1e3c60d0ace16841e353d382ce05229e8c7d7103d20fe41f8529279f178c1a653cd904e1f0c31553cb8c5646cc8cc483f907e2104897d12f0a514f2624884eea78f17fc14953c589ee178c1a353c38a6244ca9e0c52d22654c6e132826926354efe3c1883923554ef620b913ca2931a2c8a453bb8ece20429dcd1ab0b8e0cf29dbc7690f6a2024177849d0d5d4ec63da87faa7374ec49cd53b5874e109a9d9c7a70ea6109c95b827ea7634ea436f89a0a75f182c2f584650c554eb6130833ca7374e6c4cf53ab8b3e0ab431653a98a92264a15ec28f052a0af4056514b8c0a452a9d3c3b507494e963368302a74717a436553a185a64554181816d02494e7e2ba84d0a73b085c2ff828ea73719e44ce5399a26a46aa401c4c706011d563aa8802a72f0a5c149820b04d200ba9cac3590d954e4e34083530d8d4e461e084d2a52b17fc94a538f972a4e361b48b80a4431b04910538b8cfe46629c4d20b04421f843b98320a70f00a4011813d25cd4e168c5936ea707051c9c0c10b021219d29bfc3c90e2f1e2438b537d81ae027c384878708aa0f229bdc4bd26dd4de6250937781f60462228c5d10bb6112a224c4510baa11229bac445087217929b9c2d904d60d329b8c3e1072a045c9a483aaa6df05ac092536d8bfe15ea9b5c19f26214da60b3824b066d4d9e18d8585044d4d960cf80c6a6c700c406e86ee89cb16341ec43db8b1e13941ed536181b200c402180fb0df21c6c9ae535f82e2039c8e7535d832a045a9adc0fd0312045a9acc68d0b01) (ReplayFast.packedGroup 6 0x107c21d90c701ba0fbc37f86f90e3a47b408a809f05ca020485d8f1526be158c81c5231893607fc05b90791eee432c20392311f8605a428b5231829e101c01980f9291240e406c9379022a0b9491890baa6f3010c203805701f200ac38c871d0e461bfc9bc9175218a0f841f190c3218e4e7e21d83c2a6f3522481c851309ae51ba0ffcf7703fe4e7c9bc94a59d3e063c7ff548982e6145a9bcc023003e03b4056821d219212842d690c2843b101c10e535d81e210fc985880aa1b31284a4f8443218507fe7bb81ff273d0a5e0c48ffe83ff3ddc9ae80b720f207fc7ff428d851a175c14b41ffa8823f0c0a780570046007c0c78e9f2196516c07680ab015a10fca61817302e209c420f90c72186432485d90d905ca4de438e873f0f2207fc00883aaa883007c7ff8189031e40e474f816528b54d7603a83df07f610142038401218a431c86490c302b64d747e19327273f52dc7ff535d880e43240ad840121860fec8628395080a431c1ef807501f2008c26f939f0f2e1c8ca48945108aa5102993c03300ae008c7ff818f1d3e518c0568f15083e538205bcf770066015c011801f016e3f0c7ff932726ba40e40b2948929be52940c78e9f2196516c0769463015a10fca6183fb1e2a107c86390c3218a538606b9470a9bf059424d857521861284a3e90c8a94b3ddc05b8fc329124f6c9ae903902ca4c9c02b80f90046007c00b8575286a430c067807d22de101486290c726e2037420f94a6a913382c0ad8159219242eca52941789d253229edc02929bd4d769ed8f77016e3f0c7ff818902ae4c9c02b80f9003e005c014935d282e431c202807d02d204ec86484a129be50d406c80d329123a7aa6fc047008a4314a6a9094a82f02dc7e180e10ac643240b48407282d4d767bb932700ea01c4067935d218e505ca6ec5632191505e7bb80b71f863ffc0c48157264e015c07c9417093650d428a804709ce4312a0bc0b71f86382c28984e929494d76067807100ea3ffc0c4815700ae03e40758f15008250d424d84a10a2e4322993c0b71f8600ac1ef9417218a15d486183eb0ae7432417ac4e707ad02de7bb80b7218a15d486182f507d6432407c83e9218e0fec27290390ae60fec0159326875302041d44573835a0fa48638055029e03ac0788f151d3e02041d4870f0e4a02f42a1946e8753065402a91ed0e36027c1d4935c89cb05cc07a947a85eb02dc862857521860fec7bb814f008600cc02b801f005200ac27283db0ae601c406786ef0dfa1c8c38482f522e240e4a2d80f501ce3a7c8638f15014209c410c94d985ae460a17ac023003e005c0148e0b2992487c17a83368ae7053c021803300ae005c015916f22ea1ca42b986fea2eb05cc81c817522e303e409681ad28de04c426b9175243915ce0b9903907f6038499390c689cb02dc862857521860fec7bb90c9094215cc27290bb29b212841fd814f01f200ac8b883b10f161ce43c287230f7a1c849bc83d709ae04d41928506a2e3008c20f80ad1d3e10948b890c6a9b312840a780430066015c07c801f019e0174a1a878507624c9481c81951d3e03c4980c563218d13960148219029e010c019805709ca01743c283b1083e4c04a55c071066d4c96038945b01ea3a7c21290c6a603053c02b8023002e45bc05681711d3e4d8481c44e587f6005c0158e0b019e45bc0b8903901b2038474f90c7050e139421a93248ae715cc7bb80b7218a15d486184a1029e010c01980570046005c16f82d7042e4de4182871d0f221bfc1d880cf083e45bc05781711d3e036481c45918046007c00b8029260102de7bb94170b22432405b93daa947037486340b789be053c021803300ae03e4011839509420ebc3c587390f2e1c8c37c83c928a2033c05b9441833e52ba2c8d4170b223ddc20385752186528c096801f002e00a4067944100f9528e1ca8407029e010c0198057005201743c283af0936145c096944182ea08a490e541787c24f6a2c8cf77029e00cc2c890c90aea430c2709416a84b10fc8655417872a101c021805701f2007c00b81350e4a1ca439c86ff019e01f40b9903901c2431c32094408b2316449edc57521854e7e0a7804300ae008c2028401218e430c9b193551d3d16462508395267a505c1d7405780ae42ec118823727b6425210ec17328b5015ea6c801f002e00a4011821d238a08c40158e0b0b223ddc02b90c507f6535484a823320f2509434782f507b64e7aa12d4db0ae64e7a2c8c11f29b9015e00f80170052008c10e91c50462043c02b82df29b6164499cc68b09a11646118840129b6432419b807102e240e42b190c72196190421d847880af043c10e849b29563f0c02d8057046203e408c87190e46164486193392192528c2a59450a67305d42b894db267215d4184459181f2015c10e849b02321c743c8805b072a0eba10ed4ab1f865094862821d05be0b5ca6c85911eee538418485752186537c1ca805b00ae4de4250871d0f220ebaa70c68d0439537e864817528fb101c28b4591a9b2087416b82310052382c08382ff28fa19d484a85910455536601494d8a9af3a7c2d6c44321950876118802929ae509486294ab1f86016c118802929b6432426f85ad0456425411990790aea430c1ca94dd1eee12841d7878b0f2e1c8c1e6821d267953760b683368b5b08c4a6d90c90b56))) (q (q (ReplayFast.packedGroup 6 0x15c07c802b00ea033c07680e7268650d474f8f150e121ef6a4f8081090b107c04f432d9f86010c05b90cd000243241f981871eee00cc02b8029065a431426f91fb20721ef48618485019e039c07a86ef1e2a431c3cb8455079e1f062c294ce8f7b000486484df016e43341f981871eee12841ca83af0e721ef4a4b8506890b02dc866800121920fcc0c38f7700ae00ac24290c7297e0ff40b890bb0d52432c21d949f08f2141c31292ef0f811cb621e80ac890b02dc86680012192061c7bb80230e5a121499ace9f25cf53048654485816e433400090c900860fcc0c3805701f200a49b18723026a08a4242472d80860fcc02b80232196530474f93630e461cb43f951fba3f64322196c00121920cb41fb87a18aba431a396c19f03d10cb67e18043016e433400090c907e6061c7bb803300ae008c00f801700524cd426b91fb20724b9c353822b26ca1cac394872d0e9a1bfc3d080cf00fa05c424290bb065a1aa40898506a6cb061c7bb93650fe547ee01191fb26014d960dc8ffea6bf3a7ca1280aca64b035c78a53078dde4a1639184e5a9a604ca000c4e5218e00042b0903889cb008c272923181d60322272c00109ca43140c380b7219a40e478a80d32942010401580231eee47ec1fc8057219648c41f690c309724e7a918c0330e6d16b622c92f289cb000481c84e5019e03640698487890e3a7a272c00120721394863917100463ddc8fd85aca2e3067c8b851fb832a3a7c865917581e250b28b8c02329423c5436bc0eb018d16b60238057016e43341f381871eee00cc0008737207113960238057016e43341f381871eee00cc000903901c21bfc38e93430e1203e401585ad00f201c40ba90bb0dae430c8b8943522ea126c2725171832a45c28bac001207203840c38f7701f200a4015811505be0b9483c821904e2028c8b8ce9f28e6432a36bcf770066011c05b90cd07ce015c0c380e10df21ce401186d68b5b3ddc0198047016e43341f38057030e000481c80e10df21ce401185ad28f60ffc86186d7872a52a41d645ad80ea011c02b80b7219a0f9c0c38f77000240e407080f90b5a3f0ca20856d286916b60238057016e43341f381871eee00cc000903901c21bbc39180f909c251ba000c6d7218a16b47e18043016e433413e90c707e205cc0c38f770066015c270845300020ffc861839507921e5c3c486ef26c61cb406b8e9f0fe64dac78a400188a613840218057003e005ca2d807d1d3e033c073936300023c5438681c328d11b5e2d68fc3008602dc866827d218e0fc40b9818700ae007c00b83f928b601f474f80cf01ce4d8c78a870d0102070c22b80bc8b5b05cc2d681ff218916b67ff80b7219a09f486383f102e6061c7bb803300ae03e400f80170056011c20690c307fe5104a2d807d1d3e033c0419343286a1c2424d809f09cb107c1e1440d808e3ffc1f8803300ae103474f818f010603748fd9498881b3ffc0b9803300ae03b422981e928c6067c78a80d726861c44979427d880613920ffc3f92661061e7bb81592176055ca5640b79eee007c0c380b702ae056c81c821d219102de0c393db03fe02dc83c8f770066015c07c801f002e09f48648407043a40e4206807d0a2a033c07280f109ae3c5486394a10b5a1fcc7e184e71ffe431404283e3250a51a22d6c7250e36045c2b6c49b0a2d103602b80f9005205d485d82e5022a1c7439f8229260e425213ec18703fe3ddc07c802b04fa045c38e8791081a107c2d690c307d60ec2243d4271e2912160b28171243910367bb81ff27b6061c015827d2836015c07c80cf01e25194863427d8936128486190cb0802110c1e141879eee07fc9ed8e9f2462061c20690c902b615b407c81170cc2015c0158485090e09f4a1a83e507330f5c862427da8f643240ad80d901a240e478a816504fa0e64862456d80ae03e41ef8405294650d2243ce9f246207fc7bb8187081a43243338665090a51ec09e810c890b03e40ad81170e3a4f6c02b80cf287e15c4861440da7b6015c07c801f002e101c2b890c3081a3f0c0a781170e321c8c242807d0a2a033c26b943507d2431c272946f207112160a7805702e645d481c90c507c24d82206c40727b6015c07c801f002e05a403e80cf081a50d41f09331218910367ff8083002e101c00f816900fa01640ab8159207242ec272932501ce53248638f1509ae139c862839526f9061e7bb8e0b030e053c0ad81591f86432485d94172701061e74f923103fe3ddc07c801f002e00ac08b8187019e036406e80d12072431c78a840509ca01f48648165073243142c7827c87333f0c38c872301f2008c9b2945084fb007c00b802b04eb4e1c1eb41879d3e48c40ff80f91eee045c38e870b0e321cbc39193db016e41e40198057005200ac7038e0b286a0f7c9af917128ca0fac1f290c3218a15b42c793811f863ffca6a8083212a02740f5827d04ea1bac206842727661e943c08399090a121c09981350dae061a8b8cf7703fe3a7c918935f083e4f6c07c8057286a0f7c08b87190e4600ac864917121860f0c25c90caa2e30f7c07c802b1c160f841f490c5218e0f6c272938120723f0c8b8946f09ae53229afc0f9022e1c74385809f01063ffa2c7c58f07b148c69ed81ff016e41e47bb803300ae03e400f802b093648c4864815b0942430c86584010786) (ReplayFast.packedGroup 6 0x15c07c83f708060ff486290c921865144a1f87288633000c86380eb06323a7ca1294868633000400190c7003e43240f090c302063f0c05b903902a23ffc0d0804300ae03e401580d9287e1ca4099945109ae5344862401f803e005c0b7840300f9078600190c7000200ac0c3d43d2195000e05b90390002040c7e18fff020e041402b8023005604ec0c38e9f063200dc861800301ca4b9a001c31900060784866802b00020414083813b016e40e407081031f863ffc0d080291e2a1214862827d08aa1c443c387c10795121618c80372186000401583f5090a0f0c26390ca890b0c6401b90c300ae00047ff81031f8602dc81c802b020a041c09d818729ad0c660158001020a041c09d80b7207203840818fc302a23ffc0d0804300ae03e437787230266135c18c90c507ae0fe4a6e43db87f201f218cc00102063f0c07c80b7207205447ff81a10e461384099427d810a51a20f0c02b00020414083813b016e40e407081031f8605447ff81a10086015c07c827d0dde1c8c0f08133218a135ca2890c902de531a13ec037006a430c2ba907883c30fec07c80011ffe040c7e180b7207200ac0a881a1250904ee1ef83f107c6433409d90c4830f062c01880e102a251da09dce0b07d20fbc86181e1219102de0008107020a007c0158e0b02d602dc863813b28f6516c74f818707e20fa41f783e3219a430c86490c503c315c41ed8674830f3ffc0818fc301ce3c540da80830062033c0218057030e4314a34871121961bf40aa94312191061e7ff81031f8606d4018804300ae03e40158167219205549834167a862432a09dc13b21920fe48628407219a00040818fc300521f040b381532925059e09d90c907f243141ff90c3072a0f7c03a800102d6040c7e181e901f2067c27083cd26ae04ca09dc0b70f4104d60cf81b5295d02de000816b02063f0c07c801f002e00a413e80f5297e432403e90c302aa0f7c20283f7219a431426f839503d2067ca2887290f3a45c2000c05701f2008c00f80171eee00cc05b90cd030e000486483f3026a3ffc0b3813b02ca078486380f5297e01f486183f7094243140239471286a107c0c794a683c304d409d8165000243247bb81e10942430c18c80470082431478a83f501ce51ea18cc0231eee3ffc09d80012192078425090c32196530c0b380b7219a0fcc0c3803300ae00ac37c91ed063201d4076949f1d3e0cb620f949486333ddc07c8023026a3ffc09d80012192078425090c32196530c0c380b7219a0fcc02b816700661bfc38e811505be1be48f686ef0e1a059400f8017005201f4a6083f51d3e4314041809d04e2086483c82e521760e0c2d48275837651a20f0c13b02ce04d47ff80b7219a000486483f3030e3ddc019805700460784a20818f00ea3a7c86594bb28c6530420f8f152186010437c87390761078609a813b02ca059c05b90cd000243241f981871eee015c07c8023003e005ca1a8117008e010400280070e3a431478a870b0f22039c03e83f521865264a5e83aa82770004864903926023ddc09a8fff207206240b380b7219a000486483f3030e00cc02b80f9005604ec74f808303c20ff413a86f9286a47b4242949e84eb007c00b802b008e01048628f1501d60f5c09e807c83c3059c09a810b016e433400090c907e6061c7bb805701f2007c00b802b21861284a1a8047008221348628f1509a20fdc075866104ea01f209dcf77026a3ffc81c818902ce02dc866800121920fcc0c3805701f2008c00f801701e2078486184a1286a011c02090c51e2a0fdc03e813b018d0786078934282cf04d400090c91eee00ac0b384a12186432c0f0903901c203648638e9f07fa43620f0c0cf00460594a5f94c10659059e18c90c5019e04d405b90cd000243241f981871eee03e400f801703c201f4a20816721761aa426d850683c304d40f08319218a04d405b90cd000243241f98f77004600a41fe90c3072a1ef474f93550f2e38248b8c7c10799382600090c906321f6e26d90c48f7b033c06c80d1207216a678a84a38392031a0f0d0c701c2037406b81e120710c66067813500460c6409e814128f60fdc86380c72649127624d84a12186432c1fa949d21b210ec196d4a31d3d0c6600090c900560c64a689038863304d4067816528f60fdc86380dd01ae078674f94631e2904d605b90cd000243241f981871eee015c07c8fc300860cb409a90c3094250d426e81170e321c8c1f985070fe61aa40f094ad217504d61968fc3000243240c38f7701f20c6409a9039093a045c2b18719218e1c8c8b887f2893b12741fe9300893b432c015949f08764c0218cc02b09ae137c86283f507ad04d601181351d3e03b49734135a3f643141fa832d1f86010c05b90cd000243241f981871eee00cc02b80f9005604d485d817128f6033c07386f9286a3c548f687bc826b43141fa83f30066015c07c802b1c12381c354850709461274a4f8135218e0c3e21d90ca826b010c06e93630df61c8c3b181350b4e16a41878317063218243ed4507822e47fc28351fb865a3f0c02180b7219a000486483f3030e3ddc02b80f9004600ac8fd921d267a1c94391871b022e432ca608e9f26c6431c1fe843b293d4d963c4805ca687008c396521d805208a490e52ef8fe6067c0e194aea43b3f0c84a921d06360e0a8fdc3f30066)) (q (ReplayFast.packedGroup 6 0x4e2001c0010022431400190cd016e43242ae90c70c824d12001c011218a030c08380031f86040c7bb80331ffe000403d805701f200ac08c90c90276430c0ff82f504a2091c85d90950d520114283849d293e1be420f90cb23da533217ac13b21860464864859f000201cc03d802b0aba431c865843b078611e4262825b8bea15ea0ffc0031f86040c7bb8fff000201cc011818f266904ee12d80031f8604ec0a081192192040c7bb84a10022431406181071ffe000407c825121761aa40ff425b80063f0c7058011218a042409d9403023243240818f770942000483c825b049642ec18086a905ca1a2c60f425b80063f0c09d8141023243240818f770942004486280c3020e3ffc07c825b03ff141c0c481fe84b7167c000825b002243140018fc3027613b470581092806050408c90c902063ddc25083a705ea1a2c2cf857d0ba217d42cb8abd0b422aea17acfff034e06fc1c19038827700ac000807b00220e6208cc011016e4312085c02b05e9030e0018fc3000201ec01580c3219a0fcc2b940c38056000c7e1810b021204ec863810702063ddc00080f9049a094c12c909520f242ec17280b721920c3c08c871d0e7e512205bc0031f86000403b807b266100460018fc3000201dc03d8e0b00220f941f083e72192430c86685710a2a13a49c04011820e000c7e181031eee3ffc0008073004602dc84a8247049a43340088189031e40e48658e9f29864d7486190c7264e128420690c88023000c7e181031eee000405b9095049642ec123907905ca041c7ff8057289e1c6438e87970e7e030c1e480110405030e023800100e6008c22c80c2816f011c0008073004602dc061cf15018e041c0018fc302063ddc7ff800100ee01ec02b80f90282072481c81892196030ca1a849b0abe143c86440c3a0720004039802301c2036417f90c6816f000c7e18fff010a0cac0cf832d01a640e40e590c108b20a9405b80c300224dfa196c19f00063f0c7ff8047020e040c7bb803300ae1bf438885ac865711640018fc3008e041c0818f770066015c05b801107921e5c37780d303ff40e49388000816f011c08380031f86040c7bb80331ffe0004039805700460cac1e783c90b0a0e5486690c304a6096483c90bb03fe1bfc37d871d0e82513c05b818f1d3d07fe00080730046035c06881fe8657000c7e18fff010a011c08381031eee00cc000807300ae03e401187990f2e1ba4377839501ae034486181ffa18e1cb474f410780063f0c0818f771ffe000403b807300f6008c02c805102b6056486490bb049607fc12c9095218a43342c2851509ae05040638f15037a021422c80bd0e2e0f3a001c003000201ec26b8077020e059e28a90c882730004015807b07ad041e00184d7000201ec01584df0731000e0019039020e04e485d410782ce43240aa80032072000407c81070266067c93841078e561d340b390c902aa041c0019039025a000403b807300f6015c1968f1503d20734860831306560cbc16f86a9219a094c320907908f20b947bb9225076317f48a4432d816a0cb2187c00100f600ac250949f061e430a196c00100e601dc0f481878712076a0b3c1872176054c0019039000201dc039807b01f207a40cf81331ffe1c9438d851709360cb40b38f76865b041c000807300464ca49af42ffa85a3a7a0c3c003207204e61c1800104964254128907903d60964866807b00ae00ac18d81390e561d0c11393670b060f64862413981f204e40db8ffe820f000c81c800101f2431c0838059029e054c0aa8f77217643241258fff212a061c1c181b7063604e20c3c00104b2094483c824b212a01cc03d802300561cac39287410e72061c86194a90762512424d82df283d061e260941f07860bfc09ac5fd0af5041e021800100e6015c07c80230056061c7bb8105020e3ffc09d832d026a04cc3948723003e4d8c99a90c2826b000403980230269121614385e4865b035c78a80dd1d3e00040399426830f0004039818701ba035c243431988a652420c3c043000201cc01192ef0e5200cc02b86ff000201ec01583f107c6433486285af07b102de17292e104e202aa001cfff0006431c05b80d9030e3a7a0f0c4350159061e000807300f6509423840b78006431c021815101f20684a0c87290e4a1c6c000807b00ae00ac05b90c3006e1bfc1f083ed218a43341ec85b3268902de865800100f600ac21d943d07863ddc24d935a8007010c0a880f90342506439480030e4a47b4000807b00ae00ac07085632192432c00f90c328e612e474f832d0785007e01b83e90dfd000e000807300ae008c015818903163ddc74f90cb020a041c97380ad218610fc01b90c701c204ec37f400180ae03e4015800102063ffc7e18043016e40e40d081510006431c18c8f1501a60784864801f01e23a7c0188485218a1384a0c87290dfe0f840c390c2890b02dc81c80011ffe000c86381e12192007c0788e9f0316121418c8f1502063f0c01594d3010a034c0a881a1261214f439841e1890a02dc81c83191e2a034c00190c70002040c7e181511ffe0684021805701f200ac0f090c5219650f4861943f0e5213920f0c0b720720c6478a80d30002040c7e181511ffe0684021805701f25144394943f03c2430a242c0b720720c6478a80d30006431c00081031f8605447ff81a10086) (ReplayFast.packedGroup 6 0xd0aa72c3590d91538e33d847d09fe1a5ca70ce2b10114b161ab92c4a96f0d4ca5b52638432493c93154df86d64362a6ec2950282074aa6bc0ad05190a562f1841b083a0a5401754d58162023429354d38d4a19d2992d36b264953460c48f8a82c700f401d8308828b058c0a2471b8c221c6aa67c6190eb9533633686dca99317bc86c54c38a5e1b4aa60c61923554e669cc881ea97f1dfc41993b89c17172c70554bd816a0aaaa5bc5bb0fe952be1ff8516a95b13cc278849307b14cd61bf9334a95316ac32452df80de00fc01c8069288e4b7a937c1fd0d0a49baa53c19b1cf1528e98093f4a943118c89452fb8c42165240dc69725f6206a9f2d3e50265527e34285fb0b014dae01f803d0b014c96992936aa9270e9ca4954998d4a13baa4bd4590806497a989c0e70189478e2cf93128d6319ec3ca87b50d621abc2cf865523c615e2a49c79509494aae2b392aaa92313fca42c81b28f7510c25254778ed620aaa39c04f243e500c0865471a8da02c2a35c675237b0b548de5469873219d2a32c027005a106c406545f82fe05dc51154518bfa112aa27c18f1d21510e2cf83a70af1510620587cca2cb17bc30d9164a87f186c3e64b138e762c4a3a4c04d009e1672148c5e30521088e11187490e5150b634c942ca863103c215542d85964e4a2c4c6090b421a542c454278bfe15f22e2c5c50855509694a8bf6a83b00cc01b84aaa833168434a86aca82f17f42be540b88c20bfa9f7c41d08360e64017820b06054f9637587288cbf1ee432f46138ace184c3e653e3892219d29f0c6130fd94f6e01683b70f91206e33d881a868314742e68340a61319ec98453bf8c1a4efa9e9c0230249206e34b881a8eab1d5431753c390220e9c3d984a4a77f118431553b78efe14742e48808857b085c9bc802705794ed60be8ad8a51704b427c462d8eb61f0c153862d04364a2a376c7410dd94ece2cf9294a3670b548d953a58c421a8c2cb539f8d721f1c3e588090f06172c1a253938cf64eda8d9c26523654e2601e803905194e1e0bb817f14414df610d859688431084317536ba6b24dac2bd439f873e4daa9bcc7a1252a4dae20083c2a54f1a3495353678d4e48029b0c09b0be60a0a057c0ef015d4d7e7bc9001031e3a829aecf8d1d6a065482d53579fc606e47d54fad8be61f3277dcefd03863eba770c1ad03623b8276fcedf1f5a070c77d4edf835a06c476f535583223f929a9c267252d473630691cca6870884925533da7c644bc1a648138d1a204a99ac3470bba178c36e866b0a513df67be9005031e3a92734c197033239a2999d46d01594cc607780b2a65b17442ed8446a64f183c31648138bfa15e4409857aa64b083c0175313a76a15e2987c7c9249e0f0a1cec39d07854c2634b84ff0d5d4c1e2cf81fd0af5410e8218f7d03124012980c04f07aa00ba97ac5db0a511f5e3eb87f6a5df11fc28e52e7809601240ec52e1a93a15e4958c3fb24b14a8e9588c3ea53303dc9a55285a30e464427c52638b7215ea92cd3f30b7215e2927c7c900f6100410c857aa4971a5430485a10b1248dc3564135805604d2917c6b708fe201a8a6c57b22821602409c20f22991f262c093f30431173e20785cf0f9a1e0c3e48812a44f19849d2521d84ca493a8ffc59f0c5905160818144a3f74f4c0a48163060947b62e391aaa3cb1a4c34e8c7ea3bb105c29251bd8ce60b5c8de8528a367082c0fd51718bf2099c147516387f60f5a8a4c02504ca0af289cc37321864b8ca04475d8eba46aa86cd39323b24aba866c2cd06a249aa862c2cd069e4eb2861c3250d321ab284ac68b245d1c6e35a871a8dff17a437f47bf8bfa4a8a1d4c1570751049e0b681268e631a7439845c18d1a170213ac0d704e9056e0ad87be9fff05449b04fc382064a6277cc40726a51a8635093889c17170c987472f859e1cba396c6210e5915c630593e087cb0f942b8432b80960caa704c159289d09f606b827c983f035ca3540a181ae02824c8c407265907b62b581ec8b5305a42d4484d82e651fa08cc4190231164608f85908fff035c97a47f381c63be23f3c69b0ffd1f6e0a787f28ebf1ae43f3412b82d604aa15ac0d5056a50743af47c1878e26423dec08928bd039607294268e771a8c39d47a18d1a498a3c8c60127851e1e1fb921686170fd4185473186d24efc416472f84c20da419e472d8d464fd238dc5672272470237fd24b27c10e6616b83988b83085c931844327dd16ee3c1882b0d9116be2dd85c12619095612a91dc8b5b093c10c45a989d2051a09ac1350785166e07880b28ae71a2c2bf457189b6114c1e445598d4e166a2a8c07b00f208a42a7c029028d141e94e821889cb03a40649443244502fe00680be875717e43244007806e1e3c37e8007075513162e885dd051d127612b9162890f10ec25c949c88eb03d423c440d81e21cb21e7d1bf04550e6616a802e870707bc913432f81d611c2196c46f0a621b92195c16523c90c3e360925885ff102c21342f5a36618ba128cacf156a153c56c41ff83fe350c2aa8d8883ff15642a88d4c830b01d498941678bf6502a09dc67327c904e62f493928233029c049c2690125041e0898f8a8187098c23a40b78ba21b7202bc1850e5e1c62008c3e9072a114ca424003829e4cca000c00100f601dc00184d702ce000c3ed800309ae)))) (q (q (q (ReplayFast.packedGroup 6 0xb3c192867d06a2382c17790cd063a0c7c17685010fb654dc3954b2d8f422cb41dc84c7071a4c6c9534b2d82ce200e10b88030f41278e34c831d063e1abc10f815527c9244e134939c922314fc1b48b2d281220c43be89e3085a280c48889132a1e2d0c5a08689267e17042994b41a4de306a596c53f13c610b43718d6a93c710b429f891b13c62cae2a489f493c7140c33d869906d2502441987b50d5e0c94355859f10621df429f950f0a92303494a8b3692371b8c48d45c18b82085ca7b826927e20e34a94491b8a7e10b42a48d46885b10b4290c52d22661754290442da29e0da448d9409106a1f0c3d3860b085a1b8c34285fb1656278c2f584650c56167c2bc83a705fe27c2595c5fb0d0a0da4a0488310efa20d43e187a70d3249bc59592e306d25024418877d2a1e20dc37988350f861e9c30582cf165a17ac232862b0b3e16842bc8b45074e491c21386a70b9a2d0430b8730965717ec342860b059e30042f5846516de18ac986875f0b3e064ca908578923710b437183690daa246448d8a07229e1a1459585011ac649bc60e951f1b5a45048e08b4710621df4a87526f8bf60da434c82cf064a19f41a894bf0ed21ed4176926f21852cae371842d140e453c2fd8e0b183a2cac1aa8b4725c7450415e9379042e1e842ee826500560e6ca884b2b885a1b8c34c82cf1655382e1b48699059e0c9433e83510d5e1ed4a5f4b7588f614a2595d30d1779185e2f58465134e15942e69530885b140c33d83690d32185c2168689298617ec2a48b75281220d441988370f4e1ed4a2186b10de61aac08783230b3e168418292950af219b459583a7248e17ac23289850aca06542174b758dc619ec281842d0a92185c34c8b39252a167c5d986ab25c652124d3c4650aca0664215442d8a0619ec1b486990d0a17eca618b75281220d441988370f4e1ed4a2186b10de61aac192859f0af20e9c2168e0b032e269c4d4927b8bd6502a705c5030a9215945ffc46517fd10b61b4940910621df441a87a70c161a6416785af24f61cc42e6842d134e502c4d4442d831e10b42a48bfe96eb1b8c5ba8e0b06a22bea705c54918212dd634c82cf261a382c5ba46178a0619ec37183690d32098430b8689298617ec2a495430c165024398883306aa1ed4a2186b10d56043c191859f0b420c14336924713ed550e2a482612a860d544fc55438a0619ec1b486d50d320b3ca5f87310f6a510c35886110d56043c1918dad285b167c182866d248d2bee2a489f88c2f098413886e306d2185c305942d0e62152457d461784e2550c30b4afb93520d5457d5545824201f2580d54316020d444c35543869e0d544d7553783d654daaa0c30b09e954fe2a48b3caa7b30cc0be89b2aa770c2c26855398d3219e42e3470383d61c0c10155378e8208028e3c6af021e471aa96c5491829185e70583690d32185c418877d0e5e152457d4617a81246ac30b8c10a73f19ec167939e905b1864a9645c7859e0da42d786c70b8e20b2a9acea7208e062c8035533864a30525bbc35116ed52ae03994aaaa6306341a2552f8d4e0f4c27754dda27a17542f193410526082ca4394dcaa5b185c5db51eda3da0d122ccc61d0b3116c62d886a70c3a0f4c2ca552b81ca074a98dd31b2739519600d802128c954a61cc922a8187186406142d18ad60b443805301a43e46ec980802ea5770ac495d44478bfa46ec223802eaa4f099c9e355258d4e13ca223c3b7088d524633d9490aa470d6c12f82b126c14af619292bca64b17d43469324aa430e9c217482d8b5e1d722e3c81f0b8e44fc416551f8d7e46f495055158cf65452a8ec26322cd53de10b87a108860a32a09c6a7248d4ede1aa9360a73f0c94089835105dd05fe16786b702fe4e7c9db9412829704240a55167a2ce0cf29ccd4f70b7a170c9cc9198a6fb1884351937ca5bf17dc96f551b8ba24d2c22783fd08ed54662ee86dca99b0d2c1a485dd29994bbe2e487c525dd545e03882c6884317ac158842105010ece23583b3088d545619282cb06be4b2aa89c6a727e9535e0b881e8a3a30dcc8e8548586e6530227fc4ff0cf65212a1fc3252685491e2bc949d248d50b6a1f9408a54312449504e0b864a0da416786930d7252fc705942ca2831e849bc9295042e4504013807304ae535aa88d3f50cda489c95383350249543e1aa872eaa1b0984398550b827e07940ea55098b421a643ee87b50b120c44356428583fa0a12a82c827104a1f7c3da9504aa0f4e040a55505a8320c442c455038d4e124427c84ef0b2a04fca3e52a98efa1bc4954833caa0344f48c784170a7153fe1ae875c8dff182c37f54fd84c61fb2a09d41306894b161308357258a476419e54fb825253e616d8348a25b105c297912c9f5b102c7d653c584421622897d12f278953de3598807101220c441292fea73f0d9c167817f273d53d62d08586903719ec23e881a8feb0dac3fa549188fa5242a21c7b50f2a19ec25694430d55521638087b1101e5212a79c3772355530e30094c2a3c31a5c8f0530d86da1864131930ca3c319ec23e84ff0e024782708c2b11c2153c693385db225950fe418877d21891fb630d840b0fd9104e209943ea9df177414954ed8bea15e297fd2ff23314c0698083b7074953ae2fc8292a7c3159c9f0458b8c22162a8ced19d0d9153a616694e784c6) (ReplayFast.packedGroup 6 0x504c2cf915d102e1f0c97489fe843f18242d08e0a82ff087c370817f0cf6126c3f489370a6a120c49a8bd515ae0d940ef81771fde0e2480d4483926e1fa40bf821f0cf647b44d5848306ca2f545e7950529c9120e33d8699059e28fc13191e30906367251fc67b17aa2f3c1ac85a1255220448ae49ab9b422f444cbc35929ca25b68ec8d08926f1b7c10f493586b2539440f913f0902342452947e982fe28740bf821f0fd225b41b385030cf61a6416786df14424b142f48d791306466490289aa8fd347b44cb91e31435132e3bf87d1068a0cf40c6856489070d642f4916682ff087c370847f043e19ec34c82cf02fe120c91586df219a44ca241c6990cf611fc0bf8503043e135c24d82cf0d721b7c29a84831af22ce451f85671c8e25bc9218517029a05bc0b48dcb16823752241c699043e19ec23f817f0dbe43344ba421f81863474511867b043e1b8c6d4835929ca207c89f8d0917ad087e10f86e489030b3c1b3926a843f030c68e8da30936087c141c53302cd087e0618d1d1446140c9778c35127224d449b86010d0a1b4c2e08b5917ae025e1aa85ed04c2140c977869906ca342415887810efe1d4c3ad91cd050609fc3f484830902025c10f84caa5df19ec34c8325273e4eec35752e98c1a118c315529d8c1218aa68ec67b01861a641678d1d245648da68ed29d01861b8c68e4b7986ca2de294ec49b253a14cc971c1670dc94a76372869901860b3c30086b9246e430e0be847f239a1f1c28e86850b92430a937c53d1ab148de29e89fea45f167ca09522b82fa11fc35c94e5104a207c9778808a40b4a54412859f0f6a45728f6c37d0e75478e34c85a1278a48dc8ae51cd8bf61a14281867b0f2a1ed45a251c7874e167c9034a3f90121c0441287b123324a6c25285e9074e299c3d08a3e967319ec34c847f0d720b3c352837d0e761b742e885031af22ce42b385bd233220943ca87b50a7a12948ae8c0f074e167c94e4b3988fe202438088250f6214f48cc929b094a17a41d38c110f422ce28d2cadd0b422b8a899c53d15654336352837d0e761b742e890cd0ace14f46a950cd8a0619ec34c82cf0d7248bc86188110d1a1abc29e9532a187140c23f867b245e3072705d3d922b935e634c832506a64ba4357417f86ce05fa68ec53d1abd34261679204983b1c0440887b1168b51ec8ae4b4181f64c72597c26306792cb62f591cc860b46f4182482d842e4a543d082bd228245242cf949d0bba1ab49fa8323244d146e1328228885b1a2ca0340c38a3610b41b48699105a146c21680c310621df4a9f950f1839281e23191a493c711948d2491b88c618ba489c2b110b311942f5862e8303105c29440c38a3610b434c8e0b10661ed448988590186246c0c0953d252a167c8ae853f1add060628d842d01864e1c34c82cf261a0b7c33e83510302288248dc42d0a36244c42c80c30c32382c418877d106a1f0c3ef87a70bfe1a2c4f18b2f252a452c2cf920b123605f468e8d9d168a16ac6d0491b944227b451285ab123628a24f1c68b10661ed43b7851b085a0da434c82cf064a19f4861831d0d5e167c11c8501234615ec5a0853703fa278c50b49139c1620c43be88330f6a20d43e187df0f4e17fc28d842d0d3235e44898b2d252a1a342cf915d1782282c9058d730b56281c5a28d09082e44f42a28d66965b146c216952c922717fc7058d7910621df441987b5106a146c216869909161a2ca9692952296244c326859f0f861f7c3d390cd24162cb489985491a0144ce5a285491aa616ac6ab4b2d93da27f4512840b0b562cb42f58a28a19b15245db49138f420ee494a859f042e17fc345936b0d5a1aac19184fb0a0248ac18092270242244c025804f09ea24b2489c7a1252a10041cc91611225382e28d842d06d21a64416c82d235535e633e83250a3610b41b48699059e20cc3b787b5063a430c11c8b41183b15244fe4b2f8a7e30ca4f1c4890ed21ed48e382f090b314fc5ea451baa722cbc1ac851b0a922602376c61d2951146ea9c835306b219e41b48699059e1bb428d8c1d15f60afc2fc885913c615242a685450bc6107414989f31096259ca5d94dc983b0b3c1b486990cf2146c20b89e396ea4e6242cc5491351146e28d9539085a14d429b914b06a60d6429f89aa8a3754e41ac867906d21a6416788590a364e642a4847b0a4627d242cd53906b221642a489e090b3278c20b867906d21a64167885893c754e41ac885d8a7e2caa42cd39908f6149a37fc811101e1bc489a92fe8ddb19e41b486fe8d1f189437244cb806a1bb4a2443bba52a4eac9ce41838d1e132c26783bb2a89060628c88330f6a1dbc41883690d320b3c061817d2a7a060c0c08a0b10ba2164192922f261215a44f14b6f8cf21bfa5a3c5ef2881146e8fc93990a36207c89a913f23d9281e6bc8a0706b254e2597c3572a712cb635c861904c61f32216c53f0859246e2f5840f122311948f1862a91d719f4861468784164522216c3691236502441a87c30f4e182c48886870f2210b447589e70bd61194315859f0bf615e41d382ff13e923ae1b4891b281220c43be950f106a1f0c3d389110d0e1e4421685fb02ce4dac9378b45165e30144758b2c968b182c1b482cf0bd61194315859f0af20e9c21784270b9a1cc40c98344968320c43be950f10661dbc3b483690d32)) (q (ReplayFast.packedGroup 6 0x185e2fe93da84eb021413a45cb8bea1bb22d2c6bf2541162e34d858a89ff0d441aa8b0488f734248f893c4864f098c8cf8d0885a30d9c52d4285880611c20bfc6a325f505ee3e387cb10121e0c2e5834282230d3c5b3409782221b0c0bd847b0936025c2918539082e2dd40bd40978a06025c24d850d02221b0c0bd847d08fe14d45078359222904460bd847d012e11fc08886df1b0e126c23d850d0a061b840bf81810a7105fe2938d93082e350423794a082f7044404b867b09361a64167817b0d860a1428685031af20b442b385bd0ad215ac72391990a72209420f87950f6a12948ae86af07da167c19383ad0f261d041018e0102fe0d64715417f82fe26b2168c67b0d72202441294e5233217a437089ae850b19ec34c82cf02f61b0c04b849b0a1a140c14285bd1c8e466429c88250f2a1ed4252915d074e167c94f42858cf61ae440488252332179c5a0417b8222025c33d849b02f6159c142850d0a061b7c16884ff0e7630dc9778a24850b05ec2de85670222025c33d849b0d3214342818e470dbe1b8429c86170b4a457440b88110f861ecc2528547074e1e84142873b1b564ba46a945a58bfa1a3436f85670b3e4a542d28b5b144a0d5471546179b1a364c34685fd0b4a167c8ae88170f864ba46a045a58d464bec922857882f7044404b867b09361a6416786b9100e2044286850322ba1abc192817b0b4a151c36f8a6b06fa1cec61b85a10dc230f22d2c6df05a105ee08886e10d32044435c82cf0cf6201c04b849b0a1a140c40886af22ba167c38087b102f61b7c2a384a5074e1a3449a857f0bfa05fc1c58539234a42dc1be8311223d05ee36f817b0dc2364a0bdc6b90a0605ea27fc37d070a38642a3832514d50b4634c82cf0d7230a419286af1022201c2b38e191b1a0e1439d428586fa0e1c1428a591c22290a142c37d0a8e2b8a0bfc6210d460e0c2cb417b8cf61a344038701126a20443d885d10d5e1aac25483230b3e168408783011b1a085410786a30452165a088c0970cf6030c088847d143205eca728359103e44fc6848bcc82f7044423e84ff02fd04460bf86250cf6030c34c82cf0d720a1428186171af21fa4412881f0f2a1ed44049291227e0b44a0e84a9094a1abc35585cb0ad20e9c1f683270b3e16943f185f50af21a344da88c706b204441a1817b0dcd1fa68fc94e513dd13fe04b80c30dc6366a142c17f012e19ec24d80c30d320b3c35c85f70a060a1430b8d790a1a13fca72835929c6209227fc67b136a1a3427f85670b7a289c9c585ab104a524c2bc46178c2e0a1406187518a86357a30bc6e302fd0a16281817f012e19ec24d80c30d320b3c35c8a190a1a1b8c6cd94e506b25384412417f8dca0a1423e80970186140c50c92ef18561a646ca817f0ea2345434685eb08ca087c6c7849b0a1a17ec30b87b50d62510c8ae8323021e50b230bcd951a2a119430b846f221d185e3e887a50efe0b3c30b836517991d4637285c98a5e180422042858cf6030c34c82cf0d7217244048285104a23da2e4c503012e126c28680c30d3216f42e485c31c8e1b9436886cf1c561d448e687a50ff6206c48889ef06aa2cd43f492ef18111fa633d849b0fd1206e3a880970936143428186e51c8e38ac368867b01861a6451592ef06aa30fc5b087e9905a4f0c3d04751812e126c28685030dca391c71586cf0da21fa4061852f26d614ec49c8a2325de0d5461a85c116b10a163f485030cf6030c34c82cf0d722024403870110361d4440887b10b3e1abc2528325074e269c62182850bfa2d063468934934f1a6435c82cf0d0a17ec49a47e98a06025c24d850d01861a641678d9514324bbc61586e50d72140c34685fb239a11043d287d10fd236242978d150bd624d42e489a71c5524d6281867b100e30723f4c5fb0d72430a142cdb5146234a462185eb0fd21a345b3857f04c2026c1aa828491ef4664a7285e914550d161b38344860b1e543da949082ff11fc23e8d88812f025c182817e812f1b7c04b46898bf64daa265c09b167d120e5228ab523a62a921eac5ab0af9025e0bf8097060b126ca8040978dc61b94182848302fe126c06186990a064bbc89680970d1217ac232821f0d0a17ec1ea8a6d1872077c35392470aca23dc60b43d58bf61a1423285eb08de0f5449a83550136443c26580b3167301d492f4935948a2d7459f81df0d4e491c2b288f78b3e24dc3e943d5857a4de410b9141229217741ea95128d13025c0bf8483060a1a64061850325de44b45528c0903be340c23185650fa21f3c3da877d0fd212041aa8b34812f05fc24183050d32030c28192ef225a126c04b8c090bd6119410f8c390d0a17ec35392470b3e305c49a915c89973ac4a4b8eb2812f05fc24183050d32030c896849b0d12025c2f58465043e17ec265846f11ee0d5404d8eb1147f02c420e913c91ef4dac44d951f16b9025e0bf8483060a030c896849b11ee17ec2658b35012e2ea2265c2bd26f245042ee83d52a050c16061830506ca2f72182c0c302fe120c28192ef187e1a24a61894b129a126c34c82cf0bf6356426586b128860c8c08783048997349422f87a50996474c12e82bd16c126ae22f82fe926f1f0c9744935a7624ba2241c17f0936030c24195008fd317fc33d849b1059120e24d8699225a28ac4f785eb08ca1a142fd821f144e) (ReplayFast.packedGroup 6 0x204068932111ed538e1ec84f8917b231429f88bc96b7140c5ad46898d0a1a22a70c8710aae21baa6ec08f0bc9532607583f728960f6272cc1bb1cb150560398077282a02aaa61d2db0d1a0bf209ac07700f64894092868d026952fe25984c30ce952d668e8a2ca89314f44e741818a72060429a512588b2115c892422782d607a20f5c1eb00aa014c3a187410ec6089ca2483250b4d52561ca83c88447088c098470783165252051c707014552a612c91ce93a726fc06189d2a94309648c248499092215c0618842856b020415a47c7829e1f1a38ac7430e29525e0b981e8a92703b40f45321a64202729a7c647269d523e15082b4a7a74f4c0555485897a14d2a41c43f0b3551ee22f80bca8bf03f4a2f5477808a08e437c546b81ee191c23b545f82ae04529dad45f276a25da8b3c26122cd47f68fe835f06a233e28feca3106a6277a088d1fd19f20444621519fa85a26326bfd19f1afd2de65bc8bfca8d332a45f7835318a951066328d0b1a4e025c65b5435a85a2d9c4c68359165150b6a168cf906c2277aa16c35706aa28c28fed1fd06ba0d5c5fe5425859a0d4c176541d85c60b94845540b880611da951d2a31af548865178c41022635f20b1c68d02c64882a03c0d902ae06540f153f18806145a9f2c729026d4f8e28186aea66b17bc33c85a1279a47e297fc67916b54a1635284911b3d486e31086a30e91480e1af93b885e70d7c944947705e53aae01e948282170fe4085932a9d373a6c75590cd849608a26d9c2d3173133be2a2853f1b0530f62ff820d22912b966778c3d15c9367e025804f09f12b965728d9f0a922aba6cfc54d15cb2b942a58d58999b19b49424c3d999a33bc6cf83791879367e6668d9f27d24f9c6d8c5491201367e1bc8ccc9a47486c05e4ccd99de4334679469b8d3608848e18373106a20cc3ef876f199a162a677ccef06fa4bfc1bd8cef99de348a6c8d153291135562ae905e9a474f6c691854b0a862b22691caaf0a8e34f2677cc1d27b633542a18cc0983b4cd43368673183930f6679894d12964f9a61dc0ad016617e4a364bdb862e089a1edc04f07b52b8607394ab07252b5656a837506e6295a56acb8b06ee29fa4a3c94715aa15346d349478a7e15045744945928a2f6c677920315c125165ed8cef187a367c4a3894527cd2f6e5ed8db30a9235525edcc3d1b3e251c4a286df1b624f8c6c88651277a4f6c61d8d2306c653245ed53e38a8635529edd13d0bb6499a9ecc37d24cd480e2a58d5495c30de457046fd861613c205fc05d0dfa1e2438880bf0795185630a9202a7ab0d5c130836d0c32192a9e8c5f129fd4f0e2f883610d8d4eee94680c6a357180c9e0514582263e6240ac5eb0c1e0ac43aa93608ef71a3435f841d28d11b2e35f86748ca31a3435f84910d4a51aa2dfc81f0d9510be32c864d0ca6196c40a4429885e16fc214464b8ef6192c32891448c9746ac325877a8ae30da42b853b98bd21b1a8b1c69d27710e862ce85970742458a901c3651a12088490182a6a75717a486c539f84b20cda1cdd37306920d2c333866d05b6175c2ee826d0f924fd41cd802ea7331a0c08982f2a5b34b64094538b8d7e4f8a98ec50309fa366298dc56122314c263108910a5ff2a3c2a58cc0a5f70dec92a8b3ca5eb025c53e52ef97a214f45d952df991a025c66c4727808a1c9a49bc937104d40ee34b903aa58b18749fa52a98d7253f2950c1f104dd4a7e29e854115694a4634a93d4a517025c64c526f812e31d2935d26f1b45497e29e8d36a45714f463a45559ab215545724ca19222025c65052059946025c67951f19432477e2a189fea33f33e404b8ca8a3270e3418051418a963532899c0c318d143362a48cc0a18715245c950b786da2962723c5450a922aa270ccc6b018632f2708c81f226a29cc8e18a4c9c1715246354e018a9214fc65e4dd58c3253ca6e5cce31b57030c64b4c77818631da65cccb90186319a6caccc5018631ca6bcc37706e62582694c355162d347606189c899db152469f4ceb8a9215345584ce98a9227ea673cda70a7a357266ed0cb1e4e0a7c8554cd397160da45ce4ccd86420f149454cbfa386322a657ca4124ba2a42626c54b1ab930f629e8d54986f055ca5a4c1da5ea1b722e3c69d0b8d2fde2f4938a8caf1864131836d06b2195c3764bdd806600dc2564b9986f20d225bac37b2a3246225adc6950bd216849ef45898bd216249e891989683275404b89c0951b454c23a491192222a342a58cbe96430afca7549d7880a523a4d3c6e308dd24464888cd30a8632fa488c91119da152465f49118dc224422bdc68b0af5201e1658683100d24461be8cbf19ce1b7c488853d19b924465908caf19d61a9465f840b0bd6118c36e85d1134e53c44eb853916821fe4674927f104e1e9c345891096831e8c37882ff23a64a241d38b4096432c842f486df19d52c8636f8ceb173232fc2318ce9134e19e48cc8827104a1f0c3b4862f0c560ac42cf8b21284a468c66689d72a2a31325a0cb210f422fda4d3c9a719ce183c5cc49a7973218643708cec927307d411447278466477a007c7270e8e003a47bc0810175231e0c88ffc905b14f460b481b882e4b7a404c55d21d91fa631c946c8b8b1714315410182024aaa3e5d19302351f1e07d94348e0708cc38143b3882a0eca376c67f29c9))) (q (q (ReplayFast.packedGroup 6 0xfc03784770076006447785fd0896105c29e8930803300ec00a88670d1201ac4a788f10d0217a400c805e80d700ec034806f114a11dc00a806b007a00fc03682910172167c14c88a108c615cc2be851711d217fc28182c711160ac4870429980760a4400c80b8852301a403788a508ee0054344806b007a17a42f688f3112e0ec4231829b123e145c28190908173219c33e803b0d12017c97487fb0f6a23ac469405f926e466201dc8a5002a219c34489091202239c48286810bd2466441287b5003223ac46540198b3e0a4200ac867114a1a2401e803f002a242445189010d0217bc307846523f20064413888d0f8618ac2cf94268033005445188a51202183c34489090bde219c34086b300d201bc20f8473007200fc036827104be0d7415882c71d46435c70684230d99005602f803b114a005445584610c1a1a2445785ef10ce006403692a5104e1f0c315859f112100ee45280151156118430688a90d1222bc99a88ac802b005414c401b88b2437a00ac45f00d22294036801b058e01bc20f8473002a0324433803900760ac43d582790172395201dc5f304be01a4452806d00360b1c30d840b00de107c23988670d1200ec01e8e0f1ef641ec70682eb05d21fbc7d687f9104e18bc36389488533006c452868911260a6444b40b9807600e400c803d1cc63a5c75182e5053e3a6a00dc0b905460d8c22b806900de229420f847300be00540648039003600fc39d83d9103610942298e528547116c45280b90d1225242f7886721b2237c22b805f002a01a4064837b007200fc79484251ca102e6452845b10ce01a4037841f08e60054064803b0f5602e476a82e91e4502e622d87ab114a1a244a485ef10ce1a04359806900de107c23980b910ee214c151887d0fda207c8cc487d90ce00ec6e382e91c4d214e4528689129217bc034806f083e11cc02f886721b2237c1bf885306be44023d5c8a50d1225242f788670d021acc30d806900de107c239805f002a032401e8dfd1e0e02e443b91f9104e207c5a392a90546237c1bf908c88b701a403788a5083e11cc02f801501921a2401e846105320a6c6fe8dff1e0e02e443e845b06fa423222dc5eb05420a8c59687ed0fed0a6e433803b007200f414d828d1f120e341708f828537219c17482e521da00e401e838d05190a662f588670d661a048cc84610bd6186c205806900de229420f847300be0054064801900da209c40f87ab0f8618bc315859f0536116c6df83c50fda05fc14c822b1e190a6e23085eb003201b414d829f0fda08a4702405f90ce2294344801700d201bc4ab894b121a1a042f4847708c6017c47a91f9104e1f0c45a92e880bf1a2400b89570bd222c43078039007a00fc8cd88270f8618bc15682b11132181402f48b78bc6112a45ac017116200f401f859f052215f447a85ff165a0ac444c48a78bd2537a44ec36521b1219e44e88670a9622e244ec017118a230c45288c1113a01a400c806d00de11dc45c846323da08ac45f85b90b4242d411088b4914b005c45286e112a5229601c803d0fe2005c45286e111321a2400b895706ba22c4035801900da08a446b8337064a427411092871285229600b86e11189224611493a48c2b098c30a488f8226140c7cc481ba24a3cdc2298f348b9f1adc2e740178d12005ca884511807a00fc9b5857f0bce47fa1eac2cd26190bbe01d803d23264e22148c03d007e505a02fc2910895005e00b86250d86144200bcdb107aa17bc1778891002e206ca8792af123a2294447835d0d2618643ae83731199005e1ea841f00be005c00a801b2a1e4c92448c039007a1fc240dc681255d1fae245852887ab0bbc45b88bb07aa543c47443d587aa223c446881b11210f561ea88d91036229c1b688bd007200f43f548d9807200f4452836d0fd6236a1ead529007a00fca8788a50afa0f542cf8917238220d43ef920b1199206e295881a91770bbc01e88d89123154c44848b785de00f445b88bb11b324641d888ee914f228c2a988a69177543c45d464b86ae192a45ec8d90aa6237245dc68d272623a245bc2ef1c2e00f401f88bb116e451c412881f0f6a44d447591c30b3e15cc45248bb923a24cc47848b78daa22ec45e88b6a55f543c45d42ef85de385a943c5f507a90bbe17788ab128a030c8e188df106645543b488c12a2a214a177c69d0d6a4abc45680c3113e22b433f806b007200f401f806d0fd622148aa8337113a451c1ae8325104a0bbc9435155807600f4346915487ab00f401f83d4a55f4abc8e188310de2511c33f929b2a314abe8e188310efa0dcc34e92af2a4154a62fb85f91115548641886f1228e00e401e952111c21fac44a552190661ed433f832527c55466346803b007200f4a8c80c322aa22243f888deaa3300e401e89450fe222529c9c03d007e17f42c047c780861f1a70bc54911950bbe3b4832505964e4c17784a11c2d544e19282cb05d9511e2a488b8926701a401c803f00de24142a989330a56105ca238448aa23152448448bda26222f2a87c03d007e1a2ca82c5f50b01540e28086970d5d53fe3708948a9fb3d84747818f1fd953de0dc8edaa9e719cc26954eb8cc219ac269544f8ce61342966cfe9259a3ec27ffc3ed1ffd3d6e7b1944f1fdd3d3672f8f5b03163d32982c6a52609539634a85a122b9459e2f89166a643) (ReplayFast.packedGroup 6 0x36cc5e18017141a183c48f81fd05022d2a3aac6e30b8b0ce457245a58a421b7c48e84650bd616946208db317c228bc00b860f123e07f45b282818136097c15887550501169636f891d0b8a17ac232821f136a289c3428db305a625dc2d28547143117162e2915f123d171648e86df08ca140c2e288c9160a1edc2b281df11c229b23dbc7d30f4e474c60b45c5923a148436f85eb08ca087c28186e30d1a36cc16981670da224c404d85c50f6e1f4c40b856503be2b7ca4885a5159d17162f587a70f8610a48e385c492632d2c5b08b0516ca291423285eb05a6140c10f81df0aca2d743e885a50f2a1ed4a488b50923f059c36786d1123a148436f86e3083e4d4c6108c3f18824bb45f78a6d08ca17ac281821f0d32077c2b28c390fa21e543da94910d5648bc615491d8a421b7c8a78c091a161a346d982d30dc62a945d48d2518ca349c8f18d210b4a151c68a401785a601ac00b838529f124661c2806a922f180430189170b361b4488849178da23ad248ac52d267d243603c926c920b24141c549098bd6119494e49058b5653b2480c6110c162f621e1cb7906d20dcc5b5428780d60b541144223887a0f0a0f0c0f1050e51b40f040bb83764c82007c5d50bb610e4a3694ba801700cc0ab80df0ddd002611a800f0e2202ec004800b044523f60b784c12935030622b80c091ef0fdc197433f8cba0cfa3d5c17d0f5523d62818b4491e7101423c48f1a83e4b5473248ef83ce079403e48ed85624c9a474c0f70c8a0ef423b48e7882a0e92472c1230052086232fc0b10166008c95946178bfa1b042f291af04da185c01742f38d020bca23ec79d0d0611f432f447387fa11ca471c0ef058d23861bc88ce91bf237c47086df127d238647e803111c223b42f7915b0f4e209c93f893c91c324f4470893b0cf217a447e919b104e20943e1879525d2167c8d189150a062f72470c6e111bf25042a488fc912b06dc0a98313112a52348bb439b845a08bc03d802d07b1005600a839a8ca30054328477b802a1dea1edc01507b5060e00a818291bb005498048db802a528a46cc0152a3d111e00a844691af005499e45c1802a170246ac015225d234e00a947291a300549f74813802a204a467c01527cd233600a91bc865700541954399802a0e6212ac01504a904ee00a813a893b005424e48cb802a4e5a462c01524a5230e00a921e918300548b048bf802a47aa45ec01523b5135600a84d49043005441048bb802a46ea45cc0152389203600a880c916b00548bc48b1802a45ea457c01522dd00be00a802e80fb005403e48ad9d4a438c21290da915709ec13b8e48915309ec13b8e96914b2c7459e83591301228e669837306da3142450c6bd29a5227e0c29458913319ac33786652a0d225e00a8403234122560a98130912710f41099466826b04d403b8215244922460748ae0911b1a945ba44ad82e612b2445c16f2985058e1698162911319cc6664727806a1c9a14cc66f0531221e34094248743176c1d048858d02480a2c4c6790b11001e0a7800690fb0f84a4a48778312517a433c37f1839216e06888f6876717dc1d948538d1a49a2187c68d061d0c263468308907b0afc8b844218b9a108210fc695043d20ae2ed951a857b17fc15e481b8cfa44e23f7c68d23f5104e34192ca852b1a04a5b41158baa0a5204fc6b70825005e34693a0801b0054203825723d5001e07d8114800b10940038709013e001400680168537109414d40bd8386053c07d84e1017a508a3f6c36106ba26d23d5c359233912061ac84808f3b1a0c96b478383463b9a389c6a70e911c1e47288d50186254237dc0c310d50c1e34683068def062470446cd8d9a140c27e8aca8d9b2adc2808abe8d13113c22683fd01d611da327c0892975179e2a4853d15b1144600a89d6895b454c28a43c982de52fca6140bd8e261e7405e800d0791129e1ca83e1075d116e01880dd0df5108e1f4803701c2057437c43038d820b4c9e542ef80ea01cc2dc42eb8cf219fc6b642a388064d3a14dc0d90e0d0a660b784b329850a463da876f0d320c94475831d0b3e4df213fd48d026d02e6150829f216101be78d8f11053a3cc2036c5ed04be0ac413f406b8d1a0c0a034c68d05ae0c2201fc155026500f6256864f094d00e60c78e08802f00dc21283e92471005601c806911c200e4034889f007e00543d08889007a4d642fa88df0562183c346857f0b3e005c33c91b480d3005401f87a1002a00f401f935900da005c00a868d00d24e4c443888b112a01ac1ac883c80d734248ec913680d301ac00b835700da01bc3fc80b9052234243c1882b00d21b1a148c5f5119d02e600a868d0c1e0ac4288406f802e1df43788d090d8e19e4468406d802a1a3401e803f26b24e4c2bf87a10bce17d445088851156167c03688270f864ba4451406d802e0d5c89b88ac80d7005401e803f0bce4d62034c03d007e00549ac85f5002e19e44a24039a2aa005200ccecd1ede0a947bc4017802a45540348689003223cc45788e304c6234c01c8d090f021d4c9c48897002e4d8442d40178d1201a49c488970d1222bc00b8957056253fa01cc68911c601a401c803d051a225c1aa885a80d3005417782ad0d12006447988af002a225c8aa88e311a6216c01dc25f06aa4d8437b8d08803300543469392802b005445280690072)) (q (ReplayFast.packedGroup 6 0x1cec36e8607181226ec4e389c5138619e42f485a10d2a4ba43fd87dd27b930261b2939b1336264c4ce89990bd21684a8487fb25d12d765ee836516b92f764dd8543137d2f661fd830b24b12dee396826f004e0f5a5bcc8bb08952d764c985431329017e2f4805e968f14ec2a189f4968b27241b2899e93570e9c4d589fe967b2cf41b4836513412cf64e58ae18a9226ea1b3c36713952b7e3708970959f2b3c1b58367131d2b3e4ae836512c12b162d09290956f17ac3e187a7084e471c3154aab917646ba288c17101ea14424ebc5ff0bc9192e130864a92af44fc89a82cf06d2458a4aac5f127a9254e8dc91c292a3122428484d0817b034405e41f183e2086213ac45504ea1c5c1e5494f81e20ff499b494b880a4c624a4c0fb28dd1a7e9c0869e928f05cc28748f588fe19ec47a494394fa0c944a2494180ee545a48fceed1fc606a47cf491d923e17923b5c02512391d663ac876a927f07dc115493d86ca272a49dc12d241a06840d48ef4926f3c04818829f207d24d69da8a9492670d941b68c648ed71dac594493181d201f2490c36d2719247e0fc826f123b008c16e48f9809a093403e48e98f862422464c60f0c1a18245d8403b856200ea459c46508be27e2455c3730f81226e1e18be4905b01d403d82c690334ae440ac46508c632aa2e7c8ab1e0a09e4727425186aa173a0ffc2510a9a07fa128c2510a8a14fc562476b95de0dcc58347598eb21daa407c037006a00c474a47d98f7e31541bb8a6e8fa72e84525837516f50b461b482d08f7f0db41b2836b15051eee34e831c8f73153472347b1a3ee34e23bdc5490a7e153455545cf84c217cc2e7476b96320d94579475986da0da457645c78d020d4c2e3475786a20f523aad08521d60b947c346b789222282300c0cd0196009403982288b87106c3bd44d98616526218ac6970fba1ed4955858709b21aaa154c35b1651005e18a83790552005c36f8754862b4a3c18a42a985520c5600b86df062a20b461a42a99b660aa22aac45f1ab10aa636f929f0552005c36f8d1f02ce005c36f8315186a1b8c6d185eb08ca0b4c36885550bba0d322aac2d315b24f3c5eb860f06e245f45ac82b10c5e1fdc3ab92bb1a990cb633d93e285530aa436f832d0a7a2ad2196c54105531e4436f8601062a005c6d38d7115b230d428186e317ae288c6d1837103be2f5c346867b26a62d64158825f0fb2214c087876d0eb20aa46a64315802e1b7c34285fb062a0de419687910eaa15542a086b71b4d15565618ae90b8625da196c31506f2005c36f8555065a1d5664c85411505155636f8017062a0de44a3432d8dbe005c371831506f20e141c48555064a059c3aa929f14462b640ef832d20911d562fd8685253e35c456c85030ea915562aa870188ca118c68145558aaa368a341c26722ad16f6946802e895719b41a443158bf60c543c893f90d0a1b8c16f86df0696099c13687c907720d2416d802f10c223e444d894d095622cc1ad87b2895723e4232894c894b43b48808311214d0c569fc81670d0a1b8c2fd82df002e1b7c976853329f612946d392fd128a35f4517922108fe16f41c68391194e0c5413387bf11c20a24255868311d23574380846306223e0a380cf5d03323982341cf5503323972255cf871efe0c447b8431585960b7c3e48b65074e0d6c2558f871b863dfc3d883150e0116f636f8017094a369c6be847f05be4884517868525fa2554a7d81670a664bb49fc85fb0d0616f46534683a7f21a1437181670bf61aec3e945bd85960b7c3e48b65074e110c1ad84ab1f0e370c7bb8e5f0f621eec38082790ed60c5417644a585be1b7c97693f90d0a17ec35b85bd08fe140c8ac87c9074e12943dc88190d06272c3dbc3250d321aba341c503022614f43418c748b7b4fe42de8167002e14cc34286e30bf61b7c35d8d7b124228343db87d384ce496c8ab867305b622f40539375088600bc2bc83a50b1a4ac23dbd3f902ce17ec34282df0f922d2c21b835b069624842ee86170f6e2f0a35bc0170d0a17ec36f86b68f6f0ac400045bd802e17ec34286df0b7a1ade6b88a231932170e28181130d0516f61c8838d055a1b7c34286e30bf6497c281922b08fe1adc16f82cb064a1a6434189350d624a8c2de85c31bce1fec2b0862e8c6317ac23286308b4b183c315401782ce14b436f85a50a5e005c3718d7d0f6e320c192915f1586320c5e18371141a077c6858d7b08ca1f4c1c2838908de41223e9cbc31586342c6bd8465251a34dc066846f25851ede6858d7b08ca28345a5835b17861ece12f88148b4b14bc00b86df0b4a044c3db86850bf6349c2818c650d071a0c16583250d321eca3dbc0170a5a16943db880f022614bc16f86df0dc6251423287d325b223241ad8b6522be2ba40ef8be106e224742378f90923b0e242378f5e91c346fc11448c988de3e223e9c25d04ce1f4a407c6df194d1f4e5b287d317c11ede2d286850a06005c08986830f6e0b2c19286990bf61ece35788110f661d9c01e92b705e11f4e1ad88148f6f1b8c36f8ca3002e1a0c08985030bf61db43e884650aca07740ef87b706f24b9c46747b78dbe2a0a3b6c7952886195425447558d060b2c19286990d621abc3e8880f0aca1db40d981ad063d169636f886111ad0a0690583c6802f148448e86df0eaa11942f585a51842) (q (ReplayFast.packedGroup 6 0x172c1854913883e126ca4e487d8d7e177c2e986bb0a6a14dc25c9276908f19bc334816502e613ca41cc5412281206e35f86bd0d821aec41c853d0a9233946d4881b144520e635f86c1107214fc6358cbd06d20e2471a48398d7a1b0466386bb1abe27fc40dc3591c511ff626b87528fbb15746fb475388aa09f438b887c896b3a3c0c98fec88431a3417c8674815f0a24057423d847a42f411d9082847b08f4120907c873f0e7c2108243046a428a210c39f212608e485f439f846e0914120909a85e30b8c174907e85074d242534021a96a277200ac01702ce008429780150ef501b634285fb2562481a00ac167004214bc00a86df00da019c025804f00c6145c27887b080db0de40b3802126e61a142fd915929f21f2421b86170bba0d2a010c6e3067200848af806d15ca0a0a097c2db111101b603682f1002e04bc34285fb084229c45308aa1064a502428186b110650bc600b85fb0d0a0054178839f0843153400b406d802e0084097806d106a1ff2036c0170c161f0c03684b510b10e7e53a8a4f14ca2afc192881b0cfa4d0c2cf9413157504be2a68549149a0dcc539406d8f861e9c23293af238e10a2010c0150dc6005c010836306f20e7c3ee860b00da47948d6883510661f0c3b784210ea62a6462c8c011a0a04bc95e47538f86182c2f58465156e18bc2058bab0562153451e44219692341c4898bbe80db01b42a2854d159501b630586850bf61a4ca0485030cf620d441986b10eda1d4c3e187950f6a4734a48915d0cb2167c8d481fd00da300c5b88afd0bd6108489d406d864a0b8c587806d17051f7619c8ae519dd0e7e0108379002a0e7c3ee47fda81233aa1cfc5fb0d0a504c35386850bf61b049b987c9261e52741cf802b111219d23eec6850dc600542fd92e100420de49b9924f261e498c01580770a2e050c27847bb8eb606643fe47739a5e319c69993c5175500862fd868527f20054987802102ce235c29946af928a161e232846319fd0c7e35384f485e31ee400b42838506005600b831f0c1623d43c881670a5a00545f58c0516e6470c2328835156e102c6064015802e0c7c30588f5108e1e440b3852d002a325468d8bd3238617ac23288350f4e1d4c3e19523275e18bc5aa859f055a481c34183a7012a10a200ac31f11ea211c3c881670a5a005c00a82f10b42161c5d28b8512124ec447545878b4219f4349860b12a6317448487fb0ff21fdc3ee87b50e9e44d42c3903b0d56548ca0483c5190a13ec5888363230e496a178c67d1a2e2f3c6488465064a0b2c40d91c30b3e20d441991a9240e1e9c3b481fd074e0bb4178819b0851005618f88f502ce14b400b8015240e167c357881b1c15005600b88f502ce14b400a86af8a922eba00ac16711ea14b400b80150a92470c6354015802e153441a8167074e0c7c47a852d108e1e443578a9d06f20052357c7c30ea61e9c00b860b0bd6119493d95230c5e10a459b84b5855a0254341431f91ea059c29686e30dbe005c6178945192619f41658693064a2f441b991c3106620e43b987b50f760c7c47586af1b5a04b42cf84fb0a02481c6c184b52a491eee19282210f7500561a4834b002a19b42ee8748802b456400a48f58a7e005a470c46318ad211e00b81670a5a14fc422c6df1656288a3f3c1910326396a3adce8b1e991cbe7d18fe903523bca0d1c1a3037606940db8eda83474b340d181a11dc5002614f80088ddf069c1cbc397037a53da1cbcee903863e6a155ce9d1eea063c7fe40bba006433c84b818f054a02ea05ec4590179096e0618a2a842b025c4f841ed810e1b8c15581ed138a030c4a241ed842e0aac0438b3d05aa0b243058397106a20c43d387c30efa1bbc4bd82610bda0cf42fd821502ce07b412d89b88ddf021c15580c3072e20c43be88350f861e9c305821705aa26242f6872f0bf6085437789eb04b711949d7862f0b3e09ec12d85068ddf021c15580c30b92287c2c5c53d13f50e5e1558087167a50242b889c6855f14fc50742ab85561b7c4e542ab85561b7c51742ab8bf6021c04b86df141a4f04153d2371445096e1d3842883db14bc29f89c0810f0b4c04389dd03da1b8c4ec41ed85a626dc4ed8699010e277459e86670dbe277c61c88330f2a1ed42fd81ed0b921e444ea88f513a107b616989db136e1a6404389dd167a19b436f89df187230242cf929512fa17b490383a702ce17ec2d08911106a1e9c33389cd248e1194213852d081e2752080c3b5005d021e1698b3d136e2d744ef8c3910621bc441a87c30f82278c4ec80870b3e16ac4a98910810f0b4c33382d516ba277c59e89b7187220d43e188310de21f044f189d90bea238430c88330ede1f7c3ad869d0d662114423866d0592480494a825b122225f40fe85670442482c2c585f104be07b489d8321063a0a9c15583e7072e1f9c0a982af010e4bc437786e70cf204024f1c6190bd22fdc4e88c3f0b3e468c94a89cd13c625f261fc8ed275e25f48a589cc98731a74a6087c096bb0b4c5ae89cf06fa152c4b14b5d8f820b4c33689b70e761b74488861f044227642c489da967b0b4c1b18b3d136e2d744ec87c106e6277c36f89dd0e76276c4888c1d84421622604c83510661f0c3da93af22ba27343c889d096bb2cf416986e113be2d162a489ce967b2cf433683630dc219cc36f8b4516ba) (ReplayFast.packedGroup 6 0x1dc2ce851b07060a3a15cc20d0c4a17fc34581852816126c35e8ef9197a468c94a842d187a12c41ff93470a2a05d40b48393079e1b6c36c837d06f6031433a876b015a0dfc2338c051a35083631285ff0d160614a058391071a0e1c15c873b02363be48a683c1252a0a24106854f06fe0f3c6668c1f17b9106620c80c89a3733348954c05980a25bc2d089729a2f3e240c4900e9a17175493e4d078ba253ba682c02d04510dfe7ad935d0332065c73341d986fe0762677d05d1eca066c7494cd382d24e0a666c6251166118c4f04cbd87f20f72642c18f1d19119e1cf8467017e41d4314904298bb1a2c9b64c59a0f242ec1728f7696fb11945be44859f9243ac18d909c85170a2c2424c3f9f12442c8898fd51e463ac41f380bc926f28e41a98a428fe72d8c1a98b248f8f0d9435040bb9e3202ec7514585805e22e41d2454f82d2531c28a807b07fe153c2bcc68b298902fe2bc87f320e224dc82490691e0230fc3e39031006605641f38585017d30e607281d68ef330e43bc8f8905ca421a61fcf0108b241a261cc77905c60b847b54bff8bd24f345a4c68127711de68408f8305d243b22bcc047008a010478544d3880e1de208dc68b0e7653ac26986dd0912174477c857881b7046c06d4afd88c62ffa4f8c231045a0e7a08dc0df1691036e5a480e301b63a32002c49b22fe27c408d862920ca3a347d980db0009119e2338afc8237413c5a4811b206d27c68bf904520ce3a4c7dc89f10009301637787ff180a18a45384c09835a3f52313c73b0d1615cc2c08ef90ba2499a2e5c627166d119e312904f0b96119c6044afda09e1fcc81f8afd1d0d21f643e8f3c983f307c8798fdb062e42ba60fcc1f1f9a0c447de4c1f86260c6c84f41af86260c6c85041a3835e068a600c7c71ebe40fc838824318012cce33394f2923f247c7804af994e20e5a313c627102a2e8c15884651666537c57c4941905a250428a4c0583623bda538c1a714e12fde0218bf6980706c476c4a71835a3e920d1d2cd03463ba40e08f9a8fe7300c7af47c78f8e1fca4a4c1a71f3d172e2e590691f663d7c4a490708b9718a42e547c781c629c2002d04f09361f1c00281531eb212f4826400589361f1c312800508de3d7c25e906e8fbb30143ee411b9d0e40f47d5917f023640fa604c0cf01b611cc74645cb8b960f8c8354afd88ba037457e4c0587d20fc486e4c039eae18a47b24c01a2fe1f1c7d94bf7808a010476e4bbf809a092403e4bab870a2e961c1830097071f1c5c180411dc92e0e019942a8eef09143bb4b718102307a385c3e9075d046e0a98004813b057408d871d0e161cbc04e80811e7a3cdc77282451ffd1cbe7628ec10e5e39d2498c04912611f7687283ed21ad1cbe12287dc835f068c39781af03563b625aec2d1171d2d56108833306012d265a480d901c23a8a5a4ce8701ba40fa59bc46508c62a5a57ed03f208a3eac1f887c6923f070c7d947ff8dde247a3f9c7ff0fe63c6255fc6bb0dc92a767b782a51d992a667af8f4503523b5253ac5e307491f6e7c187db1e8929c606a8f0094cb16e490d807c94c3013c1fa807c947b1a9c1c541e382ae078a44ac04d112927c606f80e320e125261f387c6874749141eb83a309a522561cc802f03de0c2243ec1a9035e3f7a3e5c1570f96501a3eec3ed0f8d1f6e7a887291f211dde1f987768f5b0a741508eca88f303c423c472981fe22522e5cf650f8e3ee200fc6bb0d7e007c2e58df50fba37e429a8537093612f425c841f1b8237bc1f4887d1b9e25243d685410a7a1ca23d6c949003e172c6fa8df90fba1afc35d8535097a370443e8dcf097237bc1f48537083e126c4f8854d0a921ca63ed94570e5237c43d6804f07f247d435e86bb0a161b9431284d508d2038c6f249f18d7e1af436086bb144633946d483591bd521f643e894989ae47d243ec01f0b9637d46fc87dd0d7e1aec29a84b91bde14dc20f849b129214f443e4949803e172c6fa87dd0d7e1af44a48d8909ce37c42298d4c9293007c2e58df51bf21f7435f86bb0a6a12e46f78537083e126c2a4887da8ae37c427391f48b971afc35e86bb10fa055c2af85610b96390429a8537093612e420f8e391bc2062407e935b26e21c6471e872313c625246e984e7141e14fc50c49e38a8a14ec511487d8d7e1aec2af85610b963904a428dc8908f145428b84d709361f6c9678002903705a428a45cb8ac2391200fd1f50b96007c26b881b0d7e1aec71892f91c5a139c71284530a6e14d420f849b0972515c71045cb8d7a1aec372867110fa19bc3348d9f108e0e442e5838f23061af42f085d90ba61b0435d864913c6516c129828f02221afc36089c693c719c48c186bf0d7a17842e986c10d760a4c08889c78a7e152470c8d4890fb007c1c88fc30b96211c33786691b3e0e3c35e86710bb2174c35d81e7280a01f4035825310f9172e35e85d90ba61aec2e5887d8c921b922e5c66f0cd2101c1fd84ee803f007c334866f09f213cc1fc88470d7e1af42f085df0bb2174c35d839110fa14d429b83db0972112c37286490b663aac1ec80271015007e334866f09f213cc1fc884709ae206c1c88389071e172c00f84c10a2d007e6eb8e1b1c6e384c71d804302a609040e2831301c6007c9f245cb8cde19a4279839109f20fe442386bd0cc61aec372851709a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d7633c875c981315042a68a228bcf179c3bd8ab4980b3b8477d47ffa4e61ffa168c36505a1030606b80c091db17b44764c018bd24ba2119c2332645053e0a793768c4f03b43134b5b82d6524a111c3fd0445003e2ef800e853319ac14c4651a50a1942316c60f0c59034e069947a91a700a4469467b8cf62d6a5eec6092669236e35388da8b831a342e048d18d1a234246cc68d11b12f160d381b31bbd22de6e688b71bf12e0e1bb836f0fa52dee0d381b11de920e63bd8838966726244be80c312f5036e06d84570e6d164e07a84768737164c1cd4af981d6502a54cca990a9214fc5d74a9997ae14f45dc4a7194e227fc29f89f494e314f42a48a2293c70c4c1888fbe92830a7c74c493b8d164e4248fc2790eb1228e451891f19ee0d94653491f91462f82424c84910c122de0c48de2915b16a40e942af855e278c50c42af93c60aba44fc89f115a3d8c0c68f52915b227c0cb8dac913f3e3482d8189202507b618081ed230521f6718818d1bc51ffe1c1822f05aa01aa0fcd47905ba07e414747dd9f1a3e141708f6c8f97292c1688a488f7703d4a2c4783a9f24a3c09147379dae395c0c78ef483eb00940fa880a8e5f4564928834a8e5b1cb40d381ad1f4d1cb67f781b91f6d18a673c81b91cd9189ea0d936e8adf15bc89345cb81ea502a2bfc5370fd614e22b9d2ff155915be22c8f3a8a37146c7a88dc11fd5146e28d8dc10316398a28dcc851ebd14563dd9356873f0e7c62c41f183e21792184c3990611130e06e80e301ae3932259d0291dee115481143a392e625a44b0809712c50e865358a3506ae297a1cfcd051eea0b847b3438b833639fa15cc18f03223ad211bc605052502fe87180bf01aa3cea106c237215902fe05f90e28237090439b40b98fba24ec3c1920c80df02e40378db121a5036e7cb8ec3031e409a05fcfe121f642cc79d80bd82a6307a05bc5d7116d00162868005041a06140558027004a522c3968625041a00140c2838b0165001631293150b961a3400280b7097a12bc25c859d017a486c8b6873b05ae0b541c283a311760c042b7844a817b18941c58004816f0014312818528160f042244005816e12b4312889f000a12f40a280bd0db202746668dd314e23fac0df905e817b00140b794c70b961a3435e82b8813b130c04e8eb50316404a04ec18d0a3500162e5820d0d7a001492186a30c42167428a81752306214c18082d50e762eac1d18b7b074215bc2f24005997a189444f80b7095a172c16f849b030a3be4259811b095e00140ba838d0a2a0f7c36f83850a6e49e43ad8ccd1ba6027490a8528813b036c60080bd10fa2a640ab82431705001625986251df216740c28cbd113e02dc25685cb05be126c106918324f224fc4a080cb01b602fc6668dd3000a02f461f8edf15321cbc13d809c817f0e7c48f8573187e2f7405f4573966e18a43ff411b896618942e58b3323060e1408d44b3830a189444f80b7095a12e493c837f199a374c0658af8816f02dc92186a30b964d1c60240b7816e18941c5cef9234502de2e580b702de130434694c707160bec2bf438b86fa1894106838b1bc10ae626082b90ae50e2e05b837d02de06142ce83db298e12f426084b30c4a227c1c8948102fe18943138dc9071622b45d187cb224643a414e90b8915b42cc871911b053a2f123e5c6250d5e18a42d088ad21a63f1c85e831318bd02de0cf86250dbe0df439d8ef9016e12bc25c8dce816f18942e580b7113e0b7c24d837f199a1f2c59e918302ea14541ff811a980b0df434686bd0dba334c4b247cb9f22417c3e58eb8816f05cc9a3838f0712531c1ff91830cda02dc90445cb8b961304106816f0b3a2394a6385728b9708342e5862523460614a058ef907821a8c2fe83b108964ffc1d0491f980a33ba2e5cde5070a37946e381850c4a227c10686df06fa0e1c1bd92790196172c3ad8dd31dbe2a6448f8c0905c626cc4d2835712f1172e59b85cb0ffd37962ce94db0c4a371c1068de192820e4a6e9c96b0a86259a6e3c1730712531c36f8dc68037006c78c4dc7a68e0ffc6e384af1b9f14dc6e4c5290baa48226e3c625023537060c481951cfd040645d81010b0916f69fc94f90b7936fe39490ca9b630a9484c4dad83223fba69cc39923053486a0081d49a370e2c49f806a9a0b316417482e320ed30f61458300983f0c5c004439d87fe0e724b2c6db03a9252616a83068fcf01d403885128fbb24ec7d3420d841a14321d1d243074605fa3ddc1ad1291083610684b90c4a1eec31087dc8f7708343dd87e7087212ec25c86bd051649823ddc7e7041a0614056808d095e14a43dd47e792ca1cec1068185097218943f38605070e342ca05844a8fcf08344b2873b095e1b7c29b83871a1614a23ddc6df0a6d1d6e3dd875b0fce529c7a34c059cd23adc0ca8f8e97bb065c0cc8e6292cb083425c86250fbb3be421645ff86a20d7c629459d80f64d422c0c5ff24b1153e12b89308a37066474144c3a0b63a440c98fee8147028c8c644b19f6e418c0db8fee817302e4037446788ca25921e7cf7b0322400a05dc0bb1ef502f63ee8f7b1e323a8c86f80bd1f890f2674681931fd50e8e9d28d0507ad083635e8625041a130c26085ff085a4fcc2c084070b721a8c15cc16f23164cbc1e4420d8d1617fc10682b924861a8c31085150746) (ReplayFast.packedGroup 6 0x44c46cc9289104a1ed43b4879506be1a047048d6902264e64254803d03fa19541d386590b3e15f22bdd2891a86336c41387a71a2a117c20585ef23a610ac5a886e50bf22f34166928910521bcc40f913f104e0d7c359826329ce184c0c5818f1b1e159417985ab1c1207f42bd47518a8a1d442a28d5c9e1f251428087b718dd35762a18681251220943da8d5d0a021edc63a4f0b813610ac782c4090fd53b9615882f4940f18345034b778a024bfa2ffc35f1c720d445bb85ff19ea3c144884bf38cfa1eda5f4cbf3012e2fa2610cee519bd2bde1ac8af6855313fc1544bdf97be2e7a3abc75719952fee610809717dd2c9e5bb835f06b22daa581c7ed16062fea3f6c35b06a20d7c593440f881e1fb41af8b0489b7136c2708fd69e0f0754a02875a9d9716847654f058cfa50fa780c6790d02309a621c6792335103e621835b16cd09461b0835f15fd05ee207825106aa05ea3abc75717753bfe1aa950c9df7025c6374b319662030c5844ef99676030c5854ef7a516369a775cd6d018631e2772c0c3192519360618be682f719340bd4dab870631726b3cd9725be359a667d1e91bdd2c0e1a883551605196e6d28dab1b51196633c86aa8ca719fc33c8cce8a3b44cc69f417b8cb2194c32d817b0a392f7e5c680c317bd3b8667f80c318ad3b7e34994c09dbb025c5c74ed5859a3b5276dcd5d24de34da5dccbb9176a030c5bf442f86b210ba76bd10d09ba3f4a63bcc771ac9316e68880c318b516fe1b4869d0b7d36566ca8d5a965b030c63745bf859e0d64159c9570b7d02662f4840b08c22cb48db842b01320aca2dfc5af0b7d3b5608991e09d9b0d7c1ac8bf086830d7c1ac8bf485230b2c148433f82fa0cfc1a04ecba78a1f5c476430da8320c3418a48c5a31223141874ec5823e0432760c7d70c553ade1db802e9d3b1ec474dc3791d2f4fa44674e9586f24952748c7a1098e4a9a0bdc6b902f53a3ea0284d08a4706042914e8d8ace4592217c42f22c93a2e33c9235258d12c621984b08fab0de43ea4e878cda4e0a73cd131015a02343f540bd81aa02f273ac0c903b539b68068f87031e3aba734cea71efe063c8034e658d7e17542ed84172665398e7f381b91f5d398643b8fe9038a3e6a72fcefd037a3f9a72ecd2b0a0634fa72dc0330062397a72bcd330a0234aa72ac64708e507066678501199106de0db8f311fba06d480d41b783823bd40db8ee6966f3e5c87d82e322212a7e59b8a9e9be337c452b45b78b6e16d403e4e5387fa49320ddc0850376523a49bc5d50bb619221d0c9370741393e9b9834b04da0402726d245230251126e7c5f71b9d392e20088f88fb30dc43ec4e49887e007c9ba4e479a0e0eaa722c5d70bba192243bc1b9037e3ec2057c0af051200942d6405781fa015c43b4207840e07ea49bc937069e0d745494e4184ce2c82716c8cd230538a6117806e9bf318fc1c9443581e210d42cd4d7b85420a747874bf9967a460a21ad251086921f643e8df8959f38a43d840a381b2028a4c5c9dd13660d3c4c5498793b228a41ab8986916701e47204375999a22ca1b7c37506de26da3e0cacf0f812c065808b2306b62fe26bccd7b1289274e4e98a148f831f046bc8e2c9c8301c423b4e3b86a233125b4d4690bfe38ec1b68b689c7b47f45fe8359188538ee2ff8be49c7349d44d78a2906a6276271ac40526992d7638085548fa72d743e94e3199b635a464780971b311dde0b087769c5b25dc1b889ca9c532084714846c8fd31fa49fe4e29a3ba220c35f8dff0a46199433582fd113e38966e08549141938862a489f29c2f0ff41fb83a4841308240354c9f812e327a6bfcd7f1b6d2bde1b08af69c1f0d5c59949a586ae0d744d24d1d93ba34745164e0da23e446c2b190629c17382c5498377173d382e1b790b696ef267c5bb8b9e9c134c746b48e058a0213f46be446d88da157c2b0912888db41cc2ae906e88d711b4235807c9bff01e498f4dfd849e141a6fbc265005d0aee08f8121005e0aec90e44b18c6e12c26bdd2051af537d65748a951506025c5614a0d941a28ba6f8ca4f1492025c5254def97c647bc67c425b928a276412d89c49bdb029c0804deb9f2a406c0c78ebc9a3b347451848b3916627a2692c6a7258915562aa8d249bc337844a0c941053a0a847254941928239426f0c7ad031e2ea65d4829d05423baa5d4cef3053e3fda3d6c7ad1ee60a7c7694933975224cc65b4a0d9bc228326f3c5fd0f9137961bc81d49bc3277c04b89ca9bbf113431b85e4896318f42f241c1837607047d341ab880e100c32441a5896206940d581a1203506967d381a51fb9372e6d28dcb1b512cbe201832e867b0dac14a42c1965e0cf41308a3285770aec160807c9bb337642a0854b1a8d3766569853d155d374e66f8bd11a12324a6e7d34b0c910ad615082b488270b2c2094a9f953e117c5574dcd8b2e538a00ec5090a1600726e4c5db0ba2113422884b90a690bd62f482f52745371e0de8efe85a30b441b987d284eb0f8c13a45d38ba6177c2254dc193fe27ec4e780c31375300e20e80c88ddf0e541f083cc872f1bbc1cb81ad180536c6a8085349b5b44f429b4d058f7a076a677c4b9295d32168d28ae698bf1cd4a034c59815a023489e4bc5978a37640df8dec987f0ac45944c1f970a14fc5c7491d8ce22472604cc0928c1)) (q (ReplayFast.packedGroup 6 0x223e17386e48e0303ac8b946afa1da3f5486387011e450f563578b5d07aa2062443c5e50cea1a9c31143d58d260d441ea80c310532e8c5c44009a1d61214004850511450aa61a882a90a7e2c7a405d0ef1fae3c9405e90a88f6f062c75947ad9f423bc405e8ff485c70d443d682e30f6e0c94625853d188d1ede7a5818d1eb10b8e0cb82e326a91e761a8835b0f391eb64a28463198500661a887b705e20e7c1c1801905c6231a178c2f107062ea40c887ac85e3202c15082e185e23da41708f809017202c17182e11d91202e77781911d9d202678f8fd1017a42923eac2a11e110aae1ad83510f3a0a341c187b71bc24d7c15582e315391ede977846317251e76580846316391e568078f89031e3ac23a8c1f31bcd1ad635a87508ed706447ab43c98ed60f240c681991cfd1dae758900f0316415a3a9cfe71dfa414c3a9905483eb07bc0fa421984a608623a8cd1720ad06567c581951d651c0605e90a68d6b1ad40c681971ea11ad67f581911ebd0b9e37082e688bf117c608465597822e3404b8b9e8c9b2e6c5de80971711184e1be93da8bff501444f45cb891254eca4c42e786fa0b9c0ea940518721d6a2d1d405281e13ca2bec13f021633bc2c244bf9da20624778447b8abe157482b42e786fa00f417391ed0dbe4f6c35286dd0bba0d2c23d84bf0a7a13367668c14897f0d04619447b897e14f46088c1317e22db45f3847b181d12fe5f58bf5185a30bc5b9847b18610b9e1c4803d0d4a1cec36e85dd0bb61b7c1c7839105ce012c0a09405039244f41a585ff097e14d487891051f1a432c793901302260a84a108325170112fe01e873b0d4a1b742ee834b0bfe079c35e857d21e213342e5850911de08c425f8b37220a432c79390130d5e0a840dd832516f912fe2ee934b265a168c25f457d807a122435286dd0bba0d2c2ed913d03ce14dc2be85cb0976372445085a38ed651e4405457d807a1a9436e85db227a14dc244950b0d7a425226ccf8b05ca4222173c38f007a1b7c35286dd0bba0d2c0f3803d2a161cec35285ff09b2507c173853509224c1427c857ba5060f6a173d0f1220a3f647c6831302260b9c63d8c7f18ce31f402f8c8089b31a9439d848928ba13cc1fc83d9004e39d2266c48909b21332297d3fb1e29133e57e8c068953063c7c64437899e10dc26840099e3a3f24004909c893352947bb41f184a617f40f8442da0ae157482c4315901243ba166c29f205900f618a803c825314f46c140999b0a14f469f403d807a026436f87b0813300f436f8099059a366404c82cd19d90266166803d0932026460c8c0b0a92005c5f44099807a1b7c24c850d059a00f42168d2b1a7a026465d8e5d06a212a4887846519f614bc094888e895322cc23792250a5e223a216c4990a1a0b3401e842d0952118c2978129111e358a216c4990a1a0b3401e842d0a5e04a43ea888f199231dc6b4442d893211bc21685491c1110b6166850d221e0d44216915f0a92336a216c42d204912a623192c88933148401e447d98362fd404b8bea84c3098435c93e088bf14f4617442d832606440c688f120d90b362a182cc862b1b8c01e42cd807a1b7c166831522621ec218ac03d059a1b8c3d891ab0a5a122ca6a85450629109e7708caa862b11bc6818d59167e1c0404d8ec2859b0b3421383150f61109e60b8c130c9a2fc218ac03d062a14bc09484270a1a45142164129825212648a8442d8a8a34da18ac3150079109e27e8e56862b0c542a28d02862b1b8c237850d062a35646bb89451a62330435a83511c563b5218ac4650a8a331c7028351221d0b3601e8545002d026600a803d807a02641668c0b185247b46118c271e02017c3708c2480bf168402f42cd81320b342a18c14859b150c04c803d059a1b8460842cda3da303c5bb8c12813300f416683150132109c29e8d86884f0df4370873b1b2636346cb85a110ce32346b388eb2262205c4748d12813300f416683150a7a026217ac6e1128902661be809905ea1b846c142f58dc2322494488250f6a1da441387a7128a219c66a86810f6e0c9447592c1110e167c89881fd1a1e317422f85ef1e162d3204cc35f0c1a118c5ff80991b0a168439d8d8081330d7c306846317fe1cec04c85a11916219c1af860d08c62ffc2d08cd7110a207c89f8d09179102666c58c8706be18342318bff0b46219c488892311be0bd41218885103e44fc41287b5104e1f0c3d386810f6e025c68485051ac202648988d0c862b35041be83150dc234f218acd3f06be4b1c41287b50e7634ec2d088eb18d10b362a1803d084e0b3429d8d4a859b0df443386e10e7633146ab8d531ab61ae416685670d2a18242d0867d08fa0c5469a87fb226224246804427807a1a0494488250f6a109c3708f0e884f4a2441287950f3a1ed400284270af614dc2544427a51220943ca879d06fa1cec21391311a66395c97f8d2e884f0df439d9289104a1e543ce87b50d02109c28087b725fe31b2213c5e90c4a4a2441387c30f4e34cc67f86af1aa23c2c4848b3b0b3e10b41d38f05084d15ee29d8d2d1a921a5c28086590a3b167c8d144a98a7618942378cfd1a9211942809128807b00f42548c0b0a9230aa254c03d0a86151460b403d8ea200f46a085491b3500f63a88e9d007a152428e8cba807b336c6a182cd0a7a36242bd86e50bee) (ReplayFast.packedGroup 6 0x117e0ac845e88f703940ed44798a0a228c7e5410788f2041ca079405007a00643718db1091211ec320863b095214dc2d184f10d4e0fec40244a9a80a12240e9940f280a168c27886a700e911ee08380190dc600f46d884c9098e53b223cc1f3020d11ce23d9302840f07d491e41f3a80a54aa083c75b040e00f489e841d08364ef400c84730c761b8c6d88489020e11e4a959429097605042d4802f0d9607cc8a44207840e1d6a252c29d183d081e00c84730c8200f43718537094a36c424486330c7612e425d84390952101c28580a911f2029c8af80e50a16074c0258141099a01f40fc8265040d12a600c86e3007a1ef40eb83790d6a02ec48e81d309ae067c0a0810b0b521d4c33a8dc503123772252c01908e61904083851b0ac21574a7e410788e6041c8af80190c821292083c0190c821b8c3de81d706f202ec08344738eb60064371803d095211ca266c1410af912a6248913d030239e40788936894b1b8c1738251020f11ec083447d8282236a23cd3bd147d11ce00c86e30a6a0e768d1853684a338f42a483ce8427103c908853f04a1006600c803d0426463a1c5c54918dd084e1c5821305530e1c1c88f068427084c00c803d227a4ef417381e505521b94296839d28fa481a154c019007a44f41c582131a160e2474d93bd08de0b9c372852d283e0aa454e42138716084ca07875a842700f400c93bd08de0e2c10983c888bf054c7a0442d87861f6a1c5c019007a0e2c07683d59cca44f21e7cecd1c7613321c5c03d00320b9c372912d290e0e2ca0281d28717006401e82e70dca44b474d846f07aa1ad2178c49505b60432171c6610cca13ca16eceb50952404a155d0f11f0a0644805401980320b9c971415b8ade114c22b8f3880330b9c01e801902b61b9436782ab007a1d6ca02940f03a61c0427842ab887e11e48ba874b0a662434011812312a1056e0ad80190eb60f24a078213885a15842ae84b4839f0fc48a1415b8032056c1c38c3882b7223c00c821302b60e140ba81d7290e1e44941833682b7084c00c815b072654aca07801905ce00f409f81cf19de1ad422f82e31675084e00c952b04260e1400c815b05ce501435a845f05c610b2109c019187107be2ae904082b70de41c994ab0e5d04ae92d82c682331dac7f14075861610642258075242d041e478905881772c0c3f68af680db41643db901080330b9c0f383910dca1b44367806d003210fc23c930b22ea166c3a588f300f60a3c01294c4803301b41c481e70e5e01b401e82e707121b9436886cf017614cc21c844302561aec1c8838f09ae0464025814103920e2c2c186a705ba029c0fc94030cea230c2718265051e0aac0f7810700320f3c1788a98820f056c1098503020d084e239853f0426129464144739ae21a4c3ab415b91463e1c88190fd02b643fa18ac7790aba136418a438b80961aec16e80a703f2500c31185e504ca231a16ed4b1004a1f22155c8b3055614f423e42ab988214fc61842938a9214fc70c42139af2118c0fbcedb198d04661c481db05ce00f437286d10d9e01b405d81e70a66341405380c881771aec244879129764b540128023011602348ac82dd110d024e05b844b068e22f433686731b3d01b617386e5002a07dc299806d03920e249f4803d0282501417386e50d9e1b4435d8391071e079405d85a9291233bca3e84e30216100c2288675012616548d38b1f16021e541098b7c817700f403682e703ee14cc0e486e50d9e1b441c48391017610cc21d829327d2050435d9157023209940fc8afd1186500c473429380da0724a02838907220e3c173829316021e549af8b6d05560d6c1788aee85572bfc1588b6a852701b417381c9071250141c88e6d0eb212647368b1f15320e0c15085ce84270aac53040bb871201b4a0282e703ee2a7410981c907220e3c3ca838b051a0e0c4748019017507de03681c907124fa401e8141280a0b9c37286cf0da21aec1c8838f09121e4414985a90f7612e4085867503ee0d2c53a85bc83ef0b74a3c81f903ee11cc58f429385ce1b9400a829288e711cc1e7877911522bfa239c79d099d0a4e0f382e70dca1e4403694050d9e00f424484d108e607241c48391153a0aa4138828d07060f5405dc29301750aa63ca8213913615745be406d85ce1b9400a81e503ce0e3c1c4806d283e14cc17386e50d9e0e44109948928fa0ef2109c03d09e245cc54e821316020aa43ce8a6188c622ca44dcf930322406220cc41908951e561c587588427455c14680b7042629821c5c35506b6226a036c06d09720b9c37286d10d9e0e249f4803d0a124fcc47742a98f2a0e2c5b982a887ab0f542674b738f2a0d6c1c5406d807a0b9c37284890d9e13c427986a716e6131c0364b7da02e064c75c4b73807a122427986a72a7613c25b6c35106aa2bfa5aec45708a63c5a5a8c15902ba3d82405c80b219106560ca905895ff2c1429f8afe969b414480681891f0d2cee26b819f03a6042c2b08752885b10b42b19302963f1264149cde11531024e1498d0b0126099475b80b695fb076c0a08093005d2a763ca855d12474044759818f1f1524261f783e9221123c6a68901091d3228c1e1847d0a7a2f9a463c02f1186239a22fc6b508be22ca3edcbef0a922f9a1c5c38b0f29117e231845e87170f3c3ed8191071522ce60b853f1819))) (q (q (ReplayFast.packedGroup 6 0x226e64b8da5012e338a173c75105cd082e105806a912b50048c1488f8c1e3b92443ceeb19951f6e3ed89cc90ef2cc458d480f97863b745d04215937608544e7430d933e266c4ca8999061a263a26dc4db1dad202e5498ae71582025c540480989125262402c097163105e60bc817d15251fc62f885ef16691dae3b58a088fdf26348a389b48fdb1a3410795048f5b1eb44a24395872a0f3233fc6790cfe35f23edc9b9018627aa3ecc369115505ee0be817a88730d641b08b2486b710e41ad8a428873000421c47d582f24e1c67147bb86c21eea3e4c9a512fa0d4c4bc47bb86b228e23dbccf506aa2d8a3d6cc211b4516263d08b24861b19e48cd88250f6a1acc30485a1061a1622230cd1f08c235323cec17912691e563d08b648f0722548d9476b937a030c4e84757818e0e5a3a9c60929e906c60d883c28ea31b545c1474b9cc6069c0d68fa08d971b2c73081ad1f4506ce0d98e608e931efc53746fd8dfa06fc0d981c71dd11bf637e8dc71fd11bf60d381b11de50d9e1b389de80af062402b414b82961fba367c6670ea11b2e0d388768d5f03dc72a4663833e1f621a2c2cf068919860b08b508c970de43c145ff8be2192a2e7c0f7080609522d9c16b01da4b543c893d28b6307247e145a986ae459a2d1c0f9028d165620182968b07479c66791f28afb15142a488fa89fb13f480a456f8dc614e2261cab1098629ca297c0f1087e30ea28dc50d159d14161aa8361152513f674281991fe113d62e7875889b30e0c4a482288383070427e850319ad017e33c805e899b0b0c23544c3950e030c55a44bf8d1a3a1a137d2a1129209ba25ac4bd0a1912a6263843b0a7112660ae849884ff09fc8bb448587d251321adc35b14d5062e2428313062239bc7ce818b1f51121624283171d3240bc0c58ff6894b064c7494107820e54d224cc15302c23ed2242cfb11ce6062c7d1445f88be1a6434e8ae888bf29fc3498a8288730d7c1b08a34885b448c88f86a921ed0cde03c807b066d0f0e25f8efc873b250c533424d849a24e21a0c35f06b2297a14bc43f2821046614b8119031a065c7a44297a0720a5c7bb406d80da12d40cc818d1d010c5607694d685cf37c46fa837306da29ba10ec21d0a5d0b8e1ed84f2856b3bdc67242ab887a527201ec03d090a3f4418b90a485531224171928109e109961e0933884a3152429f8d48847b30fc5d04213853e3cb2106cbb91725081e30e83c3252507e666e8a98811b00941144019848a0832000c01900020afc1c8838703ae1ef4154403d890a0c4c1888fba800300643718001007a463c04641f3971e15245bf41af835e278c7e741bba1e2432c7938eb504820ad20c3cbdf17c5023600082e7007a07cc0f38389030e0d2c2ee808d0376072410c41bb869609b473a4187840e07cc1c4838f00020064312819f045a061ca0281c91bd63df439b82410376523c0408e82830f00040f9838f040e08b41c4801905ce07e40c382131d6a44141c187f1123e422a116d0f12016064c756421383f2061c7ec910521560c4c25241879c7a14fc0c342078002084ca0281f3071e0aac0e483890032189417381f904a2081c1c1821980de2a62109c4a903e507e686981f9219507ce00081f30bfe07520f9c001035607cc44f42079e4e404c882823d037506ae1c4809c830f0d046e54155892213c427986a71009041e0aa81071d1105560c681991cf5041e0c98fe48127122427a4001803200f4371810703ca079c00080930a6e14e424881550c6618ec12688f91c9622bc0d593c909e21984747415580321b8c0498537007a041c0f38001227a24dc238807b0b6208b2049c001020e006401e80930c6609341e1822c812700f400c86e3234636c2046d37329f20d2c117826d11b500060c3810703ce079400c86e3000214dc046804b0b6d023601e83890013079c89e8c0303b5000601e8019020e061c31983c30c76190404683890dc60b9c132800100960504a0281c91b624ef400480bb163d0026049830b1c9d000601e80190dc636c42448107011a061c32086330786099431d8389071e079c0f2862505ce067c1ce83150002084c20c40018d5e0f04261820717ee000424c8e691cb63784120845f0f5a48b40dd83e91e41000610384c317ee503c9fb880b121200a4000815504320874004880f048248b21e1c6a70b621d242d988ee873b099405d831586920d2c33680b719de5502132c7f1164215d405b421d853a1f52109ccef0df9061e00c803d26ce041c3718db109120e7431b863d030e0724a6484f109f219a4597843329ba48c20c3c39d007a00643718db126ce041c1c481e7030e14dc89e81db28ea11c43c3940507fa254433093c8830f00f4046810707120b9c9de8187280a2c7c00c86e305ce084c8af8250830f061c0834207a1d6202486041f991460f0c5b4408d820e079c00c86e3007a023462c8536811b006408381e7007a1b8c046839d0c6607e49288e4883f300f417380190dc6041c6d881e707121cbc046839d0c6613340258141280a10e410382510392110c9de863b071e029c0fc8315043a15f4129826503f50c56103848909a2198c1458a99062a10b4267d0a5218211e614f8f1e87870c941e1415582c2055423c408da2ea10fc0468dac873b00f400c86e31b6224dc89e839c899b041c254c38908f5) (ReplayFast.packedGroup 6 0x1a641658325104a1da43da82ed11d60cb40fe859f18ba25a2438c6df12ea258c370897112e617a433c86c7103e44fc4598d0912c10126024896c8fa701243e9486f809223a2436c049115516f602485bc90d7012471645cf8092173a266c0490999144602485108a37012428d4869809223ba432c049118916de02485b69043012441042bb80920aea431c0491bd921860248ace88d70124235485f809234e2184c04906111616024858482030124080485780922aaa42ac0492951185e024861690a3012444b400d80920032427c0492941170e02485c29097012446741838092060a424c04911b9210e02488d8888f012422348418092235a2e0c0490b81045602481149077012446a481380922342406c04910251c4e02488cc873301241cc425580920952383c04928b504ee024813a893b012424e41638092058a37dc04911951ade02491ce8c5b01244614599809223022bec049117d156602488bc89ab012426a44b3809222ea0f7c04911710766024880c834701248c2402f809200ba03ec04900f904be2b090e080cf157c98d40658092131c08f8b7880c7446c2b0906280c31a3435e86a50d6e20fc29a404f8dbe47b41be8001009e01845db8c731ab61a8476592fb1989018602780610bd2019c97f850100c61a940324067976a31c44ce8cc280cb17a446486790cf6466441388250fbe1ed43b98489158901860008867111a0184031cbad1a7e3074634406196ee14ec6a4404f8002354c5d88c6d0bd226744888867111a351429d8d3a809b17b4316404b83de40fa024c0490dbe013a024c04b00920134030892d0a86242a030d21b009221244958049243621242a18906809f01242be892f0a86243a026c12f0dc9012e024812f124e150c48140498e0e16640d1812f1076018c030804f0092012c03280670ab2486c9428a65009a074c43c887b10ea21cc43685a102fa12cc420404d80c60184032812f00ce1564532921b0e0e135c024804b03b216640d1812f009a0124025887910f621d4432886b0b42088485a90351f823c4c7fd8463287515660d1812f00c60184027804d00ca019c3728843109621ec44086fb10da21ac38983632812219441a87df0f864f1443a85590b3e23b435c88628e27068c425812f0dca21ec031806500c2019c44086fb10da21ac421871310ea16844a988648e271c4c2ee918900291bee0d186fa90971c1c4284843825e25342a489028e0f018c030884303d11b169e694528b3304bc030806708ed068e0cf804900960e5c030806303d104be097838900c6018409793e903d104be42886e10e0e20ec03180610092012c03280670b3204bc1b18397110221ac43d91c10cf2030c41886c510da1bc42f8928910c64d4c434412f90a2012402581a310d6018c032806100ce1b84440804f10f6030c43694e1025e213c1a385e30fd61dea2ccc8510092012c2cc81a3109621d22ccc70710a21b840318061009e0134024804b00ca019c1b1839708be220443a887b0b32187438986790b3e21c437f903a90a3012c02481d2909f018c027804b00ce145c27847078dc61b8441d8707109e36cc000484f92b221fc2ad890a8e0f1b8c370870712b1212e027804d0b561662424c849124a017c47d48498a02150c97f88fe85cf0b9c3314841809601241cb886e9077210442f883b0dbe212241dc84b1076210442f8db30029212e420885f1096005a420c84f10762104430884b8ab6212a427c84110c214fc4278e9b1091210e1c493e89083210437088549083210442b921b10a23074421491b8c1a246a4cfc6991d1525f68768561208d07be2b081ee92db25f43d046c992da1b224cec35912da4e523e9c68d04d21f4c45547e1810e20fa3e9d18b1a711bd62fe92588d430b3c1b282630c1e16849e282210d421f8409686f5297a076a1e3c5e90cf20f1c8cd88270fbe1f4c4df93c51421266e1b0888e8fa7266429d8501143a286c2d087d29333287c29d8a14932b2bd41ab8bec932726c40008a690a96304a4c7c1bf03723f424c5c54119c91d463a8866292fb0ee4455497981ce089a4aed31709e5242648484e924f1252636a868e85073f0ca6c8142824f040c0938146822f0a0c08b494385f64ffa49ed37f25e5138e18b815125ed049e27484e3024d24e620288f890732ccc4c645e79072179a49ac5610abe43e2316c25f056218b248fc60f0b423b049e2491d94fe088452b490d95b6025c55d47c981761f22326c64d128924269c0919091e729cc02f8a7a915f092445746b9a6a60052193c6b9064d23c62f593be91d312442e1913c918f27944748d1311e600046d98cad06b2231c68a837d11e21b8439d86c91a1e344468688270bd2182497f85a10f86157431548f39536152c67d48f191d2344c33c8d1091d31b7c68a88c793ca153454d80011b66231a473c3730d3a533a463cc5b1959033692b9223019922ce9d4830d918e22cc37086df06fa267439d830c918f1a94463873b0dba26644c9861f13361b7c4ce805f133d231e1be88b392ba152c4c9420b85aa082a3dbd0ed201e431c3948fd4887310e43db48af87060a1a38ac71510b522ae1348df68f931f244c548a9836648fc37e47d38cf24f7a3ced3b513be1e7467247bf8d96268449e89de8d971f644db836d131d198e3e987bf0cc62a520d9c1b30d95)) (q (ReplayFast.packedGroup 6 0x894701824b1c9638540b08e32801b0034717843b0d5d00660c48dda801b389c0068de90032158c7154089a48a388a00cc00d1bd20e3470a8e2700a215ac2b4816907fe006471982570a9e1adc6de80ef008236ec01880810112051ca0080f91b861d6c375849b0a2502262b484d709ce388c5b88717063100660b480e100a215ac2b4824507e200646fd824f00fa24c40778dbd1b76010401893630102055c2d186e68033091401a81572802376c6e182390e3e1bda006c38d1c2a159c0448e2b07fe00342be81591c6600641278e031bf6053493c9401039607246e18e1d1b7a0b941528702829b00d42b3814d02ae07ac3cf408981e605941c68e151c4e01441f78249177e01f4701823104ae093c0228e331bf6058401a87af0ec6017422d80d71b7636f404484a2849315a420083f51c66388c0b087e30f2e0f920afc3eb02bd08e62b582e5040505862b386a9048a0fcc2d3415f8ad212841d7415d8806143a0acc2490af9055e2738e23008e01440a683e726c9054607080df1c4e381c1248850829b15a42b384d709ce388c1f383cc824f08d411c8e07001a38ca02cc569075e129c1ef8e2309ce4d1a028c0511bd205446e881571b86040c0ae8e1502be38ac02c814d1b7215a42b39401024e4cac26b849b0982388ca2a8e1e80a3014402c85691bb60e3c70a816102b2054c7158dc31ba23f0ca00819f0392135c2738dbd1c46116449e43d9840637ea1e2cf4303863b4a1ddcfd103863c7a1bbc377037a06e477143779de6070c7d1418d86ee06340cb8f4e861b122427984f90a120f6217fc48909923f0c8c5895c84e71a8c1bd886484bb097444e868e84bb0eec45c8753113a22041dd825d083e18942378273145a17ac29e8a1f11664f6c1bd837d13b6194417694df132509ce24485eb04e613ec28482ff0ace168434a93bf0ff61fdc3da86590d5619dc33e88a11366021c954830c85ff18342f58625144a49fc41387a70f860bfc31788b3074e0ac43458581130909ce24486a50bd6202427983c504e6289493f881f0a9614f417688b314361f34433855f122238fc95442738d2a09ca3e6ca25143649fc433888f103e24446f992a88ea718941dd854310fd09ce2f585a10ea61f5c9df425d913a107c29c88ab113a28b445583bb1102107c312846f14121acc205860d0bd648ec72188270f4e1f0c3e6842b0c5e09741398095055a4f1c4c448ab913a0eec44085eb115622ec10f853d1172286a455c8810776227445588bb94162f7450288b98e76152c1be82ec9157220420f862508de140c894918f0a19227636f8887877617ec2a48017141a4f04538487b99d228ba1ddc9fb110e370444389ff0d2621ec1dd89fd110217ac44e89810dba22cc44bc2b10c5e1fdc89a8e9b112d22761dd86b913f9221e1dd86df13f921ee1dd89fd0c16221a1ddc9fb11022f744fb887b13fe1884351927f104e1f0c2f5873b11660d8c1c2837b0c1e01344e782151376260444e83bb135121ee36a8a710a9a21ec17648979baa0bb2447c1cb27b5221e36f89fe9103107c666487b9d3637023e9c9d314321f4c3708a128fa71f4c50a89d3143221ec43c89f290f7285c2f4837d13e6118c29e8a0f0e7621ec50888c7043e44c450047d38dbe22021ddc7a1042e0eec1dc92270bc21f4a440c9d3143121fe43c8a1308c6285443dc37d0dbe1cec50b8bdd142121e62a582ec90eb0ed4436423d847a33ca439c3f728211bae375943290e314f459f44319bbe10c46e7477b83b6075407380c88eef123c16d86748dbb005c3bd88f517320b4c00088448c3f000450e45af95ca337a233c73b12210e8e8618ba108ce0e8c8618ba087472e742d78b9b07462e5433d891123da292c2a58b928747187c1d18b968c3f187c8988b908c3f2e742d78b9b08ca2f744888b930a922e848f6854b149516be86186e11741119e36f8b9e874714f45c943779fd206447ae4371a23a423488c90f3006a1dda175c93520961574824401598f20bac6b883711ade1b846b58bbb0bd20054665899d14050dc636f8d7105d7221c00aca0308ce35b45dd82eb0dc635ac63c80151ae20dcca0488350f862d0c2f682b1123634b2175c0151ae22eec63c83731ada35bc1758edf08ce20c45a186f12785005600a837b251d005600a8371002e35ba1b8cc1b06be1b0c00a8d7100020dec55c8bbb18f20dc429a9104802b000455c8bbb06ee186460d8d6d002a35bc1d18b4308cf31e435c8d6f08ce306c501853500020d7c55c85af0a9a35c22d7cab906f644141b88bba88cf49746b88d6f0a6a280c2338ccb18f216bc2a68ab88b5f0de40009255177647445a1446786b231e434e8369059e255c2d7881f27290e8e33e869327a10cb62ee85d701d60312176c96705da15244bb42ed8dbe25d4370897112e617a433c91990dc225c4459860f05da0dec41387df12e625849e2873b12dd0bb641387c30dbe25d437089710bd20bb44b1835306ae257c4ad87a1042e0e8c1e0832d08ce18aa176c6dd0c3e0d8c36f897505da256c2f8837b12e6258c45989610cf20b3ca8e46dd85da256c36f89750d4a1a8c4b9896b12de19e491488250f6a40ec2d08ade8c3f259c36f897505da256c36e861f12e222cc231888e85db21c492e82ed12bd0cb62cf8c5c85db1b7c4ba86810dc225c44b989611692) (ReplayFast.packedGroup 6 0x1cc353822b1c0501160038e33048a00446f4856900060fb41d7849b075a107c0b7803700163744021856b024a376c07c93f11c4e10942118dbb0dd2521c0428dbc802315a400180071c660fb41d7849b075a107c3138dbb084a51d4713400782de001c0088e270ad2000c02283ae8023004471185690006001c1d7849b075a107c0b7800b1ba210946dd86271bd2376ca4381a11b7a1ff4a5c40118ad2000c00383af093605bc6dc89911115001e203816f0ad6016c1f483e11c4e388c24e8e07000e37a400680f50e8a01f4755873d1bf6080c10082df04e209e4a0a8dba800f002c6e881ad000e36f4075894a800f05bc24e8e07080e002c6e88007109e23e470a80bd1c05001e2b5856701e236ec1cd8e03053e1c541124003806e002c6e887930f161ce43a1870d0e6a000c6f4800707be016c02a83eb07d20fb41f08e2b1c4e38cc71180111c0e014c6e1804701d603c46de8dbb0352216c14f839b1c05014e0058dd1008615ac2b480fb02b21b9c0cf81a900fe1b5c6de4047801637442b5856702de213c47c8e1517b6380a008c00707da38cc1f486451c4d001e0018de90f161c8c0058dd1002238ac00980071b8605bc02380df01c205447038e271c06376c2e784e31c29011e0038dc3006e1e140088e2b00163744021805100ba011c7038241046a090c11d8e151c0638cc6fd88b105f652aa023c00b1ba2010c0288785006e017411880111c56001c6e1816f0e72214471380471b7a24c42038e3328ee08fc70183831bf5011e0088e2b000e370c0b780031bd21e3c384878b0f2e00dc0238e2300b203bc6dd829b1bb5011e2b4856700a5001e0018de9002238ac39c8735000e011a029c4550795001e0018de90f0a1c843c987410016374402980df01b203847038dbb1c4e00642e780071c2a0b7c7178239087e02bc6fd404782b2004e0058dd10342376a008c14d000700dc001849b002238ac2508dc3283e004c6ed40118f261d0c006878f0e121e143c580370016374402180510ad615a40238e270022033c07980e701da01747038dbd1b76049c120823b014202047018e151bf609c4373894301f6370a008c0471c4e05cc3c98743001a1e2c3cb80370016374402c80111c4501663c287930016374402180510ace0fe41ed823100ba035c0718dbd1c0e153c5df8255049e38cc7018e1503d637ea023c1730006011624d93f0801b002c6e8856707d60fa41f683e11c56389c7198e2302e603d449c85111d56380c70a82331bf5000e3c287210f1600dc0058dd1008615ac2b4800d1b8603ec001814f0dce0b7c0008ddb1b86063c0428dbb262236f2006c78b0e4600dc0058dd1008601442b5856902d6003407c86e71bb602140418dbd1b76039c988819f039a04cc0988e1d09c20c4c18d84dd1c4638547018e2b04960f6a006c00d1c564dec717401385be1e2c39187930e82002c6e8804300a215ac2b480ff0dce02140418dbd1b761ef49888271033e073410281311c3a37ec18982fb1c2900363c587230016374426e816b00163744028855d1c4e45ac1c7819f0712385409b83131c39002e6dc856b0ad2003470f800b0026370c0819401008e388c99584ed09d638ac1f58045075e1e4c3a0855d1c4e0fdc9fb832b05be108411883d8808b004c6e18103008a002a023c00b0026370ca0084d70206003470f85670dde1e6439c84a7008b126c9b740138016376c0b2800d1c3e00dc2b5856901fa01140cf81c91b7a010404286e70dd21e2c387815f1c56016424d8013128e05741fc8e2704fa388a009c00d1c3e15a401b800b1bb603f402281c91b7a01042b580850dce1e2c0af8e2b00261e242b384d709ce1bbc7114045801605940068e1f0ace4b4c26b80450f321bbc71184e71c5615748b58e26808b002c6ed80fd001a387c01b856b0ad21ce40af8e2b09ce388c02383e10dd20eb40428083083e36f43278dba8017002c6f485610abe389c71584031035002e0348dc3008a37a40068e1f0ad2159c26b8141027e15842af8e271c564cac711804707c20e543cc87970e720eb41d7841f09360a8ca3e8e071c66090c00540699bd2157c71594391c5d01166f480450abe38aa022cfc31b8615847138019001a387c02881690806464493c84e701f2388c2b68116801b0114713800d007315846f4400d9bb603047e18dc3001a381c0b2926502ae38cc03482491c2a1cfc2ba871d1bf600e4a498dba82af03049698fc31b8600cc0068e07008a389c071824302ae078a124cdc300d2385412082390aea37ea034d39f0aea01a2060c0451c4e03040f1c55d1c55062626b9244818303046f480450ac2389a060c19f008a389c0068e070ad615a42b381cb0392376c70e8dbd04ea0a8402080851c460304995870f01f2040c37480331b8501160228e2b02d233bc7174161890e38ba0acc01903c50116022814d8abe37a2022c3fd001a381c028856b0ad2059419580f50462376c0a692d324ca3f0c01180f90212370c01981591c2a215445a8e331c060fcc02280c71b7a0354042881c82b3370c01182310ace05647198253127237ec70182e50e060a7c0638dbc82b3370c01184d71b7215a42b383f302c21f8c3f287970e7a0f3411c8e231bf615dc469414d9bb608c40b2800d1c0e15ac2b381cb039238746de80d50542396438887470f36)))) (q (q (q (ReplayFast.packedGroup 6 0x14ac29886e100c209cc1bd88650d2214ec4cc83c7142500360c681af030614c40068a2f104a1ed48d1859f11d6272a0d7c53d0a7627cc24481a98d160f041d886cf1141068e298853d13f9068629881a1145a14c40d0818d146227744e481a30dc20df48f688b314521a8451241a38a820bb20d0d44903360d5c2c588b30cf21b2429e89ba833714f44c0418d8a5621720c4c369059e1a7415941839352060c2a489b483071b7c37089b3132626bc4d4854b00be0bb48f689ac82f327b412e8a2882c302e4176415f892e0e920aec5831bdd03be06e80ee82b306345a64075a99201d20abc63f0fd1016602c898682a300c439b40df8d16037a0a7c00106b5053633e9512826f067c3a8413380020d02098c415274d049e2f0832c82371b043bb411782ea33ba07fc671097d03f62fc82ba81b700c406d407581ca01d207dc4b30c2d03e60f0843481e303e436180f106ba0d4c58340f9962e314c1a78bec81e72a045378357146d03c64ca8be481df26dc4e4835712f503864db89a306a6272206fc3bf0b6e53b206ec0dd06b234a206ecb0706c2314a06cc3a306b2061a06bc8130fd5034e244850907a60c7a02ec05d0872030c2a48cc506c22c72068d19f019f15246e040c185a2198a029c1af00a502f6333944e815f0d2416d926481470b843aa40a187760f140cd8e51038639ca04ac6730cda0b8c44440898d1a1afc9c2886a810b3f0ca6c92648107198c3a88e0b05a20d6453740819a3a383c8cf407f84ba1f6a034c50514850176a168b2906b22d9a02dc98f201a07147d0405980b20d641aa8b5e80b32c8c1b08cf080ab050c0a4849502122282028c89b002900fe6f1803f1c2500c60728030808b3394021c53d198d00fe6eb87291c3500e603d8509030500de3ea803e8063027402a8037007207342d8901b1f4e00c418980508063016c02a8001007205ac07380370b6207340288fa700860b7c741803102a6016427084dd204240ac02283db11fa409c118901f01ba121202ccfa72036067c02c405b80aa000401c80370b623e9c0e6901b033e135c028831300b30b7c1918153026e1cac3a69177286e40144578ff880ab00e44bc809c80a30e3c805404587ee1c0472688f6806f02741c4809d071e00e4028809d0b620b7c1c8822d008a00dc0c98dbf2209014e85881af1fba0c5c87b4051813a00e40008978808f3b1c0c99114808b39dc0c98fd8807f05e456b403980720b7415c81931ccd00e67a98e83021e02540cd82dc806f39dc7528e831d7a1ca475640338966514200cc2d700d5004e35e8abe8023270c4e5897b0c2217fa006c7ef1461002e274883e800f18949a240039c5e00dc00380131bd203d40018e1f07fa4cea003c00b1ba200346e180fb003238ac008803f0e4a15a42b5800b1ba200346e180fb000e010c37480031c3e00dc1fe894f1b7602047178dbd08760cba00cc037003236f40018e1f165e10ec717401980163744003800d1b8603ec0198dbb0072388c0688459003100e60018e1f02c200da00cc0430102070c00c40338006387c02a80031c3e00dc1118027006e000c2068e1e801b000c70f800d098205bc9f88036801b00dc0018e1f1c560034717943d00564dbc0a640078006387c0198dc3000e000c70f80370066370c01a8dfb006236ec01c8e2b01e210f42b388df07fa002c6e882ab1126394c2ba8e2303460c7c71984df1c2a1aa4494403981e20ff40b784c1112601f201bce270072000c70f80531c560ffc713800b1ba2010c028856b0ad205cc6ed80ff008a36ec01880dd01061ba437387190e0a00dc6de80e700fa08c402386f91b860f8ca6593291226388a01bc00b1ba203fc0da8036808f15a42b5800b1ba2376c07f80451b7600c402180830dd21d1471380dd0006387c0298e2b07fe014403982310df2011c1f88e32808b000c70f80531c5638bc25c84430089015625c8e2e80a71574713403781ae000c70f800b1ba2010c028856b0ad21ba400c872508aa04cc0c48e22803315ac2b48d228023000c70f800b1ba2135c26f8088801b000c70f8007898e38ba001c5690006001c71583eb02be0eb41d78dc3083e126c0068e27084a36ec31385631bd1003600180071c5615a41f583ad083e0ebc24d8e2f134e14e2003c0030ad200447138403003237a400383ad075e107c24d84750ade38ba003c0111c4e100c00c8de902e603d403e8231000e370c1f683e1001a38cc71187450a223aac39e8e15047237ea00cc013000e370c0088e270032100c0058dd1006e38540ba8846806f38bc2b4800300aa36ec01b841f075a0f8471183ed1c660044713843301b2001c6e180190016374407d80511b72501c61b80a30e6a0b7c1728271075237ec0f88dbd0c6a1c0201bc0d90022389c0058dd1000e370c07d803700a60f8471188f71b7a0ea462f40558022165471340538032002c6e8804300a2046c1518e06802315a400183e9075a10946dd870b1c5e107c24d80111bd20116076853307aa1432008c56900060fa41d684251b76001c6e1870b093600dc20f800b1ba203ec021856b0ad2521c6de81a9167202b403f86e90e1e034a003c00300a236e42b4816f000e38cc1f683ad075e107c24d80111bd2011470a93f11c4e10940708dbb024a4b6c445865f0052008c16f82fb04e202b43f38dfb0e4e) (ReplayFast.packedGroup 6 0x3461c1821301a20a1a109c0010406501453888b3073e3a5c73c82a109e903466d982250e26271c1218a9906ca011202ec87116b100d61c78034808349cc2a88509091254ba01ac0d10002079407f81c903960e4401a80d1000236cc020886f00ba1b8439d86df0426086426782310477244411d823f0a7a338402f8cde847f013c660423b99c614f4662423182fa0d646d28da11b3a1a8464b4219874605f45e98baf17a22f3c02f8bd4842740045d4900d07460d6406acbd50a7a2eda02ec00110de01748008ba9153101760008db310de017406a81cf839e380467241cf8a7e010a06ecc4b0a7e315206ac0011b6603540be8359048603746d486e30f5a0ad400a879108de11848578213219d0376061824481ab0e8c0be8b8517ae030c5e9405d9e3e4304852829f153101060688001244e083c06880010cda460ca1786a5028200d40e581c9072201ec10c80d1000219b48c1942f0d4a050401a81cb03920e44020805d218240040c98ea080bb01ec54c805d17520a7c4a081931e3d01eea3287eb083a00ba02ecff7214a064c74c404181a200043369183285e13b435392270d4a19a40a081c903960e4401a8db303ce0f5400780410dc614dc431807b0486035402e90a481ab090c54c805d08f101ee860805d01b90106068800123061b942d98623051500d60688001047e00d451e9226806b03440008035285e2e9201ac23f03960344000838300d60b5401a84e7008250e4180404180021ffc9fa873b258a174422086e4806b07940f3823f01a200041c1806b00f623e403e82d5072207240e5823b1b6604b40ee822f00020b7c118806b0592086c39d8243048a1a6419087710de6091c87a910321a23cbc84791210652010406a803504ee073c2b24247848e1aa480490eb032643dc754855d052e43ca123cf33203a441c86a804101aa064c2168ebf0aba0a5c1b8424584a2339a121c9c72456326203dc48900f61424a97893e847f034400081e501fd08ee89e84910476170c1c192268477080ca028383014503fe07f8894846b08d445940d183960794459823914e207940e58391116608e40f38e97047639e429091310fd610246858dc11a3a03442a4861b0fe2000c4ef8327139508ee74b8e2484731b8439d86df046a3a5c9ed87d30a8627e44fe89f716ee27ea11ac6e1168e1cec11a92670bba0d2c11c853d137627e44fb89cf0d4227ea11cc9d5143e270450e86a1143508d60a394f90fa508ce80d8ebd032644120b0c5610aba3d8209ac6330c76179203bc6e100ee05841c788531d3a04d20b0c6e100ee05849f58379108207fa0b0c385251d04d607a822680ef1b84169834d251e0e246d9826705a601dc2eb826b251e08d40b08073026a08ca0b0c5dd0d82099c21a85d704d6049c2f1846b0dc60b4c320838510a601ac7e181610a0e12a4292423580f610141fe8507123104d62ee86c104ce10d46d986e3024e178c03b807d0666214c3208fc3023e04d4a808535288a0582119cdb304d609b431685e300ee00bc70b807d0666214c09282330bcd058629b81ab02c108ce898847080ef0cd403b411d84da00ba03bc07705a6214c035811d1bfe18f431b86c101f21904323868d046a1b4c3418232846b18f431b86c101f219043238e4126e6141c40684a904da10c2119c4b1087609ac283422d869a178c136826b0b090896125824700d505be0b7886080ff01fc12d422384ba27ba102c36f06cd04560a08114840700040c1420197f2060a0fdc45708a63caa0f8c4cb1a0507161bb81c5038e06fc76c41c39dea070c7d341eb975240020f1d41d21060ba487841cd82260bca0dac26707120d2a082c105069106a607a9496831717dc2254157856a0052079c90d122102561c882bf012a191c00f815701390256079809507221d6a0a2c50b0a121352079c2c5057e494499886391c91025637181a9012a0e44a0782bf029e191c23940958dc606d40f08095028a191c37181a907220afc00f838d070e055c083928f115e03ca04ac3910dc606a40da81e1057e0b0c1628db10242047c25b84d52a5e073429b84cd003e3f0c1c6838702ae02548b48349020e03ce239818b01e5073609084d52a5e047c37182bf058a0e4473c852928ca1c4c7e185e3083a00bc8b484f103f61e1c17d847305d60e1c1a4818b01dd06d637181b50399078625e84b52a0252120e6c64707220b140e6838703ae0754a1784c703c215fc2ea85db09c907862fb8418839b0afc0ab41b58dc60e4415f85df0cde15fc0c084c7024213342e987bd070e075a0d7c6e10bcd06a61c881a9070e1bf20d4c19f1045019e0338d5520c104a60948d470a7634f2094c5430251068e3ed89ee807f00fc71b4047808e40aa0d0d1a3078217f48e58e35089d066e0cd8087a262021c0c6c8451441021e5958a230d7a287c4c18679010e283c24486a5031a207c89f81a103521224187883f13aa0b2459e93ac83430d5c1ae89d5061e060a0c6d1472452060c1ab87e0810f063450e8a1f0cf2260c2f689f503424ec4043418d8dc229c2006c52b031a003451186e10a5600344c185311442287c33c929b104e1f0c2f88a1d13ea068628e92e8810f147481d400d810e06340d0800d0346263451786792536209c3ef88b31396477c50c8303144e1474905408783420ce400680870346)) (q (ReplayFast.packedGroup 6 0x14ca069c79d1cf90346232809b0be618c43fc87a30e9e50c42158ce50b9a4eda024c5fb02ce4d642638301071e1d6a022c59f235100ae02280d10056012499f402b8086107c02280d10c061a1c06984650bd61b7c00b803b01aa044c64182bd26f21774134802b1786236c48f8d748227087c15e93790bba09a401588db19410356021804501a2180c34680d308ca17ac36f801700760354089809719b60c1494a87fb0b3e16941d141138d1a323c94a83050b3e2e3c3fd85a481ab35a42a18d3681a31b7c00b803b165203444028b4a81a31b7c2908b590dbe21c2022c04301a6119436f8017007600040228a4501a215042908b58808b000436f8017008a37d401d801700861b7c301804501aa2fec02181df08ca1b7c01d81130aca152c2818d3682270d440bb87cf0efa1ccca74819d02262f0a06ad2eb000211946688bfd152a140c08981df0aca1a143b687d0808b180c00086df0086005c9e0879d008a262c54a40458002119420f804515b230d40ef83511fce2a3480740458002119420f854114da0d4402240d38dbe034c5b040499d22200c16b838d00924e72069c6df002e180c6bc93c124d503460008b2916962c1452284ff0a06044c0ef8177033a159439987ce80bb14b46bc40438dbe005c0219441008617ec9e080d4808b11bc80740438f22011400b8cb70086453c6724043802e010a022d14f008a005c29e81f6808b3bdc00a403b8dbe00ec43d40418bda295c5038ab080771b7c12280d100ba00ec020804513261b8c4a286df01a62a8408a8a410c16117c8d688350f8621641588a56822b117c0a991ac81a7034402e86e3128a00ec02289931b66034c3018915036a05640e589930d0e25140ab8545022a322a0abc99302ae056208ac009227a04540ea41598a8a231c00481d5285e05620dac0451326034c02e803b07120e141c381c90a8a231c89e81b52a56342a0e4c0451326034c6d9803b0dc625140e481cb98a20e8c0a991c283931b8c4a285eb008a264c06980d10076055c5c5854504c6322c0e4871b108632720e4c40b18e1055e2b88153906a1f0c9d993ae81a701144c98db301a2017437189450076182c069846502a62bc40ab85491df1055e30583550f661cc45c541538c16314459283a30d3a0ac4a6091b110b1034e6598c631dfe21da068c6df008a264c01d8ad51b66228a056c75b087e1ad202ec0451326172436e89c700771b7c022899300761724673403b8dbe005c67b804513261b8c4a28d2708ca00ec0be8da70a4201745b283550f662f8202ed46526f100ee36f801711461b7c00b8cf7194e0b3c37189451a4e11942f5804513262f84307803b105e2d943c087c3276618aa020c6df0081011616f80010dbe01046758ae880831534626403f93ce097450e4009871200240008203007e0104538883b225a0112020c03f001200041c480410dc601fc41d86dc80830e24004803f0082000410180459166370468e87bf0a920a544ef4041800220ec538403f871200d43bd86e1007e11bc35286df07121cec004820300020e3c01a81e5004e0094011830d024614e459b822f199a014c4e2403f801200044598389006a1dec352838924ce1b7c39d86e1006a0e440f38027004a0c349de8535105603947144009871e0e2401a81e503ce002435e873b0d4a00fc18680270ef500fe34682fd230619cc27c857b09e50026004803f1b66271c0fb853d02ad00fe01f85210dba00fc02087910dc61aec01a839103ce180c02280ad01164ccc14782110c46034c43440458722085c1464041807e1e44068852103ce02cc0a980d500ba0b7c1c7838909ae00d41c8819f013601041aa804480833abc7388ea700823a7a0a9c03f0a42271a06acd030a7a347a068c03f0f221b8c1c781e503da192c03fc25b00fe088a01fc6e5071e0e2401a81e503ce076c01f8301230619b433984f309f20e0c1fc82070a2e512c186403f871200d40ed800901a200fc244811f09e64c5c06a40dd85aa082201fc68d05be0e3c1c483910a6a00fc9c240d1806a0e2406881db00120374047877a81bb1a9c33486e50d1a04d406e84f1061653b206ec1e101ab00c453840d183b602443bd4009871200d400440418626054c13f403581a2072c01a81e5008203549ed823481ab1efc74d8a70808307240e58391008200d40008db3071e035436f81b51532051c10e833b01b903560e5838f000236cc06881c90722010401a81f50dc21cec9ed82130746086406a8359200e3fd41888b8b17122dfc02f8b8684271cec0a3821d067608ea06ec0dd06e601120fac0011b6607240e583910082034401a815d071e050445181f501b24b1c41387a704260894a8080d7041a1d642a491d31265089629b8c1f21560c448784213a77a2a620fac0011b66057410e806f06c236c43ac80d70b8214da0dac86b0a4250ba0a3cba91fe60a9477640d183ca051c0688001039622cc01a81e529f208e43df40d183ca0e3c07f404183960794020873b0ffe000411c88b280830e0c01a839103ce01040da828d098a07d486680d10dca1aec30193330f2250bc1808001042503461178383268213142fc828f04d2076423e87b0808300d40e581c9072207940f3838301a2092c45a9369045201040168025285e0c22068c38301a250bc180800114e23a5c109c6cb1419) (ReplayFast.packedGroup 6 0x20600b808081df005c0774051802e014201bc017006d03c600b80f081c3005c0704179802e05e2034c01700d1020e00b808280c3005c03042e9802e15fa172c0171a390b8e00b843885c3005c3e442dd802e365216dc01710150b4600b8dca8043005c01042bd802e2c9a15dc0170ca90ae600b83ce830f005c0c342b5802e36c2159c0170cb502ee00b80ba8563005c20742ab802e148a152c0170741057600b815c8547005c6bf429f802e38e202cc01700b10a6e00b8c84852b005c3f94293802e22920c0c01703010a3600b91fc8223005c088428b802e5402144c017270d0a1e00b921284ff005c629427d802e323213cc017159909de00b8bca84eb005c6624273802e3502138c017156509b600b8a5884d7005c540425b802e28b212bc0171ab5095600b8d9684a3005c573424b802e33d2124c01719b1091e00b89c8848b005c50b4243802e277211fc017141508f600b8a248477005c4fe4239802e28a211ac0170a6908c600b8ad6845f005c5604229802e2baa112c0171461088e00b8c72843f005c654421d802e2a4a10cc01715b9084e00b8ca48423005c6db4209802e354a103c01715c5081600b8bb683f7005c6c641f5802e33e20f6c0171b2507ae00b8d5683c7005c6af41dd802e36d20e5c01716cd072600b8d4a8373005c6d041b5802e29aa0d6c0170a71069e00b8d008347005c5514143802e32d2084c01716ad03ae00b8a428197005c6b940c7802e34d2015c629034e00aa011c6fd0366067c06380230d1a015403880ca818f1bf40cf88910195008e37e819f262206cc7e1875b018e03a48ea93bb004608140a1919100f251ac03340c78dfa067c98881b31f861d6c5e283932466008c08480c70692224407582050d1a2424033419d802e14da0b7c16b02dd066600b868e832f00ec17a419583c61f72079c0f314f505f6536835d148902e601880b882f705ec58c8549161505ee3708b15161605ec0be853d162105f6576801712f62c5c2f48867160e4e5440f817d161a44c4584840b0d66098c9f0837d162505f600b849b0a862c3c29e9501162105ee585854b146d05de00b8daf193e2442097c9e104ba27e2025c04b0abe04ba0b3d18b28f219d2056c0ad113d0586110891082b3147c2e1415790da49420a9c1fb1e5a116488b411da7f204741a34147828e07aa08bcd3f1a5632ec04b8c68822b035453e41138f6a1da447593070299043e014802303b1006e5ae801a81ab2a3c04b8abc81a7337c04b801481a31b0c347404186be0bb201dc0d115d20bb453f80d515220dec8ac82ed01a600ec5738993110a209c3e180411481035601d8ae70bd20352069c03b15ce0bb40688ae914fe17a40698a9101ab267452b40d380762b9c069925d06f62dd45208a570e761a944cd8adb0ffe00142ae891d2151034e1b08359195d034601d894881670a2447140b19df6330204dceb90aba3aea03fcf930aba3e42039c5e90d8901760dc81bd1dcd015e00b86e4808b005c29b800d0a69010e23986b502c2065c0c8855d1fd9005e02280170002010a00bc01700ae1b5402e8549098501762a68016808b011402bc8410db9011602285210086011402b803b002e1b8c2e4805d15ca152403989110b42539440b87c3275e109a039c017008a010c02b85450a92210c65d40578076005c37185c900ba140c28c80c30a9a15240398c57002e182c01d80c30d2617ac232821f02ce015c8d6836300fe1e943e887fb0aca4ebc42c81dd0b3e0ab48d49207252a0e4c1d380d305f6045c2148199032901fe2fd803b002e1a3434987b50d62510c8ae8323021e167c8c1866d248e31b202bc5fb08ca005c305803b0d1a0b7c3498835106620c441b87a7156e4734a21877d0de61734208865d093e159402b8343033210a2039c03b165a005a02ec54919710126490938f06e63122022c03b0526005a021c0450086453c36e4043809201143c880170076010c29f8b408093453c022c6e3008a012402e897e8093012402289e90bda00ec00b88b30c321a4c36e8375112d017602280170daa1ae40d14049802e1b54371807e808b1b8c00b86d5110e2bea021c76b002f005c36f86e314561b7c00b8887008500ae0d68e6a802f1b8c02186df002e00ac04d804519e60d5402486d100e601746d1817d1cf901760228049002e1b7c02e4073802e1b7c679804304e2107c35d94710c0e05ec02e8da2809300ac00b86df008a33cc1aa82710086107c024859b0aaa4442024c02b002e1b7c0228cf306aa010c04d8eb4808b059c021841f08de1b4402184650056011413886df083e005c35d8049022614cc06a92d5016602c4a3880730d6a0094263811520f603442cf8506822b181c13882b1047a05ec5eb40d580861194015809b04e21b7c00b80d48227012402184650056026c13886df083e005c29680d301ab3ac47518355047901260218465005609c420f839126620f22022c04308ca00ac04d8271083e011402480d50a5a034c0898ea307220f22089c043083e11ba06ac0d508de3b0a06ac59b2662438a024c0450086119401582b104ee0122069d2d50b36197c35a4049808600ac04d86df002e00ec48b93c1101d01160fe804308ca00ac04d85f304e21b7c20f80170d76011406882770bf6527c1d384290f522004315860728e2034c00084410092))) (q (q (ReplayFast.packedGroup 6 0x1994337866b270a1a7c03781ad082e043ca32867322a60e44a6b918300360a5c04682e11246016c366408d90da08da00dc1810ce61994337866b270a535c8c182b50d3e08d40d68417011e2104037810f28ca49c48a98391018a021c222815707ae006c17080ab011a033200dc28f0706033415c82bd02a6006c6bd829d0542157478640cd89b6016c01e8a76818b105ca32839101d6535c42080c4811f2104337866b0cca1a7c339839101ce4c442fe94d7232e023c8c18d07018b0b8402d8226816f0e2402d408f8cde0312034d3110e961d6c7e18979036a023c0d98823019a053c9478068811f0e1c0da80cd024e02dc047412785c20dec0d140cda622342c68382e90c0a0332047c1b512f24c447e1808f033a0ba4685851f0b8601a436c81f10055023e4bc9311070a06d400b806d1f86023c03481df0056064c2ae91971fd5023e9888d0b041608dc3028127011e01940ec8234816f4c4442082d3046a06741a684c7232e02da0dac979262202720d1c2b10a9a053a0bcc75b010d0306060874902f105ce1b68619166617fc17240c9827e0752037c38f00de014c0438853072205cc9a3850d0b3a12b4a3f94c706f20fe41ff81830b7a53e49fc8027091a483c2bc8101126e02461ba877880a705cc25680010d1a014c9a394c70779014e2568053268e14340f3817301be015a029c6e1095a00d4000837d03ce0a140cf806f07220e3c286859d09b2014c0e580c901221faa029c19d0062014a0bcc1370f9503ae6838178809b08a401bc0370fbe1b84103826d04d606d401b87c30dc2081c136860f0d46188439d836306f6013416d80eb048a08c489881a30bd61194315859f1b564e920dac219278a094201bc78105da08bc10e8037036a09e212ec543035d06d6136826b1a120d4432881b4806f087401b826c845f08bc11882458a7a06ba117c8170dc2081c122822f06f61cec12894e50431091617e848b061e06d489881a30dc2081c136860f06f61cec1288279053606bc10c867d25221f5c4784037806e1d7c13542438cf20c4a0d7c245035e18941448271048609745589131152e2a7c5ee93d71559097613880d1035d090e2f381af051a09c48cd88270fbe0a241bd8a730486293455693c5156109160d7825d048a2ad212ec1af154e0a241bd8a730486293455691e3156106be12e81af155d09761578305154e2abc146827104ba298c3708ab505da0d7c8988a970bde29cc4738a4c84bb1224144868d05a622845398ab5051a0a2452691c310621bc412e4305955e1b8455a8e1104e20a3414492ad04ba010453142af955e1b843dc8ab4851b0abc1384289949a29cc1388289051a0abe33c8ab0851b2a1c364827085132a1c182827084bb09c494d935314750916526827114e60dcc5b78ab08487188418c423f82ca03fa044c089110605643f5423b8222030c0784087810e1f4a0e1c1c31dea06fc79841c3838e06f480d405d80ba070a110cb7b1fde06f478140fda52a1e8410b939d0b6a0ee413480fd06110856122825a810f08540438545145d085604380e123be030c5704087855e1b8410a854313f20df42f489fb0cf21a5c28080870d8e20943da86ab0b421cec4fb42158a8608ea0bcc86d13ad03864ed89cf10f22d144ef86e1168a277c12189d923da017e02f8910810f088404381790042060c3288221042a150c3e9408781c2088404380212296060a10ac0e113ea44c410a42218a7a0854010818328920d5c070914b033505e65a0801481c3097407080bf06ae25fc312812f0cf200840c1919b104e1f0c9d98c0081c318940bc402180420d4c4e7802106a6038448882210a920a32110c8b9139d00860708625047a090c110836300420a341be82ed048e22cc04b829104c608fc3bf8345051244c40bc422181c208f439d82e481c30b7c19482df0cfa492c459822101c10ca619280e0848b0914176855b04750916194824306f20cb4122883b031a154c11d432d8aae08ea194c0c3048d0c9e04c8543009d0c7e1ae834f04950c6e2a1809884ab1a344844099942a0c9c18f8255064e219c04c4255864e000412a8cd706b22f2418d881f227e342464543279596152c69f431f84aa366418f8cd706b20624645431f8002095418f88310de24b749a98b4e863f366465f8bc8863709541ac86ed25ba4afc6b28b4f2296231a18cc6e106231cec93383108273168418c831b0272017c5314139827223aa18dc05f14e504e640b88110f861bc46008139150d0c6613581b5064a19f49a1826c86230c4c1888278862f2b4c29d8ac884f309e42a18270862700ec4a2431186222b1c564805f15510c4628085430ae62aba182c35905d9045608a894485fb0dec25542af8a8e0bb214cc37b24b505ae1b983a282870b5c76240bf817e32dc2a48caa817f02fc542854b195502fe1d18143188a1b8465888190bd232cc8f6891f122101be0c2806f02d6001437080bf142505ae426806f05320e440b584b5298e015c49b8527055d02fe2a189f880df0e2417e949680a702fc029806f10510bf628684bd0062072e01a81da8213042429f81ca83e3152c2a681f080d31eec034422785da525c1138a9d10d602ea0bac40702ea01f217ac3fb0b1d078611a92b50339009601280290f05005e00b81e081b3005c06c414f802e053a179c0172869) (ReplayFast.packedGroup 6 0x27146308c4f18de2e247468c9a80730e2c6514013804e005401f92bf00263462019c5431765009e01980271912009c02380391925009e023803300ae009c4a2849b012e2b946c180d3111a187a023c02700ae0df439d89450a0600fc359847f0a7a353c2b38695008e3044637880710222fca023c057004e146409486a50a7a0df44a28163016100e6013861300ad00ce4a28033012e135c57281288067150c637402780ae251401380330a824bd42d740278672009a019c94514fa126c01f850301aa0dec18885dd2312299c1ce8bf305da20441af87670825004e0099131025100761d8820f07821a2c01985d305ae123c9c0810c80270ec48d183c10bfa1a2c009801d05a60c0c2698bd90b2208b200ec01309120ec48d1825307821a2c00e84d1007219b435385b900f22394133834c80730f04244868b003a1344a0286c12346425408d8675012601e416c86f50b1a03ea00ec6c109120ec48d18253078217f434585090a16134c03e86a70cea156492493ed0152549a009c05723460ec434583c10026007426984fb053e25142cf803f23da267c53e401d8912134402b86bd0d4a059a009c01309120ec48d1825307821a2c2dc82ef12a200e417c806100ad004e00983b1041e452c24491a304a60f042fe86a72796108489882d71276099442484b3008a007493b80a50eb500fe01f81b90a7a07aa01fc03f040e152c0f5403f847200fc02386a510de0002023c1dd0a9207aa01fc1eb0a8607b2013cae51bb100665d3864d178e44c429d8bd0801b1cec00c81d503ae009c93386a5027e4f6c07285d1008e12240068d070b3214242778075033a023a006c0470032009c93385d10dc2075c07293db007e0e4c074800d058e20b423b875b0002027406e8065033900fe00c94cd03ae1b8401380470d7a1cec9ed92670ba2176c07286a500ba1a3441f82f70eb6172c0228af9007d01760008891066e011423b803f889a00fa023c01903aa50bc00c802724ce176c2e886e103ae0394a66875b00ba1a2401f40278032075ca66802701ca05e2013cd2100331b840118319299a006401185db022a1fac6ec401980461b54026802700320c8c01181af0e760c4c36a804d0bd2209c3e192e9104a1ed433c95030b422b1c9ed853d15a1009e36a8023009a17a41c982ad035e246c3fc86f10033090c36a919b0099003600883870722018c006886727f216f4a7c802700d600640ce8235008a12cc080848d076a0a6442b80470cce18842288cbd12ca50040f04019870e0034a7c85bd27f2004400c84b3010603dc9a280470ce604aa041c387001a4fe4a7c80190b7a009c2234019801a018c4338011003204ba035c387001a53e42de93f900c6219c008839124ce2234249950b071a176c0c18123008e01ac236920f0b32145c2d6808d012101ae0ce8235008a020c2cc400d870e018c008808724ce176c00682e9007f04bc04394f1003314f401f400d80c60e1c043838d0022542c933800d012a0064035929910550256031838700ba00360438391070e499c2e8950b0e761a942448095001a166428484ef00ea075a04ac5db00220682047c011072211b427780f722e5023601393fd001a0ed4041946b0891020e24483d10261018e0088056803300640c19225032900463238387012a1b840088391011a06b428d8083057e11b403181d52a160e34321863f285e135410087bf07fe06549fc8dfc811b191c04a83870dc2020c4598011057e023404780a3027e13541d985bd01c205cc50640a381060e1c1c881d4811f023400882b4811b0e1c04a82bf010e16f4013841527fa0edc0c54083812a0e1c1768391004502060bb80ca80230e1c1c88011012a008c1764011870e02041c8801101921352008c08d00220e1c1c883371bf218e404186c109c9020e1c3839100220cdc9f580810dc2051415f8082811b0e1c1c881d6810711cc033808d022208ec0b580f08103020404a8087057e0e1c1a48083239200340474083812a021c1c383490cda199c0408011057e4fe42d686e10d820b0c1c894db19a6020c6f287c0811f0e1c04a808706920d2c2f1808105d24722040c095010e0e1c0828095070e004404393f9232a190c37082bf024601e40b78045098e4a34017841b02be0d24336920107b900460088387251d004604a88b30c8618e4370838d057e0b0c15680e1011e460c26c8bf905ca020433685970022062430a8a26811f0b1409080df09a90236046831f1325023614a899280d7093c0594019871a0c0400c812500f201ac3389227111650bc1c38391011a027459e946b1c1902361c88387034a03940e882ed012a50341c8846c8107028c180818280bb08d415a81810276021a023ce17281900de00480868037454c938803702ca0cac0f4870701ce0e2400d942f03860bb406d81ae806f0e248a983910036011c8eb86e10e76364402e82ed006200dc041873b0d4a52b2041c3130d9a0c5c88f8f3f21ce4bfc1508a5480bb4b440db40478036011c046918f1811011e00d838f0722364402b8625008e2d6c076872f05ce44147ca81912035011e018805d0466011c0dd86cd25ca0d24041408d810e212c0ff401b856a08d4420808703021994337866b270a01bc0d68417021e51941c8801b01ea03b40468a9d01760e3c044401b856a08d442080870302)) (q (ReplayFast.packedGroup 6 0x8200cd465083a003c420802107321a340178093000619449c58199002202cc17a84f1014204f40428018801f00bc049841d28ca1afc00192710722006c8a994b31082220c0108159001e0e6405881550ca24f2c2768fc3014200a411581370702054c04d807f041a37040c7814681631074a5992d300060e240e2402f883a02dc0178003030a12b43ab402f81620a2c8c784b9016e1074a3280330ca200bc0cc80ca816f1afc42082550041024e90c80928143519420e802f1f8648cc05080b190820082050c41d0732083c1834093882e37fc001916b0dfa0e5c042c38510820a0c010407181ce000c0388149038901ce420915906f200fc2f3400d86fa0032035c03903ce0794035801100422d548c188690ce60b5c0398d0b01761bec1fd86b7074901ce01c803508f5012645185030092382201cc021000600e418a9311010a01ca01cc06b0042004468380ab0bc24c4c049800300ba0e3c1c48039010a0282049c00312f23f0c039c05d071200e41bb405b8c121684039403783660754001402180b600dc00180b10e96501405b802101264c440d840b78042016c3ad803700b65014058874b0005016e05880370006016c0de81c70712403202dc0b1006e000c02d8165016d016e058805b1de2039c01b81e880b702c40108037000606fc1c4805b1e3e5014a318e6c8163008415c8037013f152c0014093804200dc001874b1cbe5014988875a808f152c63540418a82000a010c0e1030600dc010804100060cf4459404180ba0b92010c087008212440c180e1006e000c0238093044a1a9412d88b30cfa00841b5860f0fea1e043bf87df0f6a2b1411e8291048d024e01b804d8a9a000a023c18301c200dc02380028083060c070803700060104023c8a71165010601b80030a82063201bc0370002080c0708353010e01641724037808200041be80370019010600082e50002038402082030b8e2b82020c2030d02000407089cb0d9222ca01dc69b1221000e0208197008200fc001803b054a013433c804714ba297c51a9229103e44fc6848a46808f00ec0208003008e024c04f825d14ed027e01f805d01a64f6c310824502723242049c003008200ec0268047007e0a9404983a300ba034c60e93088127024c026809706ca293c5199147104a1a2c089805d0ba2034a049c2cb009a19e404985bb0581024e19282cb0d3200fc02683a31472451c412876f0522058418e4047807e0a9402e8363009a19e401f93b9104a207c3da913f008e23ac16582910b420b04488404794de43140bd403b808200fc001804d008e0bb4099805d0076310c4128093013e1cec1b1829114de4eac524409f8076013462188250f6a1da4479803b007e053447581fd0b3e16849b6868b01e5024e026803f14ba297c3648a4680830354541800314da0134020817d148a451c4128769013e000c06a804115060bb4049804d01aa29b45229147104a1da402680d507622b0ca8a8ae881270bb4026800301aa29b40208a45228e209c3d3848280830354541800314da0104026868101aa0bb41af809301b62a52049c1990125010600180d51506179c0fe8a6d0596013434080b1233220943b480d51506000c536804d15d201040a640b1809a17bc552913105da0734561409f83fa0534574400381aa034406e8a951082013406a80d101ba2a5452d8ad905da4d4c52285f106c2097c96e8003104e027c0d7407780ee004419183850d5a02c48c440dd809a03540688ae90cf22a0c176835901b71b2452d40d180ba036c068803f009a17a40d782ed0a862a2453b899d14a1036e068803f009a17a412286511516294c176899d14f10346068804d81aa0132058c59f016103562a481ae81a71894188401381fa004a03bc0770025033609a80128023004400940cb8fda004a064c52f0025031625880128183189438040bf8c4a164a05dce47002502ce49b80128163391400940ab9642004a052d5050025028e2358012813b34940094095920a004a049c83d002502463129258811f0eac009408d8b56004a041c641002501f631e801280f318dc00940758c3a004a035c5f9002501962fb801280c317d4009405d8dc2004a02bc6490025011e33c8681132500fe1bd94cc807304dc0604033891e050a013c25902e900660cf88a88027004c02b80590031004e00985191bb1006600985190251004e0138013010e00cc01f8019002600e466a899d178d00ce01f8019007200cc2a1899d1981009e2e280468033011c2e28027007e17bc00989450cf200e405f8087132e0062013c0272262011e0098d830a86351a013c0270026358c2a18d308027011c6ec8013004e011c00a8039007e01746d1869d00c22d4c2f88065060628744808bd106c225141b9875c80cb011c30f40618026011c74a861e80bb004c0138047002a1224352830f0c3d01661be80090019004e0238cdf002600fc1ac8a1c8027011c009881f227e28740238cdf007e0d646e940478072015c8c78613128a1a6414585c50d4a1afc17f803f28ca4f6c4a29131092211bc02e862107120e1402c847312fa13ec28480471d16167c6e68bab0c0230141ce4059853e016410b830080bb44c423794650d4a4f6c35f830d0ca20a7c023838908e5011e25d89088073324c53e802718fa00e48988e9b007e47b44a28679007e) (q (ReplayFast.packedGroup 6 0x2bca003cbe10b7e2e2a001c00700062d6c01a83890062076a003c0072802003c01881d2800f001c0018005001e00048c7800d023e00c40e981d7002236cc1c2887d002a22b4913846d00f201f407c401589121a3441f801509de4904236843d10e5005616a80050a12139c04e91a7002a271c0e781f928220d640ad81e2802b218c0e7804d03f10036a178018800f001402e4003800e3f0c00180b90712012a003c031000e06ac0eb4007801200c4a0081ab03b500160028389001900160cc80050046001c9ed8326800f00140cc802327b600dc04c4005801a00cc006801507220e3c0cc803f00420b7c002823f000e14048778fd7220643243949010800f00340cc8015071e00fc010823f0036000c1c882df000e00a4231804e80531edc8804007847e117405f83f7080a001c0bf80291a3600f2014c27d00b6321a00ac199007e015c00a809f0052150c02c82490332016439d81fb0d4209da014c19900b2150c13e4015833200fc0208199007e005413a8029005e1cec8988209034e17ac48f820480af066401f835900ae311c0cc803f07463074233405783321cec0cc803f06b2017a02ac53d03c5005613a801503910036007800d03310066018801880a3129482e404d86aa0d640844045913e0114056402d833a08d40f080a703dd00960168024809700c40db401983a60062005c00b001e0024037400b801e011435f8e9b002e012c0d680211cf21c4ca95800b0309012e3ad802a809300ac007886b0001011e015829306c20d5413a4045801e14ac1458045005e1174026804700c6012a023c45d005e0114156804d08e63a6c01580010a560664032806900ae01d43ff804900ce0e1417589f100a2157402a819901c600ac20f836100c20adc1f887650f1a011c2344069805e066422e804501c601342398e9b0056000429584170d7e167c066824d0092019c1c282eb00a201541ac81c100c309040cc82df00560d641b08653056e1d843ba917706621a6432c86ff0b820bca024c04902ba0d641d1829d0ac240ca02ac2870545014624c942f0cc10136295850c808b00bc2958033001e00ac0008db3008a011e2a185491c6101160fb8545022d007600e82aa8083088c1ac8c4680670024007402f80664ef402e8033007e44c42318117005e00da019c05d08ca238402e846508c6069c2c38c43103e44fc01f8815005612040278002805f013c015c033005e00aa019c033008a388402040458a8a0102019c0330a7e0102019c0450012011c1bc883b138200cc0c1804100e6260c8a3881f226a470c459403380821a741bc80330022287c3ec83930cf21bfc03b404780821b540674045809a0106019805d054e47c4023802100824ecc0288838808328bc023802113961a6402080450a5627bc93f88250f6a19e4356832300a2200c41c4051808e03840108a2f0082011429589ef24fe207c2f78843227a289c204826113fd011e5178041008a14ac4f7927f104e1f7c3d385ef0066014402389cb011a0a045134051808228bc022852b13de49fc41387a70bde167c023c03300c226ac9044045a3e201040d6841709ee2832020d18f1042021a01bc547000500ce0cc802f807e021c02c802e805708541124015802a008c015804109121a948f693d9041208142e885a100665174279830b07f21a2c0484033825a088c16787c6805714ec1394029818e025c11140158052150400a4029802a008c00191ed005214f462188270fbe1dcc04b867b18d900a68f6803f06fa020415d86a10a7a088a00ac023002a025c014800323da0054011850300564bfc648402b807e0142014c023002a025c0234023801e008c6a480590635008e02c853b0131007633580890041006e0cf800f801e00ac11a819d004600cc00e8021003600a47e1868d2a0e1224132402b805e006c0158fc300060dfc9888220805f0074010868d0052006c0119381006600ac7e1800f000600bc2369197044100be04380210d1a067411a80450912134441f860503c210dc21d8b3d005e019c36d838080470074010868d0056000c336866b0046015411080370cd600cc00e80210d1a00ac00d8fc3001e07843ad40558036008c00e802b1f864c443ad866b0cda00843468037810e22841c040238056008c0014033803a0084346801b0052242200ec03f003900ae00d802b071202ba015c00f0036059401085e70d1a0152014c6bd003b003c2f3401b8052006c0108019001e00748b581a9024205c48c191c9017a10ec0ce401d8052006400d8021001e000c1c4838f038a039c4bc9311292e460c33691c9003a0672014c01900360084019800f000600dc014838700d2000c1cb93110a2a00ac3028d0b1a0e465c017406980d2000c1cb800f0cd219bc35e801f018213e40ff4069801e01742f3402b80060e5c988802b0e9601a413d819a805f112c43a85e480530674396401b8d82006c03980030e5a000c1cb800f00d2011200dc01b071200640018037038a039c4bc949705e20aa4972811c80371b04007800300360e1c0148397262201a4a9380450e5900a61c4801b8006008c0e28071277500660078003003608d4396400f801e210400c400f801e14a424888988033003c3f5801b00060e5c29484910d7e01a4043400f801e1afc00188410032021c0148069072d00a600c88410296) (ReplayFast.packedGroup 5 0xac00b8003000217640058009000e00447248236800700042ef800305d222da000c0050012001c000800f000600440ce80ab0092521c1c281d6800300342ed8009001e0004008800b0d1a001c0018237004a011405384432a560394016823503ae042c0b48585070a050407f40118006227a006c003113e0024003800b26ea08da005c005002100260038019252e001402e80030016003c0048053001a00d41c4838f03b6460c02480b50ce205440ce80c5002a2a72006c00f0026002e0028011001e001c00c92970d1a000c44f875b29061ef402e86b503ae074c0218363025a002c0b48385046a067407f8cef23060c042578e4909d2050404a82c900ea003400d80ef05e6013401d401b800604641e1856105990066000800e800f001c00bc003000a003c02e8009071e01243d84007801e00046d9800700061d6c3de808b03ae0e141374007800a00442f185dd0bc2000c0398021000e227c3ad80c9187a0ba4021808f0152009a003c02116aa178c0028269007221a41c7838900d6460c42f86731c2d000e0078007071e005c000800705ee05b4001800506660e140ea942f280221bc41f819d0146007a00bc001000e0bec001868d000a19ac0c084c70149001e0038005001201743d88007071200d40008db3003a1fac20e877a802700d4009401585e61524023401387123412003c01301ca001c0018017002a001403681070d5215741e4808300a213f200ac003002e157c0364007800a01740008db30006005415a8099000e15141514007800e006463f8ca70cae314200cc0190a8a33da00cc9970b7e19fa00ac00500ba00046d98003023e131c00c80150036001e00383a28037001402e82570a92084200cc00500ba31c42a48ca68027001402e80011b66000c0e981d7025a50bc0818363098e003400980150426329c62889550a7e05ec06b8c94802b005400c8cf7238620c437892dd0b1100664ce85bf0be21e5200ac2110496186429f82630e620acc06b82e28027000c0e9812d285e040c0eb8363001a00046d98005098e017400980190036030c00a805505a1005600280150001006e00184c7000236cc002805d03ea00540008db3000a0174168853d05b900660e9942f0206075c1b1812d000600046d98005001a131c0098679132e017400a81ce8027001402e80011b66004c10f8c550cf2098c3d58c99226231d42178c6480270014000805d1b66004434994c110621bc4009827f0a7e0acc00ac0cb00f5004e00292c7002603ba006c0011b66001402e80d9030e0e8c00392c7104a207c3b787c5227e0cfc0f986790d32030c167832117ae16a410d807b2366)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31692 : (runProg 6 (evenMask 217) (s31692,get4 s31692 0) p31692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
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
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h46 h47 h48 h64 h77 h78 h87 h91 h94 h96 h103 h112 h114 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s31692 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,(R Z7334 u77 77),(R u1 Z4 1)⟩,⟨(R Z887 u50 50),(R Z4859 u78 78),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u68 Z1860 68),Z5353,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2787 117),Z6381,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4118,Z7516,(R u1 Z176 1)⟩,⟨Z1099,(R Z4964 u91 91),Z1099,Z1099⟩,⟨(R u57 Z2091 57),(R Z5471 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2953 57),(R Z6774 u77 77),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4538 u103 103),(R Z7735 u94 94),(R u1 Z402 1)⟩,⟨(R Z1335 u94 94),Z5084,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u48 Z2248 48),(R Z5661 u103 103),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3357,Z6940,Z3357,Z3357⟩⟩,⟨⟨Z618,(R (R Z4757 u78 78) u103 103),Z618,Z618⟩,⟨(R (R Z1605 u87 87) u91 91),(R (R Z5212 u87 87) u91 91),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z5791,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,⟨Z3594,Z7119,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R (R Z7379 u46 46) u77 77),(R u65 Z27 65)⟩,⟨Z935,(R Z4881 u78 78),Z935,Z935⟩,⟨Z1928,Z5381,Z1928,Z1928⟩,⟨(R u117 Z2843 117),(R Z6540 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z251,(R Z4206 u87 87),(R Z7584 u46 46),Z251⟩,⟨Z1137,(R Z4999 u124 124),Z1137,Z1137⟩,⟨Z2151,(R Z5502 u91 91),Z2151,Z2151⟩,⟨(R u57 Z3014 57),Z6820,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z482,Z4588,Z7789,Z482⟩,⟨Z1367,Z5110,Z1367,Z1367⟩,⟨(R Z2342 u111 111),Z5701,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3420,(R Z6993 u94 94),Z3420,Z3420⟩⟩,⟨⟨Z706,(R (R Z4783 u78 78) u87 87),Z706,Z706⟩,⟨(R u65 Z1698 65),(R Z5234 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,Z5833,Z2671,Z2671⟩,⟨Z3651,(R (R Z7178 u77 77) u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z3984 u78 78) u87 87),Z7429,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),(R Z4918 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1966,(R Z5416 u124 124),Z1966,Z1966⟩,⟨(R u128 Z2902 128),Z6656,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z306,Z4298,(R Z7643 u94 94),Z306⟩,⟨Z1224,Z5019,Z1224,Z1224⟩,⟨Z2177,(R Z5538 u103 103),Z2177,Z2177⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6857,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z532,Z4705,Z532,Z532⟩,⟨Z1471,Z5148,Z1471,Z1471⟩,⟨(R u48 (R u47 Z2405 47) 48),(R Z5723 u103 103),(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,⟨Z3495,(R Z7043 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z722,(R (R Z4805 u78 78) u91 91),Z722,Z722⟩,⟨(R u114 Z1755 114),(R Z5275 u87 87),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u53 Z2725 53),Z6112,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3730,Z7225,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4048 u78 78),Z7456,(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),Z4940,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2033,(R Z5450 u91 91),Z2033,Z2033⟩,⟨(R u121 Z2930 121),Z6739,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4410 u124 124),Z7673,(R u4 Z352 4)⟩,⟨Z1299,(R Z5051 u124 124),Z1299,Z1299⟩,⟨(R u47 Z2207 47),(R Z5563 u124 124),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6907 u94 94),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4736 u78 78) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1520,Z5189,Z1520,Z1520⟩,⟨(R u48 (R u47 Z2463 47) 48),Z5756,(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,⟨Z3547,Z7077,Z3547,Z3547⟩⟩,⟨⟨(R u48 Z767 48),(R (R Z4838 u78 78) u103 103),(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R u4 Z1822 4),(R (R Z5311 u87 87) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2750 117),(R Z6272 u77 77),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3792,(R Z7279 u46 46),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R Z7344 u77 77),(R u1 Z12 1)⟩,⟨Z892,(R (R Z4865 u78 78) u124 124),Z892,Z892⟩,⟨Z1871,Z5362,Z1871,Z1871⟩,⟨(R u53 Z2807 53),(R Z6455 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4134,(R Z7526 u94 94),(R u65 Z202 65)⟩,⟨Z1114,Z4970,Z1114,Z1114⟩,⟨(R u121 Z2112 121),(R Z5477 u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2979 121),Z6782,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4546 u103 103),(R Z7743 u94 94),(R u65 Z427 65)⟩,⟨(R Z1339 u94 94),(R Z5090 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2270,Z5670,Z2270,Z2270⟩,⟨Z3375,(R Z6961 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z653,(R (R Z4765 u78 78) u124 124),Z653,Z653⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5218 u87 87) u91 91),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2635,Z5795,Z2635,Z2635⟩,⟨Z3625,(R Z7131 u94 94),Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R Z7386 u77 77),(R u65 Z31 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z4899 u78 78),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R Z1946 u46 46),Z5388,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2878,(R Z6548 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z270,(R Z4234 u87 87),(R Z7592 u94 94),Z270⟩,⟨Z1153,(R Z5003 u103 103),Z1153,Z1153⟩,⟨(R Z2159 u46 46),(R Z5508 u91 91),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3072,Z6830,Z3072,Z3072⟩⟩,⟨⟨(R Z491 u78 78),(R Z4609 u124 124),(R Z7833 u46 46),(R Z491 u78 78)⟩,⟨Z1404,Z5114,Z1404,Z1404⟩,⟨(R (R Z2347 u77 77) u111 111),Z5707,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3427,Z7001,Z3427,Z3427⟩⟩,⟨⟨Z710,(R (R Z4788 u78 78) u103 103),Z710,Z710⟩,⟨Z1723,(R Z5257 u87 87),Z1723,Z1723⟩,⟨(R Z2692 u50 50),Z5837,(R Z2692 u50 50),(R Z2692 u50 50)⟩,⟨Z3677,Z7189,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3996 u78 78),Z7438,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4922 u87 87) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1972,(R Z5421 u91 91),Z1972,Z1972⟩,⟨Z2908,Z6717,Z2908,Z2908⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z4312,(R Z7647 u94 94),(R (R Z330 u87 87) u103 103)⟩,⟨Z1235,Z5025,Z1235,Z1235⟩,⟨Z2181,Z5542,Z2181,Z2181⟩,⟨(R (R Z3181 u46 46) u64 64),Z6887,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z544 u91 91),Z4714,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z5154 u124 124),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R u48 (R u47 Z2409 47) 48),(R (R Z5729 u103 103) u124 124),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,⟨Z3503,(R Z7056 u77 77),Z3503,Z3503⟩⟩,⟨⟨Z736,(R (R Z4811 u78 78) u91 91),Z736,Z736⟩,⟨Z1787,(R (R Z5282 u87 87) u124 124),Z1787,Z1787⟩,⟨(R u53 Z2731 53),Z6148,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3738,(R Z7238 u94 94),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4060,Z7468,(R u68 Z164 68)⟩,⟨(R u117 Z1059 117),(R Z4949 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2053,(R (R Z5455 u91 91) u103 103),Z2053,Z2053⟩,⟨(R u121 Z2935 121),Z6746,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4474,(R Z7683 u46 46),(R u68 Z366 68)⟩,⟨Z1305,(R Z5055 u124 124),Z1305,Z1305⟩,⟨Z2225,(R Z5578 u124 124),Z2225,Z2225⟩,⟨Z3319,(R Z6917 u77 77),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z581 68),(R Z4741 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1566,(R (R Z5193 u87 87) u91 91),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5760,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3566,Z7086,Z3566,Z3566⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4845 u78 78),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u4 Z1831 4),(R Z5318 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2755 53),(R Z6309 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3799,(R Z7298 u77 77),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R (R Z7357 u77 77) u94 94),(R u1 Z17 1)⟩,⟨Z901,(R Z4871 u78 78),Z901,Z901⟩,⟨(R u53 Z1881 53),(R Z5369 u103 103),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2817 53),Z6473,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4158,Z7552,(R u65 Z214 65)⟩,⟨Z1125,(R Z4976 u124 124),Z1125,Z1125⟩,⟨(R u121 Z2121 121),(R Z5483 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2999,(R Z6789 u46 46),Z2999,Z2999⟩⟩,⟨⟨Z447,Z4558,(R (R Z7755 u46 46) u94 94),Z447⟩,⟨Z1346,(R Z5094 u91 91),Z1346,Z1346⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z5677 u124 124),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3385,(R Z6967 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z658,(R (R Z4770 u78 78) u87 87),Z658,Z658⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5223 u87 87),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2648,(R Z5811 u124 124),Z2648,Z2648⟩,⟨Z3637,Z7139,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3882,Z7417,(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R Z4903 u78 78),Z970,Z970⟩,⟨Z1951,(R Z5394 u124 124),Z1951,Z1951⟩,⟨(R Z2885 u64 64),(R (R Z6556 u46 46) u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4250 u87 87),(R Z7601 u46 46),(R Z279 u78 78)⟩,⟨Z1186,(R (R Z5009 u103 103) u124 124),Z1186,Z1186⟩,⟨Z2164,Z5528,Z2164,Z2164⟩,⟨(R Z3078 u64 64),(R Z6842 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z514,Z4634,Z514,Z514⟩,⟨(R Z1420 u32 32),(R Z5135 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2391,(R Z5713 u103 103),Z2391,Z2391⟩,⟨Z3445,(R Z7005 u46 46),Z3445,Z3445⟩⟩,⟨⟨(R u47 Z714 47),(R (R Z4796 u78 78) u124 124),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R Z1738 u50 50),(R (R Z5263 u87 87) u103 103),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2698,(R Z5869 u124 124),Z2698,Z2698⟩,⟨Z3707,Z7193,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4032 u78 78),(R Z7444 u94 94),(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R Z4928 u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1976,(R (R Z5428 u91 91) u124 124),Z1976,Z1976⟩,⟨(R u57 Z2918 57),Z6722,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4358 u91 91) u124 124),Z7655,(R u4 Z335 4)⟩,⟨(R u57 Z1250 57),Z5031,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2186,Z5550,Z2186,Z2186⟩,⟨(R u128 Z3198 128),(R Z6891 u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4724 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1506,Z5164,Z1506,Z1506⟩,⟨(R u47 Z2414 47),(R (R Z5744 u103 103) u124 124),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3530,(R Z7062 u77 77),Z3530,Z3530⟩⟩,⟨⟨(R Z752 u77 77),(R Z4816 u78 78),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1793,(R Z5288 u87 87),Z1793,Z1793⟩,⟨(R u117 Z2737 117),(R Z6193 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3760,(R Z7248 u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4088,Z7477,(R u68 Z168 68)⟩,⟨Z1076,(R Z4954 u91 91),Z1076,Z1076⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R (R Z5461 u91 91) u103 103) u124 124),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2941 121),(R Z6754 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4502 u124 124),(R (R Z7693 u46 46) u94 94),(R u68 Z373 68)⟩,⟨Z1312,(R (R Z5070 u87 87) u124 124),Z1312,Z1312⟩,⟨(R Z2237 u111 111),Z5582,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3331,(R (R Z6922 u77 77) u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z589 68),(R Z4747 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1570,(R Z5199 u87 87),Z1570,Z1570⟩,⟨(R u114 Z2600 114),Z5767,(R u114 Z2600 114),(R u114 Z2600 114)⟩,⟨Z3578,(R Z7097 u94 94),Z3578,Z3578⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4849 u78 78) u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1837 4),(R Z5329 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2762 53),Z6324,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3806,(R Z7305 u77 77),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R Z7365 u77 77),(R u65 Z22 65)⟩,⟨Z911,(R Z4875 u78 78),Z911,Z911⟩,⟨(R u117 Z1907 117),Z5373,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2821 53),Z6513,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z243,Z4186,(R Z7574 u46 46),Z243⟩,⟨Z1130,Z4992,Z1130,Z1130⟩,⟨(R u121 Z2128 121),(R Z5487 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3003 57),Z6809,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z464,Z4574,Z7782,Z464⟩,⟨Z1351,(R Z5101 u91 91),Z1351,Z1351⟩,⟨Z2295,Z5683,Z2295,Z2295⟩,⟨Z3412,Z6976,Z3412,Z3412⟩⟩,⟨⟨Z666,(R (R Z4779 u78 78) u87 87),Z666,Z666⟩,⟨Z1680,(R Z5230 u87 87),Z1680,Z1680⟩,⟨(R Z2662 u113 113),(R Z5815 u124 124),(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3644,(R Z7163 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R Z7424 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),Z4907,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1959,Z5411,Z1959,Z1959⟩,⟨(R u128 Z2894 128),Z6608,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z301,(R Z4270 u103 103),(R Z7628 u46 46),Z301⟩,⟨(R u96 Z1219 96),Z5013,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2173,(R Z5532 u103 103),Z2173,Z2173⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6850,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z519,Z4648,Z519,Z519⟩,⟨Z1447,(R Z5144 u103 103),Z1447,Z1447⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z5717 u103 103),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3481,(R Z7018 u46 46),Z3481,Z3481⟩⟩,⟨⟨(R u47 Z718 47),(R (R Z4801 u78 78) u91 91),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u114 Z1746 114),(R (R Z5267 u87 87) u103 103),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2717 u124 124),(R Z5914 u94 94),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3713,Z7200,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4041 u78 78),(R Z7448 u94 94),(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R Z4935 u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u47 Z1995 47),(R Z5444 u91 91),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2926 57),(R Z6732 u77 77),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4378 u103 103),Z7662,(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),Z5035,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2191,Z5557,Z2191,Z2191⟩,⟨(R u128 Z3244 128),(R Z6901 u77 77),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4732,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1510,Z5171,Z1510,Z1510⟩,⟨(R u47 Z2419 47),(R Z5749 u103 103),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3539,Z7071,Z3539,Z3539⟩⟩,⟨⟨(R Z756 u111 111),(R Z4822 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1814 u103 103),(R Z5303 u87 87),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2743 117),(R Z6236 u77 77),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3784,(R (R Z7253 u46 46) u94 94),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4108,(R Z7502 u94 94),(R u68 Z172 68)⟩,⟨Z1088,(R Z4958 u91 91),Z1088,Z1088⟩,⟨(R Z2082 u112 112),(R Z5465 u91 91),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2947 57),(R Z6764 u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,Z4512,Z7718,Z387⟩,⟨Z1322,Z5076,Z1322,Z1322⟩,⟨(R Z2241 u111 111),Z5586,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3351,Z6934,Z3351,Z3351⟩⟩,⟨⟨Z603,(R Z4752 u78 78),Z603,Z603⟩,⟨(R u96 Z1582 96),(R Z5207 u87 87),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z5784,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,⟨Z3586,Z7109,Z3586,Z3586⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4855 u78 78) u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1853 68),Z5336,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2783 117),(R Z6336 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3827,(R (R Z7328 u46 46) u77 77),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3832,(R Z7337 u77 77),(R u1 Z7 1)⟩,⟨(R Z888 u50 50),(R Z4860 u78 78),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u68 Z1862 68),Z5354,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2788 117),(R Z6409 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4120,(R Z7518 u46 46),(R u1 Z180 1)⟩,⟨Z1100,(R Z4965 u91 91),Z1100,Z1100⟩,⟨(R u57 Z2093 57),(R Z5472 u91 91),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2956 57),(R (R Z6775 u46 46) u77 77),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4540 u103 103),(R Z7736 u94 94),(R u65 Z415 65)⟩,⟨(R Z1336 u94 94),Z5086,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u48 Z2254 48),(R Z5662 u103 103),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3359,(R Z6942 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z619,(R Z4760 u78 78),Z619,Z619⟩,⟨(R u96 Z1638 96),(R (R Z5213 u87 87) u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2613,Z5792,Z2613,Z2613⟩,⟨Z3596,Z7122,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R Z7381 u77 77),(R u65 Z28 65)⟩,⟨Z938,(R Z4882 u78 78),Z938,Z938⟩,⟨Z1931,Z5385,Z1931,Z1931⟩,⟨(R (R Z2857 u87 87) u103 103),(R Z6541 u94 94),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨Z254,(R (R Z4210 u87 87) u103 103),Z7586,Z254⟩,⟨Z1143,Z5000,Z1143,Z1143⟩,⟨Z2152,(R Z5505 u91 91),Z2152,Z2152⟩,⟨(R u121 Z3036 121),Z6823,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4603,(R Z7792 u46 46),(R Z487 u78 78)⟩,⟨Z1394,Z5111,Z1394,Z1394⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z5702 u124 124),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3422,(R Z6995 u94 94),Z3422,Z3422⟩⟩,⟨⟨Z707,(R (R Z4784 u78 78) u91 91),Z707,Z707⟩,⟨(R u65 Z1700 65),(R (R Z5247 u87 87) u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2683,Z5834,Z2683,Z2683⟩,⟨Z3672,(R Z7179 u77 77),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3992 u78 78) u91 91),(R Z7430 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),Z4919,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1968,Z5417,Z1968,Z1968⟩,⟨(R u128 Z2903 128),(R Z6657 u46 46),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z307,(R Z4302 u124 124),(R Z7644 u94 94),Z307⟩,⟨(R u96 Z1226 96),Z5020,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2178,(R (R Z5539 u103 103) u124 124),Z2178,Z2178⟩,⟨Z3158,(R Z6870 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R Z540 u91 91),Z4706,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1472,Z5149,Z1472,Z1472⟩,⟨(R u48 (R u47 Z2406 47) 48),(R Z5724 u103 103),(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,⟨Z3498,Z7044,Z3498,Z3498⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z4808 u78 78) u91 91),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1760,(R Z5276 u87 87),Z1760,Z1760⟩,⟨(R u53 Z2726 53),(R Z6129 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3732,(R Z7228 u94 94),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4052,(R Z7457 u46 46),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R Z4941 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u48 Z2038 48),(R (R Z5451 u91 91) u124 124),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2931 121),Z6742,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4414,(R Z7674 u46 46),(R u4 Z353 4)⟩,⟨Z1300,Z5052,Z1300,Z1300⟩,⟨Z2219,Z5564,Z2219,Z2219⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6908,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4737 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1553,(R Z5190 u124 124),Z1553,Z1553⟩,⟨(R u48 Z2472 48),Z5757,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3550,(R Z7078 u46 46),Z3550,Z3550⟩⟩,⟨⟨(R Z779 u32 32),(R Z4839 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u4 Z1825 4),(R Z5312 u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2751 117),(R (R Z6280 u46 46) u77 77),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3793,(R Z7295 u77 77),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,(R (R Z7349 u46 46) u77 77),(R u1 Z13 1)⟩,⟨Z895,(R Z4866 u78 78),Z895,Z895⟩,⟨(R u53 Z1874 53),(R Z5364 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2808 53),(R Z6456 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4142,(R (R Z7527 u46 46) u94 94),(R u65 Z207 65)⟩,⟨Z1121,Z4971,Z1121,Z1121⟩,⟨(R u121 Z2115 121),(R (R Z5478 u91 91) u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u114 Z2980 114) 121),(R Z6783 u94 94),(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4548 u103 103),(R Z7748 u94 94),(R u65 Z428 65)⟩,⟨(R Z1340 u94 94),(R (R Z5091 u91 91) u103 103),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2272,Z5671,Z2272,Z2272⟩,⟨Z3376,Z6964,Z3376,Z3376⟩⟩,⟨⟨Z654,(R Z4766 u78 78),Z654,Z654⟩,⟨(R u96 Z1649 96),(R (R (R Z5219 u87 87) u91 91) u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2639,(R Z5808 u124 124),Z2639,Z2639⟩,⟨Z3632,(R Z7132 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R (R Z7388 u46 46) u77 77),(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R Z4900 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1948 u46 46),Z5389,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2880 u64 64),(R Z6549 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4238 u87 87),(R (R Z7593 u46 46) u94 94),(R Z275 u78 78)⟩,⟨Z1155,(R Z5004 u103 103),Z1155,Z1155⟩,⟨(R Z2161 u46 46),(R Z5521 u103 103),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3073 u64 64),Z6833,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4612 u124 124),(R Z7838 u46 46),(R Z492 u78 78)⟩,⟨(R Z1415 u32 32),(R Z5127 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2379,(R Z5708 u103 103),Z2379,Z2379⟩,⟨Z3428,Z7002,Z3428,Z3428⟩⟩,⟨⟨Z711,(R Z4791 u78 78),Z711,Z711⟩,⟨Z1734,(R (R Z5258 u87 87) u103 103),Z1734,Z1734⟩,⟨(R u114 Z2693 114),Z5864,(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3684,Z7190,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4008 u78 78) u103 103),Z7439,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4923 u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1973,(R Z5423 u91 91),Z1973,Z1973⟩,⟨(R u57 Z2914 57),Z6718,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),(R (R Z4326 u91 91) u103 103),(R (R Z7648 u46 46) u94 94),(R (R Z332 u87 87) u103 103)⟩,⟨(R u57 Z1239 57),(R Z5026 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2183,Z5543,Z2183,Z2183⟩,⟨(R (R Z3182 u46 46) u64 64),Z6888,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z545 u91 91),Z4718,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1497 u77 77) u94 94),Z5156,(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨(R u48 (R u47 Z2410 47) 48),(R Z5730 u103 103),(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,⟨Z3505,(R Z7057 u77 77),Z3505,Z3505⟩⟩,⟨⟨Z737,(R (R Z4812 u78 78) u91 91),Z737,Z737⟩,⟨Z1788,(R Z5283 u87 87),Z1788,Z1788⟩,⟨(R u53 Z2732 53),(R Z6153 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3741,Z7239,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4064 u91 91),Z7472,(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),Z4950,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2068,(R (R Z5456 u91 91) u103 103),Z2068,Z2068⟩,⟨(R u121 Z2937 121),(R Z6748 u77 77),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4484,(R Z7688 u94 94),(R u68 Z367 68)⟩,⟨Z1308,Z5056,Z1308,Z1308⟩,⟨Z2230,Z5579,Z2230,Z2230⟩,⟨Z3323,(R Z6919 u77 77),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z583 68),(R Z4742 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1567,(R Z5194 u87 87),Z1567,Z1567⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5764,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3570,Z7089,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4846 u78 78) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),(R Z5319 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2756 53),(R Z6312 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3800,(R Z7301 u77 77),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R (R (R Z7358 u46 46) u77 77) u94 94),(R u1 Z18 1)⟩,⟨(R u114 Z903 114),(R Z4872 u78 78),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u53 Z1885 53),(R (R Z5370 u103 103) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),(R Z6480 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z225 u77 77),Z4174,Z7567,(R Z225 u77 77)⟩,⟨(R Z1126 u94 94),Z4977,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),(R Z5484 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3000 57),Z6791,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z459,Z4560,(R Z7757 u94 94),Z459⟩,⟨Z1347,(R Z5097 u91 91),Z1347,Z1347⟩,⟨(R Z2292 u124 124),Z5678,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3386,Z6969,Z3386,Z3386⟩⟩,⟨⟨Z660,(R (R (R Z4773 u78 78) u87 87) u103 103),Z660,Z660⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5224 u87 87) u103 103),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2649,Z5812,Z2649,Z2649⟩,⟨Z3639,Z7140,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3883,Z7418,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R Z4904 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1952,Z5395,Z1952,Z1952⟩,⟨(R u128 Z2890 128),(R Z6561 u94 94),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4252 u87 87),(R Z7619 u46 46),(R Z280 u78 78)⟩,⟨(R Z1203 u32 32),(R Z5010 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2166,(R Z5529 u124 124),Z2166,Z2166⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6843 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z515,(R Z4638 u124 124),Z515,Z515⟩,⟨(R u96 Z1431 96),Z5136,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2396 u78 78) u112 112),(R (R Z5714 u103 103) u124 124),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3452,Z7007,Z3452,Z3452⟩⟩,⟨⟨(R u47 Z715 47),(R Z4797 u78 78),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1739,(R (R Z5264 u87 87) u103 103),Z1739,Z1739⟩,⟨Z2699,(R Z5870 u124 124),Z2699,Z2699⟩,⟨Z3708,Z7196,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4034 u78 78),(R Z7445 u94 94),(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R Z4929 u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u47 Z1982 47),(R Z5429 u91 91),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2920 57),Z6724,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4362 u91 91),(R Z7656 u46 46),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),Z5032,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2187,Z5554,Z2187,Z2187⟩,⟨(R Z3209 u94 94),Z6892,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4726 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1507,Z5168,Z1507,Z1507⟩,⟨(R u47 Z2415 47),(R Z5745 u103 103),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3531,(R (R Z7064 u46 46) u77 77),Z3531,Z3531⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R Z4817 u78 78),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨Z1799,(R (R Z5289 u87 87) u124 124),Z1799,Z1799⟩,⟨(R u117 Z2739 117),Z6212,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3761,(R Z7250 u94 94),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4092,(R Z7479 u46 46),(R u68 Z169 68)⟩,⟨Z1079,(R (R Z4955 u91 91) u103 103),Z1079,Z1079⟩,⟨(R Z2079 u103 103),(R (R Z5462 u91 91) u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2944 121),Z6755,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4506,Z7699,(R u68 Z377 68)⟩,⟨Z1313,(R Z5072 u87 87),Z1313,Z1313⟩,⟨(R Z2238 u111 111),Z5583,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3337,(R Z6923 u77 77),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4748 u78 78) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1571,(R Z5200 u87 87),Z1571,Z1571⟩,⟨(R u114 Z2601 114),Z5781,(R u114 Z2601 114),(R u114 Z2601 114)⟩,⟨Z3579,Z7098,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4850 u78 78) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1838 4),Z5331,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2763 53),Z6325,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3809,(R Z7320 u77 77),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R (R Z7366 u46 46) u77 77),(R u65 Z23 65)⟩,⟨Z917,(R Z4878 u78 78),Z917,Z917⟩,⟨(R u117 Z1914 117),Z5374,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2822 53),(R Z6520 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z248,Z4188,Z7576,Z248⟩,⟨Z1132,Z4993,Z1132,Z1132⟩,⟨Z2136,(R Z5499 u91 91),Z2136,Z2136⟩,⟨(R u57 Z3010 57),Z6812,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z466,Z4576,(R Z7783 u46 46),Z466⟩,⟨Z1358,Z5103,Z1358,Z1358⟩,⟨(R u47 Z2308 47),(R Z5684 u124 124),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3413,(R Z6978 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z669,(R (R Z4780 u78 78) u87 87),Z669,Z669⟩,⟨(R u65 Z1689 65),(R Z5231 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2663 u113 113),Z5816,(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3645,(R Z7173 u77 77),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3976 u78 78),Z7425,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),(R Z4910 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1961,(R Z5412 u124 124),Z1961,Z1961⟩,⟨(R u128 Z2896 128),(R Z6616 u46 46),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z302,Z4274,(R Z7633 u94 94),Z302⟩,⟨Z1221,Z5016,Z1221,Z1221⟩,⟨Z2174,(R Z5533 u103 103),Z2174,Z2174⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6851,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z520,Z4693,Z520,Z520⟩,⟨Z1450,(R (R Z5145 u103 103) u124 124),Z1450,Z1450⟩,⟨(R u48 (R u47 Z2402 47) 48),(R Z5720 u103 103),(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,⟨Z3488,(R Z7023 u46 46),Z3488,Z3488⟩⟩,⟨⟨Z719,(R (R (R Z4802 u78 78) u91 91) u103 103),Z719,Z719⟩,⟨Z1749,(R Z5269 u87 87),Z1749,Z1749⟩,⟨(R u53 Z2721 53),(R Z5989 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3715,(R Z7217 u94 94),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4042 u78 78),(R (R Z7449 u46 46) u94 94),(R u4 Z157 4)⟩,⟨Z1018,(R Z4936 u87 87),Z1018,Z1018⟩,⟨Z2000,(R Z5445 u91 91),Z2000,Z2000⟩,⟨(R u57 Z2927 57),Z6733,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4382,(R Z7663 u46 46),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R Z5048 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2194 47),Z5558,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u128 Z3246 128),Z6902,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4733 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1517,Z5185,Z1517,Z1517⟩,⟨(R u47 Z2421 47),(R (R Z5750 u103 103) u124 124),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3540,(R Z7072 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R (R Z4823 u78 78) u124 124),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1815,(R (R Z5307 u87 87) u124 124),Z1815,Z1815⟩,⟨(R u117 Z2744 117),(R (R Z6253 u77 77) u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3786,Z7259,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4112 u124 124),Z7506,(R u68 Z173 68)⟩,⟨Z1090,(R Z4961 u91 91),Z1090,Z1090⟩,⟨Z2083,(R Z5468 u91 91),Z2083,Z2083⟩,⟨(R u57 Z2949 57),(R Z6768 u77 77),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4520 u103 103),(R Z7719 u46 46),(R u1 Z389 1)⟩,⟨Z1328,(R Z5077 u103 103),Z1328,Z1328⟩,⟨Z2242,(R Z5654 u103 103),Z2242,Z2242⟩,⟨Z3352,Z6935,Z3352,Z3352⟩⟩,⟨⟨Z607,(R (R Z4753 u78 78) u91 91),Z607,Z607⟩,⟨(R u96 Z1583 96),(R (R Z5208 u87 87) u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z5785,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,⟨Z3589,Z7112,Z3589,Z3589⟩⟩,⟨⟨(R Z859 u113 113),(R (R (R Z4856 u78 78) u103 103) u124 124),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u68 Z1854 68),Z5338,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z6361 u94 94),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩,⟨Z3828,(R Z7330 u77 77),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3833,(R (R Z7339 u46 46) u77 77),(R u1 Z8 1)⟩,⟨(R Z889 u50 50),(R Z4863 u78 78),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R u68 Z1863 68),Z5355,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2789 117),Z6425,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4122 u87 87),(R Z7522 u94 94),(R u1 Z186 1)⟩,⟨Z1101,Z4967,Z1101,Z1101⟩,⟨(R u57 Z2097 57),(R Z5473 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 (R u114 Z2977 114) 121),(R Z6777 u77 77),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4542 u103 103) u124 124),(R (R Z7737 u46 46) u94 94),(R u65 Z421 65)⟩,⟨(R Z1337 u94 94),Z5087,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u48 Z2261 48),Z5663,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3372,(R Z6949 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z621,(R Z4763 u78 78),Z621,Z621⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5214 u87 87) u91 91),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2623,(R Z5793 u124 124),Z2623,Z2623⟩,⟨Z3613,(R Z7124 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R Z7383 u77 77),(R u65 Z29 65)⟩,⟨Z940,(R Z4896 u78 78),Z940,Z940⟩,⟨Z1937,Z5386,Z1937,Z1937⟩,⟨Z2859,(R Z6544 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z258,(R Z4214 u87 87),(R Z7588 u94 94),Z258⟩,⟨Z1146,Z5001,Z1146,Z1146⟩,⟨(R Z2157 u46 46),(R (R Z5506 u91 91) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3037 121),(R Z6825 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4604,Z7797,(R Z488 u78 78)⟩,⟨Z1398,(R Z5112 u124 124),Z1398,Z1398⟩,⟨(R (R Z2345 u77 77) u111 111),Z5704,(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨Z3424,(R Z6996 u94 94),Z3424,Z3424⟩⟩,⟨⟨Z708,(R Z4785 u78 78),Z708,Z708⟩,⟨(R Z1706 u113 113),(R Z5250 u87 87),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R Z2689 u50 50),(R Z5835 u124 124),(R Z2689 u50 50),(R Z2689 u50 50)⟩,⟨Z3674,(R Z7182 u77 77),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3993 u78 78),Z7432,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),Z4920,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1970,(R Z5419 u91 91),Z1970,Z1970⟩,⟨Z2904,(R Z6660 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R Z328 u87 87),Z4310,(R Z7645 u94 94),(R Z328 u87 87)⟩,⟨(R u96 Z1228 96),Z5021,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2179,(R Z5540 u103 103),Z2179,Z2179⟩,⟨(R (R Z3179 u46 46) u64 64),Z6872,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z541,(R Z4710 u124 124),Z541,Z541⟩,⟨Z1473,Z5152,Z1473,Z1473⟩,⟨(R u48 (R u47 Z2407 47) 48),(R Z5727 u103 103),(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,⟨Z3500,Z7047,Z3500,Z3500⟩⟩,⟨⟨(R u47 Z724 47),(R (R Z4809 u78 78) u91 91),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1765,(R Z5277 u87 87),Z1765,Z1765⟩,⟨(R u53 Z2728 53),(R Z6132 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3733,Z7232,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4056 u87 87),Z7462,(R u68 Z162 68)⟩,⟨(R u117 Z1056 117),Z4942,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u48 Z2044 48),(R Z5453 u91 91),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2933 121),Z6743,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4416,Z7676,(R u68 Z361 68)⟩,⟨Z1302,Z5053,Z1302,Z1302⟩,⟨Z2223,Z5565,Z2223,Z2223⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),Z6911,(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4739 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1564,(R Z5191 u124 124),Z1564,Z1564⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z5758 u124 124),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3551,Z7080,Z3551,Z3551⟩⟩,⟨⟨(R u96 Z790 96),(R Z4840 u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u4 Z1827 4),(R Z5313 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z6304,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩,⟨Z3794,(R Z7296 u77 77),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R (R Z7353 u77 77) u94 94),(R u1 Z14 1)⟩,⟨(R u114 Z897 114),(R Z4867 u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u53 Z1877 53),(R Z5365 u103 103),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2809 53),Z6469,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4146 u103 103),Z7533,(R u65 Z208 65)⟩,⟨(R Z1123 u94 94),Z4974,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),(R Z5479 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u114 Z2981 114) 121),Z6787,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4550 u103 103),(R Z7749 u94 94),(R Z436 u77 77)⟩,⟨Z1343,(R Z5092 u91 91),Z1343,Z1343⟩,⟨(R (R Z2289 u112 112) u124 124),Z5675,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3382,Z6965,Z3382,Z3382⟩⟩,⟨⟨Z655,(R Z4767 u78 78),Z655,Z655⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5220 u87 87) u91 91),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2645,Z5809,Z2645,Z2645⟩,⟨Z3633,(R (R Z7133 u46 46) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R Z7413 u94 94),(R u65 Z33 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z4901 u78 78) u124 124),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R Z1949 u46 46),Z5392,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2881 u64 64),(R Z6552 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4242 u87 87) u124 124),(R Z7595 u94 94),(R Z276 u78 78)⟩,⟨Z1182,(R Z5007 u103 103),Z1182,Z1182⟩,⟨(R Z2162 u46 46),Z5523,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3074 u64 64),(R Z6835 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z493,Z4616,Z493,Z493⟩,⟨Z1418,Z5128,Z1418,Z1418⟩,⟨Z2380,(R Z5709 u103 103),Z2380,Z2380⟩,⟨Z3430,Z7003,Z3430,Z3430⟩⟩,⟨⟨(R u47 Z712 47),(R Z4794 u78 78),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R Z1735 u50 50),(R (R Z5259 u87 87) u103 103),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 Z2695 114),Z5865,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3692,Z7191,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4011 u78 78),(R Z7440 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4926 u87 87) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1974,(R Z5426 u91 91),Z1974,Z1974⟩,⟨(R u57 Z2916 57),Z6719,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),(R Z4330 u91 91),(R Z7650 u94 94),(R (R Z333 u87 87) u103 103)⟩,⟨(R u57 Z1242 57),Z5027,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2184,Z5546,Z2184,Z2184⟩,⟨(R Z3183 u46 46),Z6889,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z546,Z4720,Z546,Z546⟩,⟨(R (R Z1498 u77 77) u94 94),Z5161,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R u48 (R u47 Z2411 47) 48),(R Z5731 u103 103),(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,⟨Z3527,(R (R Z7058 u77 77) u94 94),Z3527,Z3527⟩⟩,⟨⟨Z739,(R Z4814 u78 78),Z739,Z739⟩,⟨Z1789,(R Z5284 u87 87),Z1789,Z1789⟩,⟨(R u53 Z2735 53),(R Z6156 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3756,Z7242,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4068,Z7474,(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),Z4951,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2072,(R (R Z5459 u91 91) u103 103),Z2072,Z2072⟩,⟨(R u121 Z2938 121),Z6749,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4493,(R Z7691 u94 94),(R u68 Z371 68)⟩,⟨Z1310,(R (R Z5058 u87 87) u91 91),Z1310,Z1310⟩,⟨Z2235,Z5580,Z2235,Z2235⟩,⟨Z3325,(R Z6920 u77 77),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z586 68),(R Z4743 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1568,(R (R Z5197 u87 87) u103 103),Z1568,Z1568⟩,⟨(R u114 Z2598 114),(R Z5765 u124 124),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3572,(R Z7091 u46 46),Z3572,Z3572⟩⟩,⟨⟨Z833,(R Z4847 u78 78),Z833,Z833⟩,⟨(R u4 Z1834 4),(R Z5325 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2757 53),Z6316,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3801,(R Z7302 u77 77),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R (R Z7360 u77 77) u94 94),(R u65 Z20 65)⟩,⟨(R u114 Z905 114),(R (R Z4873 u78 78) u124 124),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u117 Z1903 117),(R Z5371 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2819 53),(R Z6493 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z228,(R Z4178 u124 124),(R Z7568 u94 94),Z228⟩,⟨(R Z1127 u94 94),Z4978,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),(R (R Z5485 u91 91) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3001 57),Z6798,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z461,Z4569,(R (R Z7759 u46 46) u94 94),Z461⟩,⟨Z1348,(R Z5098 u91 91),Z1348,Z1348⟩,⟨(R (R Z2293 u112 112) u124 124),Z5679,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3388,(R Z6972 u94 94),Z3388,Z3388⟩⟩,⟨⟨Z663,(R (R Z4775 u78 78) u87 87),Z663,Z663⟩,⟨(R u1 Z1663 1),(R Z5225 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u113 113),Z5813,(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3641,(R Z7141 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3884,Z7421,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),Z4905,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1954,Z5396,Z1954,Z1954⟩,⟨Z2891,Z6580,Z2891,Z2891⟩⟩,⟨⟨Z281,(R Z4254 u91 91),Z7621,Z281⟩,⟨(R Z1207 u32 32),(R Z5011 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2167,Z5530,Z2167,Z2167⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6844 u46 46) u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z517,Z4646,Z517,Z517⟩,⟨(R u96 Z1432 96),Z5137,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2397 u78 78) u112 112),(R Z5715 u103 103),(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3470,Z7009,Z3470,Z3470⟩⟩,⟨⟨Z716,(R Z4798 u78 78),Z716,Z716⟩,⟨Z1743,(R (R (R Z5265 u87 87) u103 103) u124 124),Z1743,Z1743⟩,⟨(R u114 Z2704 114),Z5871,(R u114 Z2704 114),(R u114 Z2704 114)⟩,⟨Z3710,Z7197,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4036 u78 78),(R Z7446 u94 94),(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),(R Z4932 u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1984,(R Z5430 u91 91),Z1984,Z1984⟩,⟨(R u57 Z2921 57),Z6725,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4364 u91 91),Z7658,(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R Z5033 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2188,Z5555,Z2188,Z2188⟩,⟨Z3211,Z6895,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z555 4),(R Z4728 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1508,(R Z5169 u124 124),Z1508,Z1508⟩,⟨(R u47 Z2416 47),(R (R Z5747 u103 103) u124 124),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3534,Z7069,Z3534,Z3534⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R Z4818 u78 78),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1805,(R Z5290 u87 87),Z1805,Z1805⟩,⟨(R u117 Z2740 117),(R Z6217 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3762,(R Z7251 u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4104,(R Z7484 u46 46),(R u68 Z170 68)⟩,⟨Z1082,(R Z4956 u91 91),Z1082,Z1082⟩,⟨(R (R Z2080 u103 103) u112 112),(R (R Z5463 u91 91) u103 103),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 (R Z2945 u113 113) 121),Z6758,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4510,Z7700,(R u68 Z378 68)⟩,⟨Z1316,(R Z5073 u91 91),Z1316,Z1316⟩,⟨Z2239,(R Z5584 u124 124),Z2239,Z2239⟩,⟨Z3339,(R (R Z6928 u46 46) u77 77),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z592 68),(R Z4749 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1572,(R Z5204 u87 87),Z1572,Z1572⟩,⟨(R u114 Z2602 114),Z5782,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3583,Z7107,Z3583,Z3583⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4851 u78 78) u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),Z5332,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 (R u114 Z2780 114) 117),Z6328,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩,⟨Z3823,(R (R Z7322 u77 77) u94 94),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R Z7368 u77 77),(R u65 Z24 65)⟩,⟨Z926,(R Z4879 u78 78),Z926,Z926⟩,⟨(R u117 Z1917 117),Z5378,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2833 117),(R Z6533 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z249,(R Z4190 u87 87),(R Z7578 u94 94),Z249⟩,⟨Z1134,Z4994,Z1134,Z1134⟩,⟨Z2140,(R (R Z5500 u91 91) u124 124),Z2140,Z2140⟩,⟨(R u57 Z3012 57),Z6818,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z469,(R Z4578 u124 124),Z7785,Z469⟩,⟨Z1363,(R Z5104 u103 103),Z1363,Z1363⟩,⟨(R Z2320 u46 46),Z5685,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3417,(R Z6982 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R Z675 u46 46),(R (R (R Z4781 u78 78) u87 87) u124 124),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1692 65),(R (R Z5232 u87 87) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2665 u113 113),Z5830,(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3647,(R Z7175 u77 77),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3978 u78 78),Z7426,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),Z4911,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1963,Z5413,Z1963,Z1963⟩,⟨(R u128 Z2899 128),Z6632,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z303,Z4282,(R Z7639 u46 46),Z303⟩,⟨(R u96 Z1222 96),Z5017,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2175,(R Z5534 u103 103),Z2175,Z2175⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6852 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z523,(R Z4697 u124 124),Z523,Z523⟩,⟨Z1469,(R Z5146 u103 103),Z1469,Z1469⟩,⟨(R u48 (R u47 Z2403 47) 48),(R Z5721 u103 103),(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,⟨Z3489,Z7025,Z3489,Z3489⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4803 u78 78) u91 91),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u114 Z1750 114),(R Z5273 u87 87),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u53 Z2722 53),(R Z6061 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3726,Z7221,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4043 u78 78),(R Z7451 u94 94),(R u4 Z158 4)⟩,⟨Z1023,(R Z4937 u91 91),Z1023,Z1023⟩,⟨Z2030,(R Z5446 u91 91),Z2030,Z2030⟩,⟨(R u57 Z2928 57),Z6735,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4390,Z7665,(R u4 Z347 4)⟩,⟨(R Z1282 u91 91),Z5049,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u47 Z2196 47),Z5561,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R Z3263 u111 111),Z6904,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4734 u78 78) u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1518,Z5186,Z1518,Z1518⟩,⟨(R u48 (R u47 Z2459 47) 48),(R (R Z5751 u103 103) u124 124),(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,⟨Z3543,Z7073,Z3543,Z3543⟩⟩,⟨⟨Z758,(R Z4824 u78 78),Z758,Z758⟩,⟨(R Z1816 u103 103),(R Z5309 u87 87),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2745 117),(R (R Z6256 u77 77) u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3787,(R Z7261 u46 46),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4114,(R Z7508 u46 46),(R u68 Z174 68)⟩,⟨Z1095,(R Z4962 u91 91),Z1095,Z1095⟩,⟨(R u57 Z2086 57),(R Z5469 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2950 57),(R (R Z6769 u77 77) u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4533 u103 103),(R Z7733 u94 94),(R u1 Z392 1)⟩,⟨Z1329,Z5079,Z1329,Z1329⟩,⟨(R u48 Z2243 48),(R Z5655 u103 103),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3353,(R Z6936 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z609,(R Z4754 u78 78),Z609,Z609⟩,⟨(R u96 Z1589 96),(R (R Z5210 u87 87) u91 91),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z5787 u124 124),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,⟨Z3591,(R Z7114 u46 46),Z3591,Z3591⟩⟩,⟨⟨Z864,(R (R Z4857 u78 78) u103 103),Z864,Z864⟩,⟨(R u68 Z1857 68),Z5339,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z6377,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩,⟨Z3829,(R Z7332 u77 77),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3835,(R (R Z7343 u77 77) u94 94),(R u1 Z11 1)⟩,⟨Z891,(R Z4864 u78 78),Z891,Z891⟩,⟨(R u68 Z1864 68),Z5359,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2806,(R Z6453 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z188 1),(R Z4130 u91 91),(R Z7525 u94 94),(R u1 Z188 1)⟩,⟨Z1108,(R Z4968 u103 103),Z1108,Z1108⟩,⟨(R u57 Z2100 57),(R Z5476 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2978 121),Z6781,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4544 u103 103) u124 124),(R Z7739 u94 94),(R u65 Z422 65)⟩,⟨Z1338,(R Z5088 u91 91),Z1338,Z1338⟩,⟨Z2266,(R Z5669 u124 124),Z2266,Z2266⟩,⟨Z3373,Z6953,Z3373,Z3373⟩⟩,⟨⟨Z624,(R Z4764 u78 78),Z624,Z624⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5217 u87 87) u91 91),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2634,Z5794,Z2634,Z2634⟩,⟨Z3620,(R Z7128 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R (R Z7384 u46 46) u77 77),(R u65 Z30 65)⟩,⟨Z941,(R Z4897 u78 78),Z941,Z941⟩,⟨(R Z1945 u46 46),(R Z5387 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2875,(R Z6545 u94 94),Z2875,Z2875⟩⟩,⟨⟨Z264,(R Z4222 u87 87),(R Z7591 u94 94),Z264⟩,⟨Z1151,(R Z5002 u103 103),Z1151,Z1151⟩,⟨(R Z2158 u46 46),(R (R Z5507 u91 91) u124 124),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z3039 121),(R Z6829 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z490,Z4608,(R Z7819 u46 46),Z490⟩,⟨Z1403,Z5113,Z1403,Z1403⟩,⟨(R Z2346 u77 77),(R Z5706 u124 124),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3425,(R (R Z6997 u46 46) u94 94),Z3425,Z3425⟩⟩,⟨⟨(R u47 Z709 47),(R Z4787 u78 78),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1712,(R Z5254 u87 87),Z1712,Z1712⟩,⟨(R Z2690 u50 50),(R Z5836 u124 124),(R Z2690 u50 50),(R Z2690 u50 50)⟩,⟨Z3675,(R (R Z7184 u46 46) u77 77),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3995 u78 78),(R Z7434 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),(R Z4921 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1971,(R (R Z5420 u91 91) u103 103),Z1971,Z1971⟩,⟨(R u128 Z2905 128),(R Z6673 u46 46),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z329 u103 103),Z4311,(R Z7646 u94 94),(R Z329 u103 103)⟩,⟨(R Z1231 u87 87),Z5024,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2180,(R Z5541 u103 103),Z2180,Z2180⟩,⟨(R Z3180 u64 64),(R Z6874 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4712 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1495 u94 94),Z5153,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 (R u47 Z2408 47) 48),(R Z5728 u103 103),(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,⟨Z3501,(R Z7053 u77 77),Z3501,Z3501⟩⟩,⟨⟨(R u47 Z725 47),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1782,(R Z5281 u87 87),Z1782,Z1782⟩,⟨(R u53 Z2729 53),Z6145,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3737,(R Z7234 u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4058,Z7466,(R u68 Z163 68)⟩,⟨(R u117 Z1058 117),Z4948,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u48 Z2050 48),(R (R Z5454 u91 91) u103 103),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2934 121),(R Z6744 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4470 u103 103),(R Z7678 u46 46),(R u68 Z365 68)⟩,⟨Z1304,(R Z5054 u124 124),Z1304,Z1304⟩,⟨Z2224,Z5577,Z2224,Z2224⟩,⟨Z3317,(R Z6913 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4740 u78 78) u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1565,Z5192,Z1565,Z1565⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5759,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3564,Z7083,Z3564,Z3564⟩⟩,⟨⟨(R u96 Z792 96),(R Z4841 u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u4 Z1828 4),(R (R Z5316 u91 91) u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2753,Z6305,Z2753,Z2753⟩,⟨Z3795,(R (R Z7297 u77 77) u94 94),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R (R Z7356 u77 77) u94 94),(R u1 Z15 1)⟩,⟨(R u114 Z899 114),(R Z4868 u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u53 Z1879 53),(R Z5368 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2810 53),Z6471,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4150,Z7534,(R u65 Z213 65)⟩,⟨(R Z1124 u94 94),Z4975,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2119 121),(R Z5480 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2982 121),Z6788,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z440,(R Z4552 u103 103),(R Z7754 u94 94),Z440⟩,⟨Z1344,(R Z5093 u91 91),Z1344,Z1344⟩,⟨(R Z2290 u112 112),Z5676,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3384,Z6966,Z3384,Z3384⟩⟩,⟨⟨Z657,(R (R (R Z4769 u78 78) u87 87) u91 91),Z657,Z657⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5221 u87 87) u91 91),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2647,Z5810,Z2647,Z2647⟩,⟨Z3635,(R Z7135 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,Z7414,(R u65 Z34 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z4902 u78 78) u124 124),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z1950 u46 46),Z5393,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2883 u64 64),(R (R Z6553 u46 46) u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z277,(R Z4246 u87 87),Z7599,Z277⟩,⟨Z1185,(R Z5008 u103 103),Z1185,Z1185⟩,⟨Z2163,Z5527,Z2163,Z2163⟩,⟨(R Z3075 u64 64),(R Z6839 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z512,Z4620,Z512,Z512⟩,⟨(R Z1419 u32 32),Z5130,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2382,(R Z5712 u103 103),Z2382,Z2382⟩,⟨Z3441,Z7004,Z3441,Z3441⟩⟩,⟨⟨Z713,(R Z4795 u78 78),Z713,Z713⟩,⟨(R Z1736 u50 50),(R (R Z5260 u87 87) u103 103),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u114 Z2696 114),(R Z5866 u124 124),(R u114 Z2696 114),(R u114 Z2696 114)⟩,⟨Z3696,(R Z7192 u94 94),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4020 u78 78),Z7442,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4927 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1975,(R Z5427 u91 91),Z1975,Z1975⟩,⟨(R u57 Z2917 57),(R Z6721 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z334,(R Z4354 u91 91),Z7654,Z334⟩,⟨(R u57 Z1248 57),Z5028,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2185,(R Z5548 u124 124),Z2185,Z2185⟩,⟨(R u128 Z3196 128),Z6890,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4722 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1505,(R Z5162 u124 124),Z1505,Z1505⟩,⟨(R u47 Z2412 47),(R Z5743 u103 103),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3528,(R Z7059 u77 77),Z3528,Z3528⟩⟩,⟨⟨Z748,(R (R Z4815 u78 78) u103 103),Z748,Z748⟩,⟨Z1790,(R Z5287 u87 87),Z1790,Z1790⟩,⟨(R u53 Z2736 53),Z6176,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3759,(R Z7244 u46 46),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4080 u103 103),(R Z7475 u46 46),(R u68 Z167 68)⟩,⟨(R Z1070 u87 87),(R Z4952 u91 91),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R Z2077 u103 103) u112 112),(R (R Z5460 u91 91) u103 103),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2940 121),Z6751,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4498,(R Z7692 u94 94),(R u68 Z372 68)⟩,⟨Z1311,(R Z5059 u87 87),Z1311,Z1311⟩,⟨(R Z2236 u111 111),(R Z5581 u124 124),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3327,(R Z6921 u77 77),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z587 68),(R Z4746 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1569,(R Z5198 u87 87),Z1569,Z1569⟩,⟨(R u114 Z2599 114),Z5766,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3575,Z7095,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z840 65),(R Z4848 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1836 4),(R Z5326 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2761 53),Z6320,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3803,(R (R Z7303 u46 46) u77 77),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R Z7364 u77 77),(R u65 Z21 65)⟩,⟨(R u114 Z908 114),(R Z4874 u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u117 Z1905 117),(R Z5372 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2820 53),Z6501,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z236,Z4182,Z7572,Z236⟩,⟨(R Z1128 u94 94),(R Z4991 u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),(R Z5486 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3002 57),Z6800,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z462,Z4570,Z7776,Z462⟩,⟨Z1349,(R Z5100 u91 91),Z1349,Z1349⟩,⟨(R (R Z2294 u112 112) u124 124),Z5682,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3390,Z6975,Z3390,Z3390⟩⟩,⟨⟨Z664,(R (R Z4776 u78 78) u87 87),Z664,Z664⟩,⟨(R u1 Z1672 1),(R Z5227 u87 87),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2661 u113 113),(R Z5814 u124 124),(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3642,(R Z7159 u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3885,Z7423,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),(R Z4906 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1955,Z5410,Z1955,Z1955⟩,⟨(R u128 Z2893 128),(R Z6588 u46 46),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z290,Z4266,(R Z7623 u46 46),Z290⟩,⟨(R Z1208 u32 32),Z5012,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2169,Z5531,Z2169,Z2169⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6846 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z518,Z4647,Z518,Z518⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5140 u103 103),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z5716 u103 103),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3472,Z7010,Z3472,Z3472⟩⟩,⟨⟨Z717,(R (R Z4799 u78 78) u91 91),Z717,Z717⟩,⟨(R u114 Z1744 114),(R (R Z5266 u87 87) u103 103),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2705 114),(R Z5872 u124 124),(R u114 Z2705 114),(R u114 Z2705 114)⟩,⟨Z3712,(R Z7198 u46 46),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4040 u78 78) u124 124),(R Z7447 u94 94),(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),(R (R Z4934 u87 87) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u47 Z1986 47),(R (R Z5443 u91 91) u103 103),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2922 57),(R Z6727 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4366 u91 91),Z7661,(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),Z5034,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,(R Z5556 u124 124),Z2189,Z2189⟩,⟨(R Z3233 u64 64),(R Z6897 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4730,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1509,Z5170,Z1509,Z1509⟩,⟨(R u47 Z2418 47),(R Z5748 u103 103),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3536,Z7070,Z3536,Z3536⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R Z4821 u78 78),(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨(R Z1813 u103 103),(R Z5291 u87 87),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2741 117),(R Z6220 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3763,(R Z7252 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4106,Z7501,(R u68 Z171 68)⟩,⟨Z1087,(R Z4957 u91 91),Z1087,Z1087⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5464 u91 91),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨Z2946,(R Z6760 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z379 68),Z4511,(R Z7701 u46 46),(R u68 Z379 68)⟩,⟨Z1317,Z5074,Z1317,Z1317⟩,⟨(R Z2240 u111 111),(R Z5585 u124 124),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3341,(R Z6930 u77 77),Z3341,Z3341⟩⟩,⟨⟨Z602,(R Z4750 u78 78),Z602,Z602⟩,⟨Z1573,(R Z5206 u87 87),Z1573,Z1573⟩,⟨(R u114 Z2606 114),(R Z5783 u124 124),(R u114 Z2606 114),(R u114 Z2606 114)⟩,⟨Z3585,(R Z7108 u94 94),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4854 u78 78) u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1851 68),Z5335,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2782 117),Z6332,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3826,(R Z7323 u77 77),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R (R Z7373 u46 46) u77 77),(R u65 Z25 65)⟩,⟨Z928,(R (R Z4880 u78 78) u124 124),Z928,Z928⟩,⟨Z1924,(R Z5379 u124 124),Z1924,Z1924⟩,⟨(R u117 Z2834 117),(R Z6537 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z250,(R Z4198 u87 87),Z7582,Z250⟩,⟨Z1135,Z4998,Z1135,Z1135⟩,⟨Z2145,(R Z5501 u91 91),Z2145,Z2145⟩,⟨(R u57 Z3013 57),(R Z6819 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z476,Z4582,(R Z7787 u46 46),Z476⟩,⟨Z1364,Z5107,Z1364,Z1364⟩,⟨Z2326,Z5686,Z2326,Z2326⟩,⟨Z3418,(R Z6992 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z705,(R (R Z4782 u78 78) u87 87),Z705,Z705⟩,⟨(R u65 Z1694 65),(R Z5233 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,(R Z5832 u124 124),Z2666,Z2666⟩,⟨Z3649,(R Z7176 u77 77),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3982 u78 78) u87 87),Z7428,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),Z4917,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1965,Z5414,Z1965,Z1965⟩,⟨(R u128 Z2900 128),Z6653,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z304,Z4294,Z7641,Z304⟩,⟨(R u96 Z1223 96),(R Z5018 u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2176,(R Z5537 u103 103),Z2176,Z2176⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6854,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z526,Z4701,Z526,Z526⟩,⟨Z1470,(R Z5147 u103 103),Z1470,Z1470⟩,⟨(R u48 (R u47 Z2404 47) 48),(R (R Z5722 u103 103) u124 124),(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,⟨Z3493,(R Z7027 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R u47 Z721 47),(R (R Z4804 u78 78) u91 91),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u114 Z1752 114),(R (R Z5274 u87 87) u124 124),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u53 Z2724 53),Z6077,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3729,(R Z7223 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4044 u78 78),Z7455,(R u68 Z159 68)⟩,⟨(R u53 Z1027 53),Z4938,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u48 Z2032 48),(R Z5449 u91 91),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2929 57),(R Z6738 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4406,Z7667,(R u4 Z351 4)⟩,⟨Z1288,Z5050,Z1288,Z1288⟩,⟨Z2198,Z5562,Z2198,Z2198⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6906,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4735 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1519,Z5188,Z1519,Z1519⟩,⟨(R u48 (R u47 Z2461 47) 48),(R Z5752 u103 103),(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,⟨Z3545,Z7076,Z3545,Z3545⟩⟩,⟨⟨(R u48 Z762 48),(R Z4825 u78 78),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1818,(R (R Z5310 u87 87) u124 124),Z1818,Z1818⟩,⟨(R u117 Z2749 117),(R Z6260 u77 77),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3789,Z7263,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z175,Z4116,Z7513,Z175⟩,⟨Z1098,(R (R Z4963 u91 91) u124 124),Z1098,Z1098⟩,⟨(R u57 Z2089 57),(R (R Z5470 u91 91) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2952 57),(R Z6773 u77 77),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4536 u103 103),(R Z7734 u94 94),(R u1 Z398 1)⟩,⟨Z1330,Z5080,Z1330,Z1330⟩,⟨Z2245,(R (R Z5660 u103 103) u124 124),Z2245,Z2245⟩,⟨Z3355,Z6937,Z3355,Z3355⟩⟩,⟨⟨Z615,(R Z4756 u78 78),Z615,Z615⟩,⟨Z1595,(R (R (R Z5211 u87 87) u91 91) u103 103),Z1595,Z1595⟩,⟨(R u114 (R Z2610 u113 113) 114),Z5788,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,⟨Z3593,(R Z7118 u94 94),Z3593,Z3593⟩⟩,⟨⟨Z885,(R (R Z4858 u78 78) u103 103),Z885,Z885⟩,⟨(R u68 Z1859 68),(R Z5352 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z6379,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩,⟨Z3830,(R (R Z7333 u77 77) u94 94),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31692 ok31692)
