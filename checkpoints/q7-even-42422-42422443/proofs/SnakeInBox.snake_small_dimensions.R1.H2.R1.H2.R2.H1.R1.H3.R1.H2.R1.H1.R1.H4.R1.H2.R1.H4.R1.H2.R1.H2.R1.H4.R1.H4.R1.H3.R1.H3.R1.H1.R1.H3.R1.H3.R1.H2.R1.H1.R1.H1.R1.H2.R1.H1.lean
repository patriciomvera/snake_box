import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s39956 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440961) (lf 936836693758705690) (lf 90117)) (node (lf 55528894308389) (lf 8926462048) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687899719) (lf 95665565106222) (lf 56630687899719) (lf 56630687899719)) (node (lf 893003) (lf 1022424877887946778) (lf 893003) (lf 893003))) (node (node (lf 1646745) (lf 3539307) (lf 120959031050302) (lf 1646745)) (node (lf 11068262641749675245580) (lf 102258474123292) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301325) (lf 117654187327540) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906709713) (lf 14899708003) (lf 15906709713) (lf 15906709713))) (node (node (lf 14027202705) (lf 138547525812252) (lf 140750106329144) (lf 14027202705)) (node (lf 97318524526737) (lf 774706000816341022) (lf 97318524526737) (lf 97318524526737)) (node (lf 14564352149) (lf 1026938369496236096) (lf 14564352149) (lf 14564352149)) (node (lf 66528440295513) (lf 846773496364531724) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3959644171) (lf 117656804573236) (lf 3959644171) (lf 3959644171)) (node (lf 105015911211163) (lf 1035914783767707678) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699579551) (lf 9371981942711529554020) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260685) (lf 846759203250028564) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3457357) (lf 120958896783386) (lf 1204363)) (node (lf 10847144907794660253702) (lf 126452897874022) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8486466157489704943750) (lf 1135002771931004974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958091) (lf 16846143648) (lf 1958091) (lf 1958091))) (node (node (lf 13624369291) (lf 3219847) (lf 122060287508568) (lf 13624369291)) (node (lf 130304007577741) (lf 1026922976333217820) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364581849158054887438) (lf 918836583665762362) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958563) (lf 1022431477910601798) (lf 958563) (lf 958563))) (node (node (lf 7748434236364146507923) (lf 927828393583034398) (lf 140750643232836) (lf 7748434236364146507923)) (node (lf 11363446580124630417428) (lf 9297942726354516951070) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1098999269854691476) (lf 7896134317226884448332) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 141304224719069) (lf 990910674673270796) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 17044242358287) (lf 963872583899070522) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738356244511) (lf 94564442865708) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876195) (lf 1022413881831981068) (lf 1876195) (lf 1876195)) (node (lf 3277079) (lf 846773496901402644) (lf 3277079) (lf 3277079)))) (node (node (node (lf 122887) (lf 3227993) (lf 140748495519780) (lf 122887)) (node (lf 7046766629) (lf 963857187447488540) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 1135002771931267118) (lf 14027399365) (lf 14027399365)) (node (lf 1941709) (lf 103365233893414) (lf 1941709) (lf 1941709))) (node (node (lf 81604190059559036492267526) (lf 86870344319004) (lf 1153022670682914852) (lf 81604190059559036492267526)) (node (lf 34637770743823) (lf 1035940071326973980) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405532684431) (lf 927843784262795322) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023635) (lf 140753059471464) (lf 2023635) (lf 2023635))) (node (node (lf 118208171548823) (lf 837764097616855084) (lf 7969930296323065118788) (lf 118208171548823)) (node (lf 12013854871) (lf 8486340030305348829214) (lf 12013854871) (lf 12013854871)) (node (lf 122609976631447) (lf 963883576398102606) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720444884563640382) (lf 990876589946519566) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 87421577519247) (lf 117653516058631) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 1144008871808335916) (lf 17114325167) (lf 17114325167)) (node (lf 9003056068993060733092) (lf 1022408384407977998) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211559) (lf 720660612841160726) (lf 3211559) (lf 3211559)))) (node (node (node (lf 335897) (lf 3375461) (lf 120958628397112) (lf 335897)) (node (lf 3020251171) (lf 1035922479140667420) (lf 3020251171) (lf 3020251171)) (node (lf 13893197963) (lf 113254932676660) (lf 13893197963) (lf 13893197963)) (node (lf 2089199) (lf 1044959919931719728) (lf 2089199) (lf 2089199))) (node (node (lf 1187857) (lf 112159246352412) (lf 120958896963632) (lf 1187857)) (node (lf 131403384938639) (lf 125351037239324) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448525) (lf 1035930176930496570) (lf 14027448525) (lf 14027448525)) (node (lf 16980549861) (lf 1153006176397639692) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393367) (lf 963865983540641797) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 927828391100006430) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769369) (lf 117655798022230) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293443) (lf 7010591488410552565774) (lf 3293443) (lf 3293443))) (node (node (lf 88521290481808) (lf 963883578881130574) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161633475) (lf 1035922479141093420) (lf 14161633475) (lf 14161633475)) (node (lf 1908841) (lf 1022431474555158548) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 1153018271696814102) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 140748227035162) (lf 286731)) (node (lf 88255274414891845003001860) (lf 139646903238752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 7896044228741662457902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 124806382223408) (lf 909355) (lf 909355))) (node (node (lf 1006739467) (lf 3391859) (lf 936856485370658884) (lf 1006739467)) (node (lf 11068532859376786243596) (lf 117653515960348) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130305886822541) (lf 1144031961552699444) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906513073) (lf 17181409379) (lf 15906513073) (lf 15906513073))) (node (node (lf 1812111379) (lf 774706006252159006) (lf 1153035866164822072) (lf 1812111379)) (node (lf 11879686313) (lf 7895981169550786134046) (lf 11879686313) (lf 11879686313)) (node (lf 14832836805) (lf 1144031961552699456) (lf 14832836805) (lf 14832836805)) (node (lf 13872496543863466033208) (lf 990893082486964236) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 837756402512576650) (lf 126452763508788) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227824150619963546) (lf 1144001175227400222) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139652943757470) (lf 1135033558257041510) (lf 139652943757470) (lf 139652943757470)) (node (lf 3260687) (lf 828750302298963988) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3490127) (lf 990896381961420826) (lf 1597587)) (node (lf 11745419427) (lf 138547391594616) (lf 11745419427) (lf 11745419427)) (node (lf 5973286983) (lf 918829989548884014) (lf 5973286983) (lf 5973286983)) (node (lf 2056395) (lf 1022413883442593828) (lf 2056395) (lf 2056395))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 17181671584) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 1144016568389681180) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609573945547) (lf 1035930175722225722) (lf 122609573945547) (lf 122609573945547)) (node (lf 974931) (lf 140752723689542) (lf 974931) (lf 974931))) (node (node (lf 10182728842672787832836) (lf 86870344859678) (lf 1044949475376562256) (lf 10182728842672787832836)) (node (lf 11363716797751741415444) (lf 927828389891833886) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1761367) (lf 8486466156383682871372) (lf 1761367) (lf 1761367)) (node (lf 141304224522429) (lf 140752387670028) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1288063580369010702) (lf 1035930177937129530) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 69823350956063) (lf 1144008871808237612) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876069) (lf 1022421578413490188) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 990893083023835156) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1171591) (lf 3391835) (lf 140748629737510) (lf 1171591)) (node (lf 11342766245) (lf 86869471903772) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 1135002771931463726) (lf 15638077641) (lf 15638077641)) (node (lf 15906676909) (lf 1022435873809694758) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723245044522893318) (lf 94567060045852) (lf 140750106165284) (lf 81605370723245044522893318)) (node (lf 91277957943850287122137102) (lf 113256140750876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781587041621250719886) (lf 963872581281824826) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056371) (lf 6051198665889813790732) (lf 2056371) (lf 2056371))) (node (node (lf 14429642899) (lf 963864887183458348) (lf 122060556255302) (lf 14429642899)) (node (lf 855785096216887446) (lf 918821190502973470) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804116066455) (lf 9298122896727891165262) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310257855) (lf 103364831592462) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 122606218076303) (lf 8926462016) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738356228145) (lf 918828890037256236) (lf 35738356228145) (lf 35738356228145)) (node (lf 108203214782563847118798918) (lf 1022425976594284558) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326247) (lf 747685509140365334) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1187975) (lf 3408231) (lf 104466222415934) (lf 1187975)) (node (lf 3959808043) (lf 95661001654300) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531386436) (lf 126450682822708) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911055) (lf 1022424879901212728) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 117653515763719) (lf 1153029268558086192) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 139646433230876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 941365585509941392) (lf 1144016568390189114) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523817079) (lf 103364831576076) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563877013) (lf 95666572099630) (lf 14563877013) (lf 14563877013)) (node (lf 1414164371814629418) (lf 963857188119035934) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14564384969) (lf 1135024762164019286) (lf 14564384969) (lf 14564384969)) (node (lf 3514795) (lf 140750105985038) (lf 3514795) (lf 3514795))) (node (node (lf 10805772432) (lf 113258624122958) (lf 10805772432) (lf 10805772432)) (node (lf 97926681079912863791333380) (lf 8486529189186280128556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500754985) (lf 1022407285433204758) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277113) (lf 120958896750614) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 990888685379911706) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 125353252028516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393151171) (lf 837765196256067630) (lf 118211393151171) (lf 118211393151171)) (node (lf 13355938164704931299370) (lf 16845865120) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 9597722763) (lf 3252619) (lf 140750643003460) (lf 9597722763)) (node (lf 103915460059301) (lf 8053489692) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707800064226900869260) (lf 139646433230900) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248690353) (lf 124809335259198) (lf 17248690353) (lf 17248690353))) (node (node (lf 10403094675) (lf 86870344499230) (lf 140752388030520) (lf 10403094675)) (node (lf 3959857203) (lf 774706005379743774) (lf 3959857203) (lf 3959857203)) (node (lf 14564237461) (lf 139646433230912) (lf 14564237461) (lf 14564237461)) (node (lf 2089211) (lf 972880883000999948) (lf 2089211) (lf 2089211))) (node (node (lf 102264984453258) (lf 138547391594548) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685099180) (lf 7895990184446622285868) (lf 12685099180) (lf 12685099180)) (node (lf 23623114840) (lf 16845865059) (lf 23623114840) (lf 23623114840)) (node (lf 3195157) (lf 972865490375082004) (lf 3195157) (lf 3195157)))) (node (node (node (lf 106501) (lf 3260753) (lf 140752387784730) (lf 106501)) (node (lf 8486285992611741450374) (lf 1144052852743716988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 9298086850338686091310) (lf 7047028805) (lf 7047028805)) (node (lf 8389501029) (lf 1022424878559035428) (lf 8389501029) (lf 8389501029))) (node (node (lf 774698310208405636) (lf 3359103) (lf 1153012775078117412) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 6442975260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858267791) (lf 7600977394952135344186) (lf 114912858267791) (lf 114912858267791)) (node (lf 679987) (lf 124809469689944) (lf 679987) (lf 679987))) (node (node (lf 83572884127876) (lf 86870345056286) (lf 14899970236) (lf 83572884127876)) (node (lf 12819308711) (lf 1134993975837884446) (lf 12819308711) (lf 12819308711)) (node (lf 12618104419007622332438) (lf 112158239883340) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9445872513900345131196) (lf 1153002877996924942) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 105014166282395) (lf 1135009369000722437) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216607263) (lf 8412553061706957799468) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598678076773038304280612) (lf 1022435872064864268) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359007) (lf 122058408362004) (lf 3359007) (lf 3359007)))) (node (node (node (lf 139271) (lf 3539291) (lf 120958091526192) (lf 139271)) (node (lf 11879653541) (lf 94561490010140) (lf 11879653541) (lf 11879653541)) (node (lf 630859) (lf 918836583665713204) (lf 630859) (lf 630859)) (node (lf 1957999) (lf 103365904982064) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955787) (lf 95666571690012) (lf 1153018272770555942) (lf 113810124955787)) (node (lf 105015240155303) (lf 1135020364117164060) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 9298122885732774887482) (lf 1712209) (lf 1712209)) (node (lf 9224480056518695862450) (lf 7231790286609372577804) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677910037) (lf 1135001673023848492) (lf 140752254074968) (lf 1677910037)) (node (lf 1107989974287171734) (lf 1026907583170478110) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076770979996205891734) (lf 1135020364117311566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099733975230) (lf 120957017636878) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122608365592719) (lf 927853682350473292) (lf 122608365592719) (lf 122608365592719)) (node (lf 175926223028272) (lf 927836089292013612) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805324288199) (lf 140752723230734) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457325) (lf 855771900197453846) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187973) (lf 3178857) (lf 118759873577048) (lf 1187973)) (node (lf 11611234443) (lf 927837185984806940) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301387) (lf 963882476215304244) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040714415) (lf 138001461510206) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715087) (lf 125351036682247) (lf 122060556075056) (lf 10805715087)) (node (lf 26941189365801) (lf 1144039658134208540) (lf 26941189365801) (lf 26941189365801)) (node (lf 679955) (lf 112158239719488) (lf 679955) (lf 679955)) (node (lf 8523800663) (lf 120957017620492) (lf 8523800663) (lf 8523800663))) (node (node (lf 7969822190145161576596) (lf 95665565057031) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11584834533905444192282) (lf 9298122870339612098590) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 23220338714) (lf 1135032458745249888) (lf 23220338714) (lf 23220338714)) (node (lf 3211529) (lf 1153029266276384782) (lf 3211529) (lf 3211529))) (node (node (lf 11476967587) (lf 1035945570965700694) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 9371981911925203976236) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257893) (lf 1022424877619511318) (lf 15638257893) (lf 15638257893)) (node (lf 3391803) (lf 7305793441184017317910) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1153022670011826202) (lf 1597573)) (node (lf 1368103) (lf 1144039658604183652) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 963865983540789294) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941707) (lf 124808529707088) (lf 1941707) (lf 1941707))) (node (node (lf 10403045515) (lf 3449251) (lf 120960239009872) (lf 10403045515)) (node (lf 97318390243469) (lf 918836583665713180) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1144040757645852724) (lf 1695823) (lf 1695823)) (node (lf 1153052362329948336) (lf 1022435875822960708) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 12013723795) (lf 86870344597534) (lf 122058542907454) (lf 12013723795)) (node (lf 1466515) (lf 783713200876404766) (lf 1466515) (lf 1466515)) (node (lf 16443482261) (lf 1144040757645852736) (lf 16443482261) (lf 16443482261)) (node (lf 208915598835820) (lf 140750105968652) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 156132597514252) (lf 918836587491065914) (lf 156132597514252) (lf 156132597514252)) (node (lf 138551150198956) (lf 837764092583641132) (lf 138551150198956) (lf 138551150198956)) (node (lf 827491) (lf 1022401787203895308) (lf 827491) (lf 827491)) (node (lf 3326229) (lf 846766899831537684) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155205) (lf 3473751) (lf 855774099891798052) (lf 1155205)) (node (lf 3825541159) (lf 837756396002066460) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 9371909855430677545006) (lf 13490512069) (lf 13490512069)) (node (lf 8389500973) (lf 1044959919126413348) (lf 8389500973) (lf 8389500973))) (node (node (lf 918828891648401540) (lf 3473791) (lf 8560081973902582349860) (lf 918828891648401540)) (node (lf 34637904994343) (lf 138546787123228) (lf 34637904994343) (lf 34637904994343)) (node (lf 113813078204559) (lf 918836586618650682) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007251) (lf 17181728988) (lf 2007251) (lf 2007251))) (node (node (lf 10256777027746147745798) (lf 1144001175697211422) (lf 1153040264614051902) (lf 10256777027746147745798)) (node (lf 16577405095) (lf 7600896314765679738910) (lf 16577405095) (lf 16577405095)) (node (lf 135804653084887) (lf 9371981929517390020684) (lf 135804653084887) (lf 135804653084887)) (node (lf 210015244697710) (lf 7305586271203111387150) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 122606352326807) (lf 112159112134720) (lf 122606352326807) (lf 122606352326807)) (node (lf 105015911243935) (lf 963864884029161516) (lf 105015911243935) (lf 105015911243935)) (node (lf 128108474179749) (lf 1022398488803180558) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260709) (lf 7305793440084505690132) (lf 3260709) (lf 3260709)))) (node (node (node (lf 204805) (lf 3440993) (lf 855785095008075832) (lf 204805)) (node (lf 15637815465) (lf 927836086473162780) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 102262634922036) (lf 13893214411) (lf 13893214411)) (node (lf 8523735119) (lf 1022425978875985968) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600770206283894702214) (lf 9060122652) (lf 999900284157624368) (lf 7600770206283894702214)) (node (lf 131403519221903) (lf 1035945568885194780) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395977) (lf 102262635233338) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121131061) (lf 1153003977374351372) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893717) (lf 837765197128482862) (lf 5972893717) (lf 5972893717)) (node (lf 35737953542169) (lf 1144001175226941470) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348809) (lf 1144027563506466894) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249059068) (lf 1153011674090078222) (lf 17249059068) (lf 17249059068))) (node (node (lf 8191210140627843104910) (lf 1035940073407561804) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13356277955) (lf 963864886311043116) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 124807187431444) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244337) (lf 1044923084547358742) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253521) (lf 3359083) (lf 17181409440) (lf 1253521)) (node (lf 12550758563) (lf 1035923578652311580) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 963883575726948404) (lf 121509793849485) (lf 121509793849485)) (node (lf 17248936145) (lf 114361826566224) (lf 17248936145) (lf 17248936145))) (node (node (lf 11879456909) (lf 8053293061) (lf 855787295641944120) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 138546787581980) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 113257751363648) (lf 14430134467) (lf 14430134467)) (node (lf 2089207) (lf 846766899294666764) (lf 2089207) (lf 2089207))) (node (node (lf 1946378259) (lf 8926003252) (lf 1946378259) (lf 1946378259)) (node (lf 103916399648939) (lf 1134993975838244894) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353229) (lf 1144040757645852768) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 140752387686414) (lf 3326217) (lf 3326217))) (node (node (lf 8338730055520019054755) (lf 1144031962022789206) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369576645) (lf 837765192095268910) (lf 15369576645) (lf 15369576645)) (node (lf 15638241449) (lf 124809469149206) (lf 15638241449) (lf 15638241449)) (node (lf 3522875) (lf 103364831690778) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 972865490777735194) (lf 155653)) (node (lf 55528894341157) (lf 9060679776) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 837765192497971246) (lf 56630687948871) (lf 56630687948871)) (node (lf 892971) (lf 140752723329050) (lf 892971) (lf 892971))) (node (node (lf 1646761) (lf 3285391) (lf 122058542678078) (lf 1646761)) (node (lf 11068532859376786292772) (lf 4295393308) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323533) (lf 1035945568885194804) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906709681) (lf 15235530940) (lf 15906709681) (lf 15906709681))) (node (node (lf 7674638256168252850316) (lf 139646903238684) (lf 1153029269094957112) (lf 7674638256168252850316)) (node (lf 11879702701) (lf 6862963501421172195358) (lf 11879702701) (lf 11879702701)) (node (lf 14832787653) (lf 1035945568885194816) (lf 14832787653) (lf 14832787653)) (node (lf 66527500640313) (lf 990888684440387596) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85231410240267290920763402) (lf 8926265396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102816351084699) (lf 9298194927933650157598) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699514015) (lf 1135032458745413732) (lf 140202699514015) (lf 140202699514015)) (node (lf 3162383) (lf 1153003977911222292) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3490125) (lf 122058408411162) (lf 1335435)) (node (lf 10847144907794593103878) (lf 1135033558861054054) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 1144009971319963694) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 127558583844968) (lf 1958059) (lf 1958059))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 140751985180760) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 1035930175722176540) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920481182758551566) (lf 927843783054721082) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958547) (lf 1022435875957178438) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 927828393717252126) (lf 120959568150598) (lf 1220629)) (node (lf 11363716797751741530148) (lf 9371729702649489375262) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1098997070428668052) (lf 927853679867445324) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 141304224719037) (lf 8560262104693537964044) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 34636696870935) (lf 102263641866298) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823350956091) (lf 1026915279751774252) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892579) (lf 1022418279878557708) (lf 1892579) (lf 1892579)) (node (lf 3293463) (lf 990888684977258516) (lf 3293463) (lf 3293463)))) (node (node (node (lf 188423) (lf 3277145) (lf 103365234393126) (lf 188423)) (node (lf 3825606697) (lf 86867861291036) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 1144009971320225838) (lf 14564270277) (lf 14564270277)) (node (lf 1941677) (lf 1022424878693253158) (lf 1941677) (lf 1941677))) (node (node (lf 81605370651179753903570950) (lf 86863432089607) (lf 855787294299766820) (lf 81605370651179753903570950)) (node (lf 34637770711055) (lf 112158239719452) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491791) (lf 8486430117691059191866) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023603) (lf 5460875833932270125068) (lf 2023603) (lf 2023603))) (node (node (lf 14429659287) (lf 94566925991980) (lf 8560226106682844512324) (lf 14429659287)) (node (lf 12819161239) (lf 837756400163045406) (lf 12819161239) (lf 12819161239)) (node (lf 118211661586583) (lf 8412679181188222074958) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358953183) (lf 738678309348737038) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 105014032031895) (lf 125353251864640) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325151) (lf 918828888426643500) (lf 17114325151) (lf 17114325151)) (node (lf 9003074083391570215076) (lf 1022413881966198798) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227943) (lf 6789095455934860443670) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598041) (lf 3391845) (lf 122058140024888) (lf 598041)) (node (lf 3959791659) (lf 94566053412892) (lf 3959791659) (lf 3959791659)) (node (lf 927853687049044106) (lf 117653516058676) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958095) (lf 140754334122032) (lf 1958095) (lf 1958095))) (node (node (lf 1140973581) (lf 113258623778844) (lf 122058408591408) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 126450683084828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448465) (lf 9298194943326812946490) (lf 14027448465) (lf 14027448465)) (node (lf 2072821) (lf 738678309214519308) (lf 2072821) (lf 2072821))) (node (node (lf 14563877015) (lf 963865986695086126) (lf 14563877015) (lf 14563877015)) (node (lf 11511308769138242289688) (lf 8486430102297896402974) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 12691792317210438467608) (lf 1135024762163822678) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326211) (lf 999900281875922958) (lf 3326211) (lf 3326211))) (node (node (lf 10805821592) (lf 113258623926350) (lf 10805821592) (lf 10805821592)) (node (lf 8338874188302428700867) (lf 94566053838892) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 124809469132820) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473717) (lf 846777895082197014) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548875) (lf 3178821) (lf 846766900234190874) (lf 548875)) (node (lf 125905692565667) (lf 139647037456480) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 837765194645454894) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811083) (lf 124806919094328) (lf 811083) (lf 811083))) (node (node (lf 1812045835) (lf 3424627) (lf 972885282389688388) (lf 1812045835)) (node (lf 97318390292645) (lf 6442876956) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629901) (lf 126450683084852) (lf 130306960629901) (lf 130306960629901)) (node (lf 17248886993) (lf 17181728956) (lf 17248886993) (lf 17248886993))) (node (node (lf 1812127763) (lf 774706000279355399) (lf 8560262128882793775160) (lf 1812127763)) (node (lf 11879686289) (lf 774706003769131038) (lf 11879686289) (lf 11879686289)) (node (lf 16443482329) (lf 125351037239360) (lf 16443482329) (lf 16443482329)) (node (lf 13872496543862660726840) (lf 1153022669072302092) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 86871821664394) (lf 8926462004) (lf 86871821664394) (lf 86871821664394)) (node (lf 9224218816401005428890) (lf 9372080983420424912926) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139652943691934) (lf 1144040757646000230) (lf 139652943691934) (lf 139652943691934)) (node (lf 3293455) (lf 103364831641620) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597603) (lf 3178833) (lf 990900780007997466) (lf 1597603)) (node (lf 127005338427555) (lf 139646903238776) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028807) (lf 7896134300734210031662) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 1022418281489170468) (lf 1663147) (lf 1663147))) (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 127558248300648) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 112155286831132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300559) (lf 102262634971194) (lf 114912858300559) (lf 114912858300559)) (node (lf 974899) (lf 124809469624400) (lf 974899) (lf 974899))) (node (node (lf 10182836929063844724740) (lf 1026907585385365534) (lf 140751448539216) (lf 10182836929063844724740)) (node (lf 12819308723) (lf 963857187447668766) (lf 12819308723) (lf 12819308723)) (node (lf 48934106488855) (lf 963882478497087564) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664395965) (lf 720657313769357326) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1288063580368977934) (lf 102262634921989) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 34638576082975) (lf 7527109346167288709164) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731139018789) (lf 1022424876948422668) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391773) (lf 855787293226024980) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1237127) (lf 3440987) (lf 103365905481776) (lf 1237127)) (node (lf 11879653543) (lf 1134993975837704220) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 1144009971320422446) (lf 15638143177) (lf 15638143177)) (node (lf 16980484301) (lf 1044959919260631078) (lf 16980484301) (lf 16980484301))) (node (node (lf 96217938927759) (lf 95660598853637) (lf 140752387866660) (lf 96217938927759)) (node (lf 91277957943849737030778894) (lf 1026933971449659420) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125297806) (lf 8412679170193105797178) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1859795) (lf 6493920523659648335884) (lf 1859795) (lf 1859795))) (node (node (lf 14429708439) (lf 1026915281966759980) (lf 140752388145222) (lf 14429708439)) (node (lf 1107989974287270054) (lf 927828389891932190) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076798002144061571270) (lf 9371909873022863589454) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140203773386943) (lf 855771899660582926) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122608365592731) (lf 8053587975) (lf 122608365592731) (lf 122608365592731)) (node (lf 1441187619047669808) (lf 7896134299634698403884) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 108203214782563847118798886) (lf 1022431474152505358) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375405) (lf 792721505414152214) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253511) (lf 3424615) (lf 107764757299268) (lf 1253511)) (node (lf 11745468587) (lf 837765192095219740) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531386380) (lf 8053588020) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911023) (lf 140752723574840) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 117656804573212) (lf 1153030368069730352) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 1035953265466703900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 9372080998813587701818) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 855771899526365196) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458905) (lf 1026916381478387758) (lf 12416458905) (lf 12416458905)) (node (lf 1414164371814629402) (lf 8412679154799943008286) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14564384921) (lf 1144031961552978006) (lf 14564384921) (lf 14564384921)) (node (lf 3547567) (lf 1153025967741452302) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 1135020364721520718) (lf 1335331) (lf 1335331)) (node (lf 11953940559313576148996) (lf 1026915281094344748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500738601) (lf 1022408384944848918) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309881) (lf 122058408378390) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1153018271965249562) (lf 1138821)) (node (lf 1026913085091496068) (lf 125352379449351) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127007486173379) (lf 9297996778346138517550) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958125) (lf 124807321747518) (lf 1958125) (lf 1958125))) (node (node (lf 10403029131) (lf 3375481) (lf 120959567921222) (lf 10403029131)) (node (lf 95119232770189) (lf 138546787024924) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 125352379449396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1153052362330144976) (lf 140752723623998) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 12013707411) (lf 86870478716958) (lf 882809993186279486) (lf 12013707411)) (node (lf 3557187619) (lf 9297933719155262193694) (lf 3557187619) (lf 3557187619)) (node (lf 16443449493) (lf 1144039658134208576) (lf 16443449493) (lf 16443449493)) (node (lf 2056379) (lf 120958896668684) (lf 2056379) (lf 2056379))) (node (node (lf 837756402512576650) (lf 139646903238708) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138551150198956) (lf 783720899605282860) (lf 138551150198956) (lf 138551150198956)) (node (lf 23623114832) (lf 1022395190134030348) (lf 23623114832) (lf 23623114832)) (node (lf 3227925) (lf 120957017686036) (lf 3227925) (lf 3227925)))) (node (node (node (lf 172037) (lf 3359063) (lf 747687708834709540) (lf 172037)) (node (lf 1384489) (lf 774706000279355420) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 963865984212058158) (lf 5973352521) (lf 5973352521)) (node (lf 7315693645) (lf 1022425978070679588) (lf 7315693645) (lf 7315693645))) (node (node (lf 918813498284261508) (lf 3383707) (lf 6789194542823244169252) (lf 918813498284261508)) (node (lf 8707709974640019669132) (lf 125351036977180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609573945487) (lf 7896125300132025040954) (lf 122609573945487) (lf 122609573945487)) (node (lf 13651122103079349665842) (lf 1044959922616074328) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1237015) (lf 86870479274014) (lf 17181671612) (lf 1237015)) (node (lf 12819308695) (lf 1144001175226843166) (lf 12819308695) (lf 12819308695)) (node (lf 122610110882003) (lf 1135019264605683788) (lf 122610110882003) (lf 122610110882003)) (node (lf 9445872513900345000124) (lf 720658413281001486) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122606352326811) (lf 1135009369605242938) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325103) (lf 8486340038001930223660) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076771388835266596) (lf 124809469067276) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408159) (lf 1044938477575929876) (lf 3408159) (lf 3408159)))) (node (node (node (lf 204807) (lf 3318163) (lf 122057603153968) (lf 204807)) (node (lf 12416524453) (lf 837764092583575580) (lf 12416524453) (lf 12416524453)) (node (lf 647243) (lf 963872580610506804) (lf 647243) (lf 647243)) (node (lf 8523735143) (lf 124807187660848) (lf 8523735143) (lf 8523735143))) (node (node (lf 113811198697611) (lf 3489890309) (lf 7969822193439333613606) (lf 113811198697611)) (node (lf 97318524477583) (lf 1144027563506122780) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412365) (lf 9371909862027747311674) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 720658413146783756) (lf 2007157) (lf 2007157))) (node (node (lf 3825410071) (lf 1144008872278605868) (lf 140752388292696) (lf 3825410071)) (node (lf 1107989973884518550) (lf 1035914782559436830) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076798002144061472918) (lf 1144027563506270286) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099197104318) (lf 122056529264654) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7010483411371519295630) (lf 963882479369502796) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 175926222979120) (lf 9298086849239174463532) (lf 175926222979120) (lf 175926222979120)) (node (lf 135805324288167) (lf 140754333843470) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522861) (lf 972865490509299734) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253509) (lf 3211625) (lf 14765490336) (lf 1253509)) (node (lf 11745452195) (lf 963865983540641820) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082829) (lf 112156629106740) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248936169) (lf 107764756799556) (lf 17248936169) (lf 17248936169))) (node (node (lf 11879456911) (lf 125353386082332) (lf 140752253747248) (lf 11879456911)) (node (lf 35737416622125) (lf 126451891093532) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761491) (lf 1144026463994478656) (lf 1761491) (lf 1761491)) (node (lf 7986798679) (lf 122056529248268) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 1135002772535476270) (lf 1269787) (lf 1269787)) (node (lf 105016045559987) (lf 1026907583170740254) (lf 105016045559987) (lf 105016045559987)) (node (lf 23220273178) (lf 1144039658134208608) (lf 23220273178) (lf 23220273178)) (node (lf 3227913) (lf 8560181040999756775438) (lf 3227913) (lf 3227913))) (node (node (lf 12013838499) (lf 1035945571099918422) (lf 12013838499) (lf 12013838499)) (node (lf 15369543875) (lf 1135001672419835948) (lf 15369543875) (lf 15369543875)) (node (lf 15638257865) (lf 1022425977131155478) (lf 15638257865) (lf 15638257865)) (node (lf 3440955) (lf 1153029266813255702) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 855787293628678170) (lf 1138823)) (node (lf 10846892702916925472774) (lf 1144039658134208519) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486430125394151096454) (lf 95663954591790) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941675) (lf 124809066578008) (lf 1941675) (lf 1941675))) (node (node (lf 11476787339) (lf 3473785) (lf 1044949473497514064) (lf 11476787339)) (node (lf 130304007577765) (lf 927843783054671900) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523139599) (lf 138546787582004) (lf 44535523139599) (lf 44535523139599)) (node (lf 1153052362061512880) (lf 124809469526084) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 14161207443) (lf 86870478815262) (lf 140750240579646) (lf 14161207443)) (node (lf 12550824099) (lf 7600842271570151194654) (lf 12550824099) (lf 12550824099)) (node (lf 16443285653) (lf 138546787582016) (lf 16443285653) (lf 16443285653)) (node (lf 25502392436) (lf 990896381021896716) (lf 25502392436) (lf 25502392436))) (node (node (lf 1279038238836817932) (lf 918836583665713159) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16912982188) (lf 918828887084269612) (lf 16912982188) (lf 16912982188)) (node (lf 843875) (lf 124805308317708) (lf 843875) (lf 843875)) (node (lf 3162391) (lf 7231862348601457147924) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1220741) (lf 3490135) (lf 882795697656070180) (lf 1220741)) (node (lf 7046766631) (lf 86865713807388) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 1026916379263762478) (lf 14027399367) (lf 14027399367)) (node (lf 7315497005) (lf 140752723410980) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171471) (lf 3506559) (lf 1153018272636338212) (lf 1171471)) (node (lf 26941189316623) (lf 139646432968732) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439694991) (lf 9298077849736501100602) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007219) (lf 127558584352872) (lf 2007219) (lf 2007219))) (node (node (lf 10256777031044749778950) (lf 1144001175831429150) (lf 122060556189758) (lf 10256777031044749778950)) (node (lf 16577405079) (lf 7896044219945569435678) (lf 16577405079) (lf 16577405079)) (node (lf 122610110881943) (lf 1135019264605880396) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884563640382) (lf 1153003977508569102) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 105014166282383) (lf 113258623778880) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551866543) (lf 94564442964012) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229124) (lf 1022399588314824718) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309861) (lf 990900779605344276) (lf 3309861) (lf 3309861)))) (node (node (node (lf 204817) (lf 3473761) (lf 882806692772347960) (lf 204817)) (node (lf 15637881001) (lf 963864884028997660) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 1135009369000722484) (lf 13758980291) (lf 13758980291)) (node (lf 8523735087) (lf 1022431476434206768) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842263877932630150) (lf 102263641554972) (lf 8560118009296671146032) (lf 7600842263877932630150)) (node (lf 96218744414351) (lf 117655797940252) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395921) (lf 1135009369001033786) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566565) (lf 720660612170072076) (lf 8389566565) (lf 8389566565))) (node (node (lf 5973155865) (lf 95666437619758) (lf 5973155865) (lf 5973155865)) (node (lf 66524816023605) (lf 7896125284738862252062) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769431) (lf 9372081009808703979598) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162371) (lf 1153012773601722382) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627843072142) (lf 112159112495180) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13624713411) (lf 9298122878036193493036) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 1022424877485293588) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309873) (lf 140748227002390) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384593) (lf 3391851) (lf 882809991307231294) (lf 1384593)) (node (lf 12550758539) (lf 95665565057052) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 113256140750900) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248936113) (lf 118759873077336) (lf 17248936113) (lf 17248936113))) (node (node (lf 14026940557) (lf 8926461980) (lf 120958897029176) (lf 14026940557)) (node (lf 11215908654132681310224) (lf 139646433427484) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14430134419) (lf 1135020364117164096) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 7231862344203410636812) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946378251) (lf 112159112134708) (lf 1946378251) (lf 1946378251)) (node (lf 103916399648923) (lf 1144001175227203614) (lf 103916399648923) (lf 103916399648923)) (node (lf 16913244364) (lf 138546787582048) (lf 16913244364) (lf 16913244364)) (node (lf 3178765) (lf 1153049057485979662) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 125353251864672) (lf 1351717) (lf 1351717)) (node (lf 15369609413) (lf 95661807009838) (lf 15369609413) (lf 15369609413)) (node (lf 1049465172316979368) (lf 1044959918186889238) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3350935) (lf 855771900465889306) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3506497) (lf 120957017735194) (lf 155655)) (node (lf 88253503491431971867082756) (lf 138547391594592) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 7527109347266800336942) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909411) (lf 124805576917028) (lf 909411) (lf 909411))) (node (node (lf 7379454317793767374980) (lf 3482023) (lf 1044939577892864062) (lf 7379454317793767374980)) (node (lf 11068532859376786292748) (lf 112155286732828) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130306960629957) (lf 117655797940276) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248919761) (lf 127555966140515) (lf 17248919761) (lf 17248919761))) (node (node (lf 1204243) (lf 139646432673799) (lf 7969885253729721565240) (lf 1204243)) (node (lf 11879702697) (lf 7527046288075924013086) (lf 11879702697) (lf 11879702697)) (node (lf 14832787605) (lf 117655797940288) (lf 14832787605) (lf 14832787605)) (node (lf 13872496543863466164312) (lf 1153018271025725452) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102815008776339) (lf 125353251864628) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150620029098) (lf 9371981904228622581790) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139652943757518) (lf 1144039658134372452) (lf 139652943757518) (lf 139652943757518)) (node (lf 3211535) (lf 720660612706942996) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3539277) (lf 1044938477978583066) (lf 1597579)) (node (lf 11745435815) (lf 1144040758115811430) (lf 11745435815) (lf 11745435815)) (node (lf 4899528773) (lf 7896125293534955274286) (lf 4899528773) (lf 4899528773)) (node (lf 1859787) (lf 17181728928) (lf 1859787) (lf 1859787))) (node (node (lf 1155085) (lf 3391869) (lf 14899970208) (lf 1155085)) (node (lf 130304812884133) (lf 102262634922012) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322920480632667160590) (lf 963872580610555962) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958515) (lf 124809469542470) (lf 958515) (lf 958515))) (node (node (lf 29139004465171) (lf 963857190602063902) (lf 140750777450566) (lf 29139004465171)) (node (lf 11363716797751741530132) (lf 837756396002246686) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1098999269451923604) (lf 927853681478058060) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141304224653533) (lf 1153040261258608652) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 34636696870927) (lf 1026922978548154426) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738356146207) (lf 94566053478444) (lf 35738356146207) (lf 35738356146207)) (node (lf 1859779) (lf 103363489062924) (lf 1859779) (lf 1859779)) (node (lf 3326231) (lf 1153018271562596372) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3342681) (lf 120957420437542) (lf 319495)) (node (lf 7046832169) (lf 1026907583170199580) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 9371972905825460846638) (lf 15638012101) (lf 15638012101)) (node (lf 16980484325) (lf 1022425978204897318) (lf 16980484325) (lf 16980484325))) (node (node (lf 81605370723237347941498886) (lf 86870478536732) (lf 936852087592583204) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 1144026463994478620) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297862) (lf 927843785873408058) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056419) (lf 720654015100207116) (lf 2056419) (lf 2056419))) (node (node (lf 10671546515) (lf 918828890909671468) (lf 8560262135479863541828) (lf 10671546515)) (node (lf 16577454231) (lf 9297996769550045495326) (lf 16577454231) (lf 16577454231)) (node (lf 135804653068487) (lf 8486466157483194499150) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304358887647) (lf 792721504877281294) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122606218076311) (lf 126452763508800) (lf 122606218076311) (lf 122606218076311)) (node (lf 140200551768223) (lf 8412634126500250615852) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892455) (lf 103363623280654) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 846761402407534614) (lf 3260711) (lf 3260711)))) (node (node (node (lf 598057) (lf 3424613) (lf 1044936279357980728) (lf 598057)) (node (lf 3020251147) (lf 1135001672419213340) (lf 3020251147) (lf 3020251147)) (node (lf 1679437) (lf 6442975284) (lf 1679437) (lf 1679437)) (node (lf 1958063) (lf 103366441852984) (lf 1958063) (lf 1958063))) (node (node (lf 3288473615) (lf 113258757996572) (lf 140750106263600) (lf 3288473615)) (node (lf 8781505959783715651750) (lf 8053850140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432137) (lf 9371981919621785370682) (lf 14027432137) (lf 14027432137)) (node (lf 2007269) (lf 792721504743063564) (lf 2007269) (lf 2007269))) (node (node (lf 10805780629) (lf 963865983540641799) (lf 10805780629) (lf 10805780629)) (node (lf 12416516248) (lf 9298086841542593069086) (lf 12416516248) (lf 12416516248)) (node (lf 12691900403601495359512) (lf 1144031961552781398) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3416479) (lf 1153022669206519822) (lf 3416479) (lf 3416479))) (node (node (lf 10805821584) (lf 1026933973664432206) (lf 10805821584) (lf 10805821584)) (node (lf 1613893) (lf 1135001672419639340) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 140752723279892) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522869) (lf 7010591492808599076886) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 846767999745835034) (lf 286739)) (node (lf 125905692598437) (lf 1035953267547095140) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393167559) (lf 8412553062806469427246) (lf 118211393167559) (lf 118211393167559)) (node (lf 811051) (lf 12617777251) (lf 811051) (lf 811051))) (node (node (lf 1812062219) (lf 3506547) (lf 120959433703492) (lf 1812062219)) (node (lf 103915728511147) (lf 125351036878876) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132676) (lf 8053850164) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248886961) (lf 17181925564) (lf 17248886961) (lf 17248886961))) (node (node (lf 3422773267) (lf 783713205506916382) (lf 1153040264211398712) (lf 3422773267)) (node (lf 797232803100295312) (lf 8412490003615593103390) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832836757) (lf 8053850176) (lf 14832836757) (lf 14832836757)) (node (lf 13872496542763149099064) (lf 855787292689154060) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 102265185853586) (lf 8053489671) (lf 102265185853586) (lf 102265185853586)) (node (lf 9224227823600260169882) (lf 7527055302971760164908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1144036915261587614) (lf 9372081023002843512934) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3326223) (lf 855771900063236116) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 990906277566218266) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 139646433427463) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 927837187193028654) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 103365099675684) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 17181687968) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 113254932676636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609573945543) (lf 1135009369000771642) (lf 122609573945543) (lf 122609573945543)) (node (lf 811091) (lf 1044959922079203408) (lf 811091) (lf 811091))) (node (node (lf 10182836931263069331460) (lf 1035914784640122910) (lf 120960776110168) (lf 10182836931263069331460)) (node (lf 12416606375) (lf 86867861471262) (lf 12416606375) (lf 12416606375)) (node (lf 12618104419557713788998) (lf 9298122895628379537484) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 139104127525053) (lf 846758103335731214) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521357615255) (lf 102263507845178) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705583) (lf 7896044227642150830124) (lf 69823216705583) (lf 69823216705583)) (node (lf 59930162274341) (lf 1022425976460066828) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490077) (lf 936852086518841364) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1368199) (lf 3473755) (lf 855780696961564720) (lf 1368199)) (node (lf 12416524455) (lf 1144001175226662940) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 9372080992216517935150) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 140752723427366) (lf 16980484269) (lf 16980484269))) (node (node (lf 113810124972175) (lf 95666437472284) (lf 6789194543922755797030) (lf 113810124972175)) (node (lf 97318524510375) (lf 1035941170838618140) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125265038) (lf 8486466146488078221370) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1859763) (lf 846758103201513484) (lf 1859763) (lf 1859763))) (node (node (lf 7895918115861830975622) (lf 1035922481221517356) (lf 8560262142076933308496) (lf 7895918115861830975622)) (node (lf 1107989974287270038) (lf 963857187447767070) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 8191327264458147414166) (lf 1035941170838765646) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445881521099734106334) (lf 882793497424855054) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122606218043535) (lf 138547391594560) (lf 122606218043535) (lf 122606218043535)) (node (lf 1441187619047669808) (lf 927836087681400876) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 108203214782563297027211302) (lf 124809469083662) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391789) (lf 828750302433181718) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384583) (lf 3457383) (lf 108864268927046) (lf 1384583)) (node (lf 11611234467) (lf 95661806960668) (lf 11611234467) (lf 11611234467)) (node (lf 12249124496039062568972) (lf 138546787123252) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718415) (lf 104466221916222) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219409) (lf 9060483100) (lf 1153035865627951152) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 125352379449372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 712787) (lf 963882476215304256) (lf 712787) (lf 712787)) (node (lf 8121147479) (lf 882793497290637324) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563942553) (lf 1035923580733145134) (lf 14563942553) (lf 14563942553)) (node (lf 1414164371814563866) (lf 8486466131094915432478) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 119311374549144) (lf 9372081014206750490710) (lf 119311374549144) (lf 119311374549144)) (node (lf 3383707) (lf 7305793436785970806798) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 117656670437462) (lf 2617548835) (lf 2617548835)) (node (lf 11953940561512800755716) (lf 9298185928430976794668) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 13282128667113555558440) (lf 1022413882503069718) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3326265) (lf 1044938477710147606) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 846777895350632474) (lf 1204357)) (node (lf 1026915284114751620) (lf 1135032459349426276) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023044291) (lf 9371783754641110941742) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941731) (lf 124807724400708) (lf 1941731) (lf 1941731))) (node (node (lf 11476770955) (lf 3408249) (lf 140750777221190) (lf 11476770955)) (node (lf 103915460059277) (lf 139646432870428) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 1144039658134208564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153052362330144944) (lf 1022425980218163268) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 14161191059) (lf 837756401035460638) (lf 936853188714823742) (lf 14161191059)) (node (lf 1532083) (lf 9371720695450234617886) (lf 1532083) (lf 1532083)) (node (lf 16443482309) (lf 126451891093568) (lf 16443482309) (lf 16443482309)) (node (lf 2072701) (lf 122058408296460) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 102263507386426) (lf 15944730714125) (lf 15944730714125)) (node (lf 16912982202) (lf 8412499018511429255212) (lf 16912982202) (lf 16912982202)) (node (lf 193520556769360) (lf 1022398488668962828) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277077) (lf 122056529313812) (lf 3277077) (lf 3277077)))) (node (node (node (lf 303109) (lf 3408215) (lf 828752502127525924) (lf 303109)) (node (lf 2751782949) (lf 783713199668314140) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 963865985822670894) (lf 7047094345) (lf 7047094345)) (node (lf 7315693613) (lf 1022435873675477028) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 846773497975144484) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 126450682822684) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967695) (lf 918836585008037946) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023669) (lf 140752723837016) (lf 2023669) (lf 2023669))) (node (node (lf 10256524826167014998022) (lf 1134993976442454046) (lf 17181687996) (lf 10256524826167014998022)) (node (lf 16577454265) (lf 837756396404949022) (lf 16577454265) (lf 16577454265)) (node (lf 119311441748119) (lf 1144026463994642508) (lf 119311441748119) (lf 119311441748119)) (node (lf 9335178535360133824700) (lf 6124994650483552600078) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88521357582479) (lf 1135009369000722439) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325087) (lf 837764096744439852) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132901) (lf 1044959917515800588) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195173) (lf 140750106034196) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335879) (lf 3375457) (lf 140749300826160) (lf 335879)) (node (lf 15637749925) (lf 94562295316508) (lf 15637749925) (lf 15637749925)) (node (lf 614467) (lf 102261024309300) (lf 614467) (lf 614467)) (node (lf 7449927759) (lf 855780692867924016) (lf 7449927759) (lf 7449927759))) (node (node (lf 113811198828687) (lf 8925904924) (lf 8560118003799113007142) (lf 113811198828687)) (node (lf 131403519221927) (lf 117654187327516) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750412361) (lf 1026922976333529146) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389599349) (lf 6789077436038792790028) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972893719) (lf 95666437521454) (lf 17181688028) (lf 5972893719)) (node (lf 1515577) (lf 86869472182302) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1035941172046774350) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9408965512754617893054) (lf 1044923084010487822) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191075032088930599054) (lf 112159112298572) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1597507) (lf 963864884700430380) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 124805308383252) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457327) (lf 120957017702422) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384581) (lf 3260777) (lf 14899708064) (lf 1384581)) (node (lf 12550791339) (lf 95663954444316) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849541) (lf 112158239719476) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040927441) (lf 124807724630084) (lf 16040927441) (lf 16040927441))) (node (node (lf 14026940559) (lf 126452763508764) (lf 140752387964976) (lf 14026940559)) (node (lf 35737416622097) (lf 1135033558256893980) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728707) (lf 963883575726948416) (lf 1728707) (lf 1728707)) (node (lf 17114783975) (lf 1044923083876270092) (lf 17114783975) (lf 17114783975))) (node (node (lf 32437673631771) (lf 1144009971790233646) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559979) (lf 1035914782559698974) (lf 105016045559979) (lf 105016045559979)) (node (lf 190221015138330) (lf 126451891093600) (lf 190221015138330) (lf 190221015138330)) (node (lf 3260681) (lf 1153030365788028942) (lf 3260681) (lf 3260681))) (node (node (lf 11476983971) (lf 117656670634070) (lf 11476983971) (lf 11476983971)) (node (lf 13758963909) (lf 1144008871808794668) (lf 13758963909) (lf 13758963909)) (node (lf 15638257833) (lf 1022431474689376278) (lf 15638257833) (lf 15638257833)) (node (lf 3473723) (lf 792721505682587674) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 936852086921494554) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1144039658738401380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 1035923578652459054) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958115) (lf 15235514528) (lf 1958115) (lf 1958115))) (node (node (lf 13624270987) (lf 3506553) (lf 140751448309840) (lf 13624270987)) (node (lf 103915728511117) (lf 963872580610506780) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523106831) (lf 139646433427508) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153051262549885104) (lf 1044959921273897028) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 12013756563) (lf 918821194328277022) (lf 972885284268736580) (lf 12013756563)) (node (lf 12550824083) (lf 783713203023888414) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269854691524) (lf 139646433427520) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 25502392428) (lf 990900779068473356) (lf 25502392428) (lf 25502392428))) (node (node (lf 156132597465100) (lf 927843786745823290) (lf 156132597465100) (lf 156132597465100)) (node (lf 1564735) (lf 927836086473228332) (lf 1564735) (lf 1564735)) (node (lf 811075) (lf 1022407284762116108) (lf 811075) (lf 811075)) (node (lf 3211543) (lf 990882087907393556) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1351813) (lf 3178841) (lf 120957286219812) (lf 1351813)) (node (lf 3288670245) (lf 918821190502694940) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 1035923578652721198) (lf 14564270279) (lf 14564270279)) (node (lf 1941733) (lf 1022413883576811558) (lf 1941733) (lf 1941733))) (node (node (lf 43433863553039) (lf 3539327) (lf 846777896021721124) (lf 43433863553039)) (node (lf 34637904994319) (lf 963882476215304220) (lf 34637904994319) (lf 34637904994319)) (node (lf 131406606491847) (lf 9371864826031473524794) (lf 131406606491847) (lf 131406606491847)) (node (lf 2056439) (lf 17181687907) (lf 2056439) (lf 2056439))) (node (node (lf 10256777031044682629126) (lf 783720902088310828) (lf 140752253861950) (lf 10256777031044682629126)) (node (lf 12819259559) (lf 837756398552432670) (lf 12819259559) (lf 12819259559)) (node (lf 119311441649815) (lf 1144026463994839116) (lf 119311441649815) (lf 119311441649815)) (node (lf 210015244697662) (lf 720660612304289806) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 122606352326799) (lf 117653516058629) (lf 122606352326799) (lf 122606352326799)) (node (lf 140200551866527) (lf 1026915279751872556) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074085041039229092) (lf 1022401787338113038) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326245) (lf 990906277163565076) (lf 3326245) (lf 3326245)))) (node (node (node (lf 335889) (lf 3490145) (lf 936849888300892216) (lf 335889)) (node (lf 1400875) (lf 94564442800156) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1144016568389681204) (lf 13758980235) (lf 13758980235)) (node (lf 7449731119) (lf 1022435874480783408) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842271574581174406) (lf 8926003228) (lf 855787295105073200) (lf 7600842271574581174406)) (node (lf 105015105904783) (lf 1135024762163740700) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396576851988690042896) (lf 1144016568389992506) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566517) (lf 846761401736445964) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893333) (lf 918829990421299246) (lf 10268893333) (lf 10268893333)) (node (lf 66524816023577) (lf 918821191845249054) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332287348761) (lf 1026938369496318038) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195139) (lf 7010555459613533536270) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140077751713934) (lf 1135019265209892940) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13624729795) (lf 9371909854331165917228) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 1130511268542185492) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375413) (lf 1153011674626949142) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646737) (lf 3457387) (lf 936853186835775550) (lf 1646737)) (node (lf 1417261) (lf 1135002771930857500) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 113257751363636) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040730801) (lf 124809066807384) (lf 16040730801) (lf 16040730801))) (node (node (lf 11879587985) (lf 8053293063) (lf 122058408656952) (lf 11879587985)) (node (lf 11215908654132547092496) (lf 1144052852273938460) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14832836819) (lf 1144027563506122816) (lf 14832836819) (lf 14832836819)) (node (lf 2023655) (lf 990882087370522636) (lf 2023655) (lf 2023655))) (node (node (lf 3959660571) (lf 113258623778868) (lf 3959660571) (lf 3959660571)) (node (lf 103916399583387) (lf 8486529181489698734110) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202699579599) (lf 139646433427552) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195149) (lf 720658413683654676) (lf 3195149) (lf 3195149))) (node (node (lf 29140078338083) (lf 125353386082400) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412634141899923931268) (lf 963865983540690990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909421) (lf 124805308432410) (lf 909421) (lf 909421)) (node (lf 3375425) (lf 882793498230161434) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155659) (lf 3522881) (lf 122056529362970) (lf 155659)) (node (lf 88255274378863047984037892) (lf 138547525812320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 7600896323561772761134) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 124805711134758) (lf 909387) (lf 909387))) (node (node (lf 1138699) (lf 3359091) (lf 140750240350270) (lf 1138699)) (node (lf 11068532857727317475340) (lf 113254932578332) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793800333) (lf 1135024762163740724) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248919729) (lf 127558584074344) (lf 17248919729) (lf 17248919729))) (node (node (lf 1543675923) (lf 139647037456412) (lf 1153030368606601272) (lf 1543675923)) (node (lf 11879702673) (lf 7600833264370896437278) (lf 11879702673) (lf 11879702673)) (node (lf 14161584277) (lf 1135024762163740736) (lf 14161584277) (lf 14161584277)) (node (lf 13872496543863466164280) (lf 846777894411108364) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 102815008776331) (lf 125351036878855) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150620029082) (lf 1134993975838441502) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122609909481630) (lf 9372081021903331885156) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244303) (lf 846761402273316884) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3457359) (lf 140750106083354) (lf 1335443)) (node (lf 15503532199) (lf 1144040758250029158) (lf 15503532199) (lf 15503532199)) (node (lf 5436416071) (lf 918829987938271278) (lf 5436416071) (lf 5436416071)) (node (lf 1859755) (lf 1022408385884373028) (lf 1859755) (lf 1859755))) (node (node (lf 42334217805837) (lf 3416479) (lf 127558114082920) (lf 42334217805837)) (node (lf 130303739076749) (lf 1135009369000722460) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300615) (lf 102261024358458) (lf 114912858300615) (lf 114912858300615)) (node (lf 974947) (lf 1044959921408114758) (lf 974947) (lf 974947))) (node (node (lf 83417800140907063963435012) (lf 963857190736281630) (lf 120960239239248) (lf 83417800140907063963435012)) (node (lf 11363716796102272647188) (lf 86865713987614) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1098999269854576788) (lf 963882476886474828) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 141304224653501) (lf 122060555780108) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 34636696838159) (lf 1035930177802911802) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823350956079) (lf 1135001672419278892) (lf 69823350956079) (lf 69823350956079)) (node (lf 1859747) (lf 124807187365900) (lf 1859747) (lf 1859747)) (node (lf 3277083) (lf 846777894947979284) (lf 3277083) (lf 3277083)))) (node (node (node (lf 581639) (lf 3359067) (lf 1044926383753330726) (lf 581639)) (node (lf 7046897705) (lf 1035914782559158300) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 1035923579860729902) (lf 14564335817) (lf 14564335817)) (node (lf 15906676941) (lf 1022431475763118118) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590043142) (lf 94566925828124) (lf 122058408493092) (lf 81605370723245044590043142)) (node (lf 91277957943850287122169870) (lf 963883575726948380) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8191291231262545068174) (lf 9298086856935755857978) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056403) (lf 990869992742436876) (lf 2056403) (lf 2056403))) (node (node (lf 118208171532435) (lf 927836090164428844) (lf 999917877820325958) (lf 118208171532435)) (node (lf 16577257623) (lf 9371783745845017919518) (lf 16577257623) (lf 16577257623)) (node (lf 122609976533143) (lf 963883578008715342) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358756543) (lf 828750301896310798) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 105014032031887) (lf 8053587973) (lf 105014032031887) (lf 105014032031887)) (node (lf 1144019321196232862) (lf 8486421102795223040044) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731273252903) (lf 1022424877082640398) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309863) (lf 738678309885607958) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605869320014184452) (lf 3457381) (lf 140749837697080) (lf 79791760605869320014184452)) (node (lf 3154468899) (lf 1144008871808172060) (lf 3154468899) (lf 3154468899)) (node (lf 44535388872717) (lf 125351036977204) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 124807187726392) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957263) (lf 117656670355484) (lf 1153025970023153712) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 138546787385372) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432081) (lf 1135009369001230394) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 828750301762093068) (lf 2023543) (lf 2023543))) (node (node (lf 12416393365) (lf 963865986829303854) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 9371873817837565493278) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987383320) (lf 1035945570093285462) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3482023) (lf 120958896685070) (lf 3482023) (lf 3482023))) (node (node (lf 88521290481808) (lf 1035941172919189582) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953832472922519257092) (lf 1144008871808598060) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500755017) (lf 124805308399638) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211577) (lf 1153022669743390742) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 548883) (lf 3293509) (lf 846773497304055834) (lf 548883)) (node (lf 774711505958748292) (lf 1035953267681312868) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127008023060679) (lf 8486340039101441851438) (lf 127008023060679) (lf 127008023060679)) (node (lf 614443) (lf 15235252384) (lf 614443) (lf 614443))) (node (node (lf 2885902347) (lf 3539315) (lf 1044942876427747396) (lf 2885902347)) (node (lf 97318390292621) (lf 126450682724380) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 138546787385396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638077617) (lf 1022424880303865918) (lf 15638077617) (lf 15638077617))) (node (node (lf 10134659219) (lf 783713205641134110) (lf 122060556140600) (lf 10134659219)) (node (lf 1466419) (lf 8486276979910565527582) (lf 1466419) (lf 1466419)) (node (lf 16443449541) (lf 138546787385408) (lf 16443449541) (lf 16443449541)) (node (lf 2072827) (lf 936852085981970444) (lf 2072827) (lf 2072827))) (node (node (lf 102265185853578) (lf 9060679732) (lf 102265185853578) (lf 102265185853578)) (node (lf 139100906021037) (lf 7600842279266732589100) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520556769360) (lf 1144052852273938552) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178773) (lf 882793497827508244) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3244369) (lf 1153040262198132762) (lf 1089541)) (node (lf 15503581351) (lf 139647037456504) (lf 15503581351) (lf 15503581351)) (node (lf 5973286981) (lf 927837188803641390) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 124807187562532) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 3539325) (lf 140753058922600) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 117653516058652) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967751) (lf 1144016568389730362) (lf 131405666967751) (lf 131405666967751)) (node (lf 811059) (lf 124809335472216) (lf 811059) (lf 811059))) (node (node (lf 10268876947) (lf 1035914784774340638) (lf 140751985410136) (lf 10268876947)) (node (lf 12416606359) (lf 86869472083998) (lf 12416606359) (lf 12416606359)) (node (lf 12618104419557713788950) (lf 9371909871923351961676) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9445872513900345131228) (lf 990873291411587086) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88521357615247) (lf 102262634921991) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705567) (lf 837764095133827116) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304280644) (lf 1022431474018287628) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522845) (lf 972880883537870868) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1630343) (lf 3490139) (lf 936845490254381104) (lf 1630343)) (node (lf 15637749927) (lf 783720896249823260) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 102258876825652) (lf 5302231115) (lf 5302231115)) (node (lf 15906480301) (lf 1022418282294476848) (lf 15906480301) (lf 15906480301))) (node (node (lf 96217938911371) (lf 95660598853639) (lf 8560081975002093977638) (lf 96217938911371)) (node (lf 97318524510351) (lf 113257751363612) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092016033906830) (lf 963872582892437562) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1728691) (lf 7010429357724455305228) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 94566926450732) (lf 122060556402776) (lf 1253401)) (node (lf 1107986675349635222) (lf 86867861569566) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076798002144061571222) (lf 113257751511118) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099734106302) (lf 936836692953399310) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122608365592727) (lf 139646903238720) (lf 122608365592727) (lf 122608365592727)) (node (lf 175926223028280) (lf 8412643133699505373228) (lf 175926223028280) (lf 175926223028280)) (node (lf 131407277777095) (lf 1044959917650018318) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440941) (lf 103364831658006) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646727) (lf 3506535) (lf 114361827065936) (lf 1646727)) (node (lf 12550774955) (lf 918829986595848220) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082885) (lf 139646432968756) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718383) (lf 124807321976894) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956877) (lf 125353251864604) (lf 1153040263674527792) (lf 9731956877)) (node (lf 1450033) (lf 1135032458745249820) (lf 1450033) (lf 1450033)) (node (lf 680003) (lf 112156629106752) (lf 680003) (lf 680003)) (node (lf 8523800679) (lf 936836692819181580) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139161) (lf 95666438078510) (lf 14564139161) (lf 14564139161)) (node (lf 1414162721943142426) (lf 963857189729648670) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 23220338762) (lf 125352379449440) (lf 23220338762) (lf 23220338762)) (node (lf 3178761) (lf 8560172033800502018062) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 1026938371710943318) (lf 11208532131) (lf 11208532131)) (node (lf 13758931139) (lf 9371972904725949218860) (lf 13758931139) (lf 13758931139)) (node (lf 108807751456828358694338600) (lf 103364160151574) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359035) (lf 140750106050582) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 990893083426488346) (lf 1335429)) (node (lf 1026915284316102788) (lf 1144039658134208517) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127008023109831) (lf 927837185984954414) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056429) (lf 124807858618438) (lf 2056429) (lf 2056429))) (node (node (lf 13624254603) (lf 3424633) (lf 972891879459455056) (lf 13624254603)) (node (lf 103915728511141) (lf 102258876825628) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 126451891093556) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071986469257216176) (lf 1022431477776384068) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10403111059) (lf 837756401169678366) (lf 120959031279678) (lf 10403111059)) (node (lf 1466531) (lf 6862972508620426952734) (lf 1466531) (lf 1466531)) (node (lf 14832672917) (lf 1135033558256894016) (lf 14832672917) (lf 14832672917)) (node (lf 208915598835820) (lf 1044938477039058956) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 156132597514260) (lf 918836583665713157) (lf 156132597514260) (lf 156132597514260)) (node (lf 138551150198956) (lf 783720901215895596) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859683) (lf 1022399588180606988) (lf 1859683) (lf 1859683)) (node (lf 3293461) (lf 140748226986004) (lf 3293461) (lf 3293461)))) (node (node (node (lf 565253) (lf 3424599) (lf 103365100175396) (lf 565253)) (node (lf 3288670247) (lf 86864908501020) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 9298122879135705120814) (lf 7047159881) (lf 7047159881)) (node (lf 8389501005) (lf 124809469263908) (lf 8389501005) (lf 8389501005))) (node (node (lf 918828891447050372) (lf 3441023) (lf 7010555471708161441828) (lf 918828891447050372)) (node (lf 1433647) (lf 8053587996) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 8486421110491804434490) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007267) (lf 15235530972) (lf 2007267) (lf 2007267))) (node (node (lf 84023517438318590189256710) (lf 1134993976576671774) (lf 140753059151976) (lf 84023517438318590189256710)) (node (lf 12416508055) (lf 7527109338470707314718) (lf 12416508055) (lf 12416508055)) (node (lf 122610110881991) (lf 1035940072535146572) (lf 122610110881991) (lf 122610110881991)) (node (lf 2089087) (lf 846759202847375374) (lf 2089087) (lf 2089087))) (node (node (lf 105014166282391) (lf 1144016568860000314) (lf 105014166282391) (lf 105014166282391)) (node (lf 17114325179) (lf 9297996777246626889772) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644005) (lf 140752723214348) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227941) (lf 990896381558767636) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598023) (lf 3408225) (lf 103366442352696) (lf 598023)) (node (lf 12416589993) (lf 918828887084204060) (lf 12416589993) (lf 12416589993)) (node (lf 614411) (lf 1035930175722176564) (lf 614411) (lf 614411)) (node (lf 7449927727) (lf 1022424879364341808) (lf 7449927727) (lf 7449927727))) (node (node (lf 6420178585566483398790) (lf 3489890311) (lf 140750106181670) (lf 6420178585566483398790)) (node (lf 105015240155279) (lf 1026938369496236060) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412305) (lf 1035930175722487866) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121131109) (lf 990874390789013516) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410069) (lf 95666571739182) (lf 3825410069) (lf 3825410069)) (node (lf 35737953542185) (lf 1134993975837982750) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777753) (lf 1135020364117508174) (lf 1777753) (lf 1777753)) (node (lf 17249067261) (lf 140748226936846) (lf 17249067261) (lf 17249067261))) (node (node (lf 8191210140627843104918) (lf 1026932874152804428) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4765294659) (lf 8412679162496524402732) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 103364025933844) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178801) (lf 122056529330198) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1646725) (lf 3342697) (lf 127555966599272) (lf 1646725)) (node (lf 11745452171) (lf 1026916379263352860) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 1144026463994478644) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040927409) (lf 108864268427334) (lf 16040927409) (lf 16040927409))) (node (node (lf 10805715085) (lf 126452897726492) (lf 1153049059767681072) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 1144040757645852700) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728659) (lf 113256140750912) (lf 1728659) (lf 1728659)) (node (lf 17114783959) (lf 140748226920460) (lf 17114783959) (lf 17114783959))) (node (node (lf 2080612379) (lf 102263507337268) (lf 2080612379) (lf 2080612379)) (node (lf 105016045559963) (lf 86869472444446) (lf 105016045559963) (lf 105016045559963)) (node (lf 190221015138330) (lf 1135033558256894048) (lf 190221015138330) (lf 190221015138330)) (node (lf 3293449) (lf 1153040261392826382) (lf 3293449) (lf 3293449))) (node (node (lf 12013854883) (lf 1135024762768031830) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 9372080991117006307372) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241481) (lf 124809334931478) (lf 15638241481) (lf 15638241481)) (node (lf 3506491) (lf 828750302701617178) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3440973) (lf 972880883940524058) (lf 1597575)) (node (lf 10847144904496058220550) (lf 126452763656294) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466157489772093574) (lf 95665565204526) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056431) (lf 15235530912) (lf 2056431) (lf 2056431))) (node (node (lf 11476885643) (lf 3187075) (lf 120960775880792) (lf 11476885643)) (node (lf 130304812916909) (lf 102261024309276) (lf 130304812916909) (lf 130304812916909)) (node (lf 12322920481182758551622) (lf 1144052852273938484) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 974965) (lf 140752723673156) (lf 974965) (lf 974965))) (node (node (lf 14161240211) (lf 918821194462494750) (lf 1044942878306795588) (lf 14161240211)) (node (lf 31339638464533) (lf 8486285987109820284958) (lf 31339638464533) (lf 31339638464533)) (node (lf 990910679371776148) (lf 1144052852273938496) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 208915598835820) (lf 990906276626694156) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1302559) (lf 963872580610506759) (lf 1302559) (lf 1302559)) (node (lf 35738356244527) (lf 963864884029063212) (lf 35738356244527) (lf 35738356244527)) (node (lf 811043) (lf 1022408384273760268) (lf 811043) (lf 811043)) (node (lf 3227927) (lf 846767999343181844) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1613957) (lf 3211609) (lf 1044925284241702948) (lf 1613957)) (node (lf 3825541157) (lf 927828389891653660) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 95665565466670) (lf 15638012103) (lf 15638012103)) (node (lf 2072813) (lf 1022418281623388198) (lf 2072813) (lf 2072813))) (node (node (lf 43433863667727) (lf 86863432089605) (lf 8560118002699601379364) (lf 43433863667727)) (node (lf 61027123601455) (lf 112156629106716) (lf 61027123601455) (lf 61027123601455)) (node (lf 122609439662223) (lf 7896134307331279798330) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023651) (lf 17181728990) (lf 2023651) (lf 2023651))) (node (node (lf 10671562903) (lf 94566925893676) (lf 140752388079678) (lf 10671562903)) (node (lf 12819259543) (lf 8412553054010376405022) (lf 12819259543) (lf 12819259543)) (node (lf 122609976631495) (lf 9372081008709192351820) (lf 122609976631495) (lf 122609976631495)) (node (lf 210015244632126) (lf 846761401870663694) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 122608365609119) (lf 117656670355520) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819226783) (lf 94566053576748) (lf 12819226783) (lf 12819226783)) (node (lf 8707908163813707907236) (lf 124805308334094) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162407) (lf 140752387735572) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598033) (lf 3514795) (lf 972878685319921720) (lf 598033)) (node (lf 3154485291) (lf 1026915279751708700) (lf 3154485291) (lf 3154485291)) (node (lf 13893198019) (lf 112155286831156) (lf 13893198019) (lf 13893198019)) (node (lf 1958119) (lf 124809469362224) (lf 1958119) (lf 1958119))) (node (node (lf 7600842271574514024582) (lf 9060220956) (lf 936852088397889584) (lf 7600842271574514024582)) (node (lf 105015105872015) (lf 1144031961552699420) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396644407632502259728) (lf 9371972912422530613306) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7852564533) (lf 999883789067042828) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780631) (lf 927837189676056622) (lf 10805780631) (lf 10805780631)) (node (lf 11511056563710483300376) (lf 9298077834343338311710) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 66526963769417) (lf 1035945568885276758) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260675) (lf 1153018271159943182) (lf 3260675) (lf 3260675))) (node (node (lf 88521290481808) (lf 1144026464464650316) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161600707) (lf 1026915279752134700) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 1022425976996937748) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391797) (lf 1153012774138593302) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1384601) (lf 3506539) (lf 972881983854805054) (lf 1384601)) (node (lf 26941055082509) (lf 1144009971319816220) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960662733) (lf 1144027563506122804) (lf 130306960662733) (lf 130306960662733)) (node (lf 17248919785) (lf 14765490275) (lf 17248919785) (lf 17248919785))) (node (node (lf 14027071633) (lf 9060679708) (lf 1044938479991849016) (lf 14027071633)) (node (lf 97318524526761) (lf 6420241643651337650206) (lf 97318524526761) (lf 97318524526761)) (node (lf 14564352197) (lf 117654187327552) (lf 14564352197) (lf 14564352197)) (node (lf 2023639) (lf 846767998806310924) (lf 2023639) (lf 2023639))) (node (node (lf 3959676955) (lf 117656670355508) (lf 3959676955) (lf 3959676955)) (node (lf 105015911276699) (lf 9371972897029367824414) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976598687) (lf 1144052852273938528) (lf 122609976598687) (lf 122609976598687)) (node (lf 3244301) (lf 6789077440436839301140) (lf 3244301) (lf 3244301))) (node (node (lf 55528357437477) (lf 126452763508832) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 95663954493486) (lf 1630279) (lf 1630279)) (node (lf 893027) (lf 103364428587034) (lf 893027) (lf 893027)) (node (lf 3408193) (lf 891800697484918810) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p39956 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31ac2d186cd248e325c45a86ef0eca1f544248c01250e15ca907c659043218ac91a81f7241e1ce445888b50eda1d94451884924c2326c93c871aa4c3114c389857302e60e341c5838f18d62a449398ba4a46b498c63a92811936114c93086590ae615bc8d486ad116a1d9443d9235174a18ec9448610a46b05cc371862b0c4a1864389898f13160e3c91a8389250a49aa944c62b04be300418a928782e61c4c1c6928587724a0e9258b2ea50318dc93e52618cb24982931c62b0cb208644c7898b24e2498c5d2928124c321243b288b524c14a0618e862b08a61c4c92f838d18d62a44939c4530cb215cc2b781770d522cbc3ea9272a4ff18e493e5263863a114c32c871324ce49843b688b511461d94424926324be0e2a93ed2790e2e49ee451876d108e22c48d4527988a6196434f86a30e7249de8df856ea4eb229c424527387723002938c45d08b600b2937c5730e7246fe8df8848a4db00a40c5526b8e2608c437e831507161b441f0c0a107c2047c0165269871e1934156526791624982932c31d0059498e1c79229193549869238c6aa4bf05cc2b9486b90d622da92ec6a90e71496e2d285a7005949663899257862a0e32923c7390e7e1bbc1d39247192d49563788738a4a722ac928c8851041493e2798550a49b193c8f4524b82ee2a42924c8b50eca2124458876d11461c5c351856ea48f08bc60052398b421b8432285bca46f035413a83b905d148ae2d0864923d1489637f814b06990b261648661193a489491b8c6aa44b184c30e82c9049e09249158c9b247218c49128c92a477485445852398c261874164824f049248ac64d92390cc2327491d8651248b1cec921c8b124831db491fc8a30e3148e636986db0b7a324a917c6cf0aa948ae91586130c460b2491c8ba5246a3164548923b044a3004328922ea47b19c463e5239859248e43308c9d24771bbc1138c96a47348e49155237874e48da91cc2c90ca2086463587d5246f089460047d584be1f5291ac38f23e921ae44c886aa46709a416242c98592199460042c9859248ae3308c9ca2e345c430852278806173290ec17f200d20e6436888510710b26164866318f9483e3779226859348740fb81ef0ca2086432f8c970dde0b245d2825f18d61f561d382f30e821d9e90782c48c3f1844426888510f90b2632f8c970dde1944311861f0c2648ac15682ef18d60e9c3a082c9117202fc3b38b2f0faa0b141348c5924630ed41c2522b8dde114c9158a90a45f09a41d6922d82fa46ce8d98740a4571ce445888b50eda1d9445188492452326c1c78c59236b05f48da52298ade1a8c38d5227845a325a912c6e50b794876332921ca44715bc2359221908e22cc40e521f82de0d9290ec98f0cbe08c290dc57124331c7490bc847242b22cc4515213874e31aa164c741241e0b22908c8850fa9483e3ea8885117148361e4835e8eeb220c3ba520b86321b4408d834ca4130f6420d5207807a09240f78212a40b03f40f440b180720a740584115822a044c36852038dfe0532900c665017202c4320809704ee18b28ffc03b063204c20f2c6fd03c914ce29985390da147f62d185d70c5947ee0f7820ea3f312a427451f78b4216941fe51f58496092415651f39c2e109c70c51f1896e0f7420c51efa3d647b420f841d095a0f6424651ed887210ec24651eb896e456a8f4c71304de18b2823c16f0896479a81fc66908b218b2819d033208e08d481f50338476090481951e7809a093404251e58222059c098453f8a8a14fc36850af809e10fc04250aba1561d1c85751e3822204c28f0d1db0166193c15651df86ee06228eec0f703bd476e01c80b08f6b22843da51d982d6079a409c89f1025475e3f787f70eda1da4451884f23ab15c42b986a323a7180438f41a9875602fc0d451d186de473e3588574a39b09bc15982ad0716024c07c80b2a397112404245ff8bfe180c3598369111622643f951c9a312183c2364823904618443b4887ea38f155c2c851c58ce2133a8e1c8b30fdd47064598854a37f1d9445a51bd829607728ddc4d3089e11aa88ac4110059444e8898f0d08ce44528dcc4d30b2546de17983d08fe31fc43fb87650ed222d442787390c0e15ca8c4c63b231146d61d6865b04d21cfc8d9d19106d9460e2cc86df0c6a460a8d8c4f30296153a2ddc5a10b7546be3cf88910f0d46b637f86d0a3570bbc14251a98cb2114c39c86a90add469e0bb9178a34b098c1b64807917a0f443b5c76b100d468e0bf8370a3430c54368519fa2c221528cec60306d1466e2d083fb0b85466636e91978c721c628cac713062a0e128c9c73d0e7e1a7c2fe8718a2fb0dac352917ca31b05d48c6876d11461c6c34f86a50e7a0dac8c8c8b5231f229c3f8518d8fde22c48c5c36b0d561cf28c4c0a7050d461e1888368a30b0c5413a8384a307080c2d9518186b60f3a8bfc4d30b1d45f61b686030e3145ee42388490eda1d9445188b50e2e17f439c517988a215ca8bac73d116a1d9442484510c7645d4356856ea2ef0c541c351758cb6097c39d91738c2222d48b8c8a710f545be2ad86ed22db1b648b5c35b0e1145a60bf836ca2cf0bcc8b2c65b074e0f3439d91638ffa458645988b0a2bf1b8c39a515d814e06620f2c5a30cd608bc2ef41e383c601e40f2515b87ba10828acc6f90ea9455e2278403093d) (ReplayFast.packedGroup 6 0x19043b3525d81e603623b3c2c9193621ec60082750e2649743b385a10b461b346498c97071a1b6c318839d0e2d1d9e92e871310f6300413a87670ade1aa435182c91936263c4c5871b11461db445891a925c21cf463e8651073a18b41c6845f08c20c6c93252a58806172292ec1730592326c91ed2ab24b90b261648a908ecf1134229923d0c590b2643d8c0104ea065c389898f13161d9c1648b2f07720e241c28185030e0724366831b005a18fc332862d05da117c97d42c998d60ea43b3887b180209d433292a5174a0c0c96092ff10921d9445a873d05920ecc17252c18c7e4b1a952cc6b07521d9c43d8c01254a4b041d9911aa54b22d43b28849260e32323b3cc6b0ece2cbc1d4838f174a21ec6008c8d03c605dc95292c10766421a983c177254a4972982c63b014e46ea3b3c87b18020ee413a81970e260c541c68185030e07243328766a603095c1b247679316263c92d887b180209d438982ed04521d9c0168c7d0c7e117c31652a98ca2194c933d26705d9484e2a3835290f72a4463592a9165e05dc43d92130cb64c0464d838f174a0bcc403873ea60713842645301a5561cfa97ed2430e7d4a46222808490f74aa459792130cb61cfc45a876510f64a4464d487ba5fa484c32d873f116a1d9443d871322be18bc325864d0c8a31d45d28c9308a2097c2cc8610a5fb484c32d873f116a1d9442492a9165e4bf464d92ff8af231d48d38a90a5fb484c32d873f116a1d949548b2f2523492c94847758eea019a954cc6b2552196c42e52a9916a1d9442483b5062a1c4c954838d02e615c427692fd19094aa6458876d0ffa4bfc63583b52426196c13792fd174a321437892972552326a97fc3b52426196c94c817325fa321427686f10ae246fc3a052fd862a065c945857f25f71d9c63e47eb90a61faa97cd24b0ae14bde2ea85faa5eb1db43e552f38c821a4a978d2dd0e714bbe3328698a5db21f430852eb8cc21d32974c66505c94b9e37b874ca5cb1bc439e52e38eca2292970c85d18d54b7e18a9224a5bb22c445a876d0eca228c4249229a4524b6e300871ca5b305cc94c524988a218dc92452d784ea18b296ad2710c594b4e06a84caa5a30fec24652cf84de48c2966c4f30a9d4b2e35d86cf0a414b262ab8520a58f1c4c8af52479166211a42ed24710b949762b985710c0e4972948c849114a475242ec73f0e720e741d486f1165e4a446424197832e4a840cb885d03c64294962c72921594b0e03e808103c14b063ab8c9d18d60ea495d873d250a1cfc32d8c7d0de2325c60092bf990a4af620b81e4a577196439f485d90ba065c95cc1e321594ade330875290bb21740cb8b2f1522078c95ac177200d4ace05f8f52a56318e4179871d255f0f44956c8a5114e1ffa955c8b1116a1db43b288a31092475242ed2ab0e261d6433091588ed31da442e51858e264612955c377032e4a860f19074a53f078c8525295822e062a0cbcc8d252a1134310862b076a4aac94f8c9b0eb24a8494981730d6a1b045488573108e1db43d488551146065c2c8871d0246155c3188637192631d41fd8522a53f18ac3899257255a2a441c78ba50e5218ac310844d02e615cc8528847035e1db43d48199014e31d422c8c7d0eae327494f876705da3002956c62b24614aae94a83b518d618843898753193a18ac4c7898b227e0e9c6008315071a061485681af05da1d9c114928718f94aa61c791b717494a5694a929b84f6061c92c5295a52a4a6c92cc3b524b14a8638983bd24ad4a6e94a8713131e262c0b9818524b64a6c64e83bd0cc218b494987530c5e1b0c37b8385190a1c9c276921b19354a6e64681730e264a8464d92a925362e94321862d0cc6197c63e8c9708a649e4377917b0ae54aa638986510cb2196c3168c7d180248dc06a868909954a8638992a10ca24a9e31f862ca5432a440b992a118020ee4918837b071e2e9463592a5248e1ce4378928b19094a9645888b50eda1d943d48855109206640cb85910ae2029c091855709d631d42bc92a38dc61482950d231253f0ddc63583a722764a76394913ea4631c4c18a9230a52b1c4c311827518024a541c0837d22b2327463583a722314a6e31c871d252e228c354876d108e15c294ad29525331c4c18a83b5070d4a5694a8375193a09d46008c6b074e44fc3ac872922754a563118713252945de3899176a52f18e4937d26f0e714a561de915889eb13d427b802ca5271c4c1de8754a5230c54945528f8e260edc8ac528d8e260edc3aa528b8dfe052c1a94553829615362a986c10a994a26331862ca50f118422f802c8e2f1c5c91d92858dde194c39d45cd8b36173293fc5a30cd2105c37d85dea4e71164926526fa4761c72935c3bd165d49863ab874e85931c4c164926124cf08bc64b526387761d3a930c6e70dde32743ab923f87821d3a915c24f049216f2907c5a30b4e08c28fad1730e711f563b688790c211d9e38982c9131e483c3ea8767174a09bc915864323ea481c31682ad0b46169c18182308ecf1f5422986590e260b243b3927f193618fc31685a30d9a325c1c586ef02e649ba3b3c6590ecd48d63b4884e8fab196491a8ba50faa1d9e12e8275180231ac10c9247074e0bcc3b352358cb20b249159267071e324c3b68c9b0db618c491f47d588a6196438982c9043249fc64d863f0c5a)) (q (ReplayFast.packedGroup 6 0x483a8fbc03f23ed1d6e3ad8010a76303b482e53af81ae026c9d6c09d0c594eae20e85a507be1b429d4ced31efa06547e053a78da204849d053a58c4e09ec13c86d1274713e427d802ca743189c31280a324b54c5e98b834aa73f00a40108462a73b194c2e5539b81ea12ac9cb44a7894e4e661ee841aa72f027406c53958092013417353938c6a080c1415391862a0ed4945538f809e15329c6c5a70c4e084c157538b889e134c25153898616489a9c3c4f30a454e160b681e8a707198c9c0c45909954dfe79e8ec5032a3caa9bed0051faa06847a8537b803600740c552f58cc6138434c52278cc6138c34c48a5a44e22923f7d2f50fdd4de636d86310e314dde13782ae9f0f3e3c7c3537587521c5a9b9c3a322354dc619182830fc71f8c3e8c8850fa14dbe8648fb5063e44029b6cdd51b364dae0ca8dfc9ccf01cc03881e69bb33764717831f1ccd4da68b183cea6cf09a48c353659f2e065477b5363851a18b29b0c07326bf01c40f4535d9f2e3bdc0ca9008a43713b42b852158e32485490d535ba4fa257a413c885104d4d661d383a312b13ff638c88a3116322cc45887388e8322cc45887409f1f3ba40ca8ff89ddb00ec01c803f1f1e3bb40ca8ffca48349043f75357915e1dac1e6534d84064d329aac31106454d4e191886790ce22143f15351807200f4181826b055d4d3e01e9040a69b1b7c2cc863505e6097c2d887cf8506219444c87cea66f0bcc99b534b8c461a629a4c2351c954c7698e8066a68f199413a83b305d94d16038807506194d0e330874ea68300e401e86950c460aba99fc65f0bb94cf62c092eaa67700f401f903520cb41942d5905a879709a418883cb06d24ce68e187fca66f097c1625335862a0d2a999c58b21594cc645888b310aa164a997c88510cd4cb6388871305ae0f1a995c04101860ec406253298ca617223b9c8910ee6019a963d2c700cd4c9e58c83ad16694c961ff84c8a613019c9848204a647219444c88a8a643058404242d185a208c298fc83d0f37227c3cd531182d64c42444c8a711121aca41fc83f0f2322843c8531d8efa1dc2626c107026d308662683ad07463082626cc4d073e347a98dc04b009a0d4a98cc6df1117226444586b28fbf229c3ef4841912221023c1c89f0f0520e6379852d10721722416c82d0efb22843be5317839e0d3a98ac14b069d4c4e0b6931181fa0212987c39d06954c36025804d069d1fe61b487f9101222f43a0530b81fe02124fec9fb13fa0212984c7b50ee14c1e0b592ff81fe07a297dc71307294b1e9638772a5f303f4970c16b03d14b1e448882ea5830c2c04252a993860e9c4b5528380920bb23dbc8910f6d49ae50c8a1d0109499e07a8084909f05bc042418f8de213b42b8884f10be1fdc45d836d0c121d020c6c18f00420632931c3032497199417451d186da211c2bb452786a60d2c08b81610299147e28f86b90a4d47061ef83d90a393ae631c871c99270c7418d927090f31c443379262908f1fe440488508ecb1c4437a86670e9d18be2c98617a382211a0cbcc930c2e31643b28c9d032e18bc38e88a31166211c43c8b2f1d72114c63e857d190a13b497c50c581fa079a75cd24b0ae520de44c88368c2f185c649c63f193520a642f882890fb0404042486d82fa47423b6c8090ff1185e30b864317491d2e442886c8c2f185c45988a31d71185e3f782630e96185c309876d165e45a4935839d193a1be43a7476d908e1db464e90c510f316042c18c8518fa2176229887a8edb098c30d885d073a0eb4600876d0cb24aa406a8c7c8edb21e41ce876d0c5e186c30984512502184463e859b01aa499a42ec2630fde0da435588b10e791d2e317861b0c261d2c64e876518b2190434386430c7e18f463a8ba51936324c22882632502166475c8c7d1156228c44288b310fa1fbc45886110cb6194c6008c9710ba49ac59780d505d20e7439e526b875e45a290dc8b10fde473e39d90e38d560da286fd1c31145431630b861321891d2e3a58c8ca18b0f0c8ac4e03874205fc701836b0c1e473a3a5c74b0ed93ae6317871c90f713b42b7482182fe15ca3a5c75719361d2c62c862f0c36184c63586850d0e190c31e871d174a0e4c45588a304c6221445988210fde380c5978eb905e630041e282e905ca03549038c7d10f646ec13f90c49d73437c2698c7d0b06438a701c3a122d11d2e30d8e0318fa114c30c874b1936065c3178eb9243215ca75cc6190c361d2c64d862f0e3a228c45988470ade13b464285812505380e0cb8583165e492c30d81970afa321427686190e96326c317921a8e972a440cb8765193a18fc75c8e030e961c4c92b8e25258d495e0d981e29c071c4c3a387450e5218b436683848e971d9464e81970e261d2c3a3872907111d2e3b28c9d0e261d2c31686bf1c061d3c0bb926a8e971d9464e81970e261d2c92b4eb98c7e1d9464e871325823ae4963c6610c594b063b2875719394afe0f18e24a44f229c42b487b89a61db63208c748ecf166c91347658eda31f432c876710921d9445a92e08edb1db4635485d8de24afa3b6c76710921d9445a88470eda228c1648c9b10f6300413a885d23260e741d48b2f01aa4aa23b3c19718d61d9c97086070cb231f42b786a909da1cf464283a90afe2cba3b3c76718ea0b249248c9aa4cb1bbc32987388ecf) (q (ReplayFast.packedGroup 6 0x182c2b7546d812200b20c7c17d031d51ae36e871ea8d345ec91e5467a5561cf2882c65d2209519613d8388a8c705fc1b8860f1041518636e871a858f02fc32e82c68ef31de4451545f8ee61e1aa2ec0bf0cba4e2aa2dc8470ae5516636a93d28947114c05f865d0945515e8eb836aa8ab03dc248545388b2161aa28c07b00fe0782a27c07d07f9513603e81e6a897148428f86e507f951263078576a88f13cc2905445a42e15ca44ec7691139510e0ba836aa8830ddc0c642a5854a18b2a1fc6710c5950f643287f2a8771cf4a1cd19f0b2146361d7918ca86f09bc1c25435914a1642963d2c709b950ce1ad8324a8630ea439e542fa46a22ec39e542d8dd21b54a0e542b8ab650a630b939ca84f026c06f542584f209ec27a5423812a476aa10c4170989507e37a86670e9950768bd856f0c02181c7fe541b85b618b2a0cc55b0b21505e44a889324ea50568b0856f0c0e1ce2a09c17722b9441e883852b1fcd50462ab8704a81f07cc107540d87b21062a05d3d309a64ebe9d788aca8130d6c05f8f64a7f34fe42ed54078cce1bd421e844b0bb55016279851ca80708f49ef5401915a1c7a9ffd2750add4ff61f387fb00cd4fee36b85aea7f321942f08704a12b428c84a852b1fb50fde32383f70b754fde13a82ec90ff48d443f53d98c8a4f629fac09901ad4fce9718894a7e300a420d53ef82de15b2437c6d70bc61c1a434c865109520ee22984ed10d221bc93a8829107615dc25281a10a614fb629693eb906e212a9f4c16702614f9e13a8384a7cb4f1c2b953e38132037a9e7c647279d4f8608a8130a7bf1dc43ed82faa7ab05dc9ea53dd8eba1e129edc1390f361d8a9ecc6e10b754b4632392d0a7af026406c53d58ae2185e30b8590a7a718dc38f53d18c8e1b949e7c3fb0b754f3690b871a912f134c44b53cb8daa4f2631b939d278f485c38f53c5a1be0db29e1c0f501b94f06413884ca77f192c39853bd8cda4b9a9ddc64b0af21cba9dcc0ff03c14ede42b92750ae14ebe3b4858ea73b13b49c6c4510add4cf61288216a653114c2b753118ee21f6c17e52ed81e20212952c55b0e0949861348370a47f20dc296520d81e60372882c25f10ed131e31084c6a1a7434c2e39104a4030f6420e51fba46a15ba8fcc5e30e0947be0e5818aa39b1c4c8e651e180924eba8abc5a1271920e62cd883890db11444364527a636149a626c039240122ce01e91fa914f00e48f048a18de64a9244fc2432419226602791ee912f19548ab489188e247e2447c59b27392236388923e910f010c62648858b364ca2441c71126790b4602682d09103095c98848758e224982431c09323bd16be2cc85ae824f00cc09345c98b361722103c035040d082601a8208840b00d410243e9806e0fa21f3c03707cd0fae01b83ea815b00c405640a9806202a2055c031015504e60218138826f010c09b413d808604f209dc043027504d60218134825700cc09540c180820302062c0410189030e02080c28193010406440c78082031a10ec0450439087e022821e8437011410d4223808a088a096c03302590fb601b83ec844301141104129806604a2203c047080d10260238408880b011c202440b808e102a2e5c59b0b951f3645387cc8f57229c3d5485f914e218a3bcc8b30ef120ce45988328f6322cc3d8475f91061d7a3e2c8830f891ee644187b88f03220c3c04831910621d23c4c8830f11205e44188309013220c40b47c391221f0a3cfc8910f3d1e4e44887928fcb20243f247d390121f4a3d7c8090f5d20ee42f883a8f5b217c3d64877910a4bb2432c899112d1f8644c87e09023226443247fb8ff62042429c7fb10ed21163fd884490371fec40d47db90a61f6a3e3c8530f8d1eee42987ba8ebb22843ae480d914220323adc89f0eb51efe44f87be8d67223c359487f911a1aca3bcc8870d65184644086108eef21fc30840678ef2019a3b8c77700cd1dbe3b880668ec71dbc03340118ec600423afc75f00211d863b080108ebb1d7400851b3875a196c0be826923654ed61d7817f06d61ac41b6860f0d56182439d8849916a229c42485768b6316642d845b38b3216ca9ccc04f2731129e02784a6a72f01249cb53898c864e229a1c71126854976024925ca67f168c99f538389c24e0a97ac64125e9498e1359262a56f1c4495b52eb8e224baa973c71125cd480e0259202816303e4058515f8e1e457a915c5a1245548260279208a4d309bc93452378ce248da9d9c65924a947ae02791eaa3e3013c8f851e5807647928f1c03b23c508c60268230883b013c20e4421809e108220dc04f083510660278418883f013c20f515b809e456a3a8c7110ea11d3e388874e8ea71c443a9474d8e221d323aac7110ea945663889158842300f4108438d8e260e32399c70f0e6502de01c80b6816700e405941f98b4e07e21f1c5a507c504c601d813081b7012406d40df8092037a2efc5a30bbd0536025814c81bb012406e40d78092035a06cc04901b102d601c80b4817300e405c45bd8b4216f22e0c5a10b8117762d185dc8bb7168c2ed420f807a083a10bc03d042d084e01e8212842b00f410a43fd807e0ff21c2c71307090e1e389838687131c4c1c4438b8e260e2a2dfc5a10b7d170e2d085c28e6b1c3c39a47318e1e1cc2397c70f0e5d4e6e024939aa6a3190c9a8520f809a) (ReplayFast.packedGroup 6 0x1ce48b5c8b710ca29b453a86f12b4629ec534855b22d5578e42a9418abc313b4aea55df94ea13b4303856f0d3b491c42a941914f51a6e34e86130d3522862cd88a0abbb067c29485870b1229d433684ed2b46576c53e8a7b2832215c93a92e323a615baaedc7572945576633094a2abaf057c0a655d58e3e485c99455d38cda160c94955d18dda156cae7c71f2b9b4fcc38255cb8df24682ae4c5c90e0a0ffc2ab854aab8f4fcc38455c5882e1bec2a555c3a4ca4ecc53c95c314e5127e227849eab87168ca7855c18c9656fe2bc915eab6f13cca78503f8b4640fa8d0c7132341466e372919aab4308c41a5559f94da568c53d86eb0bc64cc453454978eae1cc2998c63506b6080cacf48cfab461c222a9c57f0aa50fe68af875714fe1ba453695b70e7a1c841fc95a3116e2194adc870687f329fc53695b70dd2568c2f095bf07f217f4319873b14ee22dc45a85bd0fc249d40fd8a6906b6232e9c686b106450fe62f095b70dd209f453a933109a2136c26984d914e2198c34b830906161cf445c88b524ea0fe49ce8a7287f349442f088cf119a232c46884512b4215cc356949714f2178c2f4865314ee21dc2dd808f07ca0fe423680850152053c98e53318dd24cc439e55b7874629ac13795b6a6634cc453a55bf8af229baadec73b0c120da2addc35b26a956e61ad8a68ab6f0e748ca55b58be2197c34952e78cc24b9aad9c35b0622222444a8706ab63095410b55afa4324ca2ad6ca352b57078c0c6817f201156a63ab872ea6734ce41e655a784c60da2ad1d5a314f556962f093d0ab471b6453455a18ade15e42288a6eab3f16c442f8706ab3b13cc2b6485f90be2252acdc16d277156668cf8738ab2f0fec29255958586086aac9c31f0409046608d81190da1564604880ef23b602cca9380d72b1f1164338955a8f1b206c3c6558d8cd60b92abdd57b0ec5562e0b1853d02995626083812a892f184c3108490891f125c30c848eab0f122c23c862cab0b0c6c13c838aab0710941eb81292aae0f9aac0c7bb101d55fe2e3821caafb19242de557b8f361efc09a821b033e55e615b80d6aaef00c40758762aaeb186c31584928ceb1a0433a862caae7112cab8c5fb0b8618f42fd44cd90361e92263c4c7099955be33387548fb71dc43ed82f8aadb01fc2b6556b89fa1b42ab4c6f907861d42ab3c0790ad9559609a800d0435558e21f841ea70319b49c0556182da5554aafc07d03d11d4e33783c50ea5557630986210925556e3279488aab311ec29055578ff61e62aaac16d0ad9554e04081e8aaa3470caa7c7fd079d553607b9384a45f1bfc0a5922f2515552e37e866b045e1772241c473090618b21a8c23f006a010c0a9877486930d443618348aa930564083852b0271551e27f850f0da1551629b856caa6f04743685531820e04a2a95c1f3042541f62db8212a0f754c483f908120fa142483d507daa6e10b4a95907caa6f4214218953720f5550e19d832f0da155061a086d0aa6f54c4a9b907eaa7f13cc37f854eaa7b04240ca8128aa6310cc83e84372a6154ee04980b2aa731eec3cb55378a124202a9ac089018602aca99c77d0f0954c6a959084aa5f01e4274552d863200b2a95c68b210d54a6a848786aa4f024407780d8a39f45848e191ceaa4b1ffc3fe918f22c2473aa91c6cd0d7e0d3aa90d51f10ee1fd445c91ceaa3f1a9c35787f8aa3b46441b45115a74653f42a581472229546e1288212a9bb4a1ca6e551984a60842a8bc0fd23b154563c3879f026d4a4601f92909bbb00cc01b8ddcaa271bb42ad852caa231b5c37487071136224c99791610b5e17f439d47cd8f9a0f32a87c33506624cfaa86c16706c9542e04680c2aa131e7c09a5507846e0882a82c6fd0bbd540e0f6821eaa0301e41b254ffa7e61c6aa7ed3a30a9d53ee367854ea9f315e43ac520188724802a7bc299042144e616b80f30619443689c910d079243baa7ad3310e7d14c61ff8530a9e709bca7694b6a9e31c4c18a91aca9df09bc1c454ed8d760e2aa75c31303fa0c9aa62c315298953a691d871aa5db4bb417454e781ee02e2a72c0f101b9538e334822d0bbd53863c8879ca9bf0bbc05282b0a9bb19a431654db8126062aa6cc0990315535e32d873aa9ab06847a554d38fc20c923e6c7cd0ffd534618a834ca99f1da42c854cd84821dd2a65c6d50e35528618a83b72942528aa64c315076e0e1aa63c31106d553161d994c384ea0e32a60c45108d952ee3ba94baa97f491c3d454bd8dd21cf2a5dc8430ac952e69d28384a96f19341c78730a96b08bc1a9545782fe515aa59c3a9295120b641680aca96318dc38e54af822e0532a56c6a90c0e15ba958c3a5256152ae1d2825f058d52a645d88ad2325529e0bf83a122f9515e1d09456a94b078c0c69008a9471be41db874ea943188c1c6549f84d245a2a4ec64d0e61526e3749472a317214491a876d1176462aa4cc669292f1bec20b85daa92b080c36f85b0a3170ebc8c554938762524632d873ea003134c800488d8df219bc446548f862e08c28d1c3ab04d2468aa46c26b0561522e13582e8a91309ac316548782fe0dbaa42c2030645520e33783bb0ea95206229865d094951fe1bd86d0a8fb02fc7ab547ba10e0ddc804547988a22082a3bd1bf0ae551d6943862ca8e71c7ca38d23b0e7950863349420a8df)))) (q (q (ReplayFast.packedGroup 6 0xacc07c9647a70a383aa8dc5a10b4e546ab21c5a10c9a28b431385a7055a084c03d807f2c85591610982acac7b0204aaf51f78b4a168432686b7145a1cd4b1e96410106189c2d3821323ee0acab20c57907f947de516864d0d6e1cd4b1e964101f2121c8fb80812c8707a470756418c4e16842d382b1055a121c8fb8083042558fe36686bf069558f632686b7145a1b2c31385231c1e58c40b29205056158ee0e2818cac7303f4b1bc16503d158d60de82ecac67057ca91563182ca58be07b81e8ac5b12040594e27848208ec713562b886a10c474b530983da4c22b14c033006e376ab13c01b00d202ca6e0c04500823702730c09101b5392eb138e61046e392ab13c245047638f2afcc43d2bf1589643b87f506dd540603d9500ac4702040418364ac43057cb0fc1b703bd58760d881ad06994c7e09b931f0ac5586e0718774ac33478c0358f30a5ef057497b56178f060302b0ac5a10b46096c2fd808106c9584e2d085a71ee9584639486948fbb470c3ee560f8d961adc28e560d8b563852b05d2072a4537ce02380431be558260108130ac0f0584b02c6bf0d96168c2d285510a9e12b420d56039d823ad675a87031cd5580606684caabff1ca470e55fd8b42169c12a8212abf70c2c34c55f98b46169429b841cabe70aec3ed55f18efa02a21e5c39f079557be46a88d90109233646688d1010957b623d8f6b88820ff2516cf6b0e524afc3268f6b0e5228b47124f6b8c9a3dac70e530d8d7e1b349864f3180763cc27b5c1e3145b3dac9b08a2d03d201fc0af935f8d7e1b342d185a7069a0d3c1df8230a2af019c3fd83ec9ed73dac0b5935e9ef705bc042825704a60aba7bbc0fb09d13dd612982129ee3382c702831f1ba937e67528eb10a5637e27b5ca2d25c13d6e18186949eb34eec55f4f3b8d961adc2904f318222024c92d4dd383d205942904a2d80f603f407b9156942701ec0f4498d8e5238924c3c8510eda0daa4b8cd4f0fdb114c2b945d982fa531a2a4c75725d5150e370873486c719b42c1915880af10fc516405580863cec6e88dd3008a3d6c0238f750a8617644c385d512e201547bb8341044e551c2dd85c10c9222ca02ac9710b5201147ad83371eca011c7ba85430baa3dec2e2805300ae015438185ef10a61fb41a183631ed61d942a44971808a3d6c19b8f651ba2374c0238f750a8617644c381190baa3dec9038f5912e23ddc381898d2bda0c7c0988f3092e301147ad92071eb237446e980471eea150c2ec89870baa3dec1a086d12a8e14044b84987808e3dd40228f5b0a8617547bd85d91ba6374435d86e5066e481c7b28f592be23ddcaa3851312e33dc44b88f308a8701147ad80471eea012c6e98dd1068e0d0419b8f65130e14f42a18f770dca481caf98f592be23dea4c3cf65008a3d6c0238f7524023dc450986e5240e3d64af98f7b2be216ac7bb89870a2657baaf9c24f2be5284e0238f7524023d940228f5b1ba64eac041843d087e3ddc50995f7a40e22ccafac6490b75284e7bd8f711eb2170450955f3887e17eaaf8c6e514261c0c7b8898d0a3657be18f8f30a5ef043c0984a2d849e4bda509c7030b56284a4b8c31f0b56261a2a4c0451eb6011c7ba85d5045e3dec3818a2d074e25c22a1c5430a921b42aa0d2032a8157b60ae81611e620c7c7b253bb8dc64eeaaefc0f923b5544e2769512abbb0c5437e834cab87084c90382550bb956fe18d8279070956e60b28130a017170c12a85ba9f33402c77c81951f3156660b491e2a8ab03fca2a53cf8c8245ae273915381ee124a53cd5990b211a76025804903b90ca6536869d14e656fc53f86f1065228d41d4916b0e790ca653d83b52b720ca21fcc0fd27090ca6ad195bf14fe1a7453986f114ea156c18a83290e261c2444a889325c64584932873914f217f42d186fd2b861c6453e863f07f20e3c8a99111279e1b8caa385f10b75570e34e8a732b7e29fc378889322c21ce4303889524ea0e1c53bc173149f13b42bb43f987f2293cad195bf14fe1a7453986f122c2499453c86fd0b461ce432888330e4629a48d084eb0a5a0ffc2ed85e10be24cc453b43f98c7e0e3c1fc55bf86524a36330928e94df096c0b583648d3b4a3453f832909e61a7445488a310ca491c8b0926514f229bcad194992b8a29ec2f085570dd21c12537d1a914e11a7634e8a6f14f922c64588892a51b0ca433086f72519567e3ab92e6a79f29a45278a770406432c12982168d3b1b8c34e838f149e4f3c53c959f14ee1684adb53cf8b4656da34ec6e306523a0cadb432994d229ec1948a7d0d3a22d49718a6fab461c6a34ed5dd14fe1a745398a6f14d90ca653695dd14fe1a74539835b14de22f43b58329146a0ea41e74a6f8dd252f439c83a90cb228d42bf8a70919f148c243852086531a74539857f14e229d4371835b2bba29fc374869d14e613ccad195c3116e22ec3f088650ed21c1c46785e10aae46e453786e30c7e568cadf8579279e0e3c2908a77149e048c1018328abbb1a7453995a30cc215f45388a752bb21d5c5368a7d14f629a41ad871b1152228c45688af10ca491c3b4876b2652164c1e986a909a2134c177870714de178432086968d3b577451a95df14fe160c53a8a7109da1a7499455eb8c7e57a63718730a83b1bc4276941cabcf15dcaf2d23511764ecaaefc6f12bbe) (q (ReplayFast.packedGroup 6 0x56441f56ad884a5ab2998c6df26614e9638993a4a757013c9d5522388a2488abb3c4372ecd54a60d09528ada708ecb69570181ce5c027fec6e91ff95a76046969caedf06fc0f156458c2a5912ab9c25b2ae5547e302951ea617012c985567b82ae59eab4fc0e72d3d5a5e2189696acfb0554b3e569381ce5a4ab90c1b303c1597e079965eaa6b038ca9a557f847655faac9c23f2b2521be375886eaddb10fcbb756c384aa5bb283ec25520f95a8e22e9720acd303bcb615651888a5a8a9dec6f72779585e30a9650ab6b0724b3448a18caa2282a7bc63d2b6953ce1c794f2a9c71bf4a71488f84a253da443c6ef111d22160a8888691071bbc44248758dee220a168c24b05a11f5e330887485f7039417d96170fad29ae1948a6aad1f0244b47566381e6598a02ac04100a939860778e6086c70f0c1b1556f8dea55baa06c4392819129e21d84a6a41310e490457918ce20354176578f876e4652addc6d92b755e36181948caf171db4457871aaf13470c1b443f78bee0fdabc3c17d0ae5576e33095daa45b0e8c91657858df21d3abc1c84706dd5e062fe86030ff10b2e165860f0949484e0f2822f2425213e12b884eaeff0944107577d886603b43b1558181f602e22e0c6e50b810fb621885ab0166476c232827d07da5604bbb451b887612b420f45078a0e146c368577b808605543b95779810601f4332830caeef08ec2d5820783da081abbac0f301b6598c9d657738afe1532bb8c27705c24eb2bb7c5d50835174e12785d30bf55db607a84b303924f5abb5c6630d2e5da630c84caaecf091cbb2c15b0ee55d8e3218696aec303e4b91575f81e64fd2baec0fb090254eabadc79502555d66309862305595d5e07f9384816b03ec05a51cb84b2472abaac0a1013e18b2ba9c6e52e255d460508462adf703ecb7d574f83e2084aba6c10109d15d2e259974981ea13a2ba3c66308b25d16320862cae870c44b4187dd064911a631b845108d14c2e0af930aae831bdc9a1573f86b64de49f9886eae7b190422c93832e770b3cb9cc0f323c15cde2278468ae6b10ec20d573382ca077aa94d69b021654a2ab3c7830f36030c003813485d701f4ab342e385d6188c17157318d4e1842b97cc4303ca35e2b96cb610b0235022a1c6450a855cae45e873eae3b5c7424657298dfe1542b93c0f127ad5c9607b97238126476a7fec6d51ff95c86057971f84e2028ab8ec64f23b6123ab8dc65f0bb55c6620185e31071592e083964aaa630544a985717a406046c36857158a8e0532b89c63d0b795c46381831f190902d623e80b4ae1f0c6409056a988325aa420e5537823e54dab86c0892e19466e323919aada70b0cb694a1380fe284ab86c0e301555c2e149862cae1307b410d5707890602cab82c037085a1dd2b81c44701095a7e046969eae030694b4f56ff83720782b7ec4bf037a549a41fc129107e1592b7dc47d01655be60cf81e2adef1c0c2b2562d81f658b2b69c5c70441551621e816d2a894c760ca808b01d64c74b6956f589c20ff215ac7a102690aae155861b05695bce2948138ade304e4b77c4cd08115bb62dc8212add754a4b2d56e982da5a2ab73c1af2b215b960b796beadc710fc20e56e1889615b2b6fc20f2bea084ab6ec0f72db7121c05956d981ee02cab6bc0f723b55b5623e84e8ada703ac23380aaada31bdc2be9684ad9f096c04256cd82da599e07881e6ac970544b33964aa95f06b4a5756cb8112038c06156c9867e0d1436856c7887a1062b62c09101de02ca19ac33506561b42b61d52707723982b60c255215d24ee49d893901095afe12d8364ad7b111c2b656bb8126229ab5cc015003a0212b5bc01300360212b48c1c52d215ad608c9676ad6754049c256b1888e03fc27456af87b60ff2b56c04707ae4ff2b55c25b0bf55aa633485dcad4f047c0c856a5812a025c31656918a765a42b51c5b907f95a8616180c091670924459569f893a030ab4ec1a105760302b4dc1a12a1559260199648ad3300cc0ac84332c915a5e1eb85c7080d5a560e393f4ad27022423380acabf7190cafd47338dc61ccab48c163295d5a3e07791daad1b13cc2aa568b807203dc042482d885a039c2338089105a137225ac4ab096a18b2b44c42507ae10141f39687901a2052b42c66d0ea95a0e1cf9366ad031b5438c53bd8afa520a260c57d27790b6625c84c10c590b3e16782d90c5959fe0e294aeacfb14ac09b567b82120c7c09342898056104c11842818502180c1445679887e17549cc45b78b6e481ab3bc1630a7605323f5c1ed0f8e1fac3dd820504360bcc1af56758f8e087aa66c03502aa010c21b94ccace70564094883f0ac5046e2a0811b029959c625d9396acdf1ca43ac566d897e1062b35c23503da0822b34c4bf27ad599ea708128accb190424a566381360b3c06d5661887212fca0651cb8202472ab2fc2d30462008c06d565d806e10bc3ba565b811a0302b2cc6e10425595e15682b301f202cab22c6270b42169cb2880b300f603e4b2256558a5637eab29c09924b5594631382b32a360ac2b27c6cb0d6e0f94291564d82a2592e0838134ac571afc3668353263605149d053498d7e1b340dd81b506a538e6b158e9d085a3ab2713ce27269238e2b24c7750f2a04a2b21c0ef0122035a8fbc03d00720aca516c64d145a47dcb2186272a36) (ReplayFast.packedGroup 6 0x1124274590f8cb646fe90d91bf24a96436baa8190b19f1ce445b98cf1169610e37e9842adb3024cb6c590ba7461542792d8e71e49642618886e90ff30eb432d82690ff1641e445884b0add6416969862b05d1468e05d82ec8c1705fc8d198070fe6182c2bb59038be21a52c1bc453306d1d4637c874f0ea219b42c359018df24d0ac7fc0d503b548fe91f88b6b1fb18f42dd58fb8c860abaaded161238656f2c7cc6430561605e2cd9816b1ef178ca4a58f58ca61732c79c60906dd63c68c295bf046163be4569460a78b4f1438d58ed84d20dba3bcc3110ef251aab2fc24b2cbd63ae1d59794a93f0eaca4f552d862e54b2c74d12f226e1c0c88058e7ab025f9434c58e58dee1b42ad4c63f2b51459e1ad86e922cd638e33087549cfb39f4c258f10a6730d6c99c58e18cc24562c6fc3a729ad637605b97b904f64962a55c2f3295549a632692690d1a16f2c6dc63f0e6963662f89498a37b0efc8de58d781aa0b8ac6ac17f231615c2bd2c3bf2f49634e07b92e0b1a309ac32183032fa5633e445927528dd633633184e10d2d61068c79840b19750bc90d58c9877e5ed2c63c6fd267d614627098512ffd62d632d98b4b18b168437091a08f9b5e9c17987ccb1870c3c1b458c1a37e4ca2c5fc7f3317d1acea8f86b311161db4c5fc8b72b79547e306951eb17b1ca47fc58bb874e302ac5cc1db03ae026406d58b7809a1c4c3208665298a09d4114818530aa4b52c5ac65918595e2ebc59366b167196c1d394e90e7562c633292d6b15f18e492258ad8112038c05657a18cca5e82c55c54f0a9a13e420d58a99cc20752c53c3a3073e310ac11c24b06195cf6b9e92f489f7153c2a686c70d9613ec27c804f30456296388866f25ad628e2c08750b1431c6cc4fd2ad079d627637c83c326856116c22838cb1370df431657bd89c25ef2c20d841111162662f88696a5271bdc2c09292b12f0e841b65823b04618b2bffc64109c25ffa5b0d72d16c215f45b4572d833e160cb96589589c2624e22c8490b1230f0c8ac588f878662362c09158b1170e3cbd1588983a61d1c0ea5887878a160cb42580baeaa602ac42c315076e0e3ca1b58838372078ac40c7d310a161fe17983cab0fb05b40f3587b87764f9ac3cc6670bb552263268a2d291161de1e1834a9047208cb9b5875873e0d6cc39d5512d0561c626884c6b037606c09b58698dee19bcc34586f8dc219142e1586d8b0655bac34c58130d161ae01f803d0b8561a61e28754b0cf01a401658659dd241bc233906a96470e7c591586383de0abac30c1230649617e0a484fb0241617637e834ab0b70efcac658598be2552ac2bc5e31a711f963f288aeb0ab1afc18a83b524b2061c98d818524b5614e37f93a4b0a35a3c264584f8b425d1ac26c25f05e65fe2c25d6a5016d61268e19840b08f496494c984584de0e6ac21c6690bb5610630686af06d160fe1cd838887d316ac1f4583bb0764202c1ec1951de160ee1bb9072b07309d41dc8388b06f197443b5835809a013c2ef58338c560aba3e2c21b0f8a1e82c18c083046160be0b994c4858f0e94163582d83de08c2c15c3c921013e8e18a8fa2a32b0edc8ca5829873a4562c13c26f2f1d128605d84a0b013166cc0447618f8e1d820fcc31703f1609642394c6b04709dc139802cb04305f4c0e581f877e52d2c0ec39f04d20db2c0dc75f0f415d66bac8696b033166c32a8876b02f19543ea43f180560fc4be25815873a5ed2c09c5753023183c1b6580f845e0d2ac06c1b103bd602ea9b8190a6734ce4bc9460b8c16222ac04c6f31115601e425885111161db430683709077100c41d88a0b00b186431582b2b00700f401c82aab00319bc1e09158afff116424957fdaa6e064a7b1c0bf1ec55fee1d283d0aff3029c31d8284afef01fc03c830cafeb095c18657f387b6118abf8c1172a020d32bf7c4530aed5fb613a8388a02319b49474fa3876e0e34311928e9e073e8c80881951e05122623b84890c59530e1dd94c2afd711442ba57e9ad4a02cab2bd65701260acabf3c38f259d5f9607c80b8a30b0ecc8c2526d804a49b2bf1c35b1665405e2f081fb0b793ea67d49017032a3c22bf0c04f082a00b2befc315244a4e44beec24d04615f6e337928eafb303ecb9151478806451abebc16302995636117958ca96b1bf4a5a57d58142024c24957d385625b14a4557d1809601240ed57cf828a00b292ec2e524ba0bb2be6c02501b15f2e18d979707195f2606c82e2a45748ac1185195a32a188c8ac57c78c0215d2be2c5c32016083abe1c303246d5f061d492e4a5a719c496957bf84ea0ee41c657bd88b219049c1968f092521b61d4873e8c23114430888770eda21344365277a4aa13b493b57bba46a15cabdcc093016d5ede3218698af6b08bc37e954b069617841aa870683f309cc11481f8af6718c436d85b0af6308b40fc57af88a251149bc57ad82ee48f2bd5d7972b095ea631f87d70d6a1cc23eec2032f261f74add57a785e6097c9c957a58cca09ac181864305ca481c156578991461824bc457a384de4652bd0c26b0c8618b2bcfc17f0e7e1cf430486070d524742bcec1e52a965e6e21f8418af330c541c557978046009c0c553e588a24f92bcad46b21be4d9aa21c31128855e4e18895a6a9bb168ca6e51158afe4452a5cc71329711fae11f87ea907f))) (q (ReplayFast.packedGroup 6 0xe9ca4859a78de22b6a1b6c3ab06d966961d6873eb3470634a9d826f0561538e20b992d2842538c0a49286a1c71cfc39e860921c56686134983685030bcc14047b98f721fa2ccfc3a31a1920ee379883ab33b18c4aea595f829664b2c0ad8150e79603e35d86b5301d1a0e341862ca4670bbc91959338c8262c2c82d7f721890d7e3ba87e906bd50ee32c8738a64b114ca144ce5875250ea670c4c5198710f420e4cb78ab650d2654c66326492d061ad9466954732a46618ce519c22a8c65b8451320a2d041d494bd32be22d29e3c6370d521a7c9e3938ca9534924a54873d19c748d466bc6a92719333642b885524ea45849c686a90e79330e6708cc3154632dc2289905168264cc91a88ad28b21d5c6714cc399ae2a8c65b8ce1333a330c260942b19996676c828b4119ae2a8c65b845109a6164c42b995fa4ea64cecaf8572affb5d54bfe4aa3b20a2d045518177031a078c7fc90050af20e52a33c3a926d252f2a00d2ab247a519c39f92350d3e17f4a0056cf88925b3ac82c46b19ad61c61ad86d90e0d50a632c9276a44718ec0539222906b163c1ff987088d711ac6668ce10ab650a441a57738ab645b2910c55b287120d6bb99161196e48842358ccd0dc615e4ad48ce519c21bc441a8738b1c31d5cc4e577388d63334607855b19c14886671922119ca11ac66684ed285a3382bb5c6f1248e458439c860710f54886910922f87866382910cce108d6333466b855b0b06330c62bc61710b9303e42a859094f31ba439c446b99ae29e4671855308d633922a9c5812b3d11ae2358ce10dd21ce445d87690b2229e4671855308d633842798c0f196e15e437184990aae147490486ff02961542607c6e90e722ece45d8769237129e667089a919ca11ac3748739116a4b8ca308c5693531984c4745bd8dca16f24d3c59307a2134417786988aa7330c1b18ce519ae052c37f857f08d613cc2a7855719c21ba453c440d82961bfc2bf867101aa0efc8de81db134e26a41148225176653f42a9854f013e103436782e911020d325d9c16d010a10f422384c693530efc2bf922f25165e4420882772a59269e06a867101fe03f4c824689a2c2637a24bd55d0a12125a27dc6a30e3d11ae328846b181e196cc478ce488d7667423584a78046009c0c8446b976661a46728659198603542bf8651134e26a437f83bf0296076cbb9840d08d6132c315846105d24c4ca7e446bb0d2339432c8cc31352269c06a8bb3029615fc1df81db2ee6103437f999d270632dc32884d109c6129c042846b02da0ba434484fa97676674c348ce50cb2330c06a857f270632dc32883052ed613442358225326511ae0b986070bfa09ac5d98aa3014e15cc910846ab33b61a467286591986666e06a857f23795dae18280d509965dac315824f32655dce2bf9773098e111c0b684e30109657e0bb8aa2906b194c32c8cc30cb6303c39b8835285632da41ac5290ca2181c22c84e133320ffca89995f1069666626284c901aa1622ccbc6970d3618fc3ac599587522aa2984c235261155963cf87c32ac9664e04480c0b3230a74bb0598f81e65ce433180dcb31b110c01f804901e6213acc5c38f32d566260b291e2b30f1904cc2c7590d29660e22c84e109190bd617a92c6a7ff11449ff5981804201e4098487fa73a13b443f47a78cf65a923afca2d2ea9060e3af87a7030565fe32097bf0d9a324cc58591ba332080cc8d88a8a5e7138433192f2b2fb09d4a1f597baf664c8c9bc5979885e10cc23459778fee1eb40be8198b2eb05f43f6597387ca048c29259298cca09ac1819929056165c60839648b2df114443b53f3a7e64de29dac3af276963de31a98f6b1631c4cc5843e988620fa21f8c64707e15f2e13c97caae030234b80569d81ca5a72c4cc63d313165b6378992ab1eb1bbcc7a58a38dee628ac4ac641312952263879488b0ab189cc2a57b1862e5ec2a4ac63529295ea63ab97a89eeb07cc7ba557b808a55ea235c45108d54d4e31a949504064d4acb5c64d22bd65a62f893d090bf18d42f1949510be21bacb3c44709d165961f293d8b0f31bd4c3c596390962144445876d0c1a0dbacb0c4e10989657e93a887ab0d71914c3545bf8be216fa8e2c0d52389208e2278822ae6f134cb9b595d90ae163acadc26906d164b637d992cb2b34c8c38f595786065d8acaac3d907f9654e37295f4b2a31e4ca985635837e58d2ca7c5e11eb7190c3328f5ab29b198c264594b8d464e3224fc4d3093d626632f9898a8231b949e883fb0bc2504428e59498cc651d298fc155263d651e0be836ab28b07bcb6159438b3218cc32d826910ed6506c8d87f2b27f2194c5f591f8e1e647ac9ec4430a496306c60992aafa709acbe945b18c6616c2c99c67132655e7e338948aa76b4ed48c8979eb27709ac332830305c964e63b688bd0fee48d4276873b326f181c2bb5935a412148ac99c0d505cd4b2609192c8b26317c4571592f82fa5faac96c4170aa964ae32c873a9863196c6185929ad8a0b9a618c6591861649e59c94991681649605f9480b24709bc1865921af024912c8fc67129116476389838b0d9a5d1ac81c65f3205646e3f08322b2335f842ef54d98392536230fc59b0cae187ac8bc41107c56456025804903a5534ea6988a8b2271ad43eb546f9152228c445924728dd640e31e9902b223) (q (ReplayFast.packedGroup 6 0x510e3b282308eef323468682c519b22b94ce88d7b0eee22ec3fb9683187e09ac18199d50eae35f41d19443250a2ddcc2d8d74b3ab1fdc6868ae5058a3364b418c3f0622651c1d1888d1af96746c778c8c940718e413187f7115a05f438f86a506dd1dde5f1877717c61fdc1628cd91176280c61f839f32b6607435598df1afa62745bb817515c9280e3fb82c519b222346be83a3234a05f457247778fee0b1466c88bb115a098cce88c3f29be35f43ab8d7b232e18e49bc86a10d4a35bc1b49859140635d46a7865508a61ddace8c2c519b222ec3fb88ad073e656c35286ab232e637c6bd87571af9537e1628cd90746537ac52d235117621443b697cf8746438abcdc5df0bba0f74bcd504d8c7a5f1272ac6e50b421be4388861b04d609dc27a86d12f8a0fcca964a03858a33641d0836316ed25c612a82108f570c6c13c838c858b0b144b894c4858b62941da82c48e2f5a9405842c58e2e2f8c6868c3f05e61eac16295012fea4b8482642c5b3a235ec6468ae5187e39546be865b0e2e2f8c68682f304be62944b887ab1406280418a9259244a09ec13c8d610de2637c45c87d124225e9cbfc82c51ade34c410c86e107e25f3c1a459d1987e39546be871717c634343d587409cab62941de8c3f0e2e2f8c68682f304be1eacce883552a020d8cbfa8d4f1caa0f3440198370c72576c6bd59d1b14a0ef461f871717c63434179825f0f560c541b186f91a9e0d2c32e8219058a484440183d08e83196c8db92ad0ffa1a7c3a058a5b14a2ddc57281e312e21eac38b8be30e2605dc7fd8dfd06ea0edc803858b2e8e34c4c9bc451227962965bb8ae503c625c40bb8ff896c3116cc9949719a1a25c46be871717c61c4c5728b6107020ddc1de83bb16ee078c61f8e0f05e6412cbb0975f1dd23d2405380bf1a625d1c6a74b6192e235f437c8b611af625c43eb8d7c96c32b944b88d7d02e61c5c5f186f931c63ae445192470ae267442b984ed08a62d82c11c6e32b6d3a4692194de92e305cc3d594df116a49d44b887ab29be22d493a81730e2648f42b98d7b08a2675c69895c106ee0df47489746a9bf4aec39f873d24ca353c32d86f11aea30fc95e8d60a87f491c8b085730ae2181c354873aa27b15cc436d4bf22b91eae436871707361eac61f8d0d227a35f41d48b7714026154a62817304ea0e7438994df1ac21bc4276943f246a22eca1d92651a9e35d4bfdc22f2f2150fe2bb97eb089a114c6988d4f0c9650faa6fc7ab187e0c54686913d1afa0ea45bb94c5030e0e745018a0102961bfc9c89225081a52d410c82250452353c6ba836527461964377816f0e72154445c83ff33a951ee8b0924709da64dc92a513d90da1c5caed839a8ecf19543b3486db3b21eae686839d0e2e2f8c15b83a5074e0bcc5bb8d7d062a1be43d58387232a495c0e2834d06a65404c11904a8f571c5c1cd8d0d074e576c6be471795ca44f46b787171af60e3c324826f1a1a48c4c428315230a2ddc6be838b187e05cc32d886d116a22f43d5876b0332537cbfd47178e2a1c5ca3d98272fe31d64be3c1e320f151ee68683150e2e2ddc89e8d6f0c921684137871328f60e741d483a5071a35f461f86f90cde6004c52975524c6062cbf89670a8f71c5c0f1947b2f8e35f437c98e333be1d1484359df8e2e078cbe38d7d0df209bc18a838d227a35bc32485a10e265d540c586e52a6d5f1e38a87370eb2421aa3dc71716ee2b940f18715076e1d640bb947aa59f18dca354717991a1b7438a826f0e26280c50083b524b234340b9871b1146491c8b092cf1afa1d6490d91a91ac2353c38b840d187d1c5e38d88a3248e1c54c5983a70d525f1c38b52cf86c625c289ed2cf071e35ec89e875926f21984451924733c22ddc94999deb3c34b3c1c78d7b227a4de445192470eb22b941db99d182ee15cc2b8845309da353cb688d60a27b4b3c1c78d7b0c622b94646946b1146491c89e8b7703c66744bd68d7cb3a36744686513da59e0e3c6bd8631191a51ac4519247227a0ef4c5199df9ac251d642e83631a9d44f6967838f1af618c46468d0d0dbe09bc3898a03140235f493e8d4f076a1c5c1d38c3f246e19c4bc894c530aa0a7c114818528e91c5e6bd927d1a9e1c5c89e8d750af6193c81f59d1b3a20edc84359d1874a6742967d8271afa34349678b77230a30fc32d99df1af64de4451916110d9677ec138d7d230a30fc32d92cf16ee3434326886d116a49d48af99dd95ca05dcceb59db812600b2a17d42f0ae567668c28c3eb3af15cc22885791a615cae3b6972ab3ab1d2cc7a59218d621aa4351978987465e06bc099212f121c62ce9c4bf05c567464468c3eb39f075c04c81dab39b0ffca8957198caa5c62cb0c45932c1672e2c083bd31c50b2e32e80bf059567260229308b38f178c450526182fe521c35885708f670eac0d4c17f08a606a43d99275231e15dc3589260a55b465c95691b6b38b4204ce1d0a90e8e4292952c6ed2549670621f841aaf1b190cbc659bf8c261312ae4c6eb2b915d36349974d0d2966f6315848cb37703cc1699822ae4f06bcb9359b981ba3d4acdbc5e1336b0ffcc3c59b38bc6220a919c65f267e661c10c9232b3630a1c0748282b1931b4c35d98c8a82b491ca0a59af845e64eaa38c6e9074651c49bc59ad874e1cfacd5c65b29261cfc1d38b54b353) (ReplayFast.packedGroup 6 0x393612782309023204445491989c534dac6ea4d878496483a6c0c4272c91287618383051c461a3471243078b46169c50e99fb01fa057c183824b04620c0c6c08397298a36160d681de9b0328741828e870d1a3a2a183ca1d33f6057c35f86cd060e0d2a50ecd810d7e1b346c2834d02be078c9b081e930aa01f403d8a1c9b0b0d0c0f18a1326bd360635f86cd06960d3c66fc1b703c5325603e807b187d311611f82431c5128bea8d95fd1c99287698699ef06864bb250dce290b56395a50bc47d07f9195e36586b70a49179e2d085a7007a0944960821086bb168c2d2853d08390c1e07e961e860b17847268a1d0b4228bc6c285e1060a1d64b0143058b4228bc6c285a30bc2287468999fb1b0217a42f38d870d7e1b340b183050cae49ac183830b241e4c3c1ae46578c3a185422387590d250d762d185a11b02311432b8d1305de1b5450d8a1717de0c3431c919704be038466f88ab06ba0d6c3e892110ee20a0c99b87bb2cd50c162d086d50d7e1b34184830504962fbc622834b073a4ab2517ca1d1b0e1afc36685a30c624d5c1778ea91b1628bcb4088af0ed63254125834b073a0f4264ac5a31d52362c2f08a1d144a4d5c98699fb330a187430a87590d26325475a810102ba5c0acc2d9f30eb23a2ac2bc15f03bd3aa62f18a1d26ae67ec3ac8ea91712615c0af8e249d53178430a861d0d26178c2d185a10b4a052c6b58e8b33e638ec2d58e9f08820ff490084e11d52100c6ac5857833e43147124a25944a178c5155607b0ae34f2aacc27f1b554d5e2f08e4d8c2a1874cc24a1d8bc2187430a8a1d33092fc65fa85e317e1289e1ce83ce943b1d6450e85a3144e178430a861d0d263a2c08082570d9616842d286b733e6543471d85ab1d3e00fc22083fd109e556250ec5e10c2a18743ac869304ae0bbc6c385a10b46169c6c08d131b0a1b5450e8ea90b8e39341188f5b17de465c457876b06aa0f4a50ec5a1143a286408082570d7e1b3436285a30d6e10ec935884f2c0e4eaa66fc5a114320bbc183830b188a2fbc8cb88af0ed60f341cf83a519be61545bf4a2f9a32178c68e4a27944e178c5174d8da6ae4de26c3c5a10b46361c6c685e31b1d67ee35f86cd0b46169c1a682d12a455836b068e04b3f3189c30a82af06060c2490759f7b2b216bace0c24f241d39ae35f86cb0d9a1b1435b81b703624e9a6f2c5a30b4a670264ac5a10b463b0471d8e6b1bca0c7c64a59f58d7e1b3416b82d3069567ce2d085a7052e094410859f1a41e078c30e8627077e4d7c0da82e8b3df1afc366834b069e057c0db861d0c4e0f1cb3382e6b3db0d0c17459e983be0d2c0db834eb3c71b2c35b990b88861482c78ce331d4e16ac74a5653822e594a976c61d0c4e4bb490754758b4251d264cc449187d325664e8c950bc63262befcafb15e2178c57b547589e61b94a78539181fa5fd2933c44724cd4b7ecee985527220ed496f824d0dfe0c5498d814b0e2667a4040816f02ce678c0c38185321663c4279982328ea147c2a8854f0af615fcbb4841b16c25f7ac7ad26510d663d2cf1c3b525be059c0b799dd2722093437f83152636052c1c699e330be09ecc8558b38daa62cac85c6ff045a5f84c8559eb8c725a02cf4d391076a4b7c1268364b3cf1e8409d59e5873648c2cf1d7bf0f5608c2c22d845070d5da6015822d0835184e3099768b3c3481471259df87364612ceec3b527224b7c126807306c91a263448892b3b313cc95159d7a1021ca483454d3a9a61c7a8d6d52d23596756276942cb3a301ac03799d10ad96576269995cb3a31bdc2799686b2bb6574ccfd27525c64e3435193d2a607198c027804908b24c0a8fcc6eb23f164e632c8a78b0b7199c37a9834b093114c93b579b8cd608bcbcd94888fcb51843f28326ad8300f4b6057ef825600341044741874e1d02b43c04b009e1552b3fd3dd018553b637f83170da1537e05980b90c865a92a3ac4f30a9e1b442a886e30dca48241ec839b072a0ff425e92728e6b193439a51a38432468a920d50125c1484e18a822f298a52d4909834b02c259fa3f7d6830fde5e9a919c3e50246147a90ac64d071e09bca768734a3ab0ddc1a64e91a51649726bed687081135ee10c874b0ecd35d6229885d27821292686d3cd0ae50fc637283f099b313b4bf74c8d88761072572c75711191d9e379876689431b8cc6d42c5858a33642508d7d1a1a0e8c572817d191a531c3b688bd1a1a1284a6f8d7c9a63118406884ce96ef0e8c37884ed02fa15dcc9c98108eef15f4c0044a1894235ec6988b770eee35be37195a88eef12846bd8777246a67726b0c7191156228cc2499a0894335bc5bb84a11a6334c44d48d609adf0b1466c8d0d0eee48d40bf8e030eda22bc8ea4d4fa4820dba698c777246a51d21b6c26906d930fe2d185a10bf52f8e276860a894332341628cd90942180c2fe8d7d1a1a0e8cc9086311ade18dc698871506221b7435983690dce1bbc3fa8d75242261642f89233187d12866be82c519b2667c2504829a65e5252250cd7d0942194c6ba865b187e61646b786db1d2112866be8715058a336490a825d0c1e09a41318c3f17c6190c181985b114635f48b0873b0de235849428d750cca1ddc41487590d3213440f2822f257a0ffc17384a11a9d616ea358c8ca42b4854c2d86a52a39616e39d869f2429))))) (q (q (q (ReplayFast.packedGroup 6 0x8861108127000a0cc40ca8e011c2a58fc35f86cd33e25874a2843319c2a070607e8a1a824f08847348243047e395ca8d8e30800b100474b82211cd2055c0028df1020e0cc46d5835d024e070407699fb1cad0d761108e690b42169c18f8e311cea0a8c10a4331800a37c408384011d2e088473481570b4203ac0e08127063e582c71841c1820e010c74b82211cd2055c01985a30b4a1e3c3ca879b0eea108c2138e952de61072002c4011d2e088473481570066168c025835d06621fa43ca8a1d000a371c020876f0f6a0704718831f2cf6049c7008105001a081410485e71b5609fc72b8a8f06c23a7cd0045e78b4e169401c99da8383100474b8a1d06ba00146e382212a36395c0208e6902ae00cc2d085a7240e0854721827d2be500162008e97143a0cc43ca835d009608847348157006616842d381c11cae0014718803d2ca6380490395fd042a39d47218e9d04fa0a8cd038dab0efa179a002c3310f2a070472b84011d2e28741ae804b044239a40ab8033063e59ec0938e01000a0034b29876f00721ed46d5827f040907061108e692a3638c4b3d8e01038267d4baf4a1d844239a407080ed01ce03ac72b8dc71b563854b198091036a390c16980d6866310041988a1c9c73092c169920e943b100474b835d044239a40ab80330c3a18543ba8047008a010474a8e431b8e2874041843f241e0b4c34b4a1d8066100474b835d044239a40ab87750082371c0238e950b46169420d84bf1d350d762118433084e0d7474c45e7811603a405444019c2a03fc50d42219c2a4c1c110424d85ae5a52110ce1525c2179c72b824d08020884198877d0d7e1b3407b80f11b56371c71c8089015206547008a1d03c51006091840100e201a407b80f11cd6078a200c16b049a390c2f38e57046e0cc40228401006660340ef8e01036e06ec6f88dc702a2517cb4e4e398b42169c13e827f2a3238c22f3d2f91c290cc674b80ed01ce03ac72b8dc71b5667f473a424d88023a5c126920f066203b40738e5705a6371a200c42308010cc671c83371be20544126920f06623a3ccf480330c3a189c3ba87a13412179a71cc24d241e0adc1988e8f066e37c42d085a71c721e843c495071cae0b4c6e381a73326031c6d58499093a223c74a8e311bca090474e55078b4208f49038e309c730cc474783371be20934907861d0c4e6824b268e5705d2068c11e82451d3638547008e311d3a03c4ada803d1d2a411caa48e9884431874313879d0442093419b83313412483c6f88e8f0bcf5934d0782e903463a6c70a8e0101e25c82200c5a10b465aac71c42219c8610041108e9a857307049fa422186663a3c3e085a10b460ae403081591c2a3a64aa281b92cee3a5401082211d3a112cb554221ada6171c6e3822101e255e215cc3331d1e1f0401985e72a0e0ae474e959503da584c7185595ab2a087c10d8dc70b8e0adc0e680dd097e3a5215cc5e706663a3c0b080450f82096cb098e3103da565410d8dc7056e0ae40e680d71cae004c04896b71b56108cd02876eaa0f08dc11d8e571d3e3a722f3c161009601f4a838235046e38c42f38e56aa0f038403e80450b42168c3b7961f2d563a72200ce43008a1f043ce80330d7e1b3436285a30d6e37c40a881072c9a04e42949a0b1cae08dcd079a0d00fa0384d0193ab0ede371c74a82bb0802541ad07c151020e04e429486bf0d9a1b142d186b7010205bc9d58e992a923a52d01c6bf0d9a1b142d186b700fa038407a93ab34061dbad06c19f03ce3852d05c19f2a2e3852d04c2570662483c19b82d31d1e37c46e381a72c99681e022823b0edd67a602280431c860cdc6f85633843258cc07e83550d7e1b34cf4563386aa58cad02c0eb01c63a5c6e380492395680e74b84271d2968062f18e9cac3f108cb0f842b06bb0d7474a4e9f8d1a3a7acffc39503be06ec1c659fd812202c2cf6c61d0c4e67b4ce059ef938652544a15283849e3262760cec1009a187431383b925063b063668ec0b3c3379c0d08dbeb30b00ec2d385a501320444016586782fe05f45265703ae06385aaf6c5a10b4a57b2b81ce070b8e388ab0fc431086e3a62760d6072f7d38ee7608e9f0b5638eab06d60d1c45581e0c2818724b555660dd91d8a6d75adc8ed4305860a286c9b58e24a6af096c64c4bf184b230fa50dd2e103d2057c0f1807f26bd0c161828a2d0c3a168430a85a30b4e01f403d82110bf64d5cb0f869701f6139c07f8a1b1d6a2fba50dc5a10b4a01f41fe85a7145a01ec10885a317e2581c50d95591b3a029cbef55598b565562b35c6250b4218542d2964109260ff2b0fc07d0b46168403d85fb0c2a1874080869301fa4dae18295ff1c1d0f2e1ad83caa6af01f42d185a100f617ec9ab807d0b46168403d85fb0c3a185434b80ff1c454d5e07e8e22860f16842d182590bf61a3404099e0860b1d6418383051d810c1eb0a8306a66f096ca8652c18b42168c12d92c0a61f233c1fe52c1888a17ea8ead35112a53ad66cd8e0904fe3812517c5a70b4a01c4c334a1d835a0d4a183c6270c2a28bc1838a1d1c1e3ad4157839a9d6b0c1c70791d51d6a28bc1838e0f23aa0c1471186bf0d9a0e54a6299c1069e4bdc7b851d580724c3435f86cd0b4e1694049802d072a045c8ea4eb5860e37f401c83071c1e0e5454a817730aa2cca754c6eb2e7d) (q (ReplayFast.packedGroup 6 0x6fc49790c502ca4e9a723c82f1d3606cc6d940c9905e02ec01f8d991c7e023406487870f261e7c71e8d9700964e84082810f0252365271fc0ff034a06846d496211b2d1e161ff878501c6039471f882f0d1e36823c2c5a10b4a11141fe846507fe1e143bf87872e1a38fcaf680ff105e1a3c6d08e47018e39260cf8e289c8f0adc15d99c11b3d38fe2d085a5088a0ff405d861d0c4a391a3c2c5a10b4a11141fe846507fe02ec30e86250f0a067ca9a8e3f1c8f13246d784871d1e2394b458259049e392472d82bb1c8d38fe417868b1b6d38f6a98810b1b2a59f472e478587fe02ec71e8e3f0f0a02247248e9babda03fc714478581760ffc71f8e3d0b42169422283fd08ca168c06287850efa02ac72480ff03ce01fc2fd4e5d8a2236c2724c5a10b4a11141fe861d0c4a189c2648daf090e23947478a711d365a2a71fc44517e138f622282b7338238f472382bb17e2396a71ec2b7338220bc3478e3d0062367c15d8da09c7b397407f82b73382010471e8eab1c7e090c709987d1c913aae07f91d89cbb03fc02082bb0d1e39748ec8e4e9cbb08e4709987d1cb9384e21497648ef716842d28e19088220bc1fe8d9b08ca00c404480e301561dfc3bd8783018a0adc70999c11c0e0aec3478e089c271e4c0208e23085638d470d85111baa54c46f38e131c16055c12387729c270cdc70382c30666384a71ac42b0f860104bb38e0b2c263814120977b1bce0ccc19b8e132da6381a0ffc3ff02ba02ec30e862509a213240ff80051c3a16842d28acb1c6a178422296411d322b4271ac5a3159a16845658e231bef178c56741ff800a350c0ff4de3890e0846b1e83fc83ff00140ae862507fe187405d84d1099207fc108850924ae1afc365854b1d2e37e456342118b42189430a85a509263a3c1fe807d2e423ada0ffc62507fe187405d84d109920014472803f0c2a4e846fb81ff09263a920ffc00507fe189430e80bb09a21324472803f274237dc35f86cb0d6e1b3436293a71d56296408280e7008214240ff8db11d62057c2d085a703725bfca2880fd0422397413f8e3483ff620c52c85a11596169c6f19699046607fc1088e369bef0ffc35f86cb0a22043c2a88ac70a2e3abc2958df69d57189430e84c90b422b2c5168ad10c621b6c75d816532b216845658a2d15a21b6c31886270c2a3aaa75dc5a1159628b456886db0c622394002803f0d7e1b2c31386cd0d8a185435b93a702be1c7c455932f1d5716cc0fd9205055d3a9636585a10b4a1adcc8583fc9d3b1d1c2c54e9b849e0b9a714ce8f03bd28be07b987c82bb00140ae8a2f1c523874417861d0b4216942848517090e395c1fe807d1c1e02e414e97629c53366c7148e958a2e3872517c15d000a3a5474d8517000a02ec3128627014600fc35f86cb0d9a1b1435b8e9d02424e9c5178e9f80d607a274ec0bb007e012c9d0814503c53a6e747955f0c4a168430a85a507fa124c07f93850d961adc29086150c4a16842d283fd06ba124a747c5a10b4a020403f807902da3a3c1fe4e95800a350e07b85a10b4a350c243955307f9350e07b938501ee350c0f4807f1d1f1b2c35b83f50a420594b5c81309a871b2c07b85a10b4a1adc1fe80b30a420204b044a17a70a3cea200c0f7090e1002417c5a10b4a110450b415d82ba20bc74a8d43000a3a3c75b4d43800a189436585a10c2a169435b8d4333c60ff429097570925350e05d80050c3a18942d195ed099648246a18d459d5612747524d43800a14242d192090d961afc2a58e971bf216846a18d451d36178c6a34e9b800a142436586bf0b4648242a585a11a86169475d84452c82352474cc6db0c6267da74bc15f295d3a564178e1e9d1f16842d28093090e513cb6d4e758096045c2f34e69abda3872417c15d000a1b2c35b882f2bda148470e8e438366566a417d25702ba010400286250b4218542d28dd51c32039c72184430a1257e4b4883fd23e6385c6f3846509265f5424e81511c1e02c47048e69105e1372734c0330b42169c3b98233047a084c7024e439c32039c0ae8dd50176001430e86250d9616842d185a50d6e386c0ac8e430932132421c920107fa14a42a3857d0afe233c6f38305031a366c08380891c1e0ddc709932b034e545272bc6cb0b42169435b8445261d390e2d180052412385c70d815d0b4216947078e1d1c860ff42328e19093a10cc6ea815901ce00cc02085a10b46395c96382330bf5395e70c849d0866039c0208e231c32187430a8697258e67cc1208e049c870fd47128e158e5215ea0aec0050a2e057470a8e1d0a2e18942d086150b4a05940d98e4307fa47742494e4382ca06cca264e15b312387a0aec5110b42168c2d2844107fa11f470a920902ba0d7470f415d8b42169c7188e1b1b36385c071842923ca382c0ad91e300fe05741098de71c0a14ac1a88c3f10865bdc7114e3182ca06cc9dc4e158b42169422096f4815354cc0544e018d7e1b2c6f8c04b009e15426edc04928d9371e15e82fa9b5705a4b5e4c8d821e496a002ce151d3600146ed803b02ca495c0f181e9037a06fc03e807b00d203dc07e92ed2c5528760de81e28fd31204ac0440181720d86516857a86bb059497f433180926612110c5a30b4a3232093cbd5014e349a002ce15000a36ac07b8a1a800b049c00281951c02385411081b103c5) (ReplayFast.packedGroup 6 0x57607780c502ba001435f861d0b421694b1e96410eb2078c0dd81bd0ea9031600280c501de0bec2f284010b4216940f18de3018a0014077877b1b72364c0ca8dbd036637322f2c4012bda1dec6dc81e3033e17940af964b1b75179630e86150bc910063bd8401142d1dee28b9637080316842d2807d0f090bee07780050b42169422283fd05f6145c3bd96368663042c98f42fb800a03140ae80ef05f60cc434692c1007e1afc30e86270d9a395c20082e933820d2a200c1e3036e06c473584011d3d0cc622292c10b4a16841fe85a30a121dec2fd824f1c5258fc0df8dcc85f7057400284450b4216941fe80ef007e189430a80f10f2e0cc43c0850902da124c17d81e68f0300140ae80ef0f2e0cc4222868d0b42178435f86cb0b4e395cb35882f12e21e2ca2881b50f011e2e2d085a7000a05740778797105e25c422286cb0662395cb3580f100921a342f0803f0d7e02140af81e30f0306f42a787811bf236cc3c58e5f04fe38da417c3311cae1a3431386152bfa0aba198c0f10092111434685a10b4a0ff431286270d9a18540b283310a2e4a44249968f04aa28b4cff82ac8f2f1a2c0ae478b97ae3a645ed40ef82ba03140028dbf105e1a349608e69000a05740628dbf01de20bc2228c3f1c16382470c8dd502ae16942d0844507fa012401f86250c2a169c12782551c0e38147b8878b1c3614242498091005a041409587eb0f2d1e2e0228e0901da375401985570866395c3c5930881df16842d2882f088a0ff4024803f0c4a18542d385110a2e386c4408e19092610cc0778091005a0414087812f1bce4a44afe81550466093c12c8e051c0e382401a81ed01da55ea440c68b105f39a474a8e231c3210d46ea88811b3603ac064882f02ae0564705998d1c3520be4178e051c72381c0f680451c46090401a803f0ede1e445f8953d1bf92fc671c8e0701e601242d385a50132594c0168de7020a55ea440c09101de5b6c70e48419c721afc3668352905f39a4a8d80c882bb03140ae8e248f1716842d3827d12e23ad23c2c3fd0ef7189430a916a85f7169c2d2804901221dea0aec00502ba05b497f85090a223a9401f86250c2a0bec249477b83fe00b217dc0f702da169c2d28dd10092024401681e103ff1b2c36681b5035e04820aec00502ba1b2c35b877b088a07fa0aec2fb02b91e0607886bf0d96168c900854f036a615a17dc2fb00091deeaf6835d0a410bee07f86cb2bda1adc6e9421b82ba07fe30e861517e21a620aec61d0c2a1a4a062c00502ba03140ff80050c4a168430a85a504360bec0b285172c7a0ff4b17849285f70bec0f144018d7e1b2c36686c50d6e01a407b93a685f71b342d18499241235140d981bf0d961afc0dc80bb007e1b1435b82fb26364e9a17dc6cb0d6e0bec20085208bd33ab424e8ea685f7142431286150b42169422183fd2a9a124a10dc00506ba57b407f8a168423022417d41ff8b46126490486bf0d9616842d28e17093a386470f84412bda20bc1fe8d9b08ca00c4071970d0efe1e4c42081ff0a22386c21482111bce1544295977b02aa2b6411985650bd230fc71142118f86366c0718031008202ec71a8e230d1e67b47048e07057608dc10d8e1303da382cb098e0483ff1b2c35b8dd50a4254c46f381630a7615b2062c15d000a03140ff8e17042216842d2843907fa168c90092090176187431284cb0a8e379c3bd84871c391dee23286250c2a366c249970d0a2e1dfcca88dd4842316842d282111c2d07fe00285a10b4a07fc22095ed01fe20bc1fe84650ef636b472495348ef716842d2821188820ff42d184e1241107fe05d8005007e1afc30e86250d961b3436285a30d6e08443bd804f241248040ff84cb2bf2151c72b87808ef7189430e80bb099216840028211088a168c2fd80bb0c3a189c12c824f1cb2391417382bb14e1084630e8615042205942f2d2050d2d08466a180bb0f0a377c75385a10b4a08446d680330ef610d4312861d0176132407380410b4218542d1846509265c342848acd15961dfc75185e502b21dca3c2c03f0d7e187431286cb0d9a1b142d085a30b4a1adc02792090872480426583fd2bf2151c4678781a4ae4e9a3bdc0bb0c3a189436585a10b46169435b8ea1241210e490084cb07fa57e42a384651bea07fc6f088cf2a6236bc3ca87812e1907fe30e86250b46482426592010afe16842d2843907fa185428b91531c5103160ae80bb000a187431285a10b460ffc0ff877b0f0a03142648ead159a37dc56540c98c3a185434b40c58d9616842d286b7088257b407f83fd08ca0314a9a819f019261f429040c982ca03142d085a508820ff42329535033e4ee2062c82f01fe010405d8db5085603246d080e5048a03143c5815f1b091e2e4178d970f1636540a899708f1720bc6cb844107fe187431285111b6258142958ac71c62133a062c0e5088220bc01f8d99018a365c0d0969b0f0e1e4c3cf8e3c818b3664046824501ca10ac07f80410176012c985815f274204140878d952c92055c6d191e704a6367c6ce82bb03da0314abf85c78f8e1e2a064c82f1b6a110405d803f1c8e36640468e3f0192016c06187870f261e7c71e8d9700964e84440810f1b46055c6ca40c9905e03fc01f80c9056e361c6cf85c7058636a4b108d991c7e02ec35f86cb0d9a1b142d186b71b66))) (q (ReplayFast.packedGroup 6 0x1cc03b856d0a3e01c40cf81e10e2a00f42bd84652336237400a8073033e053401c803b27523bb400c807702ee3fec8019007034e161c9bf84992cda3ffc295968891bb00e401f88fb11de239c36a86312bc26254471439397e21c541c9803b007e13cc6d485230d76530c0398071033e078446e839502ee36826d4c071033e004cb6880d90cde1bdc3aa807303c20e4c01d8039002a59dc46e937f02ee4ea40d38ffa9b4300ec01c8f8697e30e4c5f84d978d821bdc2b6852297e301cc038819f03c200e400a8013139a23745f88579031626e40bb8edb014e4d444a14bf191ba01cc03881e1002a004c0c58bf09b27208430792608727067c039807103be0e4a6c2c63727c935160d08fd6872735140cf8d43078222341c987291b0a01d403983651b250e4e03a807306ca4d441c98d851b2726b44bb8d8786b6415a6c2c3a120d13516c008015033e00ec01f851f2cee399c6a1807300ee15b40cf8071002a004c2be819301b24df26a1c3bb062a09d400a801303160e32646cffb0e8e401a611cffb29aa3f424c3c9870ae12fc601d8039111d283e0be81771229223e7c9983d2009213e0be890290830f04c00954b03ca08bc420868d33a521061e0807100260064aa5822f2f3a1a34c3497c88fab269432b89b28f8b18c431c894a8f6f1b54ae840a98112038c05499928e0316643ea87cb2725195e370986a8bcf0134024862b0c420bb21f4c0e904fe5ddc3de87b70ff61dfc1f4800b0159177621c99548a03036c0128023013602748fe983108350fb60c2831d2f7d0b4e16982d92cbe175cbba436180620104b0d42d1ab2654e4b3d42cb849a308c1d08c14849b0ebc1d48c0284431c3c97d40bd8a02144c368405fa4ca196c55192bd14d5017655286e51542017c05e8aa900ba2a5a0aec28f284502f654f8a810da61ae435a8a970cc21b943718aa1154a2a9c318835b0e3222a445788650ed621bc551815d0aae156c54e81ff153602f4513874e83ff15f4ae240bd954a2a5c3718aa70da62a043728aa10c621c64454886506b602f438386a92b5d02f654f8aa502ba156c54e8701017a26a451c40bd952e1b8c5538aa515020d6c3728aa10da618c438c88a910ca21bc55188af0ed60e5435d819f03c641d41e78747074a02f20aeca970dc62a9c5528a8106b61b9455086d30c621c64454886510de2a8c45588272422198435a916d0e1a1bb42f08a9d30f21774c47954b29320ffc10c8a3914d62a6c1d282ca817b5ed4535405f8dc62a9a02eca810dd20d6c369973f26f22a8c45488a310ca458438398df0bc2552c535401180ba00446f380e103d2020403f8c3e80bb004402f80e1000a16842d38dfb00ba37d407380ed1b7637b40488e39111e37ac1f68de880bb00446f3805f00ba12041b094e680bb00446f380e1270a285a028c65700090046028801101c200141f286cb0d6e4e142914051909e004602f80e1000a1afc36586cd0b42169c126815d049a37f4085801117e2017a008cdfd00be00e407085a10b4e07fc6df80e5011a3824447868f1c0a0144008804f044210ec3e2888080a3169c2d0888f000a0f94347960d1bfa07fccf085a31b0e0b44a6281d3167e05f45224011800a385c1eb8e2300a2017401b8e072e0607b4008875d10361f04b4b80bd0439093602f800507ca16842d185a7049a386442085e703fe01340278dbf01ca3824447868f2c1a5c0c5074841800a017c1268e192eba044432bc3e50cad093607080e701da36fc704824d10811e5e256879697e30084b168e1c82bb386407380ed1b7e38240488e3903fe223c70381211c0a0fb40ae8e2283ff00e42d385a51bb5017e0ff8bf100be03a40718dc31c12038450e816503c206f472f405fb3f607fc07180e100be38e49708dbe80bf67ec6a1868f17e2220411081ff01c6016c02f805d01c200146468d451c36381cb818e1707ae14ac20496f110320034b3a4d45a3b21a449a48dd0991b67ec0ff80e301c21afc3668de7191a36ea440c6bf0d9622042a84d4383fe03a407180eb01c238646e58e5b33f638e435f86cd191b55641a94bf183fe2fc40758e1901d20fe472d4bf181c24e140ff80e91c121a447124a17800a0f94b0741ff942e36b46cd8bf103fe57e40de8d9301ce36bc1108881887658120ffcbf1142e36b46cd86bf0d96168c2d28d430a9e220421e841b03fe364c07283f91b4107fe0278d9b0b4e16940ff80d101aa00b403a8c8c9a871afc30e86250d9a1b142d185a50d6e088421093ab09964b4c0418c8da41e4d225f8ca171b5a168c2d28db3191a08845f88420991b285c6d68db32bf2366c2d185a52586106cb028bf1897e36bc0738d92943b593c0024a179b66366c50b8a1d1b25285e4408d971b36038407380e51b5e368450b81e90d1e36d46ca808102d605b4b02951b1b4636c4b888d9c942f03946d08d9b0a560fe46d848819b36213e0b280e103d120beb77888482bb0d4c12c809100721afc36585a30b4a0b5c06b815d03a25b8c85781690a9d1f1642799fa8f2f168c2d297348f170f5c202478580b604d23c0c7c502691dee08496488bcb096c94844018096323217dc047008a391216fc233241e389a0aec61d0c4a398406b81d1098903be35f86cd0b46169c11882df0699031675996551d4d001600280ef018a057474780f103d1) (q (ReplayFast.packedGroup 6 0x49dc50288ef13d92376460839311ba231c47185570ab623d447dcbb3327123d601d803f13d62784477c6e3270d238e00987770032231c23183930f8a230446e86e90072005447d89eb11de1b8c42788e311ea0644053899d02fa3b743948ee091eb18fc01e803f00ea01dc47a98b10d9a30fc71d872927cd23ee8bf919f327123d61c9839d077233348bf892119ca26ea463c8c7073a0ecc47d48c7918e23743e288c10dae0e4c37485a9007600fc03a807711ea25042f085fb12121c14383855706aa251cc078522928f0e4c37486cf2f6924261c988c10dd21f14039803b007e01dc44d8893265e5054a4a84eb1212148c95e856c928323ec463839311ba251c9c6923511764994aa58940928f0e4c46086e90f8a13acaa58947125a49944a0492d917222dc9978865125925064a08392928f23043e283930bc6250655183a3138923ee46383930f8a230446e86e90e7a22e445b88b5265e219493a918f271a13ac358892d0bc2178caa588fa925b1b5c01d803f292a1c142ab852312131b8c4c848fbab4e2a8a47ac8f508a222d493a982f0ae523d6463839324ca23d2293c275298a0c5495e822f0dfa5e4429348f5872611443e288c10dae1ba4a62831502e615cc42588652f6a44f447a48c787262304374801500264d4446392351176499439e894d073a23ec4a08275298a5fec0c548fba6a20e4c1d18942918f4d444638451271a15cc275817302ee05f44848941077223ea477d351128d23763e283932f5e05ccccf889511821ba436b924924ca45ec940845111ba279c49689212a9663242f088ee925b2084a62899c91bb1f141c997af02e6667c44a863311821ba436b9473073a4924932942d2792252446e894b14124ed495e892c92970e744a54a09872649944efd2bd1545252e38a877704ea0e3435d857b109d237646e892492931f14bd7817309d60e4c924926511821b5c9e486e900e600ec01f8077333615b44f898c90a4523ee06a8073007600fc03b97bf246e1aec29192050ada15fc0ec48c18f8a1ddc1c982c513b6230451486db26f2228c8b088fb09a627a49e4926513ea4af450f48fb8f8a0b144608a2926f222b43b4859291831ddc4ed86e3109e23ec039807100724d44460894e8f8b1f143608a108f8b1f1436089fa8f8b1b043e248ef8dd200ec01f86d528b222a44518865248e1c142ab852309d64e323e2c9490eee0e4c03a807713ae4d443e2894b0bf623bc4ef8a1491df01cc038803911dd277e36a94591152228c4329161254a64e44f792bd13c925262f087c5807e00f42e08a110eee275c039807100724d444a587c5142a23be371884f11de23060f480a71dee1ca477447c5a8b2228c8b0839324ca552c506477787261ddc01e919b0f8a17844608949142a178caa58a2292930e4c3e288c1007a466c48183930bc2252431885e324fa552c4f34949872627944a4927c920700e401f9894918300e401f8841b12a1ddc514803d2336210450847c587261ddc01e919b007200fc9a898950f8a2844514884193d218c493e47c5807a466c3bb8039007e625442087c5118249f44f248c1807a466c3e286d50e3e65ec45191613272251c101897c908328544a889eb327222e4997949513211dde039803b007e01dc37188c087270e4c42086e30eed21061c9884113be240c3bbc7771461213e039803b007e01dc427490380e600ec01f8077118315e4427c51f2b3a1492420c3930d8228644208a31141211448ea8a2b00e600e403a8077109e212c42888370eda230427989f90ada156ca8983ff03ca240c2fd8a25014e3c8a460c70f060a01cc01d803f00ee148c2b698230dfe240c4db86d104c605f4187836e909f0e4c2b98173298a213c4db484187261dde4c983930d8228648ea919911564cbca4a85e12a962892360c03d007e1b946d943c58b324c621c9c393078a1b04c43893107260f143609887125201cc0388015002621043bb84f3124a156c6a181e70326230450790028eef00ec01f884107260f1436098871252148c36986e50dc6244449589350c621c7c45488650eee24942ad86ed22da2462420c3c500e601dc3bb856c8d8301cc01d803f00ee1ad46cb43c580e600ec01e803f00ee0f144208da909e615b428f86c113ea27a442e9235115a4de4508919b0af51b061e288410daa36a4279803d0d8227b46d793cb23362752360c3c5108236b401f86d5072600f43608db38c7a170a6d8c55b0dda1c226d4cdad078a21041c98073007600f401f80770a46155c2b698691262248449486d5281624748cd8da89b5b0f1442083930da61b946d498691b5e1b044fa89e91b5a28426d7c9ed13c627ec6d6c4ed33391b066d498690d8227944f795e112934d443e246c1a6f222b43b486c128322782360c63126a22fc436095e112912fc6af089be8d8318c4aea8bf10d621b026d4c9311242244449586312baa1ac49a8890912321b061ad991a878b1b8c1c9807300e200ec00a8013007e01dc1e289211252079c6a181930d8213cc2928579118224742748a0f20011b062c39800878b1b8c039803b007e01dcc3483c50ada148c36087d690830e4c49a8a0513d628a4c3483c513ee217442588372a26100c51188410ec93686317885c97e325f44bf88e789da56ba1c9c0150026067c0c583c117e20e4c46ec03b007e) (ReplayFast.packedGroup 6 0x1ecc4d9884f873e61ca420c6f50cc2006403b85db311e0d8c20c47b383260e4c4b989cd0b5a25443218039007a00fc13782af2bb21a349b090648caf190c0c9839312e601cc01c803d0b6226cc13782af240a40d22d8c31132825a0a2d6c393007a09f41798203268a42ca0c9c63f032657a43ab88408327213c39685b100ee195c03a81930bf6210437c892d002a004c9dd81910cc21d3c1ce83c30b5a13043d945ad8b5a24323d9c0772e9906a6397864d0721064e2d88841032613040d4419390821d941e1892d121a21043b2839d283e005400981930b0e240c2d6c7b30b592436039807103ce01d41b289ad132a25244bb47b380e601dc2b686570f6628044fd8983125227b436b83110dda2f8a3d9c7b3131624c44fa831102fe21fe27689868f671ecc48e89d302fe156c81747b384d2114443f995b0f661fdc35191fa90ff1ac418891d102fe24423d9d95b108e4e34356845110fe208449245ad8cae0e4c4b5896f12aa25644b1895d0b321b5c188887e835321043b283c3073a24b403a807306ca0e4c00a8013032624f40d4895b12aa2564486835b02fe40620d4c013072601c406b81a9132a25dc48a9409133906a632b85ad125606a44f245ad84d200f401f85990f66246448889212d060d6c32e84530fea440c86085ad10ed1ecea4f87b3238626ec4be87fd230125261ad9066927b0e4c4b789ad13d21ecc498492d8b6201d4039836510820e4c00b86f929460c541db86672b4123d618a835291ab1b7ca42487f8dda21fa427c6e3109d210601d89930076273c039807103d2210403a8a2b06ca0d6c466d0570e524182420c03b00e601c403a8a2b1326273c1b2835b03d2419a403c63f0cc21a52380c6350e011fbe0ca901287970c7c783403b925a0f2c4e686570796270c01d87ef12f2080c2d8803d00e601c40f490368fdf0f2c4bc86570796270c01d820326c24d3a344c3110ff10f2e46683a700760f2c37498df05e6201a1e5c98b007609f41c99345119a0bcc1d3825f0cb624b401e916707961bbc514870f0cae18fc5088a1f0c6a1fbc10185a30cbe1c044d690b5216e11341ba862c8797233401d82f3074e201cc6f403b919a24b401d83cb0c7e210449e980323ee0bbc137868890832334420893f3212253a420c8cd108225e4c8489c8908324b4466803b079618fcc018039007a601432b803f108226144c586e931be22e446a8691092225ec228994291ab00ec466892d2bd60f2a420c8cd0fab0eb432d972b2d050f2e4a88a293006190c17791f7139a09bc4c883cb136500ee466865b125a00ec4a88643139a0e9c3ea89912e564d9a3eac8cd074e24b401c803d136609bc15782ef07a21ff48b094d729261bc447a403b927a00ec2d8c7290e46213a01dc38f119a00ec17785b10d1326b44ca89770dd20d6c8b245b185de233432d83ad04d254942d883110ff21ba41e889c88b632334134865b075a54941e88978807718fc32b88cd0cb600e401e82af268209742f08689007625e446a898b0dd248b201dc8cd0cb60eb48e788612a4a00ec18887f90d3e1ba450889c9079e16c49b08f968b630c7c2d888408d13233449689ad132a1f544bb86e90dae0d6c3448706927b253c4668943074e24fc374835b126b4da4c6f48cd919a0e4c4aa807300e201d40f4895b12de0d946c348cd8726255449689730cae25ac0398071007a233449e820303d24d3c394903c919b0e4c4aa892d12e601cc038807500ee0e3c4ad8959119a4d641888935116a463cca3493592921cf2496c94d1296196c49a892d0c6e4bf24a6c6db0dba25024a5c935125a18dc1c989550dba51cc4a4c3930dd225ba49ac92d072624d41d683a312b524d636089490db60e4c49a895912b60ea448692df2792258a49ac65b074e0ec44ca891925be1ddc4df492d872624d44ae897b125a0e9c4dc492d8d82275c31886dd0726257432d979513324de492288a30de2458449689d2926b00e401f9895126a1b044a48631129a0e9c4a5494d87264d6a4a5d27d137525261c992a8926b24d42fe863112821b74a74873e928f4b8c38d4935807200fcc4a893524fa25f249ac6dd128e490c49a49478dd2210601c803f1082276a4a2c65b1ff9250636089848b7f18f42df4935872600e401f94d70e76257432c989512bd24b6cee865b292666b448c45bf807a00fc2df490982960d2247ac9f713664b7c49a48ef84ea0eccac648ddb14a4e32463cf8f1f15230623391088f8b0e8cbc9477788a249da1c9c7770f8a231c46e85e126a225141c989dd32f6080c4bd43938eee231c03a80770f8a16a446e9351128a17ec2f089d511821b5c1c986e900e600ec01f87150dc623bc4968523327215b495e89d091df1ba427584f3282a274c44992a491bb1ddc46389d50f8a230436b83930dd200ec01f954b13b2178c93288b711ba21944ee8705254a1b8c2ab938713a5238e02193da91bb22d49719378918f1f1431988c10dae0e4c37485990eee004c00c845111ba238c2ab88c708c6278c32c9939250222e445b8a050cca18fc43b88650e1e0974382862d0bc6168c4ff48e38dae0e4c47189e311de4f4ccea88a313da458495e926513fd23be1c9803b007e11443748a050dc6148c27586cf09e627b493b94150ade194c449923513fe22ecc0a48e3807600fc22886592502)))) (q (q (ReplayFast.packedGroup 6 0x25e637b99ca83cf05ac0f342d39c720b4a4bbc6fd2f3525d601a99c892e71b74c8d496f8dbe4d4a4b6c64332512536331894c828f15fc0a3496b8e2665f2126c3b10499258e36e935492bf03c4aac495d82be5bfa4adc5a729d920ee32a883a92931b844a448118cde20423c5c4250f1501ce23080728a4f0ecc2934959846a5c22403c757100d25562d28b6089f313e4c8b495381c6664a4a8c31930bd182e1d5860a929f5d548f7494d88b261424a5c6dd2f15252693494b6928760ac8284941806e5ab249fc01308960964989493d8b6e17549d54939a5c6463c188919d28d524c61e0866f291524b61c785429257004c1fd84f709ea49c4057849492531bc4bc44811862e0f0c139822910220bb2492c64b207d0db60ba836c923b47fc05e41e1923a24cc034806b03c201b4489891b06ca0d6c830492182fe462c410491d80d601a4024804b03c24dec9be49198d6a1ae42a84915888a0fec2fd491186065a3a481d2f325ea0964270866308b21314b9e843f187d0b460f682d09183130c25d862c83cf54040f3411b82c2046caa14841a41a130cb9c4811b0021be40e683528f67004c90592d48ef74e6c06e80d909d2026c3329744880b004cb6742cf81e64fd406c8459059d002e3c488090186002c20246c187ae10941f54681adf658b428f46578ea216222efd58101660a84b5245db8dfe152c2a8814b0b15170e20195128b830d24a47834c8b7f035433883b927ed051e00986710df6105c2ef91c51a6208ac94393a3028e15522d6d5752aba123c15785b92ec511ae1e099ae8727098c18882030dbe18d445588a911464cbc3e887e12386460c14199b1050e4d54193836f0862090c0ca81570ef50b9600986c919264b5a163c22f2f225e6a155c025005206420c9d0870792419a069c42f07cd01de3278271015e0aba03ac155026d01ce13b80d3014501c63fb876d246a22bc96d8574807f0ecc332827505c900ee32682ab2e9e0ac201cd2472386380a00cc01300964c8200bc03708ce10b49fe40158c561242009c0131316004c0c98991002a18c44a04015802e0bbc00989790726255400a8977073e064c4c892af2d01005e00a8193002e0e54c014017802625e41c98955002a25dc1cf819313221b54956893e802b064c00989910daa005c00a803b132619841c9895512f2006445588a924222194aec83b70d1a19fc4c18039254a24fc4bf825f05e6623cb688911058e25f200cc013032626449bc8940802f004c0c98991003226149f98016807b190c8f440178326004c4c88979131600644c286db002a00ec4c9866107262554039807113064a944bf988f1222079c1d290ab21090056009898b0326004c4c885e10032261401d89930cc20e4c4aa807300ea178c1b289890dea61e4420891126f2228c8e18015293e25da00ac073002a11aa009c19300760e4c039807100ea01dc1b2801312ea28c451589cf06b6005c2f0801924d616b49bc8953114622bc32191c30ed65a0c4db8039005f0bbc1e94017807628ac00b86c11431005e0c9803b1462273c1ad86dd072625d42d6937912a622a4451864310ca470c38396830dda26dc4fc803925be0bbc49c83a51b19004e03a807306ca195c00980170d82270a00bc0170bc201d403b85a90bf600bc4ca95d90d1a19fc01c8943102267ba01cc039007a4dda017c6f5005d005e00b803f1329005e37c866100e6005400b89c50bb62104235c3b7251e0c54b8a834c802f0e4c00b80750b8a08c4100403f8df200644e1802f8c620e4c4ad86dd2f2a0e4c4ad8661073a0eac3aa89190b02160c5f889ba803300f401f85c0802700f401f80190b8201d403983650cae004c00c802f002e0e4c118896f142218c410089ad073e5e52100c6f9076e4cd2017c39312de198403b85a30b7e1bd42ed8a1126f222ac45187d123865e9cb41894f135a190c8f483b7251e0c548f88547069900661c9807500e60d9432b801312de00e401e85e10d8228449a69379129e228c32191c32d0626b413795d90d1a0aba009c6dd00ea01dc1ad80190b5218c49bc88ab115222bc99787e110ca1dac23585e10bf61c1ca4a97b30b5e1c3435486ab0dda0804217832502b2170c34583cf07a60e74ab7801330da1604ad789e080270e4c0398071005e004c06b81e71e8e4ec402082bd0fb5170e9bc88af0ed6289c3b2446b86b600649bc88a910ca21bc45191c300e601c423581e7267511ae1ad8661072601cc03b884113fe25b4b41846b252615b44f893610ab6417a00cc03d007e170c2e085c306b619841c98073002e006403a807713f61a044208231141a623c20e856d13de156c869910a8d030e4c4b5807300e2079c49583a520b20f3c3ff918f2d060edc4d245c380e601c403a80770b861b044fe45c386b61a041c985c30d8225aa340c039007e190431e867f0d02275c88188c11e15170e36e85e1072601cc00a8017007a00fc03a87b3122a16fc2e1823112061ad435d814d069d24564f7890da9fe4a92481c393002e00f401f807500ee08c42fd85c30d6a1aecc3b47b38dba0d6c330988f072601cc0388039002600fc06b81e70f6616fc49583a520b6419c77392ad1e8e1a2c05f882d20b91ece03a80770d8217ea32bc1930cae1b0450a4657832628a44e6835b0db201d40398365072625cc2d689510cae) (q (ReplayFast.packedGroup 6 0x1cba6d4c1951f1936266a190309aeb03cc0424d4398ae290c0be8b3c98af05fc0bb8a9e97df16e4ad84a0984c628225f6c04b009a0d2234ec69d03ba075c078808497d70134127808497bf13b49114bd783e60852433c8d510ce460a5e2c5ab10012ef62018d74976300dc01a80311df52e8e0be91be94bf05f443f494788062f32431d6b72d720642308c2630c7618423f1d18f24ea05f4bc385710c1e1f8a400cbdf14be2ef4400839d128e2fbc1b887690b22218c5eb855b17d52e562f086e930e1262686190f9063e3eaa400cbbd10022ec44a38bc517dd20064008beb0db22e8a400cbeb128e2fbc5de86e917462fb45ca94c502e620046a18bd728f6224cbb98bde90032fb45ca8bbd17460d6c4a38bef0dd20c541e788010ffa21948b097b513112fb65de8ba306b6251c5f78be98dd224d61d38934979f1784c384b0d875e05fca004989a50a2fa24a3cbdf177a251c3ab8bcf13122e545f68b0d245e315c5f54bed833e0e940f1839b20d12f3e6c48da89313251c3ab8bed1b122ec418a8db51b722f5c2be8bcf08a6262436a8bea9b7336245d88275077660fc0b98db917d536d66c497db176136266da8d89128d36e627693b7283136d65f58c57161a0e844a3874706ce05fc0c68daf83c63fea62bc5810b062f5c5e7855b18ad361eaa894c6928f251caec8bb0928f2f7c4a38bed111a2e5437c934307862c346c38bea928f22345ca8bbd073e2fac36a8bbd128e1ffc1e7835b174536b61db92b69b530edc5d84bc5978a2f5c52f886317bd2f161d186f10e7a22d493a8da890c736b445a9275231e218c5d883a302fa6044bc348639b5a22ec3b4859309a216442ab88b524ea350c96f8b0d03c605dcbd685710ae62fb4275844d08a21b8c5e2864b0af2570424985212102401408888629a870ea46a14dad81820ea41d18b0d25be2ec26d4cb7714bd22962c988a50e3936265de875717da2fac36a871b114600e49178b0c9b0f365c5e284511b0e36242b94d978eae4eea6c4c17714bd361e4269247104e2154a2e9419179e2f5c2be959e9ac31b4428e8d5587ca00126a1d2df16190e1e18e8185070d3396088818a8c5f05dc3178572999b3ec418f90c69927228c38e4bf18cd609d41d9822f298a149c92e809905d92f8e31b921927392d8621783ea878b0c441e248878432221a518c5f131f9104e1178412945364f42904a27895a1612512c6ff0dfa4802511c63f0cc21d5c34943fd87fa1b942904a21ad4a5c1a4d3c0f12b69260e8b180c08c0f0e2cac286cd063a279a302c6070c0a641a402c9d124b11e0634f86a9130503061b8873d0e7e48d4a56400982461482003c2372aca1e1c060800700121e0238fc1bf2189104e3349505082603541df82ed04ee09cc4f1802d028a607a355c5370b090dc638f88bb0fee438c39e86f125760dc4a5e92850d5628844d38d551ace2a8ca62840d03c660ea355c8bb0fee438c39f865b257652f43558cf9183e149c65546ab91761cf43fb90e30de24aeca5e880507a20bbc35588ef144d1aae45d8a2286d71ac41b5437196c21c7c45d86ab144652441b84a23934e52f42d1873f0cb628a4c118c34934f52f49429491188d1aae38f8b61117652f494282b706e21aac6b38aa31446608c1d987291d251aae45d94bd0e3e2d8415b83710b46199431f880525761cf439f86a90c0e15bc92388550d561ca44d38d05304632aa355d185144d0dc645d94bd250a1fdc95d873d0e7e1aac304837102fa28c4579471f91764b9445d94bd115a4a1495d873d0e7e1a7c2fe865b0e3e28925b0c8bb25c928c65678adb257a29ea512ca251b1128ae5318a912f262a92514c65b1821289e66792bd198928966b48c49257a355a511caa3230a311a50fc39f1ac128660be93c4942b13cc4f54a11b17a4012507c24930592836387865f254d27e6ce789e289c7138cb0045f5a35e5b2a113c2270bea631a33ac6e30a45133e37e8669306a49fc20b9499045a27ac36389c308c25084267809b0ce927aea4c927f049e08b420b86fd0cd260d44f5854b325a05240b189b313f2133a3b0c0450ec22562504d39d02fa5e0a502c0a702fa65dc1b74a018c761f4492880a723910f8e22d83e293ff04c4013820e93fb13d41f149fb806200d401b80331f3a3b242438f9a8fcb1b743f248a18ca64952435c8a110d64eca3f1c6b106dd1e1619387e3050d16ce3189379264600d401b86db0b6510060d0810b0f061e6c3c2965a8027004c20049f98026499a4fbc0131d8127d6009960693e3004c73549ef802639524f6c013235927ae00994e293d3004ccbf49e7802665224f2c0133231278e009952c93c3004cc2949dd802662da4edc01330a9276600997e093af004c98549d58026472a4e9c0131ef527460099424939f004ca6e49cd802644524e4c01329f9271600994b89387004c9d149bf80264e924ddc013274d26e600993a087c3004c1f049b78026324a4d9c013250d26b6009927089eb004c27a49a58026496a4cec01323cd26660099046932b004c857499380264732016c01300590216009808493231c4c0c6498b8e2263924c4d4c302e634324c2c76710d665b2206c0130819260e9e685708cdf180c30492fc8ccf19bc333823092ff2234a214731acb21cc243ec013088e21f24becf57034e3f6a4bdc1530269) (ReplayFast.packedGroup 6 0x16b632485ac802f03ac00b43ab8dba534a165c6fb13c90936165824d07560e9465750abad4a42aa89ec3a1332944560ed97d1022e00b2815d3bb2d8936d635b8db49f7754ac7b84f1d9f7640ac0ca8f1ca217647c1c845f59ea23e4c7ea8ef10bea22120c9c19320a938fe387838f1c7d42ce312861d099538fe85981909b9f38fc6e751098d764892881c71328fd436e389837b13ea1b427b7d0551eae03948244f6d9ede10ac7b650aba156476a262c4c51ee266fa364c6c90d9a3e3a86ac04f005a13d41ec8524a1a71b94acb4ee79dce503a7c3cf8720c53386a9396432d8a5a3c22c991e898b3dc41578623098916962d285a30c4a1874670434593c66172180c1d9068a075217fc30105fe0212867c04b03aa2312866c1d9067e0752402c8052341431e230971e9e8301340fb8e029e5f47fc1a64ec79e5e3b1c0ca8f40914f008c0fa88a6a18b039c0768f5ea16354ec0ea41a983521b8c1ca41a983520e52757c23f047242c274ace951d5d43060b690c4a17f083c31650b98c9e47a40c650b78bba5abc264437f8e920dfa824d0551eae3f6c0039048a16b0c6c01650b3945a54da857cb19166a2d5c4a58b26a157193c14a862ca10b1adc36686cb137537f6cf08dfca0cb0124ac8809113491c36327870d0a12124282fc1951e31417632782b08ec3193c13682ae83db07b43b0503581ca40d2305c4ed0c153f4e16b920c822704c40898fd2a0b7144c7c7505380de01ac2b6502d8d8604827fac2a5281d3f2e14e97e49c8b08fc7224f459fea3d140d08fca9f7b60fc1cb4f1f9f7a3c7c0ca902c9f3b3e7428584fd0a12387c3684f9d80a23e723dbc7b7146618e452547b79492290c52087b71495413e947818ca08f3f540d38f50a07f1164968503d88b2192c249503582a6001a00ac61b002940be22e80a2a03340947d981951e2d400e30a862509193b961e4904a9db7185431284949c0726b470189fc9c6b56fc1c38e34934b1b3436589a49d37010c74d429f853e4d8a6e7cedb1dca42cc12090da8bd317a46e7400d8f220032102c0832ad900363da812b001a041c1028fc69aeb09646ba5001af6213d27ffcfd52102068c8024ffd80fe17027f8c16f2c4615b27ebd5f91bb53f4e8f1984507293f46947839485430a3c150862c9f935c740594fc3877a076a7e0c43d083d0a9614882a49f3b551c2474f9b82621be408a4f8f82d24f824bac31f12e91c3632784928e171c2c34f870c9f13027406f47b3862e1eca7c3d0530792420a7c2c2e305d20134315827304ee27f27bfc9b309913dee1db94d0854f0a9cb854f718c3260ca7b5c6e30a4927f64fe802c9ea73b147c54f4faa36094414b940f0da13cf632297c49da300cc01b80311da13b76b6f952b1db93a6e0238e9a9e77109c2168ff09d773aec7be81531f113b6e7728eda9ddf01140218fc89d633ac407680e91ddd3b26019803500623b221bfc37f0da13ad6b068eb510013cd67aa8f351fb13ce622c84c89e6b069c8424f2bac86160c7304f238c3666f277dc6f90b81269609089a49ddb068c7fc4ed59166654c9034c2380863b5215dcc2305763cf40d38fc09dcf01b44f14ee5848a08f41218e3f217d3b6e71f8eda9dbb169c3684e3f846657dc71f4edb847e091c85c45ab806a16ac21891569dab01140208f349d83010c7604ec5a0ae0c7c81b497d92fa421a71bce370aa13ace7598f849d8301047994ebb82ae05447e64d75809235d275bc04d01093ace7be81a11e553ac677280eb209d3abe7a280e31dc93ab675680eb01ce3b12756ceef01c63d3a755d0091eae06847ed40b5888202d2234d25308d102d607d80b49d4b19acc1a4ea384ee4eb41734ea1809e10e40424e9b80823ce25e2c27f17893a5607280e91d893a4e08381389cd705640a88fd2816b5adc05a4e69810e57c2733c6413305397e44294e12a61397621e853d1cb7058c2b64e59806e4ff272bc6c90d7a0d3272ad70533cd39261fc86969c8f1b1c35e815f02da153a722c42d263938863a387589c3f1854312849099bf337c7108cdf214a141428c8e1f2d911e3624e969f0f1a1e2a71fce3f1c8a091411b90d49c8b38fc866823b21b538fe11c82470486433a71ed5570d8138de0e2854a881714acb3e84cd081538d6a32802c93c30c544f04e318df61542714d47714f10aee61181a503463cca003c2bb000d389e54b817f1475388e8038d459a8a3d4a70cc1bb29c9384e7e18f7f032a3b52703c1552a5138167af849d21d51fbe3f78f048b1f134c2c7885910ae219493a994b0e11380e1f7802c9bf718e412f84530cba37ec43b884d11564ca435191969bf71ab435095d49bef48ec8cb4df589da4fb442e47d78dea1f5a6f6c17f248e470ca249168924311444904deb93ee25aa6f4c9ad249910160b580ff08090b9636682e49bc71ca48044de18222536a149c293041f07c4107433188660cc26efc6bb0d9e14726edc6250c3a132206bc021028a035a6eac49d2e021e342034dd382ae0c7cbf74dd18086559c06180010ec511f607881bd2cda12fcbe6420d88fa03ec22081652df65604b138085004a08347b54dcd81f61104b6a4dcb935a5aba6e1c3a1104205fcc12492986221b744944b77b14a2dda6dfd45b298d36f637494309b771f4c8c446718ce266626dcc17d06de211c90d4db58c2a))) (q (ReplayFast.packedGroup 6 0x5ffc80a4a298c7e1b8c397868d0cf61a44253870f2ac24ec469881c91fae5d54c8696a7022214945149081216e3eccb8983032efd34c615584a72ac234c47d99080a6ff3ea49d695610e524dfc88ac303072134c606a911531fe397469853ad9f524eb40e5863f0dc64edc3979561269d4ede7d493ad03964b16ab092c4a75b3ea431f86e3275a1cbcab093b121023ecc06a926307214ec62c2934ea75b3ea431f82eb2ac215e439491ef0ada058c97786630d3213449bf80d524c64eac5ef537f9f66421a977c58532ce4bbcc5c4fb3a6fe3eca7d4c2c52ac24e943ac837724c24eaccc891291f5242a29d5d1ef27de064a9d4c5851e3d40562c290a49b5736ac2888169202a12329d3c39720f14e963ac956126b544a62c290ac9b6763f46d9867305490a2614483489f4f1b8c28687292252231a30cd37f1f4e18629d1c269073e47429d0c5790eee2afa5efcbdf19fd4dfe30c98a731754df633283032f6d4dde4478729118d4d9e693984d186533be67f877719dd4d8e6058b7718654d86664939d1969063e605818f18654d6e1ca9078a6b30e3c39a4f959f2a5ee4789503d8af240f2894c70f0af213f405c96c5145a44a29aad99101f25704a9d5353a606589a666cccd21f936a67fd8da91dd507660ec833303a94d4614682a1118d4d3e85293498e5241d2894c1d92d92075287fd3d126f22b825efccef17be2eea812ccff1a22063c653501bad1e231a4fcd7d113f14056b70931c9fe70f2412193228c33329c68883ad1835169667f91bf1a21132e263843d0b4a0aacb548cc30bae132c30c8ff28c5318a42654fab880637d2786d01b1f5606547864fb3988634447d3c39f19b93c5e4d989fc9e0f3c1c7d381952029391687f91291fda409488f8f171f66054c722534582fa33729a0c17f18a54cee5f69162a66b038ca944f919cd63e4286ec31521b94cae2af85591a094a8e35b86cb2bda148a70fc00507ca387a889c4f5254543764e8838c9e473c8c86e50c38d6e1b343658d609e473c3487c91131f563c8c8614ef98486091487f43e397da0d348b186cf07c53b6e5da855b17593b3676683cb1df1272e4e5855b138117e600283e51db517de2fc85f701094c8e04681a51b8d48ae9159206a6432674b54531d8c32188434b531b8a3e1104a2544c389865cea98cc61b0c461a5a772d0691dca415a823d047210134ce3bb8d32a62730cccea8c40a5af0ec496b530f8dda3592984c07b0425177e08085de9ba305549844003aace37443b1878700065422983c0fb260e5602985ca630ab6296a984c15b1f9940ee01b80352075177e2ef82a1260f508c24152fd88a6579a97dc0fb2a754bb61178348a5cb461419447a78f4e577a6cac6391b294b6e36c88b0a5af1b54a4d48b18dd222c438352d5ac8a024cb0b52d39faa424c295909ea5830c44c2052af89da2372954c4a124cd4a9e18197d2a5130204a97528784da00b293dc759226549e693c941ca4e3161483a526b889a15da934d47b1145499e3ac9078a4c333fc68899d51a1d49765228a490bc6291a92dccc709a632ea342c6790d09494e3219288a487186431086989c6700142d589411c6501de03b8e029fa75a3c05b9581012e132a7d4c57b0a12625278fcef30a1a429278ecfd327861a6278dc2951eee11cc3164f03992233746218ec786b61b642d846499e063ea478f8f1d1e363b1c1e482bd093a1922916c57f1366138a7dfd0311e5206547df5219983631946889909194d40a60578e029f6f120c34c4f1b9f6e40a40ca8f1aa307549c07a848e9f2b34d40538be69de73e547798195200d3c8e18f827f1735250e4a19060983b191cbe244958c8218ac13d8f23092a139c8ed4c17892619e43164649983a192460b4327916e1f8445c932f0406460ccb98326a3231ba41d18311327e45b247ad793232252f23bdc31511ea0d3207ac0f50ef5484e5968b4f16f22dcc7548b74a41b1984bdb4f7382de4c027b6cf6d086210947b948f582de5404b11899d11e91a16342862ca40b1774c4c92089f7701ec2d693cf1f763e728fdcf71055e09c44fe5111a27e0f2488851f78896111c34b51f3888e5d2a8f7c44b088e1a6a8f3c005086210947534dfd803a006c024804b03164db46fe88c4a3ab0ea4841431b86360c741bc89e6a39f0c24185808493f327e41a651cd877a628a8e5c84732b5472631b84d3114947161d183a7162d076e0ed837703a9032e33280cb291546bec9083a30182629445a856f25c64b6a8d6c6413199467e1cf995aa33b4de431899a11155462e20889e49b4749e493d871a9b3f134ca7a4d9d8fc60e8c45a80c084230af41084d9986221bbc3fc4d958c622002414c60328d50e4e455839310510b466d18d991b2a36741688d9ea31366ec1a4516b84a2503a7f9c62930153f9e5a7835b16593f7e2b4856b2d6d3f763cf88849bab109c6ea47ef8fde3e927c1c3d7084a10224bacf831fce3fcc7ee8fdf085a25d2005c88500161e828b4d53122cb1e3c749c79b1d25458e4f1834ca2af05bc0b18f7a89630aec25984b12d1927c60dd89f093df09cc4f746c98d761b22271c66309c5454e1d99212846b08d4a8150b382a256227ebcfd721653a4e0a88e929ef71be47bd4a0d8b462832103c235040d2796331996089f3117c27c42c78dfa0b1a324c57f32bd) (q (ReplayFast.packedGroup 6 0x499239dd4d70bff22d497194608be718dc3188cb532d23352146c28d1ac617cc1df8d7f1a1e0e543ac93728be735fc2968c40851b17fc1ce85f3077e310c134828c8bff17cc64882c50be635942ff8d790de61cec6b9863d0dca204445487e110ca3444add901730e12046a6582c48f0708643b3473b9d5234422ffc0c70be60b1436a81db0b8a282c2ff8c432e5e104c39d9859281a1b3c6b993f3102117fe2f98c91062235949a298ed09da01c22f9c5f3073a0efc16281db0bfd1cee36a9859045e5ed4c9d889525c620aa2f9c73b058a076c1ef85f3074649822f9c2c50daa1e0a1efc6d5018e1bf4c2c954b03ca08bc75285f33276104ca06841907be20ac4548865102120ae9bc87190c722002408d54b0bc26324383852306aa4bdc97647838f06180c50c4783af024914188865319151cee16281db0bfe0eb498945ff858a1b54bc0831117fe3204296c65b17450a3616286d51431031e1468ad5018e0b143768557245e160c564852d1f562b8a296c0c70a5a501c8ab856c8a5b031cc70828d153e031c56a82c50aae2b9c36a83c3245e160c56484ed15624f2455f85ff15c6501c296856d14ba058c0b7863925da287c53a45ff8caa100cb8c88390b4b5694570452d858a1be456a84ed0daa1bb4a03846b0ada29d40b1816f073e287c1a6830f0bfd0a3e4ed8804851b0a34c7080c6851b031c17582052ac20a3414783bd0a5a19841b1983f0c3609d413d84ab01b647dc72d81d28a5b031c14783bd051a1eac38882eb20a65584137838d0d861b3418e86c90cc237a42bd94df111d0a3e06383c3051d1236a6f8643053a42ac78d9242851f0a3406382eb20a60814ab08363051e0e5c246856d2dc2501c1cb848d0cc21c4491786f90a5a16944638e0f123916967078c4c8a5b111c186831b23ee4c642968615060112360b181692036074a147c0c70c86198414690532ac248bc37c848d1f820a3c93180cf10220c0cc9d81cd09ea47dc2b6816f02d20d34b8783951e825f4a147d561018e0a3424686f9245e190c330871105d6414c102831b02c614b42b691f7053a0a3c70794df2b0e41ca296c1cd02c605144dc891d06e91236917940708d615b40b1816903a63cac1bac395118d0c0605c91db260e561c2448641012e1232146c28d018e0ef491786f92d221dea146c0c707860aac063871105d60b14330989d31220d8c37c828d2d225b1c18086eb0dda357a146c0c7058a05cc33082ab0e220bac1028557313a62441b186f903925a44b63837506020a34b968d6319922f5422997bb14050a361468d511aee13b422984030a5a4fac2bb4301ae3619fc18043758c86498c180831ba43e1702180c5a32a0a5c6cbaa899926750a3627686d50ae2212c91a8837115a14b48cb894717c1031e162855703b6031c5748ad5051a18fc1ba8ab1063616948af9839060116961c78a8b14ba459ca628a7486372ba454f83a3297a22dc432831a86eb031c56a8ae9058a076c2ab8173156251ec449831ba2da2a2a180d3a10cb629d2146c0c7058a2b9c56a99d515d1031e1759561018e0a34180870f0c7e57a48af95c10a1a3e9c4638585017202cc3318a2d2d490c06146956124cd0a3606382eb20a60814ab0830106ea1c3c31f84c727520a341c7830d13ee0c6cbdf428daac2031c1808375098e0e449d4870f058a076c2ab8303145a0a347d997470b4a063c32d92190e7622dc432916d236631522d2c1db1aca337469a8c91268a13b4c9786d90622601a263c63f0e1e3f2c058829d0af24eec04b86910f4e35542464375898e0bac82982051f960a741cb89e906190c0606382eb2ac20c0438987830c7e0e3c26f93a90cc647dc2b6816302d2223c9b693770d3216941ba862d096a22440ea44df8c7e0bac82984de8f070c04162956124c21d641da93aa8603031cab083950c7e0c049d4866323ee15b40b485d3a6ee4d722d2c1d30966075a180c3950c7e1c3c17590530602137e05c91db284615e401180211b5601444f3901486030e54371870f05d628b414a83010af25d1c80a4301ad8a537c331858506024334ab590a4899712042bd44c78eb24d7428690a885131b54ae694ca83b71ba498740c785d608140ed80c7051248c4255c27532450a260638187030a414c0ed82052ac2499c31f915f0a1249c4331923723ee15b40b1816f099656fc01682891e2d031e0ed9561274a1b8c31f95e924e212ac348868d018e072c0e384c6818f4e9431f81db2bd212ac34682eb2b8254ecab090770d2249c424c819f20d23ecc15b80d51d5a41bc21a84df10561e0c0638f48895755840ed84ab0997072c83a44aba74a18fcab081db22be0bacae0953b24e2198c8fb856d02de142425386e30e1e41a47d9978d01aa635c92597c50c4e602c2e9999709a23b945ef41db85d6414c10295611f521c3c31f84cb13ea06141c7837d03b60c3425582bf202912ae31f905313ea0814175838f061a0df40c2870f0e5244a415fc9e7045216fa0edcfa909963fc41bb837d20a627d40b9956103b6420480a9051246e250c60d82bf0b49076e31f870f05d615e439491ef0ada058c97786630d3218b4255889103b5132e7d4863f0dc655849d68a290396071c698872f0d221a349d884c78556131c26586fd198534c651481cb258a3ea2514cfa9275a4d54ab0937f1452) (ReplayFast.packedGroup 6 0x1974329865915c62b242df822b139d197627686f10e724e8445b88b50fc249d42bb81732f7e0c3cc3092ca83b7049c54f8a8b15d22b543788ab107461cf427688b525821b64162418f83b6611c0c741db824e2b9c5458ae915aa05cc0ed8a5d24d246620edc12715aa063c27688ed13ea1c4c0ed817315d209bcba392fd1591076e0938ae715161b7456a93c9157d063e0938ae715162ba456a8a9f12522ac2093c127031e309c4368a0b018e076c30c89e918862f9c68882f304be324432593bb0af2251c2c28d53058a114c32e835b0e0235cc50f83fb27a2009c28f868d27d243620edc127031e309c64881732fce049c5f38d6509da063c6138d1110da031c3718579128e354c162845303b615dc426884b0fa21d2c43298710bc24f446b997a7338e310c39d8d78984f049c6138d65031e32446199846987b0c54c224c339afe2f9c31c946b1146491c616c4ed02e615c2613c1271922063c137812724b235942768d7f02e615c460dd23531dd21b6093818f1aca306c5f3886d298a344469a84511aca13b45f38c43309a1f2c923856e90db34d40b984ed10da5faa60dc18f2fce049c0c78c1b0af634d41cd8f951a222f9c6bf8c9107364b3cc1c88ab18861f44c264c1b824e35940c78d3509da35fc1378c91259e228c9238d312fd52ffe4fb83b93266179c4f447dd8f56279a3e7c63504064bcc97a85e105de1f3ca4a47d38dba36121e2cd6319b2354213dc65b25e1049e0c78713078a18fc09397e704f627dc13a83b912aa64ccba3844d0bce27a40b987d30fba2f546a08659058a64e445b88b50fc249d42bb86b119021b641ad88b10bc24f4446a8d5c8fbb13b42bb923511764ecc932979d1a991f4e67f8cf72bca1f7213dc18f078a049cbf380c704f61f4c4a3d30309c218fc38986e3277657042bc83df207a5ef44a697470f4e22644e88379235a17446b047d3b16a1f4c4a38bff1901251e5ff894718652ffec5a92772ed6114c3fe8c2d17770e9c8db47d397aa61245e6427b831e0f1409397e718ca306c67f8bbb0cb6097c92a88b524ea22e43e884ed17761c4c2b791bf10ba1804226817319ee1f4c0528287040609ecc278d0a84f7138492a88b7106e13b4378827b076a322a3e9c4e12079049e1e2863f031e1c4c66e87d313ee1994c25863f077227dcc5885e707da09d43898c27024e2ffa613c63f13ee62c422692770ca6196461383b90c7e27dcc5885e707da09d438982bf0b0a348c61dc0a71451309e5e6852717c12ffe51482bf0b0928a67948f270e523c523e9cc730fa609745148c3317262ffc61384ed2ed618ec053845124461f2c142828724ee134417782030ca64c6461d85f1187928a632d83a70e7e22e445a88bd0fa249d43b58a2909da4e348db8bc28fa734cc5ea8d2718664d9c12f863b08a2196c1d387d32e6245d2699c6f11a6622d493a8d559a62486a699d8df1726309c92c8173326d33be32d877699bb063cbf383c499ab0e3c9184c739836196c6774a29a6ce2f521e2c18f18e60e6c1e28a2917bf27dc1f683b9326656fc2f389ac945331cc0c78a29073633546b192d917bd0f16639818f073615ec1e298392262495c9544c7398e6063c1378cdd19aa358c620865b237e34c60b9925899bb190c137871313ee0fb41dc866506065e84c9d9395135a07bc15787591f6d33562fe8cff18664b74cd445fd8de25dac451871d0bfa4bc2639c18f19ba0f166398d6318821bc432d83c498e731cc66a88a299bb15ecbe18cd78b0a1d648aa4cd5a2c2491cbb58cff1a4e30cc66b98de98e752c4a308c72943f0fec50f4c8bad1e5b5c0e9994d0a6304cc2984bdfa8f6228c75c990f188128a65f28bd50bb22e8250fc6e52f89268ebee8352933311646f54947a2ce0b123eec4ed0aee11342298deb19ed18661c792988bb31b74a0e43c5a5e234ca146c1d32d8a4d72112c355262d063e146818f19920894ae083c50722332466e870f145a5e84ac7844d285233021e2c2c5194e33743788c0b1f66637c45e876b23023152112c18f19ba329c66486f126c248d445d98df1816268c93293b31546104c660418f851a031c162818f1aca4d142768d11044a57041c88d6509da4d1418281db0e1e324418886d932c60f1493597a0878b32446888fb31e0617640fd87f323360f146b94225860a1b8c3878d352fd621443d7876d22ba60745f38c431372280a0c7c28d058a076c371870f018e063cae08579072228b48d98619077e5e8439d958f3276179c22e858522b608a411284f52226380c28e92f7022204bc1fa869c8c334d8c90c418f858a063c30c8c8116ee319230cc1db062226640be8891128e33fc5ea985907461f746ae418f851a0b140ed86e30e1e031c51686192366280c7d9818e94070efcbd0993b24c6179c11480cf01aa13d4bf9851c8c330a344dc8fb31332186481249b98c7e19941df830324c65f4c06580d50e525edcc888f5a9333076c7d98689031d251e18886d9128e349c5ea8d5f08a218ec131859b0ca658924a3c4ed1287658c90d489182fa36e430491be90730c4436c9962905730cc616881182fa336239dc6fd03ca552c7528413087e470420c461996ee32021efc6bf21850a3630c83bf051a337466486f119b60b141ef8811154518661468c0b19ba33243788cdb18aa186439d4811a5ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc20bcc6d90dd215840bc419b99da11444488d0482f3067c331870f0c7e1b8c0cd8557014e1ca4c738f29033a13ac35884ef02f2495c77b4179814e18ec0cf8ee1050a048c97b8ed902f209840fe8784850b029c770863b08a2067c9ae867503720f9476c846d02f2209413081fd1b750676053863b282a488c9ff87cb09a222d434c873905de1824142419b8aae029c31d845107be612c0ce84eb09de147429083e502464bdc2368ed7103e20943f087af29d6066c0bcc17902f6606a0cec557014e18ec22894150f5220740ce923308d91fc6131831102fa1fc41b74891a30a4a644488c18850f031c0ed82590a5a1bc414384ed1053505460747cf8c7e1c3c73e87cf0e523c923e7c3df30963c82143d32b0aba156c4e589c719e22efc9ce863b0eee13b4053884d0c12196c91187d12ff20a1c26d94028a5b2f0468e8c6f1a1233cc05386ed0ab61b649ce863b109a212c9979251106e2194a6095130e0a0f941ff85e127b2610c68998f71a3109661cd87591d163a34899857b25ea4bccba382590bc20974107919b0a5a20a46318bb90f9e3402414c6f118f6320436c92a509da505a296cbc118de1f3c68941db83b628b438788290cc6031c5fd84592b1e49346218459145a198c926870f2b1e14b4516870f2b1e1164331924d0de213b4a0a889319161b6495285e12b820a7c8d64c8b995646d460f4bfb83b620a4bf38bfb19da32946828c6308a20c440be86e90fe263cc7144bfb97f6319606a8c4f877e498a5fdcc650a5b313c2968bfa9123196c0b98e2883b720a43ac81db25ea0c0c4fa8891188734146218c6293eb1384981866304de49cc4fa8e1f053a64720edc0c70eb24e24414857b03b631ec2ad9151270a42a2414c8291a3a31bc68486ed2fce20e465747819b1e1f5c276817d0e361e04a374c818bfa31b263dc5fd1a3520e6276817d1072486a5d1cba318e71ddc65c4c438dd2310a448cc73189e31b444886a52839076e6838c6319da1b7431b93c725e2076c32d8ca52f863062632cc7b18ca300a63dc6f10cb646cc3bb8ca098e717646568c6586222242621cca50d123062504c31114112fde6758bf718830c441318db8986705ccc1c4c1b87225702414cc1b1051309e1558bed032205148b148299a3e32bc6378d09062205f490d91d7246a0dbc4568828983709bc66a826f0e260c1468f8c6f1a121b749e4974719e52f9645192471aa9287e05b99810171282e0118700940f0d4c1a69623133927be88890f493d3223c1bb9080939f198cb4793831fa525be015841c92571bcc3768d8a900b05cc4024421a3821082298c3150a611a9e12f84530d4e1aa4356917332551a9e22993293182213435391049253186c32199e4911705ccc2344a58caa12923b3cc391a5e61345ee44a58806209c3a584a523461d9a308c611271921b675c94cb29622f22415c82b19fa31bc38c8d089057368c63085d919e920461dc89dd32751f5e64e86dd1b1d1de62ba8aa28c236204c2643c588a20f14308473b92ee362a357cb7719f115de37685768d4309a41d69520878b1a841e246298cc6537cb6286288cbb347469e8c4b304213b4423992e8be71ba43788cce8aeb1bf475284128a63079429894b486d764841d1807122fa485c1b543c58d5a1a9c35799630ae9082e8cd941104160f122e6c6e929ad16968f6841e8aef13b40be883910210f16327892a818f031c1b180c70b4a576c01e8ac915aa031c2d284530aee2b8c22984ed077a1be418a922f078a30f22bbc3bd058a1bb427687d715ce1b549e58abf32d22b842cc93791152228c4459247061e15dc0b998448b4b00f456a80c7153e173457198e1058a1bcc57386d5156213b49e48abf1516166c75485a5024d173606398e1007a2b9c01e8ad5058a1b5437684ed27962afccb48ae10b3218c43bc8a8a831f0b94c3d403d807a638406341278db256ca01ec03d024e35dc0c780c7077a358c276866106c61be48ac83151aa230f422983c582e607142bb865d06a5063e093803d1aee031c66d817d1ac61bcc503866107860d8c6a8818f078a0b1422984030caa2134413874b094a1734ce380bb043235c44f782ec824f031c37c80c70be60b1436a81270dea3322093c0c7058a1b541b181270deb4f3411545bf8dca63f2093ccc109da4f34994403d818e0b1437a81271a1e323c1ad8d630dda616c2d1866107860d8c8ac873b062a4a6c8a99845188205cc0c285bf078a00b427a884d109646843e888650dca61c46b885e12f4e61e45f283dd00791cee0c78cdb08d6552cc2c831117ca17844b78d70824f031c37a81270be70ef4ae982c5062a61140b986d50e36228c92385730ae2114c2768d4086d70dacc09422b82fa076c3008572824f031c1b182c50daa08ac38d80c706c6228c923812718f6217464041279146470c0638661313a0d8c2d18711024e0c44bce954b03ca0f7433f862d04ba05f41b7422b999217cc115471989da306c99447018c8e287a32ecd7b109900262758009064916feab7822d038a0d4a115d5e11981076e38c88a3248e05f42b985710c1e1ac46a7418f9ac6336c6208d0f1aa205f427684532745049e8e19247062220ac0be98ec818f049c54581db031e049c56a8ae9018e18fc38788ed15620b141ad86d92fce29748b38a7513ee09d41f698b1089a) (ReplayFast.packedGroup 6 0x1ccc69e41fd816e05e40cd82c70e6607f239dc4d31b410b1e0cd80b70f520b1c269859310b621644138865112e45bc39d42c784d634f42ad86ed22da226c1df82c70e9664ec3c18d388f531ccc6ac4179816e05e42f9cc8918ba1f8c42b9419193905e605b819b02f2334c6b5835b2b820e442f984df909e30e20bcc19b016e05e426f87338dda08aa26fcce909be0c4452f45f3860a1cca0bcc0b7060a1c3c0cd86e32b8205e41c844df99d20e7c62542f58f4225ea05bc63f03361c3c05b85f30fba0bd426f898118e22ff4228865b074e1cfca7a83711172134c91a87d118f215ccc268173173e0e3c137860689bf0bd405b85f303365f9c26f83a70f51137e37884df18011ea6378873d117622f43b4876b28320f4460082f317490bd605b87dd0be618fc38789f707da0ee413a98b1100a63742f382f518e21ea45cf42f58be618fc3ee80b70e1e20ac37884df05e91f762f980b703361f7440e8bfd190a196c1d38a79117a1dac2bc998b236e2e7a40ec6f10af2662c27694150ffa2154a0c8c0117762e923eec5f30e332f7c1c788248be702dc0cd85f31b3a314a2f9c6f109be2ddc62c42f598ea224463e4179ab1e161438c40b783360bd42f980b70fba20741da988b31ba22c4430835b0dd224d44b08965172264dc0b9929902f2164444e916c8fbb18fc38789f707da0ee43328275316211342f387dd100a612c15f88b18b0a28a40538bcb11f62f62402c6650c7e0e3c95347dd9a5653140b98e290ca6196469485271a411ea60539937145205cc3ee8584816f066c17a85f30de202dc11588b1076a276cc45881f0dc613b43bb94150cb6194c3d48b97188e457437e8804916330a4c6f83b5311622f45e4876b177502de378819b05ea17cc31f870f13ee0ee4c58844d045620ac2c288b111224a6cc4580b718762f42458d4291a4920ae1dc89f73162179c13a83ed057d20766958c250d5f0d6c5f445f385ea066c35785f30de208ac5d1865b16ee3042357c19b05ea1abc40e80d510560d6c36c8947196626841df841308a2498c5518bad0b36194c932885f0c7622c445a8ccb22e2178491c825d11665e424a3c6e906b60c441d195bd2a9d20ae6ce8cce903b20741ad882b11f6367465f46af83361bc4115894311221abc1df881f08262ddc639865315451abe3578cc492872ddc65c489197664eca415ccb31a420e8c9b49938903b34ac6678d47074619646cf42f5903a066c41582f510c20d6c0ce85790b0a4294920910e90c330d45ec83a713062eea17ac2f51056066c40e863f0de206742bc858509da505485288552832164c26883b5253644ecb6b83a7092630bc22694289057207417a8825a7760fb44fb99330772179c4aa845d005a27740fc803f267a1a349e8481dafce0bd660d82f5033620742f9cd9d199e17cc412481d903a066a412c35b126a302217acc1b0de211940cd84ed16ee50543fe8855283216442c985590aba20944d789ab18220e9c49a98c107a20d5c17a4825945a1c3cbd0958f089a49dc32c8cc4903f01b4035836517d9207651687338e1e563c2c286e30e335e8422e845b060609ac33293952b1e0efc4f192633276032c11489ad028a13d436883391f0e07a4b9381652e1d14be1c795c0864f192c4cc425983521cca115d773113a50620cdc03d0456638412c8d050a5e0964684819b19ea64e445a9275116e21943748c630db208ac37187192b8215e41c784530ade2ee427586b1064e50446804719845614bc12c8d09033633d4c9c88b924a233b498297e7177114be12c8d09033633d4c9c88b50fc63292236c263302d096612c98e10455096612c852f18de31ac23699388a5f14bc12c87191a3a15dc6574719a64a0962304c421229114be1158259018e066c2c293251a3a1bb42ad97e7076a13b442e8df517822134425840324a220dc68c93050a5e1bf467981330af21dec8a7446d916a49d442e42598336318467c86ed0db211b412c8ca288db08acaed819b018e33f437884ed08da33e2115c22b18c608ac63680c70c1208ac38c8c690de6100c6fa855b18d51c66304822b10ba48d4456937918ce31ac9e5996918bd18260cd8c610457066c304822b19ea341c68294cb1146491c3f6997502e632941de8c3c84571c64063822b0c122174425883710ca346c36c85c32a264a94cdb8d168e331c64115c19b045633ea3f8c5e107fe61e4551422b8dba066c30494611146491c3f8822b19451fc61de921b02e630f2304c60918c618246368609033631bc93c8c608f9f114c71447858bc25c6a3c0c3ad2e56656a210cfc1084118260cd86090f0220ac68347818bb24c9467d46099056347a0cdc363033514b632d825f23e913f66978cd30622098c50244df89da11b6a0a95e287bf09741ef86f108da13b4a0a88610f96228ca3087011b0652549c985e105de4c62236c5d917e50f7e37884ed282a228c4368c4919de34ea143cce918822fd2142cce906221e0212cc4ed062205f44a141fd9a7a32746748a0917e9076e69e8be31b1d066e0ed80c704b2066c0ced5c109c240f43878391128e131caa684de8337031c0ed82590c7e198c296828719da34144de89c118c62ee422880a70dd21b8c3f88ca5033605e43e782eb270a02e40ce872f1b6e143427e935d26ca440c71486fd0ca6340a0ced3850e52)) (q (ReplayFast.packedGroup 6 0x287418282850c964ddc2bc90ab08ee147a182c0b71fe228743a2950103ee032c38888c720e6122c0ce96a52b0e11e48ed935104d61a5c10b813f2d7d07de05b8583019606cc0dc81bf03ed084e747900283b7076c81341f7942607f492095610e221be4163834d0d760ee437c834d06320d240fb89ad0cce25fc36786bb1ef61c4496585230af212141fd83ef072a18b410989e3060a09dc77d43b982ca4f82182d9690d9e1aec46785231d9a3e641f283ef281a278cb8d82710bc21a3415f827f10023a645db8bdb17a615dc5f942c78c2a18940028a1b07ca515215fcfa11e0206548074287ab62095432390be850b0e541cd98450f561b3418e8de88457287423c84890a3d089e3889073118e622423c955b2d1d085e4638f2b3111076e82f8fb4833b5a9434040cb81960666c4e80b68197032c3ab80b682f34a2497f40cb82f2032c0cd80c70af606641ca9073248243ec1ad8d3b1aae134c6d08d688333031c2bd81790196066c05b83bd033234b46b48d4908a2134c1ad86d90b26216442b87e124ea15cc2b7817309d61aa435898450b1e0c9435d92c8833302dc2bd83bd0cc21be494789db308e24a40d981c520e63dec3bd839b2c4608ac8f891e882f3031ca3088ad0ed2228c92380b702f20e540cc857b20e648bc0de81b924ae16442c98f671fd240840aa80e72a52472424d9787196506660639461115a1da44519247016e15ec839922f037a06e492b85910b263d9c7f490210aba039c42e952882f302dc33081790af6518445687ad1146491c0cf928f308e07240e2817324ae3dec0cc91e5014a1fb42fa4179a8c2228c9238c2d308d032e1b180b782f2032c0ce8c5d016e327c37a86d50fad067605b80cb02f2327c644819d18fe217491a88ad0e36532c3eb419d816e032c0bc8c8903b6327c27082bf07362ea475c88ad0f5a06720edcc9f17c631da0bcc0cb02f202dc6b694610dba1bd466988a3248e076c6a5888b0fd9076e0658179016e031c6b694610dba1bd466981db1a5e22b43b4859309a21eb415f839b0339076e6b6888b0fa505e605b80c70196085ca3088ad0ed250640ed80c7042e518445687690b2613443d68179033a02dc10b8179073609bc5f29460842f05e405b82170eb241e489a9257308d085e06580b7018e05e41cd82271a7e085c9ce422ba4ae07149694227844e0afc6ad422790ba085e92388552832363a0bcc0b7018e032c1ca817928c222b43b49419050905e667584ed17ee0c440be89870ae2308442887af03320294bc640d58cca6342065c0d50196066c05b80c7190e4b746d19265018231e464183a70aea2ff206ac5fd0de202dc06380cb09da505442a94191935032e05b80d50736085c05b819b01aa0e6c06380cb02f2518445687690f5a164c268819d876a4a6c94c92312b7e0e1c0b9861b0c560664052849107de207c0164179833602dc06380d50736032c0bc8bdb253246140b98c37074e2eeca1f87fc82f3066c05b80c70de203541cd80cb076a4a6491891852b7e05cc115817909c20f7a0bcd185044d032e0bc94610dba228c8b091c324ca5f3c55185d913422eb46d187410196104c604417982f23674668417988ca1bc40bc849908b213840ce8671077e15d41ff9201312a029414383a3176e2a8c276865331ea505493b82190f96183cc6b860123550a1e3208e7120d239bca2a8c4c81ab066c05b80c7050e03541378305058e5f0c2bd83b524b205cc1f683a7186e1f4c61242c784de15ec2c290a5076a49640d7913b24c60e9c61282c7250230aa182c19b016e031c06a826f050e0c14be186f1045615ec1da925907da0e9c2fe83b887db420492b913a877302dc6244305816e15ec66b428781aa066c05b80c7057e0a1c1379259102205cc16394611146491c91e42c784de49640b98c371a920e9c3f6923506e10a1e14382bf93ea1d6497a428784de496440885fd02e6089e61891be81ab02dc1ca80d5042f15ec93d40d5816e0e543ac80d51d163a3483c93892e8e4bd40f492e1051605949b7419d8de22ddc27689b5182626c4a0a865b074e24d43fe885529ea0f441ac83570b2203b42ac92c682f32ddc9928cc681ab161489a40cb9a9232fca3083a3114619bc8e19186816f00f438780b7060a032c06a8c89193a506442b9275273a217463b8c7f2e8e09bc0ce40d5819602dc0cd81791ad60d6cbf38bdd01aa15e469780a7042e30e43b382f30fa2200c1e94217a30a63743948f0b24823bda06ac0b702f2066c0658d6b06b65f9c5ee83050c7e1c3c06a8d2f014e085ca73984b0cc6405210bcf0924823bc206ac0b7033605e46b5835b01965f9c5ee80d5033a30e42c282f3214a443c9c890f082f3066c06580b702f2085c2bc97e7044d085e0bc819b019602dc10b998b044f0b1c276939d248e2154a0c8c4b0c222fd210bc19b019602dc18286e3331606742c2828732d20ed494d881f044e1bf410b91a113a24002143c92b0c1208ac6ac84031b1507f60348e9e82f302dc31f80cb01aa0ee418298b10bce09d41f6819b0e1e0afc163873b0f51035638c80cb816e17cc05b8179060a066c06a8cd309fa2f746b5835b09be1b8c38789b906060efc50180cb1fe24e1483040d5816e066c06a873319d103560bc80b701aa1974376883881ab066c05b81fd01aa1ccc6278286858f) (q (ReplayFast.packedGroup 6 0x4ddc28685db1bca14fc08a93e127d201e40a7800703a20d2428096792835001e001814b03a60cf40cf8006801f066c3b18003033e003c0a586ff0af61c3c394872109e6256c2a780cb0a1215ac9bb8ed127b207a450992412eae3b7407080f11b9e4c7498c91bd141a08ac26f82bf1e0e3e64337823105ea39143d68435032a0f2c3b887eb1dfd028e97b850d2b724fc42a6400f8ec6000c2bf857b02961bfc0078a13248206f40df8179263a4c64506924b0b81003e00186ff02961d8c2bd863f0e1e1b8c2798e150afe066c00b88c70a1a145c2ed804f05264c7498c8697141a1874332811527c24fa403f85c103a21bfc31f870f263a4c6434b80a30c3a412c83889ed066a1b4477c8dd107aa0cf40074293a51222049f0419b800613743d4867f0d1619cc3b196c5002e000c294819f0af61c3c39087af02961bfc0ea857f0526066a3d7ca132c7a03dc61f94de85271c3c50f8517145a5fa403e807b00f24f8409886fb273e0a4c31647a980061d8c2bd870f09e6052c37f87a901ee5534b188a1b29be19d42a886630cf248123d4c0030dfe052c3b1857b0e4218fc38796c503aa15fc3d487af0cf203eccb392a32fd11ebe001814b03aa15fc37f8763002e14a40cf819ba0de1e0c28486ab03351eb67c08f9f1e5a40d47d047a989e618fc3878a1f0a2e28b4ca993e100fe4a2476e97588f0713cc33a92050aa10e0e243864100fa01ec0348c3f2b0e0a4c37d838330150a4e149957087070e0c4df4375a6ee0dd23b3c0170eb11d8e00b94f88ec348242ed474181ce238a39dc2e332765a3a338c6ff0b8119be0ab866e86bf1d8c1af879b131204ec3388f368e3310dc217911e8d7358a44fd8ddd054d0fa6c3283e88d6b1c4cc4d46818dfe4b7cc0543e9a08640dc1f48ee885fb0bf498887d9084e10b479d879f110a3ee2338c2bd27bd0006019803100023b3c7618dc71d9519be0a98f808ccf10dc218908a8bb30a54154862c85b3153402789c881a3104406882d904da176232ec6b50d72153a308c64d0c965ee2028c0510a65183e3918e3f072118267a890451faa418481a90508be7270c4f6455d9cd63e440aa8f7c89fb157427e914d086245022f3c5e7212e10bc84445e7886610b4845455d886615722ecc9c3139a40b401645d78dfe12122bbc14b000515762168435228913f621784372285137e02180411e6d1376394849ba5be0e521a9c14b06a6075a242c14b29f64892209d01f1e2206547d743599f1605648384357886610b488e435382960efcc544305838a072c2bf86ff25be0d24cfd85db30160aac2eb841a85a7598c1a482d30bb50bd67e28f3f206a4032163c14b03a508ae80e8fad032a3c3a113cbd703e6307210bcecd04fe3e620cdcff91e9241ac3c6906c83334c54368804d138607bc453413f84da270a003cf491f9e410c003904a81974bdc286854e802f26a4001400fa0d641bc7748eef002d000e0cc8003001d02de8118fb1032a3c52001c0b70eae00f405b80cb0af6000c3a285830e2204fc0b99257039207148398e1d1ea23f541ca839b06fa190c316844d2ea2126c1ee8857212616442c9852b093a31e209fc57b082602dc2c1800320e6408492081bd037205e487d8f671fd2449c07381531ef654a40be84d318a1032e05b87470e8a032c1ca813f033607147bd419b850a07f410b413f8336032c1ca839b04de190405b87470e8a1d0c38883551fe20f7c40f9259062a276c0b981c5030a0d4c8f48de903de113424d87ff07a60bbc11587608197032c0cd8641016e1d1c3a287430e22207c09f90731dca383c348815d033a231c0e297551ef6309a0ced2f70a32145c1a680150f6504fe0cd80b70e8e207c06586410e8a1d0c2c18711036606e4ab08a13058e0d3435d87b307720d3436786bb0692233c29181f7281a1a34166971b1df5032e05b819b0e8e1d143a18583033e5404b118ff124820f7c8398e0f019607240e2819c819702dc3a3874307be49043a28711118e032c240958702ba04fcb5f9318842f6454142415d81f20574ac341f79e0e0afc1e48f0c81971d1411382168007000c007d22f016d000e0fb80b70196121418281c509ba000c9dd800f20f1000e05b8757033602dc06581f7090a0c140cf85830392071426e8003001f3dec1ca40039d82119482b8ee51e923f3c1ac83570d2241bc34680e720ee10d4001849d20da5034835803727fa5c1400782f489bb02dcc4e80b70eae067c0cd80b70196160c0fb8485060a07240e295012c463fc48f28745033a287440f86f906aa05cc3888395073619040c28de9062a09bc9268353089a08ac0f782af05de0f4c3ff849ba4ea15ca0ceca1d08ca1c447a48fcf20e23e2cb2686410f3a1e843be88170f12126cb91819d304e41bc15580e70866137424e841920d9126e77498ad12a609f415b82f32fea412a242c747077a0fb2182c1f701960c149dd90790827611c1ca4305860a07dcc8a80b70b06032c388819b033e1d1420992f73112121470790571dca3fe47e7835906ae1a44b318043021641bc346897b20e641dc3cd9587086a55dc77444138e22104c242c7570509104e7078ee51ea6231c83982510532083cac3430583ee02dc06586f907be0c14a5083eda7764d6a1efd50125ee059c8ff8a06860b02dc3a28ff12a0207dcc8a80cb0e22) (ReplayFast.packedGroup 6 0xe34bbf86c30d9e1b2491c85510bba1472163c303145a5dd2003c2210bf2001c88a97748427000c2bf80010d0e19ec1098257058e1d9c38787212c46487c37f92df001e1a04155841b0d9638da163c00104264be410881f5033219ecc8a88c726ee0a1470a421380060004343867b002e1d64387872104260714148d9fb0d01084e001801700021d6410881990afe084c9bb80fd07f206e45098291061a13cc33a92ed0ec10a46001801700021a343ac872904225e34109937701fa07a40a78a1303720fe40cc857f0a52067c27995c10cea3c1c37f85c10bb617142ee85a90826406412384370bda21c4418879b108604ec2b287031c25084e000963925ee000c00b80010eb21ca43878211033215fc343867b03a64624bc696172ee908460cc80030afe000400b80f9052208440a592e103a64d543ac4211800203e434386910cf6084416381e90ece1c3c0e782d904261c5a16cc00304221d9c0cc910931b50b1e1088001000606643b382c72ec266448848734858f0004001857f05220664163429192223982108c0010cf6005c3ac8579039f1c3c07c97e5145a537a0ccc001037e072c0cc81cf1c4207d49bb41cf800206641df81bf01f25fd414e81cf20e507d60b39300839f0efc000819901f25fd4343867b1c421c3c51680908333000c96f86ff039e072c00081bf0d1a19eccfd819903ea41cc4478e2104420e4482d8723052e0a7c08a93e12e26020403584f30a3a256c6e541f580021a440df81d103323ab40e799fb077e000c37f81cb0d1a14a40cf8e210e1e1ca439093771f1e4f8403f814f2fee13cc28b86d12bea3b7427e8bb1067a308c0fa813b1f9d07d63d090330ee9066600081cf33f61a1c33d81991c421c3c38b915e833303e4710870f01230574bf4400180061bfc0a5809105220004b5992cc8003000c0008091052206640fa92df0dfe052c0cf848517da48940b686cf062e0c64509963d270a1554916869d01e20aac61380a1013e106c5068395042107d637f80f72a9a4b84242419985224904001801701220a440cc83bf037606c496f86ff029600041af822107220e543918a2d03fa0ee44a881f52eae4e14279968d06363eec4ad922d240907d632186ff029615342a786cf262a07d416c81032e3e431c138902f02f24c720fac1f530c5066607b92e101ee0efc0dd92df0dfe052c0cc8391072a0a549c2854f03fa284cb1e86cf262a0d4c0118097141a08c21a9c54d0dfe272405993832ed1066607b83bf0dfe052caa68a13143607a42a6865d0a9e391c36793150332008c04b8095020608c4342865f332d0a46048800325be0d7c9a7839483ef416c96640cda5be0e541c88a2d04421bfc14a81f7019a024c30740cd82960d4c0ea9747019a18a2114c4a10eb1040e2ea8e4c8123000c96f86ff029600042bf8091036606f40df810304420e441ca81fd1426190c51692630e460ee49208951244a0d242e086cf062e171432f822905223dc4b8f89d91c625d5c32442918cbe1b3c51686430522481c7fa87b3313228c41ed96b1263508a607b82950f665fa2081c091037e06f40819241033e00041084103812206fc001800101ee4b8491286bb31b61d9a048c00325be1bfc0a580010ece1c3c31f80910392072c15584a7103e08a48af87230722183c0078a2d24c6028404f868509260abc08183cb24564a2c1a486cf1eea588c6d989d307f90f2e8f28ffd23c508a600192df0c7e1bfc00080930c1e457a0b4cfcf0cce238a048c7670c7e1c3c001857f0dfe052c00080170796074c048888f07be3cbc912834900f205a43678ddf0bb60f6428080cf2675024640f870f0dfe5b14b4780911cc228b413586650e7608a4a4481f7332e1224b3c89ad07c60f7c4a843cb8ece000c96f835f072228b4391870f079613cc19a41f78c7e1c3c0fb43cb800600040a587670e1e07441af872325be0e44516819f0dfe13cc368833d0c110d7e3b3863f0002457a18dc4f30a490bf623b97f285eb14e47c742118422445a15fc26f31f1084687090fb079243ec8708f671e26090c108422b8cba511a10bcec11e8616ac7a641f78cf2066e07d8a20816f17dc9e84007aaea124c4db838c80031d8c00380010af61ca4390863f0e1e000c96f86ff02960aac279968d0a9e10f4007841b0cc61a0431284e32c8d003e2d1865f0d0100060038763002e000c2bf81c5039606cc70a857b09e61b8c387863f0dfe4b7c40f82ab2ea2003c01d904b00025404b1184e90f0614242b596e5243e267483b825307d241aa000c0030ec6001c70a84f30af61b8c38781cb103e4b7c155800f0366005c2bf81c50c7e5d4401d904b20d2072474a86ff0a52067c99d8349069a3aec7729057010e027c36682431b8e1a1431682b100021e0c33988b30d5614247b684df06bd00ee155850d23c604448f285db010206441a4841b013e47f2007c0932f724b544f6400783361d8c00186ff0af61ca42798007019602da003c0030ec615ec387872109e6256c39492df0dfe052c007868b0ce6066c00b8529033e15fc0038a1314de06f40df935f24160ee43c185090d564e147688e9b1f0a038418d85f12b8600ec11582bf1e0e19bc0fb8f2304863ecc17e835f042e136462f4007800615fc3b1857b0e1e1c8427987290dfe052c007867f0d1619cc0cd80171d62)))) (q (q (ReplayFast.packedGroup 6 0x15600186ff236200ee00192df00aa06cc01d405581460334000935d00064b7c02a80030002003427993e900520074010809f07221b8c38795e90c2a27b2066c00d31a6000c96f803b8002015401d409f80aa00049d3405581a20004001800d00aa06cc96f80cd26b6193425382ab0dfe5404b1181cb103e07242bf90a90e5638fc050809f13a6050412b8178828301540e281b3001a4794b1181cb103e0334a80800100064b7c9ad864d0dfe0344854872b1c7e027c4e9857f055e094c0a0836482f31bfc9318a0d083608c471b86cf251505069dd92890f0503460008055036641e2066c00300aa003496f9501036600041f6953a80ab0154051d24100190156001814b25be01541828a2d0e1e003400084f327761b8c19a828c80ab000c37f800d02ce0c6c3878a2d0dc64f82007c51927c1003600186ff029600340078a1303fa4d7c02a81b10146103426785c08147000c00686ff0296003c02a81b1244a1b3c2aa85d72eae0fe4484800125be0aacb76869a80ab000c0a5800f14264d7c0fe8001001a015420684cf0ce206ec37f84f30a9e0fe4bab80d080ab000c0a5800f2c7a000496f86ff001a0b1c38784f30dc609642a780a32a9a3efa007c00f000600340a586ff028205e496f82c70e1e000429484f30dc65a3412c854f055614244fc81c7019a1934516949d1c7e602c3688093095e4274756909104fa419c83c8ebb033e071c19e805503a20a5c7b741d19d5e39544ba400f800600340a586ff02824b7c163870f09e61b8cb46854f055610f44fc841b019a1934007417989e656642a741418006000437f814b001a0b1c0ea902b0002000c85480cb26b90336000907906ee0e42051c213014500360018001058e003450981bf0372495c38786ff25be48949af86bb077203341c881db277e539a066c00300020b1c00681bf244a1aec38786ff142606e49af83b9062e1b3c48481bd0afe1604a4e93bb019a0fe47a785db0cea0c0c2ee81032af9033650993bb02f2498c0a09243141a19c2006c00d0002000c96f81d10076000c0e589090496489435d814b33f60b1c387864d019a1a020e8c00325be000401d800d0006052ccfd86ff0afe1604163870f000214a432681d321524d7483384f3042241e42ed82970e5614fc08a93e1277608ac28b814f2512074419e82499d5e40247ed909d0bce042c14841d3858e1934000829d2bd1033616a800f0ce100ee1c89078801b000c96f800d05a6000c163870f0002067c1c88a2d02961bfc01d819303a2072c74a90a926ba1cac27993e10da2053c19e90488077000c37f814b058e0b4c1c8864d04fa00342bf85810e1e0004294819f019a072c0e48c27244a242474a80a1013e1aec36782af0e5e481c124803b20aa419c75d824303a60adc17b87d90f3e04ec7ed41d3b20619c2066c0030dfe052c16382d3072228b4326800d0afe1604387800121524d7439584f304221b449f085db010201e40a7835303a6242428082e105b64bb40664353833e074419e8f6e801b000c96f800106a6419c82a824305a60e44151827d000614a40cf814b1d763e5c7ed9041110a0c7c006879c86a70b1c1698391145a1934001857f0b021c3c00084f30422176c1a9837501f610ec1af848c86eb1a6c34c843f06bf197c20d4353804a00a40988079277602ca169c2c7000257aa163c577002d0a1637f916281f35da408140178006126c163831b07f2000c00b80f905a5005e1a9831b037e495c0fe82c707f2284c07e80030afe28741af84ab308a005c1c492cb050a15ea1afc353063606fc92b82c71426000c00083952266076c746857b09160244332865f0ce10d4e16396390637000c96f830580024d6a16cc26f28450b4e0008e8b1d1a000c279814b0dfe153caa6816d123a076a163c0030936000416391350002495c0de81bf220243948138f691fe6446a163c00120f10a467ed8f5720761d02115c14b1cae67ec37f857f0262416c04082d3060a074a114c3fb0dca148a0ccc19921d9084e2d186fb0771084638785130a1a36d417a41f785525a942ec83dd00590766cb384e9088219d20ccd0eb1ebe43a43c690128283186c9a540d18cc6184c34c40178e2613cc311861d0cbe0e3435d86c30aa20ee4c9a4007a776287a000c001002e4be400180070002005c0a58f730d0e19ec0a08001002e000c00380d082831bfc32e854f0d8e1b2c34040d184ae052c343868d03b2075c89c93012c46059c37f950f243e01242a6854f31561b1c36580d081f306c42eb40cda73218b200bc0cd00021a1c33d8017000603e40a586ff25be67ec1148221072a5d5430740f98006052c06680010d0e19ec00b80030eb21c3c3908290819b03e4001814b019a001c00080fd2c6e0fe411540cd81f2001c000800302961bfccfd80cd20e6223c11081f6819b001c00180cd20e503e60038001000603e4b1e80fd07f2284c0fe8085028254fa07cc0010d0e19ec00b800303324b7c1ba814b33f602443878758812303e40484199800e000c37f80cb89e6032a003c0010d0e19ec0018213000e495c83982210dfe4b7c1ca83910ebe183a003c003000208441098007111e0fe400b99d90eb1001e10982110332000c2bf80010d0e1a4433d801725ee58e4839991503a6001c3ac966304424bdc343868d0cf61c8c16383910f56) (q (ReplayFast.packedGroup 6 0x1c02a8001026e19b4056413780a2015400387292946000400380adb046162202ac051073615ec327846504fa001c1bb837b06fa0004bcb937b03c61c4c0e497470d6a37a402a97550b16074c2c383e108ea041408b81110e8614a44c58ed11f3a15740a082cf0d1a0a5c75684fd02ba05a40ce81370f3a1df40dd82411dc63d0c04480ac8377423c7aa909b2d263bd20cecfd904823f1a0b4cec10ee6238c3bf8f33315a3b4a0aecf3502ba090481c8f43034e3f1a0aecec10ee61dfc79a8217315a3bac0d38ed282834c7483e82ae80a300040f1805120e504be38984ab0d0e18b2050c0a1031501460038377025e014409dd9132b510146097863f000e0dec000871326f65e5c0e4858b0b121ad44d9811100a104be003837706f60df400081e30e260e6c13e8643025e198435a975526f65e5c0c583e1020a045c08889e90276074c2c3939f0a52262c23281410d220b3c14b868d21323ab47a890471d92429c21a8fd51ef63dcc2ae813711c61e74120877d315a3bf20a0d7970c8609f40f19051055e41f4bb190a72eda09147a890471d2a0af417c8fd51f263f743ec413b8736190c0038713025e1984baa80010d6a062c088811704fa0ddc1bd837d03c6126446084a9096e3d44823909921521d0c77885f5105a4b4caa3908c825f00040f18759215103ee0028085241e053c6e080cd928238cc753409b848a15740b4408186925774118405588fe11c435a40078002078c00383911c1e0204387800700aa0e44000863f03925704c25408180aa001c1c8828d000207240408e210eb21c44983968f0002078c8398f4920d215ecac3847902ba508c98c904b2a020a1c1158ee526463fe2040c00103920154003839103c641cc93387e90af61c44320815d0d310156000805501021d5c2c4828d000e0e440f190730e42231c70881bb000e0e4414680550002078c8398081118e145c3ab858b0932072431f8e1100d601e409780cd2ce223048f084bf013609cc4fe40cd8002078c1c888c7029e4bdc7fc8ee91f9e4cd47a44081800e0e440684055800e0e4400081e3051a231c839850d20e24bdc70881c90af6074432085190a2e14142c5858700aa14a437b898b0aa24f84113804f01022ec4be38e21007606746e886910d1603d474a8dcf0e32137c3ba94bb0f4204ec7f187031fd900ee8348eed1f9d001e00081e3000e383c07d8001028203343ab858b26a600ec2c484f30e1e19340e496a5000e65ac371851709f227b20a0c0cd0c9a001caf440fb800e00040f190730076141428b80cd01f61c84326870f0eae5e342c4858b09f205040d4c0230036008413889e6828300041e38290819b00ec003800103c60334bf8871101f638843a2874307be059c32180912d4a564493192f70282145c24095872ec609b41a4810307c5059e0f19072828315ec83940cd80764bdc003828d0002078c70890730a1a15ec28c850501f638843ac80cd2f1a01543a1858704ae1544b51881f028210548b1403b800e00040f18e0f02ce03ec3ab8167000e0a3400081e320e603ec39085890b160724463864d0e1e41ccb52962d26a6000467095c109e65fa403e81a90076148a0d4d0730a1214cc27c89e282cf001c146800103c641cc463827d24ce15ec3888481090e11e4ac8906f1e92010407397c71c421d143a197a120d20a8415386b920965d8c15e816706b20d5c3ed823d206d059e46380012b2241ccb72850b2d6a3b9415d8b1881f7001c068c0012f8d027e32186612fd203ecafd4007872a001c3918729145a088414680010eae07242c4858b09e6034497b82f50a3a059c000858b013e16220b3c1e10dfe256c08a85510da226cc1ec81f72e3e278a068c001072a001c3ab858909e6162c0e487290c9a28b4110828d03c6223c7b580510bb25a949a983db13c501560b38f9a800f0aac1ca864d145a08840008055000e0b1a02ac395035215e402a81a90556143497b83950e5619345168221051a00040f180d10cc2483414b829f06120c0c420950d0a2e141414981d30b0e4e7c294898b02620cf40a7824920cd0a4e000857d0ea21d249f081150da20c5c03589b281a301540d482ab0a1a4bdc0008505039216242c597b701a20c24181950d078e19c202ac395035215e402a866103520aac28683950e5628b41108001052612a414f83950c9a06a4155851700aa19841108a2d00021cac286829309520a94929826d095a1be41694293a5ee074c2c3874905250b4e9f0811500d647ea02ac1a90556143497b80010a0a162402a858a85570e543268a2d04420004155829d058f0a540e4819b2f6d0aae146800103c64d72148c81f13d90a36000818c84b319ec14f425781be660406e424b89023dda028c6e300a26762115c243047a42f2109d3190ba26532108d0290af5076e0be8b42800f0a74003839883a7161cba0858a83a303342bd41c98cc2198c2c541c78dfe0d3a0ddc6ff27c1061e27a822882f32874ac341419df601fc79740d1882e38c2066d8950a2e5ffa051c2dd1181027e25f972880ab12b4b94403ba16e0fcc4f6400d8cc61af435f85452b223ce4a6f40039c6a061c0164001801a490400180012151000e02a850d0006000496f86ff0296003401d831b013e1c3c37184f326ba41e41c88a2d1c7e0cd4ce7409f829654049dd96c52161) (ReplayFast.packedGroup 6 0x1b3430a976f23ee003492b8121071a0504bab8696828330fc12a8211073103be2d085a7042902ae7078a1d05f61afc366828d01565a44040834c8157287417d828d2bf2479c0038005006e1afc30e86cb0d9a1b1430a86b705561a5c00682bd002205046f989a51376021c8f980ef08ca1dbc3be80ab1b350aae30e86270c2a0e6c15784cb0d2d0a36169800507ca187431385a10c2a05bc1558e210eb247dc34b856d2da2092c14642fb943a112c61f824f0b46168400696ab2a45084631386150b4e084415741d3a4ae074a17cd63d142630fa17bc3a3154903be11980ef1c950b6e35f86c505b50b8630e86151c910b6e0de81b921090b5630e869685a7185430e8694858f00141f285a1008e63c447842bd85461fa2149c2931c720bea154c2a91ca50aae00283e50d7e1b2c36285a10d6e094c76e42a9800a16846d38e2f178a3a1a153c06f00d213a2074ce0901d2366a11ec6270d9a0e341ca4217842e311411e8e2a8443088470d4293808e01046e44291874e0ec451d428d855e3ad2136c00103c509264f8875483a71afc36586cd0d8a1adc0f181b903a508860ad8e0a842f31147274025804a5b8a0fbc63f292d074e0f181fd037a26ea0e2c1c50af60204c4a81d28027004c057857a801b187430a800c83a300141f286250c2a12442bd41cb853a1fa209bc61d0c2a04dc34a41bb80de01b461f419da506548a0a0ce0b02a6379a09bd3570d31034607f895d0afe12b4c3e85508163058c72e96bd0991026e5aa8b4d0ab62d3a049c4bb0cc612ccb9d86988103072ca2040518cee1a0a006c53b026d001e0038051001a168c30a85a10d9a189c30e80810716024cbb097232fb201f403d85fb0d2d024e00686270d9a001c0408385145a38840ce4081801a189c3668051000e020451680930e52026c1c687470102024c394800d00a228b4000800507ca18742c58e671f9602e4ac08c95332d026e00283e52f725f648014093800e003430e94a300a200340408a2d0c2a1adc39787e90002338430e85a70d321a4c10d80b100de10fc0108f7f0b1502061cd800d000a187431386cd0b4218542d18051000e1c4c000829d03c6020404d8747308a586473a801101265d742bd869702f21194b0a95f923ee3aec2fd82331282385a049c00d00a2001c36698451cea00141f286bf0c4a168c2d380931ef60504a8092632eda3f2204dc00d000e020430e94a2810300040f187591c490036003800d0102532404d40ada9de1d1ca79409b8102047c0068051000e000406881e320e61c8418a838b05b2162403489e081030204000811f000e0e3c028871301361c8c39387450e861d1cb5291db00f2540438983151ef6482cb8b409b8102026c0034081800e047c028800101020e3c38987230e4e1ca4056858b129a5d1c1bc853f0b1102b638981ba8103000408f8007071e014438980ad01021cb40ddc1c93095047e0068007023e532400097f1023f01441cd81d1023e003400381bb08f249343a294a083a3001c0288713000206ec3ac80818102162a0ddc57b023f001c00680ad1c4230f2056c00103c642a204dc00d2941024629b994c81031904331871725e90036000800700a2020404d94db023e0c746f097972eba184438981c901221a6434b87570e421ca42c585892a6e14cc00683832f72264cb6186748137020425080810c7e0144003871306fa66441c797b9013619843ab8fb6813701440038081071e1c4c1be97b92e8e00042c540818002014404d94db022e5e5c2bd8479000e1c4c0e499332b0e4934a11838100f65404040409b813600040288093000e02b471087590cc206ecb919501252a3dea0ddc64323d250dc08e80a0815b034404dc0510136001c1be8713000202b40dd87590cc212246f0851e8377001c389809b06fa5d1c1bb800103a502b6003809b06fa0144cc8800106ee0e6c1549691015a1d643a1877a815b1c4c7db86610b1214e43bd409b80a254eca80807b00fa4bec1cd82a93322001c1bb837b06fa0004049809b0eb24a543a1834c81371c4c04d8699013e1a6c2c6865f28ea17ea028c0070002014405686cd0c4e0e341c581e3076e0674aff8758833b000495f41698dd262ca0aec62d11823e22056c051000e02b40ae87570e8e30f20aec0ad2bb2001a056c15d0002078c8398007015a1d6439095b7000216220aec007000202b43ac87232b6e162209bd1f71cb502b6000858b0002078c028935d2152001c05681d08137198c31684a90d3101567fb8f4703423f32028c00103c60144707800103c6014470e898d0002001c0f180511c3a4dec00283e50d7e1b3435b857b312a161c02a89c51c423a2a02ac001000e078c0288e1d000a0f942bd98950b16387cbb686270c2a168c2d386b706ee0e6c0e992630d220abcb09922b040101460ae809b00a204dc392872100aa0004bcb926d26f6001c38981c92f525d542f9858882bb026c02881370e4a1c84000979724da4dec003871307021d1c2c585890392279cbaa811f13d9026e02a80510002078c00387130af604dc71087590e861d1432097550316041418e8117022254dc1c2850b0a2a005476898950d225db4345858720963a5483b8529013504de068805580020144bcb800706f60ddc02a87290e5604dc2c585870eca1bdc4c588790a8205064d1834c826f))) (q (ReplayFast.packedGroup 6 0x4a1a242c6d52b9d120e32c86a68553190c1544481a6fa11fe19a939b24c511de04e828c813f198404f98e688eb0e3cbd5864d04de53ccb2b873100f60944cd141db82ee076a051c17702fa2d12002c0050145024e0028092835300140d44051800a014208fc005023d066e002819a801f0014007409f800a027a0aec00502b909660028258825f00140974287800a0a1a225c0050bb10bd600282f4886b001448e4301800a0c0220dc0050985105e00285de882700143d342a1800a0a82205c00524a50ff6002918287f3001460b43ed800a42aa1f4c00522050f8e00297e887bf001485c429f800a0a7a1edc00530950a9600282a487970014c0543c5800a3e3a1dcc0051bd10e160028ea28237001408d42cf800a0b3a1c1c0052dcd0e0600288c086ff00144b5437d800a64ca07ac00501e90dee002954286f300144c540bd800a02f21bbc00529bd0dd6002973a86bf00144f64359800a608a1abc005331d0d4e00297fc869f00144f3434d800a49ca1a5c00531610d260029754868b0014ac74335800a5e8218dc0052ee10c1e0028506860b0014ba342fd800a5a9217dc00509690be600283348233001408c42e1800a550216fc00523410b6e002959085ab0014aad42d3800a561a168c00529e10b1e0028482857b00148f04115800a0452158c00524990ab6002853e8557001429942a9800a47a2149c005129d0a36002862c850b00143684257a5be031a124d2df15b908f60cf81772f5a072c11e918d255648d4cd594b3183e2fc4655423d82ee5eb40e592ab246a4994a598d14844f0014ae54221a98a0ca210dc17d0789085e332995684230014388837e83eb05dc0be8b3483db2bcc4358ace83a7149c1944003ab7e000a0e8cbf11671072e37486d522f65eb20e2c3b1183d0706321826f016106ee01c8c92833b4bdc12b8eaa82f30444a6c41638dd2669a0a0c137227a0ebc54b413794760e8c51c4121800a5b22089c3a7075a2a5a07dcbed050903be32d86a081d3196c3c040d1a2b61692066c26f092902b61c780ac81931aec1134097812e0bf2062c29722d502e630298ce81631c4c30340ab887e24f203fc049219d005e5f68344802710a42054011847e374a006c03503d9001600680112eae0012008c011001a0b840024011801a001464a9384800b001470e400d942e0016006800500d24b84986400d800a01ac034801b00de005c0098a2d002214342b6857923b637f4003857f32ce0032008c005002e001c0084013800a004c00bc1bb009e013402586bf0d96168cb4390531bf25c0c4f94013800e00142d085a3120223fc47988f700221b549bc86eb0bc6155cae640119c0206ec027804b0b42168c47588ff11e623dc2f180c4801b01240278ddb037616842d188ff11e623dc47285e30bd1001600680052c720042006c00500220d7430a80ab05a9001600881c10022005c0028a2d001a02ac03f400d8c2a28b430e87e90025001600b86270c2a0014158800d00ff03bc154400d800a003434581d0801b1854008861d00fe1a62002c61d0c2a132c34b801101ee005c00686270c2a57f415689cf143a0014000987c802f005c00687291d7d005e008800d0d7e187400b80ab05a659bc12481e281570be4008407f9426326200bc61d0c2a132c009c2f90d2d0046008800d1d05001631386cd192a5aec1c58615055a02e4b47800507ca18742cb86c50b42168c35b8179089655cc61f8dd9049e2a4c5468a81150e0b9c8ce8a688023003471287290eb218747e8400d801a004407e895d25f267ea008ce0f001a001c009801103ea005c28699f30d2200141f285a12c0638ec5764011801a005c008872900fe020435f861d0e9e28b408086cb0d9a1adc1c890db0b1228742b59691140d01fe008800d002e072c08086bf0c3a189436586cd0d8a1adc50e857923e6659c4dd853b016100461cd8017001a004c34881cb02021e5ccf9800507ca0c0c18482df00fe15ec0e2976d08ca139400880fa80ff004c00699f3000e0c0c16f8017039667e4184827d0f2e479c1498005006e287443e814f02c605bc00889a505a239a43b740178026187430a80170e521a4a00bc013001a005c0e8861d0c4e1854cc886931c423ef200bc00d053a0742009c307001b0034009807f145a16842d380ab0fd2085400b40ab8026032203fc61d0c2a5842009c5a10b4601fc0068e0f0d7e187436686150e521a6409b92831c4a5dbc1a5400d801a1afc0098165015603fc9dc895d25c20332055c0ab019103360df8f2e81570be4009407f942658f42fd40178c4e185415882a88027383c006850d0c2a187400680130d2e1e5c7128007000a388400b822100fe0b1c10b80ab0fd203a470a8465019902ae7128e21001a189c30a823d1e620aba03fc00507ca1afc36586c50b421adc76e807f0225005e71091e50479004e712800d0d16005c3138e2100263ef200bc00507ca189430a8e151e621242009d3372bfa1afc31386cd0c2a0abc009834c801b2874006954d03a5003670780170e52287430e861523ee003434a821b026e067200bc121143a02ac0b686bf0c3a1b2c30a91f7001a555400b869701a24ee4721824b05b5005e30e86270b4218542d18c3f2d56095412794511bb2005c15696350afe2a4c5288a691bf62a1a090c0ab143a57e430e86cb0c4e) (q (ReplayFast.packedGroup 6 0x1bfc2a78a9f1516155c8c84257899e0f6a0a3c70f0dc60b8c063875715d2095c1b5830f028e12bc0748a9e828f0b8c06388ed028e1034564414786420b14558875715d2051c57186ef07fa0b8a0a3c2e3018e1d5c574832111da051c5648ab1058a1ba41fed43b116a2a2c4a39275153e30cc3f643f7909a22e48d443dba5be2a7a1b5c4f306631bfc142425784ae0b8a190c2e3018e4b7c5588a9f15161c8c39495a915d20b1437484de85c71d5c05382c515d22ac45a08a8a84631d5c11882b5800e36b2118c1e31a8606347fc8d6f0df2001c39492ea83371ba426140a7814e2dec37c8a43000e0b145a780a716f619842a4875516f2532c45191c3014e2dec3308a4307824a3c58e98211679029e05382c503362cf45a789471659066e596819b16f20b1436c871b115221943748737169e1d640b49871329e2c720cdc2c504622cb436c826f0e261ba4321838f052e25245a78fe716ba07ec15a8895116a61c4c6f85e1163a1994181948d03365d8a15ad2750fbe232a118cb73058a1ba45a78231163a196cc6f88b525c60ad45bc998b06b215e45b4877716b90ad63189680846346145f8838f2425029e585823116f20b1431c80a7128a2c72053c231014e677c59e4231858a029c59e871316161b8c5a78231056a2c7413a866505c62d749dd857927a20fec1fb919b060a0ff434688b305cd0b8e5f8835916ea2da4329877684632d3c5858231163a0ad68b38b2c84632dcc5858b4f0dd22cb47f3933110be1784aa58b7484370d642c440a7814e2de41b38d4306d62d3a053c367183618fc3878b0b16ba290c0538367031a350c10d865107b6001c76f422d8dca00b41f9904c83d70edc3a841bf818e290a0ccce3d025104f625e940c81f32a640bf8a3c8017415400581e281870aac2c3407d8b9e12f4ab1400ba0aa43d40de81bf1ebe439c00590d105c60b0c00084ae8017002c294807d01865554877407d81f20adc005855f1fc243d40d99013021606f47af819f00fa43bc0aa852b21d610ec87690c52dd501f603e938481f343d40df90e7037a3d7c0d990130b2e030c877813d046217140cc8447088610f407c419982da002c294856c827b030c877816d001614a42af8fe121ea06cc809810b037a3d7c021819f005607ac0f790bb006a08b466190eb0ada0234223844321da43a4b4f83d727b903e687590ed21d20f5c6ea40c3a1ea06cc809855f1fc2042c0cf8155056a002c294855f1fc214ac87590f50366404c0de8597033e1e2407c963d037e030c4bf858481f33d7c24c84ad2a16431487640c3805608b420e4015887e040c2ea896e801743d40d99013037a3d7c046855f1fc2042c0df90e7033e002c87780750f421e2400a90ed218a5a7cb50965b018643ac86882b7093204f40cc80f9002a1a6a0ccc43f081e43dc50794cd217504f687a81b32026067c2af8fe10216002c87780750f3a00548768331037a3d7c3d08789011a431406184d309325a7c875880d0aaa58f487490ef08320f540694015a1ea067c0d9901300161534877400b8abe3f8487a81b32026042c0df90e7037a3d7c2cb819f0aae05b42c6800b09a203fc0428eb721a20b8c161896912ce100409e85950f1e2fb494587a310b20d54187800112ae1f1c3f0953112b20c82005c19f21ea06cc0de858d202606fc2af8fe10b2e43b4005804f0a6e5ba48f88f05033243a423383250e1a00549dd8fbd21c9066629b85550a221e1c7ee8fa4801743d40de90ed218a157c7f081b31ebe067c87581990b42109c005853e8b1b111c221843d033115362af8fe1021601d43ce879102e658f41ae858d0a99168670281bd21e9165e50990548b1b398c3f7824b21e515de00081288abf078c0dc90f48abb11245f54083810608cc20c83d51cb11556b30940d1ebe431424c969a8a9b54c47d24541895a503229fc5111f49092eb1687e9049614ce32181a886a3041c1a8831f2eb5147e12d89948a33050c37f856b0a9d0a5e8cd93d12b824eec2bc82a3052e1a2c2d645158c7e0d2a283cac319e2145469585070fc622d228accf106ce250a283c3a30e7e4a1495d865b1a6e349495e8c288a0b190422c866325ea0bf415095de8227044c55483ad073e2aea280d43d30e113f6025938e89cb13cc371837889c755a42c080c689bb11341be44cf8b02133c00384dc89bf0e8c26144dd9516251c558446d88a618e423688a3232d13662f8933f11665c4a267c00115d1132e0c69006898746442ab8009862262fc3f086d906b600243594477874a4ab2192cd2b19da11dc697832516b60ea46de88bd0ed646046384477957a130c3308007251e600423b44c9b3ae421a261c6f90a92001c55e44779a5a32cc69586d519da30941cf826914322af2192c00115790906add832522da1c1c0ac855f0482592426b859281bf509c23b80de895f29b4253ca7b091229fc535894714d1126e2ab85da8913568c24a849b095e29c42298489146a160453984ed094e12d69e6856e8913125424d8747065229ac0cf8488895f125424d8747065229ac1b18a35091306342448a6d09570e846d7449b892a126c253c75714f9126e53595a314da1c6c4518039245e28d224ac32914d66274ad6449389da37b2248c6f124aa13b491f448db0ce2aa2245c16315be1bb457d448982fa05fc51a448784e2) (ReplayFast.packedGroup 6 0x207c02a88db076a0ecc462807f26f60ad203fc81f00aa236c1da8315055a09bc9bd838a80ab0d9c47f881f003a006c03f8907078623140c4805480ff23fc46f86e900fe0d540e38935095d071e46f881f077e519c462407f903e01fc46883bf276a231203fc6e911be0ab403f8901009a012cc6f87f9116a0c3c93a81c711d657049ce88e0855b207c15682bb11b60f0c1df8907095e23fc374806b00d201b403786892bdd0aee1da881e855b207c00e801b23be0ab447f42b59192237c0348049009601b4257830d05e63d12156c8c500ab237c03580690092012c036806f2bde0d941ad8054855719643e742a7a6f6388a03fc07f0556239203fc07f120e064447b9265054e22d2155c07f1b46241a153d303333e23820c8c04f009a197ca82407f80fe1c54917819080ff1c54476819130b623dc03f88eb0de6160c472840311fe156c6fa419180d601a40f488c526f60124025819080ff01ac03481e9003a006c024804b00fe23140c5819185763aac7108e2280ff007400d819f12f216040c8807e853f114c35286b10969047608e90b5031108f665c8ccf17c6339a116c55b273a212c923883710aa20d4a8941eb89e614242a741d98a025a0a0cec9390ffe0f3a0cbd49903fe17842ab870a827f193c1468271027d050613583032f1a549c925411b833a05040c68c59165e2a440ba811b000e40c20a0c14119362a440cb81eb1939050654882c9193a0ad408dc1d918b205045d2822d152200045978177023622d493a97ad22f2326c2978c74845b32740ec8c59032f2a440c7c007251905060ec8c59031e31d40a08c9d0eae326c1628c6b1d7222b45f18769190a25e459792b1237230049de8c7c82830504548800102e3001c9504141831e09f40b88c9b10da228c8b0819d028105c639481711521063e0c78197193a2a44000814125ba326c3948170832f063c13e87570735063e0ec8c59032e263c635822d193a1d5c3308c9b033a2cbc958818f180108b6ae08c9b152207ae000823d165d07863fa88b921c5076616281d9193631ac3ab8c9d1b3a2a420ecc19d165e05fc8eb8d93246a22b4a538c6a833b000454841718002050e003929e82832cbc9da8c5902372cbca49926518022fc464b40fbaf9e28ea07cc35b20c503a622e8021090e02bc1fc4093a5ee0f142a740738db250ca00fcabb276a2a5a004c4f30dc61c3c1984005801215e41ac84f30dc61c3c31f81c9000a162c27281f70eae5d0404f976f0722256c4468319067a037c003801f054a0a7cb8f88070d320b2c22482a709d200b403d85fb07e661ba00fc7570af2139437181f72e82223424a870f09e618fc06f833f0722027c37b8093003e0f742a885690ad6473c03940938eae15e427286e303ee5d0444684950e1e13cc17c863f01be0cfc1c8809f0dee118c0498a230d3257ec1848fdf0aa2402483389951c4e05c40ce80b994920d6c51b40938af21c3c944800f03b20c2c039cf7103f63aac51c8a49146e3b1c51d400586b207242be80050dc61c3c15684110a8e18fc25b828d009e12fc4f18277078e078c15d830f13c609dc00380e8800b13cc371870f066200242be86c3000e0d6405c857909e61b8c294870f03c601cc89e80050aa2046c97b812120b23e3483d8ffb20fe123407c8109107e36f41ad88b5150249d4a3c400586b200242bc857d000e01cc0f186c3039218fc27986e30e1e14ec286850909f2024c002832b0281024e00481e30a7618fc387872901263aaa039cabb152e248455540058632256c2be80fb078e001419e807312da3acc1af8ee71d8a236207dc81f05763b944d9841a817315f4361830f0c7e15e427986e30e1e256c18c8007118a29345248a3d146e0d3c37484510db202e4356814301f609dc074414384ba2314279855125ee050c170938724fe291c3299265117221dc31d8633146629141f9848681f7142400388c51e2d00261ac84f30dc61c3c6b7858b094218fc0e48009055614dc0f083591ade162c003870f0dc60024155853701f628ec18781c903d603a65268a3901d212ba0f5c63f0e1e01cc37184f30e1e256c18c881f03d608b2039c2fd00e508b618786e30c7e13cc387895b0632207c0f2834f045a3c5c12e83e506420b8c5c48b1516665f8c4338b7e86432c945a18aa316062cfc1ad885e85c70e8cc61876d117a52f49428b8081f7128438786e300120aac29b863f039235bc2c5835909e603ec0f0c3c7000a256c18c81e10952442a0f0c1e11efd03ee00485390a7618fc0e48d6f0b1603ec0a0c1e71ee65b94258869681f700242b585370a7635bc2c581412cce566cca6845f08c203ea0a0c0090a763ffa004c6e3288e4bdc37180071ade0d641718a4d147628e452481410dd2002451b42e389421b8ca2381e31ade162c1ac84f30e1e3ffc1e386ff12b60e446f8811503d726cc19a4147828e2a7c545831115620b8c0df83a1018e2b546a1887e828f0b8c0638147064207ac5744321828e3d6455882e3028e031c39b858908ca114423a8a5d0c762b540df83a9227e1bc475e852d06e50b8e0a38ab105c6029c1908ae907524eec55f8451058a1ba4a1783591a850dce1d98a748643051c2608ac927762afc22784e50dc61bdc17181f726860dcc1ce8a8b1a8636fc54f42e3828e138c1628ae91562095c279814b06b2))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc0178c09181613b4608855b0dda4f542c88829162e215c60a927526520d8c6034197a47636f2017c197182a00bc60983e107b90f6e2c083da87c31bdc003854887bb065c2448c14832f00bc60984af0e6e000413383c703c6132208fc57d142900be60584f307ba4de4457876b115a1da445192471152219408f8c150cc2304436a83e110de2a8c0cb8c0726521aa42c9870709a2134c2f08c050c821a5c0178c0287c3300c608835b17f10f7660683dd115a1da41f088ab24a21b94602811f182a1c542bd859109e618dc37b85570a3a511c1f29737180e5b442be8cdf0a9d0f8608f8c1507ba22a44328c110daa13cc372996923364f441bc8aa303f6178418786eb0e0a155c11481230fca2fe21eed4cb1821047e5fc811f181a17fc1ee411f8e2a18c49bc927d1146301c8b092651546285408f84ae87bb3044c9c9265180e636455143db831a00121e6c2952ae90ee614a82c6875f2a8c1d18ab481530d9c1268b2301510e2e08d8ab72d062a92133c24d238a02a20c1c06b323d02a6126932716b1023e9c684f109de11442b9865907ee21dc9288827011e46ec054938a811f023c134826703050dce0008313800e4ae2170c3a5079d0aa61d794628523052cc0f419d87420672132c1fb2b75098633082a884330edc834411983be12ba086d2df017101fe03f81e881f7552c25740b98232292c05c88a3238645840408a4d021a03ec51c41378cb66692086c1191496020452680b91146458408684af335228ea086c1191496020452680b911464584932810c823302045268a37014e04642578137147e28ec14887d5257628e445b8865149245bc1ac8a40826f04642578a370102293409b8a390faa28ea0d4c26f071e5e6209bca490102293408c84af0cb6029c51d82910e7e22dc4328a370dd261c48b785e1148213cca4c8081149a291c3778119095e28dc51d8291250a22dc43286ff318a292492e9870823328ec08c8a3304c228e451b8081149a0e8c47a8a488233098451c870f01022934326826b0cca522451d98a5023228fc18281a908be28f446e939d09d6290437181e882330204526826b060628ec13081370cca522451c8a37257622dc3f0811905ce33847b881fb2b76292208cc2610102293437181370932162c3878219045e291c4c298f514820ffc37f968d09e6146408c82e084c3292428a844d010229345f894c5148e05cc3298e28821b2fc452340b9a8c228da040c6f9021a02041e0848881030dcc5198a3b0102292c52499eb115e1dac37c810d073a0bcc05c83cc821b0984b42857d021a291c0408a4b06e628cc31c80a70e3a22a441b8a4114921edccdb9512821b0984b42857d148202045258373146618e438e88a909da0434c0486d51491043613096850afa29040408a4b06e628cc31c871d1146491c43d845708aa13b42b8810d062228da086c10d117e230c0c18313146d09860408a4b06e628cc31c88bf118628fc1c58a472b5e114c38e86a309de13c445588a308da6064923826504c2060c2b9438b947e020452583731466230c51b91991146491c2298dfb0ae612240b9839b2fda28e41c9985914890dce52483730772228c923866107160aa21dcc0812996292a1c5c44d01020edc18a925f30890dce51d808106e6129c1ca871130020f040a0833528a603520a0c57d02810b5603482d486e728e41cf80811496252c51b43658daa24321afd275069f4b8c91443318ab6029a040c6f90cc21d5c3a7874d14921d5c0538a37147657ac9dd8081147a00145208321a73a0476434916e8037006c08e413f803604fa074c01b01d1082e00d820a861b006c24341c180360702001c01b00050c2e00d8404830f006c0c340b7803602da184c01b21b901de00d807685ff006c17f428f80360a3a172c01b1c050b6600d83b88163006c05842bb80361792153c01b05c908b600d96e883fb006c49f41e980360d7a0efc01b0819071e00d834e8323006c4f1418980362752098c01b13a1021600d929080ff006c4e1406f80360f82036c01b136d01ae00d89b280d3006c4d64055803613d2016c01b0059013e00d8084809b4c2c2ad8aed15f22b3c31a88e68097001c95b40498ab6533a00ed21b0ae61144192401b83fa006c184937a8037015400080550092012c00e804f009201349a3801b031201ac034806d00de24ec487893302d2246a00ec1890e2a0e5400e404f800e388a00ec191003601540358069003a0124025806d00de04c4463936b0576013c711893b125e245c4898d99121d013e02a806b003a04c446393530b16006e0ef806b00d207a4ce884fd30b6013c024804b00360754711807f014e24bc499855b228e248c11681c6803701ac034801d00360124025806d00de062c7e18862807b00f405341898092012c0c481fd03be0c24153893683bf001c02a41898616015400e82d900360c240c4806900d6077c024804b000e388c48b817d1bc63fe2185c055003a0b6400d8309031201a403581df0092012c0038e23122e05f4802430980020152171c66105190b6602a800100d60074098831526f601a402a806b03be174c035806900da01bc9b582d905970e3c1c5407f8092012c03f42c9800a162215dc26b060619949ca42b58de2632a156c3e508d24f4a0e3d303123d01fe0ea8e23124d0156035806903d2) (q (ReplayFast.packedGroup 6 0x2a7c55881bf074a0994574865b03820b1436a86e9315e297413786430b9a22e441381470eb21c4c15b819f24922afc1828ac90b1602fcc9284a3227e3de41ff84d12cd23c7424b85da852b099457481c1058a675456a426584ae2a7c94683b704ca2b5455881c1058a1b540df83a5033e2a2c1ad82952f964f2455f80a514ba1c043e68ae0852b06fc0cf858684cb2ac412b8a9f037e0e9415b819f03c6051c18a928d076e61142be93e3159202fc7a54257951609a455881c1037e0e948c387f30fc263ac55881c10c6218dc5708abf058a09948cd41bf814e06fc14a825705890a560df80a725be0a5c2578a9f052a2ba4053814715620e8c1df839522310a5e162829515d22a7c1d681c10b9a22d449c8a8a852b48bc053428f8dfa0c6414242818dee473400284f307d109c6a029209249d08bec3480b8819f19ac11781e505220bb420a80cf0321096693283ae8483191c1bf41d795a2526457a41c1828e2b9a0cdd1d310f5058e36a94cb115220dc43292a50bc2058cbef86fd339a5c6a0b1d4cb1152219436a92a50bc22f8c9e88ac481f7067c1d081e320d241d43a3907880ff00e40df82c515621b541d0807f2792124c55f88a321fd01fe55886ed0bc201fc2768127151502060ec84ae80ff16642cd993115c100e656d80fb15ba2a7455780b115be23a436a8ad5299622a445188ad0fc2219401c807f0ed2020435486b109e20d8c5638a8906b6090203fd247007201fc04040fb95b62abc54e80fb095e61d454440fb81622b9456f40cd8aea02e2058cadb038202c454e80cd064a1b8c2bc8aaf0746066c54440cd81622a740e08451124202e40b18ac704b2033452d84af0c76098c2ba8ad90b36194c8b99264816302c40e0864b03ae2b1c1bf84af019b033407d8a5a83af07043258aaf0dd21264c9c88b9116e4cbc43286e30af24d6452d81d7151212bcc388665054e14544aa85e108ba4f4456b98f7051e2b620e9c575095d070639b8ad515ba2abc3ac91af153a074c0e080b1864a058c0588ac683a71cdc2c492b883831ba436a946902e645ec55791af153a2ffc25799a9069e22d2058c0b115ba49249328a7915b2196c0e940b188a22abc05880b901a205cc714865b04e102c656a8465075236f41b888b9246a18fc1928163158e1cdc00e8173050203442c481e3215a4294b3781c10162296c13a80cd095d0a069c686ad158e2a74a3c80b904b2296c31d80cd04c665bc138c4af0ca615d456c4259958e319407d84ae82c723ec56a40fb958e058c5448aaf0cc6637c45a9275231e5a0c54e838f069a07040b9801c819b2a2456d9167155d0296336834c80070e1c001407f86c64ca45634077814a2a5457d8abb15d2570403f8391155201dc32f866515ee5f7c25786eb03b101fe5788afb06b20e3c56f848b14ce45bc998889b0bc25f7c3e880fa80ef2a5457d8abb15d21c3c36c835b014a2bc42cc86e32b8215e49ac8aa9062201fc03b8adf015f45bc44a84ed111101de32086ff09e60a144ad831905aa01a4257828d04b20a94ba1827100ee048c86a407f8af21b8c9ac8aa9014a2bc42cc8abb0e1e190435486e709160b24279807f050a256c18c8069051a59941f7830c80ff2a54057848b00fe5702057cafb15761c3c32086e32b8215e4263935908960ee434b8aa908b217840ec84af12ee01fe057870f0e46112c14a82a308b65ec403f40a5852e15e405286210cf24b42052c5790a860e440668a670dc22a5457d8abb07f63cf4c3793d9146207bc0fd85e10d161a3457b848f0dd60294b47987105ce226c19487d1050103362bc83fb01990b96181826b31f50b2657d8af72fbe1bac093428f8cd609d41d9822f1d225e72141c3c905050886528835b14c507761db83fc828b078c85280db8dc656a416440d1a5320d6400082210e6e101414794c506520e3c31f81dd081a161437e80d125360ed406d87ab028a0b92206c63f2f7a5ffc4a684c7113217448d64405800253141948221071e15e41ac81dd8cb61014228927703af2abc56d8a5b22ce2a2206dc1dd03ae03c406d428f8dc60a3a184c4f7063a0a12110c00104420ed4000838f0dc61c3c18487ab081a4eec380875715e22aec5338a9515f61b5c101934d05e6097c31a835b26e25f7c18786fd05091036aed8001071e1b8c5338ac504be18ec228828f06b21bf456f8af70c3e21ea202ca851556295c8b38ac288030bcc53343fd8612089a07dd7a701f50dfe22c837e847b60044468757080215f4c34823d07fa119492d8cc7168a113c3178aa68803223411e840107fa1d5ca158cd088031d5c67343fd911a08f43ab8cda847b60041fe823d199261a4053857d19820b1465386370daa4f4caea88a90d522194200916d18a9100636a93d31146491c3f681771156494431b95d509e21ac465399792ce631541ad83aa87fb60041fe857d08024724662440187fa15f420094591146491c8e484510ae605dc54d440187fa61a45a19459115a1da4c00857d23722ce21fec23d199e5164456876907fa46e465f43fd847a333ca2c88a3248e4e3427886b108a215cc9e388af0ed622b43b488a910ca32944cf863706c62cec2c881770b26136c629835b30e20f4c1d582452d3108f61fe94b1115a1da4294871508ca506411e43fd953e0fe6003980087bb1b54ae39196805f) (ReplayFast.packedGroup 6 0x3fc2ae96c11c8208d471640178ff61e644058813006e00446f780430b3e16742cd80171bae041ca98875b0002008c6ff80271b4a02246e2972701e212642038e772b6a3a02013c0170ff61e640088def1bae54c42ce80371016010c2cf81070eb642cc00080231bfe00a46c883832e4a37148ee816b1cca0c7c71682991ca2090c07280668047375c0088d9102e606540468da520ca371200bc80b0f3600dc0088def008600a46c8859f0b3a56e408281110eb637fc046808b1b8a369416d819f026900460088e41002e05840118e73004e08cc11d82371d0a394404280fd1c19009e0138dd70066008c739801702c20044720804500a639ec014859f0b3a166c10f87c90f7e1f1c40d802b04a6011c72880551cf210ccabb87711b4a03840738ea11c1a371473b81b52a4e126420340558882040400c4047802e00ac129859f0b360044720821f0f7e009c6eb8033004639cc02280531cf600a4bbe8e790882275c706402b8b3e166c0088e41043e1f043da80231ce6005c0b080531cf61664716820704fa00ac21984371cf23a140c4825b1ca202d413f8da48057167c2cd80111c82087c2cc8017004e1f2442987c71bae00cc0118e7302c20114014877101c20aec2f68e84804f008c739801706760cbc6c883068047005c1998e6d02c2004472080531cf6167c2ce859b0b3210bc0118dd7021e016c11d82371d0a39441f5880f10161f1c4098223058637146ba843f1cee10242948e81039a0532011c0531cf610bc00b83331cda05840088e410052167c2ce859b00b2203c40587fb0f8e204c3cc821f044608ec11b82b705863a147288dc51aea03cc21f82b91cee37fc203953d093239846d24017802239040298e7b0b3e166c7328239043e1f04406801700aa39ca00bce650022390411c859f0b36087c3e0879100a639ec3e48853008e3a1497b8dd70f6a018c71680ab0b725b0c0158027004601140148599017a2bac0948017021237fc0e1818a817b5b0c01380230066167c2ce8001024a1d740c5817b1bfd02aeb618027004600a4095812d021200040c58dfe80c7167c2cc831f0411016e2cf859b0022390410f87c1101a014c73d80558b3a16645b04011a5ee0d0c73683371cca0d1c1a080531cf600a46eb805b0fce21cc0088e73008e3a141278445328a38b418f889f1ca238340af80fd009d011e2cd85990e06091c21b85ee8023014c19b8341068e375c0198e65068639ec6c8859f0b3a16641f2842f07d6203c40587fb0f761e640088e2d03de22cc9038ed52f461b94142938700aa02ac0438e77008e1d6c0848e812c7637fa02dcdd71cca39ec6c8859d0b321e443da880d002238b490386e5050a016c5b08e7280b7140c73f40598b3a16641f540539c1a4bdc6eb80291b22167c2cc805b1d0a07f472880630ff6014c739850f09fe01641bd81211c5a08ac7328e6d063e08243dc889e80c7016c74292f71bae36442cc87990f7a035c6ff8e970a6a018c739850f00b20dec71680111cc9018e08b81ad2b1639dc74b85290b3a166c02984251af9016e03192f71bae02f4739805310161fec3cc80d7102637fc02d8e9681af00a4084953d025236940008a2e817b36442cf859b0a1e13fc1bd8e65048e087c7208341068e0a12031c7c1101a014c030ce730a1239fa02dc59d0b3614a429e8e770856102202cc44303fa5b0c5f78255005607c4116905d2ca1014e2ce859907d61b042118e770a7a5552014ce0d005239ec0ac81551bae4bdc6f7402980b2014c0308d910b3e16742cd80291bde05446eb805b00c6390410f87c1331237fc085875d011a022c6e282db1b49018e0148def02a639940a88dd7029e3644031405b805237bc0a98e6502a2375c0a78d9100b63904031c3390869016e030859f0b36087c3e087c30f0e016c6e281bd1d01016e0a88dd700b60234cc48dfe80b7067c02d805900a6167c2ce96a10eba39b408581b11bfd00a602d80610b3e166c014819f035a06dc0da8dff1cda371404680631c82087c2e396a080c7053c6c88337068e39940ab84351bad00a602c805300c2167c2ce859b005237140318105022e043c6ff8dd7011a055c3ae8e650f820cdc10f8e4080c7018c030814f1b22167c2ce859b2bae562c90185291cee102440c87c7043e02f2014c06300c2053c6c8859d0b3603c401495d72b16480c2948e77081220643e38197017b390419b83411cca02f40ab8dd68053018c030814f0b3e16742cd80290042052406b810f01b20adc6eb849902ae399419b833b1c8208743e4881b080e39dc21e851f2641065e2cf859b043d050603f80070dee638c1db8141013a029c62b818d028f078c7fc4141813a01fc11883b707290276000807f828e06fc5588257095e065c162807f15d21d643748dbd1eb622dc2f0886530e22a2a03fc257095e065c1818665037e067c388833500fe0eecbe59263090264ec23f82db013a5d8c172980100aa16dc3a182de80ff065c12b84af037e067c0a381c1153e01fcc0083c1072a05020cbcab1037e070452e826515d20b140cb99ea84cb095c2578265153e09d452e814703820eecc1f82c502e667ac4519247052a2b549de87ed15910a5ec3d8641054d0a5612b84af03824f2c52784dd157d09965588a5d037e07041d0817f234a1db445799eb0589095e14a84f304ae))) (q (ReplayFast.packedGroup 6 0x9e401e802c80631164387864b2b8215e433197ff1cce131c8d6803100f62452030c09d0461016e06e866305790166388809e80ab1a1c209405183ea389a027c3bf019d011e36b91f8808b1cdc13340438d8e04fa01ec713061100de3878924806b18ac1094033a69e42b2018c3ed07c500ae04c82ce804f508c18040258cc21c4437185490c7e0d4c002402389e60de200bc72933b1003e83c800f01c23a3400b8f6901ce038c072912b1e32439433e837708e6105a00bce8d002e0b6c0de9134802f003c7468f1901d644ac89a81bd09664b0c07a400fa0f200c47f7800f1f6a041c0a8801704da04a200bc027225e00c47f780230a5644942948017225644d4219800f1f6a054401980431d1a1e543ba802b22020d4411c8243048e432486b90e5226e07bc2ea810300fa00948f582cd051900ae0188fef0086003c7da803302a2009c8978017225610cc3ca87750f1e1e6c011852b224a14a489a907925f2002c1229137008e5932011c0311fde003c7da916500623fbc0078fb502a2041c0229134802f44d483c8023006e00ac892843b004e44bc0188fef001e3ed4083815100863a3407f84e90c82119400b85290ab2503420c851b23e244841ea865f010639641f3828d009e1fec0b58799220204ac121824726de439489b828b050d005e0188fef001e3ed400b96f91cbd005e015912501fe10ec0188fef001e3ed408381510086005c01a8053036647648808243048e43943479136805700dc013912f00623fbc0078fb5020e05440218429226a014c83c80ff005644840038027225e00c47f7852b0852003c7da810702a220fcac1819908ca17acc889136806f00c4013912f1fde00dc892852b0932003c7da803d20f203fc89a810702a2010c029802b22421e2c40a8791008b001c094403d804e44bc2149125006f12b489a402b888208cc015816b009d008e013912f00623fbc0228051226a14ac892802320f2003c7da96fd134e00f2011c031226a41e47b48fef006e0144011804480a3005c013912f00623fbc0078fb502a2158c749883c802f009c89780311fde003c7da810702a210cc2178437002e44ac890913720f20c2c09c879d0f2201449b790b280a3594423d9132808b01140188fef001e45a47da4045804e44bc0188fef001e3ed40838151008614a489a852b224a04a43ca80512d325974022912a80a300c47f7800f1f6a041c0a881290f322114013912f0a56449489a85291d1a01942b390792c96015488098e9048608e421f90e521ae47c400a82cd00a101560cf8047226e0914a8b90e4808f00c47f7843f08fa3da401bc1a72ede446a013d13500aa41e48138047006e44ac0078fb502da0164013954d20bd01660188fef001e3ed408381510086067c0d081a31ed2446cb218e190e3e257c78c905f097e002c88080eb224a090c6c04055a4ae41e2023c2b720f2011c0188fef001e3ed4083815100aa3da40f1819f0366409cb2d87870f2615da02ac1bd2d99011e023907880a7001cb244047806e44ac07080e730fa06f47b44037aeae41e201ad027001e3ed474680372265009e0078fb50062592c7f7400fa0f200d4007907900623fbc02a9027004e038407e80f101ee002c7b48f190342014c89781550866016424c849d224a503489080470f3a1e843be878906c25a4c178965a808f0154813802720f203c47b48053225e00c47f78155008d01660188e071fdd014e2869132808f042c0d08134804f58dc83c400fa0f2662489a8027224a44cc2a2907902ca3a340074027a04e011c89083d700623fbc0858059225e10bc0aa852920f2014c03a931f004e1e743d087a5101a202442280d307d61e2c2b284650bc612642699137225603fcc884059a26a144c74682f480ab662483c4053a0f200c47f7819f03425ccc0788f68808f145c89940458a82448201ed05f204d00de125905e806b0d748954031a26a620c83c402ba20208fc86491010472091c86b9945226d009614d85b512e1005e214842f224a0f64890401388b21b941fd93d1002600a43638523312a13844e7968f002e65348ed8537004900a632386e507f6402c8cd820f0609005e32398932d1e11641758091139d004e32386e507f6402c8cd989513fe01e450591da802338340f1819f002237bc0158dd7020e00dc73d803500ea1e74014859b002e12640098e77095a3a0200bc59d0b3e00446f7802b1bae041c01880430eba005c7398029088237346d280891cfe371423d97488057005c0158e72806b14a401480171ce6004401e8dee806300a400b8e73006600d40188dd71c5a36941068e0c807b14ac74085411ced00a60148e7b006f005c03040299c1a5be47068e79002e39cc0148dd70057145c73f4029802e39cc0088def008600cc0838e81005614a429580291cee371421c940d027a47c40738499006e02240468da51bfe5b64b9281b307bd00de2cf859d2cfd00ae74080111bde041c0198433002e39cc021859f0b3a166c442882f0f3a39dc3ae80871cfe5b746d28089011637144d38dfe8053005c73980111bde14a429596611ced009eb3e84cd004d005e00b859d0b3200a4742843107d500a600b859d0b320fac2168e790d163a2200bc0171c19009e2958f82804714a401e4017901e1f1c00b859b085e10b421884251cf639e47428e7702da) (q (ReplayFast.packedGroup 6 0x6340bf806480cf05fca6591d71146491c6c94065872e051a031c393005100fe031803f00ca18e403684af24fa019c5528acf0e2609d418240678c7249f437486d533aa019ca34865302e6531454d89df007101b632d8067154a01b434f929680db196c033941d232e2b6c45192df22c2524c05c40678daa37dc53c406594c6294c37486d533aa45ec91e8a5b02e64b7ca3a94c50172365496b84ae80c700fc2bc8aa700c6019457c86e906fa1134c17942e80cb15e401f8a6500c612bc57c8579154e01fc06088b9265e019456e947515de00a431a98f7292a120c2f081d680cb01241b840638af200fc553807f15f2019425780630cb62b749108a7880cb15e457c839d007e2a9c38982750c82199418282a715a20e340b982aa80c712bc1d8810c807f01fc2bc803f14ca018c06088b5231e5e4c01440638af200fc1d18ab8807f01fc58680b9235e368c1b385fd007200fc4519161026e12bc0ef8aac807f1c7475c8d9514b26364009402980fe00c45408067152a00a4543803f0e1e1b8c032811b3272018c45a860d04d2098c93a84af14a20cd40188a8100ce2a540148a8708a6234c46b9325104215bc544808f09d61bfc542828508ba116c0c840658c06046c031c07f00ce2a540148a870cb264e445c88b51176209c93a876900c62a149ce849f271a45fc54483ff09d6126a031c029150e019c54a9939116a463c45b8865106e22e43a5803115021ba401f86e30e1e15e4ae08a8307220e8c1b498c30d4a082c5468065050a13cc54492a52a26170c2f083ff2e362a3a01fc0311502019c0368a948063046c0318031095e00a45438067152a1ba4a1d88b9116a1d2c971807515261994cf58a510606661c2f088ef007e221c547407580ea0d64544407580ce2a543748029150e50ec45a9275006212bc229982f149d018e0338a9500522a1c542811b0dd250ec03188b5151249d49ce406380ce2a540148a85150e4a041ac8a92806300a45438067152a00c454984530cb249dc93e8a890c6251d4546403180ce2a5454183a700522a1c1fb92bb242222d493a87ed02e603440d480b929562942014c063150200a45448067152a00c403a84af00fa2a4c2bc8a8508a249dc3298527151d01f60318a8100ce2a540148a8909da00c4378941511461c549bc857b04822a3203ac067152a00a454484ed00621bc4a0a88a30cb649dc3008451150a15e438e8a9280c7019c54a807f00c601b60368a9280c7018c54285790061018e0338a9500522a2427698d50172114493b865b0ca6018a014c067152a01d42bf80b900522a040c68b0d000a2a4a014c0750afe02e40338a9500621c4c1ac8a930af61164331837d069a12bc014949280eb019c54a807f09e627ac547926511761da408d91c700ce2a5427989eb151e499445a927511721d2c03a80b900621bfc2a583ff110666cc2f08a8d27a22a142bd9479318a2a0203ac07f00ce2a540a58a15151e499445d87690b22155ca9f403180621c3c54987131502019c54a807f00db46bc5414031806201b4549807509c20c141e695c080eb019c54a806d1526046c3748031150a01d44968a8115064ed4c5288dd01724e743588a890ff2046203aca8508a201fc0338a9500da2a4c08d86e900622a343198075297a0dc4a1788b5246a05cc8c7938d242a1ac454082a901de02e463284ae80eb019c54a839d00ea12bc1d6988b150101d6321833504d6498c18192e905f612ec25c96c5240e1312036c067152a00c4321806d150a52a492493c7073a499439c8a8f0cb612bc19a826b24c60c0c97482fb097612e4b6284c53132481a036c0310cc6138422c97ff1cce0a841f297630bc23a6481f8a8c8063019c54a803124ca2a3c08d86e914f2196c2578a8328620332018c8b524ea00a4549863f00622a14228857302e6457c01ac39101a20512018c035006100a645a92e326f2492454680291509019e08d803780da00dc54486ed0eae2a4c03f855b00ce2a1c1b28fab1bea1784cda8a8e80cf01b43ab80750736019a03ac363017201d401b8a8900da1d5c54980a527962a12033c363017201d401b8a8900da01fc0f1855b0eae1984541907120ea0bac1028ff11c421d0c0338ee52f9600f4035812e80eb01b43ab8a8315020e5407d406db13a02e433094a32b562a0201bc6f7006e01b454992e710ea5d0437184f3004a0844002406d95061c5401b8075150e1bdc388866125ce21d4ba080670172078c04199c3150215ec01e86410526077201bc07f00ea2a1c54186f70e2219843ab8a9300fa19044d480b903c613cc0418a81006e0a34042806d00ce0de2042c0b90e22520c25780df2565020e14f945680fb1d5c5498075150e472454240758afa1bdc2a496d1073a01d42bd836303c6671203cc363017101d637b857d0a922a4c388830506c601d405c81e3006e132a033c11b00fe1aec36986e30dca2a4c546863126f2228c45692470ed2019c03c8a8527962a242be91b9150d01e60b98a930cc21c443208075150e57845448581017205fc54080372986078cc22815d095e1d1ca3e40758e220c141b180b902fe00dc54040678ae6486c2298a890afa2a1a032c6ff0dfa2a24ce38a8e80c7074c547403784de09d45418a51256212ba01ac03709c257042bc86e3207a131c73383cd2d1e02541c883ef006a) (ReplayFast.packedGroup 6 0x3c45a0801f0092001c072401f81e2007c024c0f103c60124329865b01ea086c0f184af07664754079404983c603d453c88b70dd2012436c88650e12156c078946706b22aba024c1e306b603dc53c88bb01ea0d640248aae81ef078c329865b01e603d6003803281e712bc5f88ab481e3016405c40ef800e00040f18757215903ae1c7817081cf001c00080e583c6038e0c68051200d03861c8800e81b732ac5f88d1481b3067c26540d78de63eaa069c6d90622182a067c11b074205fca6387f7246a1fb2038c71b0e3a1a8c352860300e20dba066d0fd0e8e43e2065c23d005d03260bf849311465a04301860123a102f61229870816f5e5c16c40ab9c4602aa05ac16f2dc102ae0ea80b8815356c499e8694814b1bfc28481eb249e027e2bf920880cb1994032409b833e078c00392b4812b475cc4b860303750246001857a811b0e540074059800e00040f18373214a4d243ac404fa34e52fca094047809e0a440f2827304ee0c644ec401780b22d543748017169a13b4053809b1051005e02c8b550dd2005c5ab86d528d205cc0288b5700b2531413d8b18802f02e40f18007215a02e400386e30e1e13cc02383590dfe01440c68093002e408a02ccb5900b22d5c3ab81e30172011c85183e10135016602c8b4b164e114c33080b928c2228c923857300a2001c94740598e2a01645a696d10afa0e7494683c1215d0166053808d16a9011e053805916ae011c5ac80b90bfa368c96e8b4d169649942798b53000e27aa02cc0b903c6001c852805903c602e4003934880b30c4c05c404b800e42b2023c0470dc618fc3ab8d6f03ee4eec28680b903c601649ae94410095011e5ab8b55008e2d34046c08d0bc20d92023c09116a2011c5ab85570ad602545a5995d1692139c05b409596aa1b5431e86e509a21304270868b16920ab42dd4091808e13445ab8557275e4de2023cb570122178404a8b510db64de44548865008e2d349528b54808f2d5c04a8b5126f2228c92388a910ca18c404885e10aae2d5424280470d522d4c994811f1695025604885e116ae155c2f88b5516a61bac14440918cc21c440488b4d09e61bdc04a8b510dca18f42dd85bd0d2e14247a790c120e502565ab8557286a4de2048cb5716aa02361b293cb16924f445a893790bc622a45a98837339a61e2044c3150319020e00380b880f7000472f4075a65a44e416b864306ad019613b838506360ba2031c1c51a39015e12680a9168d015605c818d1c4500fe38882e2806b00040144027806a299c0018d6f14ca009c52c803f0dca0fec8cd8a6300fe021452d84f301920de2013c6610e225ef4bff83630afa009c0f1807f05d64c2c84f403f94b2114c001803514ce35bc53288010db636549bc95e11146296c923857302e60e6ca64808314a500d601a880127a265a453185e114c2194c52a802904424b6a01aca630b521904001803514b2198c73397bd2ffe25341f283ef007e294c512805514ca1c3c37195c1098e0bf452a91ad03220e8c2f080572a220f2c11280da80ab51c452a403f800600d452c8e6707ea0fbc1f2894d2ffe198c22c8a630dd216a4320871306fa0a3401f82fd004e12bc13c813100aa01ec32d802d0e7246b418e88b90bc217ec2e8932f050a4fec371863114c900d6031865914c6000c53c88b525c64de453280352b81018e0b9865908a638a4531403f8a0a5ffa001c03f00c615e401486dd00ea000c38d88a9115e21943b5839b14aa00a403f8a63044245bc330808714b612bc94982e10171000e03a803f0af20e6c008802900c601fc31c91991156000c55b8cb72f1e46548c28aaf04ba15f425798371559000e01f8029233222ac3e880750af20e6c0318087095e4ac4bd380b900ca0ef41f88002810f198414b406580fe00fc03a8029233222a443288ab0c7215e41cd801100c62bb41db978f230a45bc032825d095e60dc56540758af20e6c036c759001d01961b196d12f961c0456b403f8af22be42bc803f15fa018c03f8065017215e401f8afd15720e6c0f18219074a4b92032c24906c62b4442e884b10ca00a48b78ab880c700fc03f857900c62bf4032803915f21bb42ad806d01720d8c568885d1f5637d44258af507fe2194cb4987915de178436b92a480db156c553817f0c2e486a032c57900c62a9c01f8afd00ca2b441b1857d017206340f1921c80cb15e4031803f15fa114c37b8529154e2994131802907320c4403280b90b02052c0658feb1cbe3ec2032c821108e521a031c03f00ca01d4036890514ce2bec569863904c6532c22988ab30322bdccb4806315e101b603a806500fe021c31c806d00720224045ccb72995022601c88e7159d01b603689a90171021e03a806500fe298c52c80850106296a042c6d506ca57842f093d11b29020e330988f0172020c52a407d845e12ba03ac06514a62a6c552807f0c721b54aea919709d61ac445488ad0fc21da45408a970b220d6c039855711aa048c1148aa080cb00fc2bc806500ea2a9436a9197115a01fc552807d009200e203ec03f15521be4388805d0af215f4b6884f312b6032c54082f907321c0410a8ccc80eb15e401f806500fe01b405c836315f6532c0b188ab15be4cbc279857f13d6004cbef8af1292a00a2036c26302fe475c6c9836f246a1a94456919680cb299c52983630172)))) (q (q (ReplayFast.packedGroup 6 0x2a949ce88510eda5a0c57284ae80c30084004800500c2186401c8029001a007c5618aa509da4e7446e885115f61db4b4184af0eae1d4a030c0210c9a0184034826f057e01941c482b304a20cfc03a80aa80d3008402280b9243a2a92030c021017200241c7802901ca00345618aa508a2370a010c0050042031c030858903c601a400280c703c6429483a838f0e523622034c06f031900860348077000206340f1800700120014850900705d63c7c0ed96c50166003401097d71a8a01aa03bc00101d501be1c7907480d30004075800103c6001c002818d00de401a004c009000e00040f1806880df00040ed800d0ab64d0459540698af24292004c009008b003401440098012365c57d4009956e1c3c0048acf068a12bccd488b5231e14bc1c54009800a4c9456d400584fa1c3c00486bb0d861b3c002819f000200d403f800d003e0d64022806f15f62a9456783a30faa6294a8f92bb095e22d48c791870c0601dc03d85790a42147408a8335060601a404b81f31ee101ee47e88f9011e2b0a03bc005006a0034000807f008a2bec00f8359154a0e8c1b8876900de2b3c2ab807722fe2b0a03bc005000200d400f8045001a2bec0378359154a1f542578acf0ad215ac17f80090d861aec38783c507464aec45a918f230e180c0f0932f0d9e15e4869852515da0f9436f83350b5e11bc2f0931c80df00141ac8045006a007c006800115f62a943ea8118808b154c002c009062a00140228029003e003405c8009154a06340f1817f0956401c03d858a808b00141ac818d0052007c00680b903c62a940bf90070afa033c5674005801202240028045254101ae0be8b24808b002435d86c30d9e020403783e1071e078c035829d266601ac67081e300f65e7c022908680d7078c03b807b1b5201ac02240818e1e0014049407b878e01aec8f8317063201aa03bc58b1de501be0f1872901a5019613782ca80c70efc257405795a62bdc2018ade809f141c69e4045808a015a024c17f0129011e8c792e3233e1a9438d402da30a2c7a00fc00d003e0b1468e8ab7000e000400b81e3005a33e407181770136114c3f68367214a5e5c426923506e20e7403180db0cca145413a9185094a01bc39582d11a0900b6016800d156e001c00081e3269d00b60068ab7000e000400b81e30e1e240c67880e308ea013c5df401fabb600340738ab6801b0034c70801e801b007c000807f001a1ba4387804925be1bfc0a5802d00ca22e445b882710ca61c48b685e10aae01dc0239499095e1f5432d916700ba2a6c52984f3249e19344ad828f07fe10544ec849f153215e407493ba80ef007c000800d0dd200b40248065116e21948b6855730e217840a586ff25be01dc2f18947154213cc92793d9013e153a03bc9471545019696f86e931be12bc0238259297900b600f804925be000400686e90db22a5c279802d0bc2019403b8ab480cb1bfc374865324ca22e445b874b10ca0192016c049001a007c00084f30dfe1ba436c807b156a194c93288b9116e1d2c432802d00cb1724ae4870507fe15fc24d402d803e000403d8ab50e1e003402492df0dc60dac18c84f312b62a5c37485e31566191491c93d9014a0fccc6d802d018a1a2425783bf00c901ee006801f00924b7c0008a970dd201de0238689095d012600f800100fe003437486d900922abc2ad8077156a1bf403d8aad0cb264e424888b707fe21943c2870480f71bf42ad86e90aea19a4257865b14f2124445b83ff27f101de2ad94391141012600f8001001a02c400f800100fe0034374855b22de464444991611066637cc9c94bd24ca12bc1ce804915362b3427685308093007c000807f001a1ba48b7889322c2637c2578575075e0c841938ac0801b007c0008abb00922b1403b85e1000201fc1908adf08a24b7c554800d15ee011c257968303b2338c3fb400d80024b7c554835b0db2166c37581270e0e076427884ef11362254257874b24ea1f7c0ef85732b762b4c0c08655001a172a03bc01f00022aec03f8049158a0c8456f84f30dc60d6c36c870f25be1bfc0a5836b12b62aa418c8077010201ec57b86eb015e12bc0c18ad30b1e155c7ad872904e102be00f800115ee1bac55d835b0db216c40ec81fb24725f7a03dc00115be4b7c554814b1576067caa584af073e5d0cc63807b067a0cb47f24081803e00040248ac500ee2aec03f832115be4b7c554870f0dc60dac1ad98db01022bdcaa598c7095e0cf4196839f21f1020600092df1552171437580a532a65e94bef8080814b052c0524077803e000455d807f06422b7c96f8aa906b6299c31d839104c661fc00884af008e077c57b8ad310be19542698af132ca208a024c0772775009637680ae803f009400f80490e52050c03f40d3800e4292024c01f062601fa012c01f02e201fa00fc0d90092007c01295db15ca00e425786ed0e66034c54b40258eae57ac37186f7004a0a04acf40d981720126077801f803e078c07a401f8092007c0f18abb06b60364466906681b3078c1ac8ff115be156c2c490a08093007c07880f706aa03640798049157503ce07980d9803e03c40f18aa9000e05dc06c40f7803e078c07b8aa9195e001c07c40f781e2007c0798abb06b60122079c0f102ea001c0f184ca81e3007c5a381e330ce063450894a4809305fc1d08d86803f) (q (ReplayFast.packedGroup 6 0x2a6c03080bd0172017c554818d015a00e402e802315022a5c1ad81e30032415c195832f007502f602f8aa900c202b44d4803880bf2a94030805f116a4b8ca65405fb2722a6c03086d5283a29e402f8038816f24e445a90e321be464a03bcadb00022dbc03b80c7186a02dc667918d018502de0638c35018a02dc05e88b4818f2dbc06388a323860db466791612926063c6b540c780ee518408d40c58df2001ca4140c387f235aa05ed2e324ea48a403b40b796de35ac93294931ace2fc461a40b58dca1362048c09127c60e32059c00700fd02c600c806c81470d6cc4f4073814601fa00fc073197a007c65c86e901622cdc9788073197a196432d865319621de401740b180e632f400f8cb903962a62039c01f197201cc192808b196902be2c8885724ea4b8c0cd4073997201ccb68839d016101ce0578b37194201cc01783a50163328400f86d518a20d6cc504073803e32d46508cb10daa266c0588bab0c723ae4aea88a5115222b445786a90d6213c426b84d50fc221943b4876b0b221584c008c5106b601ccc3883d3048a014a058c2b7196a32c413e8ca1003e1b544cb899b18a20d6c38d88a9114622b44578865248e1da43b593290b22164c1e986a90ac210cc26b80bd0fb502be00f89a9064a0d8c6588cb5197202b62769329109620dc1b295130b861fc2055c2630c720a0c4b140a98406098cbc9896307924e4a052c00d2151028e01e816315f5024613a9426800b0014048406d800a01b2046c0050119027e00280a2809b0014026409b800a611204cc0050eb1025e0028396812b00145b84093800a331a047c00516c902260028b208103001457c407b800a2fca03bc0051ad101d60028b8680df0014673406b800a316a032c00514c9018e0028adc80c300145534057800a2ae2027c00515a101160028b8a807b001457e4037800a2d12019c005170500c60028b30805700145d34021800a2d7a00fc0051975006e0028b12803300141ca4003800a26440c6857b00065f2c936826f0c9e078c00f809900320e0400d850b0185007e002818d0af6000c1378991003e1164205401f800a02e42bd8003003e0634327826f24da26440b985870b161bdc4be874506920b4c15880b70036113401e86d324c612bca228ce51f3a246438d83ff000a2b443f693c13249007e002857b031a11c40e482b0803300142bd864f031a09bc4c882db013205e41c0802b030e4f5c98482ae801b00142bd400b800a0e6a004d4e51ec1001600280070002078c0194005801200140228a6280130024005801900720f6cacf400b804201ac03f8737000a00a4006801907225704031800b009d00661ac8029001a002456d400b84c60e8c46e80c10d625472004c06b0c7e00dc018801f00120e7429480050016015c25786650d321a540308449032642b405a825b0b0a489c256801880c3002c1e4839d0a5258f450989d72eae0c2c88689ef144e441a02bc3a7080100de00480310a52627401b40198032425201bc39d03c6195c856403180120e7429480450eae00c40f185890172475457d40318eae011400f800915f60e9c1d1863f095e2a9401b88ef246e17840f6401f8012007c018863f0d1a011401bcafb006e0bda018c757003f00242948005003e199432f86630cc25de42578585083e0e9c02b914a803f00241ce9785003e0014070863f001200c4006803795f613b41d384af2a960d2ca628af3089a05cc4249264803f00241ce801f095e0e9cbc2811315f60034018401f8d1e0014070863f00120e7429480310696003422684ed003e53dc579856f246a22ec450978515f5007e0028031001a298c13a863f0e1e2bb4054820321965e14a6281f90b0a16240c281c68013011401b8367001214a400f848b15f61cf445a918f00c900de01b806080c7003455240378c7e01ac03f80090a5200c400680370276122c57d83710e7a48d445e939d0ed62b0c03184af0cca0d2c13a82a7089a29dc1c64063800a00c40068a6302762eec57d4037801200dc3948063227e002492b8729210d018e01b8009253a576c29484050b1100de018800d001214a4bd48afb056a05cc88c80d10b11007e3ab99008013007c004807f06e248d49ce8005076a00dc034825f00c501a60138a5680cb0014014800d145500de01b8061808a2a9201bc0090de21cf445a918f230e00a200fc00900fe0dc491a939d0ed21cdc29480050b12011442e8593159e134456189cf20790026004801f0043011457d401f87860edc00280b902fe01741c881f6801313b4002857110a21db4004801f14ce4694554401f8786078c0c690070e8e5292004c3b709da15c4923885500fe506457d40058042018400481e3004201fc002806f0052003400f8adb15f601a49ce8173246a034417b83708013008403f806500de114400480372d8a0014014800d15b62bec9ce9277264a48d4328865b159e0dc40e784af073a5e7a037c02100120114561406580420186014801f310a019201bc64d00c200dc1c787572bd100de0308021006e019455b40378042003401b4061804201ac010806102e60114034c021000a2b6c57d82b5073a0e8cc458aa480c30084004800500c201a42c48619007201ac014800d15862a949578afa80d30084034806b803e2a0a034c061015a0196002802100720024014800d1586) (ReplayFast.packedGroup 6 0x4a3c5a198292f2500b6019801706b6008400d91991152219436e80a71b622db401b80170042006c8cc88ab0fa251d45be97a7001600b201bc01706b6008400d91991146470c45488650fc222ac3e886dd0c722a8cbc987c501520e745c28b7d014e36c45b696d1003a56bc3548bcf004500ce00b801b006e038401091991152219400b86eb30e217841ad83dd1d52228c8e187e10dba029c04c855b0066008c01086dd167e5e4c1ce96d108da0072011d7530dca07ec011830f064500ce0108b3b16d600cc02140378042005c00d91991152219437598710bc20d6c1ee8ea9115600dc053855b16d616fc9e8975307ca0c940fd8a01017100de01b8083003a008400b801b2332228c8b099391d52011c9738044808f4a3404c40378042005c00d91991d52228c8b080370afa4994022d47516fd00de8088031801601b2010c045004201d43748739006201d401b8089117a1dac0228017074e460201bc061006e1c4c45b886500ea01141d98031008e11fc00b8b95042d011e03080370083002c8c2403383f65d4a010c021008a196c32c86530112007495e80328043011402081730042196c04494c500910086022809500424c9400e4021808e008402287770129011e04a804500ea011c05385890ab612441ff89e48083025402088b524ea486a020c04500ea1ba4020803724ca1ce4019865b17e20222020c04500ea1ba4020873c80c3005c02280b91b3a029a02fc6d50dba046a02ec00731c501561db83150135012e9de80c4808b011c022401b8026006a023c083008d012604f80b8808f011c01b8075002e60040449875006101061d18016804f020cc71401d8082009c04780170e36228c00e8b67008f020c9464041811e1b745944027811e2ce459486dd0dea02e200ed16123864994cd497cf16c6074458d4015813242b2009c013002a0074023835f116a299c1d480c0803b00540f180990095004e00a804717ce0ea40098ba1003a02dc5d7401d8dba0ea4a3a82c51b2a2004374835b26ea36349228be105de196c4778b92802700545f3804717aa5f0445a92e326f2200400994b11785004e5ea93d132d217845f0801310762f3200ac041008e00545ea801d175e1984059928e803b13b41d080c905890056020804700920d7c42b85911db60d7c42b805d00820154023859309a2009c1db831510da228c45792470f621dac00e8173298a0e3400a83a517222f8c5c640158c560f3c1e8835505de3dec1009319026600540d580bb32990176020901100ab1be42c38055073a638a02ac587076e078c8414041808e14a433080550282017443688a3115a22bc3d887690ed616442c9843300c20f3c1e8835502b6090c076928f28ea3dec2be88010266017c2d981ab06b60104a5d4061808e01540a0805d10da22b43b484f3073a0e94b689475044e2004369805f00c22f245c68ea917e22f1a030d1b91b0a60bc5c7405f973646e45ce405d80aa19849478027800e009a02ac6f7008e012402a839d074a638c0658007004e007a02ac04917320154c4f9460808f2c4436a805f160a011c584805d162a1c443308641014e02141b28b070e36178422c84e1115246b441b83751952544a02fc04717c62c22023c0471b2a18dc582805d162a1c4427986e507f6256c60e4047808e2c04588805381461c72023c05d162a011c581839f15fe020cc004047808e51d46ca404780ba2c541ce80a72da22c1c48595af008e1aa435884f110ae22545809475100216442c984d709aa19848ac8b1130e20d6c2b085eb00a60eaa02ec5fd1612368c5838b11299605a4451916115fe4af4587865314f101565cc835b17690146005800e809b08f400f4047a4ea4b8c27d9328807300e40238011157617f402b40478022015c023800d00a2486c91a88ad00e1011e012801100fe2adc376855b06c62ab41b280d71bea1784cda8ab4804b015c008c05d011a00640068011008e020401486d9062201fc026802500710136023808100520d6c006801901621bdc02f804d019a638c199950124820f0c1e080dd00a9013600680b100be01342c0806080bb02c403c800d0162067c0f183a100d2067c02e4069833e56aa030c0b903c6017202fc39f074201f202ec17f031a3232026c00d0b0256ac05c404780fe0134023805f00190136026805d060609ac3888643300211ac498804701760e045678af30caa0184c348bbd00710186a9380192f19017602e84ae808f02c4388804d001a00a400c835b033a02e41e18047245e498c19a978d01aa06f423c907280bf46bc57d405d801a0adc02380490171011e1e184af0cc200341cf805d311a00e41cf804710ae0d8ca0c8acf10ba0a7c8e5405d83c60064834404d812e01b402e8097000a059cc348363007241cc002807f226255840dc912d1fd2013429586e530b21084891405d895e00341cf805d01020194179933900510176257800d073e017431c805e80bb12bc006839f00ba017ebca802880bb18dc0344043a33222ac45488a30fa21f848e180ab2f25003603f8aa5001a156c06180af00c1003602f8aa9017a00e41b1805f155202f406284af152e15f4b6880c30cda1c4402e80610172078c23b8a5300860034ce140438a6611648c5804303d103162be96d10e2208f400f84e1060a0b749c040c380c21b5455240bd954a))) (q (ReplayFast.packedGroup 5 0x41ca00cc0030021005e00f8a548027006c007400980121be400b96850026001c00180050016059a00bc3b7002700440038022801300241b3800e801300241db800e8013009c004801900be005c00984770df200ba013c019004e003c0058086804f010402640098cc2009c004928f000e013a004d5d9005a00cc00b80bf074a000c1db831501223d2cc828f5d05e601ec004802a806700b437c83b7005f0174257402d80060102013c027005a00bcc008007002100b6037809300d6002600b80bf074a0adc1ad802d0012079ca8080dd1e9500260049058805b005c05f82b71d3a00b47b194e520c500b60f395013371009e049806f0cc21c4400b888d005e02fc070806b0c860d6c06f8f6503ce3d5a011c18d002900860f192570362638a00fc01300c9006e0018050802b003c0f18fa30029006600780038036000c00c81e301324cca00cc0030132006c0f1826f0e260c1405240038036005c137866104c2015437c83b722b2190c02e81e30142045c0018f7b2a020064823401b84de000401a92df24b205cc00d809d04c2113400e801f00ee018c36c8d0c803f007c040811d149d007e02f93cd149d007602b8ab701162aba00dc001076a09bc96f925902e6061400d84af24c653640d78014803700042458035003601cc32d801d0c0249bc02b86af0101007632d8739116a49d4527401b955e01dc3578ade803300fc389805b272e0e04bed400f8036063400c800f003a003400d8017003e00ec97b88c720d23fe470881a505b63d2200fc01d20ea1d1c04c400d801a004400d801700ae019c55b401d83c6006e00c801b245e01b200dc001002200e42c0857f155a015c6d18aba802f02e402c80170df2009a00bc3b70066005c0108b2516860d6c0168b3b0dda007400d833107b90076019802d167600dc5a38023047a007c3888b4300420d1400e80ad014d00b60198037168e008c11e801f0cc21c44592801716860d6c010805f00960074a6588a911461f84923802d04d64ca402186b10bc20c8c10b81fb058e0b92016c021002e006c31c8033164a00b45a18037168e008c025801d0dee0d6cad786b1016a25cc59f4023814e00cc5a180210046178402183651675010e0198037168e2c9400b8b4306b6008427994cb1152228c43292470e1661c42ab86a90dd64ca455181ff0039008e0198037168e008400b8b43164a010c45487e100be0d6c053886522de2cec0118b3f1d522a8cc3c83ff324e18c42cc88ab104e00bcc1b94810582014a021c0331686532c01040378e6e02c2019c367017206340f1817d00323fe2016c02d002e00c433080830042006c8cc88a32386) (q (ReplayFast.packedGroup 2 0x3c0148057001225e41b180630102013c8b78453112a49d453b8054801300140048056800700140018024800b001439b809900250016007807f0022007400c801112f200a436e80030026005c0058005232e44c445187470afa491c8bb8aad02e61fb200ccabb00230064008800b00621be400280550042) (ReplayFast.packedGroup 1 0x60004002800700290016009800101321984003904e800700140408029000a002401e800d0006019402b800b22ce4b92004c00500fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39956 : (runProg 6 (evenMask 217) (s39956,get4 s39956 0) p39956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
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
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h45 h46 h47 h64 h78 h90 h91 h96 h106 h109 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s39956 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R Z7301 u16 16),(R u1 Z4 1)⟩,⟨Z879,(R (R Z4662 u112 112) u124 124),Z879,Z879⟩,⟨Z1773,(R (R Z5205 u90 90) u124 124),Z1773,Z1773⟩,⟨(R u53 Z2724 53),Z6262,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3809,(R (R Z7457 u16 16) u46 46),(R u68 Z172 68)⟩,⟨(R Z1097 u30 30),(R (R Z4785 u78 78) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1965,(R (R Z5383 u90 90) u112 112),Z1965,Z1965⟩,⟨(R u120 Z2897 120),(R (R Z6557 u30 30) u47 47),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4044 u78 78),(R (R Z7696 u30 30) u64 64),(R u68 Z379 68)⟩,⟨Z1211,(R Z4905 u90 90),Z1211,Z1211⟩,⟨(R u106 Z2166 106),(R Z5619 u96 96),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3060,(R Z6819 u30 30),Z3060,Z3060⟩⟩,⟨⟨(R u45 Z619 45),(R Z4280 u90 90),(R u45 Z619 45),(R u45 Z619 45)⟩,⟨Z1487,(R Z5048 u124 124),Z1487,Z1487⟩,⟨Z2446,Z5856,Z2446,Z2446⟩,⟨Z3376,(R Z7043 u30 30),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R (R Z7358 u30 30) u46 46),(R u65 Z28 65)⟩,⟨(R Z942 u27 27),(R Z4700 u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1817,(R Z5245 u96 96),Z1817,Z1817⟩,⟨(R u117 Z2744 117),(R (R Z6340 u16 16) u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3868,(R (R Z7480 u16 16) u47 47),(R u65 Z219 65)⟩,⟨Z1118,(R Z4820 u78 78),Z1118,Z1118⟩,⟨Z2000,(R Z5509 u96 96),Z2000,Z2000⟩,⟨(R u57 Z2916 57),Z6630,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z436,Z4078,(R (R Z7747 u30 30) u64 64),Z436⟩,⟨(R Z1309 u30 30),Z4935,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u106 Z2185 106),Z5654,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3196,(R Z6874 u46 46),Z3196,Z3196⟩⟩,⟨⟨Z716,Z4388,Z716,Z716⟩,⟨Z1556,(R (R Z5081 u90 90) u112 112),Z1556,Z1556⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5982,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3427,(R Z7108 u30 30),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3727,(R (R Z7410 u16 16) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R Z4742 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),(R Z5296 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6409 u30 30),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z302,(R Z3974 u78 78),(R Z7521 u64 64),Z302⟩,⟨Z1143,(R Z4844 u78 78),Z1143,Z1143⟩,⟨Z2022,(R Z5535 u112 112),Z2022,Z2022⟩,⟨(R u121 Z2937 121),(R Z6710 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z526,Z4134,Z7803,Z526⟩,⟨(R u91 Z1381 91),Z4974,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2228,(R Z5718 u112 112),Z2228,Z2228⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z6928 u46 46),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z742,(R Z4435 u96 96),Z742,Z742⟩,⟨(R u91 Z1597 91),(R Z5126 u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2610,Z6050,Z2610,Z2610⟩,⟨Z3500,(R Z7173 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3775,(R (R Z7440 u16 16) u46 46),(R u4 Z155 4)⟩,⟨(R u53 Z1030 53),(R Z4763 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1913 117),(R (R Z5341 u90 90) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6486,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z334,(R Z4004 u78 78),(R (R Z7648 u30 30) u46 46),Z334⟩,⟨Z1174,(R (R Z4883 u78 78) u112 112),Z1174,Z1174⟩,⟨(R u120 Z2059 120),(R Z5578 u124 124),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2977 121),(R Z6778 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4217,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1418 u27 27),(R Z5005 u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2261,(R (R Z5799 u112 112) u124 124),Z2261,Z2261⟩,⟨Z3325,Z6983,Z3325,Z3325⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z4518,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u65 Z1703 65),(R Z5173 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2666,Z6146,Z2666,Z2666⟩,⟨Z3566,(R Z7237 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,(R (R Z7306 u16 16) u64 64),(R u1 Z13 1)⟩,⟨Z888,(R Z4670 u112 112),Z888,Z888⟩,⟨Z1789,Z5226,Z1789,Z1789⟩,⟨(R u53 Z2729 53),(R Z6302 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3835,(R Z7462 u16 16),(R u1 Z176 1)⟩,⟨(R Z1102 u30 30),(R (R Z4790 u78 78) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1969,(R Z5389 u90 90),Z1969,Z1969⟩,⟨(R u120 Z2901 120),(R (R Z6565 u30 30) u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4050,(R Z7722 u64 64),(R u1 Z392 1)⟩,⟨(R u120 Z1221 120),Z4912,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u106 Z2173 106),(R Z5624 u96 96),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3075 u64 64),(R Z6835 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4294 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1497,(R Z5055 u124 124),Z1497,Z1497⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z5866 u124 124),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3386,(R Z7071 u16 16),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,(R Z7366 u46 46),(R u65 Z32 65)⟩,⟨(R u91 Z954 91),(R Z4722 u124 124),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1827 4),(R Z5255 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2749 117),Z6354,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z249,Z3876,(R (R (R Z7485 u16 16) u46 46) u64 64),Z249⟩,⟨Z1122,(R Z4825 u78 78),Z1122,Z1122⟩,⟨Z2005,(R Z5516 u96 96),Z2005,Z2005⟩,⟨(R u57 Z2921 57),(R Z6650 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4094 u112 112),(R Z7757 u30 30),(R Z462 u42 42)⟩,⟨(R Z1314 u30 30),(R Z4941 u90 90),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2189,Z5675,Z2189,Z2189⟩,⟨Z3200,(R (R Z6882 u47 47) u64 64),Z3200,Z3200⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),Z4404,(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨Z1563,(R Z5087 u90 90),Z1563,Z1563⟩,⟨Z2560,Z5994,Z2560,Z2560⟩,⟨Z3451,(R Z7124 u46 46),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3735,(R (R Z7422 u16 16) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4748 u78 78) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),(R Z5310 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2786 117),Z6430,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z307,(R Z3980 u78 78),(R (R Z7530 u30 30) u64 64),Z307⟩,⟨Z1154,(R (R Z4852 u78 78) u112 112),Z1154,Z1154⟩,⟨Z2026,(R Z5552 u112 112),Z2026,Z2026⟩,⟨(R u121 Z2941 121),Z6734,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4154,(R (R Z7827 u46 46) u47 47),(R u91 Z535 91)⟩,⟨(R u91 Z1388 91),(R Z4979 u96 96),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2235,Z5723,Z2235,Z2235⟩,⟨Z3256,(R (R Z6936 u16 16) u30 30),Z3256,Z3256⟩⟩,⟨⟨Z746,(R (R Z4458 u96 96) u124 124),Z746,Z746⟩,⟨Z1611,(R Z5135 u124 124),Z1611,Z1611⟩,⟨Z2634,Z6074,Z2634,Z2634⟩,⟨Z3506,(R Z7189 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3786,(R (R Z7444 u16 16) u30 30),(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),(R (R Z4768 u78 78) u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1945 u46 46),(R (R Z5347 u90 90) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2844 117),Z6502,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4015 u78 78),(R Z7666 u64 64),(R u4 Z346 4)⟩,⟨Z1179,(R (R Z4888 u78 78) u112 112),Z1179,Z1179⟩,⟨(R Z2078 u112 112),(R Z5585 u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3000 57),(R (R Z6783 u16 16) u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4228 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5022 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u106 Z2270 106),(R Z5814 u124 124),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3337,(R (R Z7000 u30 30) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4542 u124 124),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1735,Z5178,Z1735,Z1735⟩,⟨Z2675,Z6178,Z2675,Z2675⟩,⟨Z3585,(R (R Z7253 u30 30) u46 46),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R Z7339 u46 46),(R u1 Z18 1)⟩,⟨Z913,(R Z4682 u124 124),Z913,Z913⟩,⟨Z1802,(R Z5232 u124 124),Z1802,Z1802⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6312 u16 16) u30 30),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z202 65),Z3854,(R (R Z7467 u16 16) u64 64),(R u65 Z202 65)⟩,⟨Z1107,(R (R (R Z4796 u78 78) u90 90) u124 124),Z1107,Z1107⟩,⟨Z1973,(R (R Z5402 u90 90) u112 112),Z1973,Z1973⟩,⟨(R u120 Z2905 120),(R Z6586 u46 46),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4058 u90 90),(R (R Z7731 u47 47) u64 64),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z4918 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2177 106),(R (R Z5637 u96 96) u112 112),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6843 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4306 u90 90),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5064,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z5914 u30 30),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3413,(R Z7077 u16 16),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3692,(R (R Z7396 u47 47) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,Z4730,Z966,Z966⟩,⟨(R u4 Z1834 4),Z5266,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2758 53),Z6370,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3880,(R Z7500 u64 64),(R Z275 u78 78)⟩,⟨Z1126,(R (R (R Z4831 u78 78) u96 96) u112 112),Z1126,Z1126⟩,⟨Z2010,Z5521,Z2010,Z2010⟩,⟨(R u57 Z2928 57),(R Z6678 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4110 u124 124),(R (R (R Z7763 u30 30) u46 46) u47 47),(R (R Z487 u78 78) u90 90)⟩,⟨(R u91 Z1372 91),(R Z4950 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2215 u47 47),(R (R Z5690 u112 112) u124 124),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3206,(R Z6900 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z734,Z4413,Z734,Z734⟩,⟨Z1573,Z5109,Z1573,Z1573⟩,⟨Z2582,Z6010,Z2582,Z2582⟩,⟨Z3460,(R (R Z7134 u30 30) u47 47),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3741,(R (R Z7430 u16 16) u46 46),(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),(R (R Z4752 u78 78) u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5328 u90 90),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2806,(R Z6453 u30 30),Z2806,Z2806⟩⟩,⟨⟨Z322,(R Z3984 u78 78),(R Z7577 u64 64),Z322⟩,⟨Z1160,(R Z4857 u78 78),Z1160,Z1160⟩,⟨Z2030,Z5557,Z2030,Z2030⟩,⟨(R u121 Z2945 121),Z6740,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4182,(R (R Z7845 u46 46) u64 64),(R u4 Z548 4)⟩,⟨(R u91 Z1392 91),(R Z4985 u96 96),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2239,(R Z5736 u112 112),Z2239,Z2239⟩,⟨Z3260,(R (R Z6942 u16 16) u46 46),Z3260,Z3260⟩⟩,⟨⟨Z751,Z4470,Z751,Z751⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5145 u124 124),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2647,(R Z6098 u64 64),Z2647,Z2647⟩,⟨Z3531,(R Z7193 u16 16),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3793,(R (R Z7448 u16 16) u30 30),(R u68 Z164 68)⟩,⟨(R u117 Z1059 117),(R Z4773 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1952,(R Z5354 u90 90),Z1952,Z1952⟩,⟨(R u117 Z2848 117),(R Z6536 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4027 u78 78),(R (R Z7682 u46 46) u47 47),(R u68 Z365 68)⟩,⟨Z1183,(R Z4893 u78 78),Z1183,Z1183⟩,⟨(R u57 (R u45 Z2102 45) 57),(R (R Z5595 u96 96) u124 124),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u57 Z3011 57),(R (R Z6789 u16 16) u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z595,(R Z4243 u124 124),Z595,Z595⟩,⟨(R Z1473 u61 61),Z5027,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R Z5841 u112 112),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3352,(R Z7015 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z843 65),Z4602,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,Z5186,Z1744,Z1744⟩,⟨(R u120 Z2693 120),Z6202,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3591,Z7265,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7352 u64 64),(R u65 Z23 65)⟩,⟨Z917,Z4690,Z917,Z917⟩,⟨Z1813,(R Z5238 u96 96),Z1813,Z1813⟩,⟨(R u117 Z2740 117),(R Z6326 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3861,(R (R Z7475 u16 16) u46 46),(R u65 Z212 65)⟩,⟨Z1114,(R Z4814 u78 78),Z1114,Z1114⟩,⟨Z1977,(R Z5411 u90 90),Z1977,Z1977⟩,⟨(R u120 Z2909 120),Z6610,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4070 u96 96),(R (R Z7738 u30 30) u47 47),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4924 u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2181 106),(R Z5646 u96 96),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R Z6847 u30 30) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4374,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5074 u90 90),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5966,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3420,(R Z7085 u30 30),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3721,(R Z7402 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),(R Z4737 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),Z5284,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2762 53),Z6394,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3884,Z7510,(R Z280 u78 78)⟩,⟨Z1134,(R (R Z4836 u78 78) u96 96),Z1134,Z1134⟩,⟨Z2016,(R Z5529 u124 124),Z2016,Z2016⟩,⟨(R u121 Z2933 121),(R (R Z6698 u46 46) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4118,(R Z7790 u64 64),(R Z517 u27 27)⟩,⟨(R u91 Z1376 91),Z4968,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2221,Z5701,Z2221,Z2221⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6910,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z738,(R Z4422 u96 96),Z738,Z738⟩,⟨Z1593,(R Z5118 u96 96),Z1593,Z1593⟩,⟨Z2602,Z6030,Z2602,Z2602⟩,⟨Z3493,Z7145,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3760,(R Z7435 u16 16),(R u4 Z149 4)⟩,⟨(R u68 Z1015 68),(R Z4757 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),(R (R Z5337 u90 90) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2820 53),Z6466,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z329,(R (R Z3988 u78 78) u90 90),(R Z7640 u47 47),Z329⟩,⟨Z1165,(R Z4871 u78 78),Z1165,Z1165⟩,⟨Z2041,(R (R Z5569 u112 112) u124 124),Z2041,Z2041⟩,⟨(R u57 Z2950 57),(R Z6763 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4198,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1406,(R Z4990 u96 96),Z1406,Z1406⟩,⟨Z2247,(R Z5751 u124 124),Z2247,Z2247⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z6958 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z755,Z4494,Z755,Z755⟩,⟨(R u65 Z1689 65),(R Z5162 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,(R Z6130 u30 30),Z2659,Z2659⟩,⟨Z3547,(R Z7200 u16 16),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3801,(R (R (R Z7452 u16 16) u30 30) u64 64),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R Z4779 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1959,(R Z5364 u90 90),Z1959,Z1959⟩,⟨(R u120 Z2893 120),(R Z6545 u30 30),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4037 u78 78) u124 124),(R Z7688 u30 30),(R u68 Z372 68)⟩,⟨(R Z1205 u56 56),(R (R Z4901 u78 78) u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2123 121),(R (R Z5605 u96 96) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6796 u30 30),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u45 Z606 45),(R (R Z4262 u90 90) u96 96),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1478,(R Z5040 u112 112),Z1478,Z1478⟩,⟨(R u106 Z2391 106),(R Z5846 u112 112),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3359,(R (R Z7035 u47 47) u64 64),Z3359,Z3359⟩⟩,⟨⟨Z859,Z4618,Z859,Z859⟩,⟨(R u106 Z1752 106),(R Z5194 u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u120 Z2705 120),(R Z6222 u47 47),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3596,(R (R Z7297 u16 16) u30 30),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R Z7302 u16 16),(R u1 Z5 1)⟩,⟨Z882,(R (R Z4664 u112 112) u124 124),Z882,Z882⟩,⟨Z1782,(R Z5222 u96 96),Z1782,Z1782⟩,⟨(R u53 Z2725 53),(R Z6290 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3823,(R (R Z7458 u16 16) u47 47),(R u68 Z173 68)⟩,⟨(R Z1098 u30 30),(R (R (R Z4786 u78 78) u90 90) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1966,(R Z5385 u90 90),Z1966,Z1966⟩,⟨(R u120 Z2898 120),(R (R Z6558 u30 30) u47 47),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z384,(R Z4046 u78 78),(R Z7711 u64 64),Z384⟩,⟨(R u120 Z1212 120),Z4907,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u106 Z2167 106),(R Z5620 u96 96),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3072,(R Z6825 u46 46),Z3072,Z3072⟩⟩,⟨⟨Z620,(R (R Z4286 u90 90) u112 112),Z620,Z620⟩,⟨Z1490,Z5049,Z1490,Z1490⟩,⟨Z2447,(R Z5860 u124 124),Z2447,Z2447⟩,⟨Z3382,(R Z7052 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R (R Z7359 u30 30) u47 47),(R u65 Z29 65)⟩,⟨(R Z943 u27 27),Z4702,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1818,(R Z5246 u96 96),Z1818,Z1818⟩,⟨(R u117 Z2745 117),(R Z6342 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z225,Z3873,(R (R Z7482 u16 16) u64 64),Z225⟩,⟨Z1119,(R Z4821 u78 78),Z1119,Z1119⟩,⟨(R Z2001 u47 47),(R Z5510 u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2917 57),Z6634,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z440,Z4080,(R (R Z7750 u30 30) u46 46),Z440⟩,⟨(R Z1310 u30 30),Z4936,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u106 Z2186 106),(R Z5656 u112 112),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3197,Z6876,Z3197,Z3197⟩⟩,⟨⟨Z717,(R Z4396 u112 112),Z717,Z717⟩,⟨Z1557,(R Z5082 u90 90),Z1557,Z1557⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5986,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3428,(R Z7114 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3729,(R (R Z7413 u16 16) u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4744 u78 78) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),(R Z5297 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6418,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z303,(R Z3975 u78 78),(R Z7522 u30 30),Z303⟩,⟨Z1146,(R (R Z4846 u78 78) u124 124),Z1146,Z1146⟩,⟨Z2023,Z5537,Z2023,Z2023⟩,⟨(R u121 Z2938 121),Z6713,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4138 u96 96),Z7806,(R u91 Z529 91)⟩,⟨(R u91 Z1384 91),(R Z4976 u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2230,Z5719,Z2230,Z2230⟩,⟨Z3243,(R Z6932 u16 16),Z3243,Z3243⟩⟩,⟨⟨Z743,(R Z4446 u96 96),Z743,Z743⟩,⟨(R u91 Z1598 91),(R Z5131 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2611,Z6054,Z2611,Z2611⟩,⟨Z3501,Z7177,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3776,(R (R Z7441 u16 16) u47 47),(R u4 Z156 4)⟩,⟨(R u53 Z1032 53),(R (R Z4765 u78 78) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1919 u109 109),(R (R Z5343 u90 90) u96 96),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6492 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4006 u78 78),(R (R Z7649 u30 30) u47 47),(R u4 Z335 4)⟩,⟨Z1176,(R (R Z4884 u78 78) u112 112),Z1176,Z1176⟩,⟨(R u120 Z2066 120),Z5579,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6779 u16 16),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4218,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1419 u27 27),Z5007,(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R Z2264 u42 42),(R Z5800 u112 112),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3327,(R Z6989 u47 47),Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4526 u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1706,(R (R Z5175 u112 112) u124 124),Z1706,Z1706⟩,⟨Z2668,(R Z6158 u47 47),Z2668,Z2668⟩,⟨Z3568,(R Z7238 u30 30),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3632,(R Z7310 u30 30),(R u1 Z14 1)⟩,⟨Z897,(R Z4672 u112 112),Z897,Z897⟩,⟨Z1790,(R Z5228 u112 112),Z1790,Z1790⟩,⟨(R u53 Z2731 53),(R Z6306 u16 16),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3837,(R Z7463 u16 16),(R u1 Z180 1)⟩,⟨Z1103,(R (R (R Z4792 u78 78) u90 90) u112 112),Z1103,Z1103⟩,⟨Z1970,(R (R Z5398 u90 90) u112 112),Z1970,Z1970⟩,⟨(R u120 Z2902 120),(R (R Z6566 u30 30) u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4051,Z7725,(R u1 Z398 1)⟩,⟨(R u120 Z1224 120),(R Z4914 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 Z2174 106),(R (R Z5632 u96 96) u112 112),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z3077 u64 64),(R Z6838 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4302 u90 90) u124 124),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1498,Z5056,Z1498,Z1498⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z5867 u124 124),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3388,(R (R Z7072 u16 16) u30 30),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3689,(R Z7379 u46 46),(R u65 Z33 65)⟩,⟨Z956,(R Z4726 u124 124),Z956,Z956⟩,⟨(R u4 Z1828 4),Z5259,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),Z6358,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z250,Z3877,(R (R Z7486 u16 16) u47 47),Z250⟩,⟨Z1123,(R (R Z4826 u78 78) u96 96),Z1123,Z1123⟩,⟨Z2007,(R (R Z5518 u96 96) u124 124),Z2007,Z2007⟩,⟨(R u57 Z2922 57),(R Z6662 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4098,(R (R Z7758 u30 30) u64 64),(R Z464 u42 42)⟩,⟨(R u91 Z1368 91),(R Z4943 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2198,(R Z5677 u124 124),Z2198,Z2198⟩,⟨Z3203,(R Z6886 u16 16),Z3203,Z3203⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z4409 u124 124),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨Z1567,Z5103,Z1567,Z1567⟩,⟨Z2576,Z5998,Z2576,Z2576⟩,⟨Z3452,(R Z7128 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3737,(R (R Z7424 u16 16) u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4749 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),(R Z5311 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2787 117),Z6442,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z315,(R Z3981 u78 78),(R (R Z7565 u47 47) u64 64),Z315⟩,⟨Z1155,(R Z4853 u78 78),Z1155,Z1155⟩,⟨Z2027,Z5553,Z2027,Z2027⟩,⟨(R u121 Z2942 121),Z6736,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z538 91),Z4166,(R (R Z7831 u47 47) u64 64),(R u91 Z538 91)⟩,⟨(R u91 Z1389 91),(R Z4980 u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2236,Z5724,Z2236,Z2236⟩,⟨Z3257,(R Z6937 u16 16),Z3257,Z3257⟩⟩,⟨⟨Z747,(R (R Z4459 u96 96) u124 124),Z747,Z747⟩,⟨(R (R Z1627 u16 16) u30 30),Z5139,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨Z2635,Z6078,Z2635,Z2635⟩,⟨Z3527,(R Z7190 u16 16),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3787,(R (R Z7445 u16 16) u30 30),(R u68 Z161 68)⟩,⟨(R u117 Z1053 117),(R Z4770 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1948 u46 46),(R (R (R Z5349 u90 90) u96 96) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2845 117),(R Z6530 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4016 u78 78),(R Z7672 u64 64),(R u4 Z347 4)⟩,⟨Z1180,(R Z4889 u78 78),Z1180,Z1180⟩,⟨Z2083,Z5586,Z2083,Z2083⟩,⟨(R u57 Z3001 57),(R Z6784 u16 16),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4230,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5023,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u106 Z2272 106),(R Z5815 u124 124),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3339,(R Z7008 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z811,Z4546,Z811,Z811⟩,⟨(R Z1736 u42 42),(R Z5180 u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2681,Z6182,Z2681,Z2681⟩,⟨Z3586,(R (R Z7254 u30 30) u47 47),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R Z7342 u64 64),(R u65 Z20 65)⟩,⟨(R Z914 u90 90),(R Z4683 u124 124),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1803,Z5233,Z1803,Z1803⟩,⟨(R u117 Z2737 117),(R Z6314 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3858,(R (R Z7470 u16 16) u46 46),(R u65 Z206 65)⟩,⟨Z1108,(R (R Z4797 u78 78) u90 90),Z1108,Z1108⟩,⟨Z1974,(R (R Z5405 u90 90) u124 124),Z1974,Z1974⟩,⟨(R u120 Z2906 120),(R Z6598 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4060 u90 90),(R Z7733 u30 30),(R u65 Z421 65)⟩,⟨(R u57 Z1244 57),Z4919,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2178 106),(R Z5642 u96 96),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6844 u30 30) u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4310 u90 90),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5066 u112 112),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),Z5954,(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3415,(R (R Z7078 u16 16) u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3716,(R Z7398 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,(R Z4733 u78 78),Z970,Z970⟩,⟨(R u4 Z1836 4),(R Z5278 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2759 53),Z6374,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3881,Z7501,(R Z276 u78 78)⟩,⟨Z1127,(R (R Z4832 u78 78) u96 96),Z1127,Z1127⟩,⟨Z2012,Z5523,Z2012,Z2012⟩,⟨(R (R u57 Z2929 57) u61 61),Z6682,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z493,(R Z4112 u124 124),(R (R (R Z7765 u30 30) u46 46) u64 64),Z493⟩,⟨(R u91 Z1373 91),(R Z4951 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2216,(R Z5691 u112 112),Z2216,Z2216⟩,⟨Z3207,(R Z6902 u16 16),Z3207,Z3207⟩⟩,⟨⟨Z735,Z4414,Z735,Z735⟩,⟨(R u91 Z1590 91),Z5110,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2585,(R Z6018 u47 47),Z2585,Z2585⟩,⟨Z3462,(R Z7135 u30 30),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3756,(R (R Z7431 u16 16) u47 47),(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),(R Z4754 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5331 u90 90),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u53 Z2817 53),(R Z6454 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z323,(R (R Z3985 u78 78) u90 90),Z7583,Z323⟩,⟨Z1161,(R Z4858 u78 78),Z1161,Z1161⟩,⟨Z2032,Z5558,Z2032,Z2032⟩,⟨Z2946,(R Z6749 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z554 4),Z4186,(R (R Z7847 u47 47) u64 64),(R u4 Z554 4)⟩,⟨(R u91 Z1393 91),(R Z4986 u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2240,(R Z5737 u112 112),Z2240,Z2240⟩,⟨Z3261,(R (R Z6943 u16 16) u47 47),Z3261,Z3261⟩⟩,⟨⟨Z752,Z4478,Z752,Z752⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),Z5146,(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,⟨Z2648,(R Z6100 u64 64),Z2648,Z2648⟩,⟨Z3534,(R Z7197 u16 16),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3794,(R (R (R Z7449 u16 16) u30 30) u46 46),(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),(R Z4775 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1954,(R (R Z5356 u90 90) u112 112),Z1954,Z1954⟩,⟨(R u120 Z2890 120),(R Z6537 u30 30),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4028 u78 78),(R (R Z7684 u46 46) u64 64),(R u68 Z366 68)⟩,⟨Z1184,(R (R Z4895 u78 78) u124 124),Z1184,Z1184⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5597 u96 96),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3013 57),(R (R Z6790 u16 16) u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z599,Z4246,Z599,Z599⟩,⟨Z1474,(R Z5036 u112 112),Z1474,Z1474⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R Z5842 u112 112),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3353,Z7020,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z845 65),Z4604,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1746 106),(R Z5190 u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u120 Z2698 120),Z6206,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3593,(R Z7271 u64 64),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R Z7353 u30 30),(R u65 Z24 65)⟩,⟨(R Z938 u27 27),Z4691,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1814,(R (R Z5240 u96 96) u112 112),Z1814,Z1814⟩,⟨(R u117 Z2741 117),(R Z6330 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3862,(R Z7477 u16 16),(R u65 Z213 65)⟩,⟨Z1115,(R Z4815 u78 78),Z1115,Z1115⟩,⟨Z1981,(R (R Z5415 u90 90) u124 124),Z1981,Z1981⟩,⟨(R u120 Z2910 120),(R Z6618 u47 47),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4072 u96 96),(R (R Z7740 u30 30) u64 64),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z4926,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2182 106),(R (R Z5650 u96 96) u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R Z6852 u46 46),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4375,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5076 u90 90),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5970 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3422,Z7087,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3722,(R Z7403 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z4738 u78 78) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),(R Z5292 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2763 53),(R Z6398 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z281,Z3885,(R Z7511 u64 64),Z281⟩,⟨Z1135,(R (R Z4837 u78 78) u96 96),Z1135,Z1135⟩,⟨Z2018,Z5530,Z2018,Z2018⟩,⟨(R u121 Z2934 121),(R Z6702 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z518 u27 27),Z4120,(R (R Z7791 u46 46) u47 47),(R Z518 u27 27)⟩,⟨(R u91 Z1377 91),Z4970,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2222,(R Z5705 u124 124),Z2222,Z2222⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6916 u64 64),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z739,(R Z4426 u96 96),Z739,Z739⟩,⟨Z1594,(R (R Z5120 u96 96) u112 112),Z1594,Z1594⟩,⟨Z2607,Z6034,Z2607,Z2607⟩,⟨Z3495,(R Z7154 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3761,(R Z7436 u16 16),(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),(R Z4759 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),(R Z5338 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2821 53),Z6470,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z330,(R Z3996 u78 78),Z7641,Z330⟩,⟨Z1167,(R (R Z4873 u78 78) u124 124),Z1167,Z1167⟩,⟨Z2045,(R Z5570 u112 112),Z2045,Z2045⟩,⟨(R u57 Z2951 57),(R Z6764 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4202 u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1407,Z4993,Z1407,Z1407⟩,⟨Z2248,Z5752,Z2248,Z2248⟩,⟨Z3317,(R Z6970 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z756,(R Z4502 u124 124),Z756,Z756⟩,⟨(R u65 Z1692 65),Z5163,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,Z6138,Z2660,Z2660⟩,⟨Z3550,(R (R Z7201 u16 16) u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3803,(R Z7453 u16 16),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R (R Z4781 u78 78) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1961,(R (R Z5366 u90 90) u112 112),Z1961,Z1961⟩,⟨(R u120 Z2894 120),(R Z6549 u30 30),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4038 u78 78) u124 124),(R (R Z7693 u30 30) u46 46),(R u68 Z373 68)⟩,⟨(R Z1207 u56 56),(R (R Z4902 u78 78) u124 124),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2125 121),(R Z5606 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3039 121),Z6798,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u45 Z608 45),(R Z4266 u90 90),(R u45 Z608 45),(R u45 Z608 45)⟩,⟨Z1479,(R Z5041 u112 112),Z1479,Z1479⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R Z5850 u112 112) u124 124),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3372,(R Z7036 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z864,(R Z4650 u112 112),Z864,Z864⟩,⟨(R u106 Z1755 106),(R (R Z5195 u90 90) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2716 u124 124),Z6226,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3613,(R Z7298 u16 16),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R (R Z7303 u16 16) u46 46),(R u1 Z9 1)⟩,⟨Z885,(R Z4666 u112 112),Z885,Z885⟩,⟨Z1787,Z5223,Z1787,Z1787⟩,⟨(R u53 Z2726 53),(R Z6294 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3830,(R Z7459 u16 16),(R u68 Z174 68)⟩,⟨(R Z1100 u30 30),(R (R Z4787 u78 78) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1967,(R (R Z5387 u90 90) u124 124),Z1967,Z1967⟩,⟨(R u120 Z2899 120),(R Z6561 u30 30),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z387,(R Z4047 u78 78),Z7713,Z387⟩,⟨(R u120 Z1215 120),Z4909,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u106 Z2169 106),(R (R Z5622 u96 96) u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3073 u64 64),(R Z6828 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z637,(R Z4290 u90 90),Z637,Z637⟩,⟨Z1495,Z5050,Z1495,Z1495⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z5861 u124 124),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3384,(R Z7053 u16 16),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3679,(R Z7360 u30 30),(R u65 Z30 65)⟩,⟨(R u91 Z948 91),Z4706,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1822 4),Z5249,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2747 117),(R (R Z6346 u16 16) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z228,Z3874,(R (R (R Z7483 u16 16) u46 46) u47 47),Z228⟩,⟨Z1120,(R (R Z4823 u78 78) u124 124),Z1120,Z1120⟩,⟨(R Z2003 u47 47),(R Z5512 u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2918 57),(R Z6642 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z446,Z4086,(R (R Z7753 u30 30) u64 64),Z446⟩,⟨(R Z1311 u30 30),(R Z4938 u90 90),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u106 Z2187 106),(R Z5660 u124 124),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3198,(R Z6877 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z719,Z4398,Z719,Z719⟩,⟨Z1561,(R (R Z5085 u90 90) u124 124),Z1561,Z1561⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5989 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3430,(R Z7117 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3732,(R (R Z7419 u16 16) u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R Z4745 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),Z5302,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2784 117),Z6422,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z304,(R Z3976 u78 78),(R Z7525 u30 30),Z304⟩,⟨Z1151,(R Z4848 u78 78),Z1151,Z1151⟩,⟨Z2024,(R Z5539 u124 124),Z2024,Z2024⟩,⟨(R u121 Z2939 121),(R Z6716 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4142,Z7810,(R u91 Z531 91)⟩,⟨(R u91 Z1386 91),Z4977,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2232,Z5720,Z2232,Z2232⟩,⟨Z3245,(R Z6934 u16 16),Z3245,Z3245⟩⟩,⟨⟨Z744,(R Z4450 u96 96),Z744,Z744⟩,⟨Z1599,Z5132,Z1599,Z1599⟩,⟨Z2613,(R Z6061 u30 30),Z2613,Z2613⟩,⟨Z3503,(R Z7178 u30 30),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3778,(R Z7442 u16 16),(R u4 Z157 4)⟩,⟨(R u53 Z1033 53),(R Z4766 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1924,(R (R (R Z5345 u90 90) u96 96) u112 112),Z1924,Z1924⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6493 u30 30),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4008 u78 78),(R (R Z7651 u30 30) u64 64),(R u4 Z340 4)⟩,⟨Z1177,(R (R (R Z4886 u78 78) u112 112) u124 124),Z1177,Z1177⟩,⟨(R u120 Z2068 120),Z5580,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6781 u16 16),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4219,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),Z5010,(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨(R Z2266 u42 42),(R Z5801 u112 112),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3331,(R Z6991 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z4530,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1712,(R Z5176 u112 112),Z1712,Z1712⟩,⟨Z2670,(R Z6166 u64 64),Z2670,Z2670⟩,⟨Z3570,Z7239,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R Z7322 u30 30),(R u1 Z15 1)⟩,⟨Z903,Z4674,Z903,Z903⟩,⟨Z1796,Z5229,Z1796,Z1796⟩,⟨(R u53 Z2732 53),(R (R Z6309 u16 16) u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3840,(R (R Z7464 u16 16) u46 46),(R u1 Z186 1)⟩,⟨Z1104,(R (R Z4793 u78 78) u90 90),Z1104,Z1104⟩,⟨Z1971,(R (R (R Z5400 u90 90) u112 112) u124 124),Z1971,Z1971⟩,⟨(R u120 Z2903 120),(R (R Z6568 u30 30) u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u1 Z404 1),Z4054,(R Z7726 u64 64),(R u1 Z404 1)⟩,⟨(R Z1229 u96 96),Z4915,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2175 106),(R (R (R Z5635 u96 96) u112 112) u124 124),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3078 u64 64),(R Z6839 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4303 u90 90) u124 124),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1499,Z5061,Z1499,Z1499⟩,⟨(R Z2452 u112 112),Z5868,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3390,(R Z7073 u16 16),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R Z7384 u46 46),(R u65 Z34 65)⟩,⟨(R u91 Z958 91),(R Z4727 u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1831 4),(R Z5261 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),(R Z6361 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z251,Z3878,(R (R (R Z7487 u16 16) u47 47) u64 64),Z251⟩,⟨Z1124,(R (R Z4827 u78 78) u96 96),Z1124,Z1124⟩,⟨Z2008,(R Z5519 u96 96),Z2008,Z2008⟩,⟨(R u57 Z2926 57),Z6666,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4102,(R (R Z7759 u30 30) u46 46),(R Z466 u42 42)⟩,⟨(R u91 Z1369 91),(R (R Z4945 u90 90) u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2210 u47 47),Z5678,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3204,(R Z6891 u30 30),Z3204,Z3204⟩⟩,⟨⟨Z732,(R Z4410 u124 124),Z732,Z732⟩,⟨Z1568,Z5106,Z1568,Z1568⟩,⟨Z2579,Z6002,Z2579,Z2579⟩,⟨Z3456,(R Z7131 u30 30),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3738,(R Z7425 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4750 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z5312,Z1871,Z1871⟩,⟨(R u117 Z2788 117),(R Z6446 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z316,(R Z3982 u78 78),Z7567,Z316⟩,⟨Z1156,(R Z4854 u78 78),Z1156,Z1156⟩,⟨Z2028,Z5554,Z2028,Z2028⟩,⟨(R u121 Z2943 121),(R Z6738 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z541,Z4170,Z7835,Z541⟩,⟨(R u91 Z1390 91),(R Z4982 u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2237,(R Z5733 u112 112),Z2237,Z2237⟩,⟨Z3258,(R Z6938 u16 16),Z3258,Z3258⟩⟩,⟨⟨Z749,(R Z4462 u96 96),Z749,Z749⟩,⟨(R (R Z1628 u30 30) u64 64),(R Z5141 u112 112),(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨Z2639,(R Z6090 u47 47),Z2639,Z2639⟩,⟨Z3528,(R Z7191 u16 16),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3789,(R (R Z7446 u16 16) u30 30),(R u68 Z162 68)⟩,⟨(R u117 Z1056 117),(R (R Z4771 u78 78) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1949 u46 46),(R (R Z5350 u90 90) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2846 117),(R Z6533 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4024 u78 78) u112 112),(R Z7677 u64 64),(R u4 Z353 4)⟩,⟨Z1181,(R (R Z4891 u78 78) u124 124),Z1181,Z1181⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z5589 u96 96),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u57 Z3002 57),(R Z6785 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4234,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5024,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2293 u112 112) u124 124),Z5816,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3341,Z7009,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),(R Z4594 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1738 u42 42),Z5181,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2689 u56 56),Z6186,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3587,(R Z7255 u30 30),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R Z7343 u30 30),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),Z4686,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1805,Z5234,Z1805,Z1805⟩,⟨(R u117 Z2738 117),(R Z6318 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3859,(R (R Z7473 u16 16) u64 64),(R u65 Z207 65)⟩,⟨Z1110,(R (R Z4798 u78 78) u90 90),Z1110,Z1110⟩,⟨Z1975,(R Z5407 u90 90),Z1975,Z1975⟩,⟨(R u120 Z2907 120),Z6602,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4066,(R Z7735 u30 30),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4920,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2179 106),(R (R Z5644 u96 96) u124 124),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3158,(R (R Z6845 u30 30) u47 47),Z3158,Z3158⟩⟩,⟨⟨Z657,(R Z4370 u96 96),Z657,Z657⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z5067,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),Z5958,(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨Z3417,(R (R Z7079 u16 16) u47 47),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3718,(R Z7400 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R Z4734 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),(R Z5282 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2760 53),Z6382,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z277,Z3882,(R Z7502 u30 30),Z277⟩,⟨Z1128,(R (R Z4833 u78 78) u96 96),Z1128,Z1128⟩,⟨Z2013,(R Z5525 u112 112),Z2013,Z2013⟩,⟨(R u121 Z2930 121),(R Z6686 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z514 u27 27),Z4114,(R (R (R Z7767 u30 30) u47 47) u64 64),(R Z514 u27 27)⟩,⟨(R u91 Z1374 91),(R Z4966 u96 96),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2219,(R Z5692 u112 112),Z2219,Z2219⟩,⟨Z3209,Z6904,Z3209,Z3209⟩⟩,⟨⟨Z736,Z4415,Z736,Z736⟩,⟨(R u91 Z1591 91),(R Z5112 u124 124),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2599,Z6022,Z2599,Z2599⟩,⟨Z3489,(R (R Z7136 u30 30) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3758,(R (R Z7433 u16 16) u64 64),(R u4 Z146 4)⟩,⟨(R u68 Z1012 68),(R (R Z4755 u78 78) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R (R Z5333 u90 90) u112 112),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u53 Z2818 53),Z6457,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z327,(R (R Z3986 u78 78) u90 90),Z7586,Z327⟩,⟨Z1162,(R (R Z4869 u78 78) u112 112),Z1162,Z1162⟩,⟨Z2035,(R Z5566 u112 112),Z2035,Z2035⟩,⟨(R u57 Z2947 57),Z6753,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4190 u90 90),(R (R (R Z7850 u46 46) u47 47) u64 64),(R u4 Z555 4)⟩,⟨Z1394,(R (R Z4988 u96 96) u124 124),Z1394,Z1394⟩,⟨Z2241,(R Z5744 u124 124),Z2241,Z2241⟩,⟨Z3263,(R Z6944 u16 16),Z3263,Z3263⟩⟩,⟨⟨Z753,(R Z4486 u112 112),Z753,Z753⟩,⟨Z1659,(R Z5158 u112 112),Z1659,Z1659⟩,⟨Z2649,(R Z6110 u16 16),Z2649,Z2649⟩,⟨Z3540,(R (R Z7198 u16 16) u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3797,(R (R (R Z7450 u16 16) u30 30) u47 47),(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),(R (R Z4777 u78 78) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1955,(R (R Z5360 u90 90) u124 124),Z1955,Z1955⟩,⟨(R u120 Z2891 120),(R Z6538 u30 30),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4030 u78 78),(R (R Z7686 u47 47) u64 64),(R u68 Z367 68)⟩,⟨Z1190,(R Z4896 u78 78),Z1190,Z1190⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5599 u96 96),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3036 121),(R Z6791 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z602,Z4250,Z602,Z602⟩,⟨Z1475,(R Z5037 u112 112),Z1475,Z1475⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R Z5844 u112 112) u124 124),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3355,(R Z7021 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z849 65),(R Z4610 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1749 106),(R Z5191 u124 124),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u120 Z2699 120),Z6210,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3594,(R Z7295 u16 16),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,(R Z7356 u30 30),(R u65 Z25 65)⟩,⟨Z940,Z4692,Z940,Z940⟩,⟨Z1815,(R Z5242 u96 96),Z1815,Z1815⟩,⟨(R u117 Z2742 117),(R (R Z6334 u16 16) u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3863,(R (R Z7478 u16 16) u64 64),(R u65 Z214 65)⟩,⟨Z1116,(R Z4817 u78 78),Z1116,Z1116⟩,⟨Z1984,(R (R Z5416 u90 90) u124 124),Z1984,Z1984⟩,⟨(R u120 Z2911 120),Z6622,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4074,(R Z7743 u30 30),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R Z4930 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2183 106),(R (R Z5651 u96 96) u124 124),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R Z6865 u46 46),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4378,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1553,(R Z5077 u90 90),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5974,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3424,(R Z7091 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3725,(R (R Z7407 u16 16) u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),(R Z4739 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),(R Z5293 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6402,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z291,Z3886,(R Z7512 u30 30),Z291⟩,⟨Z1137,(R Z4840 u78 78),Z1137,Z1137⟩,⟨Z2020,Z5531,Z2020,Z2020⟩,⟨(R u121 Z2935 121),(R (R Z6705 u47 47) u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4122,(R (R Z7793 u46 46) u64 64),(R Z519 u27 27)⟩,⟨(R u91 Z1378 91),(R Z4972 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2224,(R Z5706 u124 124),Z2224,Z2224⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6917 u16 16),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z740,(R Z4433 u96 96),Z740,Z740⟩,⟨Z1595,(R Z5121 u96 96),Z1595,Z1595⟩,⟨Z2608,Z6038,Z2608,Z2608⟩,⟨Z3496,(R Z7159 u46 46),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3762,(R Z7438 u16 16),(R u4 Z153 4)⟩,⟨Z1023,(R (R Z4761 u78 78) u112 112),Z1023,Z1023⟩,⟨(R u117 Z1907 117),(R Z5339 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2822 53),Z6474,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z332,(R (R Z3998 u78 78) u96 96),(R Z7643 u30 30),Z332⟩,⟨Z1169,(R Z4874 u78 78),Z1169,Z1169⟩,⟨(R Z2053 u56 56),(R Z5571 u112 112),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2953 57),(R Z6769 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4206,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1413,(R Z4995 u112 112),Z1413,Z1413⟩,⟨Z2249,(R Z5796 u112 112),Z2249,Z2249⟩,⟨Z3319,Z6973,Z3319,Z3319⟩⟩,⟨⟨Z757,Z4506,Z757,Z757⟩,⟨(R u65 Z1698 65),Z5164,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,Z6140,Z2661,Z2661⟩,⟨Z3563,(R Z7214 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3806,(R Z7455 u16 16),(R u68 Z170 68)⟩,⟨Z1076,(R Z4782 u78 78),Z1076,Z1076⟩,⟨Z1963,(R (R Z5370 u90 90) u124 124),Z1963,Z1963⟩,⟨(R u120 Z2895 120),(R Z6550 u30 30),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4039 u78 78) u124 124),(R (R Z7694 u30 30) u47 47),(R u68 Z377 68)⟩,⟨(R Z1208 u56 56),(R Z4903 u78 78),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u106 Z2163 106),(R Z5607 u96 96),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6802 u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u45 Z609 45),(R Z4270 u90 90),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1481,Z5042,Z1481,Z1481⟩,⟨Z2444,(R (R Z5851 u112 112) u124 124),Z2444,Z2444⟩,⟨Z3373,(R Z7038 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z869,(R Z4652 u112 112),Z869,Z869⟩,⟨Z1761,(R Z5199 u90 90),Z1761,Z1761⟩,⟨(R u53 Z2721 53),(R Z6234 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3614,(R Z7299 u16 16),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R (R Z7304 u16 16) u47 47),(R u1 Z12 1)⟩,⟨Z887,(R Z4668 u112 112),Z887,Z887⟩,⟨Z1788,Z5224,Z1788,Z1788⟩,⟨(R u53 Z2728 53),(R Z6298 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z175,Z3833,(R (R Z7460 u16 16) u64 64),Z175⟩,⟨(R Z1101 u30 30),(R (R Z4788 u78 78) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1968,(R Z5388 u90 90),Z1968,Z1968⟩,⟨(R u120 Z2900 120),(R Z6562 u30 30),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4048 u78 78),(R Z7717 u64 64),(R u1 Z389 1)⟩,⟨(R u120 Z1218 120),Z4910,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 Z2171 106),(R Z5623 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3074 u64 64),(R Z6829 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z639,(R Z4291 u90 90),Z639,Z639⟩,⟨Z1496,(R Z5054 u124 124),Z1496,Z1496⟩,⟨(R (R Z2449 u109 109) u112 112),Z5862,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3385,(R Z7058 u30 30),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R (R Z7361 u30 30) u64 64),(R u65 Z31 65)⟩,⟨(R u91 Z952 91),Z4708,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1825 4),(R Z5251 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2748 117),Z6350,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z248,Z3875,(R (R Z7484 u16 16) u46 46),Z248⟩,⟨Z1121,(R Z4824 u78 78),Z1121,Z1121⟩,⟨Z2004,(R (R Z5514 u96 96) u112 112),Z2004,Z2004⟩,⟨(R u57 Z2920 57),Z6646,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z461,Z4088,(R (R Z7755 u30 30) u46 46),Z461⟩,⟨(R Z1313 u30 30),(R (R Z4939 u90 90) u96 96),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u106 Z2188 106),(R Z5673 u112 112),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3199,(R (R Z6878 u46 46) u47 47),Z3199,Z3199⟩⟩,⟨⟨Z722,Z4402,Z722,Z722⟩,⟨Z1562,(R Z5086 u90 90),Z1562,Z1562⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5990 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3446,(R Z7118 u30 30),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3733,(R Z7421 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R Z4746 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),(R Z5304 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2785 117),Z6426,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z306,(R Z3978 u78 78),(R (R Z7528 u30 30) u47 47),Z306⟩,⟨Z1153,(R Z4850 u78 78),Z1153,Z1153⟩,⟨Z2025,Z5540,Z2025,Z2025⟩,⟨(R u121 Z2940 121),(R Z6727 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z532,Z4146,(R Z7824 u47 47),Z532⟩,⟨(R u91 Z1387 91),Z4978,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2233,(R Z5722 u124 124),Z2233,Z2233⟩,⟨Z3247,(R Z6935 u16 16),Z3247,Z3247⟩⟩,⟨⟨Z745,(R (R Z4457 u96 96) u124 124),Z745,Z745⟩,⟨(R Z1603 u96 96),Z5133,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2623,Z6070,Z2623,Z2623⟩,⟨Z3505,(R Z7188 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3780,(R (R Z7443 u16 16) u64 64),(R u4 Z158 4)⟩,⟨(R u53 Z1036 53),(R Z4767 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1937,(R (R Z5346 u90 90) u96 96),Z1937,Z1937⟩,⟨(R u117 Z2843 117),(R Z6494 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4014 u78 78),(R Z7659 u64 64),(R u4 Z341 4)⟩,⟨Z1178,(R (R Z4887 u78 78) u112 112),Z1178,Z1178⟩,⟨(R u120 Z2072 120),(R Z5584 u124 124),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2999,(R Z6782 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z586 68),Z4220,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,Z5011,Z1447,Z1447⟩,⟨(R Z2268 u42 42),(R Z5808 u124 124),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3335,(R (R Z6997 u30 30) u46 46),Z3335,Z3335⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4534,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1734 u42 42),(R Z5177 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2674,(R Z6174 u16 16),Z2674,Z2674⟩,⟨Z3582,(R Z7247 u64 64),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,(R Z7333 u30 30),(R u1 Z16 1)⟩,⟨(R Z911 u90 90),Z4676,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1799,Z5230,Z1799,Z1799⟩,⟨(R u53 Z2735 53),(R (R Z6310 u16 16) u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3841,(R Z7466 u16 16),(R u1 Z192 1)⟩,⟨Z1105,(R (R Z4794 u78 78) u90 90),Z1105,Z1105⟩,⟨Z1972,(R (R Z5401 u90 90) u112 112),Z1972,Z1972⟩,⟨(R u120 Z2904 120),Z6570,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4056,(R (R Z7727 u46 46) u47 47),(R u65 Z415 65)⟩,⟨Z1235,Z4916,Z1235,Z1235⟩,⟨(R u106 Z2176 106),(R (R Z5636 u96 96) u112 112),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6842 u30 30),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4304 u90 90) u124 124),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1535,Z5062,Z1535,Z1535⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5872 u124 124),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3412,(R Z7074 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3691,(R Z7391 u64 64),Z35⟩,⟨(R u91 Z961 91),(R Z4728 u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1833 4),(R Z5265 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,(R Z6362 u30 30),Z2753,Z2753⟩⟩,⟨⟨Z264,Z3879,(R (R Z7488 u16 16) u64 64),Z264⟩,⟨Z1125,(R (R Z4829 u78 78) u96 96),Z1125,Z1125⟩,⟨Z2009,(R Z5520 u96 96),Z2009,Z2009⟩,⟨(R u57 Z2927 57),(R Z6674 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4104,(R (R Z7762 u30 30) u64 64),(R u106 Z470 106)⟩,⟨(R u91 Z1370 91),(R (R Z4949 u90 90) u124 124),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2212 u47 47),Z5679,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3205,(R Z6897 u46 46),Z3205,Z3205⟩⟩,⟨⟨Z733,(R Z4411 u124 124),Z733,Z733⟩,⟨Z1569,(R Z5108 u112 112),Z1569,Z1569⟩,⟨Z2581,Z6006,Z2581,Z2581⟩,⟨Z3458,(R Z7132 u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3739,(R Z7428 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4751 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R (R Z5327 u90 90) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2789 117),Z6450,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z321,(R Z3983 u78 78),Z7576,Z321⟩,⟨Z1158,(R (R Z4856 u78 78) u124 124),Z1158,Z1158⟩,⟨Z2029,(R Z5556 u124 124),Z2029,Z2029⟩,⟨(R u121 Z2944 121),Z6739,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z546,(R Z4178 u124 124),(R (R Z7843 u46 46) u47 47),Z546⟩,⟨(R u91 Z1391 91),(R (R Z4984 u96 96) u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2238,(R (R Z5735 u112 112) u124 124),Z2238,Z2238⟩,⟨Z3259,(R Z6940 u16 16),Z3259,Z3259⟩⟩,⟨⟨Z750,(R Z4466 u96 96),Z750,Z750⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z5142,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨Z2645,Z6094,Z2645,Z2645⟩,⟨Z3530,(R (R Z7192 u16 16) u30 30),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3791,(R (R Z7447 u16 16) u30 30),(R u68 Z163 68)⟩,⟨(R u117 Z1058 117),(R Z4772 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1951,(R (R Z5351 u90 90) u96 96),Z1951,Z1951⟩,⟨(R u117 Z2847 117),(R Z6534 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4026 u78 78),(R Z7681 u64 64),(R u68 Z361 68)⟩,⟨Z1182,(R Z4892 u78 78),Z1182,Z1182⟩,⟨(R u57 (R u45 Z2100 45) 57),(R (R Z5591 u96 96) u112 112),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u57 Z3010 57),(R Z6787 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4242 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5026 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R Z5840 u112 112) u124 124),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3351,Z7014,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z840 65),Z4598,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1743 106),Z5182,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2690,(R Z6193 u30 30),Z2690,Z2690⟩,⟨Z3589,(R (R Z7256 u30 30) u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R Z7349 u46 46),(R u65 Z22 65)⟩,⟨(R Z916 u90 90),Z4689,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1808,(R Z5236 u96 96),Z1808,Z1808⟩,⟨(R u117 Z2739 117),(R Z6322 u16 16),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3860,(R Z7474 u16 16),(R u65 Z208 65)⟩,⟨Z1113,(R (R Z4813 u78 78) u96 96),Z1113,Z1113⟩,⟨Z1976,(R (R Z5409 u90 90) u124 124),Z1976,Z1976⟩,⟨(R u120 Z2908 120),Z6606,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4068,(R (R Z7737 u30 30) u46 46),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4923,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2180 106),(R Z5645 u96 96),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z6846 u30 30),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4373,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5070 u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2507,Z5962,Z2507,Z2507⟩,⟨Z3418,(R (R Z7081 u16 16) u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3719,(R (R Z7401 u16 16) u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4735 u78 78) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),Z5283,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2761 53),(R Z6390 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3883,Z7503,(R Z279 u78 78)⟩,⟨Z1129,(R (R (R Z4835 u78 78) u96 96) u124 124),Z1129,Z1129⟩,⟨Z2014,Z5527,Z2014,Z2014⟩,⟨(R u121 Z2932 121),(R (R Z6690 u46 46) u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z515,Z4116,(R (R Z7768 u30 30) u64 64),Z515⟩,⟨(R u91 Z1375 91),Z4967,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2220,(R Z5699 u124 124),Z2220,Z2220⟩,⟨Z3211,(R Z6907 u30 30),Z3211,Z3211⟩⟩,⟨⟨Z737,Z4418,Z737,Z737⟩,⟨(R u91 Z1592 91),Z5113,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2601,(R Z6026 u64 64),Z2601,Z2601⟩,⟨Z3491,(R Z7141 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3759,(R (R Z7434 u16 16) u30 30),(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),(R Z4756 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 (R u45 Z1891 45) 53),(R Z5335 u90 90),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u53 Z2819 53),Z6462,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z328,(R (R Z3987 u78 78) u90 90),(R (R Z7596 u30 30) u64 64),Z328⟩,⟨Z1163,(R Z4870 u78 78),Z1163,Z1163⟩,⟨Z2039,(R Z5567 u112 112),Z2039,Z2039⟩,⟨(R u57 Z2948 57),(R Z6760 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4192 u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1405,(R Z4989 u96 96),Z1405,Z1405⟩,⟨Z2242,(R Z5750 u124 124),Z2242,Z2242⟩,⟨(R u120 Z3292 120),(R (R Z6945 u16 16) u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z754,Z4490,Z754,Z754⟩,⟨(R u1 Z1663 1),Z5159,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R Z6129 u30 30),Z2658,Z2658⟩,⟨Z3545,(R (R Z7199 u16 16) u47 47),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3800,(R (R Z7451 u16 16) u30 30),(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),(R Z4778 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1957,(R Z5362 u90 90),Z1957,Z1957⟩,⟨(R u120 Z2892 120),(R Z6541 u30 30),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4032 u78 78),(R Z7687 u64 64),(R u68 Z371 68)⟩,⟨Z1203,(R Z4897 u78 78),Z1203,Z1203⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5601 u96 96) u112 112),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3037 121),(R (R Z6792 u16 16) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u45 Z603 45),(R Z4258 u90 90),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨Z1476,(R (R Z5039 u112 112) u124 124),Z1476,Z1476⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R Z5845 u112 112),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3357,(R Z7030 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z851 65),Z4614,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,Z5192,Z1750,Z1750⟩,⟨(R u120 Z2704 120),(R Z6218 u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3595,(R Z7296 u16 16),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3674,(R Z7357 u30 30),(R u65 Z27 65)⟩,⟨(R Z941 u27 27),(R Z4698 u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1816,(R (R Z5244 u96 96) u124 124),Z1816,Z1816⟩,⟨(R u117 Z2743 117),(R (R Z6338 u16 16) u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3866,(R (R Z7479 u16 16) u46 46),(R u65 Z218 65)⟩,⟨Z1117,(R (R Z4819 u78 78) u112 112),Z1117,Z1117⟩,⟨(R Z1998 u47 47),(R Z5417 u90 90),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2914 57),(R Z6626 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4076,(R Z7746 u30 30),(R u65 Z431 65)⟩,⟨Z1302,Z4932,Z1302,Z1302⟩,⟨(R u106 Z2184 106),(R Z5652 u96 96),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R (R Z3183 u30 30) u46 46) u61 61),(R Z6870 u46 46),(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R (R Z3183 u30 30) u46 46) u61 61)⟩⟩,⟨⟨Z705,Z4387,Z705,Z705⟩,⟨Z1555,(R Z5079 u90 90),Z1555,Z1555⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5978,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3425,(R Z7097 u30 30),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3726,(R Z7409 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),(R Z4740 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),(R (R Z5295 u112 112) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6406,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z301,(R Z3973 u78 78),Z7520,Z301⟩,⟨Z1138,(R (R Z4842 u78 78) u112 112),Z1138,Z1138⟩,⟨Z2021,Z5533,Z2021,Z2021⟩,⟨(R u121 Z2936 121),(R (R Z6706 u47 47) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4126 u90 90),(R (R Z7795 u47 47) u64 64),(R u91 Z525 91)⟩,⟨(R u91 Z1379 91),Z4973,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2226,Z5707,Z2226,Z2226⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6922 u30 30),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z741,(R Z4434 u96 96),Z741,Z741⟩,⟨(R u91 Z1596 91),(R (R Z5124 u96 96) u124 124),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2609,(R Z6042 u16 16),Z2609,Z2609⟩,⟨Z3498,(R (R Z7171 u47 47) u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3763,(R Z7439 u16 16),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),(R Z4762 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1909 117),(R (R Z5340 u90 90) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6482 u47 47),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z333,(R (R Z4000 u78 78) u96 96),(R Z7646 u30 30),Z333⟩,⟨Z1172,(R Z4875 u78 78),Z1172,Z1172⟩,⟨(R Z2055 u56 56),Z5576,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2955 57),(R Z6776 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4210,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1415 u27 27),Z5000,(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2259,(R Z5797 u112 112),Z2259,Z2259⟩,⟨Z3323,(R Z6981 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4510,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1700 65),(R Z5172 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z6142,Z2665,Z2665⟩,⟨Z3564,(R Z7226 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3808,(R Z7456 u16 16),(R u68 Z171 68)⟩,⟨Z1088,(R Z4783 u78 78),Z1088,Z1088⟩,⟨Z1964,(R Z5372 u90 90),Z1964,Z1964⟩,⟨(R u120 Z2896 120),(R (R Z6553 u30 30) u46 46),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4040 u78 78) u124 124),(R Z7695 u30 30),(R u68 Z378 68)⟩,⟨Z1209,Z4904,Z1209,Z1209⟩,⟨(R u106 Z2164 106),(R (R Z5618 u96 96) u112 112),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6808 u30 30),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u45 Z615 45),(R Z4278 u90 90),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1485,Z5046,Z1485,Z1485⟩,⟨Z2445,(R Z5852 u112 112),Z2445,Z2445⟩,⟨Z3375,Z7042,Z3375,Z3375⟩⟩,⟨⟨Z877,(R Z4654 u112 112),Z877,Z877⟩,⟨Z1765,(R (R Z5201 u90 90) u112 112),Z1765,Z1765⟩,⟨(R u53 Z2722 53),(R Z6253 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3615,(R Z7300 u16 16),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39956 ok39956)
