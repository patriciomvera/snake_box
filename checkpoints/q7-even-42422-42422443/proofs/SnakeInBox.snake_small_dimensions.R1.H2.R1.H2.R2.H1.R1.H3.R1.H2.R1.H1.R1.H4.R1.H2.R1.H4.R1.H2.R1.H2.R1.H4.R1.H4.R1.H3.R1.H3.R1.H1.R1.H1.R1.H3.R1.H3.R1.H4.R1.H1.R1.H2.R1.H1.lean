import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s35058 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 90117) (lf 90117)) (node (lf 125905692598437) (lf 102265185058846) (lf 125905692598437) (lf 125905692598437)) (node (lf 14295834821) (lf 8855464092651374805076) (lf 14295834821) (lf 14295834821)) (node (lf 62129454243913) (lf 1153006176531857422) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1646737) (lf 3482023) (lf 1646737) (lf 1646737)) (node (lf 97318390292621) (lf 125356808634426) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784527) (lf 1022407284896333838) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175194319) (lf 1153043560330412052) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 16107217008) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 1026907583170740254) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 117112082825364) (lf 1022439172210409508) (lf 117112082825364) (lf 117112082825364)) (node (lf 17248755897) (lf 140747823972378) (lf 17248755897) (lf 17248755897))) (node (node (lf 102815008776331) (lf 125353251864630) (lf 102815008776331) (lf 102815008776331)) (node (lf 68723570860085) (lf 8486430114392524308532) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701855) (lf 1022431477910601798) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244301) (lf 8191327243009885143088) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1138823) (lf 3440975) (lf 1138823) (lf 1138823)) (node (lf 92370185240710) (lf 11543461932) (lf 92370185240710) (lf 92370185240710)) (node (lf 7896134315035445444742) (lf 9372081014206750490710) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007659) (lf 828740403741523982) (lf 1007659) (lf 1007659))) (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 131955623329876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131406606491847) (lf 1022408384810631188) (lf 131406606491847) (lf 131406606491847)) (node (lf 1153054011731837136) (lf 7674593214670058078230) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 117110136283283) (lf 94567060062252) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638441930791) (lf 954857685043019820) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881943) (lf 140754334040102) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304224653501) (lf 6936768496512700645414) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6375596047) (lf 1144016568860000314) (lf 6375596047) (lf 6375596047)) (node (lf 4228341815) (lf 116554273030198) (lf 4228341815) (lf 4228341815)) (node (lf 140202699514015) (lf 17181925480) (lf 140202699514015) (lf 140202699514015)) (node (lf 3211543) (lf 999900279326097464) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3359067) (lf 1155205) (lf 1155205)) (node (lf 11342766245) (lf 15435874350) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 1144052852273938528) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 675621314945531924) (lf 1663147) (lf 1663147))) (node (node (lf 81604190059559036492267526) (lf 11543830572) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62125695688745) (lf 15301640288) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192721) (lf 1022418280549646358) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056439) (lf 7305757412386998288406) (lf 2056439) (lf 2056439))) (node (node (lf 118207768879251) (lf 102263507337262) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622745) (lf 6442893358) (lf 12416622745) (lf 12416622745)) (node (lf 103971162662587912732344344) (lf 140749300523056) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304358887647) (lf 6936804530807277813808) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122606218043535) (lf 126452763508826) (lf 122606218043535) (lf 122606218043535)) (node (lf 34638307647519) (lf 954865382027067450) (lf 34638307647519) (lf 34638307647519)) (node (lf 827491) (lf 7010555458514021908492) (lf 827491) (lf 827491)) (node (lf 3227941) (lf 1153030369009254462) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335889) (lf 3359079) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 12482723894) (lf 12550758563) (lf 12550758563)) (node (lf 15906513093) (lf 1022408384273760268) (lf 15906513093) (lf 15906513093)) (node (lf 2072813) (lf 8191147083631627206676) (lf 2072813) (lf 2072813))) (node (node (lf 5435957261) (lf 14228185172) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 6862963501421172195358) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 1022424877887946778) (lf 14430134467) (lf 14430134467)) (node (lf 7852433461) (lf 6789149501329412243482) (lf 7852433461) (lf 7852433461))) (node (node (lf 466969) (lf 927840488345157684) (lf 466969) (lf 466969)) (node (lf 105016045559963) (lf 6443188270) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510305365) (lf 1022431477239513148) (lf 6510305365) (lf 6510305365)) (node (lf 3195139) (lf 7305766433879904206896) (lf 3195139) (lf 3195139))) (node (node (lf 11476967587) (lf 1135032459349426276) (lf 11476967587) (lf 11476967587)) (node (lf 1441185969646010416) (lf 963883575995449422) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 125909249589412) (lf 6936642382528994508814) (lf 125909249589412) (lf 125909249589412)) (node (lf 3309873) (lf 1153043564893814872) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548871) (lf 3522881) (lf 548871) (lf 548871)) (node (lf 8412490009117514285188) (lf 125354929586206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 9298239993616737894484) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 6936723447322287325198) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454317793767374980) (lf 3391859) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511141) (lf 139650460008506) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644899552838074382) (lf 1022420479036063758) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1974385) (lf 7010456384819777716246) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 16912539772) (lf 10403111059) (lf 10403111059)) (node (lf 103915996995749) (lf 954857684640055340) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775720983) (lf 1022413883576811558) (lf 52232775720983) (lf 52232775720983)) (node (lf 16510550200) (lf 6936768495413189017636) (lf 16510550200) (lf 16510550200))) (node (node (lf 102265185853578) (lf 139646903238710) (lf 102265185853578) (lf 102265185853578)) (node (lf 8389107757) (lf 1035926877187604532) (lf 8389107757) (lf 8389107757)) (node (lf 69825364451407) (lf 140752723689542) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162383) (lf 140749300367408) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3211601) (lf 1204363) (lf 1204363)) (node (lf 126455045701766) (lf 131952938975276) (lf 126455045701766) (lf 126455045701766)) (node (lf 8486466157489704943750) (lf 139646433230938) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941731) (lf 1153025967741452302) (lf 1941731) (lf 1941731))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 14362083414) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297862) (lf 1022421578950361108) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011731607728) (lf 7231916392896497319958) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7822230218758660702340) (lf 927836090164428844) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307581975) (lf 94564443177004) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631447) (lf 846773495223779376) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105000063164) (lf 6936804525309719674918) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 52228882915351) (lf 116557158760532) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228309039) (lf 1135024762163740726) (lf 4228309039) (lf 4228309039)) (node (lf 139652943691934) (lf 6493920523659648335884) (lf 139652943691934) (lf 139652943691934)) (node (lf 3326231) (lf 7674728343549600366652) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1105927) (lf 3490139) (lf 1105927) (lf 1105927)) (node (lf 12416524453) (lf 12080037940) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 9298240002412830916708) (lf 14564270277) (lf 14564270277)) (node (lf 8389533805) (lf 6936714443421567451156) (lf 8389533805) (lf 8389533805))) (node (node (lf 113810124955787) (lf 12080685108) (lf 113810124955787) (lf 113810124955787)) (node (lf 7583703057) (lf 17046683744) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 1022425977131155478) (lf 14027448465) (lf 14027448465)) (node (lf 2056419) (lf 846759200297549846) (lf 2056419) (lf 2056419))) (node (node (lf 7895918115861830975622) (lf 8926216238) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33539064487963) (lf 1144016568389681198) (lf 33539064487963) (lf 33539064487963)) (node (lf 119311441764553) (lf 1022424879901212728) (lf 119311441764553) (lf 119311441764553)) (node (lf 140203773386943) (lf 8191183127821809025072) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 999886538786652302) (lf 125353251864672) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819316894) (lf 1080966172667232314) (lf 12819316894) (lf 12819316894)) (node (lf 1859779) (lf 1153018271025725452) (lf 1859779) (lf 1859779)) (node (lf 3211559) (lf 8191327250706466537534) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869320014184452) (lf 3539303) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 737334) (lf 33538393350181) (lf 33538393350181)) (node (lf 129756332376260) (lf 1022421578413490188) (lf 129756332376260) (lf 129756332376260)) (node (lf 7584211047) (lf 7010591491709087449108) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 1089626) (lf 9731956877) (lf 9731956877)) (node (lf 12148170899) (lf 1144001175226794014) (lf 12148170899) (lf 12148170899)) (node (lf 5704933397) (lf 1022439171539320858) (lf 5704933397) (lf 5704933397)) (node (lf 8523800631) (lf 7231916395095520575514) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877015) (lf 98962489376775) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276715) (lf 138546787385390) (lf 105015911276715) (lf 105015911276715)) (node (lf 191321466421332) (lf 140752723607612) (lf 191321466421332) (lf 191321466421332)) (node (lf 3449251) (lf 855780693203468336) (lf 3449251) (lf 3449251))) (node (node (lf 12013887651) (lf 1135033558861054054) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 113256140849230) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 6051207674188580175886) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408183)))) (node (node (node (node (lf 286739) (lf 3260741) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 139648580960286) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1135024762163773526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007725) (lf 6789194530728616263694) (lf 1007725) (lf 1007725))) (node (node (lf 1812062219) (lf 3539315) (lf 1812062219) (lf 1812062219)) (node (lf 130304812916909) (lf 13825212494) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967751) (lf 1022435872199081998) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510992432) (lf 1153006177068728342) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161240211) (lf 86870478733342) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 1144008871808188460) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 1022421580158320678) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040507) (lf 7010591500505180471332) (lf 1040507) (lf 1040507))) (node (node (lf 2080595991) (lf 102263507648570) (lf 2080595991) (lf 2080595991)) (node (lf 139100906021037) (lf 9298194940028278063156) (lf 139100906021037) (lf 139100906021037)) (node (lf 52232641437727) (lf 124808529248336) (lf 52232641437727) (lf 52232641437727)) (node (lf 3326223) (lf 846777891995222072) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 442414) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 1135039055815114842) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 1153040261392826382) (lf 1958115) (lf 1958115))) (node (node (lf 1206988890464952324) (lf 3506559) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 34637770711055) (lf 138552827412566) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125265038) (lf 1022435872601735188) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958547) (lf 1153018271696814102) (lf 958547) (lf 958547))) (node (node (lf 47832447000599) (lf 1026915281966759980) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 9298185928430976794668) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1022425978875985968) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902529118) (lf 1153022670817132582) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 52231030431759) (lf 1080980467727859796) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341871) (lf 131948912312374) (lf 8523341871) (lf 8523341871)) (node (lf 53332690018385) (lf 6493929530858903093260) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277083) (lf 8191291220809935880252) (lf 3277083) (lf 3277083)))) (node (node (node (lf 581639) (lf 3342685) (lf 581639) (lf 581639)) (node (lf 3154485291) (lf 117659824472116) (lf 3154485291) (lf 3154485291)) (node (lf 1695947) (lf 9372081023002843512934) (lf 1695947) (lf 1695947)) (node (lf 8389500973) (lf 738671709728833556) (lf 8389500973) (lf 8389500973))) (node (node (lf 927828394321764486) (lf 442375) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318323159184) (lf 139653278580836) (lf 97318323159184) (lf 97318323159184)) (node (lf 1080978823360086160) (lf 124804636934166) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1859763) (lf 1153025968278323222) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 126452763508782) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 116554675683374) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384921) (lf 1022439173552586808) (lf 14564384921) (lf 14564384921)) (node (lf 9445881521099197104318) (lf 7231970450385677025328) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 253977) (lf 131950321729632) (lf 253977) (lf 253977)) (node (lf 17047216286) (lf 1135009369001033786) (lf 17047216286) (lf 17047216286)) (node (lf 57731139018789) (lf 828739304229896204) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440941) (lf 891820485338775620) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384583) (lf 3359083) (lf 1384583) (lf 1384583)) (node (lf 90671650296583557193433100) (lf 16107044918) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 129755929673868) (lf 1022435872064864268) (lf 129755929673868) (lf 129755929673868)) (node (lf 8523735143) (lf 7674692292762348781588) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940557) (lf 786439) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 837756398552432670) (lf 1482805) (lf 1482805)) (node (lf 5704818709) (lf 1022413883442593828) (lf 5704818709) (lf 5704818709)) (node (lf 2089207) (lf 1153018271965249562) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 1035926879402246196) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 1135033558256893998) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 124807321288766) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 882802290967740464) (lf 3178761) (lf 3178761))) (node (node (lf 88253503491431971867082756) (lf 1135039056419192944) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 1080977167783559246) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 7010438366023221690382) (lf 135805189808295) (lf 135805189808295)) (lf 3178809)))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 102266124582956) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007486189767) (lf 1144031961552781398) (lf 127007486189767) (lf 127007486189767)) (node (lf 909387) (lf 8191147080333092323342) (lf 909387) (lf 909387))) (node (node (lf 10403029131) (lf 3219847) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 14227816532) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967695) (lf 140754333843470) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507191877809) (lf 738672809240461334) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182981044251920580612) (lf 1080950780913909790) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 846777897163571348) (lf 1135001672419295276) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 119311441748167) (lf 1022435873809694758) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089211) (lf 7674692301558441803812) (lf 2089211) (lf 2089211))) (node (node (lf 2080563215) (lf 1035930177937129530) (lf 2080563215) (lf 2080563215)) (node (lf 138551150198964) (lf 1144016568389681206) (lf 138551150198964) (lf 138551150198964)) (node (lf 105785658228184424664121374) (lf 140752723837016) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277077) (lf 855785091249979448) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106501) (lf 3211609) (lf 106501) (lf 106501)) (node (lf 7046766629) (lf 14362001454) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 1144039658134208608) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 6493929535256949604372) (lf 1859787) (lf 1859787))) (node (node (lf 774698310208405636) (lf 10603446279) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943849737030778894) (lf 15435874394) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434569) (lf 1022401787874983958) (lf 62127843434569) (lf 62127843434569)) (node (lf 974899) (lf 828744801788035094) (lf 974899) (lf 974899))) (node (node (lf 84023517438318590189256710) (lf 1135001673158066220) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825655833) (lf 9298239971626505338924) (lf 3825655833) (lf 3825655833)) (node (lf 9076798001593970114710) (lf 1022439173015715888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457101795695841518534718) (lf 8191210143922015158310) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 105014032031887) (lf 1035945570965700694) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705591) (lf 1135033558256894006) (lf 69823216705591) (lf 69823216705591)) (node (lf 794713) (lf 738667311682322444) (lf 794713) (lf 794713)) (node (lf 3277089) (lf 1153040264479834172) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 3959775243) (lf 126455917625396) (lf 3959775243) (lf 3959775243)) (node (lf 13893197963) (lf 1022398488668962828) (lf 13893197963) (lf 13893197963)) (node (lf 16175177901) (lf 7010555462912068419604) (lf 16175177901) (lf 16175177901))) (node (node (lf 139279) (lf 13825515598) (lf 139279) (lf 139279)) (node (lf 131953274978448) (lf 138554572243056) (lf 131953274978448) (lf 131953274978448)) (node (lf 6107619411) (lf 1022413882771505178) (lf 6107619411) (lf 6107619411)) (node (lf 8389566549) (lf 999881587628425238) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972893719) (lf 139647037456430) (lf 5972893719) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 117653784674350) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6376087579) (lf 1022421581634715708) (lf 6376087579) (lf 6376087579)) (node (lf 17249067249) (lf 8191201142220318539824) (lf 17249067249) (lf 17249067249))) (node (node (lf 794641) (lf 139647037456480) (lf 794641) (lf 794641)) (node (lf 4094107697) (lf 9298185936127558189114) (lf 4094107697) (lf 4094107697)) (node (lf 107598678076773038304280612) (lf 1153043559793541132) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408175) (lf 8191327260602071187536) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384581) (lf 3375473) (lf 1384581) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 116560715481146) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523139599) (lf 140754333827084) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735087) (lf 855765300040679444) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 15301927012) (lf 1543675923) (lf 1543675923)) (node (lf 33538661720085) (lf 954849988461625374) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311307415701) (lf 1022424878559035428) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783959) (lf 8191291202118238208026) (lf 17114783959) (lf 17114783959))) (node (node (lf 10404368998033136959498) (lf 1144013270325116980) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1548349) (lf 837768493180338228) (lf 1548349) (lf 1548349)) (node (lf 53332690034719) (lf 1022439174357893188) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293449) (lf 7969930285327948841008) (lf 3293449) (lf 3293449))) (node (node (lf 95119098552483) (lf 94568603549726) (lf 95119098552483) (lf 95119098552483)) (node (lf 11953868501719538221060) (lf 116554675732564) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108012517094375590) (lf 6493947546356924235790) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391803))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 116558836432926) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369576645) (lf 9371972926716181774420) (lf 15369576645) (lf 15369576645)) (node (lf 62129454227529) (lf 6789140487533087719438) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1384601) (lf 3506545) (lf 1384601) (lf 1384601)) (node (lf 103915460059301) (lf 126456320278586) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232104534031) (lf 1022408384407977998) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114718439) (lf 6493947550754970746902) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403094675) (lf 16107044871) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447603) (lf 1134993975838244894) (lf 103916265447603) (lf 103916265447603)) (node (lf 118761551593620) (lf 124805576458276) (lf 118761551593620) (lf 118761551593620)) (node (lf 17181884632) (lf 7010510435711887654948) (lf 17181884632) (lf 17181884632))) (node (node (lf 837756402512576650) (lf 126452763508790) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570860077) (lf 9298086853637220974644) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232909938767) (lf 1022435875957178438) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260685) (lf 1153040263674527792) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204359) (lf 3457359) (lf 1204359) (lf 1204359)) (node (lf 1035920284480454790) (lf 11543511084) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486430125394151096454) (lf 125351037239386) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 8191201123528620867598) (lf 614443) (lf 614443))) (node (node (lf 13624270987) (lf 3473789) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 138552693194836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609439662223) (lf 1022413882368851988) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011731837104) (lf 6789194535126662774806) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 117110136316053) (lf 94566925910060) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638441930775) (lf 954857685445673004) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415303) (lf 1022418282294476848) (lf 135804250415303) (lf 135804250415303)) (node (lf 140754468946156) (lf 8191147093527231856678) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 6375858207) (lf 963883578881130574) (lf 6375858207) (lf 6375858207)) (node (lf 4228341807) (lf 1080980466318344246) (lf 4228341807) (lf 4228341807)) (node (lf 139652943757518) (lf 7674485122781442850828) (lf 139652943757518) (lf 139652943757518)) (node (lf 3227927) (lf 1153043562746331192) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1220741) (lf 3391835) (lf 1220741) (lf 1220741)) (node (lf 11879653543) (lf 16107044910) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 8855473108646722584676) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023323630321834) (lf 6493947549655459119124) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81605370651179753903570950) (lf 1089582) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7583703087) (lf 15435874400) (lf 7583703087) (lf 7583703087)) (node (lf 12396644407632502259728) (lf 1022420479572934678) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023651) (lf 7674692293861860409366) (lf 2023651) (lf 2023651))) (node (node (lf 118208171548823) (lf 113258623778862) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716906541208) (lf 126450682740782) (lf 101716906541208) (lf 101716906541208)) (node (lf 12691760790363645214744) (lf 140754334122032) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304358887615) (lf 7010591507102250238000) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 122608365592727) (lf 126452897726554) (lf 122608365592727) (lf 122608365592727)) (node (lf 69823216672815) (lf 8855392020763685584954) (lf 69823216672815) (lf 69823216672815)) (node (lf 843875) (lf 7231916387398939181068) (lf 843875) (lf 843875)) (node (lf 3260709) (lf 7969930293024530235454) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598033) (lf 3408231) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 13825065014) (lf 12550758539) (lf 12550758539)) (node (lf 14027366541) (lf 1022413881831981068) (lf 14027366541) (lf 14027366541)) (node (lf 16980484269) (lf 792714905257377812) (lf 16980484269) (lf 16980484269))) (node (node (lf 401425) (lf 14362386518) (lf 401425) (lf 401425)) (node (lf 3959873587) (lf 774706003769131038) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 1022425977399590938) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 6789194537325686030362) (lf 2023543) (lf 2023543))) (node (node (lf 729113) (lf 954862085975212084) (lf 729113) (lf 729113)) (node (lf 103916399648939) (lf 131948912263214) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389402715) (lf 1022435875286089788) (lf 8389402715) (lf 8389402715)) (node (lf 3260675) (lf 7674701315354766327856) (lf 3260675) (lf 3260675))) (node (node (lf 12013838499) (lf 1135032459483644004) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 963883576398102606) (lf 1597507) (lf 1597507)) (node (lf 1062975421309026468) (lf 8191020979543525720078) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3391797) (lf 140752387375198) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 155659) (lf 155659)) (node (lf 8412526037914533249156) (lf 126454441230366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 47834058006599) (lf 9372081013107238862932) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282160193960214593576) (lf 7305658328797149446158) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1138699) (lf 3424627) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 116562057658446) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300615) (lf 1022424877082640398) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722695761) (lf 7674539171474529533974) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 17046741118) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995733) (lf 94564040163372) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 1022418281623388198) (lf 48934106488855) (lf 48934106488855)) (node (lf 17181638840) (lf 7010555471708161441828) (lf 17181638840) (lf 17181638840))) (node (node (lf 102264984453258) (lf 139647037456438) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570810925) (lf 1135006070466150452) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909873183) (lf 140754334302278) (lf 52232909873183) (lf 52232909873183)) (node (lf 3211535) (lf 7010609525898806263864) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3244369) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 138550008840236) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1035953265466703962) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 1153030365788028942) (lf 2056429) (lf 2056429))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 125358687682646) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191291231262545068174) (lf 1022424877485293588) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011597390000) (lf 7674638250666331865110) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 954862087049461892) (lf 963864887183458348) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855654) (lf 1135001672419590188) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 1130506872374657072) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089087) (lf 7010591501604692099110) (lf 2089087) (lf 2089087))) (node (node (lf 52228882915343) (lf 116557158809684) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228309023) (lf 131948912263222) (lf 4228309023) (lf 4228309023)) (node (lf 6510338137) (lf 6936642381429482881036) (lf 6510338137) (lf 6510338137)) (node (lf 3162395) (lf 1153029269363392572) (lf 3162395) (lf 3162395)))) (node (node (node (lf 122887) (lf 3539291) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 102266661453876) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 9372026978707803340900) (lf 14564335817) (lf 14564335817)) (node (lf 7584194605) (lf 7010501419716539875348) (lf 7584194605) (lf 7584194605))) (node (node (lf 711647915559436422) (lf 12080021511) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 91882494582086001678942224) (lf 126459138850916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178595473) (lf 1022431474689376278) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056403) (lf 1153024868766679062) (lf 2056403) (lf 2056403))) (node (node (lf 963853893275631750) (lf 9060433966) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33539064422427) (lf 113256140750894) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384981) (lf 1022425979412856888) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099734106334) (lf 828759095439196208) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 999903581552459926) (lf 125351037239303) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17047216314) (lf 1135009369000984634) (lf 17047216314) (lf 17047216314)) (node (lf 1859747) (lf 6936804511016068513804) (lf 1859747) (lf 1859747)) (node (lf 3227943) (lf 1153040264614051902) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 786486) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362766885004) (lf 1022424876948422668) (lf 114362766885004) (lf 114362766885004)) (node (lf 8523751535) (lf 7674674278363839266836) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456911) (lf 1106010) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 810734797969588254) (lf 12550824099) (lf 12550824099)) (node (lf 5973385285) (lf 124804905369626) (lf 5973385285) (lf 5973385285)) (node (lf 7986798679) (lf 7674638252865355120666) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393365) (lf 1026919680013271092) (lf 12416393365) (lf 12416393365)) (node (lf 105015911276699) (lf 1135032458745249838) (lf 105015911276699) (lf 105015911276699)) (node (lf 191323345518682) (lf 140754334220348) (lf 191323345518682) (lf 191323345518682)) (node (lf 3514795) (lf 1153025970023153712) (lf 3514795) (lf 3514795))) (node (node (lf 8338730055520019054755) (lf 1135033558995271782) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 1080977167783510094) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 6493929531958414721038) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424567)))) (node (node (node (node (lf 548883) (lf 3293509) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 11543101484) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821732469624815622) (lf 1144031961552732246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 6936768483318561112078) (lf 893003) (lf 893003))) (node (node (lf 2885902347) (lf 3252619) (lf 2885902347) (lf 2885902347)) (node (lf 130304007577741) (lf 138552290541646) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 1022439170734014478) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510795824) (lf 6493992586751244533782) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7748434236364146507923) (lf 86870344810526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 6862999537914772619308) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 1022424878693253158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007707) (lf 7674674287159932289060) (lf 1007707) (lf 1007707))) (node (node (lf 2080595983) (lf 1026922978548154426) (lf 2080595983) (lf 2080595983)) (node (lf 139100905971885) (lf 9298239976024551850036) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364418591) (lf 140752723771472) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178773) (lf 1153024871048380472) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3473751) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 12482723886) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 1144052852273938522) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 1153043559927758862) (lf 2056431) (lf 2056431))) (node (node (lf 9731940491) (lf 3539327) (lf 9731940491) (lf 9731940491)) (node (lf 91277957943850287122169894) (lf 139652339056726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092016033906830) (lf 1022439171136667668) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958515) (lf 6936804516513626652694) (lf 958515) (lf 958515))) (node (node (lf 30238650327059) (lf 1035922481221517356) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655861) (lf 9371972904725949218860) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 1022431476434206768) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093884496544902529086) (lf 1153024869840420902) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 87421577519247) (lf 1144030862511161428) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 138546787385398) (lf 8523341855) (lf 8523341855)) (node (lf 6510338137) (lf 6789077436038792790028) (lf 6510338137) (lf 6510338137)) (node (lf 3178785) (lf 936852083566051388) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1171591) (lf 3277151) (lf 1171591) (lf 1171591)) (node (lf 3959791659) (lf 12080332852) (lf 3959791659) (lf 3959791659)) (node (lf 1663171) (lf 9372081028500401651824) (lf 1663171) (lf 1663171)) (node (lf 16175177957) (lf 6936723450620822208532) (lf 16175177957) (lf 16175177957))) (node (node (lf 927828394254614662) (lf 1105974) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 131953275011240) (lf 131956831289446) (lf 131953275011240) (lf 131953275011240)) (node (lf 1728595) (lf 140752723296278) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 8191291199919214952470) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 131950321729582) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665770) (lf 1080980466318344238) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368585) (lf 124806918635576) (lf 14564368585) (lf 14564368585)) (node (lf 9408965512754617893054) (lf 7305757426680649449520) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 253969) (lf 131948912312327) (lf 253969) (lf 253969)) (node (lf 516157) (lf 1144016568389992506) (lf 516157) (lf 516157)) (node (lf 64328745918533) (lf 1153022669072302092) (lf 64328745918533) (lf 64328745918533)) (node (lf 3457325) (lf 999906876395864132) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646727) (lf 3391851) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 16912449590) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 129756332327052) (lf 1022439170599796748) (lf 129756332327052) (lf 129756332327052)) (node (lf 7449927759) (lf 846758100785922068) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 1106016) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286629) (lf 9297996769550045495326) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311307530437) (lf 1022418281489170468) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023655) (lf 7010609509406131847194) (lf 2023655) (lf 2023655))) (node (node (lf 50031738740763) (lf 1080962875541815348) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150619963546) (lf 1135039055815114798) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034775) (lf 1022425980218163268) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211529) (lf 1153029268558086192) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 1144046255673950320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 1135020364117311566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846534) (lf 7305586271203111387150) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3277113)))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 113261241024556) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118211393151171) (lf 8486529212276024311894) (lf 118211393151171) (lf 118211393151171)) (node (lf 909355) (lf 1153018271159943182) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 3375485) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884109) (lf 14227865684) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609439695047) (lf 1022399588717477908) (lf 122609439695047) (lf 122609439695047)) (node (lf 141303419347153) (lf 6494001593950499291158) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 83418980840614172431630340) (lf 1134993976442454046) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 828761849185206420) (lf 1144008871808253996) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311441748119) (lf 1022439172344627238) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056379) (lf 846766896878944292) (lf 2056379) (lf 2056379))) (node (node (lf 4228112407) (lf 1080966174076698682) (lf 4228112407) (lf 4228112407)) (node (lf 138551150198956) (lf 113256140750902) (lf 138551150198956) (lf 138551150198956)) (node (lf 140202699579599) (lf 124809468772446) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293461) (lf 1153025970560024632) (lf 3293461) (lf 3293461)))) (node (node (node (lf 172037) (lf 3227993) (lf 172037) (lf 172037)) (node (lf 3825606697) (lf 737326) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 1135033558256894048) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 6789077440436839301140) (lf 1859755) (lf 1859755))) (node (node (lf 1171471) (lf 10604306462) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 16107044954) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 1022407285433204758) (lf 62128917192783) (lf 62128917192783)) (node (lf 811059) (lf 1153022669743390742) (lf 811059) (lf 811059))) (node (node (lf 84023517546404981246148614) (lf 1144008872278605868) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639465) (lf 9372026947921477763116) (lf 3825639465) (lf 3825639465)) (node (lf 1777753) (lf 124806381764656) (lf 1777753) (lf 1777753)) (node (lf 141304358953199) (lf 1153025969352065062) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 122606218076303) (lf 1080981567239487574) (lf 122606218076303) (lf 122606218076303)) (node (lf 34638576082975) (lf 1135039055815114806) (lf 34638576082975) (lf 34638576082975)) (node (lf 794705) (lf 1153011673955860492) (lf 794705) (lf 794705)) (node (lf 3326241) (lf 999902478349353020) (lf 3326241) (lf 3326241)))) (node (node (node (lf 139271) (lf 3391845) (lf 139271) (lf 139271)) (node (lf 11611234467) (lf 131953475846196) (lf 11611234467) (lf 11611234467)) (node (lf 14027415749) (lf 1022399588180606988) (lf 14027415749) (lf 14027415749)) (node (lf 16980484325) (lf 7231916391796985692180) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957263) (lf 13825064967) (lf 5435957263) (lf 5435957263)) (node (lf 1080961228892078224) (lf 139654083887216) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430150867) (lf 1022418280818081818) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 1153043560464629782) (lf 8389566517) (lf 8389566517))) (node (node (lf 204821) (lf 98964972421172) (lf 204821) (lf 204821)) (node (lf 94905178124557991190806554) (lf 117654187327534) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6107586587) (lf 1022424880169648188) (lf 6107586587) (lf 6107586587)) (node (lf 17249050865) (lf 846773493948710960) (lf 17249050865) (lf 17249050865))) (node (node (lf 1297089471254298640) (lf 1035953267547095140) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 499769) (lf 9371972912422530613306) (lf 499769) (lf 499769)) (node (lf 107598382910851810972958756) (lf 5534689832924518449166) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3440943) (lf 1153040265822011472) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646725) (lf 3408241) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307602444) (lf 117660227125306) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232238784583) (lf 1022398488803180558) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449731119) (lf 8191291198819703324692) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812111379) (lf 15436128358) (lf 1812111379) (lf 1812111379)) (node (lf 93089501971846011145191444) (lf 954849988864278558) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118761551708356) (lf 1022425978070679588) (lf 118761551708356) (lf 118761551708356)) (node (lf 16577781975) (lf 1153035864151556122) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404369013426501148690) (lf 102263507337270) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4094124085) (lf 8855274923874838855732) (lf 4094124085) (lf 4094124085)) (node (lf 53332690001999) (lf 124807723941956) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326217) (lf 8191291214212866113584) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499043) (lf 10603577374) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953940559313576148996) (lf 1026937269984641108) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870067985174806694) (lf 6789095451536813932558) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440955))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 90119) (lf 90119)) (node (lf 125906229502117) (lf 10603937822) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369674949) (lf 8855473099850629562452) (lf 15369674949) (lf 15369674949)) (node (lf 62129454227497) (lf 738668411193950222) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1646745) (lf 3539313) (lf 1646745) (lf 1646745)) (node (lf 95119232770189) (lf 131953878499386) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232104501263) (lf 1022413881966198798) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911055) (lf 6789095455934860443670) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 16107233392) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 1144001175227203614) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 140752723410980) (lf 1761367) (lf 1761367)) (node (lf 17181884600) (lf 1153012775078117412) (lf 17181884600) (lf 17181884600))) (node (node (lf 86871821664394) (lf 131950321729590) (lf 86871821664394) (lf 86871821664394)) (node (lf 4094074925) (lf 8855392017465150701620) (lf 4094074925) (lf 4094074925)) (node (lf 69825364451415) (lf 1022439174492110918) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293453) (lf 999895881279586352) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335431) (lf 3490127) (lf 1335431) (lf 1335431)) (node (lf 1035920284480454790) (lf 125355869110316) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466154191170060422) (lf 131948912312410) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 1153024868229808142) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476885643) (lf 3539325) (lf 11476885643) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 139652204838996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405532684431) (lf 1022418280415428628) (lf 131405532684431) (lf 131405532684431)) (node (lf 1085498367919390896) (lf 6936768487716607623190) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 810731505810817156) (lf 837764097616855084) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772698647) (lf 8855392013067104190508) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 846773493613166640) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606910140) (lf 792724800862027814) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 17044242358287) (lf 113258623926350) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 1144030862041055286) (lf 4228341791) (lf 4228341791)) (node (lf 122609909481630) (lf 1152999579327774732) (lf 122609909481630) (lf 122609909481630)) (node (lf 3277079) (lf 7674701321951836094524) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1351813) (lf 3440987) (lf 1351813) (lf 1351813)) (node (lf 12416524455) (lf 16912449582) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 9298194966416557129828) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 6493992585651732906004) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723245044590043142) (lf 1105966) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7583703085) (lf 16107044960) (lf 7583703085) (lf 7583703085)) (node (lf 12396716473473078722576) (lf 1130506870629826582) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023635) (lf 7969840199041750106134) (lf 2023635) (lf 2023635))) (node (node (lf 118208171532435) (lf 116557158711342) (lf 118208171532435) (lf 118208171532435)) (node (lf 1531963) (lf 138546787041326) (lf 1531963) (lf 1531963)) (node (lf 12691792317210438467608) (lf 1022420481854636088) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304358756543) (lf 7231952435987167510576) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122608365592719) (lf 131950321729626) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216672799) (lf 963872581281824826) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876195) (lf 7674638245168773726220) (lf 1876195) (lf 1876195)) (node (lf 3309861) (lf 8191291221909447508030) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598041) (lf 3424615) (lf 598041) (lf 598041)) (node (lf 837764100167843978) (lf 14227767350) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15906513037) (lf 1022418279878557708) (lf 15906513037) (lf 15906513037)) (node (lf 1941677) (lf 1153018271562596372) (lf 1941677) (lf 1941677))) (node (node (lf 663569) (lf 14362402902) (lf 663569) (lf 663569)) (node (lf 12550840499) (lf 9297933719155262193694) (lf 12550840499) (lf 12550840499)) (node (lf 963886882651390098) (lf 1022431474957811738) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8523800679) (lf 6936768489915630878746) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893333) (lf 98964972716084) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648923) (lf 138546787336238) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389353557) (lf 124807187071036) (lf 8389353557) (lf 8389353557)) (node (lf 3326211) (lf 7969849220534656024624) (lf 3326211) (lf 3326211))) (node (node (lf 11476983971) (lf 1144039658604183652) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 8855401038958056620110) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 666610817155891214) (lf 1892455) (lf 1892455)) (lf 3424565)))) (node (node (node (node (lf 286731) (lf 3195205) (lf 286731) (lf 286731)) (node (lf 8412526040113556504708) (lf 131951999451166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687948871) (lf 117654187360342) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 8191102044336818536462) (lf 909421) (lf 909421))) (node (node (lf 1006739467) (lf 3473779) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577765) (lf 117661569302606) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858300559) (lf 1022425976594284558) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129454063665) (lf 8191048005539336503318) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161207443) (lf 17046757502) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 94564442816556) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641470535) (lf 1022420480646676518) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056315) (lf 792723701350400036) (lf 2056315) (lf 2056315))) (node (node (lf 837756402512576650) (lf 954865384510095418) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399665325) (lf 9298185932829023305780) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451359) (lf 1022435876628267088) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244303) (lf 7674692312553558081592) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3260753) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 139649520484396) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 1080989262411497562) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 7969930266636251168782) (lf 1941707) (lf 1941707))) (node (node (lf 9887652990688889487364) (lf 3441023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34637904994319) (lf 126458199326806) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781587041621250719886) (lf 1022425976996937748) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974965) (lf 8191147084731138834454) (lf 974965) (lf 974965))) (node (node (lf 954862087250813060) (lf 94566926204972) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104730989123407855638) (lf 1135001672419639340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 1022421580829409328) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975096895) (lf 7674674288259443916838) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 52231030431771) (lf 1026937272199315540) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341879) (lf 138546787336246) (lf 8523341879) (lf 8523341879)) (node (lf 6510338129) (lf 666609717644263436) (lf 6510338129) (lf 6510338129)) (node (lf 3195163) (lf 1153030368875036732) (lf 3195163) (lf 3195163)))) (node (node (node (lf 188423) (lf 3195229) (lf 188423) (lf 188423)) (node (lf 828759099802173604) (lf 113261777895476) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1663051) (lf 9372081021903331885156) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 7231862348601457147924) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600770206283894702214) (lf 12080701492) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132503030833321) (lf 131956697071716) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948553) (lf 1022435872735952918) (lf 16174948553) (lf 16174948553)) (node (lf 2056371) (lf 7674701301061115166742) (lf 2056371) (lf 2056371))) (node (node (lf 963857191877664902) (lf 8926265390) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638576115739) (lf 1080977167783411758) (lf 34638576115739) (lf 34638576115739)) (node (lf 119311441764505) (lf 1022431476971077688) (lf 119311441764505) (lf 119311441764505)) (node (lf 9445881521099734106302) (lf 1153022671488221232) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 999903581552459918) (lf 126452763508832) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139650796044446) (lf 1026922976333529146) (lf 139650796044446) (lf 139650796044446)) (node (lf 1876069) (lf 7010591487311040937996) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 999903577860980798) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187975) (lf 3260777) (lf 1187975) (lf 1187975)) (node (lf 33538393350157) (lf 15301640246) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062963874826322060) (lf 1022425976460066828) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7584211023) (lf 828743702276407316) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940559) (lf 786437) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 8412526032412612132894) (lf 12550824083) (lf 12550824083)) (node (lf 5973385237) (lf 140752723329050) (lf 5973385237) (lf 5973385237)) (node (lf 7986798647) (lf 8191147086930162090010) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877013) (lf 1026919680147488820) (lf 14563877013) (lf 14563877013)) (node (lf 105015911211163) (lf 1144039658134208558) (lf 105015911211163) (lf 105015911211163)) (node (lf 191323345469524) (lf 1022424880303865918) (lf 191323345469524) (lf 191323345469524)) (node (lf 3547567) (lf 7305793455477668479024) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 1144040758115811430) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 1144027563506221134) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 6789077437138304417806) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473719)))) (node (node (node (node (lf 548899) (lf 3342661) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 98967589650476) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768226848774) (lf 1080981565830070358) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 892971) (lf 7010555459613533536270) (lf 892971) (lf 892971))) (node (node (lf 5033385995) (lf 3449251) (lf 5033385995) (lf 5033385995)) (node (lf 103915460010125) (lf 139651802185806) (lf 103915460010125) (lf 103915460010125)) (node (lf 131406606508239) (lf 124804100063246) (lf 131406606508239) (lf 131406606508239)) (node (lf 13577312605488242360368) (lf 6789140491931134230550) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1220629) (lf 86870344859678) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 9297969755648862617644) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038389123694614) (lf 1022425978204897318) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007675) (lf 828752498369429540) (lf 1007675) (lf 1007675))) (node (node (lf 4228112411) (lf 1026922978682372154) (lf 4228112411) (lf 4228112411)) (node (lf 103916332548268) (lf 9372080995515052818484) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364353055) (lf 1022439175700070488) (lf 69825364353055) (lf 69825364353055)) (node (lf 3195157) (lf 7674701319752812838968) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 13825065006) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 1035953265466703968) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 140747018665998) (lf 1958091) (lf 1958091))) (node (node (lf 11610988683) (lf 10603446277) (lf 11610988683) (lf 11610988683)) (node (lf 91277957943850287122169870) (lf 786522) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 124804502716436) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 7674674279463350894614) (lf 974947) (lf 974947))) (node (node (lf 47832447049751) (lf 1080958477495304236) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813353) (lf 8855473077860397006892) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571222) (lf 1022435874480783408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14093884496544902398014) (lf 7231979452087373643814) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 105014032031895) (lf 117656804606038) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576148527) (lf 1035953265466703926) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338129) (lf 6936651388628737638412) (lf 6510338129) (lf 6510338129)) (node (lf 3211553) (lf 1153035866433257532) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 3959808043) (lf 12080382004) (lf 3959808043) (lf 3959808043)) (node (lf 1663115) (lf 15234719848) (lf 1663115) (lf 1663115)) (node (lf 16980517101) (lf 6789194534027151147028) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187857) (lf 12483338298) (lf 1187857) (lf 1187857)) (node (lf 1080961228892078224) (lf 138553901154406) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5839167571) (lf 1022407285701640218) (lf 5839167571) (lf 5839167571)) (node (lf 1126035161941164210) (lf 936831192845123606) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 204823) (lf 138547391594542) (lf 204823) (lf 204823)) (node (lf 94905178124558541550665754) (lf 1135023662652096558) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 140752723574840) (lf 14564368537) (lf 14564368537)) (node (lf 17249067261) (lf 7674692308155511570480) (lf 17249067261) (lf 17249067261))) (node (node (lf 794655) (lf 138547391594592) (lf 794655) (lf 794655)) (node (lf 516153) (lf 8486529196882861523002) (lf 516153) (lf 516153)) (node (lf 64328208785445) (lf 7010609501709550452748) (lf 64328208785445) (lf 64328208785445)) (node (lf 3522861) (lf 1153035867104346182) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1187973) (lf 3457387) (lf 1187973) (lf 1187973)) (node (lf 90673421184014633310388236) (lf 17046683702) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1695823) (lf 124803965845516) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 1153024868632461332) (lf 7449927727) (lf 7449927727))) (node (node (lf 936845489248256140) (lf 15301910628) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 33538930286613) (lf 927828390697353246) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311307530389) (lf 1022420480512458788) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023639) (lf 1153024869035114522) (lf 2023639) (lf 2023639))) (node (node (lf 50031738707979) (lf 1135006071070359604) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224218816401005428890) (lf 1144046255204073518) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034767) (lf 1022431477776384068) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227913) (lf 891809490222497840) (lf 3227913) (lf 3227913))) (node (node (lf 88255274414891845003001860) (lf 1144052852743716988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1144027563506270286) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 8191029986742780477454) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3309881)))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 116559775957036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 8855464093750886432854) (lf 127007486173379) (lf 127007486173379)) (node (lf 811083) (lf 7010591488410552565774) (lf 811083) (lf 811083))) (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 125358553464916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813078204559) (lf 1022401787740766228) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057660081) (lf 6936723451720333836310) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182981059645284720644) (lf 1134993976576671774) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 846776247694688404) (lf 8412553061706957799468) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122610110881991) (lf 124805710676006) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072701) (lf 1153024869706203172) (lf 2072701) (lf 2072701))) (node (node (lf 6375596055) (lf 1135009369605242938) (lf 6375596055) (lf 6375596055)) (node (lf 138551150149804) (lf 1080977167783411766) (lf 138551150149804) (lf 138551150149804)) (node (lf 122609976598687) (lf 140752723886174) (lf 122609976598687) (lf 122609976598687)) (node (lf 3326229) (lf 1153030368606601272) (lf 3326229) (lf 3326229)))) (node (node (node (lf 303109) (lf 3277145) (lf 303109) (lf 303109)) (node (lf 7046832169) (lf 786478) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 1135039055815114848) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 6936651393026784149524) (lf 2056395) (lf 2056395))) (node (node (lf 25840603766799) (lf 11543085061) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719405) (lf 16912449626) (lf 3288719405) (lf 3288719405)) (node (lf 62127843434513) (lf 1022408384944848918) (lf 62127843434513) (lf 62127843434513)) (node (lf 679987) (lf 7010609507207108591638) (lf 679987) (lf 679987))) (node (node (lf 84023517546408279848181766) (lf 98964972404782) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11511025036863824265240) (lf 9372080991117006307372) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287348821) (lf 140749300326448) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304358953183) (lf 1153029267886997542) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 122608365592731) (lf 125353251864666) (lf 122608365592731) (lf 122608365592731)) (node (lf 69823216705583) (lf 1144052852273938486) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510288977) (lf 6789194529629104635916) (lf 6510288977) (lf 6510288977)) (node (lf 3178789) (lf 1153043563014766652) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335879) (lf 3424613) (lf 335879) (lf 335879)) (node (lf 12550774955) (lf 138550545711156) (lf 12550774955) (lf 12550774955)) (node (lf 14027415693) (lf 1022401787203895308) (lf 14027415693) (lf 14027415693)) (node (lf 1941733) (lf 7305703368091958116372) (lf 1941733) (lf 1941733))) (node (node (lf 139277) (lf 13825531982) (lf 139277) (lf 139277)) (node (lf 1466419) (lf 139654889193596) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 1022420479841370138) (lf 14295916739) (lf 14295916739)) (node (lf 7852564565) (lf 140747555536918) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825410069) (lf 98965106638900) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559987) (lf 1080981565829988398) (lf 105016045559987) (lf 105016045559987)) (node (lf 6107521051) (lf 1022425979681292348) (lf 6107521051) (lf 6107521051)) (node (lf 141304291885296) (lf 1153024870511509552) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 2617548835) (lf 1035953267681312868) (lf 2617548835) (lf 2617548835)) (node (lf 499761) (lf 9298239979323086733370) (lf 499761) (lf 499761)) (node (lf 129757741859012) (lf 6493920524759159963662) (lf 129757741859012) (lf 129757741859012)) (node (lf 3457327) (lf 999913473465630800) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253521) (lf 3441009) (lf 1253521) (lf 1253521)) (node (lf 97318390292645) (lf 12482986042) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523106831) (lf 1022399588314824718) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 936830093333495828) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570207763) (lf 15435874311) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593337380) (lf 86867861782558) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118761551708308) (lf 1022431475628900388) (lf 118761551708308) (lf 118761551708308)) (node (lf 17249001689) (lf 999883786651680794) (lf 17249001689) (lf 17249001689))) (node (node (lf 10404369013426501148682) (lf 116557158711350) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094124077) (lf 9297996781644673400884) (lf 4094124077) (lf 4094124077)) (node (lf 69825498701911) (lf 140752723673156) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178765) (lf 936845486496284720) (lf 3178765) (lf 3178765))) (node (node (lf 125905692565667) (lf 98966650126366) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940565910847266820) (lf 1080980466318393428) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 62129454243941) (lf 7010456380421731205134) (lf 62129454243941) (lf 62129454243941)) (lf 3473723))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 10603986974) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670170696942895236) (lf 9371981933915436531796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807456308923179341512744) (lf 6789149494732342476814) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1646761) (lf 3359091) (lf 1646761) (lf 1646761)) (node (lf 103915460059277) (lf 138550948364346) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465414) (lf 1022418280012775438) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718415) (lf 6936669408524805292054) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161191059) (lf 16912523388) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 8486529181489698734110) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721031) (lf 140754334023716) (lf 52232775721031) (lf 52232775721031)) (node (lf 140753998905528) (lf 6789194542823244169252) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 102265185853586) (lf 138547391594550) (lf 102265185853586) (lf 102265185853586)) (node (lf 8389107765) (lf 9371900851529957670964) (lf 8389107765) (lf 8389107765)) (node (lf 52232909938719) (lf 124807858159686) (lf 52232909938719) (lf 52232909938719)) (node (lf 3326221) (lf 1153043562209460272) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (node (lf 126455112851590) (lf 126455380754476) (lf 126455112851590) (lf 126455112851590)) (node (lf 8486466157489772093574) (lf 138546787385434) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 8191210130727875624974) (lf 1958125) (lf 1958125))) (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 14362034262) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131406606491791) (lf 1022420479438716948) (lf 131406606491791) (lf 131406606491791)) (node (lf 9445818464107209818288) (lf 7010555464011580047382) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 954846693886673028) (lf 837764097751072812) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 30239992635415) (lf 9298113870836938735660) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 1022420481317765168) (lf 135804250415255) (lf 135804250415255)) (node (lf 140754468946108) (lf 1153018272770555942) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 34636696870935) (lf 1026933973664432206) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341883) (lf 1080981565829988406) (lf 8523341883) (lf 8523341883)) (node (lf 139652943757470) (lf 6051198665889813790732) (lf 139652943757470) (lf 139652943757470)) (node (lf 3293463) (lf 1153025970828460092) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1613957) (lf 3473755) (lf 1613957) (lf 1613957)) (node (lf 11879653541) (lf 17046683694) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 9371981942711529554020) (lf 14027399365) (lf 14027399365)) (node (lf 7584194661) (lf 6789140490831622602772) (lf 7584194661) (lf 7584194661))) (node (node (lf 113810124972175) (lf 12080021509) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703081) (lf 16912449632) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 1022424877619511318) (lf 16174948559) (lf 16174948559)) (node (lf 2023603) (lf 8191201127926667378710) (lf 2023603) (lf 2023603))) (node (node (lf 711652314142883974) (lf 117656670355502) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638710399003) (lf 139646432886830) (lf 34638710399003) (lf 34638710399003)) (node (lf 12691792317210304249880) (lf 1022421581366280248) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140204310257855) (lf 7674674293757002055728) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 855771350710796430) (lf 139647037456474) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140200551866527) (lf 102261024571450) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892579) (lf 8191147079233580695564) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 1153035866567475262) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598057) (lf 3457383) (lf 598057) (lf 598057)) (node (lf 1417261) (lf 14362001462) (lf 1417261) (lf 1417261)) (node (lf 15906414733) (lf 1022420478901846028) (lf 15906414733) (lf 15906414733)) (node (lf 1957999) (lf 6936804515414115024916) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 737285) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 86867861422110) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 1022435873004388378) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 7010555466210603302938) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393367) (lf 98964972765236) (lf 12416393367) (lf 12416393367)) (node (lf 103916399583387) (lf 131948912312366) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389402709) (lf 138001326604348) (lf 8389402709) (lf 8389402709)) (node (lf 3416479) (lf 8191210149419573297200) (lf 3416479) (lf 3416479))) (node (node (lf 12013854883) (lf 1144039658738401380) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 9371909873022863589454) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 5682272792713718054926) (lf 57731273252903) (lf 57731273252903)) (lf 3473717)))) (node (node (node (node (lf 548875) (lf 3227973) (lf 548875) (lf 548875)) (node (lf 8412526040113757855876) (lf 138549069316126) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98530627489893313900199942) (lf 1080981565830021206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893027) (lf 1153012773601722382) (lf 893027) (lf 893027))) (node (node (lf 1812045835) (lf 3506547) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511117) (lf 13825163342) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609573945543) (lf 1022431474152505358) (lf 122609573945543) (lf 122609573945543)) (node (lf 13577312605488510992464) (lf 693636812966674454) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013756563) (lf 86870478667806) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447589) (lf 1135001672419229740) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 1130506871703568422) (lf 52232641372183) (lf 52232641372183)) (node (lf 1024123) (lf 1153018272636338212) (lf 1024123) (lf 1024123))) (node (node (lf 1302559) (lf 102263507599418) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 9371972909123995729972) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418639) (lf 1022439175163199568) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260687) (lf 8191201146618365050936) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 12080021550) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 1080990361923141722) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 1153035863346249742) (lf 1941675) (lf 1941675))) (node (node (lf 1206973497100812292) (lf 3473791) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 34637770743823) (lf 131955757547606) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125297806) (lf 1022431474555158548) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 958563) (lf 792716004769005590) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 94566926254124) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 1144008871808598060) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068439) (lf 1022424879364341808) (lf 135804653068439) (lf 135804653068439)) (node (lf 69826438225983) (lf 828753597881057318) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 52228882882575) (lf 1026937269984591879) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228243487) (lf 125351037239350) (lf 4228243487) (lf 4228243487)) (node (lf 794719) (lf 6051207673089068548108) (lf 794719) (lf 794719)) (node (lf 3244315) (lf 7969930291925018607676) (lf 3244315) (lf 3244315)))) (node (node (node (lf 319495) (lf 3244381) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 116560312827956) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 9372026979807314968678) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 7674584206371291693076) (lf 7315693613) (lf 7315693613))) (node (node (lf 927820697673220230) (lf 1089590) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132503030833297) (lf 138553766936676) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948497) (lf 1022439171270885398) (lf 16174948497) (lf 16174948497)) (node (lf 1859795) (lf 855766399552307222) (lf 1859795) (lf 1859795))) (node (node (lf 963857191810515078) (lf 125353251864622) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576050203) (lf 116554273030190) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384969) (lf 1022435875017654328) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099733975230) (lf 7010609521500759752752) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581552427150) (lf 126450683084807) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139650796044446) (lf 1080966172667281466) (lf 139650796044446) (lf 139650796044446)) (node (lf 64328745951333) (lf 8191183108030599725068) (lf 64328745951333) (lf 64328745951333)) (node (lf 3375405) (lf 1153043563148984382) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253511) (lf 3309929) (lf 1253511) (lf 1253511)) (node (lf 33538124849165) (lf 15435874358) (lf 33538124849165) (lf 33538124849165)) (node (lf 129756332376204) (lf 1022431474018287628) (lf 129756332376204) (lf 129756332376204)) (node (lf 7584210991) (lf 7010609506107596963860) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456909) (lf 1089632) (lf 11879456909) (lf 11879456909)) (node (lf 837768498751226002) (lf 86867861487646) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48933972254741) (lf 1022408385884373028) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 792718203792261146) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139161) (lf 1035926879268028468) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029098) (lf 1080990361923141678) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 191323345518676) (lf 1022431477373730878) (lf 191323345518676) (lf 191323345518676)) (node (lf 3383707) (lf 7674728336952530599984) (lf 3383707) (lf 3383707))) (node (node (lf 55528894341157) (lf 1144040758250029158) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 1035941170838765646) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 6936651389728249266190) (lf 131407143297191) (lf 131407143297191)) (lf 3522871)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724199971) (lf 11543167020) (lf 30239724199971) (lf 30239724199971)) (node (lf 118211393167559) (lf 1135024762163822678) (lf 118211393167559) (lf 118211393167559)) (node (lf 909411) (lf 7674638246268285353998) (lf 909411) (lf 909411))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 117661971955796) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609573945487) (lf 140752723230734) (lf 122609573945487) (lf 122609573945487)) (node (lf 141303419363537) (lf 6936714444521079078934) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10182836929063844724740) (lf 1026907585519583262) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846777897163571364) (lf 9371756731943835041836) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122610110882003) (lf 1022431475763118118) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072827) (lf 7010609514903689986084) (lf 2072827) (lf 2072827))) (node (node (lf 6375596059) (lf 1035930177802911802) (lf 6375596059) (lf 6375596059)) (node (lf 1135011022429913260) (lf 102261024309302) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 105784551419033653416149022) (lf 124809066119256) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227925) (lf 8191210153817619808312) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3178841) (lf 1089541) (lf 1089541)) (node (lf 3825541157) (lf 14227767342) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 1135032458745249888) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 6051207677487115059220) (lf 1958059) (lf 1958059))) (node (node (lf 11611021453) (lf 10604290078) (lf 11611021453) (lf 11611021453)) (node (lf 91277957943850287122137102) (lf 15301640282) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412361) (lf 140752723279892) (lf 53331750412361) (lf 53331750412361)) (node (lf 974931) (lf 8191183113528157863958) (lf 974931) (lf 974931))) (node (node (lf 84022336846697872777953286) (lf 1135001673023848492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825655849) (lf 9298194935630231552044) (lf 3825655849) (lf 3825655849)) (node (lf 9076770979996205891734) (lf 999895880944042032) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544365527102) (lf 7674701309857208188966) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 122606218076311) (lf 117656670437462) (lf 122606218076311) (lf 122606218076311)) (node (lf 34638576148511) (lf 1144039658134208566) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510288977) (lf 6493947545257412608012) (lf 6510288977) (lf 6510288977)) (node (lf 3244321) (lf 8191327249606954909756) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3342687) (lf 1368199) (lf 1368199)) (node (lf 3959775267) (lf 125356405981236) (lf 3959775267) (lf 3959775267)) (node (lf 13893198019) (lf 1022395190134030348) (lf 13893198019) (lf 13893198019)) (node (lf 1974509) (lf 6936768486617095995412) (lf 1974509) (lf 1974509))) (node (node (lf 1140973581) (lf 12483354682) (lf 1140973581) (lf 1140973581)) (node (lf 131953275011216) (lf 139653412798566) (lf 131953275011216) (lf 131953275011216)) (node (lf 6107603027) (lf 1022408385213284378) (lf 6107603027) (lf 6107603027)) (node (lf 8389566565) (lf 1153035863883120662) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410071) (lf 139646903238702) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 1144030862041055278) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 977398781112287384) (lf 140754334187576) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 141304359002353) (lf 7969840213335401267248) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 794649) (lf 139646433230853) (lf 794649) (lf 794649)) (node (lf 516145) (lf 8855464078357723643962) (lf 516145) (lf 516145)) (node (lf 107598678076773038304280644) (lf 1153024868095590412) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359023) (lf 1153043563685855302) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1253509) (lf 3285391) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307651596) (lf 113262180548666) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232238784587) (lf 140752723214348) (lf 52232238784587) (lf 52232238784587)) (node (lf 8523735119) (lf 7674701299961603538964) (lf 8523735119) (lf 8523735119))) (node (node (lf 1204243) (lf 15301640199) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 927828391100006430) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 1022421580024102948) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783975) (lf 1153025968546758682) (lf 17114783975) (lf 17114783975))) (node (node (lf 10404224882845061103626) (lf 1135006071204577332) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9224227823600260169882) (lf 1135006070465806388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701915) (lf 1022435875822960708) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260681) (lf 1153030368069730352) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414894044227608580) (lf 1144052852877934716) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55531042054213) (lf 9371981930616901648462) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071983720075411622) (lf 1153003977508569102) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 117659287601196) (lf 127004935774371) (lf 127004935774371)) (node (lf 127008023109831) (lf 9298239994716249522262) (lf 127008023109831) (lf 127008023109831)) (node (lf 811051) (lf 8191183109130111352846) (lf 811051) (lf 811051))) (node (node (lf 10403045515) (lf 3416479) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 126458065109076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609439694991) (lf 1022407285298987028) (lf 122609439694991) (lf 122609439694991)) (node (lf 141303419117745) (lf 7305658333195195957270) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 117108257235091) (lf 94566925844524) (lf 117108257235091) (lf 117108257235091)) (node (lf 846777897163456660) (lf 9297996777246626889772) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 135804653084887) (lf 140752723427366) (lf 135804653084887) (lf 135804653084887)) (node (lf 14020088513050675347516) (lf 6789194543922755797030) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228112399) (lf 1135009369739460666) (lf 4228112399) (lf 4228112399)) (node (lf 1564735) (lf 1135020364117164086) (lf 1564735) (lf 1564735)) (node (lf 140202699579551) (lf 17181728872) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162391) (lf 8191291218610912624696) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3342681) (lf 565253) (lf 565253)) (node (lf 7046897705) (lf 15301640238) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 1144046255204073568) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 8191029990041315360788) (lf 2056363) (lf 2056363))) (node (node (lf 43433863667727) (lf 11543814188) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695688749) (lf 17046683738) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 1022413882503069718) (lf 62128917192777) (lf 62128917192777)) (node (lf 111830139851395718072385586) (lf 7231970436092025864214) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 87421443301523) (lf 8925921326) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622761) (lf 1135006070465789998) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348809) (lf 140752723509296) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304358953151) (lf 1153030367398641702) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 105014031999119) (lf 125353386082394) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705567) (lf 927843784262795322) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859683) (lf 6936768482219049484300) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 140750105673788) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204817) (lf 3457381) (lf 204817) (lf 204817)) (node (lf 11611234443) (lf 139650057355316) (lf 11611234443) (lf 11611234443)) (node (lf 13624713357) (lf 1022407284762116108) (lf 13624713357) (lf 13624713357)) (node (lf 15906676909) (lf 7674638249566820237332) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 14227767303) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 774706000413687838) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 1022421579353014298) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 6494001596149522546714) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893717) (lf 837768495797583924) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559979) (lf 1135024762163740718) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825607806998102042) (lf 1130512370738184252) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162371) (lf 7231979457584931782704) (lf 3162371) (lf 3162371))) (node (node (lf 11208532131) (lf 1080989263820882020) (lf 11208532131) (lf 11208532131)) (node (lf 466993) (lf 9372080998813587701818) (lf 466993) (lf 466993)) (node (lf 129757741858980) (lf 6789068429939049660430) (lf 129757741858980) (lf 129757741858980)) (node (lf 3522863) (lf 1153043564356943952) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1384593) (lf 3457393) (lf 1384593) (lf 1384593)) (node (lf 103915728511147) (lf 12483035194) (lf 103915728511147) (lf 103915728511147)) (node (lf 61029271347279) (lf 1022401787338113038) (lf 61029271347279) (lf 61029271347279)) (node (lf 17114734831) (lf 999880488116797460) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337364) (lf 1080950779504443422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 972894631594852500) (lf 1022435873675477028) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577667257) (lf 1153043560733065242) (lf 16577667257) (lf 16577667257))) (node (node (lf 102815008776339) (lf 9060433974) (lf 102815008776339) (lf 102815008776339)) (node (lf 8389107771) (lf 927840485727911988) (lf 8389107771) (lf 8389107771)) (node (lf 69825498701903) (lf 140754334285892) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195149) (lf 1153035865627951152) (lf 3195149) (lf 3195149))) (node (node (lf 99517413531813) (lf 10603642910) (lf 99517413531813) (lf 99517413531813)) (node (lf 14295802051) (lf 1026937269984690260) (lf 14295802051) (lf 14295802051)) (node (lf 57731273498665) (lf 693632414920163342) (lf 57731273498665) (lf 57731273498665)) (lf 3506491))))))
set_option maxRecDepth 524288 in
private def p35058 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fb65f68119182720e4606c8990f292fb621b854697cf1c343b94be381f204e25f0cbe10ae615d42bb8be697c32f845fa858318312f862c2858917c52f665f4858f18192cc6609857b17d92c762be857f17c11dfe0b4814682fb05f43bf49eb884a12ca4f1c2e105c62dda4cfc32d115a1fae44a87ea93331b7c445c89511161afa3f1c89f0fc520ee449883a92ef1ecc4afc8970f1124e641d892791261eda3dfd0d50ff91c3644c877e83ef07dc4f186c90d8218cc35186a10e0a43c412580f30e1a249c044903700b217d43df89ea8e1b1c34493c045008e368468385d11afd1c3607986c10e0a092c15d90f1011240dc31986c90d8217d402c86d70c9a1c1419887190e1a1c6c3df899913de0dfc1d383e1214e1c7a3dfcda11a42179c6c541f793c61b24360863303ee43c43df86a30d42177438285df049603cc0238089206e24e438d8d6b07120e1c1bf8927040a257a49cc6330d921b042fa80590e3627ac4cf8b1d06fa0dec49c820512ed2c766b38d0f0bce357a3dfc9e30c66355c3df824b0d45278e36086330d42265622587028f7f07dc3df8d6b07ba350a3dfd0f103ee1c6c4f18d6b07120dfc58e899513261efa4f1d0f103ee1c6c5ec89e113c602241678b3106fa35aa6abc1f71ad60f6c6ab50f18d821c0c0b7870483ef1b040fb8704937f1dfc44c87a0937b26fc4de8088a1df405c3b950eda08613f2875c43121d3151c3bbc0690eee20f263cc069098a31e43ba50e78876058c2de8547098a439641d8c79912620aa3dfc2cf011107de36086330d121a8c3508703049603cc225816f1b424394133828f051231e468380390472439c305886b11321efc0fb82f10685439e21984391b1635fc02c80470111439638d839a8f83224c3e049e793ca279c04450e381da02227f5cfeb07c106260b78088830f0624014818690030d5c400855ea1c308d40f850df85da0bac84548019002202c42550dd8e321bdc341874ca18b1bbc862425784a6095c0f847378e2615dc1d3873690632254418482590b22092847c66b0b0a1b9c84750db82de092c86cc0f30111435e4058800a1ab2204433505d8e2a0ee482e50d3857a0ad2868c41f0be5433e45387f7219b1c4439986b906a5432e805889aa1931c541d0905ca0db192c83650638b86418a863c6e50ce21cc2862c135065d430e17584fb07fe00d2860c5fd0d2142fe26384ac8f57225c3d550bd8eee01a285dc8ab0e611fd642a87f4a1731364289476f8ede1f3a85bc6570d4121d633587308c4b21d431250b58cfe1d2a859c6f90e95227638786e70e691d9e3b3889ca1631b5c3b7889b0e3d42be2028468a137426c41850ad8da613f2420c8a9108142ae3888736a15319dc39b50038e36400a853c89d113e201a852c6e90e69428e084814ea143137426f8034a13f1c6c1e3875285af416c3eb42d385ae01fc169509d8cf21c4437483c30e65426e44a88ac88af116422b8034a1331f7c84bc7110dca19c439945ed8b8617b284ac5c70d0a107c37d85faa127114483950918482177a111c5c70b96088a847c8730e6121c63b788710c492126312889b115221c23b5c76b1091423644f8842a11711542298034a11300c40c243f1814e0fc40888034a10f0e44331829ea10b0b14348508390ca22b2840c5c90b9600d283fc6e70b1e1cc283ec4b5095d41ee0bf8181006941e644e889f10f541de7f48878a0eb192c83286910fae22a443c50738cca40f2838c66b20df1c44399506d858a1a4a82fc5c50cb6177a3fcc1e704511f7e82d88a68edb1db43ef47698e221ce445687690fd622ac3b387f904aa0b8c82f835320d70f6419550698fb6219644a8864a0cf0954159506584a20afc1595063881a17b2830c0ef05b1417e39c90590565417617183528e631c44398505b9152226a3eec8810fb941663ee8881115d415e03487f30eef21dc3bb505587ce108a829c0450482077c105505180ae090c11040b980820a3c05c504f8f2a05f644c87b482f705f4005817aa09b041c08286d4a0970b941b750498d8e1b4c29950478a2e147c36a5045822213cc2725043808605ac04445ef8b8e17bc321504183be08221f6c05907da1144210503f8882110c234503d8e360974321503b8d0a40e62288642a063015c818503780ae0914044503582060492819c10302d60492818c22500661092817c443091e1342816c28f05b540ae0209020a053171c38c86f70da9409e14a9018a04b0c741a15023861e0d0a810c1030626049280fd019203b199414f501b86c2060a80cc0410171405e44c87be801b090480b4001801a00040f8864f03e9405e02b81df0449205e44b8816a02b1c4437483c50e71221e44d876f0fee221c1a9861f0d7d404e30786150d7e0d4c808c88b112a1fea807c1010255403603e8556a01722a43fb5009883600d2803c2e5063940162e285dca0070dcc3178728a0031e8c449878c90131db44044fff88921c0a7fec2051ff7171420285e29ff31b6c328838b0e3d3fce3888ff89fdf1c447f9876f11363fbc3fc876711563fe639a87370d5a183438f4fef86aa1acc7f74ff791563fd644f87f89fe71c443fb88a706aa1ae439a4ff185c20d4a7f7c3570c2a1c7a439c6251156227c4394fed857a19e41d883e10e663fae4028fe99152229a7f3c3ed08513f9603e808305b5) (ReplayFast.packedGroup 6 0x42a21a9c71506a50d6e38a835a86ab1c541aa43598e2a0d6239cc7110e71157e389855e8bb317042ec45db8b82176a3bfc0550efd1f9e38c87e69b43171c6d049a1898e2682353c6570d4d07de38b81f6a16b1c6485a50b38e3242ca3fcc0570ff102e607780b8a1231714848505580b24152843c25d210d428e02a90a2a0ff19dc83f504b8e36412a820c241208140ce0219032a06b010c81a502b82d640aa807c099204d088602b8220844b015c112422980ae08a2212c059084910a602c842888470164211442180b21082213c059084d3f9e02c8fe68e9f1c643a7474d8e321d323a8c7190ea11d2e38c874a8ea71c643a9422780ae089a104c04504110dde38d83768e4f1c5c39341eb8b9607aa1f9c5c907e504ae021812a824f010c093412580860492067c053019d034e02980d28bf7171c2fd4ff98086403a0a4c0550291052e02a814a829f01540a7414d80aa0532068c05301a1032e02980ca819b014c0664129808604a20a3c055028d04b6021812c8bbf17142ef45e18b8a17822fcc5c70bf117de2e385f68beb171c2fa45f38b8e17ca103c045040d083e022820e84170114105420d808a0832203c047080d0dbe38d836e86e31c6c1b843738e360dca1bac71b06e93e763878ff88bc717142f147298e2e1ca2392c7170e491c8e38b87229e63014c7ce4bcb8e1e2f2a6ddc70f1e610096022802484db194c802422380ae088a134c26d04d236ea3afc75f002d443e06580a1221b028c321510b864a3ac2884d10905860b14587510996e60af459c50fb884a17241f786d4a1ef1b54089905aa1a318ec13182610daa42c627084e3006942667da85bd1f71416e31d905a97db057c01f8beca0b718e405490809fff3c847a083251d493fc67c983df1eb93e76076848d1f393e8e36187029f3b028c0664bcb8e261c545e54f358c9e07bc1394f318e261c446194f058dea1a04781c5c721a131162e085c31889359e1ef8fa28bbb3ffc2ee49ed8dea1c1a4f5c02d08b227aa4e6c7030e0a27060b7834293431a044c4c451095d00960388025041525be01080230309256e50781d5158d1a9e34084c70d4d25462a9870291f7170c33a86ed11f5250612a88e3877a238a47dc2190bd5238e33c87f78e1e416a3b7c76f0fed229e36b864d0e3f1c3c38f48678b8e44223f3c6f11e091f4e3f387bf91021f4a399cf1d1cea0bdc7c9406b920e1ccc03580790446171c68f8949119e08644c44733920e011c80281f711f61efc433872b00d6007403c910104420f2c8848f3b0e66253c4a089510c9a1b5c1bf90988e671ccc1bf8997043225ea399c6790e1e238c37482190e66276c453864d2161219e3df8047200a01ac00e807904424424433893b875a0ec449f486780d601e400e822110ce253c4a8893d0c9a1b5c4a383792131219e3878043008a219c4b7898305ca251c374831b06f20e341988fed1265219e33c86e5212e22bc440886712b6251c1bc893a92b725ac4ad82191acd251e0218045200d24ee84b88af1102219c372867911c608646b388f491c7260436b89468f7f24ec0358079003a08848848047200a1efc37890b51e0a0f246c585a111c625264a485631299238e035807b003e109403c801d0442233c47189899382158c4e648e384323cfc471840d11b11efe0358079003a088402280471312255c4f289ed079626841d485c10cea1bb410c8f351e060dfc12a85d121921efc2f5493b921619fc03c80750086011446482e5063a0e3416886a291f7241c023900500d6007403c8221221224ec03b82f100f20d0c0358079003a088436d838711f6253c49f89510c9a0eb484c48fb870e1b6c1d88947066623ec79849479302260c3269098927701ac03c801d0442442403b82f10686241c0fb893b128e26241e5895713da0ea487b49478de242d478283c91b161684035807b003e109403b82f100f20d0c00e82211fe224fc4a8894712860ccc2068f9c9fe30e1c03b82f100f20d0c1cc88cf06663ca447dc21911f53b8612a90c89c0f09547f8493b80d601e400e8221221201dc1788343008e401403a81f71c0e0b4449d867f0d4524ee49d89e49c0f01ac03c801d044201d40208019008a0974152890b0de23c141e383610196230c46788fb0666086477090fb1c0d44263798da0a20f09fc3215105a19e440e10882bb0565433e33e86a2927701d403c82d1008a255c49d82bd03de3c3a82dc71f20b6433a411c881104544061d883a7128143fe2c28730a1fb229440483e0a1f7064c45b50998e1e426438f4bed89de2fb287cc5190da9217e0f7885e8fa307bc3e850f784320ccc795485f8c9e170436f838505be0ccc2ec82fd10be22043f350f584a60df486447d18dbe170432782bd04a20e142ec827310ba22543e849d5857a2752879c2df06660caa878c7dd0ff9404680886be8faf22a43eb50ef845a34725f3cbe700d13cf60348be701613c1633f874c9b4319f42fa4d8b8b3e42d26bfd00b1009359e2e08045008e3c142f585d11e79275612882b2923727540ea891a9abf152c2994d579102217a3c4c04b112e1e24061477591261dd403447bb905e076c40187ba9a4301a487781f09a1f059c0444d078a3a14940e74c199272151241bc8370f3f225c3cf4889913e222435f479580d21dcc44c87950231249e0ed89270f45)) (q (ReplayFast.packedGroup 6 0x1e72918cfdf1fc71a347f14dd3810e01fc268486d80fa03c49199231011a374c6eb8a1310da0a82919c0ed0b5e38ca918c0f101821e2c38680b10b5e3762917c5af1f0d1e260488788a45b4134093522b88661dd2914c0f309a2021c16c52278c921b6c1c3871ea44b18b4320829ea447198c394522188ba1194321521f846e00f40268157217948760af80f90a1604ea90dc6f30da9486627986d4a427054c07c81af0232484c06152178926033a90ac10f01320d940c552138f2e1e32908c10f0da9483e07c8118a41b078c105520b861a0492904c2410441481e27c81268f0b0194031806703e21f143cd8785240b045c00580aca40714940a552018a0a155a8ffc103024d47f607d811890a71e3c42951fb891e14b421051f98ab247ba8fbc7c50f3547d604680c3015e47ce386878aa3e3045c8d98138937f26fc05751ef81fe05e409c87a30f5d47b604780ad23d705e43d5877ca3d3025c07480cca19b3fa480590cca3cf1c548f286250ffa22bc86651e58d6a1aec8f1d06f23c33fdc1a95009a162472429981452011477e123820aa363115c8d851dd8492082217ec2df06660bf25bec19902aa474c07f878d0f4604e258acb7d06fa2c528edc38506f62c7a7d7cfb70b6a3eba611c57d0b0a308a8ecd0111129475e35c8352a3ab03fc09b51d38122030a726c03b007e00f472651d1887636428e7cd831a32179c6cb51cd89da04628e5c6510db21c7a401c8030f5147268588534a38f1b1c3698534a38b095415a4f3d88823cf28e1c1dd03e147061458208a37f0dec1c28a18a37b03ac1684b1387120dfc1c38b12a377011c020846ca3731c6c17283750c761b528dbc16d025946d612e8372a36730343d051b18d0a190a8d7c099030946b604f8184a3571f9417f51a9847242f28d3c37106e61b1c31b874ca34b02b48d1c7830f314686170837b06a9467e1bc8a85233e0d541c982e114b5467e54291571451467603e82d8a33719e45b351998cc60e44392519782120522196c33305be0cb28bac25122e946561e4874ca327198c3924f038d0a1bec7815191878a21fa8c7c62306b546361c08894a31719e4855518983de0bf2102c2050639461e1b286d4a1a343441ba51498d0a45228c2c6f10e9d460e04b8034a30305940a3517f840a177a8bec219056545ee84188faa2f3170c376888aa2ef0b941b85175817e19ec15a51738eea1e3279dc2191e7545c632082a2a2df0b8c1aa516d82d205328b5c4510b4945a61228226a2cf136c27e516585ca0c628b1c361030d458614b8642a2bf08148aec65f0bc5456e32e8406a2b30e3c394515786fa094c1ab515584ba0dba8a9c2e50da9454612e904aa29f09848a6c2632141452e0fd829ea27f1bcc89f5149883e12a28a3c6f70d061d2a8a2c65107121c7a84dd09b0a25450e01582eea27f17cc2fc8627212244fc11051418fbe1c7a89fc1df0bbd44f61f38420a2771c7c8658354a2731bdc89b87028ef720d43bd51378d061bdc22285f2a26b06447685133903220341fd513182d60d0a897c3f9102a01a2896c4450e05100e32e8403200944ae44488aaa253196c8025127813e032a892c1092247059c0a351218c6e0dca88fc24b068544763b987cd0435446e0b58124a233027c0695117a09a04926b3cd671f0d44561028316a15f19748575113813e0332887c6f10e95439e29d870aa1c319742029004a18703b406850a58d0e42ca847c6610e4541d632d8722a0cb066c6fb5045848e083a816c109028d408e5d18bb18ace2ec2810c6f120271a1c3a54821904220c42884fed81d60342255c63509553cf61f384249c0f0bb48614d8b80723cf2400c71510012f8e388908e8ed30ef43b449eb80a6443a454c02113d5227e15f90748c23184480948998e223fb22eec5c50bb9225e07290e6912b1c547034893809a2f8a448c7191b15095e01e8256911f00f4870488d82ce0d0a440c66f20c921fe38890a490ef145c822486f82d64082436c24920452186077902c86af1c541ab45d78b82175a08bc03b022d17a62e185e883e700f40f941f5807a07d20f8c03d03e10fee01f83fa87f300fc1fc40ad807202b2057c039015d02c601c80b08277013409d4139809a04e209ec04d027904de0268136823700ec08d40c180960302061c04b0185031602580c4843b013c10e421b809e086a08ec03b02390ff601f83fc823300ec08c441180a21042209c0510825103e028840e882b014420a47358e221cd22f5c5c30bd5216e44f885a90b322a4430476390ee1d8a408c87710211f0e43b87c28f0721dc3c1482d90ee21b23c7c8770f1d206e43b882c901f21dc40d480b9126203a3e5c8930f951e8e44987a28f2f224c3cb47ef90161fba3eac80b0fa920d642c88348c4b2204312485d910221fa3f2c8950fc9215e44a885c9007200c42b48519006214240ac803102920fe401883e905f200c417481f9006207a42ac85510dd1f8642a87e08f9b21543e647c590aa1f123b0c8990ec1213644c884c901b226440647ad91321eb23afc8970ebd1f1e44b87c68d7f224435f477b911e1afa3bcc88d0d7d01a63bd80688ee71de403447718ee601a23b2c77100d1005e3b280168ec71d8c00b47618ec2005a888c58d077e05cc1aa86bd0e220d5c31186b90c361ce4421c8ab113e210c2af50a98e22) (ReplayFast.packedGroup 6 0x16ec0eb825915a62a1452d8acd0dca431c1d382e10dbe22b4455888b1fea467c2ad8aba84b31b3c31d85c50cd61a5442b92eb1c620e9c17090ab25da22b445582bb07be08f416187e51fea46841a9825925de13ec27e8d8d08c6045415081ed05f54bbe27385c70b921c042a9854b084a35446a38d4b0386071402884331982321c06080ff0f1a1e5c3ba8119007a0bea718c5c50b8e38c2976c66b215622bc455885d1fea1a4c30a864715020b841a946958cd6365c3808d5307aa0f7c85590770d29273e2dc85bb24ca4bb431c85c50b92365c6c8870108964ba420389cea5db17142e392ed0ac22a7c2fe8a9ca5db17142e38ab90bfa2ada975c5c50b8e282c2fe8a08a4cb2a842b08aba9c632a0c2fe8a8090af17142e38a5b14b217f452b45d78b8a171c56b8a5f15a22b6c33486df0bfa175c5528561157d175e32386390d9e16ec347887d10ae175c1fa84fb0e024ba44e7c28f08e103f61c883931c6249e43ad80fd0b8a171c4e792e905762b0c5608a7f158a1b9433883a70c8e499483752e99aa60f7c69d52e799e617446a449d3958617f456240fd86f20cc438089cf1b2e29fc1d380fc939f274c4e78ac493a7171456049cf8b8e17f456140fd8e2216fc2e285c715862b0452a8ac50dca425c17086df0c8e22bc4568d570fca222c2eb82ff01fa2fb24e5c5c50b8e272c4e785fd13a54b96124820a97b31cac5f08bd8a4f3198c3914d559aaa0f7c69f52619b0a36542858cce9c63198c93c8ac89c1f040c04c9080993303cc2684c97809a325c6fb47778eee150264bcc99192e01440278e2b1c1e38c42f887030e0a149493052e383ce0bba901d05325a640c632f90049c63013c70780511c56326464b8e31044a00bc0f385312062052a873c169240538c60288e2b010e020c8738e310a4a1094018814aa1cf013c707824521cd4b860808124a5bf0f9c20352dd902220f2298c52b0a621b5296dc7b5181a045a818c085010640c296cc24504494b5e080816502954b562f88702a5a7077c10352d181de4062967d0530be94b36175826106dd4b2e33282a4a59305b481a469d81de03cc23646998d3a1a6432152c789b2157a962c6f1213d4b0e374906ea50b1d5c94252c18caa4afe3ad8722a57b00bc105528d90ce433c95d824325194aee33e86a0a54f4a9c51d52b98caa0e3c39252b789b61b5295ac3c70fcf1d643f352b38abe1dac458907ea2ff450439846aba2fe290c3558a3b147a158c3ad8a448d5745fc5218a3b147a158c52286550e451aa635586270d5145fe51d8a3d22fe291c2b18a4525631d5484752af8d0e168484f52ad90ba4212955c767244d4aa68a2907921094a9e9498a36a54b27ec0ea8a3ca5471d5451e856314894a860178220a50f059c0a650ff8dce43fa8bfd17f147949be3b3871ea2ff45fc335926f0e6222bc3df885d16522914943929f8cc21ca2943c37907220e3c5098a2f058a192c34984b5097628d43308451250e09ec055846ea077171c81d529da1ae22cc837529b875a41ba94cc24705a14a5e12e83d106dd4a568a28a12a527158451e529185d2413418e528f85a60b147ae528d81e60b42945d06f0c360d4a944c2c504e54216325908486a3187c1a88888a50f07b40f785df147d4a1633f90b2a4e349c451e52838cd60e9c8f352819046121a938d27116522912938c66124e149fe3a58a42a4e349c452392798eaa1c8a6bfcd7f07c149de16283e0a4eb0e9c1298352a4e349c452286d90dae49d2938d27711561ab49389279145e198493b88ab0d5a28ec2bb87350e4a0e9c1c78a32a4e31d6c521866b24e149e637086df24eb49d451b5277a4f249dc51b52799fea1b643708a45145e19843949279071e0e4c519927d84a6284a93cc6b30e520de41c78a33074e0d4a93bcff516522914330872906f21acc93c8a33074e0d4c1298a13072649da93dc40504d949e63308729071e49de51786df24eb438451f5273875a28c2938c73124df15dc51d514d8da649648a683749ffb19947fe5265a4ca22ba936c3150a0549ae1729007062e05ac093485b90b621ea934c2a7054607ec12f8034a4cf17f42eb526590ba1a428bfc6e914612d3e3628708965b1b6c1c0871e965741dc3984b298ac628ea593c65f22fd2c8e2b18b4e96432c8c5948b210ac62c9a594c5610ace2caa591cb231652159459651c9805e00a40a091c8a4c70ac410d526182ce1bfc92fc14b24bb043408586d488e7025c07480ca88d711cc316846a8f7703943dd84c2a4b70b9c1a1525985d609841ba5233885a0f9408c923307f1495e2f3821ca4ab197c2ef525381ca1edc41581db0986063c23a91e8a4a300140575039880e197481c524f8f3e04dc926c18f0195492e06e8039009a03e43ca5249981a0462918c62f0c8211ba5ccc02f0056062a3f0c313025112c640f87a8895712ac25847738d061d4a165c7730fc20b2a436c3b107460ea45cc474b8b5e1d2c4368f870de2265491852478b7a3f82436c74b010e020434482d88e9716bc0ec81d50d121bc4810874b0c4e18dc92384d124523e1c16182c507ba0f7c43652478b763f7a922c3f9102a1e1a921c0f109a14676041919ca48304dc008821aa47f1a1c321523d86f605da91dc2d904961c2a91cc24b05b126263438988a46f1b1427e52358c4e18d42375233902a))) (q (q (ReplayFast.packedGroup 6 0x2702a03c18f005206744298f591c26125c07680cc9383270409b53cd9eba4ea637e925c938301449f98f5b0866500c72b803b217a1e6407b811705e20ccc4e08f40816301449f98f5b0866500c72b803b01ca42f43cc93b50f021edc9d4816902de3a947a080e52806395c07b802f022e0bc417b8f09040e099c0588dbf279a4fe62dd81daa753395c01d80511eb610cc9f9940301ca1dc440693a9276611247a883e507f601449f98f5b0866500c72b803b01ca42f43cc80f7005e17342e893f91e114ea604093a8a80b06440ed53a980a24fcc7ad84332806395c07280f71a4e34ac9d48ea50f2a139c2ab852724b94ea602893f31eb610cca018e570076039485e87990eca1e7ca0293a91dc950160c8938f112650062739200a753043c0888e571eb610cc07293a9025e00bc6938d2b28023ffc90d8224a8034094a008342a75300ec9f980f72751500e72b815302be05747528f571e82349c69593eaa8031bfc9d753ffa7de151a153c0e51ea90a7614e862f054d4ff629293fba4361092908c11124214fe610582f1022d4fde0978023003600bc06a808902de08847ff53f58962104a800d001026d150e3ce883f0a854b7696e8540a7e708ac0178f5b04664fc61108f20a7db4fb47ab52dba5b6076a9f7c5bd0b663d547ac8443091e10829f6c7011eb94fae37f925ca7d3089479048538332064c75281091dc916b622485568b33036c24085ad0ab2030c4298598a7cf038405753e5811e02ba9f1c15b033a4f2a9f0c6f90b364dc29efc1550322249c09c53578fea1e9a99bc15326ae4cda9eec24506854f6e2248088a7b3023406b80c2a7af194c35153d5a4ba05229e9c16f206d467e06e80d91b7e467c70953d1888a10829e7c1bb08e54f360c7819908e6384a9e5c0f9209d4f26084814aa78f11d42498f53278b0f949e1c50f081d4f0608081bf02914efe08090e6a777063c0cb819d27754ee6386880d27714ef6080814aa7773a949bc8ee48ea31a1c3a853b987f2003c05753b78132407a9dac05124554ece00d802301114ec60f182ee803300640108088a75f0c1436a53ad885e11ec261538b836e4e2a902c70d24094916009800b248a02ba9d5c07d00fe0c0c1a153a9809a054c3b287950f3e139c900813aa74f222443185eca74b112c247851d08414e8e00580aea7431bd43798424a73f01441f2912ea73b0c14105539b82520c1c36a5399833a4bfa9cbc3e71e7a10849cac6850be94e4e29186f31e794e46188911aa71f056c8fe538d8222062a04ec3112065026e04d809d0c854e2e2909378a713112c0b485210aad4e1e3ba800702314e1624081a10185030615880c0a5a70904969538388fa030a9c0c1a523a51e5601d8794a6ff2a0452b8381159d4df61f285e708214dee0dc9126a40f040c903537982d2465a9bbc0e920314dd624684990c854dce21683e5081e0fe44068818a6e31a1c3a9533189561144254933124694dbe1bd83a311294db61d38253219942962cd90a4a6d71ba41d683331fd641ba9b4c3932445127624e84a50c8548ce07d84f124654d9e0db9196a6cb142c09c427b81f60bdc08b427184e2185413d493983b624e42a0536382d214840a45361807a0564026843f23514d7e0aa80ff0322249c09b535d81f6057c2768c138232304c2a0535b89461082806c081201907d611681dd03e94d6626d854b09fd4d5e8d98118a6ab13449a9c65708e14d4605080cea09f076c8278118a69f1104251913ca69b00fc21b90bc9bab02440604dcd9b9a0f6c1ea8dd49b9b372c1e98dcc81fb198c07e87289ab3351c1ea8d58a697168c2e285c71592274c5ec8d9aa693142c668534787ae0f4c693534587b632929a1c0dd0161351e1ed83d31a8d4d0604f908093a7274c560533f81b22df2991c06d05b133ce9918cf31a8a0be4652533d81b2323a5c0c5e717014cee17a815d022d4ce60a9933781f204da990c5d119e94c7698e8d7b086a3642877d32121de340a99ac2f923854cce0b1815b19614cc604b80caa65f011402082a4a65b0f6c6b2532b81ba4ca604780aca64f4c9c6a283dd1a454c9e1ed83df1a4d477e2e285cb23bd4c960b28101024d4c8e9918ca705e6327a991c2f505ee33d2990c239046633ba98fc03f007a33e298ec43d087235d2690c1dd1a414c6e98d877098df03740728c6ea40b3034902531b981a047298cc03b007e32aa98bc0eb05b14c5618992e4a627012c6415311812e033a566c68d15994c3e9878d3b045e3472987c23d04663422707c4451c1d4c3607d8beca61705540ad8ccd25c232c241bc139106e1502984c6c30e094c1e41f8546a5c30594970417d82fa076a972c5c50b964b92982ccdb19aa0bdc64e53038926108a980cd5107be34e297fc15502714bf6028804d19914bee1ef8d2ea5f30f7c65152f78052049297ac6c30d9e171c2e485370a6a123c21152f3818e12ba978c3df1a654bbe2dd85b91b194bb66be84ef1b31467e0e28e31892e47a2707c5c70b9214742124acd85560b2a4e7cff506a5233646488cd0111231646188c50111215e0de818681fb198c391875b01f91a560218e0e84b3340c65a82f71aa503f612c80fc8baf05ac09642598cc60e4c39187550bae09644e742fb80d220541fe42598e22198c391839107260de42df85c50b8e07540ec85b90b5e) (ReplayFast.packedGroup 6 0x3d54026815501ee064497f87a50f421c349f989bf1ea200fc85e8b7d88723d6a4dfc46327ca36fa214c0f701ca16ec9ef441181b22df423a809101ee064497f87a50f1e1e84406870d02aa02c4043803123de4f7ca058f59020a3d4c210851d0b723d5a082c09127063d540578dbf08c63d441f2842d0ac20fe2058d3f30162040c0808ee51d4a05542088f55137e384c06c809108523d5c00d81051ea603c46df80391eb64f6e9da8781015d041605881031dca10447aa84291eae4f6c4df8e1302023a94083810501ee00c46938d2b274a3d64a05850527f5502e04880d902aa06445be91ef0aea4f7a214d3db137e384c05881011d4a040c77284291ea603640aa819101ee00c42dc81db27be1ecc282895f084211d48e94429937e384c06c84111eaa02c40808ea502aa040c7728191009a4fcc07b936508621e9485e934d00723d446df80f108514f6e4df8e1301b210447aa80b102023a940aa81031dca064402693f301ee110c22584471ea63d5c7a89365269a1e924dfc4111eaa02c407684291ea2006c7ab89bf1b7e4f6c3d0880d27de3d4c1f29403886e13ac1fc53ef81da124c98853db816210447aa80ed00363d5c0808ea502aa040c772819101ee00c409c93650a0a14247a98f5908864d6a4dfc0b108223d5400d8f5708523d440808ea502aa040c7728191009a4fcc07b803101ba26fc0ed934d0f4a04e49b2850527de3d4a00dc023003605b42258088937f10a47a8803f016204047528155009a4fcc3db87b90eea4d342158f5702da4eca214c4111eaa02c40808ea502aa040c772819108523d5c2dc84631b7e05f606e808f02fa02ba214c023003605b49ed4411882216ec4764411806202c43bd80e502023a940aa81031dca064402693f301ee00bc6938d2b0eca257c3cf8137027214142088f53137e384c8e98475084210a411080851ffe0d0c09086f3245926fe05881011d4a0554026877b01ca4fcc3b284111ea6040c77281411b7e008c00d80e9137e3d5c0b693f1888a02224dfd3f30162040c77281011d4a1dec0aa804d01ca064485e87b90b7a076a208c0b102023a9407b815502063b940c8879f027204dc4af88171eb64fcc3bd81411b7e0394011801b005e4d944df850f1eae3d640b693831c2603a404484491ea20f94208847523d207147a7832927e14e0e04893828ef710f47ad4141811e00e40728155009a237a09fd3a10da9043637f904c81631deca058f5b01623d5ca018e5701ee04347aa85bd027e2fb47a8413f8b7a0424772843f27e603dc2768795209e014402581971ea6384c7ac852d269d043672b940b02123b943bd8f5b01623d5c21f940300764fcc09f8dbf011e0434223814111bf4fdc3b841418046006c018805100963d4c709849301da10840a08088821b1deca05810d1eb602c47ab843f2806395c9f980f71ea213bc3ca84ff11bd04fe72b940b0ef63d6c0588f57087e500c9f980f70052008c00d80f108c63d44277879500a2012c7a98e130886124c044813f01991dee0588f571cae13b43bd541181ca036406e8f551c2638c46df477b8ef63d4ca058f5b01623d5c21f94031cae03dc07280d901ba150c7aa8e131b7e141c7188f58a7ff03647094e31838238c23bdc0d5281602c47ab8e57005213b49ff8141028a4ecc22184171eaa03343bd53ffa81604247728e57271e3d6c0588f57087e500c018879d107e4ffaa06c44309261082a05cf5b01623d5c21f94031cae4fcc07b80311d4a0134a058f5109de1e54a0685050a12142c7ac8f53117322e422182a6a81b10fc2a1540b9d4a3d6c0588f57087e500c72b940d2815503e85e883d0a895036026803b27e603dc01885050a12142c7ac8f530882108445c8475091e1dd43ca8f55105614f4261540b9eb602c47ab94031cae10fc07b84ed0a87150c08c54098f4230348e653e98de617ca9ddcf4f06463d02694c4ed0f2926fe2f285e727d122e6210848f26b63d543bdc0db1c2502c67ad89bf1eaa10f407280b11ea6111429d94031cae00ec9f980312812108423a877b1d4a04240b48ee5276622e4709804b10a645cc8e9477b81ca3d4c01d93f301ee00c46948d25009a1d9485e87950f3e1e6408b86e127763d649ad8e1310a604e409b84d50dde144416f877aa77703949dd540981ca149428e8ea51eb24eee2da94089173039472b803b27e6128c0638f590b6a50247528525277622e49fe5409809a06749fed0bd242f1ee40ed49bf81623d4c01489bf242703b490b49bf9cae02c47a98031088a500c7ad803b27e603dc011801b1c26012c42980d9137e02240b4816f1d4a3d042a8842108ea27047a884390eca42f43cf8799026e0ccc08b49c188c647d46df49bf9a56349c4e08ea501e236fc04680d910a600c49d28f59088a03dc9098475084214144df9398a7ef1c3405752138186484c3c684e70f464034282889293831114018810d02164ff2058d4031eb6395c01d93f301ee014421980b11eaa112c4e08ea5021205a477293b301aa03b49da87951c261e34273885323a612149c48f589383395c0588f550896500c07b8023003600bc6938d2b280e270406a80dd27ee03640448dbf026e384c0b787a11e82303408b82f105ee3c242328207050a4dd498849c181623d54a038e571eb610cc028940300764fcc07b87650f3e)) (q (ReplayFast.packedGroup 6 0x48b2214d41300ce0194031842b08523a1c764843f1d8a118c6da808f08c202bc3c0879723fa38f427c85df25bd10a6a098067085610a42a68e3c9383029c05286428a9b501c27c848ba5be11842ef4429a82a36d4764843f1d8a10a41f39413274a3b1c03280630b5e122c82781db00164fdc3da448b831e06846f78493222510a61f39413274a3b1c0338e9700ca018c07980ed1d4a37bc13581a1011a02b438687b5085106c6173803480cf504ca0a83e700b2011c2158cc5198611840d8845b25be4d5c764843f1d8a4e949c98ec7091644f482a85190daa078c033803524223a1c2ac830d957a2a642b38ab480cf10ac6628cc300ce37bc07680a10c8619f426840678116330c6628ec9087e3b1428c86d503c617946da842b0176153405286430bde19f474e8dd300ce3264151406783c60194033820705e20c3471e89c10f021e5c3e58117002208741558ea505ab03cc16a454d815218dc90485f489170f9c0d88ec9087e3b149d28ec708564e4ca0a8db500b2011c0318cc5198611d42488493207237bc0f0848b282200d2245ccc5198648448d241b187ce1184a0a8db500b2011c6628cc309ce1534a058491091e124c24586431d8e37bc0468ec9087e3b1427c8e3d1d7a06c2a05c42b227a415437d854d07ce01640238cc519861014764843f1d8a48640f1803505d2414ca0c920c8a9b10ac23094150056505c89e90552836136c37d825f054603cc12380190a9a502aa0dc047085644f482a86fb080a082482094199b42374aa05d40b0a69505ea0a8db500c6331466184750922123c249848b0c863b1c6f79411814a469674381ab23e93af6032806304ce096c8d29410836301640328063198a330c23a84910926122c3218def03c20234a08879312be030c0d881ab04ca3af41b68e86a82b50542318ec2a82b10f476454139d9210f47615411a3fa046474380f7014a00d2a05c3e7274a501e762843f1d914ffe0ef9208a7f71a0422886570c854b7696e83f8a16b1d6485a51538e36454a9f9c2e705d2115a9f6c0eb13d54fae162914520f341e434953cd85861a429e3c443084540069c080ff20014f0e33782b4a6af196c3945337a0964c1e3178728a52322cc855526791563fd48b747f58fea11a2907c1fd03d5456e8ad846ea3f317242e28406a33f191c9334d2b81324062153c2a70ac2158c5514d27877229aa45cc6491659214e05a825f01511fd6332901908d51e6e0f78f088b6305e43d58792882303e499b42a7958e159454d4111886a0f9423d93c2820b054c90740b19a4e34ac0888ea501624f347ab40b182223a940808e57020a13b4058410588621e6c7a940b1820a10440888ea50202395c9f980f701623d4c02885071eb250443ca40b18822044475281011cae4fcc07b82a70162384c0258794816300c40588087020a1414210841102223a940808e5701ee124c9ad8f551eb216c408c93070f390a9e15380310162021c08285050842124c9ff4105820a3d4c0888ea50162021c0188d271a564e8492e479b82223a9408580b10106021c0188d271a563d6c21f84391eae3d44292855727424862082c10508663d6a082c1051c261e6c01480b100fe032a3cdc1111d4a07040a281111d4a04247728f590ab22a9a082c1111d4a0424772809100a210440808e5700764fcc07b885301b242f43ba80690f721ec43c0878d102a076c08281788823044475281011cae349c695815f02ba3d5c9f58f408223349c695811102a6055c0ac8e571e8204347ab411b867a4d5c09b411182223d5c08d86fd1eb9046e8fc8f410822141405880870062349c695811b1ff60904784879b1eb24fb4772904d2522395c2ac82f714a51e6e0588031010e1044282811b1ff60904784803d084211d47ad81111eae01349f993a511724d6c9f68f551c263b9421e91732701046e7ad91f91e82104428280b1010e020c0888f5727e603dc6938d2b1ea610cc2878f59278e0904784904d1cae0bdc2ab84e702361e643cd921f0fea0cf41918f4f233e0a9a9f6cd271a5648429e3cf530bf23d6c79085e723f204bc7ff8a6ea3f304449f64ffb88424e5421241118822141405880870062142c2848f531eb21084250842526b6384c4298111048a4e842fa45f1811a2702088c4110a123d642858f53006202c404385050842123c7aa843b27e6013445c8ffb1dca040c72b803b217a1e940878111084a04bc07b8d271a5604dc7ff85f10da93fee20885091eb2142c7a980310162021c2828421091e3d5421d935b1c2611d445c804d025e4fcc07b81a523a61e343d18775026e00f4784824904823ffa5bec65d1ff5270606b80ae937f19742ef477b850a190a208c04d016201fc9f9815508223b940818e57007626fc7aa80e50ef642f43d288930336214c7a7937b1c2526fe2088ee50206395c0aa80b100fe03dc014940725fe1e843cf870d181a1ecc08c89c109e23d444df84631eb236fc06e80af011a384c0dd80cc938305543cf87b30f4a203ca03803b009a4fcc23a91f91c2603644e090bd16fa3d428fcd40702aa125c2498f591ea626fc7a8842d278d26fe2318dbf01ba10a62d781da8823055407b819125fe1e9440784111c2610a47aa89bf00c64fec23a849709263d647a9840f001e47e29fdc0b100fe00a406753c7892e4f1c7ac49bf8852) (q (ReplayFast.packedGroup 6 0x2e2a582cb0515fa162457b54f39f723eac2778e74a9e319441c49140a9df139c1864af393822bcaa76c59f0e9d53ae1bd8a54a9d30e1c52a54c9a9920dda1b3c3670c85268626389a0a9cf1aec44451bb80f6011c020807526aa46eaa72c657098e520aa71c4c708a211b2a70c69f08d9537e2dd8f78961b0b141618b0ca9bb071c3a281c8a9b716849b854d99382525aa6bc37d14455356a478470a9a712ec7b15473858651caa68c2c30cde1a4aa67c047008a178aa1ac651228a0af41289435114553361c38a5e910f4ddc256461186fe1c3c1d082e30dde1844443871ea997402c35d54c984ba0e7235dc61f0d760d4aa63c37706e60b941ce54c586621c22a61c3a9146553062e883faa97f10f43ba54bd8bfa1bb42f442b7809e012c15b54bb8d8e1c22a5cd0cb228952de33d8624a0af415c19e54b580ae01642fd54b38c820a82a58c087044949de1d48baa8597038c165488184322202853d145214e49daa57c0c3295b25dc0ed54ab81f6045a96dc0fb02b64b6aa54c82b10160fea93bc38924ed529e21e87baa94b413409550118e2a0b8c87a86ef2021528e1d1825506ad52868fa8276a93f02640c5549d880e11aaa4dc029024d526607293dea92f48440c554358f7e09da42dc85b0d1d41a61bd94348bd70acc83485eaa92b1f7415982110be935fe12a82c31afe0d4aa21c2e72885524e34186f70be952463ba9252a887096ca21548f8c5a1904152548d808a010414e548b8f6e076aa44c4af089a1892a43c37d14553b1e0168ec6a90b068470a548388a211ba763c03103192bce908818c95cb2bcc1be8ae49d6f2eec1618b449c470f6c6f7ce231d8e06846f74e23833a06647114e1f9c3e3adc0d08deca90305ac8ff547f84ba0b941c68374a2a30e348a8547d834237aaa3dc45f08ce190aa3ccf8b07ba3d0aa3bc6270c6a11a2a3ac449080d4c1e9838374a8e719bc34850898de617d25bac02d21112cee034882f09852c465ba8b1116751e6e1c2879aa8e303c4695546f8bfa3142a36c4b508d5216642c887896eb0b1415e8b74814f029c04c846ea8d748440c2546980aa014c0e74b1185862c42a33d0490efe14e2a32c64b04ed518e86a85eca8c30eb496149a188a2195c4d0937708dd517e1d9858d21555176842945b90e221e2a2cc37d1439515e17294570206401c8ee8318a8af0b949358209010609240938318a8ab029c0c2545384aa0b8c10c945186560acc881c7dd0fd9368633e86a5220636828a5c25b2295513e0b38148a89b04040a4516fa50e05340b28318a2770b8c0b984d9202245ba35cc8a71136402c7f486d70c9a44ec1ab86b90c3641ba9e6c66f2799512e3328470a89300d4a23c059284951161f79424a88707ec0f554418cb250fe12e829ea87b50b492c543b8cd60e14162936aa8730e1415e943784a23cd2a1ac33307423e2aa19c37f04aa229c86590c8a8630dfc38f889b20160e9c37490c90c364502a0dc89b0c36506a882d10510cd50be2c6817321561cd430d86190d6e2002860c2c3218150b6015802f0309508e1c58251057e3e74a0ecf350faa22928a0d14120dd463659690cb23194e9e2fe88fa8b87170c9d351b18b8e46c2804c59d2011434638d90d09c0f1b4c70348738e2221caa02c63d28454b7621b92dca79705549e5454382be150a9cfc42d273d046e0ab811aa73705ac9cd532380e24c8a90dc5c72435413e0ad904ea1f7016487d47698cf21da282ec6e920b94fae1bd941ca7c719249f553cd8c924f32800c1a520014db61be936ca7bf03fc9ef4599812216629dcc0dd2771492e2d793e2a3cb0554a0251c980ee47228c0c15524951886080918086a318841a846178c2e479244fc66f113d509e1719426a84b1a0ca1252c38cd64b0a6dac15d1b6909ee0ae827aa707036c9c1538581b64e129bec43926f94e5e2209396a6cb05649b25335845a4cd2985c163261535661988d58a857056c08c51f581ae47d292bc23324ad50560779414a82705a4a095351892e4d4299bc38f266d214e22a8852a73b09249ce53c182ca4f02903c16d240d470e11691c28fc305ac3f051fb888647ea8e0c2472381224e0a9889291231be444854298486089243bc3eb10ed21be021886e90c3092c4304a338d5628ca9bbc09726ed325e0258c96a5bf110496f529d81d24c423b9c6f70ee544f6220913c83ef18ac0fb505588824152820c045208141761dc929d20b9509e12983b906a5509637b85f290e7170c4399096a8474844053818ca8430dec161941c9c3f06640ce8e1ea83f0e1c16190fd244d06c617481b09827057c609541d874635fc9b750b58de242d2a0dd00b06a550661c9872497ff2c9c5ff4bf9854e2fe2a0bc60d0c2a478a0c4c24b03115056123828b05b5504e293814aa8234964110540b82d648b2a03c9bf080d4fde406886aa727110c2478426a6a307048615209810e021411091fd805e052a8e6d0050411469611985d103ba07ca889c0eb019e4d448864ec981da125c762c1bb22253b0631684ae9d7f03ec0af91cc9d7b19643524009807e202c3ba800907f13a760778d2a9d0f03ac8934db585ee0472033c0671d7e10e476444298ab210a2662c1931ba9122e3138637053d0c36153830c80cf019c76084331d9110a62d78ab480cf10ac03394130852139c245454d82da) (ReplayFast.packedGroup 6 0x172c14495d3848e0822ae8c00b2855573e07e8398ab9b11d4068534182124d02ae5c44b09a1572631786370d45438e22590e2a99315845644371a9920dc2760c6271d81571e2dd85b91fb5571615e82c512a5570e2a58702ab830c441a14fd59c5e12147ea4fd79fbe3f5c23e8e32ab7f1a1c22884b2a17f1a0402c805308a242faadec44521ce14940188420a1a7094486950f38dd20eb487954af80aa016429c54678d8e519a9f8c08d295d21a61ee83d71f4d218e02c93f08edb19ec17183a10dde0864831886310d23fd43b687ef1dc241ae8359066ab770fcc8178468a20711441ff951a8573431488182b8a6cf059c9b355af8cea56ba8c7c3bd0fff19e43fb461b8b0a13643ff918f06b622ac30d8738ab73110c21255b78dce164c39c55298d661c7a831c6eb20c5211637287388df71bb442245fb8b8e1bec20f86852a521b542fd925d25c516562ca84b2ab6b0e8c7b555978c965172aa5c64b2a964a22a65c7150e3e228c44d94cb2b2d21262e0864d1092229aad9c8a5114d566612a9598a8631b5ca1851e1874e1fde3fb95b30d664782ad9d06f0d5a1fda961c3b9258556c6324871ea3af0e9c8eb55af876a3b8410c90f105650986175826106ed54ae76581991c4921067f4884109b21614a9590fea0c719cc831541f8e42177a88ac3a9283d08161c6947f05ca081488a8ffd2901549604c8034a83719e41d887388d6f1af435b86b106fe505e1d394172a4a506c38f5547aa8e2a22ad6c04500860c6a979c4c925e52cc65f08b3095bf0c5ca05831c937f0b1456f45f58dee1a0c4df85f4a197432caa4501d84ba0e3480e55ab809e348285bc67f216d56a633294d4ab4f078413242d78cde528c02582d6ab4b190423455a39ee6174478754f1875a53c2ad0c41b0951567e3328468a55b4ab4457559d876242aaacdc3ad10fd462e1d8918a8fbf1f7c855559987760d5a8ebd0ab0e6a186c8eb559784aa52da419c8330a291ae61d386b8ab2b19ac85542d784aa0dfc16188a705ae0ad2347c5fd0d1d528e161866f0e1e191c2e0837f0746095445388a3113622943ee885d0c4a402c4049067238a5344a3994a307c208cc06d84790c06474c0b09172a0271684809559389765342ac8c41d0be517b6028804f0bd9563e33b85890e615636451885d2799177633f86f10bb9562e3aa90a4ab131a1c2545587888a1092ac2c6f50e11177632993d70e06177435090dba1b61c12ac1c54b0b4956068d181049db738cc0cc8edaaaff1684abec6f10eaa404aabdc5a1204155e62be88758dce21d2abbc5a1216955d616f86e1111155ce161825128c94a6e374929aaae30de494f556f89b6152c29a556d8666507aab5c7550e95079612181e5044155a637887528913208c2444d21845a3482920c7a30f964902ab3c28f1d3955960a681470dea4972ab1c449008e014c0758188aac33e0c73284ef1ee5557e1c892229f370f5c7cd555d81de0b6aa66d4cd1729556e22884c708d149b65be840524d9556608a8500800720dc0018776aaaf0df4516555581f21e52a5cd4b921e9530626c8610a223417c96985f4877f0efc8885487887253022ccc37f290d06ae0d58598a39301bc8e455278dce549a2f6c6e50bd953b637c94eca9c7195ca71539d83c64e72a89c6570d4549f60ad8794909753dc07581ce908b0b8ca898ee08c3f095493e4359908a212c44590d70c3e0d62aa9c4b508dd4b2e12d92ca8e9f0f243a749bfa7fe26faaa8c1e50451553e34186f727fe17d2aa6c65b299d552e3b783528d1f19a4347553f812254fa8f8c0f923e1552612a8352aa8f0dfc56e55298df654a2aa2c37b149d550e12d8220aa830dec52e518f9fea42348c7553f834a47baa9ec4bb0d2554ee335868e906f056441b432f809e0134197552f89f613f4200952ea31f463c2af5539a02e21aaa9bc63508e154d638a867904aa1892a99c71504a6192c312553187960732a97c123011154b61fa8500a833198ca0c542f887e1dd2888d1111fee50ba3ffd0d711661ffc3b584d90b0a1ce4a95c6190abd3a3609a8e8caa53107c29c55278cee163c39c428d84fa0a343215175857e45d2a92d4172281548e085814ea377195c023804129c646ea8e5c2e32395547e313951eaa4306ec8d6551fa46a11c422384d0aa3b092c821551b88360fcaa8cc66b0cee2fc2a8bc05500a6071a8d5d1ab11415456129905caa2708643fd87eb0655518e92e814e9067518c419551182ce052a8e5c2530706472c8658352aa1f19ac87f550d9382062a8f1c3bd0cf209548f154b7889e52daa85c74d0e9e1a1c2d2427583da09d2a84c637054517b633885ec91c70e0c129865111c5472e1c191caaa0f02640c6550594fe200e1bf8ac68b2f200c2cb55038df21b52a80d36d0f9d1d5e32a87570e4553c633b94f0a9ff0c2436a517d84a20af48be54fd8cf253c2a26c16528992d061d683b1168153ee1d88be890e719c443954f99d4e066470a54e7a9ce288aa7ad4f516f20e1c5e854e9a9d22b1aa73c389158d4a2e34084c70d49185e388861697eb1c547fa94e697d319e48374887898e221ca724b058cd619248a046bf870a226230bc6170d7e222c86b88ad2515185e30f86168b2b02ec15c458b960a162c2ca858d17d1162e614858b17e953de0e781cb013e033aa7ac37f06f6))))) (q (q (q (ReplayFast.packedGroup 6 0x111c22091cf0b7a27664ec8d80967b11d482a460b8b8a172410a91f9136627dc59989c7177a171c6288c4d0c16011c4ac86310d9e18ec31484fd02d63e8c5a386a508c6131c26782a10846022459e833f172a07bc42f8cef0bce33ea5a3c69f1635271e0238449138d2cce629875d28de367a4e3c6310c7218a459995e50d4926ce31886291366271c5a387010d412d1e10a89b30892576c4ac86c30da21b242e3875d1b3e152c87d82cb2bba313a4e3c215136611244e380472c262cce3188629099e062438086a293673e8c4e382150c62171431485c70eba26cc220905525be131c3528b1b849618e4367862908de13f4077904293cf279c21f843d1b19279e8e88d96936726cc4f34b17886610c46cb49d78c7218a423749b38eba182c10a8959239e26cc21889d713b21a7c231816300a243bc58d85e718ea340c58b8d3a963733bc6848c61162f038c1358d8a93af10c4028868912b2182c87781630b7a03944eb8c7893b336442f38d16936726cc3058cfb0eba085419886310d9e18ec2e2862913b2092c19f86a51a62118c27e82a118da04541358b33162e2c6c36b838705be46acaf449d989ce1d744e386cf13b22d1c26790ec968f1a2444b8d8093b3100410a49c793b2158c4e342cb8596367a305c6c30da208545a384490d92171caed854b21f6182c4ac8d9f1a3e36242f38ad6968f3e8c305c2490e02172c2e28209262a03f436784fd13650856305821513df0c3c9724215842a579a27fc439087e35da10ac60b042a13fc4c5c16b2b81085610a89592bda262c4ca85e713cf171c56b498b8c6218a45b6824b0d4a1a8c043860b0b8e172438084ff084a0c4497092f492b3171c2e592d889ff25644c586cf12b21c0427f89b3954a2b742b38ac8932b35cc2e88cfa92b3182c3148b6d0c621a8caea86a101e6092c36189950b8a3e8c0b78c4713cd182e36189b30e0608545b686890c761b442e286290eb627bc0b5931512b20d0c115824b048a40cc14f83752c162f7c6ad8cf50c161b6c2e88bb7166652e45ed495993de4c545b6875b042a1a242e385cb05e20cfc11290ef0c16579caf68add0c7618a41c48a2d054a2564b00460b9ab633d468684390ba207d4a9c860a93df2db43ad89b3042a1b3c36885c509fe27bc18e8b472c122d5c2778cf919560be4a6644ef8ba213ba5abcc4d070e2e3a277ccff09de327a5a3c5c51816300c5c383872642356a4f7cb6d0c72171431485cb13de1a7c8e0846c93df2db42e585c5049208249728341008a18c431d86290d4a0a8c078890d099a02224d9cb6d0c6218a438089b308961a824d9c16f042a2db431886290b8e172c2e487010d421a8c392824b01e608949d9801900d600d443189ef0597347c2f38d88842b367c3808d7b0d9e171c2e58d970596089410a8d1d010a26ccae0961893670b2c10a8085068601ccb0b8d971af626ccaa38b47062657d25a3cd650c761b4431490252c020a924d9cd650596085404280732c2e18ec36885c50b9608246819025145a09bcaff8c748597092c69d82cb07ba3592165c2451a3a35ec6cb85c71896175c5ab8cb4842b35ec6cb8437007e2db434485c70b96089468e804f2c2e5844133954712b23af41bc821506865704178830f196a340c0af84ef1a4226cc06a8088842b013c21b803f066217142e3815102d6059c65a8cd109de300c6038ba518162d1c10a8329059643f275ec5c70b96089468e89591d7a05acafaccb509de2a9275ecebd068525662e389589d7b18a431d932f0c6202241678ebd2bea0a7aaa3d6170d9e18ec368862909fe05acae083431aca0c4caa3890d054a1a541ba5611ac2e1b3cb0d816b2b820d0c27d8d652a8e18ec36885c50b965842b0dc5cb0b8e089468e8d971af61b3cb0cccb509fe2d5e2778b4716ad585e6cf898b8eb62db24acc98b13de08644ac56158d8627325b6c5cb0b8a2db4124820901fa584e3ae8d9f2c1f577456d546f8b8a171ca37530d99d64c3465a55e384960b525b6cadb2bba2db2aabc70109f52db65b68d7b2aae340c36785c5154a583c3ae80fd2bc614041888a5eac1f2db494f875caaaf340c31d86d10b8a172c273960f1aca1d7407e95e32aae297c5449611a8ae0dd2b07c4e70bae32d427787011b2d175e18885d698971b3c27d4c479b3e35f42e88d0496db312c2e385cb049608942e28d9f1afa341468f85d1188e2edc10c8b6c989717146cf8d7d1a0a34fc2e88c4b05862db2b06c17f03024202b05c37916262f7ab04cd631ab613bc653507b837a0dd25a3cc0704322e92574cb4707562ba25a4c63b0da2172c2e48957168e25641d08b4920f60ddab03c019203158162e285cb2ba5580e3b388a6ac0318ec36895ff8d2a0dd4aa352eda5da32daafec209061e0a8a66dccd907be336aafdccb92bf3066463f55f799aa33641358c5cabc301e403a82d097bf171459e8b9517be0df4af08cf4abeb011431d8629054607fc0788088abe70a841cd55f18b763602af7c5c70b92149421255ed99de174468955eb89f2576aaf4c6d70c7618a48a288a706f20e1c14f8b16abcf171456855e588de03bc0c450fda1fa229aa37d46f1899578e51681ef15a1578662681ef1679577e0e09362abbb17142e38ad70bfa2b425fbc6690cda2fdaaedc44923f157663468d3eabaf1d7438255d58b8a) (ReplayFast.packedGroup 6 0x171c006831a8f9310ac21d842f180e35da3c2c015022a1b443c2831b0fe234bc1ef8d488f0b00546a492fb0f0a338407d80151a9205743e481170f321f0c08a87f119f2171c2e58d7d0d3e50a41698d1304ce470a5dec08f01be02b23e4c78519c200546a487c902ba045401d86c30d9e1b4436485c50b8e172c2e482f705ea33e46ad80450fe2082c012820d20a60a5469780871af6099c6898c6b01be013c99487810eea4ed46058d73260643da447c56714a91e1600a8d4902ba04543c280e301ba03646978c6b19161fc4020956700a63b249a08cf31af2331c5ef819d23e11e1600a8d4902ba00ec2e385cb07b60f7c6be8d5b1a5e1a7caea9567285233e46358d1305ee077416982670f0a56aa3e4c23f1af506be13382d2802b00543868bb7180634bc0718c3902b606bc80b8c0d07ae0f746b68d5b06c21f24695900f04ce03f467c839905e2223c00881168f9306bc6018d2f07ba356c1eb8d6d06c2038c0ad8015181a1c3431d862918d61f24056920500160bc45de82a10729313611e93b4987303c40768c6b19161f2404680ac980706bc00a8c0d0b8a172c6018c6b008202648e0956719f2356c17c815b022e03dc07c908100aa331a601cbb7002a1c3406e8c031916023461c80ac9807300c0d78015181a014c04f815b022e03dc07c9081198e30fe03b81b3028d300e06e80150e1a3134056800b18060bc49728cf91af608e461f8d7709fe057c6944c4d976e30e61338c38835f33840d78c6b176e0054386932b04ce1f246978c39849603cc16d869f1af906be67080fb187e0054606815b022e0bc49728cf9035e30e411c8d7a835f2edc2e385c90856018c6bd8c0b0866331c0d78d730f4a108c3c7847509264e046454c3f809e30fa61ccbb719c203ec00a8c0d02b6045c17892e519f20be46ad8c391a5e092c430869f2c2930e60ad8ce10076038c3ba878d1872322c66282ab187f25646894c398076056c07187750f6e33840208bb7022a1b3c36885cb0b92014c04b8035022638c46bc819703b616cc6bb8c038e0235f25dbc6390c5211a23e4c5c50b96099c13591dd19f11f1e07d8bb682770be408b40bd9aea17142e580e701b603846978c8b18d62f6c8e08c031ab633e41339334802b25643d0803b1a26013c61c8cc702a630fc0d78771002a03946ba4015802a344c61c8cc702a630fc01d804f0f4206bc3b880f9027603543d088190896110c6bb8d731af64d9428585e7031e02f420a95cd191500566898c39198e054c61f803b009e1e840d7877101ca35d43d08c39035e331c68987c9103204ec22584431aee35cc6bd850b24ae179c00a84128277344c61c8cc702a630fc01d804f0f4206bc3b880f90d861b4436485c7027635dc97a90fb1ae648743e393648277344c61c8cc702a630fc01d804f0f4206bc3b881150d9e05bc09d85050a02155a09dc0f902a6224c09d87c7865235b43e380e31a5d06be66385c70b9210ac98e8d7b086635cc2118425091e124c2828d79191606bc4494c399a2630e4697822f009e00ec6bd8c0b02b6038c3b84c399afa092c689804f007630e46bd8701046635dc0af877101aa03946ba8c4b8d3e0b6261fc2331af52f7e28285c70b9214242878d772b0e35ca3e3c199191603ac9bd819119c1086e02782330ee103166558b331a261b442e38331018a1fc410c8cf906360bdc52c40c582c22f7c10d80c50462013c2e285cb0f8e47048ef8c6b05e200e482b47c7809e33e498f81dd2239086e062821b008608c402786390c7617142e583250642331c6b6805502021884840818f037e06d40548c8b19c247040b087c71baa4c7c8b940c5846235f461c8cc7064a30e4663806500c610ac6bd931d086603cc34f8d7309a240bc23a84931af2322c0d780c524821e323e3c0d901ba322c63581bf012e0354065421b86621fc410d8325198e32ac67c81dd02ba4c64118804f0d862f7c61c87650f8e08746bd85e71ae630fc2228708987f171c2e484252bde14142968d771af216cca074c399af6302e21584ff0866301eaf78d728fe31b44aea831923bd086e655815d046233e40ee82f704361f1c3f8833c97bf038c5ef8d2e9807025c9684bdf87b6036406e8d5b191631ac5edc09701712ef698a92e519560bc45dbc15b022d2e96ae78394972b354c68182f31ac92e3e06c80e319092e1e6a38d591a892d260c8819318f92ba665f81011945020653a8081075202041cf8b4915d12db61d08a7496af4be46524081810229d25a3c31b07392cce2e385cb28512cbe36b94b893ef010c2e585c9013e040c01a49c786c20e62040c081148d26ce314872290bf32f466885e7199102062e385cb045202041e5885f1a2102064d985c70b9608a40408d0b06661b4431d89c706ea0de42e28ad715a2297c33a838d071e28b456e89d52c061f624e3c5c70b9608a404089b31a1634441b083db1a1926ce2e3885f84322b5a305c6ed0cea0ed4a294441810a021c1a14215996631cc8c08cce81030854040844110bd020630580fd042a256436185c50b8e217c0408087088e1124381875b05b62b5c4ec91cf0b7a30e45978c3f0bfa0b1469d485f8c1603f484789b30eb629d42e2960f145a297c42f8ad0936708548fc860b253e423c36783110e0213f2305c21512b2171c4d989f718a2310459989c70c16)) (q (ReplayFast.packedGroup 6 0x2a7a642c5c50c52171c18692bf13a520ee2b28ab88a8f07040a642238326331a08fc11f0022118c11191ff174a1a54273856d00b2015c2e285c711fe23e447291cf13b231e42fe88968447047c008846313ce4bbc601931504464c2c09692e109ce151c3bb8cea8a8f004423189e7190a337441d8547199a33fc026803d04721dd266ec7b703b606445a4925319951dde2e38ce719aa32e401e8239009a1ddc282850b1e7a338a111c62918060c4439482f1262a1b3c008846313ce4bbc02386311aea1a9412580ef19ba088c6a780552a5e4c92111c6310c52004423186a501de092c368863b06220dd439482f1262a34441118d2100a6410c200830c9a4332046418d211911088e125822299bb092c368863b06ea171c2e58ce719aa33740b18d21044a335a690c03d1a4135d6368863b18060c441ba86290e520bc498a801108c6279c2e385cb1aea339c66a8cdd02c600f419f822519ae34860278d2107120df45434d7598064c54008846325de17142e389d3190927de02a89f6990b004423189e7008e172c2e48d97190a058c02a81011a2200d404b8c94990b00442e38cd1190a4f7c2828f3c823f004402386cf010a020c037807d23f254bc27e811f2236300a6b9c43b098643942a04d6da5e235326adc193270520de62b8c7118b631b405e85b90a1631740c888369ab3038c06e8c629a93353c6a487710e1a02bc2dc8c70962f2c5c6c1843f1b0d353e0b181551999352685e87710f721c340ed80af18b6064462e4d139a264bf464a8c911902315c63e8c8d087e058c2dc823901ba351e28587769a8b01440278d149a5f058c0b08d4e9a5335741ed8d4a9a2700f401c8c5e9a23012c00885c70326076c3d987b912be474c23a90551a2242f401e8cfd270633ea688c22b044643ba684c193295a331267cc0e5267933d62e385cb0ee243bca14932699c331ec6568caf198f11f43dd4cab807600f464f4c8b8c6218e494e80cb038a12a2642cceb1b223344a4c8c799b2e4d246c34c6b99a210cc664483781fe20da629c6cf09f93146aec8d9e989f124c82a4c3f83121c1261cc3b90101302e0a991f0980f11d42bf858a98071b0c384482782a655523c4c5590a1e47ba06dc0db017618c431c85c720aa3cf423a84af098614b44138b490f112f666cf95d91b252c7658e8bd897bf49845ef85070a1233225efcd830a1e33325d2c05502122ef2566c9590e11239e8f980ac919704e43d4883f0a8915b636186cf00aa016429b40e780a6460a008cd7d11ce039c46586390c5215b43aa8acd1c1e0a9c6b984710a9600422b6cd7d11ce039c2e285c70ac61d543ac8acf15aa15b456c4011976e239c46580111956171c56188f315521a542068ce11522168424b944d1692281a566c6cf09f60a9a4fbc101210126d6a4d901891cf35f4473875b01ce232c31c86cf0c520a9c27d854b0e02168c2388d490d9e0a9c27d88cb1c1e18e431489b513ee11a434f932693ef0a3c97d49b58c6218e444348e79afa1d7407e88e705a634ba473c01119561b3c1ee83df1ab63524aab85d6909f0404aef456d8bfa35ea073cab50c7218a407388cb0ada0c342b88abd11d60044655804318d61a5467085c5156e171c55c863b0da2172c2e4884f016a00d40808121198e294c0c88a05070e356c4538ba511360ddc1e38fe9218e0202427ca210b8a2adc3c2cabd0dae0e24a1a8a3a8adb232c0088cab0c521c7407e87290b7216ec6bb8d751c1e05b42258d730f0a31ac9bb80f11916406406c80290032239c09393910456139c6a4856d02c2213c9da8d7a919735e4465842919c1232e31c86cf1af2004465586c30c62040c05e878518d61a5404c805500b225bca57818b198e12cc84f8bdf17c226d23e4c6390c5211c23c2c6390c52039e0558470818b16bc0aa81da817b014c4fb40158b8e1724adc4011802200546a48115047608dc69787f119f100463c28d75002a35240ae8011198e03e40738c6b0f92045c3cc80c50f8602f23e4c0151a9217142e582f105ee0bd467c8d5b052a0832073c011198e03e402687851aea00546a4815d0b8a172c07080c5022e0bc417b8cf9041a4c741338d8a818b013400a8d4902ba00ec3cc931d217900463c28d75002a35240ae8115007601543e480e70fe61e6407288cb1916012c3b89017159a33e417b827b022e338407b801103e22ef4635826b1a5e031419e4bbd8b9617240209524959b1e146ba80e500761f2400a8d4902ba232c645804b0ee21c34073879900aa045431885c50c52172c2e480450fe234bc56682f1022e03dc00580fb006a338404c8c6b015a099c8208d7b0d4a344c34682ab14852b3600a81150fe234bc0258d4902ba00ec2e285cb20a608346898d7b04ce2b32465c7851aea039407387990f92015400a8d4902ba00ec2e285cb119634bc6018cf9008a4d0467080fb022e0bc417a9053041a356c6898d7b04ce0a5410d8c6b0e1a2ef2601c0e70f32232c69787851aea03943e48055002a35240ae803b05ee09ec08b8ce1000e00449a087710082405c635826b03e1232e02a80151a92057408a87f119f20bdc13d811719c203dc61f934081cf1e146ba87c3119602f607380bd1a5e2ccc68948cb80761e146ba87c9002a35240ae90bd009e344c00a8d490b8a300c8298cf905ee232a601c1150da2) (q (ReplayFast.packedGroup 6 0x12cc3cb95ef020a333a2b4c2230022047c22486290c72036c23780f32bb6139c0238e0f2716151c62b8c95191a31f42199181047e08cc64393d31905151e1118011023e1124314863901b611bc07995db09ce03642a385690be247d43c084750f2e1344082869f19a515a697e8c7518da316c219882704662ccc630454781b2056c01d80db0b8e172c0cc8c5b18d633442f894290e1a086c65e42238c52004408f95eb0c72036c23780f3089231642d78cb3196e1a7c2688475092e31ec8fa81990326326c9c58c9c81b7004408f95eb08c6036c11185bb195d088e06d85bb0022118c1118cf902b6036c4b095670b9617148e0811f2bb6139c67e8c8f19ca16bc0258d8f1c1e57c46c88239045b10cc3bb422382b6036c4b0956701de0044231811f2bb6139c22495eb008e1b3c3688053012e2ccc84080f7022605a4af780891a8a57c411582230f2a10bc2198d908447076406dc9612ace0044231811f2bd6576c27380470d9e1b4406d80e519f232bc6728053012e4e3c840879d022621440b485690ab2363c290854681b72584ab3801108c6047caf58223195e32741168c7b03262cf43c8895f105e1ecc0ed80650986036c23e8cac967b064c008811f2bd6171c6ad91d3167a32b2116c5cb0b8a4704008811f2bd6088c64f8463195e2584ab38cab0892011c36786d100a6025c5999563210232846528113009e08b40b095ef195a10bca48422392c2559c077801108c6047caed84e7089257ac02386310c721b3c368822300a6025c84080f70226413c0b495ef031e033425485210299088e4b0956701de172c2e291c10022118c08f95db09ce1124023822303122ef46428c891972172c2e291c10022047caf580ef008e11240c489612ace4c142318ce50da20c6c31886390b8e05a4af78089095a090c66b8ce319d611f45c04c8981f6064c8274c8582b6004408f95db09ce11246438c7f191e320463e82372bde3234028842f0eed2ef6008811f2bb6139c0978bbc8447056c008811f2bb6139c02a805919c2088c5dec0f9209e2d24afc4223999231f465c842f0445258607785cb0b8a47040088463023e1124af580470c6218e4368831d177a3214ab1818919f2015402b8059095a33346708c89199231f465d8cc308fa0be44b04c898022047caed84e701f2041482787990f3a06643e188511902320c6449335071215ba670ccf90022047caed84e7191e332c0cc93ca999b18e43188059095a01540ad8011023e57ac368831d0b8e57c42dd8cfd1ac2323c66582f9033247c44b8840d12c1321664285bb1999337621790bc999b2ef40ad85cb0b8a4704008811f2bd633ccaed84e7023a32140ec87991956118c6a68cfd0b5e08dc6c78e0f166635146c08d91198f10cc85e4c858022118c64280e5194d3216008811f2bb6139c5de815b0b9617148e095eb19e60474606879708c6171ca148c85194f35341ed8d60990b3214008811f2bd632ac21e821b19ea494c9894c85a65a354a5dec011023e57ac0778449008e329c5de805503124d125dec011023e57ac6538c9b268a0554008811f2bd6118c65785bb01de11240239563031231ec02c8199195a10bc6704b1b8c76171431485cb19e257f49724acd81d64dea4f3cd97047233fa4ecc18f224523e63b8870d27c923960c79286907703ac762483792b235123bbc0fb0f2915b6047803927b50a961ef8c64823f0a9441d811f0b8e172c2b6807f01e603b44f382250eee27622b6c6c3159a15b415286cf002220ec22391f909fa139c08f86c30b8e1ddc63a8c6313b210fc02980bb189e1c2441b9043067e4b823bbd30f023e356415281630b8a004441d84470d9e47e427e84e7008e171c2e5803916364bd479e8b171a8a1dc46c5870d04ce02bc2f8808b011e1ddc840812102060834afb47778b8a172c03880530412344a2b6c2a5023e17142e38b33177a015402c856d11fe23e4472885f18f2142c2ff877718d92ef636780111076111c8fc84fd0d865474384477796660a940b180111076111c36791f909fa139c08f85c70072037458d92f51e7a2c5c6a287711b161c3413380af0be258140478d13017a33ac2dc8776963703740b18011008e04040b289f7028e022c0c780af0e1a1ed42dc81da93cf17142e380f3099e34ec2dc89d2920717142e384c713a523de2e285c700a2012c47b88fd191a32542fe9055098e240a4eccc5718c216e41558a3c854b1b3c008883b088e47e427e811f18e2037458d870d13b200e46cb89e7162e473c68c82a504352c6e05785f1011e324405e8ce6854b31c431d86290b8e4c2c6978311262a0a946b18cff04de289a4f3c83b023e31c44ec8b171b2e360c02880dd0072004422386cf23f213f402380571636324407680bd1666339c69a808f047a02bc6a4878125c2279ca974b1b81ba00e42e385cb0be21e0411289e78456091469793b493b300442e39055189e123c23a8c911b2a06848fa483b93ae047e0088463023e03940718cf91a66118c9bb80fd00a62ccc2e285c713ce4b7c4ec883a93cf118c361840116361c2208fc01108c64bbc36785c50b8e279c08f84fd23f24b7c0398c851b2e36446c38cb509da2a7c5de8c79081a2e942618ceb10561e5c9c74bbd89da304c9ae80f7177a33aa642c0110d9e047c27e846325de321241dcad51076) (ReplayFast.packedGroup 6 0x125c067411f831e06748f484971a71036e0718b8f1ab20394699801103b2074c57d80530082025c84080db1a5a06e40e28cd91a72156454c40db87aa4d1c69180db0bae328a06dc12f0d9e1b4408a841102260e840bf8a788023014c02080972102002c1fa86cf15d232fc08a8ba51c62336469c819700224e3c3c987ab0a02156457c817b037e2e841d08d2c8023014c020809721022ba4278800b8022002c06d8d5908c6085206dc011023e57ac2a3822301b6056c00595db09ce17142e585af054a240c115856d11ee1e043cb811d05e2082c877895904b115b6115823d047e08e458d8d22854b151c06d8011023e576c27382a50f3a31cc7078c6c854b004408f8547054a1e84314863908de036caed84e70b8e15b44b080f9020a06643cc92ff0f0614142f88f3d18d92586008811f089225846c295ef199d25867078cc92716338a481c2230b5e004408f8547054a036c0ad803b2bb6139c02884090ee210cc63a879d11ee1e043cb810519d6366c9c58c6a91ef004408f95db09ce036c314863908de088c63a879d0b5e17c43c8cceb192a3b246cd45478446036c008811f2bb6139c22484630f2257bc5d295f10a8e01449c787990b7623da3c8c01108c61e443cc8223023e16ec2d78ccb1b1e013470795f111ef036c0ad803b1b222e0466347918446036c008811f2bb6139c2dd810519950a96008811f2bb6139c06d8c0d271e088c2b48105054a118c2a38ba50b76332a2a3c2230b763392152c223023e317462d85af271631ca111c0db02b600ec0058011023e576c273854708c635643c88223054a1ed43db856918c6313463642a58022047c2a384630016356406d815b2bb6139c0ed818f11ee30342b48119020a0a9407b912318b523de06d815b0022047c2a38463001635641118791007623dc4ac930f106e1dc421987011b1123de06d815b0022047c2a38463001635640ed818f0f2200ecaed84e70b8e0a943ce854b19b63cf49bc92fd11ee08fc1ef8771086634c247bc0db0016004408f95db09ce348c6a58cc1047a10cc8c042a580160a9463147918f22002c9744791823e1c046cf45698e1a3034ae880ae8a8f002c31c862908de08543c885691b2234ec2a3823b1aa515a63c8800b0ad223dc11f823d1a4515a63c8843d0ad123de318862900161a944e580db0022047caed84e7042a1e44314863908de056c00588f70eee209c481896119b5151e2a38051085e2cf25c0c00b0b8e172c1158225261d2cf606d815b0022047caed84e70eee209c6758ba519a125865d28cbe8a8f036c008811f2bb6139c2248d871c1e57bc2a34903807610f434684c510561e5c9c348f78022047c10a86290c7211bc06d815b2bb6139c3bb882719ca2e946654791823e1c046c9811f0c521c04318800b0d4a31445624569801635b210ac00b01ca038c69940db8022047caf5800b19460f7c6528701196d002e008811f2bd6112402386390c52036c23780f3001632d41118cad042a08fc1198ca527a63282116c19923e908560058011023e57ac10a8ca502c2036c62c80dd007218a431c846f196a03cc9da878107aa17c49f28ca918f64dec64e421581b6004408f95eb0016316406e8039089218a431c846f196a03cc0239563031231ec02a804900b217c464d8cad0f020554915400b842a004408f86292bd618e406d846f0da2171c00580dd01b231d462b8c4f1666558c6368c610fe20c6c63285e718be0bdc5c4400b82b6004408f84490c5257ac31c80db08de03ccaed84e7008e002c3c08797023a041417891df045a09646688055031108b6008811f2bb6139c00587810f2e088c0ad811d05e2477c01d86290c72036c237822d0ad21a7c6c48d0504724ed22b4c6290022047c31c80db08de03cc22484d0845b0854314863901b6240c23742238022047caed85c70a963cf2005c2150c52004431c80db08de171c2b4822d001631b44819054801715a4116822302b6004408f84490c5218e406d846f2bb6139c023879d0be202bc045800500161e542b6924b0f220154af790810212338a3c8c5c718d6313c63e456d823e00442e38791189e15b46714791991a383c649456d8b8e313c7648d848ad3004408f86290c72036c23795db09ce011c63a879d0be233ac64a80531d924d042a3cd9b24963342116c05102b600ec3148011023e18e406d846f01e6576c2738449008e10cc11188270ee21e54606800b023a02bc1788c5b23be015462f81891b6a3192111c6290022047c31c80db08de03cc2248047047e08cc1118c6527a63182111d34304ce581459990ee842b004408f86292bd618e406d846f2bb6139c02385c70b5e151c0298c4f1666558c3f890ef04463b249a08d9b1b0a10cc10a42238022047c22486292bd618e406d846f0a8e2cccab187f121de171c6278d450b5e088c0ad80f3045a1a7c26884971b3633a46398d8501ba15b2116c15b0022047c06d95db09ce367c63b8ced1b12037411645478446036c008811f2bb6139c3c88e0f0ad2151c62b8c7f0f3b03749c791a327c9151e0088629023e18e406d846f089223dc111815b01e6576c273804701b2151c02a816920b6022407b822b02321e543cc87830be231d42198c6c8f2316bc11186290022047c31c80db08de03ccaed84e7089218c46498d9d18e61a7c2f884d10f02)))) (q (q (ReplayFast.packedGroup 6 0x24c636800b07ea18e4287850b18e631c424b844b26a9006e005809318da0f9405e8ec918b231cc0ce850f27ea224a00bc0dd000200446378c7501b2315c5998c61012631b42f3801b00a64d0400b401b801617142e3804500b6276a00bc00101ba004406c8c57166631846378c75012631b42f3805300161b0c367863b0da217142e38c5d002e010c0b2801b18ce0dd4541834718d206fc9e093510a6631cc8718197048e2c1c02dc5d118bd006e00080dd0022036462b8b3318c231bc63a809318da179c00585c50b8e575462f85d1003606fc0e98b068037317436186310c761b442e285c700b5005e06e800118ba004406c8c57166631846378c75012631b42f380d500161b0c318863b0da217142e3801b2baa317c2e88017035e016e6348377032a2a0c58381c10ea630e45da40178002037400880d918ae2ccc6308c5f03ba002c6378c750ba2316407d809318da179c1f2805b00c600fc2e285c70052022c02f8c69032a005c3b18b07103e1ec40e0937d082605e42c18c7280bf002c63a8c5f0ba2316436885c5037e4d448918c7318ca0c6c0cb82f715d9006e62e8b3318c231d431d86d118ce0dd402f8029003631a40df9351224631cc3f8831719e6065c4fe401b8b8e0d1c0ca8a831402179c064801b18d9017e5998c6118ea014c2e381af18d20d1c0ca88d51506280484085e7028a0054636400181ca000400585cb002217148e08cfd00be17446c8405f81ca172c00885c52382000467e8cf91666345c0298041012e420407b8bdb1ac2017c04a8d6f00c21ef43e1879901b6332c4fb813b195d036e02f80d50652493a030c1dd00c207cc13392d0812b004404a824b01ca172c2e291c1000233f467c8b331a2e07740298041012e420407b805f00c2035436786d1035e46f49bd80cb1916332c0898267031e071482181f31b1e11143de8d8d0f3e142409c4095800203940088cf917b6329a000c0111666036400080db012a32340058011192a172c2e291c11902174403180610d86320c2f38c030c121c0c435869f202e578c13391a481b703640008095191a002c0088c950b9617148e08c810ba2010406a85c70896036c63e8b331906179c4ee8189190e0c945da40db8896002c06c8001012a32341f28011192a172c2e291c11902174402080d500aa05a404482431906179c06d8813290d036e031806110aa182205cc05f00c6036a04ac00b002203640008c950b9617148e08c810ba2035400a84430036123c649805900160fd436785c50b5e02545d295ef18fe324427d855909d62fea04ac0410d861b3c2e28c7d0a6a06246438b3319060c945d740018002024e249801a8003004400095670016014c34a86cf1d922e940b88041012e420407b8b330b9617148e080d900be1b0c2e38539042a11d40498095193632cc64f8ca1195a17442f3850f1835025602f8063001613c408c87930f32205c40883fd00160fd44ca937d2bd9024e6688d030f2232d46b28d87033a143c17c91f08003025c06a8001019d006e2e385c9278d000600d80530082025c84080f700222ccc2e585c52382016c02f806300c20354005803f0d8618c42df8475092e124c05c811f1b0e334468e8ceb1a0631541f289f7035e065c0ee8cb50ea635c4040872d0e5e367c34f8175022e1e4c3cc88170f561d7c3e1840f012a024c00081f50a1a161431285d502f60d343bc4175996a172c2e291c11a060be412c88611ac9047e2e580110b8a470404b801b08ea125c24980d5023e2ccc00586c30c6218ec36885c719ae335465c8ce326fa07740d785e7103a1d4c1bb8cdf15061f3404083bd24ad047e2e580110b8a470404b80530082420407b801b08ea125c24980b9166603540ba81af023e032a0d7c1bf019505d600585c50b8e32ec42f85d10ab230aa08fc5cb002217148e0809700a6010484080f7003611d424b849301721b443618b3300be18c431d875303960ddc04089f7023e32b468a8cfb1b121a7c0ba87c30f32045c13d82f91a9621846ae4175801606bc8d2411f80a6010404b908101ee004459985cb0b8a470402d805f00c6002c1fa83e5023e3284af68d1f0d3e05d43c988171846103a0bacb330b9617148e08cef00a6010404b908101ee045c13d82f91a162184686411f80160f942e385e726fa2a0c40c811f19ee0ef41dc8b42823f002c01f85c50b8e07742e8876102ea30aa05cc6d100222ccc02d80d5001600fc31d85c50b8e346c6808ce9199e36146cd81dd249a0f942e885e726fa2c1c6158819037e1d841bb817517a9006e00d818f032206748f4849719d1006e008809700a6010484080b90b9617148e080f71666017c03180d50016033c23a84970926006c68d8d1507ca143c06dc0db0271006e36786d1025e044c07b801100be035408f92ff026e2f7c192801b049635442878d4a823f018c03087a70f421e943e287ad101e047c1118d8519f635742ac81dd02f60df41bd81f08447002c1f2840f26fa143c6cd411f801633a49e28ce281b71e94407840e8023038c5c78d5901ca34cc008811f00a6010404b908101ee017c00580db09e2328c34a8cd9044611d424b84931a7234c42d785590a1e165c09c42239ab22e3c10ac0d52621036e0718d59171e014c0728d3300160fd436780db0a021a5466c8215085234e210ac09701aa) (ReplayFast.packedGroup 6 0x191ca6884b50082011c330846c803f05d41a288c303de0b0c1d8807500f200dc16c83f72a9a19e400f872b008a011c1e58f0b1ebe04ec43c822312621ef410a42238c8e1744a39413b82ea230c33c8fe926da04ea0bac8c303de0b0c1d8807500f200dc16c83f70cf2007c3958045008e05d412c87ff044624941e5897b1e163d7c84e85d1255905d646181ef058601d403c803705b20fdc33c804502ea52348438379104e23220bac8bf00ea01e403b807b02ea0e14466417583de192c4618251058601d403c803705b20fdc33c87110082011402381751e123d4469287370ba25174226866108e11cde1fb81ef2a9a007c4b5943b042905d61fb954d119223d40f7864b11860944161807500f200dc16c83f70cf21c440208045008e1f440ba87f72b4507be03a8079006e0b641fb954d118619e43888041008a011c4ef8737133609648438973126a0e14128864f0fa207bcae295a31e1205d43fbc721089a11c239bc037118619e43fb897326de435c45989c50e6e27423fbc3f7006e230c33c87ff126a26143dec37d2a291b8e32383b10cf2430483b909687ef007c48342b79832076a0d7c2e123c500de00f88c30dc60ec40d782510cf20af43de94fb115e1f7415987f7056e434c13395e10086010401b8045008e17bc3ad83791e1e39947b98dc9113208dc06b808d02ba02bc3c087970f821dd408e83f703e91fde108886713d208644c347bd803e1ba44c386e50dd206bc13386550eb64a344c146e3835e230c15e83b10cf2007c37186e50f7a1954aa682672bc201143ad928d1e1e07bc4ed47bd8d1227a43de8867287208443e787d713a91b8e46181af0d12007ca7d88af0f7e50e43de954d11e906be0d7801f0bde24dca468659057601ac997869f0dc609744ce46e38bde230c33c801f008600740228079077a1b8c4ba831f0442261c19888670dd2514c4f446e3918609541de8679003e0b841bd936f23c61ff437186e50fba36844f445ef8caa1fda0d7c8c30cf2007c1bc92c1126e19640d7825520ba261a0d7c8c306f219e400f8041008a267412e81af054225d415d85ee904f4dac4bd47ff80ea01e41c982d929191fde3ad872480c30bcc03047918cca0104022804729a9007e46188cf003e0b0c00f86490cd60104023909d115e2174a368692827704ec48f45d580ea010402280790cca097416c82a0869b0ef43fb413ba13a248a094c6e70afa45fa00fc8e9025204ec1a687ff1276007c326807700ea01e403d85d50f21007e00f89670ac6259200fc041008a1b6c00f894711561d9c38f8379291e46ea00fc041008e538c02186e70dca007c9ac89ab0ac626a200fc01f00f610844dc87df8cfa4fa21a6c13b025223a40218045008e26c44b9893516fa19944ef864d0fbe0d34373935913751f7e4a983c313090d3636d89530cf246348a0899b06f20974997413b825204ec02280470cae178c38e80410ffe0d34a46948f29c201aa1a6c379071a0d3430a860d0c9a264c82e8980869b0d343ef825512911ffe4968563125d1fde12a87fe827704a403a8079126a0b6447489b1008a2df44ef86d70b1e254c020829d203a0de44a0899a825323a40218045025204ec4d8895316fa277c36b88e31336401c17283792b5a0af41d88826827704ec3fb82e52b5a195c38e8043008e01ac38085028fef0d34328838304a61f7e8c78041008e4404a7187f70cee250a1c5c3830fed0d361a689908277047c4d686d7128a0e2415e83b111c643f44c6833105ca56b2094c8e912c204a44a289630cf20e2c15e936b12f904a639585d5027624f44b5867907120ec409487df114d04ee2ea86db071604ec4a7914503de22843f282fd127d04ee33c80430082011ca718f9d11363fa49ac813b2b39258647480451362254c4b9825116fa0e1c7ce82bd283a277a4a3c041008e2fa4837867729c6250a499c21921e5240e023826d10ce276a474c56511d123de16f859690e312148fa4609823e277a2f6c5ed0c1121ae0a581ce90ab14942ab4827866243f240ec3ad058a3faca3048179fd642aa409c66b0d21204619988ce901f1bd42ab47cd808a011c8ae47c38422219a3dec04713c209b44f847919392158c4de4779809a209a3b0c045008e17844d6475f8b7e241a397c18b038d1cb649a8867126517be9b589868bab011402386530bc516fe03a8041008e01ec847866108d61d6c13dc27b08e1165e2e089988b1f19143268649299e277a2b6c043008e104cad6454786fe5502286c6c50a01104e3698500869b158c4c7434783aa23ba152c755061909ee22884d084b30e3c4a34223932655344ce4215930255344c341f18c9a194449841af871a251a0bac5c110e21f3c79a413b8276268c2be89a4827715fc2c789b6825325e44b3857712c9047e32e94ce81cf021c04283f907f6139c2e692bd0251036e1f28069273e207c2739201081d025607680948143033c016802b0142028c2f794b108450256221849309a1024e38b871b0731022e27a86d480c7158c53e406185ee39ca02fc0230249016e1538ab4803701042e585c901cd004636186cf002214da00bc00b07ea1744af692e7064a32ea008c44325e9000603180d50016037406c8011000231bc62b8b3318ea31840498c6d07ca179c00b8c5b0036317407f819100b6104c25892fe80b7)) (q (ReplayFast.packedGroup 6 0x6c600e81b0831300740c44981803a49a24bec01d229d25ee00e914c92f300748d84977803a40224bac01d21a125ce00e90b092d7007487b4967803a416a1f8c01d07e1259600e90de92c700747034457803a115a4b0c01d2115255e00e90a092ab00748404953803a40da01ac01d0069022600e8088929f05646a3494584322512135cdd704d63c724a6c67f07a12526367952d0015251e38c9502928b418c84195269287170436f82df1111250636786c50d96518a49fc01d0896436249ec19f20c90b5e1d182d691eb014447a456981ba15a2062c0dd018913be277800a90931c3c424461b8dce186a49dc6d328cd24de01e95aa910f1a0444349198c8e24623fbc0510fed0436af5810c8b1f1b2c2c749358c9a50c2498c72b180d24be22892f291f3054c47c492d81f64cea396c0ed0e590116222804492570364662492989c2546a492c4e12205248e0b5816d0e15247e38a913a923718d4a8f488788a2221a48cc669218124568fc903892271c4ca5b490b8c964a22483c6392809240e01f939e8ed31ba43b44901a70a16d44bb873691f303e408b401f80121e040578005001e007a47ac0e519b923be572837f07122b82474c3d51f2523663b38ff505c22cb430a835286031bd495b41fd8cbe10145be81ed03fa0c0446c955891c70e449ab48d9803a101426f90a1211602d423848d58dce505a467c6612075129e26d84a69193158447548c589b6152c27e44a780b201542a586f50a6d127e253849f0c8505260e1814891870e6c1ce8365063522fe04880d9032e1e4c606895f0f561ed48e981790aea1cda45bc52122d922660b38147029a14bc92e48839fda129c9f64827904a220a34cc47108de111c07684d08b6f19dc2bf84d9089e079628885b7090d00de32b87df10ce171c0fb90cf257600dc0f283ed0d31204628793de8fef10cc03d408b82da022c91647e1807223e23e8c19102711e6e06c8c888f2303646844761870e0e2450a475f81f24d9239bc1a103b5140e23185028e5b124c066410d89f205b422485570dfe04349cd87e109c2501a37dc4a323d1182626d86f51abd175606e93e48b7f10d421e8fd08b1f05b427a922c8adb137c0c242bf8dea570a139c64b04a20afc1394347805a00c40c5426f87be3e6a0f7c66504be02d41504175813e062a08fc1b5224901ee01e91a880f30ba418e407782b204e203ac01d187d01ae00e90da808f007402a8d0e808b149487380310849010e1919338806f195c33e84cd0d41007e01f8435225d0076461801d003e010c492803700d6011200ec045006e01ac0228689008600dc00f801d00f21f9c85a822112460f242cf85a10e5a24ac3b68928808b1d7c0ba804700ee01d41618045130a457ca1989de80eb0e8c3af837f04aa05d42c78075114e1c7c35986d92a92402c40283e1066215b43b04077803e2352021c01f00860e8c1d4897a8087047c13395e1057a1d7c1c48037003e007403c804313261b5c87e822112f601dc4cd866f2552524c3fb407780f200741108037003e1f9c3ac90b50792070c8858f268087047c12882bd0ebe0e2400e8079008601d445389df0442260409d890280eb05d444d88a5201620241a983e105ba0cc4ad6404384a21d7c1c4865102ea010c853871f0662226cad6900b05ba0d4a021c11f0ebe0e240ba86b30db21b5c6bf89ad066215b200fc01f0086242a022d5c503de24d2021c26f02ea010c0229007071a01dc03a807900f6231415e88be84df09bc1a388b684df01d403d86f1255e05d41e387e709a2010c022900700f20e34af08077118a233c46c88ef120209661d494d283e31bc4957406b8cb216fc3ac806a82eb16fc00e807904b21cdc2ea81f113e2047c4f085fd02ea27a20f8c2590df6232408f826f03e2182449a891f1252489c451885d2b2624ba304c8c90db6096437d860912a6250c33693e309762532304c11f1192182433786db0df64f8ca1189a709762722304c26f023e01d403c825905b223242df804513be57141ce879a8bab096446487910baa09bc49a87d10c1117563c888c90b7e1ffc13789370fa2047c4f0426f80ea01e412c82d90b7e175413747ffab1a489a3c8c2590df623242df895512a6250c36d866d2552247c2ea83990f211fde4cb85fd13251f3615f94368df71bec39bc01f04b227cc2df89f512ae232491388a310ba4f3400f89f30b7e255c161807500f20b6402280470eba568c08f89e48df7230c37d82c30e6d1ef670e82ab1e551cde12c89530de21cdc1cf94db075e246239bc2590de216fc4f889530df62324ae289350f9a277c326918d13364abc1a389188df7232412c85bf00ee01d403c82d90df625544f887370686261c19983a91e860f1ca10899c8e6f1bec2df891a8df723241c386fb244e2294404873710220f8239bc6f1073e536c39b894d075e245239bc1d50ac6244a37dc6f111920e1c12c89530e6e4fac37d899b075e4abc48c473784b2232419989848df743f430443f783323a9a137c3992919096600f890b0b7e1d6432b806a84473d746e4826f1e1d08561d086fa83df5714161891e82eb0884a49413b84aa56ba030c6df231101060308f9105f239b201bc90b003f0fdcaa688f5118605d412a83b10cf201d403c803705b2007ca468379219a21e4020804507ee198c150864103de) (q (ReplayFast.packedGroup 6 0x239c9ec4c8b83d6255a644d13d08420fbc280494f809a253a643c2c51449321676e81991c69320e0d081991db132060d081991c7d248616282c3124131fe1ee8fbe98fb172c31486d1239a0c6a63dc71918ef4ea40a54c7580a2331a639c4390ef131c6038820898df25243ae86f10e121554462871927a931ae0b4814a98d31c242aa854b0295319e2b18abe98cb195caad4c638afa15cc55f4765809a00ec3bc876509ce1e7c2ab85051125318644991b30209317e01f912e8d4b1c64319862b0e2e1a943ae4c5d8616022a46fc0e111bd08be62e8c5f047a08bc7974c5f98ba3c7c1198f4a98bb08c411f823b1e49316e17a82f91e21313611f94be97df3d247cf868d1f4125163738944977f46fc525837d14292e6e74481991bf92dfe0ca8193032237c25a5c1930322065c6fa4b31940e1d2c5064b2d93fa075452a4a1b9736286c1998b7e94372fbc5df8b4b042a2e6a056d581015906960d2841088fb386c23e8f7689033f5c240847b1c5517a60c78a1f0bd2289c50b8a190eda284a135c23704763c3a134c435003d088e111826904d50c3e18789cc8bb34da42ec498f8d0e166cad048bd8eb65062366c3030e0917662ec908e8bd327e48098a1a8bb32a0461c875b0eaa29c451485d915b504c65408c39189a2cb49b4813114e228a42ecd0f521ae22cc62d4131a6d22cb40f68a81131e317445688310fd622bc42e90d51aae2cb43359369189a1b3436386d10da64ebc18481ed150230e417382dd0dd20cbc62f904104121c240438083045614ec3b788bd144a288c32385d914364e540988a268bb319ac23a84bb1ba61a4c260c3dd07be3e32098c5fd0bd254ec2ec85db16624dcc26084bf0d62036c2be81310a25317e184935698bb4da459681ed15024b0c4c7c66b142e094c1be898e98b71ba45f48a4298af15dc5534b2d965a29d462b8c598eaa506262bcc4d165a29c40f68a8118720b7450b825306fa552a596cc4d0d9a1b1c36886d3275e07b4540936918ae1d545964c5795b61dbc5164c4f8e2a0954337945b29a11dbe129837d21ea1dbc4854c4d861217ba540c2e514fe2a0453c856114f92a0662b82e514fe3134543875515121d6c54282e51872298462788af10ba19ac6268a87253e43841c98a811432193c16285bb0d25315e1728c4d211e2a1a62aca830ce629ea628c3ff0069313e3748be914650ae610c8591081a0ae2626c2e514fe0b940314c3985ca30e4a618a60987f158c5344c3987420e8c5184c2b94c629ac5388a6714d229bc25d867298530e941d089fe98470c1c81943838706094c328952906a52c261628b08983715dcacd86e9128622aa2eec7590bb9269637989a498332584839465f8b8a197c321438b84a60e2a13bc7bf0fba09dc8fa82b49823094c1c1905c8fdb45ec84e4489820646ba15cc0bf0cf6431415c87ed0c46122200ec0530039301e22486ff02de411c90c855683d307a436a48cb81fe10ec4654bfb847e00ec0ae93b497c318e431884ac97bf03742738bdf086610e421e8f611ebe3d8c1f384f9274a39649258f6697bf055402680dd0072139c8c087711cb213e49dc8f5e9273058c49c4bdb880e139c3ce4bd5886a52a4261481f903e1e1a5dec109289d2ed6072819d018a1ecc3da879f0e1a4e8c9cc48d585c20dec36d88d4975f05540b18512975337e40cc8e8295db2bb489f90050d0a44f25d0c1e704490ed61da8a74972f2aa42c28ab497030b845c04b8f81d6022259ed21116792e2650382ef94fe05cc55a426583d2099401482ee97030b7c5cb4b4383c6083259ed14303152cce9238fde96631b742ec4b2d8d8e1c1258ec4bb14992c6e37a956e960f3bc477d868d1e012bee2da85b31fb52be611389530de644b42f94af58dd20caa576c6f32221050611f814095d32f8457449c3806200cc1774931926215dc2c08af492ff021c04185569297252c4bf821513852ba658e8b3118512b96172838f260d2b8678b8f8b05ee39ba4fbc2e7041127d636a84fb07ea002a423d281108d27ce3aa872693e3499c96149e98882374c268888980fa0d0a3f4c3ab05be1c4c26c813511121fa419649e58442091438249e1a12208824efc85b233d276e1c4825323c127462be85771821272e1d3906f1fee46824e4c30f040d271612d920e937b023c0bb49bb8496092414e49b9862e0b9c11049b781f24cea46cc5b902c64b72465c15911950e061c088d8936303fc0d28178935b1a2494749ab82da13e42d649a981fe14243e849a78796072a458c247062d16de3388835104a10342db46718aee22c439a8577116256542b186710dd229c2422c51d0b4519c64588577215619c496088b10aee19dc39a887f0dce2112338d2c10aee22c4338887f1771269686792bb296a1c0c035c44b00d5268e37987df08121c0c29d8510908b2ea47828b9e8ce319c4422499d84a619ac162950128c9265e1d18996933709541bf866f058652543fe88a32a92266635995b0932f0dfca654995a1e24dba4c9c6f10e0d09c601c803d058a09c24c8c2490685263e9b687cf121525162c981352136263a1e1c3c31289263e2c99014931b0784a3d41a781fe069c0bb4821855a24aa339c6eb081a19cc2c1844f09b22084243401d803a438a4c3c01d2c19218e00e88628bbb00742ee4985803a51224c1c01d27e5) (ReplayFast.packedGroup 6 0x10658682c90d1a12fc020477b866641a43bd8b13070a2c7a3bdceb31f160ca4794429985321dea5c1c62d29652c2e5868b0b0ac644220d5ccaf1a9e06ac58982f5170612ec5c541ab9eb23b940d58e128083010472887791d31355e0588d518d1a35226a7cf491dc606ac7084d4b806a255c1f94c7398e63e541e98f8c9a2f343c2dd8d169a8b352c6a28e7105ee3c626a6c1692791345e0ad904f000e345a0aec15d0f29343e6878ca69a97351417a82f31c9d35260208f1a9a8f1b6cad84c4d989a522a6a2cf131cd60be47c64c8f80a2013c0258e0a85130a241694c7387aa0f6c7d2401f80a2323a004c009032a064475340099dce066c74140059a8a333c0028c730012007c7a34d3b87ae0f7c7cc42d59ba60b5200fcd45199e34ec00f442581d6032c068802d01461094ac44d459a8a25a200fcf45003e36f2682c3fd1a0935160aa81611d461a3475c4d3b999e00140044ccf81c6333a699c03b007a00e46d34d318b7616bc7ee4ca386d61b52641cc830322065c76c4c839d1e067477e4b4b9696328c6418d2f8d1a3452696c44b04f5349604f84ae9a3f038c68f868d1f8a39dc9258ecc9a3f3f3473c924b1d9d16fe21785be8eef1ddc68f432186423e5476683251e6d0c866928eb506423a82692c32306523cb2691c4730b424a72680c62f2b4925a60aa81611d69044e08989548eef2e6c680877712d1320e6418dfe9a433b7c2ac8f229a3f3dc47ba8e6324663bba68acd150322065c7694d1ba5a640c48294d199c3e0f7c6594ced99da3e341ee8f46937f0b0c4df4d1781ca076c3db87b90eea23d42df4d159df206747454cf9809a33e2656c0e31959344e74181971d59344665f83df07ae51e2687c3df07ae39a2684ce5507b6395a65dc15b197533866708cc703423ab2652ccb9195e329467bc0fb209d33ae38c873f19a30d7436a40c5833a03121fec23d046a08ec6868f14800b31cc02680051b623aac75783fd1d5131ce6848c7280130584668803f001244bc3db8781001e33ac0578dc499d7058400f8db719d633da668cdc30fc23ba23c1c4e700761e0c6d88eaf1d5215a421c80090ee21e04928478389ce1de46818c8919a203e408287791a06123c66387830b5e413a681cd031ee210b47ba4d03887210cc7b64b7f896a34245bf87791a0636c2682cd0d1a09340e3bc801f1d51340625a8d031a012d0e5a1820d0b961b52686c22b240608ba684c435087a3dc2682c237047e3c3210dc0e5087a086c3bc8c0d271e3a0a681c0e51d4603e42dd924b209e2fbc0cd87451e85340672a868d1cd933b61ed83df1ea932ae1ef83db1eb525a6346843d047e39143bc8e928eef08dc0b080e50d1a10f46558e391d0616ec17b89690eed32ae11b877919da08dc0b08779243e32ac90b42fb807a174421c82fa99fb03cc38c84d108b648fa67cc051009e3a7a67bc16119eb03949fc4be797ce17f41c38c3a97cf0e1c61b424380ae090c04447898f1233d45f382f307aa39ba3c4ccbb01ca1e2467ace6707a639a2678ccf11d2a0be47594ce399c639b411c8e4699c708dc11f8e50845b10f425c8de51c8208b46d64c9d993a10f40208e50993b32ec0728c9d19c638dc1798e3c99c72f9c179921f1bc21ee46714c9d993a377c7368e470b76076c025807b0f711e265f3878907b638f23c4d21f0fe61e241ed8e5297cf0f6c7244335866a12fc21e84b919ea0bdc6e88eb917ce388267acdb91c0a3a645f3c19927e10cd65f3805d066a33d475c82391d2933d6082879919ea388403d8e0299eb30343da8ce383324fe219ac237047e0cd474c8ce31c092f9e01d877919ea0bdc6f68db30be2012c5f34cf58ef200ec6d78de9009615a43b84cf185ea0bdc74b4cef9c46387a676ce43032238e2675c1911b6133a670d81991d6133960c88eb099c7066420843f787ee33866f58cc703361d1470a4b338b6a16f47c0493d927a38a40cc8ed095f72bec599460582ce0afc0a543fda7ce007c3c0860510160ff266fc03b2635337604f81b90319328e651874519652e6e72f8f7d1ede3d1c5cd8eaa971f014c5c74cdb8baa37225bfce5f1cc636a472a8b7f1cb5086e01d843d0ef2086c74d4c739efa10e47b74b9b847e31ca5bfc161047e10e400f4b0196fe2e6c0cf819b1bcd2bbe194841095c72b8c5818af116022cbc5774cd98eba1bc4a6d4789864a0cf20d4c1a90f11335e3808c6e99ab091c125831e99a70cfc3844cd189263222667c0dd01ca3712666c0dd01ca03646d14ccb9e8e0f547b14cc9a43211c2663c199033a38623c1c7990f06371c2f88e18998b218cadf84d099873d2c1ea8f68997f3a8c1ea8ea68033006426894db031932f671781991dad32066408ddb033a378a65dc16102aa38ea65cc5bb0b5e3dea65bc05301d20222659cb4b175132be7218e5f1bba06ac7304cad81b2039470b4cab8b76397a654c5b929bd0fde0cf83f690e339846d48ddd10e23972653ce5507aa3962652ce431dd63a0c07293ca99472dfc5d4491f8dde247a3a7c74f193e1692650c5bb1efd1e6e7bf85bb1c3639943cd8ef096170b141618b0a8c7b18ac31e846e993f1a1cabd9194993b38ec0cc8dde99370aec1ee8ff097433bec0c88ed6801b2e84006831c992b1c640a5873f24b9324e07a8088992339f47ee924b1da9323e0258df291cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0427c886a85831a2433285550aa6134403687191292082c160845b24320ffc8398d4f0c850b06344866509a2035403692430a0211c426f8b8312c207ec1cc8d0d23fa0a5e65d86ab05861e0c65340d383d6034c14b84f9176e1c6437e8776852f034c08781eb0dfa130414b8da712921d0438c85a50d2a1d0491280b50cca02dc8398d771b390a5e0f5810f0e8a034c26085550826140426f85a5029645546ae8d2329b90a4e05a80b70fe9034e2aa86fd0e32034c27c829281a7043c3a0874503d61d542aa87010aa6139c38c89491912034c14382951ab6104c18d85a50732063c63b834506ee4f3c7268cad052e345c51985bb05822fda14bcb9b05070b0c51940d39292043c3a081eb0eaa1bf438c846b09e60dcc141829729fe190c01280d286430c6c190410f83d6155437e85530e321a2408784f910d61a2a46ec315054121ae92186651b461cba345c1eb0e021a2c99386fd0e3207ac087868b0eef13e46c492252b3d1cbe14e8d8d1b111a2e2aa810f09f21bf438c8293976e3172087c1eb0dfa154c38c868912920a4c087820b9ba61344921806d0cca0a746bf82a308e2078490c83ff04160ba44c0410f8e0207ac2a985551292043c64a829309821d0c37e87190d160c6418f84130d2b0a14a3d468b816e199405a929d0e86252438c868b050a0094321947b0112114c28081f909be00d2345c6650e86252438c922508d241cc90c83c90e322cf4a6e44c19afe354214dc6891922274c2608cb8852715544a4810f192a1d0c2a98c8903d61d5437e870109ce1c64149829b050e0a5494e8d5b2442104c18d89c107321aac65d8cad05861dda149c10f0e8625243aa86fd0aa61c64344829305060a5c321868b29fe07ec26f84f308d6134403689608d1725241bc87430e320e64012909f01a611ac25a8b2d12b619246a388a30d562174a684293821e154c0f587010d120a4c18d82e905ce104c1b984d100da07bc628437397063542149cb8312921d0c3aa90730731043e34485532ad207ac1498d7d253a3224a1287550aaa1c0429d810f06320ba40a581cf1b022c046158a8114120dcc507410f8d12154cab481eb052635f4921929d091618d43138c89284a25243aa85550dfa1c6463d81cf004a2524344853b08d248640f180b507fe00d408782ed160230ac5048a0f14020dcea1989fa85270a4c14a95690c6a189c4a486fd0e320dcca7f84f308e10dce31a862712921c6434492351ba648346644293aad2189c31b81eb05424a741bc8553191250942aa870109ce0a4c1c6831b05d2052c2099215039e118c5808d751872347a149d5690c4e18dc0f582a1253a25243aa85550dfa1c641cc82930a021b5490a82eb05da052c58081cb117602d46284293aad2189c31b81eb05424a742aa86d309be0ddc04c886b0ad907ae37e87010e3207ac3a2837311ba0a4c5c38d88852707ac1b988dd0aaa1a2434580ef05264c8c94e87410e8a1c042d2872f0da21a5418b8da08e5f1bf438c9117209a026c63d91510e5d1a2e1b984f90d12154c34548dd89f21a242a98c99051e11aa427d38b109e259a39dd03506410dce0f587410d12154c64c87550aaa1bf438c89490e760dcc123828d282a4c8c235921907d2483422a81b086e71d043448c990e320dcc4a480ef05020a4c04d82432646190c22f84131916140239dc9490aa63264148827f051e190c991846b01a748641f4896508aa034a190c371073107ae2aa855319d607ac27a84f9064213e43448c99282a11aa190d3bd06421a2464c87010e7603bc140829311ba1b4431c831725ee1fd246ec6fd0e861c6488b808b209a026c321915305ce062c4b08d3b143623cc25d88dc9437345445d473b8d121a2e64c846a86431a2464c94772ad107ae2aa894906421d0c2a98ceb0eaa1bf438c873b01de0a2c14082930136090c321845f082614040f5868b12ad1cee2a989490d12326438c8373048e0a3422a846b08a6486490681b10d1723ac212c8f30ac624221b9d48f1aa10c863449569245218d431b86270aa63224a12894919d61d542aa87011b4e212c212923501de0a2c12184690e762c041b983211a620c7c3458b2d12b616ec5f386db14362b9c57e899715e10c8618f8d4506422baa6d3c9490aaa31ea675c5550dfa1c64148828f19d613e46d1cc5d0c7211c262ecc5d222d33ae4a48da30e860a4437e8555192a369c14789490d1248a423584f319d60f226d4d21106c254326d3c9490e320f1c88994d90391368e14786892ad248a491a4da1824a4b840148d9d819e53726cad493084200cc1104d9385020a4c3214d91864230aa655ccab1f220f747a54d8d8c5218ec1514d8982da4134905808a9b0b0f1c0c24d838132040c0c54d81839e45440c34d319a62281a39dc71901320a04a3d873b0e864844a7b81849aff18b48b84d7d8c4e54226bdc547150535e61e381ce9aef1c64a6c4d7593f62804505813b13fd35c622284269adf0a0c8b04d6da43211aa6b0c1691929357e0b691169a771d0c38c94dd019e097c8864cc39a76330a6aec0992719356e143947a9ab30f7c1eb8f949aa319942374d4f84be034e0d883988147028c06949c18e32271c3a18361063653fc4e0938c995f0f7c1ea8f6697ef32fc9e58d0e963f19ac5fb4b139aa212fe7848f4105ee395a164d3bb1d49) (ReplayFast.packedGroup 6 0x1a242df8dd3003a083c0e48b2d19de26fc25f45bfa1c211ac2df8cec8ef7438434495690ef60c6446e887180fe246a3bdc6892ad21dcc87086350c4e14ec48d869900fe07342ed8c2b22da089c3bd483b852e08b43aa870100321a248b282d30e760e7c1e3916d0d56116c39790c319dd1cee8909568852f08b487087550dfa1c042a984e700321c64344839b073a0c841ae83c705a60c6c8b690411976524c1178d7119f20a5c921937708cf2d2c34482d3073e1cac6568ca512b627e464383df0dae429a14bcd710d120b4c17884e71382572c861806d01aa25ac27986ab0586340c6598cdf10e108b63aa86fd0e02154c00c87190e8a1d0448e8297045a34ac036873b1aba252428084671aed1cee04c92cd129232249088334845b006438086fd0eaa1d143a0891d052e4384344822d063223746e98c730032438438086fd0eaa1d143a0891d052e08b418c88dd19aa4594369873a845b154c14b822d27161c64344853b10764384644942518e6374c2ed8227122d20ee96689491912484463995cb00da0cd40c085a4866b25846288d4a845b4e2c870822d1076411448784b5199a32ec273833519391e263688b3c845b12d48708719045a11ac2dfc4f3122108b625a8ccf271632ec87084e7259a0834116837316fe1a34661422d896a333c65d84e70e320fd489e83ff00165094908890f045a014c04f8034845b0cd4114822d19c61e2214bd38b21c2154c27387190d1214ec1ce88c305e24104a4982d31ae20a5c695924300fe035410485cb131a364467c822f197616fc66f8d0e852f43844619041045e0e6c1b2938b0aa61c6434489c12b96374c06a82090b96486414b49c1929235b24c0c31905d231a248ec9490e32006438086fd0eaa1d14190891d0aaa1d142d287190d1231ccae580ed24be537248ec5a50dfa006448e937729ba155438c894924bd1cee87086fd0e02154c00c871912220c7c18c90410da21ceca498426923b1c6400c87010dfa1d543a28321096a154c344894908d648c464484f32432531c169873a922f1dec615473ba84a12d487085550dfa1c0400c87190d1214ec6678911063e23745408c7b185607b4820822b197633e43b7873a92232d0c5df8b13121f2c7452a48dd93ee0c7a45ac3610735220e34482d319d90c861cd83210c76531a190c39b073a0b9413094c722a64864190862f12fa4014638486b8e3248446c294d882271b44367811290b733cc59647ff83620c623cac4bf05f20bd478347839b7e0f6c6de473b9b9a1cec655477782da47fa39dc43d1b15007e026801e8e5f320c697860287d711241f594068d2b44dc6ca94248d17280c5038567141d180e689819d03223bb2300cd2d08d50ff6148910686e734141fe8f0704723d2a00cc01905490b5e81e94d883d70b5c4fd41d98daa35bc0f781b081a7022c1858d5e817b34241ef83dd1ccd019e79e850c8033019c00c80d30d0e139c38c86890aa61c0437e85550eaa55a40ec84f9277a40c405a8451052607ac2e585c70da218ec0058001002a56fc65b801b017a08ac090837306ea4c9ca0a85db172a34a44e981d712050dce1478295045209320f5c66508a213e42aa91170116413484982e72a1a0f240e480530926352a0ecc01901a61a1c3aa85550e02154c03387190d12252405a84510cca02dc8498643050e0a14140825b03b213cc4ab829300e2014c66241d9863e438428083ff08c6262402980350bb635146ab85bb29e9019e069837312920064069868709ce099c38c86890aa61c0437e85550eaa55a464a8cbb08a219946a884c9212643842388643096a0fd41ff921904be096c0f58067051a090c16c831f272a3fec67c8071045600d407b85db03b24dfc6bd86470dbe19a42fe89de83b3352434489d3098207646c587951b55176e5248a57145e292ca198a5c80cf114438c86870cca190c12d825f08e2424c6a88267053a019c02c8f3d03624b3a033c1ed08a211c41fa84b5197656fca128053003a06c401a822b048233e4033937f1af6191c33485fd10b6176a033c0b101c6180403384c11f76492c739460181c6362c1ef8dca8983180c3008aca83d71a1c38c839903620f24029805903d5116e50789fd2ada27fa16bca0f141627f450485fd0ffd07ae25981c90c5a36a200cc0d30b421cf43a286870e321a2438085550eaa43840f580b508a2199405b82d709ea13e4a2695bb0526125c24794250032116c1408b872441116e260829f0c76097488b808b030e116c0d844c1a64e362200cc5550aa61c64147829518ba172c36882290e760934090838d0112006422dc8d71602244448b891d2866243a16bc689129231bc8498473030e0b5a1bbce0f17c107ae06981eb06e713e4160c451289507ae0f590e10eaa1c0406985a10e7a1d1434387190d12252463784510cca424c14688831aee34cc58082c083d743843aa870101a6168439e87450d0e1c6434481eb0e5e363463784c1092e19948498d7705af2c0445a82c193f6283c50482d7140107ae3aa85550e02034c2d0873d0e8a1a1c38c868906f207ac4a48c6f08a219948498d5108e235bc6bb8399092e123c90c83ff03de2c04a1281b11aea0b0c48741eb98ba18a4368863b11ba1cea087ca05140e158c50740d3a1c2043c3a0874503d61d542aa86fd0e02154c38c868901a6)) (q (ReplayFast.packedGroup 6 0x61422b8d24814b0a943aa80190d120b4c05e8041000a029434383c92ad1029600c80a50d121c040028c6f017a010412080ed0926032ca12802b0452099435582c30c05099635589f9140a27fc5058219058a3482120c041017a1a1c3449569003202949bb8701000a31bc1cf86fd0e321aac4e082e50e5e116a052c6890e0200146378041003202941cd8cef021d02964a480bd0d0e0104ab485530dfa1c0400c8719014a56fc02c824112f6140436a8f3d08c20da481d4241873a0d7413240a58d121c040028c6f00822d2c0874041854a1d5400280a526f202f402084970e8a006434482d3030e0d14087828307ed01063aa871900321cf4052868904820b4c0204241aa4225249084041817a15542a980a5000a061c9bc873d0e0225bca168b7509ce1d1434380190e320ddc908818508ae026425680f510c63fec11582411186401c6398067165a01041fb40a5814a0a92112c451215d029600c80050d121c6439e87450e021d541908c6f014a1a24169800903aa2c32052c68905a6019e4fc89ff141e0e2416282c8800b0a940028171017a168434380190e32019c25a844b044a05b427a8103206a1bf4abe9569213e0e7c0dc818b0056008445480a512f2486c32282dd1502187c1ad87fd21ae217445294d124e24a5452242258eaa02f44a4806708961a1c2d0800500321c643448cd90e021cfc45a81b9078e4844169818b1152524c9ff831f21c2176c585829680cf006405e822500ce13e42354067800a02f422885a10d0e12a425781b90ee6019c3a94005800a02f400c82258b424ddc14d80f104490a6e9bb898884cb1c6418d954f21f5001600282a4843f11ac9188451089224541f384a883571144330846e800b00142aa86fd017a168438c81ab135613d49de81c900a6124c24680c907e61f2404581b1222d06ae0028019017a1684abe86870dfa427c1cd868905a655a4380855509ce1c644a48c950392124c064942521c206ac2098319177e087c64382c5144e17f4655421f8f06395c3ce8ee48357014c1ff921908c206c41329374800b00144d5846a800b006434480bd0b421bf4169957d0d0e427c1cd95690e0215542a98949192a072402980c701920224002942529261074120821f063e26145df80b1161a16ec67640058aa602f42d086872ad215544a48c950392014c063808904560064abe86fd213e0e6c34482d30e02139c38c81ab110600142dd8b0c83570e6c34482d31e7a48642548983177e33b42dd8b0d0355089669590190052089214bc7951a1109e623595db08924844117818a8477576c5db422f88d600b422a915a845b356466540a988aa02a205ec0bd0549089663581c8841f3d640ce8ea483573d646df8f531d4a143c5da40bd89ce006438c86890aa61c0437e85550eaa438405e84f90356490c9bb8bb718ba36240458d5f209a0b9c1728c7b044a08b403f8d2b29ba2a0439d895b1a2a083a116c2e526ee1a24b03955d00da035405981b103160f8ca6e8b4b11de119c7d98f8d1d863c647d48f5512d208ec026803d087244ba112c55326ee1554112807f1a565374ac14225ac0e01b405989611a961a5421341ab817a13e487087550aaa1bf438080190e321a2429d846b05aa572c6e9801d00da1f2462e808b1abe413416e82e712c211c431381ab18f605c41129569073e088434a8c2b150216641aa8fff21ae4424ad98c86844b006405e868909f211ac6e985550f921c6437e8d5f18f6022c62e8d8905aa1c043a289b9045e30e46e68cc31a2251e41ef8bde835713e438c86fd0f92022c6af855518ba43843aa870103564ef40e48a8112b633bc107c9f914122cbc4ff41ab8e8a16940e38101109e31ea05ed0e10eaa1bf438080190d1208b40d58279017a34ac03f8225003206ac05e8d2b00fe3a7404c93770d121c0437e8755045a09e48708719041e0a5c14d818b264e484214dcd4d1af10a5e0c2885b2421089646e8318817b00642a987010dfa15543aa90e1045a06ac3448279052e0a6c6e9801d2b960354344818705a60d1c9e8942509ce1c644a49211031600ac10482251a6608bc64780bd036a37346618d0f0ad213040ad8770817b08bc18f818f1976176c65580bd09821d94678429b80321a2411686fd03560a5c380875504f21a241698ccf068e4f44a1290e10aaa139c38c853b138216fc9e4831f150230ac0f6829a852f08b40d580190e021bf43aa868904f20b4c6a691650aa614ec64494250d5630ac14b8dd3044e0b0c7ff84698ec228ac1c28a5c852f1c6491a89c106d655a213cc5530e320e6c45a83652ad2189c31a8631243211c49218468835708b43aa86fd0e02154c00c8689052e12fc055924326ee06ac8b2831f063226040f6941505ba07245a588ef1502256c4fc864904a609e43e7900b18520d4a0d5c0190d120b4c0d5473b99de119e2dd8ae283571a241168019097e4ddc39d855324860a5c23381aa8e7725243aa8d61039a335a0d5c7550e021cac0e48b4b19da26fc0d544678aa6252425f801926ee1a249218297045a43843aa84e70e760f1c6b08466897f0a5c11690e10dfa1c0427380190d1214ec25f831f063226040f6904111ba524c66a8dd3199e2a04615829b853616ec3b78a22897f006438086fd0eaa08b414b883b0ef6155438c8689129235841698bbf21c2) (ReplayFast.packedGroup 6 0x1e42258019000a1bc415091632a150a8637887050b4206f464c8dd30e9a19946be8637061e0a8215cd211235d0a1ea2284e4831b0f0415c4079850e40344bf807922d6063400285a50d0e1bc4382816f10c6348c25642a581fa4842143c01900f2063404c89490de21c64a35418d80f21bc400c80052a1606348b189f322d60064002846f08d6354432e8449080e155c0198ec702de515c106895b165a1d84399418d800a006437880792a161c644e086d10da60632141c303072d0636378871924221b541b5818c8437458c00c418d8de215544a887490b4a33744838ec7031a12b40158ffb20a20a0a03cc019037a086c04c86f1000a1d3431887190d1201e4806830d20324664a4b407980f2112404c86f10e9a18c431b871921c2155490c92110e0a12fc90a939d03164edc825807f0685086e00c8005037a1bc42ed41ef8b3228641c48a8681eb02d408980b2819f27cc18640b38cca0a1c321407580ea3e22052c3d51e99006600c8005211e0c3200cc0a50e8e00642d280050e3202cca2680f5092e033c0f592eb1b3d033e2aa80ce83d72d24afd40f589f2155438c8bb7019f118438240b3814a1d1c00c85a5000a02cc06784c90aaa154c382833f011222ec0ea88f2819f00642d280b3092e123c05287470aaa00148b6821b01ea0d0c870942500e2423c343845103de1c643a781eb287a25ec067896a8437132422886870e3211944a4809b203240f464f40cf8d0e1a2436882ed06d2424c06780a9054a248419a41ef87320e74332903d10a6044c03889cc816702943a380190b4a11443438005016607bc10d8473095a016464f830592f646e210dc1ef0aa602943a380190b4a1144343800508e612b402c845b03de02cc00c916d014a1d1c2d28687000a423c691874f06ee0b2484989bf1eba1d844ad41ef816602943a380190b4a001438c89c10da607bc8dc8c9e83df00648b680b30aaa00140f7911f0686104c12489bb07ed07be052874701eb001438240cf8d0e424c16940b3814a1d1c00c85a508a200148478719016627040678719138215542a9800509ce1a248b6870510c20cfc2098bd9196e486414989bf0f35033e228868707320e74332903d1a460dda059c35d193d029600c824080f351dc286874c80eb3c9c2f38f7680cf189ca9b4019800a1bc42aa85530b42423c38c868900321344033807509f213d45db8d0108d6118436a8d891abe348c25f901f10a601e203ac067003200142aa85530b42139c03a81c30d121344378870512a648e42b480a51f123994793815b0466086a052c68d18fd01d600286f121ba545c3a691a700ea02243788705067e092424585e9177e26b2033c5a10032001403383c7211e0e641bc85550aa61bc4382833112a60cfca49808911ae10944a540678de21d3431b85550aa6545c0448075211e1c141248067014a07bc067407988ce2a0200cc5550de2001438c86450e321bc4002870501660064302806d00fe15542d086890d2a45a44e68d7100f224fc07782d31382214ca2182e9066902ce2aa84f908c22edc07887c880f301fc00286f1038e1a546b889cd078e1c14036855501ea409403c925b066a214c05983f281eb01fc0e386f1000a273434a83c70e0a4384847853b0d1207b418280f5016e30ac2f4876f14fa29fc2b18a8681eb071c1e3806d0aa61bc400287190a761a2407a896b185612d4367820b0bd21dbc53e8c5514ed006600286050aaa1bc42d08719003219160e180410e99181603f85550de200740e280e90bb748d43a640198de21c14036807f211e1c6400c83c72756262c34a8227139a0e6ca218853016e255c4b545bf864a0ca47a142f985f23c3a2b4cfb507ba3dfa260c33327d512fe077906100e201d2246cc9b1fe20f6c7a644678b323fc2230d117060e022a22dc0ef00e9104e583819117420a5c3468edc87ef088c4fc43f3844617a21adc5bb27f90d561aa8ef703363a421aac19522690d1e0c98e2886430c4438242e79cca13c47b942c9859238040cc8e9085ab568c7c442c9832606446fb42a59752064c0c88dea85370e741cd8bd922a50a5e6728ef0850703d44a9870484831bc4002950a817b43c483340a5a98e0e6a033c6f10aaa1c643a681c7008318c492f40198de21c1438c874d038e18c492e8604800b0a94002804102da13e427a86fd0032040c81a8187030a454c04c87c880331c6402080670dfa05b405e800509ea13e4a26868700320294ab48241099209948dc83c884cb049488b802920321f22120c6870e32034c31c80150f9211cc25940a58eaa1d1424b824080cf010403380bd09ea05b40028687020640d40c3896f285a2dd40c282e508ae027c81495870959019e02084f9003202f4033829b08d5019e38c80410e7a1d1400284f509f2513400c86890e021d54052846b08e60b4c580839b00cd0906580810e814b531c31d91531abd010600280a5030e09042258005014a4de402080bd0d0e006434482650eaa40342ab87011fca55a41cf8361224e4594355845b05863382132c755000a02f44a48687008202949bc80190e321a2438086fd2ad248441cf836105a606148b2809f0d56116c5858ce08483090480680bd000a010405286870dfa55a43439127095e18b431c845910d5090600280a5008202f437e86870e322524908942d12de))) (q (q (ReplayFast.packedGroup 6 0x14c1bc875d0d4a1c842a7869908d608bc11d83e9208e06c44b280bb246a17cc58f822d0bb64a9c487862b10da26548e2407983b2063c2f3830d00f2072420385270a3605143aa871712ce180436a4079861a1c840ec85e70b3e16742a8854f0a42147c28b87170c6608ec235846f208e0fa41ae9475280e0c241ca807911e6232447046338e2e1a24268806d0c0225aa315ca6115124dac525460186ba0f2a2f3c1c70a420732248c6f50e09076637a81d90e090dce7b58eb106463d32137c1b5014b09bc0528f6a83b3152c0ec42a581da572a0ecc1d9037206ec34482a50df2536c3a9929d0c4e18d434c42a583b21a243ae86fd0e42153c04f81b3037206ec3448373054a4ddc10f8604854b1c5c1c882a486e71c5c04f805301da572c28084930c0214e48fc83eb12e607849ba41d983b2152c3bb41d98a961bd40ec42a5854a062a13ccd0d06e507660ec84910d4a0d8411d9211293e076424886a506c209e2248c4910a3e149c0e7449183b2153c2f381090a3608ec1b2949f0921179e0ec854f039e145c11d8365092248543529046892308bc31e949683b3152c0ec43658e36461a0ecc36506c2179c2ce844b0d121bf4315807100fe1144319841b0a32124431f87190eaa271c45a81ff03b21b4418d463f86c21d7438b87210a0209ec8fc94d88c6756fc1e5462b8bce0d941b0859d0d12154422584c9198a0f2a1b2c5e70b3a112ca3481cf1a0e050c293851b1e0604242648451011212cc31986310daa0d943fc824d06124ec22f3c44b031e1a2428295cb248601b42f39389037a18fc2ed8cbf1a1e302c44982f10f420e5438682670c564d0c1ea8dbc8c7f1c6c1b28987208d18ae6e085f11c29179e18687550bce181623085e98b5e2b2454885891569179e1b083ca8bb70b0c95345ad812226c22b4c5690ac2159c5b2456996c215945b4421fa90648d4315821e89531144a3b84a88a1b12542864501a8e203f4280450dabb621dc8c394d88a031c5c90880991a560e440c544bf82c232e47bd8f8511e23132256c561146d122e18a80d322a618ac31f95f2816702cc80c448193a230ca236cfdf1fc63e1a233c059006a255c1f3850088c332bc7a483d71f2d116e6c78d390d1a366a212d07120ee204a209c0e501c63dea203c055039222ea187c30f1592318c559430f972e318c62b42b99cc239fc3468e7a82630c7c09883188403040c96482e5031502a6100925480f349541008295192500665958692801b191c3258a24800b001400c9021001901060769126801b003400280190e321a24378910f0c62010403c854d0de2154c25f40798d12001400c800d0082101c0544041801a0064002841300824a74a2691471ae21a2415c820b00f10ae688787190de218c494e86890aa6413492182b9235e0b2203cc00d289a00640028079061d101e203910e8827003400c8005221e18c437887190a9a0064002910f001a101e27c806680830034002801925ae46141e38041253a360c0e4404180320014887800d25ae05b43448041080e481c03344078392374c00e40418032001491a910e801b00340b4800500321c643788041221d0fde0d0819d1bed0c3e81082b987e61d2c57b400d80320014887863120420034378929d061e1c6415c868905922cc21f9c4811faa3f5a187c00500320034810929d0392443c3189185078e1bc438c8099292d0b0606e80ae84830d8424640df81be03847bf415d8ef2057475d400d848205bc00c8005221e003481086890b5a0b02174c64920f256c2160c6350c4e11b4105d00d2b95052e663947d1d5902a64bf900d05b1007e87891c4801b1a2400280192042443c8a38d710aaa1c64378801f07ee02a417283f3030e063c174814b10e2003467c86d3211e154c31886350c6e189c2389235080a33f4187820b1a660b02054c6350c6e189c238891b0d320ffc03680a903610fde34480050032408488788710aaa0d0c12043f38e321bc400c8005221e007c3668019000a461438c86f1221e007c1ae83c1a11e0e6200fc6312432019a00cc0050d12006400f816d02060f048ff8125240e13d404c86f10aa60fcc921957b03090fce5db947722a61d340de95068783007c0b683c11356155c225846a87831c640028019003e1bc427c84f50f92019c36a874d06d30dac42b4303944a17f459b42a1a2a6061a14eceb103363daa141c7471945033e11d946a80f33214674868d1979007e3788019000a1c6434480790896007c921957b0d0e1d34120816f0aae25240674241800a1bc438240cf88ca48841b68af2803f00143448079003e4034ae586872af600640c386f10e9a0d84067421b9ed63ac47938aef1cc9007e00286f10e0a0a742aa801900f23b24225938b003e086c2d284c9030e1a24af1896f011209241fb86ab058633a210dc241003e086a120c241003f01e434480050de21c1414e95e30aaa0064764844b27161c640c785a1037a13446e990dd0e9a423c870806d272618c400f92110542496c141939d066a34cc0c082c18446289450c8a2b2946284a141c36505050a863188c0700cd0a7600286f10e0a01e4344829d01e648e214ec689000a0064378807908960a84a85829d22c6363214ec689000a0064378807908961c14150871906060a744dd830f10ee0b042d2430f8e0a4ebc4e643038d12) (ReplayFast.packedGroup 6 0x1a8a1f5d0d725210fa65a98c0128662e8a1e7c2cd059e022203cc0790e990dde2b085671861091e1e394ec818f031c6044027848e4b04013435f8cae4a2a184c3a32a9109fe19f808884f701540e4424780362b142a5801b24c9031e2b18bfc8037031c00d821f80160fd45db401b80361a242258c99043e562c00d80f30896031c36186cf0d12326410f859b295e062400583f52baa1b44314854b0aa209ec14789b5168d087e344801b018e575410f80fd05a5087e00583f50d121d7462385c50b8e0c241bb8059040f0b2c4ee40c78a96031c344801b004e153c330828905a64954147820708dd024e0498cd10731081e229949c839f16ec2d78fde818f006c344844b193211440138717018e12641fe82d2818f1a2400d844b1932114413f80270cc20d7c9f08717039e031c28b851f092a411c10f864306c6081a063c6890036112c64c845104fe009c330919d01e60f3c49f824720be1bd42a580c708e20a3c16943cf80e20b620e7c59d039d0dde37a806a84ff1a2400d844b1932146c29385210a4a009c38b86d524ba24ec28d87170a4e1b54228835f0cc20b4c13f839307224dd459e85e686bf0b4c1c883cb0e3242943a183fc86131b0c4ac87048537024411641e783ce27920f1c0ff03c50a4e22895888477002c1fa92430f91025e11d809684d30fdc76d423b84762b242c68ab4847715e42c08abe845f036439b40e181c209a2116c0e51201080e27983ea83d719544d241e982c626a20f1c1550fa106b61bf86b8833709244e441278d8a163a001c1590005041e2ce85fa819f03743f040999ed63bc40d68f86812f28145088577140d0206a7c819f033637aa00dc027012e152c37a801b01020c3438b89b30a9902062a5801b024e1a9437a823b0a99006e00d908f004d006e0f581e300361a9404080990dea152c06740818d1202043ae81e303d2006c0f5810708e62622083c54b03c608ec04086a50aa207a400d81eb2aca47a4344875d16961a2a040c1e903d6078c00d81070a4a020425580e92661020608387550036078c0f4822d08b6080c040422d8d4a0a4a083c01b03d2152c0f1872f020d07a6248854b061a1d540f186a50a96148428b81eb0dea006c2d481e9242a11cc1bb904683d31d54352823b0daa08b41c8835d26ee07a2116c4730459087e1b28186840724c42c541eb83c611ac918863d246a152c37a854f0d1207ac228821f290624546a8898f0a2e19843ae829a83d7009c0f18ccf0c7a152c91a823b0dea006c84787550cc216a414986051b521cbc11741e3824e12420ecd4851ecd049e34486f50a9e006c0ec80f12486049c280916327c21d72093c1270c62152c344854f03b2490c22e801b08e607ac259852503c507ae2a5801b0a42078e0f58106824f1a242a781d908ca490c22e80f1024e1d7438c86870165049e09381d9003611cc18441278d12153c0ec924308ba119407880930166125400d809308e6049a059c09b016507660f181d90036009c1c7818683c7152c0f1820303b10c2600d854b071e1d54184822c8407152c186801b0aa2152c37a87170e420e3c3aa82070612049c798801d08e2031c101905e86131c5c149c5512ac9081e2a585210b52125c11641d983b2024c37a854b0036078c90891ad0a960c342a581d90126006c37a87210eaa081c228818708e20d84286835f0611081e390854b03c6076434486f50a9e006c2688dd300da061ca16836507220fc410383eb08e1076601380930a96006c344872103b20a94076849903c627aa0ecc7550e42024c00d854b03c60764149812686bf4a9c2ed8461075e5212184ca05140e28442bb8460852711440498521092a411c3218363045b0f3c0f4cb01020d07662d481278aa2152c08395651a31041e5018a050ac2281a00dc54b003503d62b48b5116462d5200dc01b061a025e380908e8037152c00d830c80f3189c391401ba11e006c013c54b0619006e2a5807903b203d400d8127264a03a40e4401b8eaa03d403c801b020e08ec04b8079022608ec2a785510dea1c5c0ec85250a32072c36a9377253a009c228829282270e4c9bb4097812e12a494e40978dea15442a7845f196e03a404b8717204e4a741f5824d22921fe436a41078036076407a818f022632b411740f580f2167494e81d90036167c28b851f0e2e08ec36a86010bcd009e1ae8395052a02dca03802700620224971824c8037152c344807908c6112c22e924312521674390871703b203d402a85270a3614940a28755020e179c04b801b006a07a49ba4107837e041c25986310da903d603c80f1024e1a2422592430b3a076407a81c8824f05b48db8393136903d6344844b24861264029845d0e2e03d49bb410786ba54c203cc54b00f208b437a81e302da46dc0938107091508b62a587170dea15340f1d5db0f9101e62a58078822716742558525039101e603c84908193054c3b240c7a8ea4b7c270853880f308b40ec81130396050c0a2851b0a4e01e4029868906be03240638cd91e06255438b87210daa153c3fc8089049a0c249d881e306c6115c9ba846e86bf1a241528605246a1d4a089c30d00f206fc11681d907d203243aa805302261c8438b821f26ea0d7c1e543e9831e1a241528ccf0eaa08be2f482b917de00ec1ef84be845b01e42cf859d038a1a24152851d0a3e)) (q (ReplayFast.packedGroup 6 0x16040698cf71d010cd60fc853b0e022b24554830f156a118437384d9073e1cd445688310a220d7c2048a910fbe103456141f98eba2b24554830f158e2b1443a8f8711560f743b390e1035b229c5604025804a4b0405bc71d15922aa4373817109ce14ec0c78ac50cd60c3c55a873109b2210445688ab10f220c484690b90abe184c2b7884d147a1ed4a68815519e900965648171158e00941878f870b020f5c1ee8fcf1fde0d8453f40258e0200941878461116a1632012c6fd0eba15543808ac7155223cc56481710aa602dc53f871b02fe06044c3830f08c20d841b5808b004902de46a81ad0695009632c825d054651048b2835f24f602dc6448025011207e419a46018cca0a8a2fdc1f710ce1bcc0f3921a855b0ab41588f228be71bcc02245e78c5a18d4350455d9b761574564458d8b1a3e3c1ef8f588b57371c1ef8dce8a3316ac28c4377832647d2063c377018d176e36886cf13e90216042807d09a1174e00583f50f91173e1be932883c30784ae945b7811e02446d245b192a63fea1f6d13d07da4d4a2c7c72d005a50322c6c3dd07b63d222c5c0fb0b6252aa2c2c8691eba0f4c7b545819f7a0f747c34579811a239a2aecac7155229fc5358ac5156a2b0426c86e705c621d42e086d72255147e22792b28a3316e47c044578b5e115a28bc6e70a1b1ba453344f38b7213ca280c6430136569a279c5bb1f85048e09186290e521b3c36886c90d8627d418644e18b723662266cac514aa12fea1d8a6a895728745328a4f28762a82254cae5037a4cda24ac56115491206170837b17e9048e94f812288af16e47e444018db256c21ffc6490cd6276a1c1c65113b50d2e52a8b2715810c9e1d3889d11563fd43b3838284ff0d0413f430586820cfc16b42258b5e089216bc4cf099a0222142c25b006908962dc85bb1fb107960fd8ade827f467488f4123824604fc193830d29de07943ae8225144626b45624225844a0c3c7de42258cca09747dc81630e36169c2d1849f08ea424c7128495094203647da92351f5a35cc05a850b12c63b2c0db837483cb53bc0918327044a07942b889a115d107961938123027e53bc563822515922aa451186e70ca20c340f2927b15222b0433b86d722fd089638d825d27f62ba42d18fb71f7a1a2444b8fb10d3e1a5c22b92211afd048e09f832702462b1c1c4838714462ad45648a5515520c3c562947f040a136443a8171158222bc455885d211a157c226844f20e62a443428a3d12322b0a091c30d158e1c6c1c4838714462ad45648a5515520c3c373812328fe13645488171089e210cac7413f864e04fc1fb875d061e12fc2d181e58d021c6c1868c6527f6424c1ff840104c625f44438963274227d209fc327044a04fc2d783050b4e158c1c4838714421174529413f844a158c5538225070e0e243ae83270cae158c1868c67061e288452986e722a204fc1cf8a8f113a19dc45788ad104620c40f28ab914d20f0c35541e5a8fe1c6c37987df0cfa454c16b840909a611340f2422595622af456e828509b20c9c1a5875d060a168c2d38dbb08a20c3456c848114ba0e145159073092a29cc1128c1b159d12061a28a330586117416985b91f051176a3f81bd22a10c162dc8fe0850b2b741a583271b761364186927b159e0a1452e8c1b14e50a1609f8a93050a0ec43554285889e1b9c26c86710ed616dc2af8ad502e21bcc182413f85ca1c6c63293fb02460ffc200897d027e221a091c65918ca4feca7283ff08020a1412f81b102460c721a5c9d109023082193c32708ba0c9c2d7834b095212ac55844bf8b723eda255cadd074e1b9c39a88ab1fea29cc7708a4486970c9c2548ab1069612062b98480869712a455e84ab0eba0c9c2548add156213642a38dbb074e1b9c39a88af115a0c342cc8ffd0cca2b3c2e084bf016a29cc171861b11160d2c2ae84e108a21a0463283ff080206c409184fd063a1b2c14c41238242048c01a83cf229513862e086e71b76168c54985b70cee2b5431287df0b9e174c89e8fd2897f1b9ca728a930b6e2b5443387df227a4ffcad444ab864e12a45588abd1b762b7418683a70ce2151c3738735115a20d426c859914e63ff41718acf0c3617041a5855d111612ac56c89a315aa21cc2e787ed24e112ae2e0864717c512a6193856314fa158c55f856306fe0fdc3ae8aa7074e0dfc2b1857d113a0c34455927b0ece229c55b43f78b723ee2193c3f7158e2b2453f9505156a2aa42b286b7074e1b9c2c2889d115a22ac4188ff50ece2ebc1c188a7064e1d7424c8bff1641126693d8ac0864f0e9c7d38fbd079a168c23a832687ef54146dd83f70eba12645e28bd317a22de45e386e709b21b6c2b28bc124f62f342e088a711422e044454499958e2b2455488d514a90fdea8283f714fd1246420889a87ef3ee40b18491182e2e2c6138c4107ee1b9c1708585074e06bc7de8fa70c3607143c88e2489230c3c7de85a308ea169c7dc816315920c9e7de83a71f4e3fbc0e181c51d96389499f80d90f221b9c9af91e3064e1da2245c37f14fd11be5548a5514fe235456444578d2e115a17dc00b05f6240c67d446b96822b2222ec063150d116e23786970c8509de489827688af1a6c32141999d0a06646fd43f787ee2c0a229c44b0d51101e0058439085a361a1fbcc41077e309a1f8c6310c52) (q (ReplayFast.packedGroup 6 0x23da1f7c3a90cea45f21afc4e527fe0fbc2fc4359a5061a4c055844d2aa50d5e342841927d10d2e0b3925e864f135438a82e10dc2476213dc7fd061106be81f8426816f09ec89f405b874e21743ee825505865344a9a84792785009602d80250b421a1c05b92c514fd02de2d0957d0b4202dc53581af158628f41618803027506be34386f7069628f2012c05b004a0f1c3f383c7064e2a4455a8ac7158a0f1c2b28a9b031e29ac0d783570dae438456043578aca2a6c47888ed21c22b0451e83a9058619b417490fd097212f419c833727f900965488aa914fe00941ab805b0eb200da012ca7f15222aa40128357958628f43b68a6a804b2b1453f805b004a1a0c37b8a3d06961c0c3aa805a86972b1c1d1899a864f1d54378807884ef21f4a3941afa9d24544a7341418666445202dc1412582016a0a0c14100b606bc0e5c38f253d06be02d8ac5159219ac0a08aa914aa0c3c55a81af0dce1cc445584d90e2229ac4a188e3158106be2668a2282832b2453f814100b606bc1d38aa90dce0c3c39a88ab1fea22f451190f514d506be53f8a5515922aa437394eb035e28f20a0ca7f00b62aa4564818f158a072c1878ab509b24da40a08a2283fb1a1484441cb94fe29541708ac9158a19ac55486e70e220c3c55a873109b222b4455859715820e9c08990e11535016e55a81fd158e2b2455486e70aca2a6c02d94e70396226c7f494fb1479072e56381ad914e126202dc1ad00b623cc01281ca83fb06b402d8ac715922aa44798025158a0c3c55a88750aca22ac54d876704ee072e1c68122835b2b1c5548ac914fe06b4511830f064d06b653f805b158e2aa4564830f156a200c1d3889d0aca22ac54d87671ffa06b202dcac715922aa43738a5503960d2c02d81fd14462b1c52a86db147a2d04a7e41fd8db62b2455486e70e2223cc2358a6b05be0c3c55a87350aca13644568a9b0fca165c0fe8ac083972b1c52a8ac9155205c455a81cb144612447ce41cb95520d2c55a84d9061e23cc4c3871b02e22b2412e81cb27f6147c54841cb958e295436d8ac90dce2b140e5864929d245fa1a5c46f158d0cd619986be859b1c541ac42bb87821c9a15cc6c30bb50a96453871f0ca2289213dd13d2061082e379870883ef168466c875080b753a4a3f94e6804b009402d85a103ee1f9c1e3820b15522a445358a7f147a1db4561420b8eb2219c3ef93d1041600cc4bf8220841713742fd41f780b6001456241418dce19ac39888ab1fea22b44188253074e535c4ce8357175e05f2089c6e10901016e02d92c100b62aa456480250ae214ec0898a23028212a42664141958a2b2433586e70e6222bc42e8a230c960b143499085087a22ac7fa8a7f04a60e9ca6b899d06ae205c0a081f682272b24554805b158a19ac37380250ae21cc44558ff52abe488c9b48a7f06f229541d388951479016e02d8ac715922aa437380250ae2063c0898a230ca22ad451e867904a2539ca0d82bd041509de8708ac129ce229a089c02504ee009408985a284ef2b1c5548ac90ae22b1443a88ab0ece09dc22e922714a909de2b88ac915522b1c562887511561d9c53f88b914aa3ff42ae41f98dde0b8c44541138aa61554089835e83ef1b9c39888ad115620c47fa90b90a262f1c35e9274839719ac8cd41ab896a06aa098c58317e100960128005016f42d45624025804a2aa41878ab5016e04c4806897f1536159456392c105b104c629d85550aa604c49608ac90dce0aec562866b21fe22bc45687dd106242e409781cb03920e7c05d82d3147a47140fc413195921b9c15d818f158e04c40fb8a2329ce28f4328941b04a219e4105c3b1115e45fc357827682632b2456384d90dce23c447682bb031e2b14335864910ea22bc456885d10621a4c85c851101ca10bc097815503924ff41159316816f2aa455a802502e202dc806897f15361ddc098856525822b1a098cac90dce2b1416d8565158e04c40fcd223072229fa05bc17115522ad426c8ac90dce0c3c47980250576063c2aa8553016e0f3c5118a3d2836094433c83b1115e22ac846855f2582184c30e94e704ed02de0b88aa9156a136456486e7061e009415d853b031e02dc5628ac70cd6192443a8841115a22ac43c8831211a1a4c34890b90abe10f40aa844f0f7507de16683cf171e09ea089d0bf079d034e4748fa6804b0094069811308a6155c0b7830f1acd044e3ad830c81a7034c012897f0a762b245548a9b158a0c3c55a866b0dce15943988ac7115e22b445587dd106242e409781cb03920e7c0898d6702de007423641138176198438b8a9b15521354562818f0e0216345d781130ba607dc1059375049e28f416182b483ef2fbc2d583df02fa3bb2089c11326ee2954aaf86e1090229fa069c02501a64b0418640d3804a1ddc0b880d315922aa456286e7026229fc1878661211e1ca4380836108c104c633583a7139641c452a88ab1fea455c511941907261c0409840d3861a00960fb92c103ee00941878ac51f0e0b1493c8a22804b00940fb871709ce14ec0c786fd15922aa41878ac5156a19ac37384d921fe22bc456885d106242e409781c9253e43845608baf0c8e0a949a580d303f10a96562818f08ea28f4a6894a728e507e656282a508264f2c15c41f7804a139c0c781f9066a07dc1878d6707e21bfc77f8f8701c6) (ReplayFast.packedGroup 6 0x1204517929f06f2187a314c563211e2912051c62b0c52423c051462ba54a18a42cf8a3d112249fa314d2a31475187e9498a3709b228cc93893691426187c52182d3058a34dc8088a308c3f28cc9b4861f142626843ab90e1146a291c51f844f0cee193c8f34613a1ba070c8a346058f7e094c2ffc90b03da507a0b9c17313f50a1612f828482b3056407c9409112512be34084ae8bf70b6c5b68a888baf1b6436b8c0081cf170436f80e68ba7574c18b434d86fe0d322e8c6f512e613ba2e5c2c31611028e5228a39146649c451894c11475000600080a286cf00041b344cd800213321a5c0010695079600081e48b9300046c9429980020a62049c0010125116e000845a81670004059436580020d92150c00105410ff600083fc8b8f000492f45c58002357a2d5c001183115e60008898851b000414645538002251a093c001024d022e000808a86030004180454d80021532298c0012125146600094a48a1b0004a0544ff80024fea277c00122a5026e000809a89d700049ba44e18002445a264c00124211276000849c88a700049cd4407800214c21f6c001256d0fae000925c87bb000490c43b7800241321c5c001208d0c8600086428637000436a42fb87921f9a16dc3b124e50b2e31786370d41036e35e80da8507000438c8282857341c4adb850c856f07f4556429f8db22c1214ad06f212e1ba4537428faa8a29e213ec67907d509e633c845284cb14ec28c41af9fce06ba122d4e507d908ee1d4917c8463548c8b740d781ae15e210fc37d1339078613e81e0840f012c46f41d7848a2be20c4c713183505460b182b681fb1bc464f40e78dde1fa206dc6eb1065017e218894e80af10ac0734049876e247a00bc6510715005627588d88023288c1be8a7e801703cc22581888003002c01f86d10b8a172c00880fd002a075c103815100e60154024805700b201b403780010b5608c42038017062e4704b028267043e1a7cae58d8b08ea036c636401781fa00540eb815100ae08c402c8407001600fc0248055000216ac3b88c0d002e01bc02f401780b2015c02a86d10b8a171c3f8831b19e625744b68971002e217c6a98d65136e32d20a8c01503ae1b4407e8151062e17142e591c10ba50546008823b02da0054132893f045600548ef801103ae46dc97085ab02a1099600a8011047605b400583f50c7204944eb802901de1fd2118c231047e08cc68542319aa608c468e423b83ae005407e86d10c521fc418d8cf30e52252452e888f149d081e98481d7802a0044361870102de092c0eb9315043e03cc4ac806b10c6002c1fa85c50b8e311c10341d781fa18a400a800b07ea18e436885c50b96075c18e91c108e1075e00a801102de447a0a8c0010016171c2e484e70a96240cac38d8725fa0bea00ac0fd002200543809326802b005407ec01100160fd436186390d9218a40a880fd02da2edc3e4869d051e0994190869f05a503f64a48011004e0544806897f0aa603f496082da82a30044013800b07ea0a5438081510eb2319418785a3260105460a8800b07ea1f2410f8011089608ec264802702da155c27382950e02171c2e495870d861b242e292e913a609e407e960704ca4ddc11583150bae00040eb82fa84f31d740028ad9041b158c55d41518022009c10f844b1292155c0b4815112fe0a5438085c70b92561c97e800100160fd42e285cb25d2154c07e8c7d041a09e417d84f116ad0a566aa85c70b92004401395870e0227bc00583f50b8a25641658c47159500460088c02802b34fc1ee8d6880230ae400583f50c7218a42389333043e13fc2708ba5002200540788295000217142e385cb28e20a7c8e092d9261e13bc2dc8d6307ba34d2277c5c70c622b0a14fc63b0c520a7c1258c4a852b002c1fa86390c5211c4a3880fd0002314c2e285c70b962e9414a8011002a20dc2e885fb09de0bec54f85ff153913be2e284ef0ace2b3a2fdc5b91b2d174662985c515362b0455484ef18f11386270862a89ff314c31486050c26172c2fd80fd0336314c00583f50b8a00042dc89e71962339c6cb8cff09e203ec27f85d1135e49f22d2c5a5078e168a318c00b007e20dc58b91cf09d643a2309cc53061a26cc3ad800b0b8a171c4e986128c5b070c943462b98a6002c1fa92ed1535186e8ed8b148c274c346cb45d780a2012c64642b98d9218a415c85d70c0b1ca418645fb98a60c3214ac29503351406a40870685330a6428045f985164a622edc74707a116ae0aa8161198116367e385bd1f9515be0de9162893f067c0ca8e008147190c24f80a2833306640c981911bd9157600d80048aa725241864551846631d22a7c6f50e4a009c38345238386029228fd07b06dd0bde72c8f4305ee3c2a095c6f525c22c6c09544e5a5c2231226ec3df1e9d11867d785b308c10d9e38d83668007013400144cd8a4643e225ec5510a9e022225cc3ad0dd2267c94d42f398b6392c1798e68895316f4465412d84b625ca095c12d025646dc8e44499a59a2e62248c44309a111e69ac90550c1111be58d830c88db01fc444446b82de155a209c6ed0cea104a0f5c75b0cfa07aa230c5bd1f610fae1de83eb2a910d8e38d85c70d0a1bcca5a836288bb194c35043638de640ec1b1897d0da9114e1d88be920b2275220cc0bb2785104e10c83a905be0ccca2843f18dde))))) (q (q (q (ReplayFast.packedGroup 6 0x32842d78f871d92386c06c815927163ac422580cd02de00e46a181b5037a3dac61c838b0aae0cfc37f84e701160f747c48e6504363dcc21c80c90472077e0ef8f0e836b05640d08ca1089603340b78039117606d46e4947101e2118c8af80891412092416a41b5834232842d78f871d92386c0ac938b1d6203540668d430be21e043cb88f91cca0274611808b0bb616120d0c039140e056406a80cd0072350c52a80250a0a06847328c0b1d62047c28d85271ed630e418d41a190de481c2f082d51581056601c8d431f0616e40d08eb1036a08bc7c38509004a05641c28e64845f06d40d08eb11f0616e40b180d5019a00e40de81bb1c3603640ed87b5181a23e4732809d0b0906d67c185b90072281a0d0cf830b72035406680391a86047c0d08f6b0a0a295461c84071eee10c45038f830b7200e40d98e1b01b20542084c0e501b23dfc00e8e1a81ab0bc406680d503063ac408481b527163e1c2d79511004e3d7439394e8836b03340c18eb1206639947c185b909da06844628a9a834300945de41839ed603348198e65007203e40c1889326721414194846d08823c9c4a9816f1f061d7c2dc8bed1eee3dcc96a8f3c830739940ad80cd00721e843cf8c0d0f66041467a84e709da3dfc7c1816f0896155c081c0270b09035606682f1206639940ad8039023e3ac406a8f87037a040c3d0879f181a1ecc0828cf509ce13b47bf8f83089605bc50385570ace009c3938a0e820700e417880cd023e3ac41cf90331cca0cc46a08d3d11264ce4377810309d213b4aba8f83100e05bc1f0899105f1040e06680392066399408f8eb10882224c28280d51f0e06f40ad8a03020a1e6460687b519ea3dfc7648e1b01b2076c2dc8f8302de26447c48f0f0fee3ddc2478c8881ab033408f8eb12066399401c8d4308da110406a88930a0a14242878f831eee05bc37f93dd132213249cb85b105ce178416a802d0066119c54e40d59cca056c3cf87b3045e4dec70d40cd814a12348b1809f814a12341b08f4d037a3e1c2d783cb14d606f48a381b51d620d841928f27173208a201cc1d50342063c06a829719d200e4758819d1f0e3b247bf8197013e0334026829d0bd6040c7328241217a2cec3cc847511f23b14178846c8207027c0819481030615b414183d084833e2411c82331e1e4ffc79341a181aa3ac40ce8f87052e15bc14e4039807211cc6e44197887610bc21a8f831eee3dcc251851d227903560c780d51f0e06840cb81a31c363bc47b581092246027c120818281ab03542ff852f0e0e17e44ec45ff8bf2063c0a7456f8ade12322fcc18f0052042477881931c3617e40a6807d019517e66a1852f07d503560c788b70bf1033606a80e5019a125c7bf45f982d2063c7c38197205a3bc22f5c15502b63ac43108e64845f16bc11743c394e62b745588a9307862b521dec0ef0bf10ed61de83b48b9f009cac2454189da1502193c09101f21ecc3da895f0f3e1eac6068dd5112605dc47c81050dde0c9a0efc1df044116262e789bc826f03fc19481368abf19d410c85ea8a1b3ed42da8fbc88030fac3bf43858dea2c6c28689ec87030fac0a7435189b6154a051c75506a2281c53f82dd014642d48879147158a189c5358ac305861c941bc813a803f0e8c00f830886a31d545038247848e0092030c38528721f4c03042dd8b3e009213dc2bd0712528211bd00b1fd20dfc2c491d6846b0dfc12a89970d5e1acc489827a8023167411b857100222ad45628ac12a320e9caca88ab1fea22bc2e083810e3a0b7435986df046a54cc511936914a90b7632385c12a320b7454883a72b2a22bc38a844f0c4a0e9caca88ab211a2a6c26b855f078a0d4216ec71d0e2e17041d3959511563fd445795190a960c0416e82352a661c5c18086f5144623149b484b887030e9caca88ab0ece0e04563837f2b610e0636b8ac68023004455a411386fe1002008c11307022b141a283a72b2a22bc9b4907526ae00443028a228703546456383830aca288c7fe8a9a82272b1452a83811a4e565445585ff02262a6a2ffc7170dea152c18088c509730edc256d11b2975044e26b8113078b1ba45354381874e56544558381158d0bf63df85fe846f167c56442358c46113c1a9957117e507ce335864b06fa094c10f82c522ae242c1f08693046e10f40b080ce82670f14374870f0db60b7c1c38333095a187c8a288a70e3e1834307906f097222b409987e50fd6222c17e82ff21e608d40ee81f309d247dca15461f878a1ba4450889b0fd63fa4196819d232112b619983870db64dac1f0860d24de201a0d5cff50ece266418441738eaa4662083ca3b020e18a451e4107947a12b430f8a350146291c51e8a330ac6291438b8577074e1aac3ad8a432b2a22b445587eb1fea06ac51c84db0dea152c3178a2f234205cc083859d148214d4372812f065a28c2317c0a3148e28f42bb8a33074e56544558ff50ac6291451890f526d2284a0d5c0a3148e28f42bb8a33074e5654457885d115619ac2b18a4524e213643738481145e4da4509864b058a087c34980ab0355187e0518a47147a28cc2b18a450e2e0e9c33888250aee19dc2278561146e187c51c929f0b76121c204862b89b61bd42a588c5063614dc18592e08c3f28cc0518a47074e28f42bb90a9115611d42b18a4524e2141426c86e70b46) (ReplayFast.packedGroup 6 0x7340e381071ed60ac4793800f25ae167c11082610bf502ce0838091031e39940ad80fb01663ac405c8793117e1eac7c38177038656d205cc0b31d62399407d815b01b2003c0c7938f2956139c17880b923a603344af81c3111a1ecc7c3848d03b6060c2d98f7f1f06057c0b480270aad02e6732815b29560bc49c784e701663ac406c818f0172076c06681c31f0e060c24285b31efe3ddc7c1844302d22152066c00f111a029205cc4751cca4e3c273817101663ac405d80b9073e0734066847d1efe4e2406fcebf1f05033629685a3227a184c6b895608173063c0488e6501f61ecc3d5817901663ac47b581c30ab23e1a059ce6501f6056c01d8171020e024406c804b0176063c69e812f038e0e7c05987b30f6a1ee44af879f0f56303406181e3002a05dc33d86ef064e0b8c04c8255125a5142059ce6501f6056c04880d9031e076c041878d0f5e030c0bb817901661e846068561271d02ce08382550cf605c405d812f038e0e7c07d815b0076024406c804b031e078c00a86ef05c613043e387990132419ca2887d907b6273a04cc50508ea084c10b90bd0ec610ac20583e3010f10847bb40839cca056c0c787970f464e3ca5581e3002a139c29e82f1066614147c18f4d02de11042ab407f8a0a1f0401e82570eea0d4c29f87fb1f0620c44d58511085a3dca03ac18f1f064d947bb85bd1efe4b549c9404f864a00560aa91d4801f003c778801506620332007c04f001e01fc043808308ca01d42dc85af1f063e1c247902f0a3a433c2134075809e020c2318f73007e01d470d80d9192e00540b0800f0456063c01293fd0a0a10dc9ef8f830a4a3ac2041c0751c3600540b0800f1efe3284012850501b2024411693df1f0e14b47584075802a0584027800f066208ac03f818f1a864ddc33293ef1efe01d494e84a50166123203ac0e508be3dcc2dd803f086a23c49fe404f802a0cc40c78dc9011e013c0b085d502fa1e043be87a30f5602940df81c51d623e1c07f92ff0ae605e2027ce1b192e37240078015045601fc0c7816106ee05f40678475096e3dfc2488657219e41547b984391f11003e7bb80150662003c027826f1de1013e00a8161066208ac02780750b5e148c7c34075831e05f40ed8dc90f661ee44af881b00ea3dcc2318f7f27064eb470d81c11f0d01d6028803f085a4ff2027c0d91c3606fc052400f9eee00540c78eb102ae032477880ff009e3e1c2d7850f035205f4408800f1b9202e423a80de809f063c00a83311d62055c0648ef1009e386c0e280a4809f3ac411580d9009e078ca9f93df0f4232842b0870d120617547b984631b91013e75880ff00a208ac282850b1f0625fc27389031ee6041427c87931cca257c0ae840b23a50056115808300fe021c0c78f4d12a6092404c809d002a04dc03a8f7f01ca3c3c01e8f27009e350c65093fd02c6056c7c18e65021a0b54a3b85e10bee30d209bcf4d002a3dfc0728099013a0924787803d00fe021c04189531e4e013c115818f06b605540b1815b1d623e0c9df8e64802b3d3404c809d04923c3c01e807f010e020c4a98f27009e08ac2318f7305aa04dc92184650d12433c94e8e1b01b205649e381af07c614141fd8015101a3e0c3b8852502aa3ac20accf891eee01d41f2860727ee0fea09bcf4d0492026423182d51ee602747c4807f010e020c4a98f2708ea04dc7bb83e522664df209bcf4d0132118c124807f0d4e11942f182d5205e3e1c2d78ac0813b3e2421e84391efe118c7b940999e9a01fc043808312a63c9c0278f891b92026404e81371f0e06f477881f5087a10fc21c84331efe3e0c7b98f770a3a05620fac22b019d07766e4808f1e1e3d74111932b0f021df43e087ab247a470a09bcf4d1b9203741248f0f007a01fc043808312a63c9c0278f890456063c6a181371f06077421c84331ee63ddc08683e71cca03247788bdb01f6417c2d794ef209d07760c7822b1e9a01fc043808312a63c9c02782491e1e00f46e480dd013202742d793fc813b01940aa816302b63ac47c18e650386047c0df81011f0e3bc496b90e71c3614147bb807519b6121440f84148133372406e82491e1e00f403f80870106254c79381dd009e3e24115818f1a863dac10e8e1b013a3ac40e081b31f0e3bc404781371f060a0c120815b1cca04347b982d519b61e043be87c10f5607d41788ff909ce491404c4283887a10e42198f7f1ee63ddc24983e70a4a4f42120cf27009e033a09bc163087e16cc9fe409d831e08ac03f80870106254c1248f0f1e4e077401e8dc91ed6087470d80dd1f120554194809d1f064d843d2813d026e086e2848ef103763e1a04ec155025e3dac6e480dd1f1201fc043808312a63c9c124822b013a086c2738585004e11aa04ecf0f007a013c6a1810d1ee610e485e87710f4a405c09b91a51de20274111421d81ba3c9c0278f89011a0ac4060878d0f96498c10e83290bca01d475880451f06058ca17422f892e430a0afce650856112c22384431f063dccab08f7702be0f942428507081e492440c40999de23e1c04c855902f106d615f9324834300e40ed418382b60a6a082c4e709f2041473240dfa53a0722057c0df011e47ac0574159891e44f206ac7b30f6a1e7c606889328020412064c03901aa05640d085af1f0e4e2c75880c913fa06f40c140c98342)) (q (ReplayFast.packedGroup 6 0x1e43aa803480ff400c3a2872680f71c5c18040358e2e0c0494f803504c616a422c871700f612841908721211d00d617582ed0b522494253803480f71c5c315407785a6003a008c011211d0196198942080234a7c008875515910046008838f14aa29ac1c88a2328761d6c562401194fe0044511875b04a601940c78379158a028c564866b00eb4174535401194fe01941bc93690eb61d54012801114aa0b8455a8ac9074e04ac4628a9b09ae1b841e2861680cb01d455a8a070eb61d545628ac9253e0de41df8a7f15ca019203ac75b0eaa2b14564929f030e0e3c032c39114aa12fc51140578802149c8b6404f9dea1d14779404b8a960012021d0cb0e3d00f633583a703e6421201cc61d258d00760128a06802b0c4c96940138f02004c3d1801480271e043cb83330f8d003e8478039021e013c0078dc900861c342ea400f803a3e0c0078f7f0b7a012a007c03d1c36003c282801d1f06004c75885091f0e142c7bb934f1ee6010c406940d07c6500a025c04b001f003c3d4883f003a3e0c0098eb102aa063c0648ef109523dfc2318f73086e16e42a2400f807a386c074801d1f06004c758800f031e015c03a80771126078c7b58373065203dc7328ef11e4e4e4481593b72a864dda021c01d1f06004c758803d1c36063c3d0804300ca01ec03b889303c603dc7328ef1206640ac0ba901d26ed01ee0098eb1008600747c1803d1c3614242858f871eee128c94e4075803a3e0c0098eb102aa00f470d818f002a086c09e40658f42029402bc01d1f06004c758803d1c3606e40e28ef103d23e1a021c7b51b920374021801d1f06004c7588155007a386c0c781db014a16cc0e28f868087372406e87a10f6a00747c180131d62055401e8e1b001e063c0ed85b31f0e06ec0e28ef11ed6161400a808f0742262c02b401d808600746504057834e020c3d7401d808600f470d800f003a05bc052803d1c360714917404380263ac401e8e1b001e063c6a180571efe00740b6816f1cca3d34032804326723dac1928f2700ea224c0e28f770a1e3e1a03ac0ed012a124c32b80a080cb39947a687a10f3e30343d9806501ba3724231809f1de20b9c9c7406580263ac401e8e1b07aa47947b581b91de1015e0098eb102aa063c07280571cca0194493889280cb004c75880571cca039401e8e1b00ea06e47b583d51e9a05bc0328f8702aa063c2878f770342111406a407580ca3e1c0098eb100ae399407c80e5031e3bc496d904f26be20449ef84e71eee1414222846b06663d32032c0131d6203940aa804d007a386c00781bb038a065c7788f6b23ca4d7c3dc83291e4e3e2403d81de80af03940098eb1007a386c02b8f8703763bc402593de80af013c0b680131d6205540c7805702fa372202bc0131d6200f470d800f01d232dc43184491eee3dcc28781110962078a009c03d1c36003c0c781c11f0e01d4732816500fe042400e8f7f0b6a004c0748cb710c610ac2248f771ee611ec1f28bd509861eec16a882b02c2202c7a6831300ad004e01e8e1b03823e1c0d98ef1037e01d4732807f02ca003c00e8f7f0b6a15640848f6b031e350c6e4817d015e01940b085d500263d343c0877d0f0e043440587ab105e21447b9817b098615ac1e983fb069e11fc23b884880ff3e0c01e8e1b03823e1c2d980751cca06d40124075807a386c0e08f87022a01d407280dd1efe3724231807f1f0655842d98503153501fe0078169021101d603a803d1c36056c0e08f87037e003c0c781db014a16cc2da81671f0600747bf4075807a386c0d98ef10f6a303406f803d1c3607047c381bf001e05a400e8f7f0b6a040c012403d807a013e0648ef080971414012403d820a033475880ff02aa05c405d81c9017202cc083809101b2012c007818f1a86013c3d787b10f5a1e8c3c787b503c6005406181db0a0a01fc7a6816b06260c1c1888f0f007a02647939411044e01d41e59139243613d42ab407f88ea14140078331064a1234793831504423c3c019921f0856102c043404f820a0bc40b880bb019a07242b88eb101fe055405c839f0166024406c804b031e16b40bb8345009e076c04e933f23a6400428286ef09b21e3417187a30f820f2c3a380bd1e9a12341ed8337062a01fc78740bd9a860edc178800f06260c1c1888f0f06363d741be91c31e4e089c03a84f5050d02760c780cd1d62055406c804f03b6041c07f809102ee09541a2810505e205c405d81c901720e7c0598d430cf602f47a68313060e0c447878f5d06fa0d241bf811b07961d1c3a4859f076e0c6c09781e30dde514449b809d03b904be007816b031e1e9c3d087c50e1a470c2c48f271b92089c0eb828701e213d4654411b86221c9c53940bd820e19ec08282f1019a3ac407f80b9073e02cc0c7833107b6123418a826b0236095419280bd2191013e08380cd1d6203fc048818f02ee0954082815501720e7c05980d900961ecc3dc895f0f3e030c0f180150cf60b8c02786ef0cf63d34a288313013200f47874105816602e408283c7001e44c41e0848c809f0054171804f07b6419c8789548820b02e40668eb102e202ec0e4812f01fe024406c818f0b4611d48e981050f1504be0b880bb019a072475880ff017202440c785050b3e078c3d081058f5a05dc1a283ca819b02e40e184291f0d02e605981710176) (q (ReplayFast.packedGroup 6 0x25e0878107013a27f40968a11012e040c500813785c20dec13e4097825a025a081c1032abe27e2081c12d142202744fe89ff2876040a04ec09d26d227e2097d1f504e902763308103025a28448ac809d140104b6958810e82074b0450640218042040a04ac0210129048e0108284823700842e8400b8042002a08ac02106090446010827e821b0084091410980420b5a082c021079d03de0108d4a81eb00842d540e9804224fa035c02100d5037e01085dc81ab00840d840cd804225d2064c02112e5031e0108962818700844ab408980420222038c75900e102f65998f7880e72ccc7bd40718cfe443c85b84c725721f9c3a384ef0b4a01be26d830c80db0e2c2d2405981160c6202ac39106e90066335801880a7191c34740238cf20acc1ec8af480430084061929f12110086010802311ae0de406380c3121201bc036807100e6234c02988c10726233419983cb288e23fc10a810680a7234c010802311ae43d43fe90d70fba22cc029944711fe0fbc083405391a6031c1cf8059121a518448287df212e23fa011c0c701862424037806d00b201c403983c707220e3c486810711a6230446682bd04a250ec20980bc8043031c0118021203622ec064806d00e601bc03888cd00a60154469834306660662064c8bb018e030c484838f079a030c484805500a61d5416440c7818e008c010818b00a6015458095171175031e06388bb28d2030c484806d00e6032448280cd121a167c2d088f3000a13443aa95c6819b01b4039806f00e2030c4849337119a557c460943b11a5032606192c11211031e02980551602063c4b740c391e6158c47540bd91fe1f7c48240b98cee0e0a05ac66d2a7902ce37887550e0d02a615e8a2881470b0c08340a184ca16bc7c04045aaee00beabf800d801a011405190230146011400681f1014200bc2e6856507d22f0a050cbfd0ace3092017c04501ea1a1c2d08451014607c40178bcb27c20e7c37c8045001a1c6478180c30152175c5eb8c0118860b8c12a84d7014102a64978f0308a202a432e840305a60c84127955101662a0c60291cb166902ce5908389057a02cc09d827f08262dea059c21907120af42e78f208147011400680c71879028633a86ed0432170c8bc84090fb61652017c045001a07c42d086870e32030c05986f706ae17d40508b7317ba2eec60f8c0918921c5417186ef09aa170436e888b20221fec59c892f26de3b840178b9306f2028a050c045001a07c40508045016617d400683e9016a2d745d39433183902d602280b30bea00345d884d50bae1842059c00d15b2011400681f1014202d40598567182902d61bf8ba3180a2d4ca1982150276300419982bd170a2c9c59240b38db213543088bb081432f0c2b38bce808b003456c81f1001a01145e481f1001a01142b18bce808b00340f886870e32028456280b3286611442b18045185902ce0068bab001a02c62b18ac48143003452140458cba10145be829908e100362d086870142003400f8a3d0b421a1c050800d1652007e161801e805f114405a401f86fe192438a866f04aa0e8c017871f0d5e1acc00f830901761ff442e862529a2113483e402f84aa19bc38a88a311361f7442e900b2786534435d80bb096a5222006c0a10b421a1c0068005005e1d2c0fb839f0e7e29143378255058629cc171804515aa2ac4844820b0dde08441989450808b0b0ca62860a805f0094006c0b927c20e7c2d086870df2028438c80c308a23c0c0668409083600bc006866501660c8412f828512ee040c2ae854b28ea278c022837b167e2e445bb80a5171901163328321049e0d4c3fe90d5008a3adc1618b7116d619a4a5e404581620a342e495a8801b168434390b3125e3c0c0178229019a02e406480c327c20e7c05081f105a6442400680d504a60df4022839b01be1c0425e824d1ffe07b45a280bd04e5037e1be80f6808b105c2d08687125e3c0c37c81f1008a050c04480f719a60e5a06acb0f166e2c6418180ae805f033420d85a10d0e02e478180c908a2030c37c81f10e3200ac01780d501d2442406f90e70a56040c1cb861b01ed040e0d8831a81ef3d642d98f5681d3199412d832081bf168423740d585a60a341fe85c9259503362d0868701723c0c622845101864f841cf86f901421c6430482932b7e12d40df85390166442400680cd0ad22d52066c2550cde313c349844d10f212cc3eb841881932ecc5b48c3b014a30da05cc5a10172030e02980592b7d02e638c86870b421be405c80a988a224bc054865e817302e405040bd8f9e1f543eb88852786534405d84b5131102e688480b9148a2b542cc813b14e502a6054825f04b612f44bb40b9883e44fa051d59104fe028a05ac665064102ce332832104be04b2051c25f01460a12057c6ed058623ec2af88650c2a09da050c1f101422a1a052d3a710b22462051c3b70ffd028605081f100c502860f88a7e813f35c4381409d8cd6192c162825326da0df410f887906b10266008830c812b11540148285016a116a043c6210b8a14d203cc3471ded00d694f80790cc6152c8b380350e2e0e54185830080f3152c8b3929f00f216a401a87170dea0c041db830b094e0e5431584a10836126c142832080f301e43a2908e81070af4007407f9c2a064c77340798df21d5403c4035806a1be41a8807f06ba) (ReplayFast.packedGroup 6 0xfb4186406194d61c6c0008ac501661bc4030839f078e041cab68a55040a51fc56084c9014a2b0c3418075067e024ca2180f4812750b411040758de213bc38d838d05ca01645a740618166454452a8a6b00022b140a081068003041c0bd8001159202cc0308a55026629aa030c07514fe0b940008ac90cf205ec0c7801101662ad42b2945f17f222ac3b3927b1582229c1bc929729cd000603a8a7f00e22ad403a8a7f14d6295419980df15820b7c0308a230cb205ec0c7871b216a19fc12e800101660e1c0ba86f10eb21f9c00880e71552166c54880bf0aca2fe418084db0126079c704407580ea0d140bd818f05f501d612a80b306fe2b2433c807482f700440c28bf9030629fc503801d02f6167454882dd15922ad4059848b046e226c0d64185956a15940594183803a2ad400880b30e36060c17283010aca2fe20c1ca0702f60b74564801d14d61ba42ce8a910cee15c452a90bb140e29ac0bd82dd15920eb40598ab5140e00740bd859d152215c42b287e305be1b6c16e8ac90dd219dc2828739115a1fac1c38333065a318417f417b803a05ec37a809909b62c6c0bec4ef09c905ee85a8ac914fe2ad400880b314d624d4560927b054d05d6108821910ce2b0a0abc4f3037a089200bcc39002e2a0206dc04914a902ee0c681350b22103406d4049a44e226c7f4803da8c219ac395818b020e0ec48c581750529006601e8019009221e47f48182809300f40248097004a00f400c864b058a061405a81070a2e299c3ee8a8d076209e44408211056d006601e8049003a192c16286e70afa16ec00c4049807a19ac1d98049100a3fa415c4049876600f405d804915620e2428b8b0502fa1b5c54b90e1155501261d986e7009250ec0ab817d03aa05ea024c0bb009229cc1d9866b2b6e22ac3b388af21aa1efc32582c50dce164c00c843d0712489c45383e104e207440e9823f067a1fcc41685ed217905f61c4829e82f70ecc33595b7115e1efc024864b058a1b9c2c98019087a0e2458283e104e21ac435981d103a608fc0bd88d120ad05eeadb88ad0fd61b9c4a2832f21d1055e0c7812f82fa02ca01ec03d012e04bc05d895a825f00f404b83b3025e425c4598809058a1a24395871d07120f841988198825f00f404b812f1e060754561412f825e055c0bd8a76825f055c01e80970cd60e0c097417b82ae00f404b871b14c650ec52682e506022a2c5478565025f066c05dc1d5002100f60ab864b058a19ac0c781a1115e22ac45987bf0fba21747fa880905b602ec0bd8f0311b600f453b8a630e3650ec526810705ca0c0412882b5151604bc547417b82ae02ec16d81a1116620244558ff5115e21743ee87bf031e192c162866b11fa00f4541871b14de50ec52c82e506022a7c55c810704a20ad4097c27b02f6066a05dc0bb034222bc33587dd02ae16740978a6281770684457866b0fba02ec097c23b020d02ee0d088af10ba0b6c335906d096a1f740ab82c514c6041c12882b501763b040d088af0f7e01242fe818f02ae192c1628a6d025e177a0d0c1070cd6055c1d89461052a3c0c531419b95263c0c56a4157820e066c13381570d121cac008875c8337192c162857f016a41dc8c541998dea575a0c5ca672a1e29a2059c011158d012632582c5102602cc43c8fe9020e0ec4a7d889f04221f5c3358251056a462c38886b52b2e120ca308049052902ce43c8fe9020e53ec373818280934254531403985c62ad4177858709b20124166803880cb2aa4032807781862ac2032c0b315661d540c58689020e0b0c032807683174b0455740b381662abc9608ab11552030e2b18aa6816719ac53d818b032e030c5588a1f1822299a032cc5914a200140b980b300ca29ea061c199040a2aaca3f838d22a20b9438d872b020e0f44371817f03022ab437984ef0336030c0fd9007011604320cdc4ef06be49aa0cccaa914f6065c55883ff143e299c49a856715563ff454b419794f6060c4558a671fea43d49b48a1e83172944533818b1562041c33582c32ae24daa0c5c183255622aa0c2c8af03075184533417d83aa025a0bbc177157d05ee2b0801082ef532455241759e0617a20b5c38122da188491b4159a58205620b3c5b90b7638b20afc4df05da0c6a0acc10f011a4a7c0ac92b115b505661c7839102b20f1c1ae8b1114be28b453a86ab05be0ccc030825115a2104c56b865b0e2e0c04576415d880a44a20acc159071e1aac1c880a305a609840af815d02ce27a402580b282cf297c53a82df06660ea40308f4315a2066c82f415f84a2011452f8a7505be0ccc209806115ae2b440fe865b13c10576008815d0aba32a20aeca7504b22a520acc38f072228545168045142e0ccc35582d301460ea47a1844108da1d5402584d10b1a091a046d29f02b20e4457286ab06f2028c0ae864b0cd60ec40ab815f118e29243749461103a1094457833706721efc3ee885d2ae6434ca68808d087a081a0afc25106f250ec53480110aee462c45787bf05fa1f34536415d8cd628549b58a1682b32b941c88a2914b629c452186e90669043e08792c11541043eaaf81590eaa043a0accaa503961a24255410f8d12043a09ec59f0279055e34482c500ed04f60c3803482771d548c9410f8b9601da081c649020621ec2dd94d082070dfc0d540a7814e061204ec1cf0049)))) (q (q (ReplayFast.packedGroup 6 0xe021803b09ce003402f80030a0a00547da801d1f5613e47dc9099087624e200ec0151f6a000c021800d009e00ec27380071d960554026805d1f7205b428e85491f5a16ec1f28050802b000c021800d009e00ec27380071d96055407880151f5601747dc816d0a3a15240448fad0456240a00ac463009d000e01d80031f7213e47d5801508723efa00ac0031f7205b4027803b002a16ec7da80f10896022411584f91f5600fc021800d09ce001c7658155009a01a440a804b07f23eb41f193a4802b017c00e400380be010c006804f0076139c29d805d1f5604342dc8015000610ec2318fb480bf013c02180071d960644a9593cf1de9000e0038ecb140e000c2d0850b227a3eb200ac04f01323efc11e823904663d7478e8f330516005202ec043001a0fd402e80931f263efc11c82331e3a3ccc1898d1a801b039406c8fb51c4a125c006405d809e00ec27380430b72001c7658155009a4d343dc803f00be076c7d6818f0df654aa027c04f00761c9c2738043000e13e427a8fab000216ec7da805d031e08bca95405d8b763ed42258dd7000e3b2c02e8ef501fe023c2ea87810efa1e8c40587ab03c6012c0bc85051f5a158c2478845048a001456c405d9ad63b2471285f10f02202c0258fad0a3a4e4c379806b24360da42c24051886a0fe462f880d045620a404484c501de0b1c007403b8076013e00f8fb8807700046b5816d0b763ed4225803a80873ef42d780008077203c2a6403188c60b046eb401181ba02946eb400d81ba03646eb929d1c49001e00080070b5e3ef2003c00d07ee001c0e088b6800f4e2c77a8169000e38940c980111f5a014473a815b01f600c43168fa707ae3d740058fb527061e343cb811705e2447a018d38b1dea38940c988e91f4e070c04b4011800e35ac00885f302d2001c6b583eb0292034a008c6ff0695003600380db00763eb400693671dea239400880311c4a010c0ad80b28087076c3d9895f00850046003800d26ce3bd4472862d1f4e036c7dc816303b61ecc4af80111c4a024441080c11eba3ccc12592a12a2100460e08096801b00ec7d6800701b63e4c0b0800d1f72013c05f84a303824d3c2c791e9289a3eaca798fb51bae004402e80e0817f00ec7d6800d1f72013c00380db192e4b5c008400d9f26058401d8fad000e036c9c58ef5001a076c3d9895f00623894021d1d308ea56f2018c44503824d6c0189362801b4e2c77a8445000e063c0c99363001a389201dc0430076063c45b403b80763e4c0288e7502b6036c0ed87b717f63efa01dc04327163bd40288e7501f6056c01d8169000e036c47281db209e1ecc3dc84e712be4e247da8fbf270623d42a8823d1c4a08ac7998f5d24122e3a028c00725ad010e00392d71f7210c4028800701b639d400893671dea239496d82f10085004604c8fb91cea00ec0b193fd031e548c18c8042800f004405f85211f7214b47d680db0b723e4c73a8fb90862058c2828006802302fc73a85211f7214b47d684310a0a036c071818f036e070c77a8fa702a203ec1eb90991eba0044a79854281c735ac2bc40bf820214a42978d6b01b614142908fb90a5a3eb421880bf08a6139c310818f0b7224e206dc0e501ba03647da8dd71c62389205fc1650202051c0e180d281674b5c73a404f8876013c8fd8fb4814b35ac07280e301b23ed47ae8e2526ee199414084eb253902667c98093847e3efa03ac16f0aae14747d684331f7d013e21884371f5a0f9c7d5404b87ca10b41fc404781e2022200fc5b9000100461258010800f00ec2768541182620e441e8007181a42f419d811c8023111c0798046801b00c49ad4001816600440008ac50c92012c53f8075020e007c0068a91046a2ad200fc04b009e025c04c8107009629fcacc87fd003e288c86b88a5008602cc0008ac50022024a00fc7dd009629fc08383bb007201d40598001158a45d454886870b36007a049c8a72b622b0436c8092809f122c0594039809629fc0598aa9003a013c1bc8a6b0dde029456086d700710296025804f00220e6c5938042809f00740128075009629fc0598099030e029424583a5009d029600e8aa9156a161c0258025030e02640218a6b04623a3204cc04b171101d60258a7f00022b140598ac900ea29ac1dc848b13e101d65358001158a2b2433580110086012c53f80b3258630444558a230ece01d4560811301273ff45fc407580022b14564804b14fe4b0c45686e905c602cc38785c10dae222c2ad8ab48087012c53f810714aa0b8405986db002253d40008ac50c920e8c021404b8e36012c37a80a50131018637a84db02f9012e0088025009625048b692d709fa0c32025c0b30022012c5fc86d900ea2b240008ac5000a1bc4535801d155204d40308a23002202cca7382c50756024c853839d06622d3c277404b89ce009455a807500962b22052c4db0602152c462815f09de12b2025ca6b025a0eac0308a2300022b14162801129ce012c38d80b311da23c4554816b026a1bbc26c858701260e749368ac1114e43f44508339066e074c418851321d61452049c2d31d4901d60308a2300020064562406180022b140598061159201d48a880da80eb01845648001158a02cc06d8061040a2b04000801115922b143358a6b0dd20e7c83782e5115e435438d8107274e2b0c37983d1004a) (ReplayFast.packedGroup 6 0x4da404980010aee0154035828f14f20b8413e810680ab1584087403384ba0152015d47f0302046a006c03300560032054caaf01522aca05fc4c114e902e69b58a6081670b8c10c867520d502be49e911906a9013e3ad804f0bdd02ae1dc94271fee21fa054c019143d027e0258abe813b001c04b408b9fd61cd2044c1ef015d011e5a68b6f089e10342c18847258d010e023804280e351e41e983d71e8101be0cf81951bf101660ec81a3033e3862026c6fd0e02016200bc0171439002e005804d0d5101b66f78a06809b01bc172804d01561c0a026c00b0596412c038804d00da1c6c172808b0de20f440de809c80e3002c172807080df0b94005806f00e30b2c1ba406f809a248c8ff406d85ca1c6c37a8301063603340938500809b0b94026867f0182002c03682d10cb21a82036c04d0cfe0b9403680c100de412c005845d063a0f1c167943d041101be1b687e680db0b9418e800b00da0dd2026c2e5063a002c026806f06e90136172831d00160134825806f8c6e01b622e81e0809b01b4026806d05ca0c6495c871b00de1bfc18d406d85ca0db4036807105ca0c6408f8acd015101c60388acd05ca0c7418c92b90016063c9ff83bd004a219c28686ff061e041c2f384af013e0f0c1c483f31c66035c6ec407186da0b9418c800b00da2bec0128afb023e2b341348a0680db147c2d34047855a38341548e188017002c036834100e2561402340718eb2264a036c109067e002cac2870b0eb20432023c10d00170b9438d844b008e01c418c831d02de002c124808909961c04ae4904b129a0f44036910e80e30b940b68071018203a2038c0b30dfa01c4023894d2a2502ce172871b011501c6172871b22a2412c04586ff0dfa0c5c05995c8808f0b9438d804722a2412c8bb82630172022c903826d0dfa572437f80708173011c8258637259a454417280c4808f112c1728047099e02fa023c0cf06da112c0b680b90cb20414a1f82a303fe011a05cc71b05ca022c37e86ff017202cc18b40cf88960b9438d947f06ea496431b864104c603140b681270116203c09084f9282603dc90984cd0392486c9c940c586320c74005824904121c049eb40c1849622c205fc111063102e617280b9022a0c6205cc2e50e36022c37f848c816703cc94c40af8736000a052c399014902b608382db075229d203cc49f00f102ae36083010de20432054c269012d028e12e860080e305b481a84990402174a00dc01b17d615cc5f2401b8af615d460740178002005c00d85631455006e00d92b11459006e000801b145600fe2b180168037198494f837921c2289400d86ad0145006e00b80711452198494f90e1003628942e0807114524a7c3308717002e000401e88ad0152456401d8a19032e136401f40a9812602a450f88c50dea12e418040a9944a005c26c80ac803728941bc801b0002287cabc84d9115a02a40558093015b062450b40ab944a17048ac8a19007f00fc50b40a9943e1b9c51280a38d661b7c04991591432478c0834071802e4b0403a8a2a80770c0418588c4802f00ec00b805c8077288400b8abb0c96438455b8071157e1d5455e803b0dae0a94451885d01460002038c01700972aec00c8a20802f288400b8451098e539485780ab156e4b043c2403b86f20e2494f8abc802f005c9608abc802f28843288a8f00e22afc33b80b9071229f438d803b002e49ec1808001156e012c553403b9442024c36d803b14d101c65108757157a01c41c48759000501c61cd80710739028e51082c5016a07545478045012d02665be8ab681230fc4049408f811e024452f955f142a00649608a5a8127024c000406180c22c6a049c0930132292c0518a5b0122297c00c955f142902660498a5b0122297c04c8a5d007a00644558a151fea198c39483790151024e000809325822972054c1071dc22922052c5470005028e0498a5c8123026452e8091211d026600080938ac6294a048c755011f294c52e80758ac60002035c561000101a6378870280bf571c503405d85a6003c028c107014602a2027c027009b1bd4381404b8dae04a2021cf391ece0aac713403f8e2a07e201dc6e929e100e61d480ae80631c5c467401d8e36171a00ac10b25c5004e1798ae08023051c0a684e30216154a006c0d500420fb40f280c88007000400183f6800f0754000400380063ed42dd80008007003477a80071d96000c73a81910002025c2d78fbd00223e4c1ea80131f4e07147128091002a13c40188faa802b003477a844b000600042d78fbd000e3b2c0c8809700223e4c1ea8fa7038a38940488e7502a60694192848d06663ccc07987270b16090c2aa82a68023112c0068003000216bc7de80111dea001c76581911cea03e40a9816f0016003c7df823d002a03c40768dd70b6e389400e803902321e4c15e895f125500e62d78fbd000e3b2c0018e7502a601342738075019d007607c80ad0ac247b200ac0071d96064404b89531e660f5c7d381c51c4a0aac083400d801a14140018e75000e3b2c00a8c61003a375c23184f11f5500760038ecb000639d407c815302721e7c3d987a10e1a17c47128ec9018a3ef200ac0071d9654ac0ce8ec91f7900360068ec90896001ca958097037a3e9c00a84e708d623a200acfa7000e3b2c0018e7508220c8c7c9800b0b0900367de85af0071)) (q (ReplayFast.packedGroup 6 0x2fa011c6490c8e00ea00cc019005e008c05c402f81560064031812f0eb200bc03d800100ee12ec04f844f0ac2021c870803b0b82191c62781068033000405580190de200dc03b874b006a001438140358156167c097401980c60294055808d0156006402986f3010600e401a8076807300e42fe80ac807300e40834053815600040398063074e0b8c03286e70afa1cd445687eb0032008c03b8053097601ec3828b27066200ec57a821103fa020c371810680a70e9c373857d0e6a22bc029807b164e00ec2e0864700b6041a056cb270075014e17183a70e6a22b43f588af10ba1c141988af5164e084401d81fd00a6020a032c0ab0002019415f80870ac2027a055c0010156008c10640ab80c6040c083408998ce0002011c0370eb2041c2fd806304aa0224039808d0cf21ba484e82e320ba22bc45687dd0fd602cc01187c301050226000806301120dfc0008ee121ae229445988a70ace4274552927b15a102260318a750156159c93d8a64806f006401a8089216a1f9c083806301fa0f24046807b0b3e01943b680370105022606f81070002018c0448563156d0226a198c3e806b041c03183b50cb202241bf8003006a2c9c0558ad1286629d2055c37f04aa0d3433c864d20ba29b2044c25500e6023433c86e9213a417445788ad0fba1fac88280b30105018e0008063011101fe510809b002f159400b4047808e2d72038c07115fd01be037807e80b301640508a0680e3303c5b18beb017630ba027c04f015a02ac0388673096a42da006c71b071a0032066c38d012502ee10c86750175006e5748005216a006c6128131182900fe000803f017d012e025856316c501b6230806c802b005423440a5802a0292064c01529cd031600a8370817f005418640bd802a0a9a05cc0150eb902b600a8bb8815700545d640a9802a2d7a04fc0151579026e00a8a2a811b0054539408b802a2ac2044c015150d021e00a8aa28107005456a407b802a2a4a03bc01515b101ce00a8adc80e300545cf406b802a307a027c0151775012e00a8b72807700545674035802a0e62018c2a10249002e1c6800a803f005403b40198112005600c8015000228842b08015002e006600c8031003e4ac4552401fa56200ec00c8031003e2acc02580351511012e01d8015068a01aa01dc019003e1c5c0258ab300764a7a025c01f009e000426d83510df213bc2ec813d2ad5006600c8015009601ae1ca929e809701ac0258019006200d694f84db0dea23141b28159006901ae395801f002a4b040544019803e0064027c1cb00c9006600c85d900f6012e0008031002a2a64087857714f251640558a648063423c3ad87550002158400a809e804f01cc2d980bc803f009c041804f003d009e3aa80ad003d00864138486803f4ac400f8abf002a4b04025401fa11e1d5400085b9003e1b9c00085730ce220d49608027002a42e40358017253e0de402880190e6a22bc3ee801501160cc408382d30cf227542df8a70803f423c96080010ae6009c282801515b628b4162801f092a2b6c33080150e2e4a7c0388f671eca168c37e815d1ed22b442fe8ad70d0a07f41b193e9006241041ca848f083a48c4680820301360082038c01505a5009e0008071002a009c2b08016804f01c400085612582009c00086610e520de4373857d0e6a22ac7fa80b9010e0d8404640878c4600640438a848173009c960800100e219c43b580190cc21ca41bc809d0dce15f439a88ab1fea4b1c0b88159150a094c043d0c914e101c601380010afa1b9c39a88af0fba005402581eb1572288408383ef14d1009e0008027157e01c43aa90b50e962aea038c027157e01c4041c01525820b4a038c745002a28840418106804f009c95883cb000205c404e856102b1009e958802680ab0f1c04e40278002158494f802715120d840ac809c804f000494f8379002a28b426c857322ae094c3fe880110ba186401392c115b5009e2dd906c802b557c9b4801524f21d6c02a8663061e024c0838027058619bc394837900e202e45444071826e02fa027c3d7001d009e00a8055061e009a019c07107b60f5426e402795b604dc5424015810e557c1e580c50192021c00a88452abe4da42fd803313860004013846d0882108c0f5902f09e5009e06280c9010e005442294bb0065005600a80330d8e1b4c33180270a6d0056043955f26d202742fd80c9018a024c0008033028a050c97081c3009e14840e080152762033408380cf08da110426884f2819f0bdc1ef87bc819b447ca5d40c9810e557c9b4809d012600cc36986c70256032406686630066471c013c0270e51033606295bd010e557c2fd80010796115a062d369013a167409580872abe024c01986d30d8e0314064c5330a72009c0a29193276217ec1e58701002503169b48087013a1674aaf8033018a1b1c38b8789134d031620d809d0b3a021caaf80330d8e4da43318717028a048c3c483cb093a0732043d58b013a167c9429369000200cc33187550276153c013846d15f6124482440358e2e021c01a8518806700cc02ad36902e61d5415d40338e2e0c049b4809d0126015454c86e100664b0455d4033a6d2024c38b86f50636134c55f8711007a29a445688ab075a0ccc37482df0fd612042cb832b14fa2adc1088033138a031202ac05502ed03160c080c880ab) (q (ReplayFast.packedGroup 5 0x51fc09f800f04ba00ac00887450e86005400b801306e9005e17582ed01e90046a3f91b5018a1574a5d4005801e0024169825d0022011400080170036147c148874106ce113414483790056167c002817f2a4248a4337815702ce0abc00e8849017e158c04c401d8752023200dc011002e003c3a0800905a605fc17580f4802f00240088045078e4674378884b00520072009c55d04490046004800f005600443a2874306d600540098000802b0b4c29892288027089401780048023002400782d300220a440098017017d004e378871b0e820d9c2649454802300248ce800f0e361bc4169915109c23a1c12e836f205a04fc17680110e8251541468097075e004a008c02b26e200a4914800500da025c0128092801300ac161800f0de21c6c0108011002a1d1404080090992548200ac0110042063c00786f10e36180c0a58473223201049b8836106d6083c05180150192013401340118042063c38d801100ae02840004011801e1d14010818f116e004403790a3205a4f8400080851951004600d93e101a201f4008401b829a053c03e801a8043008404b83c70062454401f40318002011401580930db619bc2b1803109762a3a010c097078e003c01580210e021574019402180020f1c022802b0cde1bc438d808d07523d9403d809f097615d42278f631ece02142cf808b0a7a021c87085c700463a9ca68850b0041003e02a800e805b19940164031800e0ba2016c02d012900ae55d80b100ed00a63b993e1017e136c304854b20aa13ea012ce1f05ea3202009c013063e024a007c0290de21d3434387e7006a003c8ce9229005600c401b95c7004900de02f80af232e01e2015c7e7005600a40028036806b00ac3f38029006a00de0358c150ac6303a01ac02b00520b0c0548b5b0ac62d62018c0eb247500ae03486f121ba00a43a686871ae2001429d8031000200ac3f38035006e10347e08f3f24ee08642b1804e806f2e741d48f3a806b45a43824031a1ba1f9c0148069000a2b4a015c02900560014034402b8fce012c5b34029a30a167c04e401b8052032a001c0070005005eab48017091248d403386f126e242d404280170e32132427b8030802f55a437893712232199c31b8719099242d43b9817108f2005c25a9229010a374c01580050036089c5388043008e01c2015d119215a0164384818706de0d0c1c68050802f189c053400b914a22cc7f9400780320e1c1c4837f06f2023c5408007012e00d400b851f006e00341e3871b00020c3c086804d0016073c2c080f301820b62006c02b0dea003201bc38900fd005e00c838904ba005c5104035a2a201fa017c71b0602) (ReplayFast.packedGroup 4 0x2809f000a00240398001000e026c0018577020e19e41d8918b115e1f744ea8211011a0fbc00780828013000c0048018800f00640028003000e01cc004c01d0139001e0038005013e000c395825d0e3602f400985a3057e0c042a58017018d001e002809f0e26097438d8003002a01cc05e800100c215dc00f801100261b9c26c803b00f6113cac788ad11564234963817128fe02440464005800a000400480c2800b00fc00c825d00021c6c0018005002601d45474005800a000c2b1907f1156001c3b388a70ace2adc0088a988013000403a8a69000a002404e801900ea000c510800d0126002c108800f15720864083400984ce00fa002c09d0006006400e80888007002400c8005020e006c011802114ea000c0a080cc8043008c00c80090042006a011c02500320014004801b04ba041c38d8073007a0b0c457885d0cca009c041903b016e01ec01180b50001009e00c800500e600f445687eb011a002400d81070dc624cc01d82050125009600482bf017d008602480cd0005002600c80050011002e1d6800721e61fbc2d7800a803b4ad401540058d12001200dc68900b9005e016802a802b42d4015401389fe00aa008d27b0055003e433802a80131a2405c4005820e000400482d3000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35058 : (runProg 6 (evenMask 217) (s35058,get4 s35058 0) p35058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h87 h91 h96 h102 h109 h112 h116 h122 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35058 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z903,(R (R Z4737 u14 14) u78 78),Z903,Z903⟩,⟨(R u102 Z1749 102),Z5775,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2672,(R Z6931 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u68 Z170 68),Z3830,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1105,(R (R Z4820 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1986,Z6046,Z1986,Z1986⟩,⟨(R u117 Z2835 117),(R Z7171 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4034 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1313,(R Z5036 u112 112),Z1313,Z1313⟩,⟨(R (R Z2187 u110 110) u122 122),Z6390,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u124 Z3097 124),(R (R Z7397 u64 64) u116 116),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z639,(R Z4346 u91 91),Z639,Z639⟩,⟨Z1507,Z5368,Z1507,Z1507⟩,⟨Z2411,Z6630,Z2411,Z2411⟩,⟨Z3375,Z7679,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3683,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R (R Z4760 u14 14) u78 78) u109 109),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1813,Z5816,Z1813,Z1813⟩,⟨(R u53 Z2734 53),(R Z6990 u116 116),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3876,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1125,(R (R Z4864 u14 14) u78 78),Z1125,Z1125⟩,⟨Z2020,Z6118,Z2020,Z2020⟩,⟨(R Z2906 u116 116),Z7221,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z476,(R Z4124 u87 87),Z476,Z476⟩,⟨Z1346,(R Z5149 u109 109),Z1346,Z1346⟩,⟨Z2222,(R Z6448 u64 64),Z2222,Z2222⟩,⟨Z3199,Z7568,Z3199,Z3199⟩⟩,⟨⟨(R u16 Z714 16),Z4418,(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R u32 Z1554 32),(R (R Z5465 u91 91) u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2447,(R (R Z6712 u64 64) u116 116),Z2447,Z2447⟩,⟨Z3424,(R Z7730 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3733,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),(R (R (R Z4779 u14 14) u78 78) u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),(R Z5852 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),(R Z7051 u116 116),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z302,(R (R Z3980 u14 14) u78 78),Z302,Z302⟩,⟨Z1189,(R (R (R Z4883 u14 14) u78 78) u112 112),Z1189,Z1189⟩,⟨Z2050,Z6190,Z2050,Z2050⟩,⟨(R u121 Z2935 121),Z7250,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z523,(R Z4198 u87 87),Z523,Z523⟩,⟨(R u124 Z1436 124),(R (R (R Z5215 u87 87) u91 91) u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2264,(R Z6491 u64 64),Z2264,Z2264⟩,⟨Z3245,Z7633,Z3245,Z3245⟩⟩,⟨⟨Z749,(R Z4630 u109 109),Z749,Z749⟩,⟨Z1570,(R Z5544 u112 112),Z1570,Z1570⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6820,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3491,(R Z7781 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3784,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 Z1962 102),Z5978,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z7115,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4012 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),Z4907,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z6262,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2956 57),Z7321,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z4272,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1476,(R (R (R Z5285 u87 87) u109 109) u112 112),Z1476,Z1476⟩,⟨(R u46 Z2349 46),Z6546,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3319,Z7653,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z843 65),Z4686,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5717 u109 109),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6891,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3550,(R Z7847 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3619,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z913,(R (R Z4745 u14 14) u78 78),Z913,Z913⟩,⟨Z1765,Z5784,Z1765,Z1765⟩,⟨(R Z2690 u60 60),Z6961,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z174 68),Z3835,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1113,(R (R Z4825 u14 14) u78 78),Z1113,Z1113⟩,⟨Z2003,Z6062,Z2003,Z2003⟩,⟨Z2859,Z7179,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4044 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1319,(R Z5063 u87 87),Z1319,Z1319⟩,⟨Z2196,Z6402,Z2196,Z2196⟩,⟨(R u124 (R (R Z3102 u116 116) u122 122) 124),Z7502,(R u124 (R (R Z3102 u116 116) u122 122) 124),(R u124 (R (R Z3102 u116 116) u122 122) 124)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4366 u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1515 32),(R Z5398 u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2415,(R Z6650 u64 64),Z2415,Z2415⟩,⟨Z3382,(R (R Z7687 u64 64) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z4764 u14 14) u78 78),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1817,(R (R Z5822 u109 109) u112 112),Z1817,Z1817⟩,⟨(R u117 Z2738 117),(R Z7008 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z225,Z3881,Z225,Z225⟩,⟨Z1134,(R (R (R Z4869 u14 14) u78 78) u112 112),Z1134,Z1134⟩,⟨Z2024,Z6134,Z2024,Z2024⟩,⟨(R Z2910 u116 116),Z7230,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z490,Z4146,Z490,Z490⟩,⟨Z1358,(R (R Z5165 u109 109) u112 112),Z1358,Z1358⟩,⟨Z2228,Z6455,Z2228,Z2228⟩,⟨(R (R Z3209 u110 110) u122 122),Z7578,(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨Z718,(R Z4558 u109 109),Z718,Z718⟩,⟨(R u32 Z1558 32),(R Z5479 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6736,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3430,Z7742,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z88,Z3739,Z88,Z88⟩,⟨(R u68 Z1010 68),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),Z5858,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2755 53),Z7085,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z322,(R (R Z3986 u14 14) u78 78),Z322,Z322⟩,⟨(R u32 Z1202 32),(R (R (R Z4888 u14 14) u78 78) u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u102 Z2060 102),Z6206,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u121 Z2939 121),(R Z7255 u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z541,(R (R Z4222 u87 87) u109 109),Z541,Z541⟩,⟨Z1453,(R Z5234 u87 87),Z1453,Z1453⟩,⟨Z2270,Z6502,Z2270,Z2270⟩,⟨Z3257,Z7640,Z3257,Z3257⟩⟩,⟨⟨(R Z753 u80 80),(R Z4650 u112 112),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z5562 u109 109),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6828 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3500,Z7788,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3792,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1087,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z1087,Z1087⟩,⟨(R (R u102 Z1971 102) u110 110),Z5994,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u53 Z2807 53),Z7119,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R Z4936 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2143 46),Z6282,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z3012 57),Z7335,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4287 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1484,(R (R Z5296 u87 87) u112 112),Z1484,Z1484⟩,⟨(R u46 (R (R Z2370 u14 14) u38 38) 46),(R Z6566 u64 64),(R u46 (R (R Z2370 u14 14) u38 38) 46),(R u46 (R (R Z2370 u14 14) u38 38) 46)⟩,⟨Z3333,(R Z7658 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z854 65),Z4702,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),(R (R Z5725 u109 109) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,Z6903,Z2634,Z2634⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R (R Z4750 u14 14) u78 78),Z917,Z917⟩,⟨Z1788,(R Z5794 u109 109),Z1788,Z1788⟩,⟨(R u53 Z2723 53),Z6971,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3841,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1117,(R (R (R Z4852 u14 14) u78 78) u112 112),Z1117,Z1117⟩,⟨Z2009,Z6082,Z2009,Z2009⟩,⟨(R Z2881 u64 64),(R Z7187 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4064 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1326,(R Z5072 u87 87),Z1326,Z1326⟩,⟨Z2210,Z6414,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7513,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u16 Z706 16),(R Z4394 u112 112),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1535,Z5410,Z1535,Z1535⟩,⟨Z2419,(R Z6666 u116 116),Z2419,Z2419⟩,⟨Z3390,(R Z7695 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R (R (R (R Z4769 u14 14) u78 78) u87 87) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),(R Z5833 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),(R Z7030 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3885,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1146,(R (R Z4874 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2028,Z6150,Z2028,Z2028⟩,⟨(R u57 Z2917 57),(R Z7237 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z503,Z4166,Z503,Z503⟩,⟨Z1394,Z5181,Z1394,Z1394⟩,⟨Z2235,Z6466,Z2235,Z2235⟩,⟨(R Z3232 u64 64),(R Z7587 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z725,Z4574,Z725,Z725⟩,⟨(R u32 Z1562 32),(R (R Z5490 u91 91) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2459,Z6752,Z2459,Z2459⟩,⟨Z3446,Z7756,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3749,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4790 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5868,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u53 Z2762 53),(R Z7093 u116 116),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z332 u87 87),(R (R (R Z3991 u14 14) u78 78) u91 91),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z4893 u14 14) u78 78),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z2081 u112 112),(R Z6226 u116 116),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2943 121),(R Z7264 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z546,(R Z4234 u87 87),Z546,Z546⟩,⟨Z1464,(R (R Z5270 u87 87) u112 112),Z1464,Z1464⟩,⟨(R u124 Z2278 124),Z6522,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3261,Z7644,Z3261,Z3261⟩⟩,⟨⟨(R u32 (R u16 Z764 16) 32),(R Z4658 u112 112),(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R Z5570 u112 112),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨Z2576,(R Z6837 u116 116),Z2576,Z2576⟩,⟨Z3530,(R Z7801 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3801,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1097,(R (R (R Z4809 u14 14) u78 78) u91 91),Z1097,Z1097⟩,⟨(R (R u102 Z1975 102) u110 110),Z6010,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u53 Z2817 53),Z7131,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4023 u14 14) u78 78) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,(R Z4972 u112 112),Z1288,Z1288⟩,⟨(R u46 Z2154 46),Z6354,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7342 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z599,Z4296,Z599,Z599⟩,⟨Z1496,(R Z5305 u87 87),Z1496,Z1496⟩,⟨Z2401,(R Z6594 u116 116),Z2401,Z2401⟩,⟨Z3351,(R Z7665 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z885,Z4714,Z885,Z885⟩,⟨(R u65 Z1703 65),(R Z5734 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z6908,Z2659,Z2659⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R (R Z4754 u14 14) u78 78),Z935,Z935⟩,⟨Z1797,(R Z5801 u112 112),Z1797,Z1797⟩,⟨(R u53 Z2728 53),Z6979,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3868,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1121,(R (R (R Z4860 u14 14) u78 78) u109 109),Z1121,Z1121⟩,⟨Z2013,(R Z6100 u64 64),Z2013,Z2013⟩,⟨Z2895,(R Z7213 u116 116),Z2895,Z2895⟩⟩,⟨⟨(R Z462 u14 14),Z4106,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1337 u122 122),(R Z5100 u91 91),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2217,Z6430,Z2217,Z2217⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7525,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u16 Z710 16),Z4404,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5430 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2425,(R Z6686 u64 64),Z2425,Z2425⟩,⟨Z3417,(R Z7703 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3726,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),(R (R (R Z4775 u14 14) u78 78) u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),(R Z5842 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),Z7041,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z3975 u14 14) u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1155,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1155,Z1155⟩,⟨Z2036,Z6170,Z2036,Z2036⟩,⟨(R u57 Z2922 57),(R Z7246 u116 116),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z515,Z4184,Z515,Z515⟩,⟨(R u32 Z1400 32),Z5188,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2241,Z6482,Z2241,Z2241⟩,⟨Z3237,Z7602,Z3237,Z3237⟩⟩,⟨⟨Z745,Z4602,Z745,Z745⟩,⟨Z1566,(R Z5501 u91 91),Z1566,Z1566⟩,⟨(R u46 (R u16 Z2467 16) 46),(R Z6804 u116 116),(R u46 (R u16 Z2467 16) 46),(R u46 (R u16 Z2467 16) 46)⟩,⟨Z3472,(R Z7762 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3763,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4794 u14 14) u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1913 117),Z5958,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2783 117),Z7109,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z4006 u14 14) u78 78),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z4899 u14 14) u78 78),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u57 Z2095 57),Z6246,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2952 57),(R Z7290 u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4252 u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1472,(R (R Z5277 u87 87) u109 109),Z1472,Z1472⟩,⟨(R u46 Z2299 46),Z6534,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u124 Z3295 124),Z7649,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z4672 u112 112),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u32 Z1617 32),Z5575,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2582,(R Z6882 u64 64),Z2582,Z2582⟩,⟨Z3538,Z7834,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3826,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1101,(R (R Z4816 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1981,(R Z6028 u64 64),Z1981,Z1981⟩,⟨(R u53 Z2821 53),(R Z7143 u116 116),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4028 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1305,(R Z5013 u109 109),Z1305,Z1305⟩,⟨Z2177,Z6370,Z2177,Z2177⟩,⟨(R u121 Z3037 121),Z7385,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4310,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1500,(R Z5333 u112 112),Z1500,Z1500⟩,⟨Z2405,Z6618,Z2405,Z2405⟩,⟨Z3357,Z7673,Z3357,Z3357⟩⟩,⟨⟨Z891,(R (R Z4733 u14 14) u78 78),Z891,Z891⟩,⟨(R Z1734 u38 38),(R (R Z5761 u109 109) u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2663 u116 116),Z6920,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z905,(R (R Z4741 u14 14) u78 78),Z905,Z905⟩,⟨(R u102 Z1750 102),Z5778,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2678,Z6948,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z171 68),Z3831,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1107,(R (R Z4821 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1992,Z6050,Z1992,Z1992⟩,⟨(R u117 Z2843 117),Z7176,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4035 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1315,(R Z5040 u112 112),Z1315,Z1315⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6394 u116 116),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u124 (R (R Z3099 u116 116) u122 122) 124),Z7492,(R u124 (R (R Z3099 u116 116) u122 122) 124),(R u124 (R (R Z3099 u116 116) u122 122) 124)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4350 u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1509,Z5371,Z1509,Z1509⟩,⟨Z2412,Z6634,Z2412,Z2412⟩,⟨Z3376,(R Z7681 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u87 87),(R (R (R Z4761 u14 14) u78 78) u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1814,(R (R Z5817 u109 109) u112 112),Z1814,Z1814⟩,⟨(R u53 Z2735 53),Z6998,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3877,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1126,(R (R Z4866 u14 14) u78 78),Z1126,Z1126⟩,⟨Z2021,Z6122,Z2021,Z2021⟩,⟨(R Z2907 u116 116),Z7227,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z482,(R Z4130 u91 91),Z482,Z482⟩,⟨Z1347,(R Z5150 u112 112),Z1347,Z1347⟩,⟨Z2223,Z6450,Z2223,Z2223⟩,⟨(R (R Z3205 u110 110) u122 122),Z7575,(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u16 Z715 16),Z4518,(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R u32 Z1555 32),(R Z5469 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6725,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3425,(R Z7731 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3735,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4780 u14 14) u78 78) u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),Z5853,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2752 117),Z7056,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z303,(R (R (R Z3982 u14 14) u78 78) u87 87),Z303,Z303⟩,⟨(R u32 Z1191 32),(R (R (R Z4884 u14 14) u78 78) u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2052 u38 38),Z6194,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2936 121),Z7251,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z526,(R Z4210 u87 87),Z526,Z526⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5217 u87 87) u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2266 u60 60),(R Z6492 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3246,Z7634,Z3246,Z3246⟩⟩,⟨⟨Z750,(R Z4632 u109 109),Z750,Z750⟩,⟨Z1571,Z5547,Z1571,Z1571⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6821,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3493,Z7782,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3786,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u102 Z1963 102),Z5982,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2788 117),(R Z7116 u116 116),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z4014 u14 14) u78 78),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u57 Z1248 57),(R Z4914 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z6266,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2999,Z7332,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z4274,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1478,(R (R Z5288 u87 87) u109 109),Z1478,Z1478⟩,⟨(R u46 Z2351 46),Z6550,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3323,Z7654,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z845 65),Z4688,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,(R Z5718 u112 112),Z1659,Z1659⟩,⟨(R Z2611 u122 122),Z6898,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3564,(R (R Z7852 u64 64) u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z914,(R (R Z4746 u14 14) u78 78),Z914,Z914⟩,⟨Z1770,Z5788,Z1770,Z1770⟩,⟨(R Z2692 u60 60),Z6964,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z175,Z3837,Z175,Z175⟩,⟨Z1114,(R (R Z4849 u14 14) u78 78),Z1114,Z1114⟩,⟨Z2004,Z6070,Z2004,Z2004⟩,⟨Z2871,Z7182,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4046 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1320,(R (R Z5065 u87 87) u109 109),Z1320,Z1320⟩,⟨Z2198,Z6406,Z2198,Z2198⟩,⟨(R u124 (R (R Z3104 u116 116) u122 122) 124),Z7503,(R u124 (R (R Z3104 u116 116) u122 122) 124),(R u124 (R (R Z3104 u116 116) u122 122) 124)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4368 u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1518,(R Z5401 u112 112),Z1518,Z1518⟩,⟨Z2416,(R Z6652 u64 64),Z2416,Z2416⟩,⟨Z3384,Z7688,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R (R Z4766 u14 14) u78 78),Z970,Z970⟩,⟨Z1818,(R Z5823 u109 109),Z1818,Z1818⟩,⟨(R u117 Z2739 117),(R Z7021 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z228,Z3882,Z228,Z228⟩,⟨Z1135,(R (R Z4870 u14 14) u78 78),Z1135,Z1135⟩,⟨Z2025,Z6138,Z2025,Z2025⟩,⟨(R Z2911 u116 116),Z7232,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R Z491 u78 78),Z4154,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1363,(R Z5170 u109 109),Z1363,Z1363⟩,⟨Z2230,Z6456,Z2230,Z2230⟩,⟨Z3211,Z7579,Z3211,Z3211⟩⟩,⟨⟨Z720,(R Z4562 u112 112),Z720,Z720⟩,⟨(R u32 Z1559 32),(R (R Z5484 u91 91) u109 109),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u46 Z2455 46),Z6738,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3441,(R Z7747 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3741,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4785 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),Z5859,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2757 53),Z7086,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z328 u87 87),(R (R Z3987 u14 14) u78 78),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1205,(R (R Z4889 u14 14) u78 78),Z1205,Z1205⟩,⟨Z2066,Z6210,Z2066,Z2066⟩,⟨(R u121 Z2940 121),(R Z7256 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4224 u87 87) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1455,(R (R Z5261 u87 87) u112 112),Z1455,Z1455⟩,⟨(R u124 Z2271 124),Z6506,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3258,(R Z7641 u116 116),Z3258,Z3258⟩⟩,⟨⟨(R Z754 u80 80),(R Z4651 u112 112),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R Z5564 u109 109),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6829,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3501,(R Z7790 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3794,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1088,(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),Z1088,Z1088⟩,⟨(R (R u102 Z1972 102) u110 110),Z5998,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u53 Z2808 53),Z7122,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),(R Z4937 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2147 46),(R Z6286 u116 116),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3013 57),Z7337,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4290,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1485,(R Z5301 u87 87),Z1485,Z1485⟩,⟨(R u46 (R (R Z2372 u14 14) u38 38) 46),(R Z6568 u64 64),(R u46 (R (R Z2372 u14 14) u38 38) 46),(R u46 (R (R Z2372 u14 14) u38 38) 46)⟩,⟨Z3337,(R Z7659 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z859,Z4704,Z859,Z859⟩,⟨(R u65 Z1694 65),(R Z5728 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,Z6905,Z2635,Z2635⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z922,(R (R (R Z4751 u14 14) u78 78) u87 87),Z922,Z922⟩,⟨Z1789,(R Z5795 u109 109),Z1789,Z1789⟩,⟨(R u53 Z2724 53),Z6972,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3854,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1118,(R (R Z4857 u14 14) u78 78),Z1118,Z1118⟩,⟨Z2010,Z6090,Z2010,Z2010⟩,⟨(R Z2883 u64 64),Z7203,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z436,(R Z4090 u109 109),Z436,Z436⟩,⟨Z1328,Z5074,Z1328,Z1328⟩,⟨Z2212,Z6418,Z2212,Z2212⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7516,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u16 Z707 16),Z4398,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1544,Z5413,Z1544,Z1544⟩,⟨Z2420,(R Z6670 u64 64),Z2420,Z2420⟩,⟨Z3412,(R Z7696 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3721,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R (R (R Z4770 u14 14) u78 78) u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),(R Z5837 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),(R Z7035 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u102 Z258 102),Z3886,(R u102 Z258 102),(R u102 Z258 102)⟩,⟨Z1151,(R (R Z4875 u14 14) u78 78),Z1151,Z1151⟩,⟨Z2029,Z6158,Z2029,Z2029⟩,⟨(R u57 Z2918 57),Z7238,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z505,Z4170,Z505,Z505⟩,⟨(R u32 Z1395 32),Z5182,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2236,Z6470,Z2236,Z2236⟩,⟨(R Z3233 u64 64),(R Z7596 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z742,Z4586,Z742,Z742⟩,⟨(R u32 Z1563 32),(R (R Z5492 u91 91) u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u16 Z2461 16),Z6753,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3469,(R Z7757 u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3754,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4791 u14 14) u78 78) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5871,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2780 117),Z7097,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z333 u87 87),(R (R (R Z3992 u14 14) u78 78) u91 91),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z4894 u14 14) u78 78),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2083,(R Z6230 u64 64),Z2083,Z2083⟩,⟨(R u121 Z2944 121),Z7280,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4238 u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1469,(R Z5273 u87 87),Z1469,Z1469⟩,⟨(R u124 Z2282 124),(R Z6526 u116 116),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3263,Z7645,Z3263,Z3263⟩⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R Z4659 u112 112),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨(R u32 (R u16 Z1609 16) 32),(R Z5571 u112 112),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2577,(R Z6838 u64 64),Z2577,Z2577⟩,⟨Z3531,(R Z7815 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3803,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1098,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1098,Z1098⟩,⟨(R (R u102 Z1976 102) u110 110),Z6018,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u53 Z2818 53),(R Z7135 u116 116),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4024 u14 14) u78 78) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1299,Z4977,Z1299,Z1299⟩,⟨Z2164,Z6358,Z2164,Z2164⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7353,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z615,Z4298,Z615,Z615⟩,⟨Z1497,(R Z5308 u87 87),Z1497,Z1497⟩,⟨Z2402,Z6602,Z2402,Z2402⟩,⟨Z3352,(R Z7666 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z887,Z4718,Z887,Z887⟩,⟨Z1706,(R Z5736 u112 112),Z1706,Z1706⟩,⟨(R Z2660 u116 116),Z6910,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R (R Z4757 u14 14) u78 78),Z938,Z938⟩,⟨Z1802,Z5802,Z1802,Z1802⟩,⟨(R u53 Z2729 53),(R Z6981 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3873,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1122,(R (R (R Z4861 u14 14) u78 78) u112 112),Z1122,Z1122⟩,⟨Z2014,Z6102,Z2014,Z2014⟩,⟨Z2899,Z7215,Z2899,Z2899⟩⟩,⟨⟨Z464,Z4114,Z464,Z464⟩,⟨(R Z1338 u122 122),(R Z5101 u91 91),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2219,Z6438,Z2219,Z2219⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7529 u116 116),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u16 Z711 16),Z4406,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5457 u91 91) u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2444,(R Z6702 u116 116),Z2444,Z2444⟩,⟨Z3418,(R Z7704 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3727,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),(R (R (R (R Z4776 u14 14) u78 78) u87 87) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),(R Z5845 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),Z7042,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z281,(R (R Z3976 u14 14) u78 78),Z281,Z281⟩,⟨Z1182,(R (R (R Z4879 u14 14) u78 78) u109 109),Z1182,Z1182⟩,⟨Z2038,Z6178,Z2038,Z2038⟩,⟨(R u57 Z2927 57),(R Z7247 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z517,Z4186,Z517,Z517⟩,⟨(R u32 Z1405 32),Z5189,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2242,(R Z6486 u116 116),Z2242,Z2242⟩,⟨Z3242,(R Z7604 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z746,Z4606,Z746,Z746⟩,⟨Z1567,(R Z5504 u91 91),Z1567,Z1567⟩,⟨(R u46 (R u16 Z2469 16) 46),(R Z6805 u64 64),(R u46 (R u16 Z2469 16) 46),(R u46 (R u16 Z2469 16) 46)⟩,⟨Z3475,(R Z7766 u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3776,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1056 117),(R (R Z4795 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1951 102),Z5962,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 Z2784 117),Z7110,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4007 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1234 u96 96),(R (R Z4900 u14 14) u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2112 121),Z6250,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2953 57),(R Z7291 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4254 u91 91),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1473,(R (R Z5278 u87 87) u112 112),Z1473,Z1473⟩,⟨(R u46 Z2302 46),Z6538,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u124 Z3301 124),(R Z7650 u116 116),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u16 (R Z780 u14 14) 16),Z4674,(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨(R u32 (R u16 Z1618 16) 32),Z5576,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2583,Z6884,Z2583,Z2583⟩,⟨Z3539,(R Z7836 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3827,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1102,(R (R Z4817 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1982,Z6030,Z1982,Z1982⟩,⟨(R u53 Z2822 53),Z7160,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4030 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1309,(R Z5014 u112 112),Z1309,Z1309⟩,⟨(R (R Z2183 u110 110) u122 122),Z6374,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z3039 121),(R Z7387 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z622 u14 14),(R Z4314 u91 91),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u32 Z1501 32),Z5336,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2406,(R Z6622 u116 116),Z2406,Z2406⟩,⟨Z3359,Z7675,Z3359,Z3359⟩⟩,⟨⟨Z895,(R (R (R Z4734 u14 14) u78 78) u87 87),Z895,Z895⟩,⟨(R Z1735 u38 38),(R Z5762 u109 109),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2665,Z6921,Z2665,Z2665⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z908,(R (R (R Z4743 u14 14) u78 78) u109 109),Z908,Z908⟩,⟨(R u102 Z1755 102),Z5779,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2679,(R Z6957 u116 116),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z172 68),Z3832,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1108,(R (R Z4822 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1995,Z6054,Z1995,Z1995⟩,⟨(R u117 Z2844 117),Z7177,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4036 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1316,(R Z5041 u112 112),Z1316,Z1316⟩,⟨Z2189,(R Z6398 u64 64),Z2189,Z2189⟩,⟨(R u124 (R (R Z3100 u116 116) u122 122) 124),(R Z7500 u64 64),(R u124 (R (R Z3100 u116 116) u122 122) 124),(R u124 (R (R Z3100 u116 116) u122 122) 124)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4354 u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1511 32),Z5378,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2413,Z6642,Z2413,Z2413⟩,⟨Z3378,(R Z7685 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3686,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u91 91),(R (R Z4762 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1815,(R (R Z5819 u109 109) u112 112),Z1815,Z1815⟩,⟨(R u53 Z2736 53),(R Z7000 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3879,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1127,(R (R Z4867 u14 14) u78 78),Z1127,Z1127⟩,⟨Z2022,Z6126,Z2022,Z2022⟩,⟨(R Z2908 u116 116),Z7228,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R Z487 u78 78),Z4134,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1349,Z5153,Z1349,Z1349⟩,⟨Z2224,Z6453,Z2224,Z2224⟩,⟨(R Z3206 u122 122),(R Z7576 u116 116),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z716,(R Z4526 u112 112),Z716,Z716⟩,⟨(R u32 Z1556 32),(R Z5472 u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6730 u64 64),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3427,Z7735,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3737,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z4782 u14 14) u78 78) u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),Z5855,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z7083,Z2753,Z2753⟩⟩,⟨⟨Z306,(R (R (R Z3984 u14 14) u78 78) u87 87),Z306,Z306⟩,⟨(R u32 Z1197 32),(R (R (R Z4885 u14 14) u78 78) u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2056 u38 38),Z6196,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u121 Z2937 121),Z7252,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z532,(R Z4214 u87 87),Z532,Z532⟩,⟨Z1447,(R (R Z5220 u87 87) u91 91),Z1447,Z1447⟩,⟨(R Z2267 u60 60),Z6494,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3247,Z7635,Z3247,Z3247⟩⟩,⟨⟨Z751,(R Z4634 u109 109),Z751,Z751⟩,⟨Z1572,(R Z5552 u112 112),Z1572,Z1572⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6823,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3495,Z7784,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3787,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1070 u87 87),(R (R (R Z4803 u14 14) u78 78) u91 91),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u102 Z1966 102),Z5986,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z7117 u64 64),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z4016 u14 14) u78 78),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u121 Z1268 121),Z4919,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u109 109),Z6270,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3010 57),Z7333,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4282 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1479,(R (R Z5290 u87 87) u109 109),Z1479,Z1479⟩,⟨(R u46 Z2354 46),(R Z6562 u116 116),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3327,Z7655,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z849 65),Z4690,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z5721,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6899 u116 116),Z2613,Z2613⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3633,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z915,(R (R Z4747 u14 14) u78 78),Z915,Z915⟩,⟨Z1782,(R (R Z5789 u109 109) u112 112),Z1782,Z1782⟩,⟨(R u53 Z2721 53),Z6968,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3839,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1115,(R (R Z4850 u14 14) u78 78),Z1115,Z1115⟩,⟨Z2007,Z6074,Z2007,Z2007⟩,⟨Z2878,Z7185,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4048 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,(R (R Z5066 u87 87) u112 112),Z1322,Z1322⟩,⟨Z2200,Z6410,Z2200,Z2200⟩,⟨Z3105,(R Z7510 u116 116),Z3105,Z3105⟩⟩,⟨⟨(R Z651 u109 109),Z4382,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1531,Z5406,Z1531,Z1531⟩,⟨Z2417,Z6654,Z2417,Z2417⟩,⟨Z3385,Z7691,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R (R Z4767 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),(R Z5824 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),Z7022,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3883,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1137,(R (R Z4871 u14 14) u78 78),Z1137,Z1137⟩,⟨Z2026,Z6142,Z2026,Z2026⟩,⟨(R u57 Z2914 57),Z7235,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4158 u109 109),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1364,(R Z5176 u112 112),Z1364,Z1364⟩,⟨Z2233,Z6458,Z2233,Z2233⟩,⟨Z3230,Z7582,Z3230,Z3230⟩⟩,⟨⟨Z721,Z4566,Z721,Z721⟩,⟨(R u32 Z1560 32),(R (R Z5486 u91 91) u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 Z2456 46),(R Z6746 u116 116),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3443,(R Z7753 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3743,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1018 u116 116),(R (R Z4788 u14 14) u78 78),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1871,Z5862,Z1871,Z1871⟩,⟨(R u53 Z2758 53),Z7087,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z329,(R (R Z3988 u14 14) u78 78),Z329,Z329⟩,⟨Z1221,(R (R Z4890 u14 14) u78 78),Z1221,Z1221⟩,⟨(R u102 Z2068 102),Z6214,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2941 121),Z7259,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4226 u87 87) u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1459,(R Z5264 u87 87),Z1459,Z1459⟩,⟨Z2272,Z6510,Z2272,Z2272⟩,⟨Z3259,(R Z7642 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R Z755 u80 80),(R Z4654 u112 112),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5566 u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2560,Z6830,Z2560,Z2560⟩,⟨Z3505,(R Z7794 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3797,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1090,(R (R (R Z4807 u14 14) u78 78) u91 91),Z1090,Z1090⟩,⟨(R u102 Z1973 102),Z6002,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2809 53),(R Z7126 u116 116),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4021 u14 14) u78 78) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),Z4946,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2149 46),(R Z6290 u64 64),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3014 57),Z7340,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4292,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1487,(R Z5302 u87 87),Z1487,Z1487⟩,⟨(R u46 (R (R Z2373 u14 14) u38 38) 46),Z6570,(R u46 (R (R Z2373 u14 14) u38 38) 46),(R u46 (R (R Z2373 u14 14) u38 38) 46)⟩,⟨Z3339,Z7660,Z3339,Z3339⟩⟩,⟨⟨Z864,Z4706,Z864,Z864⟩,⟨(R u65 Z1698 65),(R Z5731 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z6906,Z2639,Z2639⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,(R (R Z4752 u14 14) u78 78),Z926,Z926⟩,⟨Z1790,(R Z5798 u112 112),Z1790,Z1790⟩,⟨(R u53 Z2725 53),Z6973,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3861,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1119,(R (R Z4858 u14 14) u78 78),Z1119,Z1119⟩,⟨Z2011,(R Z6094 u116 116),Z2011,Z2011⟩,⟨(R Z2884 u64 64),Z7204,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z440,(R Z4094 u112 112),Z440,Z440⟩,⟨Z1331,Z5086,Z1331,Z1331⟩,⟨Z2215,Z6422,Z2215,Z2215⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7520 u116 116),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u16 Z708 16),Z4400,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5417,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2421,Z6678,Z2421,Z2421⟩,⟨Z3413,Z7699,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4773 u14 14) u78 78) u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),(R Z5838 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),(R (R Z7036 u64 64) u116 116),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u102 Z264 102),(R (R Z3973 u14 14) u78 78),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1153,(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),Z1153,Z1153⟩,⟨Z2030,(R Z6162 u116 116),Z2030,Z2030⟩,⟨(R u57 Z2920 57),Z7242,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z512,Z4174,Z512,Z512⟩,⟨Z1396,Z5183,Z1396,Z1396⟩,⟨Z2238,Z6474,Z2238,Z2238⟩,⟨(R Z3234 u64 64),Z7597,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z743,(R Z4592 u109 109),Z743,Z743⟩,⟨Z1564,(R Z5494 u91 91),Z1564,Z1564⟩,⟨(R u16 Z2463 16),Z6754,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3470,(R Z7758 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3756,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z4792 u14 14) u78 78) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z5947 u116 116),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2781 117),Z7107,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z334,(R (R Z3994 u14 14) u78 78),Z334,Z334⟩,⟨(R Z1231 u87 87),(R (R Z4896 u14 14) u78 78),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u57 Z2086 57),Z6238,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7281 u116 116),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4246 u87 87),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1470,(R Z5275 u87 87),Z1470,Z1470⟩,⟨(R u124 Z2284 124),(R Z6530 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3291 124),Z7646,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R Z4666 u112 112),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z5572,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2580,Z6839,Z2580,Z2580⟩,⟨Z3534,(R Z7822 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3806,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1099,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1099,Z1099⟩,⟨Z1977,(R Z6022 u116 116),Z1977,Z1977⟩,⟨(R u53 Z2819 53),(R Z7136 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4026 u14 14) u78 78),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1300,(R Z5004 u109 109),Z1300,Z1300⟩,⟨Z2166,Z6362,Z2166,Z2166⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7361 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z619,Z4306,Z619,Z619⟩,⟨Z1498,(R Z5309 u87 87),Z1498,Z1498⟩,⟨Z2403,Z6606,Z2403,Z2403⟩,⟨Z3353,(R Z7671 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z888,Z4730,Z888,Z888⟩,⟨Z1712,(R Z5737 u112 112),Z1712,Z1712⟩,⟨(R Z2661 u116 116),Z6914,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R (R Z4758 u14 14) u78 78),Z940,Z940⟩,⟨Z1803,Z5803,Z1803,Z1803⟩,⟨(R u53 Z2731 53),Z6983,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3874,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1123,(R (R Z4862 u14 14) u78 78),Z1123,Z1123⟩,⟨Z2016,Z6106,Z2016,Z2016⟩,⟨Z2901,Z7217,Z2901,Z2901⟩⟩,⟨⟨(R Z466 u14 14),Z4116,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1339 u122 122),Z5109,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2220,(R Z6442 u116 116),Z2220,Z2220⟩,⟨Z3158,(R Z7530 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z712 16),Z4414,(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5460 u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2445,(R Z6706 u64 64),Z2445,Z2445⟩,⟨Z3420,(R Z7717 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3729,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R (R Z4777 u14 14) u78 78) u87 87) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),(R Z5848 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),Z7043,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z289,(R (R Z3977 u14 14) u78 78),Z289,Z289⟩,⟨(R u32 Z1184 32),(R (R (R Z4881 u14 14) u78 78) u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2040,Z6182,Z2040,Z2040⟩,⟨(R u57 Z2928 57),Z7248,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z518,(R Z4190 u87 87),Z518,Z518⟩,⟨(R Z1418 u60 60),Z5192,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2243,(R Z6489 u64 64),Z2243,Z2243⟩,⟨Z3243,(R Z7611 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z747,(R Z4626 u109 109),Z747,Z747⟩,⟨Z1568,(R Z5508 u91 91),Z1568,Z1568⟩,⟨(R u16 Z2472 16),Z6818,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3488,(R Z7767 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3778,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1058 117),(R (R Z4797 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1954 102),Z5966,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7111,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z4008 u14 14) u78 78),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1235,(R (R Z4903 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u121 Z2117 121),Z6254,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2954 57),(R (R Z7292 u64 64) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4256 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1474,(R Z5281 u87 87),Z1474,Z1474⟩,⟨(R u46 Z2304 46),Z6542,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7651 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u1 Z814 1),Z4676,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z5582,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6889,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3540,(R Z7840 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3828,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1103,(R (R (R Z4818 u14 14) u78 78) u109 109),Z1103,Z1103⟩,⟨Z1984,Z6034,Z1984,Z1984⟩,⟨(R u117 Z2833 117),(R Z7161 u116 116),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4031 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1310,(R (R Z5029 u109 109) u112 112),Z1310,Z1310⟩,⟨(R (R Z2185 u110 110) u122 122),Z6378,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u124 Z3084 124),(R Z7395 u116 116),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4330 u91 91),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u32 Z1502 32),Z5338,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2407,(R Z6626 u64 64),Z2407,Z2407⟩,⟨Z3372,(R Z7676 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z897,(R (R Z4735 u14 14) u78 78),Z897,Z897⟩,⟨(R Z1738 u38 38),(R Z5764 u109 109),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2667,Z6923,Z2667,Z2667⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z911,(R (R (R Z4744 u14 14) u78 78) u112 112),Z911,Z911⟩,⟨Z1762,Z5782,Z1762,Z1762⟩,⟨Z2689,Z6960,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z173 68),Z3833,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1110,(R (R Z4824 u14 14) u78 78),Z1110,Z1110⟩,⟨Z1998,Z6058,Z1998,Z1998⟩,⟨(R u117 Z2846 117),Z7178,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4042 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1317,Z5042,Z1317,Z1317⟩,⟨Z2194,(R Z6400 u64 64),Z2194,Z2194⟩,⟨(R u124 (R Z3101 u122 122) 124),Z7501,(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4362 u91 91),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1513 32),Z5381,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2414,(R Z6646 u116 116),Z2414,Z2414⟩,⟨Z3380,(R Z7686 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z4763 u14 14) u78 78),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1816,(R (R Z5821 u109 109) u112 112),Z1816,Z1816⟩,⟨(R u117 Z2737 117),Z7006,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3880,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1128,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1128,Z1128⟩,⟨Z2023,Z6130,Z2023,Z2023⟩,⟨Z2909,Z7229,Z2909,Z2909⟩⟩,⟨⟨(R Z488 u78 78),Z4136,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1355,Z5155,Z1355,Z1355⟩,⟨Z2225,Z6454,Z2225,Z2225⟩,⟨(R (R Z3207 u110 110) u122 122),(R Z7577 u64 64),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨Z717,Z4530,Z717,Z717⟩,⟨(R u32 Z1557 32),(R Z5477 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6734,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3428,(R Z7740 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3738,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4783 u14 14) u78 78) u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),Z5856,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2754 53),Z7084,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z316,(R (R Z3985 u14 14) u78 78),Z316,Z316⟩,⟨(R u32 Z1200 32),(R (R (R Z4887 u14 14) u78 78) u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u102 Z2059 102),Z6202,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z2938 121),Z7254,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4218 u87 87),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1450,(R (R Z5221 u87 87) u91 91),Z1450,Z1450⟩,⟨(R Z2268 u60 60),Z6498,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3256,Z7637,Z3256,Z3256⟩⟩,⟨⟨(R Z752 u80 80),(R Z4648 u109 109),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1595,(R (R Z5559 u109 109) u112 112),Z1595,Z1595⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6826,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,(R Z7786 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3789,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1076,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1076,Z1076⟩,⟨(R u102 Z1969 102),Z5990,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2806,Z7118,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4017 u14 14) u78 78) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),(R (R Z4930 u87 87) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,Z6274,Z2136,Z2136⟩,⟨(R u57 Z3011 57),Z7334,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4286 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1481,(R (R Z5294 u87 87) u112 112),Z1481,Z1481⟩,⟨(R u46 Z2360 46),(R Z6564 u116 116),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3331,Z7657,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z851 65),Z4692,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z5724,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6901,Z2623,Z2623⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z916,(R (R Z4749 u14 14) u78 78),Z916,Z916⟩,⟨Z1787,(R Z5792 u109 109),Z1787,Z1787⟩,⟨(R u53 Z2722 53),(R Z6970 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3840,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1116,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1116,Z1116⟩,⟨Z2008,Z6078,Z2008,Z2008⟩,⟨(R Z2880 u64 64),(R Z7186 u116 116),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4056 u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1325,(R Z5071 u87 87),Z1325,Z1325⟩,⟨Z2207,Z6412,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7511 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z705,(R Z4390 u109 109),Z705,Z705⟩,⟨Z1533,Z5407,Z1533,Z1533⟩,⟨Z2418,Z6662,Z2418,Z2418⟩,⟨Z3386,Z7694,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R (R (R Z4768 u14 14) u78 78) u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),(R Z5828 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),(R Z7026 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3884,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1143,(R (R Z4872 u14 14) u78 78),Z1143,Z1143⟩,⟨Z2027,Z6146,Z2027,Z2027⟩,⟨(R u57 Z2916 57),(R Z7236 u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z493,(R Z4162 u112 112),Z493,Z493⟩,⟨Z1367,(R Z5177 u112 112),Z1367,Z1367⟩,⟨Z2234,Z6462,Z2234,Z2234⟩,⟨Z3231,(R Z7586 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z723,Z4567,Z723,Z723⟩,⟨(R u32 Z1561 32),(R (R Z5488 u91 91) u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u46 (R u16 Z2458 16) 46),Z6750,(R u46 (R u16 Z2458 16) 46),(R u46 (R u16 Z2458 16) 46)⟩,⟨Z3445,Z7754,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3745,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,(R (R Z4789 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u53 Z1885 53),Z5865,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),Z7089,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z330 u87 87),(R (R (R Z3990 u14 14) u78 78) u91 91),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1224,(R (R Z4892 u14 14) u78 78),Z1224,Z1224⟩,⟨(R u102 Z2072 102),Z6222,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2942 121),(R Z7263 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4230 u87 87),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1461,(R (R Z5269 u87 87) u109 109),Z1461,Z1461⟩,⟨(R u124 Z2276 124),Z6514,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3260,Z7643,Z3260,Z3260⟩⟩,⟨⟨(R Z756 u80 80),(R Z4655 u112 112),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5568 u112 112),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2571,Z6836,Z2571,Z2571⟩,⟨Z3527,(R Z7795 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3799,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1093,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1093,Z1093⟩,⟨(R (R u102 Z1974 102) u110 110),Z6006,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u53 Z2810 53),Z7128,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4022 u14 14) u78 78) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1282 u91 91),(R (R Z4959 u91 91) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2151,Z6350,Z2151,Z2151⟩,⟨(R u57 Z3015 57),(R Z7341 u116 116),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4294,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1495,(R Z5303 u87 87),Z1495,Z1495⟩,⟨(R u46 (R (R Z2374 u14 14) u38 38) 46),Z6578,(R u46 (R (R Z2374 u14 14) u38 38) 46),(R u46 (R (R Z2374 u14 14) u38 38) 46)⟩,⟨Z3341,Z7661,Z3341,Z3341⟩⟩,⟨⟨Z882,Z4708,Z882,Z882⟩,⟨(R u65 Z1700 65),(R Z5733 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z6907,Z2658,Z2658⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z928,(R (R (R Z4753 u14 14) u78 78) u91 91),Z928,Z928⟩,⟨Z1796,(R Z5800 u112 112),Z1796,Z1796⟩,⟨(R u53 Z2726 53),Z6976,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3866,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1120,(R (R Z4859 u14 14) u78 78),Z1120,Z1120⟩,⟨Z2012,(R Z6098 u64 64),Z2012,Z2012⟩,⟨Z2893,Z7205,Z2893,Z2893⟩⟩,⟨⟨(R Z461 u14 14),Z4100,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1336 u122 122),Z5087,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2216,Z6426,Z2216,Z2216⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7522,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u16 Z709 16),Z4402,(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R Z1548 u96 96),(R (R Z5424 u91 91) u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2423,(R Z6682 u116 116),Z2423,Z2423⟩,⟨Z3415,Z7702,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3725,Z35,Z35⟩,⟨(R u4 Z984 4),(R (R (R Z4774 u14 14) u78 78) u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),(R Z5841 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z7039,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u102 Z270 102),(R (R Z3974 u14 14) u78 78),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1154,(R (R (R Z4877 u14 14) u78 78) u109 109),Z1154,Z1154⟩,⟨Z2035,(R Z6166 u64 64),Z2035,Z2035⟩,⟨(R u57 Z2921 57),Z7245,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z514,Z4182,Z514,Z514⟩,⟨(R u32 Z1399 32),Z5185,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2239,Z6481,Z2239,Z2239⟩,⟨(R Z3235 u64 64),Z7599,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z744,(R Z4594 u112 112),Z744,Z744⟩,⟨Z1565,(R Z5498 u91 91),Z1565,Z1565⟩,⟨(R u46 Z2465 46),Z6767,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3471,Z7760,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3757,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z4793 u14 14) u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1909 117),Z5954,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7108,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z3996 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z4897 u14 14) u78 78),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u57 Z2089 57),Z6242,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2951 57),(R Z7282 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4250 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1471,(R Z5276 u87 87),Z1471,Z1471⟩,⟨(R Z2290 u112 112),(R Z6532 u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3292,Z7647,Z3292,Z3292⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z4669 u112 112),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z5573,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2581,(R Z6847 u64 64),Z2581,Z2581⟩,⟨Z3536,(R Z7831 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3823,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1100,(R (R Z4815 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1979,(R Z6026 u64 64),Z1979,Z1979⟩,⟨(R u53 Z2820 53),Z7139,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z387,(R (R Z4027 u14 14) u78 78),Z387,Z387⟩,⟨Z1302,(R Z5005 u112 112),Z1302,Z1302⟩,⟨Z2171,Z6366,Z2171,Z2171⟩,⟨(R u121 Z3036 121),(R Z7369 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4308,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1499,(R Z5325 u91 91),Z1499,Z1499⟩,⟨Z2404,Z6610,Z2404,Z2404⟩,⟨Z3355,(R Z7672 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z890,Z4732,Z890,Z890⟩,⟨Z1726,Z5746,Z1726,Z1726⟩,⟨(R Z2662 u116 116),(R Z6916 u64 64),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z947,(R (R Z4759 u14 14) u78 78),Z947,Z947⟩,⟨Z1808,Z5812,Z1808,Z1808⟩,⟨(R u53 Z2732 53),Z6989,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3875,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1124,(R (R Z4863 u14 14) u78 78),Z1124,Z1124⟩,⟨Z2018,Z6114,Z2018,Z2018⟩,⟨Z2905,Z7220,Z2905,Z2905⟩⟩,⟨⟨Z470,(R Z4122 u87 87),Z470,Z470⟩,⟨(R Z1340 u122 122),Z5113,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2221,(R Z6446 u64 64),Z2221,Z2221⟩,⟨(R Z3180 u64 64),Z7567,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z713 16),Z4416,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1553,(R Z5462 u91 91),Z1553,Z1553⟩,⟨Z2446,(R (R Z6710 u64 64) u116 116),Z2446,Z2446⟩,⟨Z3422,Z7720,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3732,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),(R (R (R Z4778 u14 14) u78 78) u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),(R Z5849 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),Z7050,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z301,(R (R Z3978 u14 14) u78 78),Z301,Z301⟩,⟨Z1186,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1186,Z1186⟩,⟨Z2047,Z6186,Z2047,Z2047⟩,⟨(R u57 Z2929 57),Z7249,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z520,(R (R Z4194 u87 87) u91 91),Z520,Z520⟩,⟨(R u124 Z1435 124),(R Z5206 u87 87),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2247,(R Z6490 u64 64),Z2247,Z2247⟩,⟨Z3244,(R Z7617 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z748,(R Z4628 u109 109),Z748,Z748⟩,⟨Z1569,(R Z5535 u112 112),Z1569,Z1569⟩,⟨Z2507,Z6819,Z2507,Z2507⟩,⟨Z3489,(R (R Z7768 u64 64) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3780,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),(R (R Z4798 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z1957 102),Z5974,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2786 117),Z7112,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4011 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),(R Z4904 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),Z6258,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2955 57),Z7320,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4260,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1475,(R Z5283 u87 87),Z1475,Z1475⟩,⟨Z2321,Z6544,Z2321,Z2321⟩,⟨Z3317,Z7652,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z840 65),Z4678,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z5586,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6890,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3543,(R Z7841 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3829,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1104,(R (R (R Z4819 u14 14) u78 78) u112 112),Z1104,Z1104⟩,⟨Z1985,Z6038,Z1985,Z1985⟩,⟨(R u117 Z2834 117),(R Z7170 u116 116),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4032 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1311,(R Z5032 u109 109),Z1311,Z1311⟩,⟨(R Z2186 u122 122),Z6382,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u124 Z3088 124),(R Z7396 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z637,(R (R Z4340 u91 91) u109 109),Z637,Z637⟩,⟨(R u32 Z1504 32),(R Z5366 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2409,(R Z6628 u64 64),Z2409,Z2409⟩,⟨Z3373,(R Z7677 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z901,(R (R (R Z4736 u14 14) u78 78) u91 91),Z901,Z901⟩,⟨(R u102 Z1743 102),(R Z5768 u112 112),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2670,(R Z6930 u116 116),Z2670,Z2670⟩,Z3595⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35058 ok35058)
